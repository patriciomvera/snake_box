import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 10773348921001831055364) (lf 44535120453641) (lf 8781695141208057757862)) (node (node (lf 112711552835717) (lf 15033663584) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123400) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 53332287234073) (lf 17114816747)) (node (lf 6375596059) (lf 69823350956063) (lf 436900846807679008) (lf 3211559))) (node (node (node (lf 4630814725) (lf 1597447) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 1433745) (lf 125355600674856) (lf 1433745) (lf 1433745)) (lf 97318390243469) (lf 6107603027) (lf 1153052362329948336)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 4026966052) (lf 16846135515) (lf 572024230805094462)) (node (lf 35736342700049) (lf 141300197695649) (lf 1859683) (lf 3244349))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 1925315) (lf 16040960235)) (node (node (lf 10805715085) (lf 17047060606) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 52232775721031) (lf 2023635)) (node (node (lf 12416393367) (lf 14362001487) (lf 12416393367) (lf 12416393367)) (lf 1107986675685277846) (lf 123160135155916) (lf 3162371)) (node (lf 106113677893777) (lf 1859779) (lf 59930430971941) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 123155503644696) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372964) (lf 13758931085) (lf 15906480301)) (node (node (lf 1728659) (lf 13087719478) (lf 1728659) (lf 1728659)) (lf 12953460911) (lf 53332287348821) (lf 8523800631)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495894168) (lf 140202833862875) (lf 3244303)) (node (lf 11476967587) (lf 1026932878649893058) (lf 61029942616135) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 1278087) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 3837319128084159971336) (lf 1908841)) (node (node (lf 139271) (lf 11544100904) (lf 139271) (lf 139271)) (lf 11745468587) (lf 123709085556937) (lf 16040960209)) (node (node (lf 47830836387863) (lf 139650862661696) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 123709622509721) (lf 2056411)) (node (lf 3468267126628559306774) (lf 11732696719620923834398) (lf 123710025212065) (lf 3309867))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 745549) (lf 128108608430249)) (node (node (lf 1433759) (lf 12215222326) (lf 1433759) (lf 1433759)) (lf 1062946280693907620) (lf 102157552558725185994768402) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 16846119067) (lf 140204578824415)) (node (lf 10625612834976808763408) (lf 140750441873568) (lf 7181492323) (lf 3211583))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 5436448837) (lf 16040943787)) (node (node (lf 14026940553) (lf 13087703092) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 4353854988144777773078) (lf 2056371)) (node (node (lf 10805780617) (lf 15301640271) (lf 10805780617) (lf 10805780617)) (lf 106115288719541) (lf 1826911) (lf 3252619)) (node (lf 123705863905425) (lf 55531042054213) (lf 486445941139456036) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 11275567144) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 8707854109071898083468) (lf 69826438324327)) (node (node (lf 12147957907) (lf 12214501430) (lf 12147957907) (lf 12147957907)) (lf 106114751766673) (lf 53332287348809) (lf 17114783975)) (node (node (lf 10537361549) (lf 139653010145376) (lf 10537361549) (lf 10537361549)) (lf 11946770586) (lf 140202699612375) (lf 3211543)) (node (lf 12013854883) (lf 1630279) (lf 4353927054535982596134) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 1409159) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 114912455614601) (lf 7047274569)) (node (node (lf 253959) (lf 11274838056) (lf 253959) (lf 253959)) (lf 15771984035) (lf 14027432081) (lf 17248936113)) (node (node (lf 84022336846697872777953286) (lf 1597519) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 123159866687640) (lf 8188166236)) (node (lf 10671579287) (lf 35738356260897) (lf 141302345474257) (lf 3260721))) (node (node (node (lf 1351813) (lf 688135) (lf 1351813) (lf 1351813)) (lf 56628003282983) (lf 12175328519692063703106) (lf 15638012073)) (node (node (lf 1187857) (lf 13423181896) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 981902380672499858) (lf 1007699)) (node (node (lf 18143619768329) (lf 13422461000) (lf 18143619768329) (lf 18143619768329)) (lf 279253416822489110) (lf 6510321755) (lf 1153061709118554334)) (node (lf 106113677910173) (lf 1597507) (lf 15772459235) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 8486322021408760414342) (lf 7315497029) (lf 7315742821)) (node (node (lf 7674638256168252833928) (lf 12080283700) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 122609976533143) (lf 1126035161941164210)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 53332690001951) (lf 3326211)) (node (lf 8265006124671624741008) (lf 55531042021381) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 12886179904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160359) (lf 778319) (lf 13503584176538449985582)) (node (node (lf 12147957893) (lf 126456051843126) (lf 12147957893) (lf 12147957893)) (lf 12953460905) (lf 5973401625) (lf 16577781943)) (node (lf 14832378013) (lf 137450900242586) (lf 9371954918371161129118) (lf 3178785)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 128108608413863) (lf 3260781)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 128107668906121) (lf 7047258153)) (node (node (lf 647215) (lf 13892911144) (lf 647215) (lf 647215)) (lf 130304007577771) (lf 15101206673) (lf 15638077617)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 6376104027) (lf 2089087)) (node (lf 1318945) (lf 35738289143840) (lf 9445746397716005191840) (lf 3277107))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 1925325) (lf 7315742819)) (node (node (lf 3288604689) (lf 14362706006) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 50583441154130) (lf 679987)) (node (node (lf 396334361072549896) (lf 126457259802696) (lf 396334361072549896) (lf 396334361072549896)) (lf 531458844581478422) (lf 6241820749) (lf 17249067201)) (node (lf 123708011454623) (lf 811075) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 10201194520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 15906513101) (lf 15906726061)) (node (node (lf 369322658980085779) (lf 126455917625396) (lf 369322658980085779) (lf 369322658980085779)) (lf 106114751783085) (lf 9076770979996205891734) (lf 974935)) (node (node (lf 14698127515) (lf 15435874388) (lf 14698127515) (lf 14698127515)) (lf 101716973658265) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 3422871587) (lf 125907840344261) (lf 1044961022799544484) (lf 3277139))) (node (node (node (lf 95118293082253) (lf 1278031) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 1827023) (lf 16040911023)) (node (node (lf 98966516727954) (lf 109964048269376) (lf 98966516727954) (lf 98966516727954)) (lf 1466419) (lf 5973385289) (lf 1007723)) (node (lf 2214846487) (lf 35738356211759) (lf 53332689952801) (lf 3326241)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 135805726941351) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 10200743943) (lf 286725) (lf 286725)) (lf 10773348927598900822020) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 112711552966797) (lf 15302099044) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 6510288921) (lf 17114816731)) (node (lf 4228112407) (lf 69823216672815) (lf 436899747296051232) (lf 3227943))) (node (node (node (lf 9463472261) (lf 1105987) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 1695889) (lf 126455112319016) (lf 1695889) (lf 1695889)) (lf 130304007577741) (lf 5704933395) (lf 1153052362061512880)) (node (node (lf 118208171532435) (lf 15302418532) (lf 118208171532435) (lf 118208171532435)) (lf 12416622771) (lf 14832853147) (lf 572024230804963390)) (node (lf 53328528744465) (lf 141300197630113) (lf 6913040483) (lf 3277117))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 1925339) (lf 15906726115)) (node (node (lf 14026940557) (lf 100067638165556) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 47834326425623) (lf 2023603)) (node (node (lf 14563877015) (lf 14362992726) (lf 14563877015) (lf 14563877015)) (lf 9076626847213796245654) (lf 123160135155868) (lf 3187075)) (node (lf 123705863938193) (lf 1613893) (lf 57731139018789) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 468396903785332744) (lf 15906611405) (lf 130307497500845)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 48934106603593) (lf 7986798679)) (node (node (lf 10805813403) (lf 139652339056726) (lf 10805813403) (lf 10805813403)) (lf 864792845361676440) (lf 140202833862871) (lf 3260687)) (node (lf 12013838499) (lf 918844288368394372) (lf 61029808365639) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 11274616839) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 3837319128084159954952) (lf 7047274597)) (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 11611234467) (lf 14027432137) (lf 16040960177)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 119311441666201) (lf 8255283293)) (node (lf 10805829787) (lf 11732696719070564040734) (lf 141302345490641) (lf 3178801))) (node (node (node (lf 1155205) (lf 1695751) (lf 1155205) (lf 1155205)) (lf 30239321546787) (lf 745551) (lf 15638241481)) (node (node (lf 1695903) (lf 12886310976) (lf 1695903) (lf 1695903)) (lf 1062946280693907596) (lf 14698602707) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307680279) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 10625756950164884619280) (lf 140750441808032) (lf 6913024035) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 11543969816) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 6241787981) (lf 16846250155)) (node (node (lf 11879587985) (lf 109963242962996) (lf 11879587985) (lf 11879587985)) (lf 1071953480082866342) (lf 4353827965996922093590) (lf 1859795)) (node (node (lf 14563877001) (lf 15302516836) (lf 14563877001) (lf 14563877001)) (lf 101717107974313) (lf 53332690034775) (lf 3260675)) (node (lf 123708011454617) (lf 46734143692805) (lf 468429893160960036) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 1409180) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 1695823) (lf 69826438324271)) (node (node (lf 12147990675) (lf 117659958689846) (lf 12147990675) (lf 12147990675)) (lf 12953460909) (lf 6510288983) (lf 17114783959)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 16778674346) (lf 140202699612319) (lf 3227927)) (node (lf 15235113123) (lf 56630687899719) (lf 4353900032388126785574) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 119310502125705) (lf 7047274537)) (node (node (lf 385031) (lf 13087604776) (lf 385031) (lf 385031)) (lf 1053937981860438178) (lf 15101206729) (lf 17248919785)) (node (node (lf 84023517438318590189256710) (lf 1695939) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 119311374549144) (lf 8188166204)) (node (lf 14966579355) (lf 35738356162593) (lf 141302345441441) (lf 3309873))) (node (node (node (lf 1613957) (lf 1106004) (lf 1613957) (lf 1613957)) (lf 56628540153895) (lf 1695949) (lf 1049465172316979368)) (node (node (lf 2214731785) (lf 1409103) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 51132995625029) (lf 1007667)) (node (node (lf 48930482233367) (lf 117661166649416) (lf 48930482233367) (lf 48930482233367)) (lf 531458844581576742) (lf 6241869909) (lf 1153061708850118878)) (node (lf 123705863954589) (lf 565315) (lf 15369789603) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707362447494) (lf 7315628109) (lf 7315693645)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 1369121227842846736) (lf 9076798002144061571270) (lf 2023543)) (node (node (lf 1269787) (lf 14362001492) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 69825498701855) (lf 3350935)) (node (lf 1335331) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 1278019) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402121) (lf 909391) (lf 16040943847)) (node (node (lf 12147990661) (lf 139650191573046) (lf 12147990661) (lf 12147990661)) (lf 11879653521) (lf 53332287332425) (lf 16577650871)) (node (lf 14832345229) (lf 137450900242586) (lf 9371950412022486253726) (lf 3244321)) (node (lf 55528088969251) (lf 127008023060679) (lf 131407143526599) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 9961593105864873607174) (lf 11274977320) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95119232770189) (lf 8265082710607389065360) (lf 1153052362330144976)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 32988906012708) (lf 6241869907) (lf 69827243663423)) (node (lf 35736342749209) (lf 35738289045536) (lf 9445746397716005126304) (lf 3309875))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 1794255) (lf 7315742763)) (node (node (lf 5436088337) (lf 15033794656) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 48384216547396) (lf 549504032302579762)) (node (node (lf 48380659310600) (lf 139651399532616) (lf 48380659310600) (lf 48380659310600)) (lf 101717107859607) (lf 12839366271999406669900) (lf 141304358772929)) (node (lf 88521223381137) (lf 1614019) (lf 1876069) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 13892780056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 14027432077) (lf 130307900350637)) (node (node (lf 1237139) (lf 139650057355316) (lf 1237139) (lf 1237139)) (lf 11879702701) (lf 9076798002144061472918) (lf 974903)) (node (node (lf 10671579283) (lf 17046683732) (lf 10671579283) (lf 10671579283)) (lf 106115288604825) (lf 105785658228184424664121374) (lf 3326217)) (node (lf 3422904355) (lf 112713432342661) (lf 1062975421309026468) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 1695900) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123428) (lf 1958095) (lf 17114718383)) (node (node (lf 98966248243332) (lf 12885549120) (lf 98966248243332) (lf 98966248243332)) (lf 3691421747) (lf 48933972287513) (lf 1007707)) (node (lf 4228128799) (lf 35738356211743) (lf 436900847076180048) (lf 3178789)) (node (lf 55528088969221) (lf 1646665) (lf 131407143297191) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 3837319128084159971396) (lf 9076870068535266164902)) (node (node (lf 918820095555379332) (lf 15436316774) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 12396576851988690042896) (lf 16040960233)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 11289650596080848748562) (lf 5973286937) (lf 2089211)) (node (lf 6375596055) (lf 69823216672799) (lf 123710025212121) (lf 3309863))) (node (node (node (lf 1122437) (lf 1597575) (lf 1122437) (lf 1122437)) (lf 8412526037914533249156) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 6107619411) (lf 1153051262549885104)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 12416622757) (lf 14967070875) (lf 572024230268092478)) (node (lf 53330676293657) (lf 106115221553312) (lf 7181475939) (lf 3309885))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1053962173398220994) (lf 15906726059)) (node (node (lf 10805715081) (lf 105565196386356) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 52232641372183) (lf 2056419)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 1107986675685179542) (lf 121510666272924) (lf 3195139)) (node (lf 123708011454621) (lf 46734412161093) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277372936) (lf 14832738445) (lf 1067481769849749676)) (node (node (lf 14161240211) (lf 12214460470) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 5973401685) (lf 7986798647)) (node (node (lf 88521223397517) (lf 125359358771296) (lf 88521223397517) (lf 88521223397517)) (lf 12013887643) (lf 123710025162911) (lf 3293455)) (node (lf 15235063971) (lf 1026930679425286276) (lf 61029808136231) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 15772000427) (lf 15101206733) (lf 16040927441)) (node (node (lf 47832446984211) (lf 13423370312) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 123709622395033) (lf 8255283261)) (node (lf 10805829783) (lf 1581121) (lf 141302345474265) (lf 3211569))) (node (node (node (lf 11074117765) (lf 1105999) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 876623) (lf 15638241449)) (node (node (lf 1695919) (lf 1409091) (lf 1695919) (lf 1695919)) (lf 1062944631225090188) (lf 14430134419) (lf 974899)) (node (node (lf 7896026202252887867526) (lf 13422420040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 30239992635415) (lf 1810525) (lf 1153061709118619886)) (node (lf 10625756967207516225552) (lf 1153027619828400288) (lf 106993846205060452603936802) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 7315529805) (lf 9224444023324234498218)) (node (node (lf 14027071633) (lf 12080242740) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 4353854988144777674774) (lf 1859763)) (node (node (lf 14564139161) (lf 15436734566) (lf 14564139161) (lf 14564139161)) (lf 101717107974297) (lf 69825498701915) (lf 3285391)) (node (lf 123708011454609) (lf 55530236715013) (lf 486444291670442020) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 12080873524) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 663631) (lf 69826438291503)) (node (node (lf 10537345157) (lf 123157516910646) (lf 10537345157) (lf 10537345157)) (lf 11879686289) (lf 53332287348761) (lf 17114783927)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (lf 16778674330) (lf 140202699579551) (lf 3277079)) (node (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 4353927054535982366758) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 128106595147913) (lf 57731273269289)) (node (node (lf 385055) (lf 109962437656616) (lf 385055) (lf 385055)) (lf 97318390292645) (lf 123709085524113) (lf 17248919729)) (node (node (lf 84023517546408279781031942) (lf 688195) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466531) (lf 123159866572952) (lf 8188035132)) (node (lf 14966579351) (lf 35738221944865) (lf 9445746397716005191888) (lf 3326257))) (node (node (node (lf 13221798021) (lf 14362001415) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1679555) (lf 1925227)) (node (node (lf 3288473609) (lf 1695916) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 51133264076869) (lf 811091)) (node (node (lf 48380659310614) (lf 123158724870216) (lf 48380659310614) (lf 48380659310614)) (lf 531458844581576726) (lf 6510321749) (lf 1148555360443678942)) (node (lf 106113677910169) (lf 581699) (lf 15772475619) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 8486322024707295297670) (lf 14027432133) (lf 1639370194860933196)) (node (node (lf 3422740499) (lf 123157382692916) (lf 3422740499) (lf 3422740499)) (lf 1369129474381430800) (lf 8191327264458147414166) (lf 1040503)) (node (node (lf 10671595675) (lf 15033172052) (lf 10671595675) (lf 10671595675)) (lf 106115288703145) (lf 69825364451415) (lf 3178761)) (node (lf 2617548835) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3342673))) (node (node (node (lf 7379454317793297612932) (lf 1597596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318121808009) (lf 1712335) (lf 17114718443)) (node (node (lf 810733705035399300) (lf 12885450816) (lf 810733705035399300) (lf 810733705035399300)) (lf 12953460881) (lf 6510288981) (lf 2056315)) (node (lf 990879889489084556) (lf 4362575925) (lf 1843297) (lf 3277089)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 131407143526567) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 7969930299079227113608) (lf 7047028777)) (node (node (lf 1187975) (lf 117659019165736) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 1728595) (lf 1153052362330144944)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 4026966066) (lf 14967087323) (lf 69826438225983)) (node (lf 53328528793625) (lf 35738154827808) (lf 9445746397715736690848) (lf 3178813))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 1925327) (lf 7449960547)) (node (node (lf 5436219409) (lf 15302230116) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 50583441154116) (lf 2056439)) (node (node (lf 10805780631) (lf 688207) (lf 10805780631) (lf 10805780631)) (lf 828762948696850582) (lf 123709890977949) (lf 17248821441)) (node (lf 106113677893785) (lf 1630403) (lf 57731139264549) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 10201235480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 14832738501) (lf 15906676941)) (node (node (lf 1269907) (lf 105565330604086) (lf 1269907) (lf 1269907)) (lf 106114751783081) (lf 9076798001593970114710) (lf 8523800679)) (node (node (lf 14698143899) (lf 123159664394326) (lf 14698143899) (lf 14698143899)) (lf 864792845495992472) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 3615787041520735256611) (lf 125907571875973) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 112711552868493) (lf 1278036) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 1712209) (lf 140203773485287)) (node (node (lf 98966516678788) (lf 13893107776) (lf 98966516678788) (lf 98966516678788)) (lf 3557187619) (lf 5973385241) (lf 8523833451)) (node (lf 6375612447) (lf 69823350956087) (lf 436900847076180000) (lf 3195173)) (node (lf 55528894275589) (lf 44535120453701) (lf 9076870068535266394310) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 1277959) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 3837319124235667931144) (lf 9076870067985174806694)) (node (node (lf 918828892453707908) (lf 17046929534) (lf 918828892453707908) (lf 918828892453707908)) (lf 163834346455083) (lf 12396644407632502292496) (lf 17248936173)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 123709622509769) (lf 2056427)) (node (lf 6375858207) (lf 11732417495893667069982) (lf 123710025212113) (lf 3195179))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 647245) (lf 15638257833)) (node (node (lf 1433735) (lf 12081004596) (lf 1433735) (lf 1433735)) (lf 792728653582860428) (lf 5839151123) (lf 1007735)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 101167217918116) (lf 14698569883) (lf 572022031244836926)) (node (lf 53330676293649) (lf 140750441873584) (lf 6778806307) (lf 3326269))) (node (node (node (lf 1630343) (lf 10470227992) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 1679437) (lf 16040943843)) (node (node (lf 11879456905) (lf 12080144436) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 4353854988144777773126) (lf 2056403)) (node (node (lf 101715631349911) (lf 15034081376) (lf 101715631349911) (lf 101715631349911)) (lf 1107986125593821334) (lf 123160135041180) (lf 3227907)) (node (lf 106113677861009) (lf 55530505183301) (lf 486445941139456068) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277356552) (lf 15906480269) (lf 1957999)) (node (node (lf 10537345171) (lf 13893025846) (lf 10537345171) (lf 10537345171)) (lf 11879686313) (lf 48934106603545) (lf 7986667575)) (node (node (lf 121506840682651) (lf 126458870415456) (lf 121506840682651) (lf 121506840682651)) (lf 16845725851) (lf 140202833862815) (lf 3326223)) (node (lf 11476983971) (lf 1026932878448541828) (lf 4353927054535982596166) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 1409031) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 119311039013063) (lf 57731273498665)) (node (node (lf 647185) (lf 105564391079976) (lf 647185) (lf 647185)) (lf 11745452195) (lf 123709085556881) (lf 16040927409)) (node (node (lf 47832447049751) (lf 1695811) (lf 47832447049751) (lf 47832447049751)) (lf 1499315) (lf 123159866687688) (lf 7315628093)) (node (lf 14966595743) (lf 35738356260913) (lf 123709890961569) (lf 3244337))) (node (node (node (lf 13221601413) (lf 1695879) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 876635) (lf 128108474212521)) (node (node (lf 927837191354318982) (lf 1597612) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693858444) (lf 14698569875) (lf 1007715)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 53332555817045) (lf 1153061709118619870)) (node (lf 88521357631641) (lf 1153027619828400288) (lf 15504023779) (lf 3326271))) (node (node (node (lf 40134925950981) (lf 100065759117336) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 6241755205) (lf 1941613)) (node (node (lf 14027202705) (lf 13893009460) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 119311441748167) (lf 1728691)) (node (node (lf 101715631349897) (lf 17046683727) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719529) (lf 69825498701911) (lf 3293443)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 486445941139210276) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 12215091254) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 647239) (lf 13503516619794991923246)) (node (node (lf 12147990681) (lf 125356540198966) (lf 12147990681) (lf 12147990681)) (lf 106114751733905) (lf 5973401673) (lf 16577781975)) (node (node (lf 10805813389) (lf 139653412798566) (lf 10805813389) (lf 10805813389)) (lf 16778608794) (lf 8265145767599913156766) (lf 3326231)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 4353927053985891008550) (lf 3244397)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 128107668971721) (lf 7047258185)) (node (node (lf 647199) (lf 11274936360) (lf 647199) (lf 647199)) (lf 97318390292621) (lf 14027399313) (lf 17248886961)) (node (node (lf 100615582834835) (lf 1597524) (lf 100615582834835) (lf 100615582834835)) (lf 1466515) (lf 1794139) (lf 7248511036)) (node (lf 999887088878043286) (lf 35738289143856) (lf 8302034753247350751392) (lf 3195187))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 1794253) (lf 7449976939)) (node (node (lf 5435957257) (lf 1409108) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 414379549934633028) (lf 811059)) (node (node (lf 48380189523976) (lf 125357748158536) (lf 48380189523976) (lf 48380189523976)) (lf 531454995955236886) (lf 6510321741) (lf 17249067233)) (node (lf 123705863954585) (lf 680003) (lf 15504007331) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 14832771277) (lf 15906726117)) (node (node (lf 5570224147) (lf 125356405981236) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 9076798002144061571222) (lf 974951)) (node (node (lf 10537361555) (lf 15301640276) (lf 10537361555) (lf 10537361555)) (lf 106115288703129) (lf 69825364418591) (lf 3211529)) (node (lf 3422855203) (lf 97926681115943859833552900) (lf 8707908163813707907236) (lf 3227987))) (node (node (node (lf 95117487743109) (lf 13423050824) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289445) (lf 1695943) (lf 17114718439)) (node (node (lf 85772108710020) (lf 13087801408) (lf 85772108710020) (lf 85772108710020)) (lf 7084346957107568115856) (lf 53332287332377) (lf 1040507)) (node (lf 1302559) (lf 173727132655668) (lf 53332690051105) (lf 3293473)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 135805726941383) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 548871) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 8560226109437932765320) (lf 15638257893)) (node (node (lf 1302673) (lf 123156577386536) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 5839167571) (lf 1071986469257216176)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 3557179428) (lf 14832853203) (lf 572024230805094494)) (node (lf 53330676293663) (lf 141300197695665) (lf 9445746396616225063072) (lf 3195197))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 1794243) (lf 7449960491)) (node (node (lf 9731940489) (lf 15436447846) (lf 9731940489) (lf 9731940489)) (lf 11879702699) (lf 1761367) (lf 2023651)) (node (node (lf 10268893321) (lf 1695828) (lf 10268893321) (lf 10268893321)) (lf 1107986675685277862) (lf 123709890863261) (lf 141304291655872)) (node (lf 123705863938201) (lf 1728707) (lf 59930162520101) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 26940786647049) (lf 15906480325) (lf 15906676909)) (node (node (lf 1466515) (lf 12214362166) (lf 1466515) (lf 1466515)) (lf 11879702697) (lf 1777753) (lf 8523800663)) (node (node (lf 14698111123) (lf 125358687682646) (lf 14698111123) (lf 14698111123)) (lf 833265998702641304) (lf 123710025195735) (lf 3211535)) (node (lf 11208532131) (lf 125907840311429) (lf 1892455) (lf 3162463))) (node (node (node (lf 95118293049477) (lf 14362574934) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 98966516727940) (lf 12885590080) (lf 98966516727940) (lf 98966516727940)) (lf 3557187603) (lf 6510288969) (lf 8523833435)) (node (lf 2080595991) (lf 69823350956079) (lf 436900847076114464) (lf 3309861)) (node (lf 10773132748219717271556) (lf 40136939708425) (lf 9076870068535266394278) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c64aa84eb12a5 0x25ce27584ff1265 0x25d626486b90669 0x8cc2f486b70665) (w 0x1106220801892ef 0x25e631382470501 0x186449c82471129 0x7141d5497b8c16)) (q (w 0x70c0d980ae92fb 0x1c04381844492ff 0x84410f86329303 0x1d743ff878a9307) (w 0x2e44c2c09b05a6 0x9f41198894930f 0x262e1ad83ae9313 0x263600287530ea1))) (q (q (w 0x15124c7c2cd072d 0x1ff43e449918886 0x264e00284310e8e 0xcd24cac52d0971) (w 0xbec18e49978202 0x143a487469333 0x1d14400875e8e8f 0x16e23a4c0050136)) (q (w 0x12bc36841e583ca 0x266e1aa83a68b73 0xe624cec079055d 0x124068499f834a) (w 0x7e418d49a18276 0x2696376872e9347 0x25da4d3c65f0ba9 0x87c2ea49778dca)))) (q (q (q (w 0xf0c25d49a98cbe 0x26b611983329357 0x26be0dc81cd015d 0x26c647189991195) (w 0xeaa4d9c2e71161 0x22c447c89b585d6 0x26c646589b106ea 0x21dc0c581c1015d)) (q (w 0x26de414892f06da 0x8a44c449b98d86 0x193c38986af0bd2 0x1b9406680c50d4a) (w 0x24dc4d388b0819b 0x9524c4c1ef03f2 0x53c1ae49a783ce 0x22544d3827d04f6))) (q (q (w 0x2bc0c583731312 0xe740f782cd019a 0x26e447c83750636 0x1afc36189b10332) (w 0x19ec3338829125e 0xbec39886771272 0x33646589a511c6 0x1cba0a7c3750639)) (q (w 0x2fc15740cd819a 0x1cc01182ae9313 0x56c00c49b19052 0xdb24dcc37303da) (w 0x26e4145801902b6 0x262405789b100c6 0x1afc414892f121a 0x9ce13988b10d86))))) (q (q (q (q (w 0xeac0c580c1015d 0x62060c36d055e 0x57414584450102 0xdb41b582af02b6) (w 0x1b0c414892f121a 0x1e406849899162 0x2bc43b81bb1363 0x22c4414892f1312)) (q (w 0x9e445880c106ba 0x168c2f482730452 0x20a4497862d126e 0x9ce36188e30dca) (w 0x19543a087ff0fd9 0x1c540fb8453000a 0x26261ba87130636 0x262447c80c11161))) (q (q (w 0x43435785a90b56 0x8cc2dd83370bd2 0x209c13988950c66 0x1b94414892f1216) (w 0x238c46582fb1272 0x30637589330d86 0xdd447c89b70755 0xbec06081ef0636)) (q (w 0x30636188e31196 0x1cba139c1c7015d 0x19d433d86670182 0x1a3c34689a50cee) (w 0x30639880cd0d0a 0x33604d87530ecd 0xa0413c89831161 0x1d9e31689368ea7)))) (q (q (q (w 0x17a410385a30506 0x20a43a9822904aa 0x1d4e49c88e30dca 0x1b942f486b7066d) (w 0x42c2788134904f 0x3143a9835910ae 0x260e17988e30332 0x24d424c85130b39)) (q (w 0x42c2788135034a 0x1d4a4c4c933025e 0x1d4e179806906b2 0x260c3a9898910ad) (w 0x24cc179899b11f2 0x5541b6475391c6 0x1d524c4c8771307 0x26c02e875d0ffe))) (q (q (w 0xbc40da83ac9337 0x1d4c4c480ae936f 0x1d4e3618829125e 0x1a2c13081ef0ba9) (w 0x21da347c2cd0d1e 0x42c42b898981de 0x1d4c44a8233104e 0x199c39786eb1266)) (q (w 0x24e44d288e30cf6 0x30606087310cee 0xd6c4db82730759 0x184c44a427385e2) (w 0x24e4414892f04e6 0x1d4e309893884e7 0x269639886770182 0x238a4dbc1c9015d)))))) (q (q (q (q (q (w 0x232c1ba83531332 0x23e44d2889506b2 0x19ec33b80c104e6 0x5741b949b98e62) (w 0x1a44d38445015e 0x1754141827b08be 0xc6c0f789b30bb2 0x20a4497890d06ea)) (q (w 0xf8a4d9c6c30d7e 0x17642ea80f108be 0x26ca4ddc6bf0432 0x238c4dd88cb05f6) (w 0x19d433d890d0dda 0xc2419349b38cee 0x18244d9872e9377 0x23e44dc89a5112a))) (q (q (w 0x182c49b867b04e6 0x30439886771272 0x9ce29e84448183 0x8cc2f449a58a7e) (w 0x26e62a4871e9367 0x17fa4dec54f0af9 0x9824dfc5af0c46 0xe5a4e0c2330c26)) (q (w 0x20043e349c386fa 0x271604d84310ebe 0x9fa4e3c19302c1 0x272631783590432) (w 0x272e1ab8359111d 0x235a3b3c7671129 0x72c0a849cd8c56 0x24fc05749cf8a1a)))) (q (q (q (w 0x124c21149d19066 0x245e48b801893a7 0x27561ac835b1189 0x229a4ebc2111179) (w 0x9fc13e835905ce 0x1e1e400878693b3 0x276e10a862f04f9 0x277617382f11155)) (q (w 0xb8c108835504f1 0x27861f9860293bf 0x1a924f1c6eb09ad 0xbac4f2c4930e7a) (w 0x127c25d49e78cbe 0xf9a4f5c4e513d3 0x27b6211842108aa 0xc9a4f7c30b064d))) (q (q (w 0x77c11349f1840e 0x2ba113c2830502 0x11dc21149f385ba 0xc4419e49f588ea) (w 0x1b0c1a249f7847e 0x27ee12189f9867a 0xa9c15484670109 0x27f617d831e810b)) (q (w 0x27fe1dd83bd0841 0x1bb43964a018032 0x168c30585ca9407 0x8fc1888342940b) (w 0xb8c1088282940f 0x282e35e836c9413 0x1ac438a4a0d8682 0x1efe3fb87be941f))))) (q (q (q (q (w 0x9fa508c6770e59 0x1bb41a04a13848e 0x8441738282942b 0x28661058326942f) (w 0x9fa50dc5af0ba5 0xc5400c4a1d8412 0x8541414a1f862e 0xa2c1544a2185ce)) (q (w 0x289612180ae9447 0x289e14081df0505 0x28a6249850d0b3d 0x2832515c54f0e45) (w 0xdc2506c30f02aa 0x14d425e4a2d8516 0x28c636384d6945f 0x1cba519c155015d))) (q (q (w 0x165a51ac5630dd6 0xbc41d24a378926 0x28ee0aa81969473 0x5d251ec6310501) (w 0x1f1c2184a3f853e 0x290e14583689483 0x1372522c5b30ba9 0x197c2ee4a4787e6)) (q (w 0x28261aa8a089493 0x28ca525c73d0759 0xa241b54a338512 0x29344c180ae949b) (w 0x29463598714949f 0x240a529c0ef10d1 0x1a8a52ac1bd037e 0x1c8a52bc67b05be)))) (q (q (q (w 0x1c9252cc6ad0d66 0x1ca392c7270d4e 0x9f41a98023017e 0x1ae425d472784f6) (w 0x13ec52ec31d14b7 0x101c05b840494bf 0x298e24f84c894c3 0x29960c985250ae1)) (q (w 0x299e31b863d0b8d 0x29a61dd83c10bb5 0x29ae23a847b0d3d 0x1cd2536c6f70e25) (w 0xfd2537c36d0a4a 0x1d12538c3f90c52 0x168c2e44a739002 0x47c1f984d894eb))) (q (q (w 0x1d0c3e2843094ef 0x32c16180ae8e87 0xbd417080ae8587 0x17f4362872c85eb) (w 0x195c2d885d294f3 0x29f616f80ae94f7 0x134a53fc11b015d 0x2a0e2af8a818956)) (q (w 0x1a8c17a85670e65 0x135a542c6770dd2 0x62543c565023a 0x2ba544c221041a) (w 0x1eb2545c18f0196 0xe2c546c7630fee 0xbbc4c54a8f8136 0x148c0b04a91838e))))))) (q (q (q (q (q (q (w 0x19142224a9381ba 0xc3c1b64a9588c6 0x8cc30a8262952f 0x2a6e0c881609533) (w 0x2a762e486af0e25 0x2a7e01d803d066d 0x180a4d6c6e51359 0x16bc37783f30c42)) (q (w 0x2a8e08f83429543 0x4d24dbc1b7136d 0xf742ec4aa58202 0x15c2828136954f) (w 0x2aae04182ae9553 0x1d36218874d0f95 0x8fc19f47cb8fba 0x2ab631886a48fbb))) (q (q (w 0xe92557c14504f1 0x188c2ea4ab1859a 0x47c1a983409567 0x2ade31785d4956b) (w 0x1b5c4b74ab98d8a 0x2af602b813a9577 0xf0c25e4abf89f6 0x2b0e08f83409583)) (q (w 0x13cc562c3c90979 0x172c35a84ba958f 0x13dc0d281349593 0x2b3602482669597) (w 0x1362567c5770269 0x1b1c35e8ad1823e 0x2b562d185c695a7 0x136256bc49f096d)))) (q (q (q (w 0x10c256cc3f70a2a 0x1b6c47947c98f92 0x2b76092834295b7 0x175256fc0ef110d) (w 0x11842ed4ae18c3e 0xf6431585d295c7 0x2b9e24f84b895cb 0x179a574c247067d)) (q (w 0x1d7c04d4aeb8b46 0xba416c80ae8ebf 0x2bbe1f585ea95db 0x2bc608586e70669) (w 0x17aa579c22904c9 0x152426e4af5845a 0x2be635c84b895ef 0x193c2ed4afb863e))) (q (q (w 0x2bf625e87110786 0x27f256ac3c915a9 0x40c3a44aff83f2 0x1ac425c4b01820e) (w 0x111257ecafd1607 0xfcc54185fd0b6a 0x2c1e29a84b8960b 0xc9a584c06f0841)) (q (w 0x39c00c4b0b8d86 0x27ea587c0ed161b 0x1b2c3034b11954a 0x2c563838a969627) (w 0x104e26b841309b9 0xcda58bc4830811 0x1f3c2184b1985f6 0x2c761ba89089637))))) (q (q (q (q (w 0x314012814900e5 0x136c25585708293 0xd3c4fd4b1f89b2 0x1ba433b85fc93f7) (w 0x1d663fe87589643 0xa02591c103026d 0x42c09b4b2580de 0x1ede3fe87b6964f)) (q (w 0x1d063ff87410009 0x131a594c6f70e45 0xc722a5c4a50a96 0x7bc4fe4b2b94a2) (w 0x2cbe14581ec965b 0x1a0a598c6490525 0x135a599c5af0b62 0xc7259ac1010a92))) (q (q (w 0x16bc5904af995f2 0x2ce637b8714966f 0x150a59dc6ad0639 0x126a2a1c547086e) (w 0x1a74350862b08ae 0x15022a3c0af0cf6 0x132a59ec435087e 0x1ac425b4b3f893e)) (q (w 0x1a8a5a1c7151683 0x17525a2c47b08ea 0x26425a3c6570b62 0x1af439849918872) (w 0x1a406847318e66 0x159c41b80ae8e67 0x13942ce84790ac6 0x4740574b4989be)))) (q (q (q (w 0x21e01580869697 0x1cba4f9c2ef13e5 0xbec18d4b4d8e0a 0xbd42b38730969f) (w 0x1d4e3a9889496a3 0x2d4e1dd83bd0835 0x1d4c30e86111145 0x2d562c387308ea7)) (q (w 0x2a125abc15505e9 0x2a1633b873b16aa 0x2d5602280470c09 0x11d421e86650d35) (w 0x1cec5aa8a850866 0x2c825acc6770dd2 0x2d6454285af08ee 0x1ba433b862516aa))) (q (q (w 0x115c4c0872e950b 0x1cec37585630b3a 0x136c33389b89303 0x1bbc1f985af0bfa) (w 0x117422b841a96ab 0x19fc5a584da96b3 0x2c142228587092a 0xfcc5418b590846)) (q (w 0x2aea33fc50d0dde 0x72c2a14a838daa 0x19042224abb837a 0x2c1635186a508c6) (w 0xea25a5c243067d 0x18b42ee4b5b86a2 0xcfc08d8a2496bb 0x118c2eb4a258682)))))) (q (q (q (q (q (w 0x47c26b4b5f88ba 0x1a0c3238ab696c3 0x1a9434f87370592 0x124c10a865f13b6) (w 0x241c30589dd120a 0x2404428806f0cfe 0x13d427284fd1206 0x22ac40e88fd11ee)) (q (w 0x16bc2eb46478c12 0x193c2ee45d7842a 0xf0c48287110cff 0x12f40f785c30d62) (w 0x182429689fd0972 0x1caa2e1c8dd0c8e 0x111421286410b22 0x14f4375856300de))) (q (q (w 0x13f4481890110a2 0x12e426f84f509ca 0x21c42e389090786 0x1bd435786b10dee) (w 0x23f447b852d0e22 0x164631884630c9e 0x22ac2c8865f1209 0x191e08c84d68b23)) (q (w 0x171455bc6b10e21 0x13d44fe84bd0972 0x5b450f837096c7 0xa341568b6580fe) (w 0x21c429f853d088a 0x23f447b89fd03de 0xf0c2ee4b67903a 0x13d45b184bd120a)))) (q (q (q (w 0x11125b4c9fd03de 0x14fc29e8b6b8e0e 0x21c45b4890316ce 0x22ac47e88f70a5a) (w 0x18c446e85c30b22 0x176c22e8b6a8b23 0x7e43628521120a 0x23dc4fe8b6703de)) (q (w 0x7e418f45c391fa 0x170e2e188aa96cf 0x118c438865904e5 0x22ac47e88f70b86) (w 0xf543d887b884e7 0x1c4400284510ea2 0x12f425c86b10946 0x2d8c4fe81f103ee))) (q (q (w 0x14b4139890309ea 0x237447a881b07f6 0x12da139c591111e 0xeaa2c8c49f09ca) (w 0x20ec4b485470362 0x2d144f384970a86 0xbac32f862b0d4a 0x141c518872e8a8f)) (q (w 0x268a2e1c6eb0ac6 0x19ec3984a3185f6 0x16262c489af16d3 0x1a824c0c5071301) (w 0xd7a5b6c6750cb2 0x7141d7859d0a1a 0x11e45a2887b0c62 0x21fa5b7c49305d6))))) (q (q (q (q (w 0x2db44d285891302 0x2d224c0c2eb0926 0x27405388051576 0x158c48d4b4989fa) (w 0x124c2c489810b3a 0x260626f84e51692 0x29d25a4c1990755 0x193c44488bd03f2)) (q (w 0x1a8430486310c56 0x2d4445a88af160a 0x22bc29e89a50cea 0x21ac24988b51022) (w 0x1a8a542ca85117e 0x220a5a8c6250cee 0x1ac438885c512fa 0x14b457d84b9097a))) (q (q (w 0xbac2ba87190a8e 0xc645b789810e7a 0x1cf454284930e7a 0x159417a83aa8a8f) (w 0x2b9c45c85070b3a 0x1cf4296886b038a 0x260645a88110926 0x18ac4448aff1179)) (q (w 0x159417a8b050c62 0x212c55d859d0a3a 0x137c27284fd1172 0x204445a88a91302) (w 0x2606249873d115e 0x17d4542ca1f0da1 0x10fc28f85210bf2 0xa9403b854504fa)))) (q (q (q (w 0x1b434180d100f2 0x118c04e80a1039a 0x2d4c1f38424854b 0x17cc2fb8a848beb) (w 0x2c141fc851f0a42 0x17ce35183bd008e 0x107a1f3c3bb07cd 0x17d428383e70be6)) (q (w 0x124c31886a508c6 0x141c09681968be7 0xd6c4d780af0b3a 0xa0c291851d0592) (w 0x341098b0504fa 0xa942f98009000e 0x1a9435189e70cb2 0xbac18c8b6f0c62))) (q (q (w 0xeaa152c73d0926 0xb1c1b7458f8b1e 0x148c28e859d135e 0x163c5a98b050a42) (w 0x104249873d0d46 0x2dbc1758631054a 0x1512152c3190e7a 0x163e068846500f2)) (q (w 0xeaa2f9cb531609 0x17d6175873d1576 0xe9a2fbc6610d41 0x1cf418c85f986be) (w 0x260415285f505d6 0xbec19942a58a8e 0x26061ad83a48a8f 0x26c24f3cabb05e2)))))))) (q (q (q (q (q (q (q (w 0x1b6c47549b1892e 0x10ec2a04a858db2 0x148c1b64b058866 0x28cc1554b538a42) (w 0x2dc60a683a496df 0x2dce27a84e512b9 0x15025bac2fb1359 0x287c5214b7788c6)) (q (w 0x39c0b580ed0032 0x20fa521cb3d0a86 0x7bc0fc82af0cbe 0x2064406817313fa) (w 0x279c2a182eb1486 0x2d7c2a049e7854a 0x287c0f785b316a6 0x39c07689fd0032))) (q (q (w 0x150c5b188bd0c56 0x14b445d8811167a 0x279e15289e71152 0x2182521c1f91179) (w 0x2b6a5afc4f509fa 0x7044d84adb8daa 0x193c3884b7985d6 0x7bc35882af16f7)) (q (w 0x14b40b98afb0972 0xdbc364836896fb 0x150c5af8b7c86df 0x29e633b8a7896ff) (w 0x2dfa5c0c1ef15f5 0x18ac2ee4b7f85d6 0x1c4432785c5117a 0x12e425e86b10786)))) (q (q (q (w 0x2d7c45489fd03de 0x14b415289e716fe 0x279e26285ea854b 0x26a3b1c7f70ec5) (w 0x2dfe1c48a8d951a 0xdbc587c28b161d 0x15125c1c0af02aa 0x136a5c2c4330876)) (q (w 0x1df25c3c6ef07e6 0x1b0426d477d9002 0x1044e744d589aa 0x19f439644db8086) (w 0x2dee5bd82aa939f 0x2e2600a800d01f5 0x5541b7828d134a 0x2e2e17482d9015e))) (q (q (w 0x9ca5c6c4fd108d 0x2d8c4824273854a 0x2e3e27c8b7c854b 0xb6c5c14b918a86) (w 0x2cf45c88b8385da 0x2e462a1881d160a 0x1dc63ae87ff0ee1 0x150a5c9c09b0352)) (q (w 0x8bc5804b9596fa 0x7c409d82650346 0x277444780571552 0x17743048b95059a) (w 0xf0c1e587110c9e 0x12f448281ef0d62 0x214456389fd160e 0x23e448184f91722))))) (q (q (q (q (w 0x206c47a88fb11ba 0x7725c8c2730a5a 0x13d449a4b978456 0x9cc5ca8b9989f2) (w 0x16bc3778606972b 0x1c1437587349737 0x20dc2a484d4973b 0x2e441758b94973f)) (q (w 0x15ec1fe84c69723 0x1d443d887e8972b 0x128c25080050aba 0x2bec25c81f703e2) (w 0x1dc63b8809a9743 0x2e8e39c86770d39 0x8cc2f486370861 0x187c3d888bf0f9e))) (q (q (w 0xf1400285dd0ea2 0x1ad425184a10786 0x12f40f781f703e2 0x22b440789fd160e) (w 0x2d8c45e86db1166 0x2e523a8c61d0c9e 0x1f3e24f85910a9e 0x1cb23a8c7511111)) (q (w 0xdb436183151662 0x1ce417a815506de 0x1d425d2c70505c2 0x1c4432785dd0c5a) (w 0x2d8c45e8b070d62 0xf0c4fe81ef1162 0x2e6445d88a9097a 0x1d46139852d1722)))) (q (q (q (w 0xab25c8c4f91701 0x1c1c5b28b910cb2 0x23e443889a5051a 0x14b447b88fd103a) (w 0xeaa5c8c75104e6 0x2e9e1758b998e7a 0xa343838b650555 0x12844c94ba9934a)) (q (w 0x12e40fb81f10946 0x17d43a84bab95f6 0x19645d445f59722 0x239c47089a51032) (w 0x12f41e28baa9753 0x20b441189a50c6a 0xb8c5c5880d104a 0x2a7c2968319171e))) (q (q (w 0x2e3e36d82fb09f2 0x2aa45d6c62d1131 0x2bf25d7c3c91296 0x2ebc08084dd0d7e) (w 0x250c4a5864f0bba 0x127c1e183c90e22 0x12f40f7849d0d62 0x11dc42d8afb0972)) (q (w 0x14b427c8b8f08f2 0x2d945c082a695fb 0x2e2c4d2828d0e0e 0x215c414890d09fa) (w 0x14b418c8afd125e 0x18b41af83ae95fb 0xa244d74b658e7a 0x17741758b650552)))))) (q (q (q (q (q (w 0xf2438888830c9e 0x12f40f786b10786 0x21dc4048afb0972 0x2bf45c28319171a) (w 0x17d413987511722 0x2e2c5d449af8a5a 0x26bc40c88e710de 0x1d4418c85f51722)) (q (w 0x26be361836a8beb 0x2a1a57ecba50755 0x1b3c57388b90a12 0xea41b6835f0d86) (w 0x2e6417a89dd02aa 0x204429683190e0e 0x71413988b109f2 0x1cf445a88af134a))) (q (q (w 0x21ac2fa88ab0ea2 0x9c2c742738bea 0x1504157801908ae 0xa2c54a816702ae) (w 0xdb45a982ed00f2 0xc3c3828a4f06d6 0x20741398b05167a 0x24140fc8afa8b1f)) (q (w 0xda422e82950bb6 0x1b1429081550a82 0xb6c4478a4f015e 0x193c5be89dd05da) (w 0x2074582852d0e22 0x242437b890309ea 0x1486139830f0b1e 0xe941a88b5f15f5)))) (q (q (q (w 0x14b455581ef02e2 0xc3c5a9854108c6 0xd441d2417185d6 0x9ca2facabb0b1f) (w 0x218a0b8c52102e2 0x1cb2290c84903f2 0x1cdc39647518cea 0x1c1c146836a950f)) (q (w 0x269459ec30f160b 0x9cc0b888fd11ee 0x25f639e897c96cb 0xc3c02180450679) (w 0x13525c2c0af16fb 0xbac4be4b8b823e 0x21c40b8c17116ca 0x2aec1a88a4a92fb))) (q (q (w 0x1bb41a34a4b8a86 0x2d960218045108a 0x211c5c7c4fd15f5 0x118c23282af03de) (w 0x14b41878b530a8a 0x49c1a04a4b9496 0x13f442f4b918de6 0xbac5254ba589ca)) (q (w 0x5c6139817112fa 0x176a4becabb16b5 0x1b1454a854108ba 0xc3c54b836f16a6) (w 0x2e3c0f781f9117a 0xd3c0e281671112 0x22d445783a70756 0x292e296897d1096))))) (q (q (q (q (w 0x18ac30f812715b1 0x1bcc25c849d05ea 0x118c2ee8ae71172 0x2044457854108ba) (w 0x22f40f784fd116a 0x14b44258b8f03f2 0x26945ab8b14952b 0x22bc1878b53152a)) (q (w 0x292c4be88b51022 0xea40d88b8492fb 0x22241a782ef05ba 0x25f645a8a4b12fa) (w 0x7040d88b11015d 0x292e1a783a50332 0x1c7c55dc54909a5 0x230456cc51507ee))) (q (q (w 0x18dc39c862b0c3e 0x1be424e86ab0e22 0x22e43798bab0972 0x117423185dd15ce) (w 0x22b44078541088e 0x22d440888af1166 0x7e445e81ef09fa 0x1cf4296884b171e)) (q (w 0xc3c5a98a4b1112 0x20442fa884b09fa 0x28322fac97d116a 0x22d41cf82f50236) (w 0x25f62fa897d1022 0x2d4c54a82f11111 0x17d62fa897d061e 0x17d44d2816b1629)))) (q (q (q (w 0x21a2fac8b5115e 0x21aa043c73308ca 0x9cc0b888ab0bea 0x1e443fb877482e3) (w 0x11962868a3684e7 0x19bc3e388010fe5 0x1ac4d845f58862 0x1fc1458b0c8f23)) (q (w 0xdaa3e3c2af0552 0x28fc1b7497d8e0e 0x198432c844502b2 0x5d451982a6934b) (w 0xdac0ac8b6a9363 0xa7c506ca1f06de 0x2c3c1554a3380fe 0x2dbc0ba4a3780f2))) (q (q (w 0x1fc14d8a0c947f 0x1f1c51b8a3f0106 0x28de145836a8f8f 0x5c43e3c9a50f8d) (w 0x269640e88fd11ee 0x55c1538a890549 0x2bc144836f02ca 0x29540dd81af0a6a)) (q (w 0x207447e88f7134a 0xbb416d80ae854b 0xa9447b8b82934b 0x2832152c8fd103a) (w 0x2836041829700fe 0xdb2152c2a511b9 0x111450f81570e12 0xa2c146807f0032))))))) (q (q (q (q (q (q (w 0x287e1548aab055e 0x1114012845901a1 0x5640ab864501f6 0x26c64d88175054e) (w 0x2c1a519c0831465 0x240c51fc535156e 0xa9c4d8828912fe 0x7bc50f864f1466)) (q (w 0x23dc0b8831913fa 0x214427e881d11fa 0x5d40aa89a49497 0x2a5640e88fd1513) (w 0x14d42be83831741 0x96c4818b010666 0x223c4bf805103e2 0x23d440d82e705b6))) (q (q (w 0xbec40e88fd11f6 0x41c085801d0332 0x1b6c09d813513fa 0x283454a819909fa) (w 0x23f447b81711496 0x1652525c851103a 0x2a562b184930a0e 0x21c446e82a51495)) (q (w 0x5c43e38870854b 0x292e40e88fd11ee 0x2ade2e486b7063d 0xa24222808316f5) (w 0x2bc37a87090e0e 0x6ec0d78535149e 0x207447e88f714aa 0x292c1528871061e)))) (q (q (q (w 0x1ffc3f686549497 0x3ea3e2c4310f8a 0x1fb60ba803102ae 0x26c650f8a331361) (w 0xa6c222815906d1 0x2cf44d887ed0106 0x4941a047ed861e 0xc643f688709467)) (q (w 0x207447e88f702e2 0x1c4252aca4b054a 0x58c1b64b0d8dee 0x193c58689090e0a) (w 0x23dc5c781ef143e 0xc3c52a881d11fa 0xa94525885110e2 0x292e35b85c8943f))) (q (q (w 0x594587c6610555 0xa243848369088a 0x240c0e1897f149e 0xc3c59e8a1f0a6a) (w 0xa9440e88fd11ee 0x17fa1b4c87114aa 0xd8c19f4a1f8d8a 0x293c16b82c10d7a)) (q (w 0x2a2252ac30f015e 0x5c440e8369141a 0x283643888f711fa 0x1af419f8147068d) (w 0x2bc1878a4f0582 0xa9440e88fd035e 0x51e1b48a0d0196 0xd041a3826f06c5))))) (q (q (q (q (w 0x293c52a86bd031a 0xc640a380cb061e 0xda4152881d11fa 0x2bea0a3c871141a) (w 0x173a137c53509ea 0xf2420242a58792 0x28360f7826e86d3 0x7bc0fc8a691245)) (q (w 0x29a630f85fc94ab 0x2c343278a5504dd 0x247c49588930a6a 0xe941ad81710f8e) (w 0x14d438847c7828e 0xeac39c87c694ab 0x14d45b147c7828e 0xeac39e87c69513))) (q (q (w 0x53426a47c7828e 0x250c19b83a50202 0x25344a887cf0466 0x18ac30f8739125e) (w 0x252c32f8a6b0d42 0x11ec4c088991512 0xbec23b847508f2 0x251c27a86db0a6a)) (q (w 0x29ae1e484068f9f 0x1f3c544c73d0b35 0x239a3e7c47508f2 0x5c43e387cf0b1e) (w 0x2cb44d847c7828e 0x1f3e18c8b890632 0x23844768a0d1361 0x1f1c0b887cf0632)))) (q (q (q (w 0x1f3c5cc81468f9f 0x1d163a280048f9f 0x176a4d8c2450595 0x36c26e8a0d8d7e) (w 0x252c145807f0032 0x193c2e282a9055e 0x127c1e18a551286 0x2c1c25e849d0d62)) (q (w 0x11dc48984790a6a 0x2a244a34b1183de 0x216c27e89fd1622 0x1f3c23c847511ce) (w 0x1f3e3e3814702e2 0x5c418c8b890fd9 0x2b623e7c7cf0f8e 0x1bcc31b862b0c3e))) (q (q (w 0xe1a3f6cbab0bba 0x7dc3a34a8d951a 0x1cd256cc2ff05fa 0x2d5e3768b158e0a) (w 0x251a588cb1104dd 0x51c1d58b110e7a 0x1f1c3e7885b09fa 0x1f3e39c83aa8f8f)) (q (w 0x221a514c73d1451 0x2c460a387c70f9e 0x22125adc6db10dd 0x182430f86371366) (w 0xf0c22885dd1756 0x295458384bd0d6a 0x197c5cc88810a6a 0x27f40f781f91106)))))) (q (q (q (q (q (w 0x21e443988070dee 0x14539876896c7 0x1d8e3b1809a94e7 0x21bc4c08b6310d1) (w 0x28a44404b6b96b6 0x2dbe27a84f910ee 0x2daa584c3f31611 0x51c0b88b1116de)) (q (w 0x163e0a3858f0f8e 0x2c4629a8b991101 0xf0c2e28b5d1105 0x2c4458684bd0c9e) (w 0x1f3c4438b6310d2 0x1322588c9fd03de 0x2dae24f8b638216 0x2dbe37783f30bf9))) (q (q (w 0x21bc3e38b11028d 0x1f1c5c687c716b6 0x1fb44414b118b1e 0x193c22883c310fe) (w 0x127424f81ef03f2 0x2c1c1378a55097a 0x21d439e88810a6a 0x1bdc43c8873100e)) (q (w 0x21a43e788870daa 0xd3c1d5858f0f8e 0x2e345888147074a 0x1f1c43d87c70b1e) (w 0x163e5818714828f 0xeb23e3c5a30bd1 0x11e453247ed8e72 0x5ae0b58a9294cb)))) (q (q (q (w 0x2cc20a4c0410291 0x10403a4a93858e 0x4b6021812c80eb 0x9421fbc3bd07ed) (w 0x11ec3414251808a 0xfd61de83f48d07 0x15ba1fcc3bd07f1 0x11e42b9456f88f2)) (q (w 0x7961e081e48ae7 0xf821f2c3bb07c9 0xefc25843e18776 0x15c623c85708963) (w 0x9524b8cb7312e1 0x1141264255808a 0x93e022824e849b 0x269a129c04504a5))) (q (q (w 0x10c09449a7858a 0x4ae021812a8253 0x1ca24dc4750935 0x10403840738082) (w 0xf8e1dd83e280e3 0x2a2a588c30b1431 0x11ec1614a8b88f2 0x2cc623d8b328587)) (q (w 0x452089c03b0225 0x11b424341158076 0xfb601f83ec890f 0xfc21f7c03f07dd) (w 0xe402c43f1807e 0x16e01c805a80b3 0xf4a02ec03900b9 0xecc1eb43d38766))))) (q (q (q (q (w 0x156e238855a87af 0x15722acc4710ab1 0x11cc337455d88e2 0xf561d983d48cdf) (w 0x19c2242c46d0909 0xee42d6467188e6 0x12a61db84a88b5b 0x44211dc03d0475)) (q (w 0xf411c41118076 0x8f601e823c8473 0x27224bdc61712f5 0x18b451049c980de) (w 0x29361878a4c9443 0x29d2538c3bd14e1 0x72c5144a758c16 0x175e31185d69453))) (q (q (w 0x4ea3e7c2eb0f9d 0x139c5b54b3389fa 0x266e01c899a96b7 0x29ba4f6c9ff13d9) (w 0x139457349ff8e12 0x17d623985f494df 0x293a2c4c73d0b11 0xec5804a4f861e)) (q (w 0x17ce5a285f29603 0x2bf2512c3531449 0x18845aa47cf8f9e 0x2d562748b9495fb) (w 0x123a5c74b0009 0x1d8404d40058e9e 0x1d763ae809a8e9f 0xc1204dc7650135)))) (q (q (q (w 0x1e6418247618f2e 0xc163cd83048ecb 0x12a2218c7cd0861 0x1f6c25447978fb2) (w 0x12a63eb84a88f33 0x1f7a2d6c7eb0b59 0x1ffc3ae479b8ffe 0x1e7e400879e8ebb)) (q (w 0x1d123dac8010f69 0x200452047459002 0x1d8640087608f9b 0x1daa3dec7fd0f79) (w 0x1ff43c1476b8ffa 0x12a63fe84a88f07 0x1fc22d6c7fd0b59 0x1fdc3a547d78fee))) (q (q (w 0x1f063f387c08e97 0x123bbc7e70eed 0x1f9c04d40058fce 0x10c63f384308137) (w 0x1dba3adc7b10eb5 0x1ec43bc476f8f62 0x1e563d887948ef3 0x1eba3d3c7b10f4d)) (q (w 0xf0400c47af8f62 0xeee1dd80188783 0x6221ac4350031 0xec400c43bf877e) (w 0xef61de80188763 0x6221fc43f0031 0x244400c47b19042 0x1f6e48980188fb3))))))))) (q (q (q (q (q (q (q (q (w 0x623efc90d0031 0x224c00c47e7915e 0x1fc649580188fd7 0x623fbc9230031) (w 0x249c00c47fd90ea 0x200648d80188fff 0x62410c8c90031 0x238400c487591ee)) (q (w 0x215642a80189127 0x111200cc91f0031 0x342224015802a 0x5e00b8444801b) (w 0xfb2222c8250889 0xed41f743ed876a 0xfc61da83f087df 0xfba1f6c46f07d9))) (q (q (w 0x11bc1f843ef88de 0x1f6e41787da87e3 0xfd21fbc47707ed 0x11dc1fc43f588ee) (w 0x209602289a687f3 0xef21d8c8230761 0xdc3d843bd808e 0x1f6641687d88f63)) (q (w 0x29c2222c82f0889 0x20a43ef48af88ee 0x1f9e40887e68fbf 0x1fc23f5c80d0fd5) (w 0x20fc3fb47f1908a 0x1ff640487fc8fef 0x20023ffc8410ffd 0x20cc48b4801906e)))) (q (q (q (w 0x208640a88209013 0x224a419c81d10e9 0x201442a48759032 0x6641d801890ab) (w 0x1f3a449c6e716b5 0x5441947cf8e72 0x3447e828b051a 0x802464c8fd051a)) (q (w 0x1d1c3bd87c90ca6 0x1f6c05748e18e82 0x202247bc2890516 0xa34006890d802a) (w 0x10fa488c93f0516 0x1afc302491382be 0xbec19a46018c02 0x21a40fc8882922f))) (q (q (w 0x247e18a83709237 0x2bc491c15506dd 0x26342d386ba924f 0x153c58d874d0f2e) (w 0x1b0c505492b8a9a 0xb641748926934f 0x17e02f80d0924f 0xc3c505c70506d5)) (q (w 0xbf417f87469483 0x5643848a9694e3 0xc5c18a843e96d7 0x135c37783f696e7) (w 0x13fc42b4b7b89aa 0x157c2954b838a06 0x250a5c4c70902be 0x1c242954b8d89d6))))) (q (q (q (q (w 0x24bc27f89468a57 0x2e365c68946972b 0x2e664a3850310b5 0x2e8618b8b050029) (w 0x25f6145897d002d 0x1bc41b5828b049d 0xc3c19e83410d7a 0x26061718980867b)) (q (w 0xb64576811b0679 0x2ea61a88981074a 0x8fc0f686bf067d 0x2eae187828b040a) (w 0x2ebe1d887d90e91 0x2ec633e85b50c99 0x2e45d9c0cd0fd1 0x1c540be85190ab2))) (q (q (w 0x1bdc5948399072e 0x126439b86a4976b 0x2ee603c82a6976f 0x2eee4b28619113d) (w 0x19f6374867d0bf9 0x17642ea845f07c5 0x2efe1e584bc977b 0x15f25e0c22b1601)) (q (w 0x8bc5e04bc38a92 0x243600b890c9783 0x2f1600b80150ff9 0x1f9a5e3c6cb09a5) (w 0x13525e4c015002e 0x5c1df4bcb87d2 0x135c02384ab095a 0x344194bcd89aa)))) (q (q (q (w 0x20825e7c017002a 0x2f4600b8015001a 0x2f225e9c4a30971 0x40c06c4bc9801a) (w 0x12c1314bd58946 0x4d40288b0097af 0x2c4c26e4bd98276 0x1440d1813a9627)) (q (w 0x15342a989c497b7 0x2f7e1e48ac897bb 0x168c2f54be18c36 0x2f8e37282330c1e) (w 0x2f963a787bd07dd 0x2f72515c6df1455 0x172a5f3c48308fe 0x5443a4be98792))) (q (q (w 0x2fae4738017001a 0x2f425f6c1a51101 0x1d0c3e84bd1919e 0x183c2e44bef890a) (w 0xe043a74bf18b46 0x199c2fe4bf386fe 0xe409b4bf587d2 0x345e24bf78076)) (q (w 0x2f3e47e8bce978b 0x2fe61148101068d 0x174a486c00d1219 0x12e25fdc3d90c42) (w 0x16025fec4a10a5e 0x37407d4bff88fa 0x300e0c881749803 0x3400b80150fd5)))))) (q (q (q (q (q (w 0xee435d4c059132 0x11c438f4c07876e 0x1dc40d64c0988e6 0x5ec0be87229817) (w 0x12ec22783d4981b 0x1ecc3a284a30972 0x452607c75d0ebe 0x29ce24f84a314e6)) (q (w 0x304625085190971 0x304e0cd81850269 0x305616881a10735 0x98260bc7e10ab1) (w 0xecc25d4c19859a 0x30442ac4c1b876e 0x1e0260fc723183b 0x308e0108c218e8a))) (q (q (w 0x309625c844f0975 0x114425e4c278f9a 0x11b423885809853 0xefc1e086d09857) (w 0x30be025813a985b 0x30c622584490979 0x30ce01d80390271 0x15f261ac5ab0bd5)) (q (w 0x15c1314c378a5e 0x22ec10f89649873 0x3ac07988549877 0x98400e8264987b) (w 0x1440d0813a987f 0x7dc3a38bf29883 0x4d2621c2fd05fe 0x311e0ce8c458306)))) (q (q (q (w 0x31261838349064d 0x2ada625c1f30b91 0xe0c3af4c4d83f2 0x1b6c4614c4f870a) (w 0x314e0d2839c98a3 0x166a62ac1010681 0x1b645314c578926 0x316e246859a98b3)) (q (w 0x243262ec3c30bb5 0xd2419f490d927e 0x31863768c5f860e 0x11a25fccbf904c9) (w 0x8f41324c638106 0x99c0ea826498cb 0x12c0fd826698cf 0x31ae2b1873098d3))) (q (q (w 0x4e2636c3ed0bd5 0x6843a74bf997f2 0x31c63bd820298df 0x31ce1998bc10669) (w 0x1b42523c6ef148d 0x20f44e24c758956 0x271263bc9491242 0x31e6459880f115a)) (q (w 0x31ee5fb8c1b1389 0x31f62d786210ba9 0x193c3878ac10bb5 0x312e2d38c4a98ff) (w 0x4ec25e804b07a9 0x2a7c40b4c81957e 0xedc1d984b6953f 0x11b4238857a9907))))) (q (q (q (q (w 0x1f9c075886a990b 0x88c10f820f190f 0x1022645c3271913 0x3cc00c4c8d80ae) (w 0x14ea647c88101d6 0x1414498453b8f96 0x67408381388f97 0x259439b896c9923)) (q (w 0xb440d0839c9927 0x325e25084b6992b 0x99264cc0b90275 0x2240498c9b85aa) (w 0x1e544c68039007a 0x1e4c16a47959636 0x319a64fc09b193b 0x26c3a2879305aa))) (q (q (w 0x7ec5644ca18ebe 0x87c1934ca387a2 0x16dc12485fe994b 0x32a63128ca78de2) (w 0x32ae167837f072d 0x2ce2656c32f04c9 0xbac0a34caf8a6a 0x1f242d387469963)) (q (w 0x3ac07987d89967 0x984114833e996b 0x19d4380872a996f 0x31c63a08c709973) (w 0x2afa65dc6b50bd5 0x171a65ecaa902f2 0xad42fa4cbf8b4a 0x330e10182629983)))) (q (q (q (w 0x331615d82b504c1 0xf52663c4a30d75 0x3ac4044cc98f72 0xc941574ccb81e6) (w 0x5e40c2857c999b 0x334625184ba999f 0x31aa669c2e91339 0x16bc4d44c6b8e6e)) (q (w 0x221407587fe99ab 0x336629a871499af 0x336e49a83f312b9 0x105e2cd84170b31) (w 0x2c1a66ec4f7160d 0x139c5734cdf893e 0x27a627389e895cf 0x338643780f310e9))) (q (q (w 0x335e44280f319ad 0x26a2671c5330e29 0x1ad425b4ce58b66 0x87c5244ce78b8e) (w 0x33ae164824c99d3 0x1c7a676c2eb075d 0x2fd636f84c717ea 0x33be36f854f0e3d)) (q (w 0x33c61be86e10e45 0x8cc1324cf38dee 0x1cdc376875099eb 0x12442fb4cf78e0e) (w 0xc0c3a245f785da 0x4143a44cf98602 0xc4c1dd4cfb8212 0xd341a14cfd8622))))))) (q (q (q (q (q (q (w 0x92c53f4cff860e 0x29fe1a8833f0682 0x1092680c6b30e41 0x63409444258926) (w 0x34160fc85ca9a07 0x341e1f687bd0f91 0x26ea684c30f0681 0xbcc53e4d0b8422)) (q (w 0xa4e0f3829285e7 0x29f618b815706d9 0xc7a51bc315146d 0xb141494d0d83fa) (w 0x343e24584688527 0x34463a287bb07d9 0xdec689c19f0731 0x345e2d786029a2b))) (q (q (w 0x3e607c800901fd 0x1ee207fc1a50735 0x179a68cc3d5131a 0xd41f14d1b87d6) (w 0x1ae43558c729a3b 0x348612f813a9a3f 0x13225f8c1f917e1 0x42c2768af10d72)) (q (w 0x348e37f871e89db 0x2712692c10109a9 0x3540884d278dfe 0x34ae1e68a709a53) (w 0x349a696c49f098d 0x34742e94d278dfa 0x2c7c3678b909a3b 0x15242c04b1f89b2)))) (q (q (q (w 0x65406d81289a5f 0x2b42698c4d909a6 0x2c1a699c6cb0d7e 0x8a42f64d35893a) (w 0x94018827e9a6f 0xc8456c831c9a73 0xdfc1c089c49a77 0x34fe0fc82609a7b)) (q (w 0xc6a6a0c2290bdd 0x29c418e4d439496 0x69c1ce4d458e9e 0x6641d24d4785a2) (w 0xccc12c831a9a93 0x353629887c89a97 0x353e38a871308a6 0x352e17d8d4b072d))) (q (q (w 0x35461be86e10a8d 0xcda6a9c4491389 0x32b409c4d5599f2 0x355e1f58b3e995b) (w 0x264a6acc6e50216 0x132a6adc65103e6 0x33e43af4d5d8d72 0x358629a857c9abf)) (q (w 0x35960d28d6389ee 0x1d26117822b0e91 0x33726b3c3eb0999 0x1572507c535141e) (w 0x1a726b4c74d0fca 0xf2452f4d6b85ce 0x35be1f584c69adb 0x131a6b8c2330bd9))))) (q (q (q (q (w 0x2cc2c04cbb9976 0x1ba43964d73816e 0x1cdc3954d758cee 0x187c59b4d778ac6) (w 0x197c10a85d4966f 0x33ac5b74d798b5e 0x2ba6bdc5af1542 0xb9c5554d7d8362)) (q (w 0xbc41aa827a9aff 0x35f60e08d7c9b03 0x1d1a66ac61f19a9 0x7e41694d8383ea) (w 0xc6c35b85ca9b0b 0x362635b89a29b0f 0x91c3788353067d 0xad415885e89b17))) (q (q (w 0x2f40c3874e9b1b 0x363e15985830afa 0x284a6c8c37d1651 0x1a043964a1386a6) (w 0x1d043d983d29b27 0x29fe3788a7e9b2b 0x364a6cbc6b30e25 0x46c1a24d938dd2)) (q (w 0xd6c17782dd015e 0xd162d28cb285df 0x1f243cb86fd0d75 0x12ec35a85c68f2f) (w 0x1be432887129967 0x7e417f831e9b33 0x367639c83a69b37 0x27ba6cfcb030e21)))) (q (q (q (w 0x119c5714da1841e 0x1c0c3758c7488cf 0x1ac463f8cd895c7 0x31d629a8b071b3e) (w 0x368e02b85010275 0x1bbc31483f30c09 0x934378824e8c0b 0x21ee43d8bc49b4b)) (q (w 0x180a5e2c30906d9 0x16bc10d8209077a 0x2b761898adc9b4f 0x31e13d80c704fd) (w 0x36a600480130449 0xf9a6d5c3110779 0x17c41fb4dad8052 0x36be01281508be3))) (q (q (w 0x36c618882490685 0x36ce2b087030e5d 0x368a095c1910255 0x1b41414191834a) (w 0x36d603782829b47 0x11d423b8dad0835 0x11e43954db78866 0x154c3914db988f6)) (q (w 0x36ee3708c4f0ebe 0x10826dec67b0e59 0x117c1f34dbf87e6 0x370e34f841f1b83) (w 0x220a6e2c7d10909 0x20ca6e3c7f701d6 0xc2c4f84dc981e6 0x372e10d828293e3)))))) (q (q (q (q (q (w 0x19b43904dcd80ce 0x4aa6e7c6dd06fe 0xf7420f412b81c6 0xc443ee4dd180ce) (w 0x375610982829ba7 0x375e13d80270501 0x376602180450685 0x376e1038217077d)) (q (w 0x1cb26eec4b10da1 0x3cc6e34ddf8e0a 0x1bdc38f4de19106 0x37961ba88509bc7) (w 0xf344c94de7909a 0x36646a74de9878e 0x2bbe2d18aee9bd7 0x120c2c04ded8c1a))) (q (q (w 0x12b409284dc9bdf 0x7960f286d09be3 0xe9c1d482dd1af9 0x37ce36784d285bb) (w 0xfd25a5c30f1695 0x26ac2ec43f5808e 0x10126fac5a10d6a 0x188c68b4df78786)) (q (w 0x1b3435f8ae89a2f 0x153c2a68d069bf3 0x18a46fc89e09a0f 0x4aa4f0c6f1048e) (w 0xc3c19f4df98de6 0x37f61e484ba9bf7 0x37fe12386f11a2d 0x582700c6bf0ba9)))) (q (q (q (w 0xdb4068846902ce 0xd40138295053a 0x2caa701c0770012 0x381e29a8e0586ea) (w 0x254400b80150fe1 0x3343f4855a9c13 0xf340fe85ca9c17 0x38361f5893a879b)) (q (w 0x1fc24d7c6bd135d 0xa341b84e0f81d6 0x168c3068be89c23 0x1440258d5e97d3) (w 0x384e0f3824e9abf 0x382270ac50d0849 0xfda704c951001a 0x11c1fc43f7808e))) (q (q (w 0x22be02388ae87f3 0x2f222f8c0450be1 0x16d433e4bc9916a 0x2ec63808bb08cfb) (w 0x37c261ec0ef1879 0x1bcc56e4df18de6 0x2e262568b8895bb 0x2b9262cc4e518b1)) (q (w 0x16bc5fd4ae58cba 0x2b862d78ae097f7 0x35da568c6f315a1 0x1ce46de4d778dd6) (w 0x37363178dcc9c2f 0x27d26e8c62f1ba1 0x183456a4db79b6e 0x2f561818bd495ab))))) (q (q (q (q (w 0x337a70cc6fb19c5 0x18846bd4e1b89ee 0x29e63748a789af7 0x35626bfc6611afd) (w 0x188c6d34d5989c6 0x29de2858a769b4f 0x2eaa4bec31512f9 0xec5394bab86a6)) (q (w 0x36561d98d9494e7 0x341a6bcc61f1af1 0xd3c4f04d0788e2 0x2f762388bdc93c3) (w 0x1c7a5d7c7b1175d 0x140c6234e1d8dbe 0x33ee01d8cfa988f 0x347a276c6e709d9))) (q (q (w 0xf43a44d1f876e 0x25d637389748e93 0x37a25f3c47117cd 0xe46af4de98766) (w 0x337e2708cde9abf 0x303a6c7cc2b1b1d 0x11c44954c0f9836 0x11dc23d86009257)) (q (w 0x11402386009c3f 0x29de3798a769c43 0x341a539c3b714e5 0x301c4954d07876a) (w 0x388e36585d29257 0x1932295c1590a55 0x19ce14686590ce6 0xbec3728233066d)))) (q (q (q (w 0x16dc1028b2e9c4b 0x29644d64b2f862a 0x1dc63b881aa9c4f 0x932714c3510681) (w 0x1b142db8a031b26 0x364e37486010bfa 0x38ae0fb81f10e8d 0x4e2716c3750641)) (q (w 0x14c44e24e2f80ae 0x366453687150ca6 0x14dc38b4e318dee 0x7e47164e338ca6) (w 0x25b41be88ee9c6b 0x1d8c3b681149c6f 0x38ee05b813a9c73 0xdb2323c4ad0c8d))) (q (q (w 0x38fe3848e3d82b2 0x5c2720c289054d 0x1c1c48f4e43871a 0x1d463808750923f) (w 0x1fe2722c6c50e5d 0x14409c4e478136 0xaf438f4e498346 0x1fc1574e4b8e46)) (q (w 0x393e3d383769c9b 0xd7a728c5351655 0xd7a729c0e701d6 0x394c43a8ce101da) (w 0xf2427c8cb29ca7 0x247a72bc6171cab 0x14d44744e598522 0x19645f54e5b9672)))))))) (q (q (q (q (q (q (q (w 0x51c4744e5d8cc2 0xa2c7294e5f9032 0x5a46664e5386de 0x29543278e53199b) (w 0x397c461835511d2 0x1bdc5d383a511da 0x22a417587cf11e6 0x23ce1c6881911ce)) (q (w 0x5640b28e5d0555 0x1372729c28906de 0x116434e4e5d87ee 0x1c1470b4e5f8d46) (w 0x398e0758ce09cc3 0xbd46be8e531151 0x23cc47388190362 0x394e3648e1691e7))) (q (q (w 0x362732c49d0971 0x2d409d40d9820a 0x1c245b98a2c9ccf 0x15458b4a2d82b2) (w 0x39ae67d81349cd3 0x6941cb83751099 0x39be17d8af09cdb 0x28aa736ce6d0735)) (q (w 0x7bc2e44e718dee 0x39ce15582a70c9e 0x25f2597c241165d 0x440058a2d0106) (w 0x39d61ba88dc92fb 0x1c8a566cacd01a1 0x1aa41994b35966a 0x18644ab4e778d6e)))) (q (q (q (w 0xdd46574e799136 0x39f60b888fe9cf7 0xcc619c86ad0661 0xce6198813104c9) (w 0x39fe4b581f911b1 0x2c5168659002d 0x26941554e818022 0x5c48f81551d02)) (q (w 0x2c516828b12fa 0xb04129400b8022 0x247e4d28b0e84a7 0xa2c4be836f02aa) (w 0x222a005c00b0022 0x33b24bec8d70c32 0x277c31886930292 0x21ea0a4cd8106aa))) (q (q (w 0x10ec21e8433037a 0x28b636584dc93bf 0x250c587c6ef1625 0x141409c81010216) (w 0x6644ef885b00ae 0x11dc23c847b0756 0x17d415d8e769627 0xf2429c8cbf0b8e)) (q (w 0x1c845948519127e 0x1c4458988fd06fa 0x186436d890f0dee 0x253470f8625125e) (w 0x1c143748db89627 0x387c3498b1312a2 0x193c0568257049a 0xa6414588e7129a))))) (q (q (q (q (w 0x10f421985bb0cca 0x36e652a893e9627 0x11ec38286e90e69 0x1bdc6dc4e8188f2) (w 0x13e46db892e9d07 0x216a742c93f09be 0x13540df89430216 0x11dc23a84790b2e)) (q (w 0x3cc3ed4e878202 0x3a2e0ba81571d13 0x3a2c2c98e870661 0x23f41ba88cf10f6) (w 0x10cc74189470e7a 0x14b4536843b087a 0x251a743c6f70e22 0xdf447e873d1b72))) (q (q (w 0x1bdc70f82291d0e 0x11d43518e8112a2 0x2c4c44c862708f6 0x19941458299053e) (w 0x193c21e84330b76 0x387a589c8e7129a 0x10f432f861f0526 0x374744887a9d03)) (q (w 0x17240fc88cf06da 0x168436288990c32 0x10cc70f85fd048e 0xc3c23b843b087a) (w 0x24fa743c47b0de2 0x24bc4a58e8d9caa 0x3a1c30486250c9e 0xa2c4a5864f1626)))) (q (q (q (w 0x10cc4a68e810cca 0x2b5449f4665887a 0x39aa589c631125e 0x6fc4a1885b1882) (w 0x105c2ca85070332 0x12d40fd852d128e 0x171c62587111b72 0x21ec49f8dcf14ea)) (q (w 0x11d423c84330c66 0x243c235843b087a 0x18244a585a30bbe 0x2c4c20bc8990dee) (w 0x2fc444c4e6b9296 0xe9c1a4834f119e 0x2d5c4a88e6b11fa 0x2fc64a5847908f6))) (q (q (w 0x243c23584b517b1 0xc0c0818336896b 0x216c25a8d951cd7 0x113c1d5819913be) (w 0x20ac37b866d0e22 0x1cc225ac2330dca 0x12d2740c47908f6 0x29d42e38c4b03f6)) (q (w 0x177c31983fb0bd2 0x1b94304894b0b46 0x22641198e8112a2 0x12a43a58796896b) (w 0x2e5409a81030216 0x6644ef81c510b6 0xf1c1d5851b10f6 0x171c1e6871103ea)))))) (q (q (q (q (q (w 0xbec35d8a7515aa 0x18c40a4892f119e 0x3a044a886f7096a 0x11ac21d843d0866) (w 0x252c2d1890f1056 0x239c37288250c12 0x197c34985df17e2 0x526327829d0532)) (q (w 0x105c14ec73112a1 0x1a4c0a488fd1626 0x1994327847908f6 0x1c20a4c65f1296) (w 0x36dc20f814b004a 0x2b542e3892f0786 0x168c23b80a308ea 0x252c44c860f127e))) (q (q (w 0xf1e745887a8297 0x10f42198b7703a2 0x74621d80ab0146 0x7442c9858d078d) (w 0x74621d843d0866 0xf1e1ba8d970639 0x107c03781d1119e 0x171c49783c31b6e)) (q (w 0x11dc23a860b15aa 0x23f44a585a30c9e 0x197c327814b127e 0xa645a2829f0516) (w 0x74674189468297 0x12d639c873d12a2 0xa640a48b450296 0x24fa0a4c6650c9e)))) (q (q (q (w 0x193c25a414b8a6a 0x21ec0e2859a8ccb 0x11e421987110a5a 0x1bdc21d843d08ea) (w 0x1994740895103a2 0x52445a41d18c9e 0x19963138e1e8293 0x36025a2c34b064d)) (q (w 0x239a5bbc62d0432 0x27d25f8c94d048e 0xf1c47e4d9780de 0x260442d4e838e72) (w 0x26340b281031d1f 0x7bc0fa81fd054e 0xc7c748c90f1056 0xb9c487846b1636))) (q (q (w 0x14c41ba88fd1132 0xbec37b87110a6e 0x29b443d814906de 0x22d432f894b0c9e) (w 0x3a4e219843b087a 0x24bc20f80670fb5 0x253430b83c3165e 0x11d453a85c90b9a)) (q (w 0x42c74745cd88ee 0x3a44153879902ca 0x1aec06b85cd03de 0xdbc0ab8e930b4a) (w 0xb9c0a482fb066e 0x10f443d86931132 0x251c29a85310866 0x29b41ba88fd0e7a))))) (q (q (q (q (w 0x3a0c4a886f70e22 0x10ec45a865f1296 0x59473945cd8c9e 0xe941b785a30c16) (w 0x1e66123834f129a 0x21ec3cc85cd11cd 0x2544536837511fa 0x193c21e84331d06)) (q (w 0x10ec44c82e70292 0x8a445a865f1296 0x1e661a58d0a8b9b 0xdba741c16906dd) (w 0x3a0c042800902c2 0x10ec05580a3054e 0x2fc2747c2e70422 0x22642e686d70db6))) (q (q (w 0x173474788ce8b9b 0x173644c88b50292 0x1a8c3138b131299 0x1734173847b08ea) (w 0x197c4a588990c9e 0x2d5c4a845cd916a 0x2fc623c847b0dee 0x9f40118e830109)) (q (w 0xa9c2e680a30d26 0x226445a82e703de 0x55c3ed40238292 0x8c58986a2810b) (w 0x193c23a847b14ea 0x252c332894d05ce 0x226445a85cd0cbe 0x173639c8e808047)))) (q (q (q (w 0x216a332c30906d5 0xdd453641918322 0x3a0e07587da9627 0x22d2747cb8b1719) (w 0x3bc42d4e918cbe 0x1fc6e1892f00ae 0x98402481ef054e 0x11dc23a847b04ca)) (q (w 0x216a6e1ce1f0452 0x24bc09d8db70a1a 0x14e42fa8cbf0792 0x243c12f893f1d0a) (w 0x3a444a586190c9e 0x113c6604cbf8046 0x32fc2e485cf0b4a 0xe5439187210a32))) (q (q (w 0x1cfc6e182cf071e 0x1c640a4890f0d2a 0x233c21e843310f6 0x1b54388871306ea) (w 0x1bdc4a5861911fa 0x10ec0118e91116a 0x3a1a2e7c94d0c9e 0xe6c1be88e7194e)) (q (w 0x36e44a3859b0332 0x25342e786a3059a 0x14b423a847908f6 0x1bdc4a588fd0e22) (w 0x33ea2e7c64f1d22 0x12442d81371882 0x141c20f850d1286 0x3a1456a892f1b6e))))))) (q (q (q (q (q (q (w 0xf0c6dc8947127e 0x29d46e785c703f6 0x1bdc62585cf0b46 0x243c23b846b08ea) (w 0x23f44a586190c9e 0x166a2e7c0231d22 0x21ec39b837102c6 0x36e429689470e0a)) (q (w 0x11d423c84330e22 0xdaa65fc43b087a 0x233c1848cbf0dea 0x93265fca7503f2) (w 0x2c8470f85b716ae 0x173c4a88cbf129a 0x11dc056847908f6 0x252c12b81490c9e))) (q (q (w 0x22d22e7c0231d22 0x11ec3518dc385d6 0x193c2e784b508ea 0x173e4fe8376896b) (w 0x11e423d86d50539 0x1894746892e853b 0x105c4a84e878c12 0x193c743894d197e)) (q (w 0x12d434982570292 0x8c0e888fd1296 0x6f41d440239d22 0x10ec21e843310f6) (w 0x11e426f8e8e8293 0x35242be41d188ee 0x47c68444178a9e 0xd44349c6f3096b)))) (q (q (q (w 0x277e4ef83a4997f 0x5226a4c3510d2e 0x1a820a4cd4906a2 0x11ec6a4c73d1b86) (w 0x24fa743c4750046 0x2aa44974e8d89fa 0x4d4080833c9d1f 0x1a840a381990742)) (q (w 0x2b423a847b05d6 0x95c47e8023105e 0xe8649f88b51d1a 0x18941f68af51299) (w 0x1f3449786b50f76 0x2ff45638cdd0f2a 0x2f4c304890f08d6 0x295432986510a6a))) (q (q (w 0x254465186d517e2 0xbac6528d9d1296 0x233c1a48307116a 0x251c25f893f0742) (w 0x52442d8e8d1d0e 0x2a321d0c60911fa 0x20ac2358bdb188e 0x153c5f88e711c96)) (q (w 0x250c36c85cd12a2 0x3a3474389470742 0x23f4194814910b6 0x8a40808b0e8293) (w 0x26b41998335129a 0xe8623b847908f6 0x277a3cac0ef10f5 0x145426949df86ae))))) (q (q (q (q (w 0x24fa57ac47708f2 0x2bd4587c94319be 0x11dc23d86070d96 0x1bbc5874af58aea) (w 0x233a4efc9df15ea 0x18944a589df15fe 0x8a4119894d0c3e 0x23f40a488e71b86)) (q (w 0x21ec0de814693bf 0x130c2f54af5916a 0x10cc57a893e961f 0x23f4417843b087a) (w 0x10f4219879495eb 0x2bd45f8c8cf0876 0x4da57ac8fd1b86 0xcc41c183851abe))) (q (q (w 0x311e487846b066e 0x11ac61f8bdb193d 0x18ac4974e879056 0x7cc650894b00ae) (w 0x243c415846b1602 0x2f6c08181070c12 0xe0c0838ca19d0e 0x23f42e68951188e)) (q (w 0x14464f4e878c12 0xe0c743826304c2 0x311c083882b08d6 0x17344a885751732) (w 0x239c30488fd0db6 0x327e57a885b0292 0x11ac6af8ca104c5 0x32860838609121e)))) (q (q (q (w 0x9943128057125d 0x328433682b5129a 0x250c64f87210742 0x216c2ba8b99188e) (w 0x17344a886f715ea 0x23f40a488e70db6 0x2e64623810b0c12 0x25444ef8af510b6)) (q (w 0x239c36d88fd0b9a 0x251a0a4c5750292 0x11d423d81491a92 0x2b1a0a4c8fd0046) (w 0xac15743a18a6a 0x84c72645cd8426 0x251c1d0893e93bf 0x252c49786a10e7a))) (q (q (w 0x2264316863105e2 0x11d423d88fd0292 0x67c71841498046 0x11ac1ce8cab034e) (w 0x16a57ac90f1056 0x7ec2e28265080a 0xaec3de875907e2 0x2f743e48dcf198a)) (q (w 0x15e458686530ca2 0x28ac390854d0aee 0x11ac1c881a51652 0x1bdc36a890f1056) (w 0x874042836e80b7 0x358a042c2950416 0x24fc329865117ba 0xdfc077885b1b72)))))) (q (q (q (q (q (w 0x243c415805b0736 0x10cc43d82cd0dee 0x216a02dc43d0876 0x21ec02d80ef17b6) (w 0x22d4173889915ea 0xb3421d843d0866 0x21ec077819080b7 0x24bc21d843d0866)) (q (w 0x252c316862b1132 0xcc202dc60900b6 0x239c1be81918466 0x744080894d1132) (w 0x2e6426a86250c62 0x16c26f8b95171a 0x11ec38c873f0d42 0x8c23b847508f2))) (q (q (w 0x16e2ba8149071a 0x2d0a0e8c6971d01 0x1d6629a82958792 0xaa403f80eb11ed) (w 0x20bc05580a3055e 0x82c10e8e8295eb 0x10cc45a887b15ea 0x33257ac43b087a)) (q (w 0x74457a4b8d834e 0x16e011805b12a2 0x11e423d87370e61 0xe740cc859a83a3) (w 0x11d423c82cd0d2e 0x24bc68d894c95eb 0x19444a5862b0c3e 0x2e5630486390c6e)))) (q (q (q (w 0x1b5414e873712a1 0x2e6617388b4853b 0x3ac0798a190fb5 0x5cc0b7859a9433) (w 0x23dc15482ad0d2e 0x286419280eb01e6 0x10cc18388b510f6 0x28c21e847508f2)) (q (w 0x8c417843b0156 0xaa202dc05b128e 0x286447b836105ce 0x8c41780ab0146) (w 0x3cc3ed830b0416 0x16c1c680ef01d6 0x2e44e2405b8292 0xad42298519181a))) (q (q (w 0x29b459c83990c6e 0xdf44e187230e42 0x11ac0e889510dee 0x181a192c90f1056) (w 0x16c43d4697978e 0x22d421e843b0866 0x2f1e0fc832080b7 0x233c4a3814b1c09)) (q (w 0x15620a5c14900b6 0x2e54390871f0702 0x243c23587c90c6e 0x250a5cac7e30dee) (w 0x24bc1f588f71be2 0xabc31885eb00fe 0x19bc44c82390552 0x21ec725871f03f2))))) (q (q (q (q (w 0x2e5421785190caa 0x143f787f50f0a 0xbf417f8a7103de 0x10cc18e83210d6e) (w 0x2ac051843d08f2 0x20bc41584770876 0x15d43048023121e 0xc94473852d15ea)) (q (w 0x254458984530dee 0x252a055c37503a2 0xc840fe81f7175a 0x38140a5829d0156) (w 0x52402d88cf06ea 0x8343ed405b916a 0x1bcc56140ab8442 0x52e3ca88ce8293))) (q (q (w 0x2b844a586191a7d 0x8c0568229049e 0x370c39f41d19132 0xc9623c847b16ae) (w 0x2c523cac1170685 0x38023edc47908f6 0x28c45a7894b03de 0x22645f883750fb6)) (q (w 0xbac17388fd0e7e 0x1a7c34d832511ce 0x16c011847508f6 0x2ac5224325916a) (w 0x135408c83bb05ee 0x27d420d80651b2e 0x13e4272892f1286 0x11e426f893f1d0a)))) (q (q (w 0x20bc23b80ad0146 0x8c34d873d0d3e 0x165a055c47b08ea 0x2ce41ce852d0332) (w 0x52a3edc47508f2 0x10cc3ed814b86ea 0x23f4166843b087a 0x2e6434f47ef92a2)) (q (w 0x28c623d84750046 0x179c31c85a30f89 0x1c4c1cb85390e3a 0x1bdc487846b1672) (w 0x15eb 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(5,113261308829853),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(17,1941711),(44,9740061028098951421956),(45,1908943),(46,9740205152083120300036),(47,62870636635070970534658181),(56,756688309946753156),(57,900803498022609028),(58,900812294652502148),(66,7637767295366698672285),(67,4482927558662444386088048768786577),(77,14942214005766452543494),(85,1044958822500868185),(96,77380661420835825108852808),(99,8560118005452542083217),(102,15089787958356128956422),(108,3210102791484442091539),(124,12080873624),(127,436884902143983641),(136,10256632915856673923090),(137,10256777031044749778962),(138,10256777044239291965458),(148,819742003801809042),(149,117658147291287),(150,963870386017198226),(163,53199119357142800555049013),(164,968375087236792473),(165,70730204160229227404730429),(167,4362510386),(181,14832353435),(184,121501739647029),(200,463904850170945558),(232,62568110023257134796808240),(242,619044377214708616912591798437),(275,4706083584322330994628697533776004),(284,10846928735012546469922),(285,10847144907794660253730),(286,10847144912193109418018),(294,819750800968704162),(295,1035923583082487970),(296,1035927981128999074),(297,1035927981732987047),(298,1035927981531652258),(311,53332018634788),(313,2498849),(329,128654404575399),(330,3726656682439263985724),(334,15101190263),(338,3984965149813551734820),(353,1076457628526428294),(366,77378853383190530011406470),(375,4989982852131919602931171549454470),(377,927838841360072838),(378,927847637989965958),(386,14905212434527920865298),(402,15034081433),(408,34088551759894),(412,257510268550921167363929022489),(414,6789226073526046621846),(418,2048768509300306193827614299308036),(436,31435797948646749693878342),(439,1392794),(464,55531847458889),(472,89070240825411),(477,887298196832829572),(478,109412279795844),(479,950348591616016516),(480,1022406185653944452),(483,7248289845),(486,3837377684774920298501),(489,11953868503918762827780),(490,11953940561512800755716),(491,11953940565911115702276),(496,125358017413317),(497,112163609419908),(498,125357748953220),(499,125358017388676),(502,179226167279687),(503,179227241021511),(504,179227241136199),(506,14362935495),(507,15436677319),(508,15436792007),(521,74357129229057803381031049),(523,477900472245684983484025339991),(530,8560302678878136598664),(536,14942340130748496445506),(538,923326993851793540),(543,986377388634980484),(544,1058434982672908420),(546,128657491853447),(562,8302034753246343725209),(563,1031448573240443021),(578,1513254010118275088),(579,1513262256791060496),(589,1008921229187940496),(596,14647120165776485146642),(600,119861130453138),(602,1108003718182658201),(618,999917878962077846),(621,8301940162809621061767),(630,3579091736497542848537),(656,8412471985915394564120),(661,999920078253867165),(669,262472305979671137239970709570),(673,15034196124),(675,531458844581601318),(677,4353868500592994476102),(684,12913153249393756520478),(685,12913288357932669026334),(686,12913288357382577635358),(695,1008928926708973726),(696,1144037465621479582),(697,1144036915530088606),(708,77077323030674559485616262),(711,50583441154108),(712,50583374045252),(726,14647192232167689969698),(732,9224480046622621188243),(737,9445881507353758081174),(742,1062946280693899397),(743,1423172670715256868),(747,8707903660212067082409),(760,128106528039079),(761,633895425966095133300089233584),(762,33551602663466231138893870),(763,1153052360249286801),(764,77378373718302819108585624),(768,1071984270166769830),(770,8781690628810659405990),(803,9076798002144061104275),(818,16778698922),(823,1648378493627318318),(824,1648386740300103726),(825,1126029114962886829),(830,1148547113166889158),(831,1044961020786016365),(833,1144045712696983726),(839,72241767348670681707782182),(841,118209849516185),(843,609138438938069845619039060134),(914,69826371108926),(915,4706014259377751952948559950749830),(920,140754603065566),(921,62870636635070971071570060),(928,14351864145614343290884),(929,14352044320389790793794),(930,14499438098204019703812),(931,14647012050793696116740),(932,1582191373794258791636246970105860),(933,14794586003383372529668),(934,14794766178158820032578),(935,14610172612439680614406),(936,140754603131115),(937,126457260343401),(940,3726679200437400838204),(941,3350793),(942,14351918195407746891782),(943,14462598659850004201478),(944,14499384064906310729746),(945,14794640053176776130566),(946,14757638481938244452370),(947,1049448671051579432),(949,3252503),(951,3350807),(952,237708063293524588112805756934),(955,3318049),(956,3350817),(958,3219749),(961,3252519),(963,3219755),(968,60755016468759768793817233),(970,74355727132375418844422291),(971,36541956653704932515147708198584287634233619791890),(972,100617462063273),(973,3187039),(975,3219773),(979,3350845),(983,3350847),(984,89070240825351),(986,3219781),(987,3252549),(990,3252551),(991,3285319),(992,3318087),(994,32947139744651717431099458),(995,4353927054535982620710),(996,14610298737421724516418),(997,109957136154649),(998,14499618272979467206722),(999,9408767325228720431238),(1003,3285357),(1004,89070240825423),(1005,68010047279077679820144688),(1006,9076626847213796270243),(1007,900808995714924616),(1011,94568872820868),(1013,756693807639068712),(1014,1148524020201029792),(1015,76775091553253453743923353),(1016,1144003375592931454),(1019,1026909785281298532),(1022,89070912028804),(1023,1035916984536039526),(1024,963859390498111574),(1028,89070240825428),(1040,810737003167514676),(1042,126456052408487),(1043,4058752127205888016406),(1049,864780198695960640),(1066,729666712316706840),(1082,819744202422255670),(1085,128657491853468),(1097,423386199433338905),(1111,128107467563177),(1124,8043699256026075586624),(1136,148380726074083323128878091581093799051268),(1145,106115087179830),(1147,52292351196454935610835076),(1158,128657491853396),(1160,981896880564035668),(1161,986377389238960260),(1163,531458844581601302),(1165,1026913084486623269),(1167,62267243654439828041334918),(1169,11409809565),(1171,62266800950598107594465414),(1173,11602029752402043787644045980056605914803732529156),(1208,15034138713),(1209,117661166739545),(1210,3468384250457521315862),(1211,4058752127206357917737),(1212,8523224525002375504008),(1213,900820541996081253),(1214,1026919682362122292),(1215,8301962670360853979270),(1216,869289847181017241),(1217,137450900152477),(1218,23575861470592067547824134),(1219,23575861470592067749265414),(1220,109963310735432),(1221,9445602257235738886297),(1222,15089733908562725355524),(1223,97311141642300),(1224,15772393628),(1225,2150158270771006118228631549427716),(1226,121501941145682),(1227,680108419080183858),(1228,4026982453),(1229,193140408490553001469529890820),(1230,8707655931444088512657),(1231,436884902144081945),(1232,515036254982392440546467774489),(1233,454896551270432809),(1234,927838841628508294),(1235,2023578),(1236,1044961022799421613),(1237,108307801612370),(1238,463904850171019305),(1239,2023594),(1240,8781690607368437842089),(1241,35667370430758769427669033),(1242,140750441783456),(1243,8301962670360853946502),(1244,1004372544080232558),(1245,12349513892),(1246,4685909894469522219040),(1247,9076870067985375895718),(1248,463901001410486308),(1249,571992890830938160),(1250,2150158270771006118235229424582662),(1251,1004422574141300882),(1252,8449514108801221181593),(1253,833265447134036008),(1254,1049449226176331828),(1255,9445881521099734081767),(1256,95668115996756),(1257,8560302678878136615048),(1258,833258850064269364),(1259,1026920232185536612),(1260,70123933284833114327154740),(1261,69218419556783805007446152),(1262,11879653440),(1263,8707655931444424056965),(1264,8523364146487569604777),(1265,9408839395470833500310),(1266,8707908161613006905520),(1267,292185285143130409415026720791),(1268,47834460618777),(1269,5839167556),(1270,70126110225834137407783044),(1271,101167217803427),(1272,101167217844387),(1273,7600927850414539522182),(1274,1044953874698936456),(1275,828762948092846230),(1276,101167352037526),(1277,869295345141883030),(1278,3691421732),(1279,1148553160883396786),(1280,574469467638996418572978274436),(1281,1153061709118554295),(1282,56631627382820),(1283,9076626847213192241302),(1284,8560158544446727987336),(1285,17114218666),(1286,1112518865702125732),(1287,53332018692121),(1288,1153061709118619879),(1289,70126220757662197494259848),(1290,1148519072331612310),(1291,8560118012050081652872),(1292,7637780808364939649181),(1293,1062977070912282820),(1294,70126146975189502417723528),(1295,9261373541367982907558),(1296,1031425481348817032),(1297,1062946280693858467),(1298,609128765760427313283235709062),(1299,8560118009301034098824),(1300,1013430875927879833),(1301,572024229395619902),(1302,9076820523440733208726),(1303,53332220223556),(1304,15570952361),(1305,9076766459352336187539),(1306,1153061709118447831),(1307,16778633379),(1308,106115221495968),(1309,999887088878067862),(1310,7416419876731041923208),(1311,59380138180693),(1312,17114259626),(1313,1026915276597567525),(1314,1062977070777532579),(1315,8523395679382683590806),(1316,1044961020786090148),(1317,486445941139071012),(1318,137451235827885),(1319,75565464608726541856276614),(1320,6174507059),(1321,99517077856296),(1322,67077457846357),(1323,9445881511201578803369),(1324,69825297104947),(1325,48384216432691),(1326,396363501016678453),(1327,3136275292690844131353),(1328,3837319124235667931153),(1329,4353854988144777797654),(1330,139653010940059),(1331,499958389490360388),(1332,9076870067985376362694),(1333,31435797948646749224091656),(1334,8523710524),(1335,6174728277),(1336,14647012061241271173124),(1337,25692736069540179337207812),(1338,59380540940324),(1339,8523364151435908800665),(1340,1153061707910537414),(1341,129208187396292),(1342,16778502291),(1343,571990564950823309456392192134),(1344,9076798003793396162758),(1345,17047535735),(1346,14362787959),(1347,1148555360443678945),(1348,8302034753246813757600),(1349,1004400035360940166),(1350,193137991266166129909121024006),(1351,311984466277931287501548421126),(1352,1153027618821578897),(1353,131403183644834),(1354,9445881507354093740233),(1355,16778715290),(1356,3800358072196287201288),(1357,981870491076845714),(1358,486445941139144740),(1359,100063477383175),(1360,1040457422434017446),(1361,74356870835014338048475289),(1362,83019033739289),(1363,8560320698774203957381),(1364,40134926082070),(1365,8707786537483153735837),(1366,9445795929614049476777),(1367,455615133428830169469295992983),(1368,106115221422129),(1369,8707903660214080315556),(1370,9076766458802244755609),(1371,486445941139087396),(1372,9261328500421825994916),(1373,9076770979996205891679),(1374,396356902134743065),(1375,382846103252631577),(1376,108308070072405),(1377,9076766459352336187545),(1378,454914145805574217),(1379,454916894853079113),(1380,3837377679278167588900),(1381,436895897461399574),(1382,4219177000815758872965461175509028),(1383,3579096243397449687062),(1384,7969961829224420925593),(1385,9261238420732495978649),(1386,486445391383535689),(1387,414379550068875332),(1388,119988322805688495799312390),(1389,17047142519),(1390,968375087236694163),(1391,139650124685438),(1392,129757876101284),(1393,1148542164492017842),(1394,125909249663177),(1395,50583374045209),(1396,9076838516946374115497),(1397,4353927054535982620742),(1398,7600927850414807957638),(1399,35667149065325185036001318),(1400,391847256133091353),(1401,752158315597078536),(1402,2308300011098537895359038536375887202823405616),(1403,9076766473646993752159),(1404,414379549934452789),(1405,414379549934395428),(1406,4685803660271455836545386384670838),(1407,55529028624425),(1408,1582191373794443236556237485244420),(1409,67626139844693),(1410,15772041389),(1411,53332220223570),(1412,574474001664461016664517189785),(1413,135802035544228),(1414,8523710556),(1415,292185285143130405016711774231),(1416,101167217877155),(1417,69826236653621),(1418,140204243271902),(1419,31435650374687562276151304),(1420,531454996156563478),(1421,15053020595190753755202),(1422,1144019866924589109),(1423,42207978893596004802757520400305283222),(1424,1148545463832297670),(1425,396347005456244744),(1426,70125113957525223174881433),(1427,396364599655604232),(1428,69826907979838),(1429,6174507061),(1430,11073413173),(1431,127005204226211),(1432,1144045712361414830),(1433,46731391868936),(1434,4990007617582793217391287194861591),(1435,140203236565190),(1436,8523579452),(1437,7986446389),(1438,15772082349),(1439,4353827965997123420182),(1440,553993337607725124),(1441,414379549934518332),(1442,824258249557876900),(1443,129208187396260),(1444,140750441807905),(1445,1107986675685253289),(1446,140754603131102),(1448,9445881510651823202480),(1449,14832853170),(1450,292183169190877664491053064261),(1451,140203706269879),(1452,8560284664479895593158),(1453,4353854987594887520281),(1454,1062975419295539364),(1455,123155503587413),(1456,74357129233564152391721113),(1457,35666780062882019517325337),(1458,100617260425342),(1459,55528894382121),(1460,140754602934447),(1461,14698340509),(1462,9445881512850846253229),(1463,8781695141208057897161),(1464,977387233823948953),(1465,120408536825988),(1466,463904850171043881),(1467,1031430429688012966),(1468,7416460407477615337608),(1469,67103352950441143751065734),(1470,12349530247),(1471,311984466314865308045613858822),(1472,743144521957285941),(1473,109961364119641),(1474,7600887321316763615376),(1475,8523395679932774949014),(1476,1013430877136019603),(1477,8191327264457341984921),(1478,1012664271464551554390421651462),(1479,414377898519330841),(1480,968375087236792479),(1481,193137990638882247014325813254),(1483,29620711947609596695445539),(1485,8781690636508180562086),(1486,140203706269911),(1487,7969885235041178214486),(1488,981897982156054675),(1489,9408902454662783312048),(1490,117657945448533),(1491,123708011552928),(1492,62266800977619704687566982),(1493,824253850907336857),(1495,3286111874179291240596150509764612),(1496,1148547663124029610),(1497,12949965645805820968966),(1498,21103887995129252705357533728846757894),(1499,9408902454662380519569),(1500,6494033130150792765585),(1501,1026943871617933408),(1502,8560320698774136848516),(1503,414379549934559237),(1504,1582191373794258791633498526580740),(1505,1004356049392304160),(1506,16778698906),(1507,55529364168745),(1508,128657491853484),(1509,999917878961684551),(1510,4990052185540049432698621602742404),(1511,1053962173263904832),(1512,1053962173263806516),(1513,50583441154067),(1514,382836206641291283),(1515,3837107435809445978117),(1516,14623090145007869045209964046367006724),(1517,436897545118228497),(1518,2576128492272046993798200480104454),(1519,3837377679278167629860),(1520,3726638666390681493540),(1521,463926291654434857),(1522,252563344724350988826827685894),(1523,2576128492272047016320048250077190),(1524,463926292661215268),(1525,1053962173263822902),(1526,1008892082800304153),(1527,262470492148165809933201719312),(1529,119688341966159519812812806),(1530,40878466961410817424006821977403351122),(1531,5905784839),(1532,40877472992081720651228159970367447048),(1533,1062976521022054601),(1534,53332421574741),(1535,941305654743334944),(1536,98966449619076),(1537,8117288055794293727372),(1538,1053962173263708200),(1539,67078128689202),(1540,69827176611919),(1541,237708063957665923211175526406),(1542,572024230804463647),(1543,136127570000526976178834296865758493327364),(1544,52232909946965),(1545,427890347474149401),(1546,292768063391211537),(1547,14462679751585358856222),(1548,797194311400996900),(1549,5906276419),(1550,105784551419032553904578590),(1551,58156300983702769641168045028365811742),(1552,10883876259756947587076),(1553,89160825144518992206118918),(1554,48384216547405),(1555,973052910733338980513516994626),(1556,490942942824538189),(1557,53332220174368),(1558,75566940325728392431321220),(1559,396339309344661509),(1560,48384216539213),(1561,48380659310599),(1562,4353900032386247475235),(1563,3579091738698311180320),(1564,3837251552646923583513),(1565,1008905833407086688),(1566,99516675235864),(1567,468400752277372933),(1568,396352504088174609),(1569,172876403707595627457809703618777637322758),(1570,396351403972616217),(1572,106115154485412),(1573,486445941138989091),(1574,486445941139087401),(1575,118479416146543790589607942),(1576,100067638698036),(1577,436884902009765913),(1578,1107986675685277719),(1579,9445746397716005068960),(1580,51682885672982),(1581,9445746397716005101728),(1582,1062975421308764229),(1583,1107991623487627430),(1584,1148524020133961894),(1585,71334740861516989100040349),(1586,5963285945831363328468749115473928),(1587,468400752277348360),(1588,3837377657284981891077),(1589,140203706294487),(1590,807172572763133262769930436646),(1591,980472087565787576298069237766),(1592,247607957051727731906119254020),(1593,19607695129203419520865495694713159684),(1594,8449626689441224130645),(1595,564532698138107373520033136656),(1596,51987721358538431929761808),(1597,17614096578917603432241712414689796112),(1598,1062976521022021796),(1599,69219341839909105148010557),(1600,6571748327399539154355085660913689),(1601,50583441154115),(1602,53332488683599),(1603,99517346365572),(1604,15369412773),(1605,125906430894258),(1606,31435318297265438485454873),(1607,123157450342496),(1608,3579064697305511960584),(1609,1157550457016320096),(1610,292766963879583761),(1611,414381199403425860),(1612,396343706921345032),(1613,752698978318211617057430175752),(1614,1819489437118480400),(1617,3837377679278167367685),(1618,1031425481885761709),(1619,1071984270166646947),(1620,1071983718397567139),(1621,571992890830872617),(1622,2109588495269298967992738181750792),(1623,69825498619964),(1624,58337054090504974547550261),(1625,3984965149813753159748),(1626,99516675235919),(1627,609122116668419397081599647780),(1628,1153061708850094302),(1629,292185285143112391168226803750),(1630,382846103252623385),(1631,118210453495961),(1632,33551602663466231138893873),(1633,5922721126019523259307649279262724),(1634,499956736397221924),(1635,4501537032622934736915),(1636,15052993565896005427204),(1637,99516675235924),(1638,71333449467818695030186139),(1639,436899747295649815),(1640,48384216432659),(1641,8707732492637753811089),(1642,127008962420909),(1643,126455985225830),(1644,67076719550524),(1645,8523404677778193956936),(1646,53332018872345),(1647,6510272597),(1648,819754648856576054),(1649,67076316897340),(1650,1044961019779457187),(1651,32644834507276465109377092),(1652,1044961020786155693),(1653,1076460377775333538),(1654,1153027619828375712),(1655,572024230268117079),(1656,572024229194113079),(1657,69825297129527),(1658,3837386668332997222408),(1659,140203504967863),(1660,14499438109751106387972),(1661,1764762774112797123438590556241924),(1662,887309743919513732),(1663,9076622342513851834518),(1664,572022031244574771),(1665,819743653069250706),(1666,3837377684774584754217),(1667,38387305919409498479984711),(1668,135252279746710),(1669,101167217877161),(1670,55528894382085),(1671,8707854107422362206348),(1672,212947450041573385342862540804),(1673,436884902144081951),(1674,436884902009823263),(1675,9076838541686392299686),(1676,2028429149014349121198275170451460),(1677,35667370430758769427931209),(1678,71335183677961895713243301),(1679,205521622862499596563317391364),(1680,3246847655897093898265),(1681,572022031244836955),(1682,999917878962077719),(1683,2576170576490284032236265043787782),(1684,10256632927401948676119),(1685,982954919263072627079889969158),(1686,4353854988144777797702),(1687,1004356049123803168),(1688,74356907868128918665347224),(1689,8375794705194437501081),(1690,116004987011157),(1691,6161744005855139651654),(1692,1044936279962468485),(1693,14647012065089696374790),(1694,21103644591356310488466182758950109190),(1696,6161744005855072501830),(1697,3984965149811873849380),(1698,1582191375305858819537499725021188),(1699,436884902009708561),(1701,35665710034617308832768041),(1702,119687567288492211101597762),(1703,119688157624837165476757564),(1704,571992890495377446),(1705,17614096561584326929975633642000613382),(1706,973056536625205464232729034756),(1707,35667112104275346490728470),(1708,3800421139085892444185),(1709,148379895306585960579731324446134734209028),(1710,4353827965996116631574),(1711,1582191373794627758048966672064521),(1712,436900846807719968),(1713,436900846605959193),(1714,436900846606229529),(1715,35667112131297494144983062),(1716,2555846082063747991168796903096350),(1717,9445804952208547356841),(1718,3726625148993857298457),(1719,35667112131297494145056841),(1720,35667370430758767548620841),(1721,436900846807162889),(1722,140754603163879),(1723,1148555359906701527),(1724,127008962355369),(1725,69823915659915026832359586),(1726,7600927848764735201414),(1727,923333042709495965),(1728,8560158544446459527332),(1729,982954919004746136508650536964),(1730,91882088771732427979923472),(1731,3837377668281373466660),(1732,454917992216961065),(1733,1040432131183288473),(1734,4353900032388126613551),(1735,980477830959744093445263982598),(1736,572022030170857527),(1737,77380661366798129219289256),(1738,207996898847158477818741964804),(1740,7181475900),(1741,55528894308371),(1742,140200686059696),(1743,59379802636373),(1744,125906430894243),(1745,70125113957525223174865041),(1746,1112484776747786402),(1747,74357461333478982599090322),(1748,1026919682362613907),(1749,896316943174353028),(1750,125358017388681),(1751,7969822190145161576581),(1752,9076838516946373992598),(1753,1153061708850012379),(1754,70125113957525223174865049),(1755,1044960472372732105),(1757,7951019038277249810684646955024390),(1758,1153061709118619823),(1759,70126220906306276448305288),(1760,130307430326404),(1762,1747441190741540880),(1763,1026920231715504228),(1764,7084364964908001017920),(1765,70126146975193350909526149),(1766,8449514110450958409861),(1767,572024229798092847),(1768,8449545644995675234437),(1769,1107986675685204131),(1770,70124486732196270763475077),(1771,8560118009301034123397),(1772,1107986675685277831),(1773,7785341243557791547526),(1774,75566940541931965434445970),(1775,140754603131118),(1776,125356473598052),(1777,69826908110942),(1778,864774695432921112),(1779,864790094702682136),(1780,2150185509078721673959301611405318),(1781,119688157602319167339905084),(1782,4353895527688249614374),(1783,3579091737048036671505),(1784,999917328065290387),(1785,9076798002144061472947),(1786,8560320664682497769557),(1787,7268485587786690797638),(1788,1112489723677573271),(1789,135252279746726),(1790,454911946580967497),(1791,1040457421293019305),(1792,1112518865903722660),(1793,340318592603072409200148006774656132587653),(1795,53332018733109),(1796,1144042962843959422),(1797,2555821323262962247516906628186118),(1798,9371846778646071795783),(1799,9371761230047985303678),(1800,1126029111405682842),(1801,1035923583283822759),(1802,8560302670631463493768),(1803,1148555360443310255),(1804,6107603004),(1805,53332153114649),(1806,572024230268092503),(1807,127558852665510),(1808,130857454854279),(1809,1062977070777917636),(1810,463901001746030614),(1811,4685936917165052977193),(1812,9076667379610442473622),(1813,119988322805682997972582406),(1814,4362510372),(1815,3246955742287815188502),(1817,55531847393340),(1818,55529699713065),(1819,9371972910221762240575),(1820,1744480360882367976155257424183302),(1821,396361299577217041),(1822,137453651771549),(1823,14698299549),(1824,792729753295814796),(1825,121508987576373),(1826,1153061708850028766),(1827,13540261456164526620678),(1828,3579064689608527888401),(1829,572024230804963375),(1830,8707655931444088512645),(1831,224854423347252),(1832,53332018692149),(1833,1148553157863170223),(1834,486445941139349577),(1835,59380406591561),(1836,15771918490),(1837,819724957679845430),(1838,74357424408490929508909206),(1839,1153052362061488304),(1840,140204242903215),(1841,819754648856666166),(1842,116004651466837),(1843,396343707391172625),(1844,31435650374687562276347921),(1845,531454995149824019),(1846,6641512467009475428400),(1847,391847256133115929),(1848,69825498636350),(1849,53199119402182096639008866),(1850,864791188107345973),(1851,54429986775078),(1852,125355600715860),(1853,572010484694786101),(1854,121508920295477),(1855,8486529193584326156325),(1860,932344639540928658),(1861,66498557846091724097822860),(1863,932355076780138518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec183834d1431 0x10f42198375119e 0x2bd42634b4f8876 0x2ce4299849f07d6) (w 0x9840f781d095eb 0x253470f8ca70452 0x21ec07788cf15ea 0x10ec21e8433169e)) (q (w 0x1cdc4a8829d059a 0x1a7c05682f70c3a 0x23f444c80ab0146 0x11d4011869b0e7a) (w 0xa5c1b540ab88f6 0x239c0a589c283a3 0x250c4978a310156 0x1fbc284850d127e))) (q (q (w 0x1cf439b88fd12a2 0x10ec21e8433064a 0x16c34d869f059a 0x2ae23d84750046) (w 0xf0c1e48ce91295 0x387c4a683eb080e 0x15c30e82650452 0xf7407583ba8297)) (q (w 0x1d9217bcce919ca 0xc96487882b0e96 0x4dc387825b14e9 0x8b419280d517a6) (w 0x1244d5841e84b7 0x168c35d825b04ca 0x11dc23a861318d2 0x3a2c36281d084b7)))) (q (q (q (w 0x253465386f10bfa 0x36dc2c9858d04b6 0x52c49782f71296 0x20bc23b847b093e) (w 0x1cdc4a886f7059a 0x21ec14e82e71132 0x10f421d84330612 0x1cf447e8375119e)) (q (w 0xcec516414b8652 0x11e423d8e1f0bfa 0x13720e8c6f308ee 0x93c19d8a370d8e) (w 0x1bcc23b80ad08f2 0x1bcc1848346815b 0x1b1c51b8e8884b7 0x134c2838e8e864b))) (q (q (w 0x2b412d8101064a 0x250c3798df103a2 0x226423b84790296 0xc2450c869f05ce) (w 0x23f443d8375119e 0x11d4011869b0e7a 0x10cc21d843d08f6 0xc2450c8361127e)) (q (w 0x10cc1ba88cf10f6 0x2ac42d843b087a 0xb9c34d873d11fa 0x11d423d805b0d3e) (w 0x2b6419040ad8046 0x144c35d82f7119e 0x252c2ac84bf093e 0x18e431b86510e3e))))) (q (q (q (q (w 0x1fa449f85330f9a 0x2fcc43d80cd0ebe 0x29b464a8453181a 0x2ce41ce8cab072e) (w 0x10f421980ad0fb6 0x20bc415846b0876 0x2ac42d82cd121e 0x1cf447e829d0aea)) (q (w 0x1a6c39b89510dee 0x16c34f82e71132 0x2b6011847508f6 0x27d420d802900e1) (w 0x2b426f8505125e 0x1a7c23b80a305ce 0x8c23a847b00b6 0xa645a80ab10b6))) (q (q (w 0x21439a83611615 0x233c382887b16ae 0x23f439f8c5306ea 0x10cc23d82eb05ce) (w 0xb3421d843d08f2 0xa445a894710b6 0x8c02d869b0d3e 0x8e055847b08ea)) (q (w 0x932014c1010999 0x169c0ee405b83ce 0x28e71587c8810b 0x2ae1a881bd0749) (w 0x2b619f8df913f1 0x9e20a5c2b904c1 0x1dfc0ff41d180e6 0xb8c0a341ff800a)))) (q (q (q (w 0x1bcc1878ab484b7 0xbde00f899a853b 0x1602192c30f0685 0x4e2219c57d0896) (w 0x314038443b84ba 0x7e4356831e818b 0x112e255852a887b 0x11ae2da87070ce5)) (q (w 0x177223ac37510e1 0x11de331822107be 0xa9a23cc3751155 0x36fa23dc0830062) (w 0x241a033c06707b6 0x8c4bf45a786ea 0x2be01180ae8b6b 0x26da339c023149d))) (q (q (w 0x8c17a47658046 0x1f6e01189a485eb 0x28923f4c0231709 0x8c3e747ef8046) (w 0x162601185888f9f 0x5a415c0231751 0x8c49340178046 0x216e0118bcc905f)) (q (w 0x2e8244cc02315d9 0x8c00a48b58046 0x36011800c802b 0x29fa179c02305e5) (w 0x8c6be48cf8046 0x23f60118b1e91cf 0x27ca177c02305dd 0x8c48f490f8046)))))) (q (q (q (q (q (w 0x2e011800a923f 0x1752011c02305b9 0x14642ae42dd8c9e 0x290c444455d8b06) (w 0x24be33b85fe924f 0x27e249fc1df0499 0x7bc16e49438452 0x251e327899c85bb)) (q (w 0x15b44a5c67b015d 0x25b24a6c72f0e5a 0x2c7418e4951887a 0x1f7a4bfc6d50d5a) (w 0xdd459d49a5802e 0x270e3128b20936f 0x1aac4db8cdd11fd 0x27cc0a7890293e7))) (q (q (w 0x189434d49f38d5a 0x2cdc4b049f58cee 0x268c4ab4a1987ea 0x2896024841c9347) (w 0x2404516c67718d5 0x27cc4bf89b7120e 0x23fa4bfc6d90dae 0x19dc6bb49f3936e)) (q (w 0x19dc3128d929463 0x256a527c73907e6 0x343ff4a7f8daa 0x280a55ac015002e) (w 0x2b6639c8a038cee 0x2a12576c96711da 0x12142bd4af595b2 0x256456c88e8963f)))) (q (q (q (w 0x29fc36d86d712fe 0x25a253fca7f0e0a 0x2c8636a86ab19ba 0x1b5c57686ab19b9) (w 0x2c843828b210db6 0x6253fc97f14fe 0x2bb600a800d002e 0x3400a80171001)) (q (w 0x2cee57a89609643 0x23025a7c5070b39 0x1cf444381c5136a 0x2e1653f897f0daa) (w 0x1b5c39d8a351675 0x25fc53f8b850db2 0x257a4bfcb850e0a 0x36aa21ec6d9087a))) (q (q (w 0xc3c1a34a7f8626 0x2e160ac8aec9677 0x2cec268c4d116ad 0x2e5631386770c02) (w 0x91c3018dd714fd 0x1b2456c4b998d9a 0xc6c16e87129743 0x21ba16ec6a70d5a)) (q (w 0x1b644b048f391e6 0x1146fd4ba98dae 0x2f361ba88fe975b 0x35da5f8c3751201) (w 0x19dc3004a1f943e 0x22bc2ff4c478c4e 0x189c50f48af8c0e 0x1f2e27e87ca943f))))) (q (q (q (q (w 0x172a50fc677143d 0x20ca635c3c90c36 0x1aa46354c9f81ce 0x328631b8cc098d7) (w 0x162e34e858b0d3d 0x329e1a982471a71 0x1aac1e484f3096d 0x1ae03580ae99d3)) (q (w 0x287269cc6a90b95 0x37643f74a1d847e 0x33a629a8ce89a7f 0x1a726a4c2490c05) (w 0x1e426bbc69b019e 0x16723c8c2ed0376 0x1b1c4a684930392 0x158c26a83f709ae))) (q (q (w 0x22ba6bec11f0a12 0x34fc05786cd0d02 0x25e2340c24706a6 0x1a9c66c497985e6) (w 0x2ec61468bb09b2f 0x3400a80170fed 0x36de0dd80ae9b57 0x112a6dcc01510a9)) (q (w 0x15a4395444b8ad2 0x189c6b54dbf8e06 0x370e0fc8c6a9ad7 0x375e0e381b5015d) (w 0x29f26fcc2210bb5 0x1c044e74e058e0a 0xbbe12382ee939f 0x278a70fc11b1429)))) (q (q (q (w 0x91c4fc4e318d8e 0x29fc1a14e8186a6 0x345a742c8fd1d07 0xc443f84d179d06) (w 0xb72741cadd0686 0x187c2d786d5163a 0x91c6538d169d0f 0x1e443394d1786a6)) (q (w 0x189c6538e848f23 0x1b5474389509d0b 0x189c6538e8292a3 0x329e08f8353048e) (w 0x1b4c65389511149 0x258c4bf886715b6 0x34224a8c6d50db2 0x47c369895106a2))) (q (q (w 0x219c36c896315b6 0x34224a8c6d512fe 0x1b4c33b8b3709a2 0x213c36c885f12a2) (w 0x1022268c97f0db6 0xd8c2684adb80aa 0xc6a268c2570632 0x14844bf86ad1bca)) (q (w 0x134612b897f09a2 0x365a16ec61f05b9 0x148636c895d17e2 0xb762d7837505b9) (w 0x329e4768e751b2d 0x240c27a86ab160d 0xc6a16ec9f305ba 0xb7421e46ab86ea))))))) (q (q (q (q (q (q (w 0x1ab635689a2887b 0xfcc4d1cd331385 0x2f3435649f392a2 0x336c4d146ad85ba) (w 0x7e469c83c9126a 0xdd46cb8bbb12ca 0x134412b89510db2 0x329c356843d05ba)) (q (w 0x237221ec6db0d5a 0x1b6448086db13e6 0x23e2356c43d09a2 0x7e447f86ad18d6) (w 0x10f616e843d120a 0x2c82356c0ed1065 0x28c24d1c53d0a7e 0x47c4f1c9e30d8e))) (q (q (w 0x1c0c00b49f38ac6 0x27cc46e4bbb8e02 0x134421e89b71202 0x10f64a886db0db2) (w 0x134636c852112a5 0x24cc6e18a1912bd 0x217c268850d12a6 0x254436c86d712fe)) (q (w 0x53468444d1887a 0x214446e8521823e 0x1b6c4bf86d3136e 0x36e221ec4d1087a) (w 0x213a268c00d002e 0xcc2ec49b795b2 0x10f436d89b693e7 0x25424dbc97f12a2)))) (q (q (q (w 0x25424dbc9b70e0a 0x2544382843d15ea 0x2b665d08e289433 0x25443698a19023e) (w 0x23ca4dbc9b7087a 0x10f64db843d0db6 0x11545f585691501 0x18a4584867d0846)) (q (w 0x15a628583f300de 0x46c340806912f1 0x25443698e8116fa 0x217c21e889d06a6) (w 0x226a340c97f0db2 0x26de21e83751b2e 0x47c4db8ad9111d 0x25fc3698849113e))) (q (q (w 0x26de340843d12a2 0x1a044a886d31729 0x23a24dbc9b7048e 0x22342b488e319d2) (w 0x2a144bf884f087a 0x26dc47686d312a2 0xb744774a198db6 0xb7636d89b71432)) (q (w 0x397c6df865717d5 0x1ce433b82f11746 0x2a144a886d30c46 0x1b6c21e89b7111a) (w 0xc41134a1985ba 0x126c06486590506 0x397c3518dbf17d6 0x19dc17886271746))))) (q (q (q (q (w 0xb741ad8a190e72 0x2a14427888d0ad2 0x25fc18c86d3136e 0x32621e89510db6) (w 0x47c2b1850913c5 0x1b644bf8849113a 0x89e064843d12a2 0x89c3408247143d)) (q (w 0x89e36989510192 0x3241138a2d1509 0x169c66c40c992a2 0x32436b86a712b2) (w 0x89c1a884b4844f 0x23c44bf88650da6 0x3245d486d70db6 0x11c39b8d7c844f))) (q (q (w 0x23c408f856309aa 0x21945d485090db6 0x259c54186d312fe 0x32606486d7044e) (w 0xd1a113c5b71a91 0x202216ec6f10496 0x200221ec0e701da 0xcfa25ac0e701da)) (q (w 0xc3c6ec80af0496 0x1c7a2b4c1550de2 0x15f2340ce4b0bea 0x7e45f046a7833e) (w 0x25fe1ba888a92a3 0x229a4dbc2291831 0x1bc46d849e386ea 0x287e73d88209433)))) (q (q (q (w 0x53407380ed1432 0x1f12516c50f023e 0x1c5c37c86fb078a 0x2c7466c85351686) (w 0x253c452893b12a2 0x137c51688db1252 0x50c50c843c914b 0x10f2452c8a5029a)) (q (w 0x18dc3404a2d8016 0x2a0653685310a6e 0x17d2541c1f30e8d 0x2b6629885370c6e) (w 0x221c57accaf10f9 0x22945cac86d08ea 0x309437e87c8914b 0x127c1c88a2b17fa))) (q (q (w 0xfc59f88349743 0x1c4004ba98076 0x2f962378be49833 0xc72635c54f1a59) (w 0x344a653c11101aa 0x2b646f14cdb8702 0x153c6558b391626 0x32bc4a989151136)) (q (w 0x2b64728895a95b3 0x229428585df06ea 0xe0469486ba95b3 0x1bf46778a2b0c7a) (w 0x10cc29787cc99d3 0x32ac5f24d138afa 0x344c0cf81a71742 0x1f0c3de876f19d2)))))) (q (q (q (q (q (w 0x31ac62c83ef0f76 0x234c468854f093e 0x231c46688db1116 0xfec2858ad91026) (w 0x137c194812f114a 0x5341a048a58bbe 0x2e861ba88d495b3 0xe040be8a590639)) (q (w 0xfc43e0878499d3 0x5342b4423d847a 0x1c24576808302ea 0x14b445d8b3d0ce6) (w 0x33a43b880b11672 0x20e44a2812f0332 0x2cfa2b4ccab1076 0x2fcc5f2876b194e))) (q (q (w 0xe741cc82d10702 0x143c4ae83fb0ad2 0x177c194812f0a42 0x32ac41c89450de2) (w 0x220426f88d5113e 0x22944aa89691742 0x128c71582608a43 0x1c8435d82b30572)) (q (w 0x29c458d866b0c72 0x1024202804f078a 0x2954725854d0af2 0x1ef43b183f10dee) (w 0x6a43b987750ef2 0x206c47d84bf0bbe 0xf1626f861d11ea 0x199c36884cf14d1)))) (q (q (q (w 0x5ec60687250dea 0x1bc418783c50aa6 0x254448285af0a1e 0x137c48188f91212) (w 0x319c11e8264878b 0x23405c80551cd2 0x23e425f861d078a 0x137c2ef83290a1e)) (q (w 0x2d9c1ea423d9206 0x30944f5800101aa 0x1f0c3da876f0222 0x31641f781790f76) (w 0x24042a7849f18d6 0x4bc11e83fb0a16 0x242426f85df0652 0xae4347423d9206))) (q (q (w 0x19ac34d86a50e42 0x11f423f87c50c3e 0x392c2c1864f0a9a 0x1cfc37b853514aa) (w 0x254448285af047a 0x187448488f511f6 0xf1626f890311f2 0x2f9a267c0ed077d)) (q (w 0x2ca439085830c6e 0xe1c37b853514aa 0xca41e287630f5a 0x23d440d88fb047a) (w 0x223c47c88c51212 0xf1629084df1206 0x240c48485531ac1 0x160a2b4c52109be))))) (q (q (q (q (w 0x15a41e284830a6a 0x8f448184df11f2 0xf1629088c5111e 0x28ac7258183070d) (w 0x1f0c68987af0dfa 0x31ac62c83ef0f76 0xfec28589010a9e 0x177c194823d078a)) (q (w 0x231426f88f511f6 0x14844818909111e 0xc7211ec52111fe 0x1bc46fd43878d72) (w 0x8f611e8353048e 0x199c19f86cd115d 0x153c12386f10e3e 0x14860768820878b))) (q (q (w 0x31622b4c0ef0479 0x3c43fe45798202 0x1de650c876f81d2 0x8f62b4823d069a) (w 0x21fc2b4c54f18b1 0x50c11e47af90fa 0x3a40788832847b 0x1f063ed82aa8f6b)) (q (w 0xd1c1b582c5049d 0x22963ed82ae849f 0x79e1a381e706d5 0xdaa035c04100d5) (w 0x1332457c9f9058a 0x21da534c03b007e 0x93a5b3c88507d6 0x2cc3b84ba183ce)))) (q (q (q (w 0x33bc2f186ba99d3 0x34a658e8e509a27 0x28b445b4d339cf6 0x329a699cd331a73) (w 0x19a4653c7cd0ed2 0x14dc29884c91a93 0x153c1c38cdb19de 0x24545e686f71672)) (q (w 0xe1e4ac8953127a 0xedc48c854f098d 0x1af43394d61876a 0x365e1c8857c9afb) (w 0x34d426e4db19652 0x32bc29a8db10a92 0x47c28588d107ee 0x234269ac4df0de6))) (q (q (w 0x236c69a88d319be 0x2e565ca823d1a66 0xc3c379811f15b1 0x298c1c08d4895b3) (w 0x14cc37b8b290e3e 0x1dc2699c3751672 0x34d61cb839905a2 0x17a412cc2590641)) (q (w 0x27143b885a9073a 0x25926a4cdcf0c26 0x2bb413381f915ca 0xe7436287090166) (w 0x352405882d10ce6 0x155c69a871d167a 0xca4299850f1a66 0x2ce4229883b123a)))))))) (q (q (q (q (q (q (q (w 0x1bdc6e783750e26 0x20e430984df1176 0x2b644aa895d128a 0x25a444f8967025e) (w 0x8f45ca88d51102 0x303405d8b9295b3 0x2bb6725857d0af6 0x2bb42a48df10d59)) (q (w 0x142c47f83f70a6a 0x206c47d84df025e 0x1ab6438800b0dee 0x153c576853511fd) (w 0x4bc23c86ad1202 0x1bdc40d88fb09be 0x1ab465788fe8d5b 0x2b6446289091206))) (q (q (w 0xb1470946ad847a 0xc3c1b5833f15b3 0x34ce2d38cae972b 0x36c26a4c65f1149) (w 0x2b0a6dcccaf0a6a 0x3bc43f834d060e 0x2b0c379887e9587 0x77c4fc4ac381de)) (q (w 0xc9c07480f10ffa 0x404077834d060e 0x1ab4561854f18b2 0x370e077887e9587) (w 0xe62709c0ef10f9 0x2b0c7094e518aee 0x3bc4404ac38d5a 0x2b0e56186ad1d07)))) (q (q (q (w 0x1ab2743c0ef10e1 0x2f72356cac315be 0x2b0e3908dcf0cd2 0x3a26356829d0a1d) (w 0x21b457ac47515e9 0x287e0768a1e9d17 0x287a746c1af1b6d 0x39c356835313ee)) (q (w 0x3a4673d886c9d1f 0x3a3a749ce7b11a5 0x3a44749854f0af2 0x10f22bcce890a16) (w 0x21f41a986f3140e 0x3a262bc86ad0a1e 0x18c40d38bff0d35 0x199c334864f138a))) (q (q (w 0x378c6e78cdb14da 0x1bdc59c85370a62 0x20c448a8bcd0a9e 0x23444a98959127a) (w 0x37ba5ffc4df0a16 0x14c433489c5034e 0x378c6e78cdb0a6e 0x24cc37b83751672)) (q (w 0x53a747c941106a 0x358474784c90d72 0x2ce45408de29d1f 0x358474785a70dee) (w 0x232c6b388d29503 0x2612540ca8111b2 0x22e26b3c55308e2 0x359c05887ef1afa))))) (q (q (q (q (w 0x15dc43f839d1b9e 0x20d437b83751672 0x2a042a7896111a6 0x404021811f061e) (w 0x137c39f8bff1d12 0x15e43568257047a 0x15e60768c9e8aef 0x15dc356835313ee)) (q (w 0x1ad44a185ea97ff 0x2ffc4384943898e 0x31644804bff8aee 0x2ffc080811f11fe) (w 0x3b44384bff8aee 0xfdc26e8df1077e 0x1bcc08f850b140e 0x2ffc2a4854f1202))) (q (q (w 0xd4c11e8577103a 0x27c43b7423d8d5a 0x2ffe07783530aef 0x327e07480f11001) (w 0x8f611e8bff0d59 0x2ffe10382171001 0x359e10382171011 0x35f607680e70031)) (q (w 0x1e0411c4e899102 0xd4c4fb4e8f8e8a 0x8f435681431d12 0x3a260788018847b) (w 0x2ba6dcc54f1b71 0x81413c82d705ca 0x39c4fb87f09d2b 0xd4c443814301da)))) (q (q (q (w 0x236a11ec23d0d5a 0x29fc56846ad95be 0x153461b4a7f8d9e 0x2b7e23e858295a3) (w 0x2f3a5d0c30f1741 0x278c6574c3795ca 0x3a66410800b1d2f 0x21b41a680ed01ce)) (q (w 0xc8274dc34d1cf6 0x2c4554e9d88f2 0x3a7e07680e71066 0x3a6e74d8ea190e2) (w 0x7dc3a28d470ebd 0x201c43c82fd05fe 0x336c18e832110e6 0x3a6c69c84751956))) (q (q (w 0x3a9605e85809d47 0x19a44e281a7073a 0x14c46e78de319b6 0x153c2758b390a6e) (w 0x3a8c44d4cdb8dee 0x3a6c1a688d11d36 0x3a9e2288d949d47 0x23fa754c54f0991)) (q (w 0xe1a74dce9b1d46 0xe1e2ef89711cf6 0x2342751ccdf11a5 0x36e443f4eab9c26) (w 0x25c47558ea301de 0xca40978693070e 0x22ea1c3cea11d36 0x2204349cd7d0016)))))) (q (q (q (q (q (w 0x172a1c3c3871afb 0x2c43394d899b12 0x34ce69989589d37 0x234269cce7b1a71) (w 0x3b40738d391d32 0x34e4748887c9a73 0x23f450c83bc9a73 0x1de274cc6f1023e)) (q (w 0x221474c87af0202 0xd3407480ef01e2 0x1de61c3823d1a72 0x133a293c5270961) (w 0x240408f84d7095a 0x11e42a4854f0016 0x32bc29a8aed08ea 0x23ec11e812f0dee))) (q (q (w 0x241c378881d1036 0x1de446284f5070e 0x133e6b98264870f 0xe1e3bc838711fd) (w 0x2bb23d7c0f10779 0xe1a576c6f70a6a 0xe1e6be87791d0e 0x250a3bcc11f11f9)) (q (w 0x18441f580298052 0x281c07683bc91fb 0x250e1a9811f0ef2 0x280467e81170681) (w 0x18bc50e842107ba 0xa267ec06f06a6 0x182c743c3eb0a9e 0x5444578db69d33)))) (q (q (q (w 0x22be35e86c31306 0x27aa6dbc6111d0d 0x3a8e49c8e878792 0xa2755c95912c2) (w 0xa643b8b670c22 0x1fda4a1c0e71285 0x47c7424ead81ce 0x3a1612386f106a6)) (q (w 0x1bc43118da71425 0x1ac41e24a13848e 0x3a2a1e2c54f0992 0xe1c11e86f31286) (w 0x3a2e74989529b4f 0x39c749ca1f0879 0x3ac61a98a071d5f 0x13341ba846f19b5))) (q (q (w 0x35845348eb10202 0x3ac6745854f1a66 0x278c00580e7143d 0xe1c75888d1195e) (w 0x444574a1f9b4e 0xe1c1a9823d1d5e 0x153c54048af943e 0x2f3466d4a1f9d16)) (q (w 0x358462c8a69127a 0x2342540c54f1a66 0x22bc0808a8118b2 0x22be6d38e8b0a9e) (w 0x40407389f71d25 0xd4c457806f143e 0x369c4b88da7070e 0x3a4457a88d0915f))))) (q (q (q (q (w 0x4041e248af915e 0xd4c4b88e8b1d02 0xe1c11e88af1d0a 0x22be3798942878b) (w 0x23fc275854f15d9 0x8f409788af1202 0x21c440d88fb070e 0x220434983c5878a)) (q (w 0x36dc49b43c5878a 0x359a457c97312be 0x8a413c81ef17d2 0x33fc1148aee9287) (w 0x37b41798942943f 0xd4c0748a1f0236 0x22bc6e180ef10ee 0x22be316860906a6))) (q (q (w 0x25aa4a1cea312b1 0x22be31688af1d56 0xd4c179811b0681 0x1fdc74c87de943f) (w 0x85c10c8bff0ffe 0x22bc50f8283144e 0x25cc1a980e9060e 0xfdc3bc8bad078a)) (q (w 0x22be11e838706a6 0x2cfc0808a071d11 0x24d44ae897107d6 0x1de4457896712aa) (w 0xe1c1a983c501d2 0x370a457c3f7047a 0x3c45de4a818de6 0xa2576c2190c5a)))) (q (q (q (w 0xd4c014c54f01de 0x250c4b54aef92e6 0x1afc5408aed15de 0xf144578e830de6) (w 0x281c3d748af870e 0x1ebe1a9811f0ef2 0x287c4f682170505 0x33f418383530c62)) (q (w 0x3a45d687af07f2 0x8f41c38353078a 0x1141dd47af915e 0xd4c4e48a1d07ba) (w 0x18c4074842113da 0x1ebc37983f901e2 0x8f41c383c5115e 0x22be3788ae88f5f))) (q (q (w 0xc1c1c383530f5e 0x86419347af878a 0x287e18383531287 0xd4c400813f140d) (w 0x23f44c4413f80c6 0x26262a7897306a6 0xd4c4c487dd0ffd 0x1bc031813f060e)) (q (w 0x182c1f58a6a827f 0x24d44ae896512e2 0x4fc3eec96712aa 0x1de402483c5143e) (w 0xd4c3d7806f07ee 0xf14074823d070e 0x1afc0378aec827f 0xa44f887fe847b))))))) (q (q (q (q (q (q (w 0x1f741a989731b86 0x1bc0318049047a 0xf1409f80e90de6 0xd4c45783870f5e) (w 0xa61e28307070e 0x2c07680e70fe1 0xa409fc8871182 0x8f620a83f68053)) (q (w 0xe1e3b182d1187d 0x44c3b4876d19f2 0x11cc33683b50aa6 0x17ac1818a590076) (w 0x26b40c889771cee 0x184c1be83c58466 0x1aec38d85e8882b 0x22f41e488b08e37))) (q (q (w 0x1ebe1e885ca8ef3 0x1f7633382290c01 0x1bf4199822f0cdd 0x153c5158a590e4a) (w 0x25c605c8ea4926b 0x1da43b683870e89 0xc0c0c2866d0226 0x389c0c889770602)) (q (w 0xe1e1be8233135a 0x389c0c88e7713cd 0x33aa4b9c2330c26 0x262630185fd03be) (w 0x2e4a4f3ce7b11d1 0x2e6c2c183e91cd2 0x333c31b866717ce 0x14d452a8b290e42)))) (q (q (q (w 0x18744a889050dee 0x23d447d850f11f2 0x241c48b88ff1036 0x151c117822916ea) (w 0x1fd449a495189be 0x240463583ef0f7a 0x2dd44a883fb0a16 0x34e446e88c511fe)) (q (w 0x3bc26f8029025e 0xa41be89e6926b 0x279e07788c292a3 0xa449a837d12a2) (w 0x11e40058578926b 0x287e47f8caf12a3 0x287e50f80ef1189 0x3bc4454935926a))) (q (q (w 0x223c44d8e7b14d7 0x352a349c693126a 0xf4198493586ea 0x33544414a818076) (w 0xf14563888515d3 0x21ac28588770c3a 0xdf429a8db910fe 0x4bc437886d10fa)) (q (w 0x1a4c0148af509be 0x2bb60cf8b8c878b 0x21c434983c510d1 0xf1634988810d26) (w 0x39c349c0ed10e9 0x1b0c6f94aef8016 0x1a4e51b869295eb 0x2e364378e7b13cd))))) (q (q (q (q (w 0x1ffa5cdc02911d2 0x2eb600580e701da 0x1c842a486670d2d 0xcd411486b314b2) (w 0x44a34bc6ef0662 0xb441cd4be78ed2 0x40434b4bff8332 0x1eba34bc3f3170e)) (q (w 0xd421047af83f6 0xfa42f5442193da 0x336e0778d3893db 0x1a5c43b8ac715d1) (w 0x10542a4886b110a 0x14d47388b2910fe 0x336c434887d1d22 0xf140978b9b06fa))) (q (q (w 0x10561058a22878b 0x21c2511c0bd1309 0x1f1a1e2c3c5143e 0xfa46924a1f8466) (w 0x8cc30985ed104e 0x2e6e14480ae95d3 0xc5c0ab8e110029 0x16e618b85b899b7)) (q (w 0x44a675c20b0ff9 0x33c267ec49f0946 0x1bdc1be8b391ca2 0x1fec24080cc99ff) (w 0x301a240c66f0bea 0x2cd448b47fb8dee 0x18541f58cba966b 0x25cc1c34c0789d2)))) (q (q (q (w 0x35f21c3c37d0c26 0xb5c72043c5878a 0x84c10288749977 0x11cc2388724840b) (w 0x39c07687de9a4b 0x34e64ee82ae9a67 0x1c843b682bb0ec5 0x349425c86b119fa)) (q (w 0x250e1ac894299fb 0x15de43683590aed 0x1ed26a5c0e90ff9 0x1ed64ea88c513e2) (w 0x69c1cd80bd0b05 0x160c15a8a2293ab 0x154c3534a238736 0xccc67e83348d4f))) (q (q (w 0x33f61be89d50d4e 0x3bc3fe82171375 0x369e1ac80e913e2 0x2372575c60b15d5) (w 0x2c2904b8d971a 0x34e26dbc86d01ce 0x20cc69cc07f0426 0x11e4327800b01ce)) (q (w 0x1bdc4388caf14aa 0x3bc43547b58f6a 0x14d435c8cfc9be7 0xdf40978a81160e) (w 0xa43da84f5171a 0x3bc46843c5878a 0x21f467f83750f6b 0xa41e288e911fe)))))) (q (q (q (q (q (w 0x2e40bc87708053 0xf161cb83990562 0x3542014c0291af9 0xdf41ba8917078a) (w 0x2e3602a8748878b 0x33f607480f10fe1 0x25a44ad8d290d59 0x186462640298052)) (q (w 0x32de1c78cb68d5b 0x34a62818b5f10b9 0x1bfc2a68d970e45 0xecc25d89149aa3) (w 0x153439143b7876e 0x38ac5c74d978dfe 0x288c3904e2797a6 0x1d143ab805c9447))) (q (q (w 0x15c0f88c0e8eaf 0x390600e81f900a2 0x8043908c9517e5 0x1d043e4877b0c6e) (w 0x2c4c01085c514e2 0x14cc29c83210976 0x2cac35c82fd05fe 0x20e45af831d0dee)) (q (w 0x39ec4308945123a 0x260a5afc02906ea 0xa2448889d10e12 0x22dc1548aab133a) (w 0x2c4c190864f03de 0x21f472d82cd061e 0x2f340d28cff073a 0xa45af885d12aa)))) (q (q (q (w 0x2c4e0ac84d09223 0x2d7e33982ed1339 0x1f5267fcd730271 0x100c242805d0eb6) (w 0x160c09d80b71862 0x17a202ec4f7097a 0x1f5458f44038572 0x240a3adc0cd17ba)) (q (w 0x2f4c0514b1f84de 0x2aea051c4f717fa 0x18ac6f1851507ee 0x177450686370c3e) (w 0x171422889050f8a 0x12f4480849d0786 0x193c70d8bfd19ba 0x1bdc47a88fb14aa))) (q (q (w 0x214447f84f70a6a 0x23fc58f81ef1206 0x2b22488c0291222 0x13dc6194abb8c2e) (w 0x30c6315869e963f 0x2fcc3b581151595 0x39465e9838106fa 0x31ca06ac0d50d75)) (q (w 0x7c25e4e5b99f2 0x3cc3f54e718276 0x21a4444800b01d6 0x22040058c8e9cf7) (w 0x27c46474e819176 0x2b0c6504e838696 0x11344ea87211cda 0x1f6c3524ac38b06))))) (q (q (q (q (w 0x1bcc5c88cb70c12 0x2b0c1be88c3061e 0x204c40a888b06c6 0x36c432786f7118e) (w 0x6942c1847d1aa2 0x1a9c5114ac3909a 0x232c56388d68d4f 0xb9c35286310c5a)) (q (w 0x160c745847d1586 0x295474b864f19be 0x69437b8535195e 0x30f2511c84d09ee) (w 0x2b0e423884b0016 0x29543278adf0d41 0x1bdc39086670a6a 0x3fc16681a509ee))) (q (q (w 0x244439f8a231586 0x38bc2424adf8052 0x3343b587d5022a 0xdfc1c0837d17e6) (w 0x2f4c2c1844d17b6 0x13dc52a8c0919be 0x45629a86f7034a 0x1c423eac6530e21)) (q (w 0x2c7c08a4cb78ca2 0x354673d8115834a 0x36c602b861d04cd 0x288c56f8d511585) (w 0x2b7e01489110e7e 0x1a9e39184710d4d 0x69458f86f70a6a 0x354612b8ac309ee)))) (q (q (q (w 0x160c71d84f71ca1 0x30246dc84f7034a 0x2c7c29a86f709ee 0x2b7c6a88ac3034a) (w 0xa4488873f1446 0x12b409284d69447 0x35461108d4895bf 0x26a407980eb0781)) (q (w 0xa245984db98016 0x197c4d4869f0552 0x2c6e34b31843e 0x321a6e3c883117a) (w 0x39ec0188d0b13e2 0xec71c49f1864e 0x1c641c68a229c5f 0x315662a81349447))) (q (q (w 0x38e651181ef1375 0x1c641c680291585 0x21bc0058e629c77 0x39ec1a58e519152) (w 0x38e41be81151d0b 0x11345ee41159c76 0x320c2c18637059e 0x2c3439080ff13aa)) (q (w 0x1bdc0d284f70e46 0x1a9c0d28b1f0a6a 0x13dc58f811501ff 0x14d437b8e3b034a) (w 0x35fc71f8bd0822b 0xf8a353c30f167a 0x393441049d5805e 0xd045c881250fb6))))))))) (q (q (q (q (q (q (q (q (w 0xdf4461830f0de6 0x3fc005864f102a 0x3a5c4368cdf11a6 0x1bdc51181ef161a) (w 0x13dc0d288130a6a 0xa44888115109a 0x21b258fc38d0e32 0x230c1b18e970d4e)) (q (w 0x45451181ef06fa 0xe3438c80291222 0x69427b80ff163e 0x14d408a884d1026) (w 0xe3448880290dee 0xe4409a40ff8e32 0x244474088d4822b 0x1a9e07f8719071a))) (q (q (w 0x291221dc43b0661 0x6843af4911841e 0x291615a89849447 0x222410e820b0fd5) (w 0x81c10b87e6963f 0x109210bcb1f0422 0x3da58fc0250066 0x138c6b74b9181b6)) (q (w 0xee42f344e3893e 0x3bc4414e39876a 0x274e31889d29c77 0x11f420e4e4d87f2) (w 0x23604681aa9d03 0xf8a290c0e70a41 0x3bc4374e89891a 0xbcc6d180ae9d17)))) (q (q (q (w 0x90c13d4da38c62 0x3a4631882f31b46 0x3a4e43f800b0969 0x34d274bc3910271) (w 0x3a66655839902fa 0x335a731ce6310dd 0x1c1c00a4cd78016 0x14f429f8cdb99b6)) (q (w 0xc7462183209d47 0x3a960108a709887 0x5d2755c05704c9 0x3ac61448eaf8b6a) (w 0xee42e34eb386de 0x319c6324eb58766 0x31be0cd8c6e98cb 0x22fa75bc17d0ee1))) (q (q (w 0x22a266bc88519ae 0x3ae640c886f1b72 0x36e467280eb1831 0x98a60cc87f1172) (w 0x1d7c3b081d703b2 0x38720ebcc951956 0x7664a0847308e2 0x1d8600a800d1349)) (q (w 0x2f424d2c19b1445 0x1a6a511c52b0106 0x33ac4354ce58c9e 0x3bc074832701e2) (w 0x2a8a675c3071586 0x4ac5e24aa38de6 0x1f52127c307049e 0xe467447d58a72))))) (q (q (q (q (w 0x36e674c872299d3 0x33042d28d210b91 0x34863ea87110a66 0x21ba70ecac31099) (w 0xd2c4f84e9993ce 0x3af618482571d77 0x3afe6098c1118f5 0x130411c8c230975)) (q (w 0xbf417f85e70bd2 0x127c18e83210d6e 0x212c14e88b88983 0x214c6c589249847) (w 0x155c15a89869d83 0x2ca439083970732 0xad45da49878dee 0x1a9c2ba8987072e))) (q (q (w 0x298a4c3c6f70e42 0x139438e8637194e 0x2ed667c833494c7 0x49e0218127015d) (w 0x1a4a653c2ff0639 0xb1402d469394fa 0x89e378822680b7 0x34224e7c6e9139d)) (q (w 0x1bb459d4d098dda 0x36fe3758dbe9d87 0x34a216ec30f05b9 0x1bcc56f4d298aea) (w 0x1486077852095bf 0x245a2a3c0c90a8d 0x1b8c6f649178192 0x260e18789829bdb)))) (q (q (q (w 0x138a5f2c03f17c9 0x1ce41d444e38dc6 0x2c660648b189d8b 0x2c22033c62900cd) (w 0x1b0c5cc4b098a16 0xbbe37882ee9733 0x3a5269fc3531a7d 0x1b7c6354e958022)) (q (w 0x183e3078a1e98d7 0x1d6250fc0071aa1 0x188c68b475989e6 0x2536376894c9a2f) (w 0x79a1a2c3b90689 0x32449a41e78622 0x301e3718c06926b 0x12024b9c6df12e5))) (q (q (w 0x13d463a448188e6 0x1a5e370869698eb 0x2cd26a8c09f1c05 0xe47204b358192) (w 0x1d6e642875a9c07 0x2c22652c3091949 0x1bb469f4b098c52 0x31ae2708c6a9a7f)) (q (w 0x345a307c6e50c1d 0x185c1524d178de2 0x2ba63728ae8854b 0x3ada6a8c4371aa1) (w 0x39061cc83970172 0x6040bf8a590669 0x3034359833482ff 0x27cc5de417982f2)))))) (q (q (q (q (q (w 0x3400b8c2c8303 0x149e072852693e7 0x34063708d0115e1 0x171a17bc1a105ed) (w 0xf42f54eb78ca6 0x33a41334ec7807e 0x184430589369d93 0x3b362d987fc9d97)) (q (w 0x1342767c3c90b21 0x3b461878b3d1c7e 0x179a5c6c04f1719 0xfac2718ed38e3a) (w 0x1c746a089f89dab 0xfac59f84e30202 0x3b5e08d8a3a9a83 0x18ac03283dd1c29))) (q (q (w 0xa744578e4c80cb 0x3936286835300de 0xdfc1c08ec90739 0x3b6601a83ba9d93) (w 0xcc276dc00b1995 0x1f760858d010fba 0x3406193830b1995 0x318e246866118c5)) (q (w 0x3a5a76ec4a50991 0x2bc274bc3410202 0x30644694d5d9aba 0x35760858d5c9833) (w 0x121a76fc3751a75 0xb443e8c75d0fa2 0x4e41cd8109059e 0xc3c10c8b449dc3)))) (q (q (q (w 0x3b8e6e78984968b 0x2ce422985191941 0x19742ee4ca194da 0x3b9e32283709dcb) (w 0x37162198dc50b01 0x3312276c54f09d9 0x14e43e24ee98b8a 0x3bb631b87c49dd7)) (q (w 0x522777c55f10b5 0x33aa778c307069a 0xc6470e8ceb869a 0x3bcc745884e9de7) (w 0x384c42e4ef386fa 0x24e46c588949deb 0xc3c30586190c2e 0x318c01983e49b17))) (q (q (w 0x3bde42588471da2 0x246277ccdb7114d 0x7d44708891053a 0x168c5f483cd03f2) (w 0x47c5698ba0879b 0x24cc379829d0a12 0x168c76383f7079a 0x36221e6cd8b0bbe)) (q (w 0x305c3404d8983f2 0x341260bcc090f9a 0xee476088910766 0x362c2ba83cd182e) (w 0x1b5437b8c09061e 0x1c7c3d784c0879b 0xbf458d8a63131a 0x168c76a86bb1216))))) (q (q (q (q (w 0x2ea424f8ca71812 0x130627286d5097e 0x1da41f781110995 0x3a1c48587cd0f76) (w 0xf3424f84e50982 0x1f542998ef9194e 0x36645368b391812 0xdfc1c0837d0dee)) (q (w 0x3bcc77b86d51b16 0xfac76988fc8223 0x254c4ac84ef0b46 0x226c1a9829d115e) (w 0x23446c5830f178e 0x1b54088885d1262 0x8146bf41119de6 0x1c244468beb01ce))) (q (q (w 0x21bc3498d890e0e 0x230c45486170792 0x44442788e311d2 0x278a088cef306fa) (w 0xf361ba82059b6e 0xe3477981111bce 0x318c07683e48223 0xc3c59e8e3f1b56)) (q (w 0x218c4778883117a 0x3aca088c37d0222 0x215400784c182ae 0x2c0418c6307b6) (w 0x213c42588471da2 0x2b0c6f34d0586fa 0xdf46758e8a9587 0x362e0888d051b13)))) (q (q (q (w 0x3b226f3c30f1c99 0x31e4444892705a2 0x10d2745c37f0702 0x301463183db01ce) (w 0x2034434800b1c7e 0x14cc7458b3d178e 0x194c3288c091672 0x1bdc2ba86d50e26)) (q (w 0x15ca745c30f1c9a 0x20c53b817502aa 0x1e442328c050d8e 0x21a423581bf1c7e) (w 0x1864451880d1112 0x393477c8e8b0c16 0x21d23c8c719061e 0x318c1ed8e8b81ce))) (q (q (w 0x1a4c383870917d6 0x1e44454886f0016 0x2f1c44d469386fa 0x23a4468830f1c9a) (w 0x444682837d0d26 0x34146c583cd1b16 0xf6c75646938222 0x2cf471f8dab18c6)) (q (w 0xc3c44188bd0016 0x444349886311de 0x1a9c42e411186fa 0x1b5438c838d0052) (w 0x14fc768884a8d27 0x4441be884f108e 0x341667587918d26 0x14b468283cd1671))))))) (q (q (q (q (q (q (w 0xf363c886930222 0x2faa3c8c3750e29 0x14f429f88a9160a 0xc24582c37d10de) (w 0x34143c888c29a0b 0x14b41be83cd0dee 0x2152088c6930222 0x261a1e6c00f000e)) (q (w 0x1e4637b86d51b72 0x216470e8d0586ea 0x44434985751006 0x1e42726cceb1b17) (w 0x39344668813040a 0x362c08886930aea 0xb4c13981aa9b17 0xe6415a80b9181a))) (q (q (w 0xdd40d5c721072e 0x362c71a86d50dee 0x9ce08886930aea 0x362a169c2b51c81) (w 0x9cc41e89491a0a 0x9ce08886930aea 0x25660b80950be9 0x3872682c52d0a55)) (q (w 0x200c36a8575078a 0xf16349884f10b2 0x279e4378e3513cd 0x32ac1cc81791a69) (w 0x32ae5408d250daa 0x1b541c383b517c5 0x1dd4046839a870f 0x155c3a68cc10bea)))) (q (q (q (w 0x325a046cd250aaa 0x23404a45558a66 0x3ad204ac6d50e42 0x155404a8c830e1e) (w 0x2ca427c83c914ce 0x1b5437b87210faa 0x21dc07788ca812b 0x23431a8bc88eeb)) (q (w 0x119445c853d0a7e 0x21ac45f81bf0d2e 0x325e28685490aea 0x33e42328bff0ebd) (w 0x1c443d786bb0a5a 0x23432885a50cd6 0x1c843ea849f0aae 0x1dd459485490dee))) (q (q (w 0x2a041c38935012a 0x1b5430c8cab1a4a 0x268c232408d8aea 0x23443f81bf08d6) (w 0x325c6db8cd70d2e 0x1c8459485490faa 0x2543ba850d0dee 0x34945408387126a)) (q (w 0x15d436a86191956 0x1c3c2c88918811b 0xecc4928eb50d2e 0x2543ba850d011a) (w 0x32ac49a8b290a92 0x349454083870aea 0x1a4c4f386d50c32 0x39d474c408d878a))))) (q (q (q (q (w 0x239436a838d130e 0x9cc04683c5102e 0xb4c1cb43878222 0x2a046928b290e42) (w 0xb4e2ba86f70daa 0x2b5434bc70f0979 0x222a49ac4f90792 0x7bc4ec49879cf6)) (q (w 0xf0c2f58a050452 0x1bc4e98e1507d2 0x261c3ba850d0c62 0x1b541ba85a3126a) (w 0x3bc50b886a926b 0x268e037863106b2 0x27663ba8987040a 0xdd42ba8935012a))) (q (q (w 0x185c4ec409585a6 0x1a4c1698375012a 0x444139808d078a 0xfcc469408d870e) (w 0x29ac434409591b2 0xdd471d88d6870f 0x234477886305a6 0x236088869304e6)) (q (w 0x124c139c6310d3d 0xf165e687b485a7 0x15d41c686f71b72 0x21f4418893d0222) (w 0x23436a869310ba 0x6ae36a81aa8f6b 0x1ed408886930aea 0x21741c683c50dee)))) (q (q (q (w 0x3b92046c08d10fa 0x130421a411187b2 0x14fc631808307be 0x212c402800b1da2) (w 0x234423837d109e 0x1a4c2ba87910d26 0x2b0a1e2c8591006 0xf161e284c1871a)) (q (w 0x762148c29106d5 0x35023c8c8e5053a 0x22c445f87c50c72 0x1a43f747b5915a) (w 0x18b410a8a211c02 0x308a3f7c35316fa 0x29b432787ef0f6a 0x1b5459c85330a72))) (q (q (w 0xc3c1a988af0b76 0x139427c89328f6b 0x1ed614e8de70f6a 0xdcc232856502c1) (w 0xc5400584431322 0x1a0c1fc88250026 0xb242fd876504aa 0x2ae434f89d313b6)) (q (w 0x18b4286849300de 0xdce17382150cbe 0x35fc157807f07c5 0xb9c524837310de) (w 0x2064454865f042a 0x18b438c87910f6a 0xf141be86f7011a 0x1bdc0d543738d26)))))) (q (q (q (q (q (w 0x95c34985750357 0x3bbc602437386e6 0x77c2ea865d0cae 0x39c1a387eb0b66) (w 0x21a444e811f0de6 0xc3c032862b0a1a 0x17ee36a8c0887c7 0x1c7c3c8c54908c9)) (q (w 0x22444348a63037e 0x310a3dac6d51812 0x6641ce87ef85a2 0x298c38f854908ca) (w 0xe041be83c50d26 0x1e4244ec6d51812 0xed44398d2d037e 0x12fc5d487b5113a))) (q (q (w 0xdf41b983c50d26 0x22323c8c6d50702 0x3a4c45c43e387c6 0x216c1ec8e228f6b) (w 0x18dc38f854909ae 0x17aa42dc64f0c6a 0xed41dc89250c26 0xd1c114885b0f8a)) (q (w 0xc3c08f86f315fa 0x216e36a8c090b76 0x22a4437800b1d15 0x143437b87b510b6) (w 0x1e441f1885b86fa 0x14b4299853914da 0x18ac37b83731672 0xf14349808d00ca)))) (q (q (q (w 0x14e442d479186fa 0x18ac5368b390a66 0x1e4427283e300ca 0xf14349808d06e6) (w 0x33ac75c406586fa 0x18ac1e2808d1df2 0x196032837d011a 0xe642a4819908c9)) (q (w 0x1b5459c852d1652 0x1c847768a6c87c7 0x1a4c2ba8db9103e 0x1bdc36a808d0b76) (w 0x22a2232c5390a66 0x119459c47918016 0xf8a232c6f70bf6 0x19634983c500ca))) (q (q (w 0x318c1ef80e70775 0xc3c59e8e3f180a 0x14b41be888d0016 0x21a44448b390356) (w 0x2343498575101a 0xeea0d5c373078a 0x174c1b7822102ae 0x2bc36282890baa)) (q (w 0x310a1f1c00b0ce6 0x152476b83e30162 0x21dc53181bf0e3e 0x1a4c458890b1052) (w 0xe041be83c5011a 0xf8e32786d51812 0x33a40fb8c2118c9 0xe041be839d1d92))))) (q (q (q (q (w 0xbf43f78ca706fe 0x1f1431c86bb1daa 0x2342dd86930aea 0x12fc5d4849f1812) (w 0x1f422fdc61d0daa 0xed41d9840514c2 0x1a4c2ba861d0bf6 0x2ea4604837f0702)) (q (w 0xaa22fdc6d5097e 0x1dc40f780b11736 0xdfc1c0839d1d92 0x17a476b87db04b2) (w 0xf8c304861f1272 0x12fc5d4864f0aea 0x21dc0df88b11052 0x1c7c2a48693078a))) (q (q (w 0x18e41be838114c6 0x16ec2fd890b0f8a 0x238c36a8c09011a 0x34ca12cc37d0bf6) (w 0xf8e45888770016 0xfdc24c82dd015d 0x142476b8b8b0b2e 0x47c3798347008a)) (q (w 0x22b216ec1bf061e 0x18dc2c587c50fb6 0x15242b2871f0cce 0x21ea2fdc64f1812) (w 0x11ac1248c2d07be 0x1b1c2558e2310d6 0x2e2c5bd82dd07ee 0x193c2dd85fb15be)))) (q (q (q (w 0x1bcc1a380450a12 0xdaa124c30f023e 0x187c2f88ad915a6 0x47c37983470492) (w 0x1bdc18787b50a12 0x2bbc43742498daa 0x29b412c82491152 0x2ce429685330a72)) (q (w 0xdcc1e2808d0d26 0xdf40d580650dee 0x96627c83e28493 0x9641248d891df1) (w 0x6ac2328065078a 0x6ae68e85d480cb 0x2924124c46113a9 0x197c10a82e7055e))) (q (q (w 0x9664bf89e30c5a 0xb76184894314a5 0x179410183cb080d 0x36c41328c670efa) (w 0xe441ca89a50e42 0x1bdc02b8abf1b9e 0x3cc65a87df06e7 0xc642dd800b01d6)) (q (w 0x2fdc66a8cd70c26 0x21da1efc6d509fa 0x16ec1ef887906e6 0x335466b86130632) (w 0xdce36a84fd17ee 0x27ac60c81271741 0xbb416d83c30d8a 0x2cc47008a490baa)))))))) (q (q (q (q (q (q (w 0xd841b984930c56 0x197c66a821f194a 0x1a9c38c838d025e 0xdce12b83190daa) (w 0x271463f85391b3d 0x1f9c6e786690b66 0x335c6208c131822 0x21ac57080eb01e6)) (q (w 0x1c8445988ad101e 0x1bdc36a84fd0e46 0x2afa1efcc8906e6 0x38fc5e443e38722) (w 0xf7c232c65d0cae 0x21ac18488b107c6 0xf645e443df86e6 0xf8e3158b470bba))) (q (q (w 0x1b143838ae51791 0xf8c11187e714fa 0x21ac18489111c7e 0x11941ef862b06e6) (w 0xdce1b9830910d6 0x14b425d849d0a55 0x197438883c31792 0x16cc4888c7f0bb2)) (q (w 0x152407580f30fce 0x18b410c8cf1168e 0x2224435834b1ca2 0xf7e18489f10dee) (w 0x2cc42e684931d11 0x39ec31682e71492 0x1c641ef865f043e 0x13f41b986d50d4e)))) (q (q (q (w 0x269c62a88c286e7 0x3aba1efc37d0722 0xf7a150c2a105b6 0x30c21f1c157062e) (w 0xe5409d44658926 0x119446580571b62 0xa841f187210cce 0x88441081571d46)) (q (w 0xd8c32f86a703de 0x1bdc1c6812f04ae 0x2c40a86d509fa 0xdcc4f1837510da) (w 0x336c18b8e3e87c7 0x29241ee83d91042 0x3a5a2fdc00b0c56 0xd8c1be88c3061e))) (q (q (w 0x1a4e1c6812f04ae 0x8a42f2860111b1 0x199c34f82cd04ca 0x11f41f486930e42) (w 0x38041e1840b080e 0x187432f86d51492 0x1af45af477180ae 0x20541be86931186)) (q (w 0x14e45738c1c8f6b 0x304c3b18ebf0fca 0x302435385751882 0x1fbe36a84fd0dee) (w 0x2ca4390881f8cd2 0x187c46c8dcf0f6a 0x17ec46580570ee2 0xdd4436881307c6))))) (q (q (q (q (w 0x278c32f84fd0dee 0x21b21f1c6d506e6 0x25fc10a83750bf6 0xdcc4f183e304b2) (w 0x684770855886e7 0x1f4c3f084870116 0x2ca43908a670f9a 0x22e36a86f71812)) (q (w 0x230c3e886bd1d35 0xdf41c0837f0d26 0x15c2aa840b0116 0x302435385750792) (w 0x25f44638813102a 0xdd446b87d504ae 0x1b5427e86f706e6 0x2ca46e7881e8117))) (q (q (w 0xf8e36a86f70e42 0x3a8c0ba80e11445 0x5d42c68b1e890f 0x554243882100fe) (w 0x1a6c16d87db0b6a 0x2054312846b0d3e 0x23622c6c4930016 0x204c353858d07c6)) (q (w 0x1c843338b290a92 0x38fa2c6c6d50dee 0x1a4e29585fb8d9e 0x19843888bd10a5a) (w 0x15242c6864f0cb2 0x163637b86d51652 0x1f6c41081210679 0x198455583db05b6)))) (q (q (q (w 0x38fc5e8853f18c6 0xdf4461830f167a 0xd8c36a86a70b1a 0x20541c6812f04ae) (w 0xc411241218016 0x22c4658121067b 0x95c1ba886d0016 0x121a045c9e306e6)) (q (w 0x208414481570b6a 0x35fc04180350556 0x38fc5e8853f18c6 0x1524461830f167a) (w 0x1b54390871f06fa 0x486005881505ce 0x318c246827307c9 0x2084070852b19b6))) (q (q (w 0xd1a070c00b05ce 0xf7c46189a704e2 0x15242c58b2919e2 0x55c75180e101b6) (w 0x199c4ef8821062e 0x1bdc17386d50242 0x2dac46140e18016 0x17ec295854919e2)) (q (w 0x19843888bd10a5a 0x1bdc070864f0cb2 0x25fc1ba89e310da 0xdcc36a84fd0d4e) (w 0x874452408b8116 0x172a070c00700fe 0x299c1a287c91506 0x106403a42738aaa)))))) (q (q (q (q (q (w 0x1264068869f0b2e 0x58c0b482ab11ee 0x2ca42a482570fb6 0x1b5437b87210cce) (w 0x1d60aa80e102ae 0x3884631862507c9 0x11ac03a83db888a 0x5540ab80e10ffe)) (q (w 0x199c00586a702b2 0x1d636a86f70e42 0x70c0d988f70f81 0x18943ef43df82ea) (w 0x1af40f785fd17c2 0xdc61de83710552 0x181c0cb833b06c1 0xcee18486bd064e))) (q (q (w 0xd841268b0b0c0d 0xa6c2da833b0ce6 0xf041de828911ee 0x1f6a14dc0790016) (w 0xf7c14d83711246 0x95c00583090782 0x1ffc23583db01e6 0x3ac079800b0fee)) (q (w 0xef402286068537 0x1b0425783bf19ae 0x3cc14d852b0d96 0x199c5fb83e300ea) (w 0x4bc59487210a92 0x1b5427e86a7071a 0x1bdc005808b06e6 0xeec312841e80eb)))) (q (q (q (w 0xd1c249804515b2 0xdbc1de88750fbe 0x2c18480f3134e 0x1c3c625429b81d6) (w 0x13f460d8a6f19f6 0x26ac20e43718c32 0x200471785070946 0x1fdc3ef849306e2)) (q (w 0xa6c0aa80e1077a 0x2afc080804901d6 0x1a9c62081350276 0x95c005808b06e6) (w 0x13f461786f71812 0xe041bf83910daa 0x338203ac07506fa 0xdf473d80eb1d76))) (q (q (w 0x395214dc00b0612 0xf6e30b83c90d2e 0x1fdc17382d30fbe 0x1c8433380eb0fd6) (w 0x1b5435380f30536 0x13f403a86f70016 0x1ffa03ac08b06e6 0x7cc3128261045a)) (q (w 0x1f7c5d78493083e 0x2fe4024805700a2 0xe3c1c88b05134e 0xc24353838106fe) (w 0xef42968bd30116 0xdcc3fb86191946 0x1fba14dc6d509fa 0x9cc2e283df998a))))) (q (q (q (q (w 0xa6c20ecb290e42 0x186465187d50ca2 0xdcc1f387b10fee 0x1a9c751853f0016) (w 0x14b45868bd31906 0x1b5427e86f71812 0x2b3214dc08b01e6 0xabc47b81ef0932)) (q (w 0x2cf422287db0556 0x14fc29e838f160a 0x107436a86a71d46 0x186465187d50ca2) (w 0x55407087b10fee 0x302414d816702da 0xc241b986f7161a 0x1a9c751800b0116))) (q (q (w 0x1b542968bd31906 0x1fc156416789fa 0xb9c0b982ae82db 0x3a8c10b800b0fd6) (w 0x59c07986d50d4e 0x3ac203ac08b00ea 0x38fc1b78445053e 0xe6c1f18d2082cf)) (q (w 0x1b540b386a68537 0x2c34296808b0612 0x36460b41678c9e 0x1ad42d285a3068a) (w 0x268206ccc090d6e 0xa2447b85b50932 0xe440b480d91ce6 0x13f435385750702)))) (w 0xdcc6d581530daa 0x2c00687b10762 0x56422287db02ae 0x10760aa86590cc2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(5,11611168925),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,9445602261633785372806),(20,1144037463540572278),(44,9740061028098951421956),(45,100067035119783),(46,29319845709392280750858244),(47,62870636635070970534658181),(50,572003886282801176),(51,69823436044571310682349701),(53,905319193217540233),(56,756688309946753156),(57,900803498022609028),(58,584359990377247465495274692633),(66,3726467505962992566307),(67,4482927558662444386088048768786577),(69,6641399870421721391129),(70,125352848924696),(74,7416487432919978786868),(77,14942214005766452543494),(81,1182071540368334500109677942478795286432129030),(85,869295345208893593),(86,6789226075724600008856),(87,95668115996806),(96,77380661420835825108852808),(98,756693258285949060),(99,8560118005452542083217),(100,974901),(102,15089787958356128956422),(106,4501537032622733189139),(108,95043827731670736728714312161703214747566754435743748),(112,8707678449441822711941),(124,12080873624),(127,8264713367052251471937),(136,1044961021390299300),(137,10256777031044749778962),(138,3246919725587370287126),(144,321263942562009467262153195256237603168308),(147,968374536876777616),(148,819742003801809042),(149,117658147291287),(150,963870386017198226),(159,17046904958),(163,53199119357142800555049013),(164,968375087236792473),(165,3837206520499544596516),(167,4362510386),(179,322626567897966306007115661314967755792409),(181,14832353435),(182,8707642418995938959493),(184,121501739647029),(188,4686004453566807547935),(191,4686004453566807531547),(192,1044961022799577252),(200,463904850170945558),(213,8707908163813707972808),(232,4056937535863762914958918949142660),(235,95042183096264828350643820300995372570170472970387462),(236,117656267997263),(242,619044377214708616912591798437),(243,1126035159055098006),(255,163423802697231364241838096388),(258,810732049928790068),(267,99516876472360),(275,1044962120432017571),(284,10846928735012546469922),(285,10847144907794660253730),(286,128108541304969),(292,13423386765),(294,819750800968704162),(295,5071211536933376671645037311049880),(296,1035927981128999074),(297,1035927981732987047),(298,1035927981531652258),(300,8449509604644857815080),(301,477897147441575265350059556917),(311,53332018634788),(313,10140327385222162055652154626744806934254828175364),(328,137454725513379),(329,128654404575399),(330,3726656682439263985724),(333,778599036138517768364030541069154552295934549149226311686),(334,118209782292633),(336,557139515129426543858177753222),(338,486444290798067748),(353,1076457628526428294),(361,8781713152306354454697),(366,125906229338152),(375,69822587350213336656715910),(377,97318121750662),(378,106114751643782),(379,12961433463249764844314475610322968585),(386,14905212434527920865298),(402,1107986675685179542),(408,34088551759894),(412,257510268550921167363929022489),(413,187842240829568015585177001808891650860806744216649880),(414,1026919682362613922),(418,250093812170447533423001124868),(436,31435797948646749693878342),(439,1392794),(440,137488533314711253593657709901821883056132),(441,8449180789645257449497),(451,92369244815400),(464,55531847458889),(472,89070240825411),(475,720963),(477,887298196832829572),(478,109412279795844),(479,950348591616016516),(480,1022406185653944452),(482,684616968053465112),(483,7248289845),(486,89070643503128),(489,11953868503918762827780),(490,11953940561512800755716),(491,11953940565911115702276),(493,454911946580893757),(495,172881887584471193377503720030379001978886),(496,125358017413317),(497,314467902954580927119641223174),(498,125357748953220),(499,125358017388676),(502,179226167279687),(503,179227241021511),(504,179227241136199),(506,14362935495),(507,15436677319),(508,15436792007),(513,35667370430758769427734575),(521,74357129229057803381031049),(522,1062949029674328227),(523,477900472245684983484025339991),(526,1452935241052604156726682031859275308529011961793339400196),(528,70126110225834137408020616),(530,8560302678878136598664),(536,14942340130748496445506),(537,436900846807654432),(538,923326993851793540),(541,217896187293793502166381699094),(542,89070979194964),(543,986377388634980484),(544,1058434982672908420),(546,128657491853447),(549,1148538865957134493),(562,8781713154506988527792),(563,1031448573240443021),(565,15772475565),(570,105563585749045),(571,1044961021390069893),(572,105564659490869),(573,7563957798874498965637),(576,18445188629502782599727253331441336326),(578,1513254010118275088),(589,1008921229187940496),(596,14647120165776485146642),(600,119861130453138),(602,963859391236481110),(608,83567246286872),(615,257520848090868980952139612177),(616,1053962173263577112),(618,999917878962077846),(621,8301940162809621061767),(625,463922444504834121),(630,4685909891718998056985),(656,89070979194932),(659,14363025563),(661,999920078253867165),(669,262472305979671137239970709570),(673,15034196124),(675,34088551882790),(677,4353868500592994476102),(682,50033685340228),(684,12913153249393756520478),(685,12913288357932669026334),(686,7099155351487940967603626408411166),(692,572010484829167638),(695,1008928926708973726),(696,1144037465621479582),(697,1144036915530088606),(699,92919202783284),(700,864780199434330176),(708,9408852909017017884806),(711,50583441154108),(712,50583374045252),(723,1035933474257084469),(726,14647192232167689969698),(730,1013405584475791494),(732,1126035161941237907),(737,9445881507353758081174),(742,1062946280693899397),(743,1423172670715256868),(747,8707903660212067082409),(760,128106528039079),(761,633895425966095133300089233584),(762,33551602663466231138893870),(763,1153052360249286801),(764,77378373718302819108585624),(768,1071984270166769830),(770,8781690628810659405990),(775,495452590638030889),(803,9076798002144061104275),(818,16778698922),(823,1648378493627318318),(824,1648386740300103726),(825,9224196290704877682822),(830,1148547113166889158),(831,1044961020786016365),(832,2576168112700570624422408457125954),(833,1144045712696983726),(839,72241767348670681707782182),(841,122060556427421),(851,1008876143438897217),(853,35737685082148),(854,59380406329385),(909,2576158204948905274243567503949862),(914,69826371108926),(915,4706014259377751952948559950749830),(920,140754603065566),(921,62870636635070971071570060),(928,14351864145614343290884),(929,14352044320389790793794),(930,14499438098204019703812),(931,14647012050793696116740),(932,1582191373794258791636246970105860),(933,14794586003383372529668),(934,14794766178158820032578),(935,14610172612439680614406),(936,140754603131115),(937,126457260343401),(939,1460496911638618596537382763282436),(940,454916894383218748),(941,1416241615949024695872086655212401595296907270),(942,14351918195407746891782),(943,14462598659850004201478),(944,1053962173263970376),(945,14794640053176776130566),(946,1013405584475758726),(947,1049448671051579432),(949,3252503),(951,99516675227801),(954,109961431023668),(955,3318049),(956,1026930677746671685),(958,3219749),(961,3252519),(963,3219755),(968,100066498158646),(970,74355727132375418844422291),(971,36541956653704932515147708198584287634233619791890),(972,100617462063273),(973,3187039),(975,3219773),(979,3350845),(983,3837377684775725506565),(984,89070240825351),(987,3252549),(990,3252551),(991,3285319),(994,32947139744651717431099458),(995,4353927054535982620710),(996,14610298737421724516418),(997,13422501913),(998,14499618272979467206722),(999,1148524018590261382),(1002,67076987985997),(1003,3285357),(1004,89070240825423),(1005,97318390186118),(1006,574474000999981850562608422937),(1007,900808995714924616),(1011,94568872820868),(1012,828762948428349584),(1014,1148524020201029792),(1016,1144003375592931454),(1019,1026909785281298532),(1021,69826907758642),(1022,89070912028804),(1023,1035916984536039526),(1024,963859390498111574),(1028,89070240825428),(1040,810737003167514676),(1042,126456052408487),(1043,4058752127205888016406),(1045,7121267466302190198918),(1047,7121240444705097097350),(1049,864780198695960640),(1066,729666712316706840),(1082,819744202422255670),(1085,128657491853468),(1097,423386199433338905),(1100,869292046472691846),(1111,1040432681274720425),(1114,119860459053203),(1124,8043699256026075586624),(1127,69822587350213885338714246),(1136,148380726074083323128878091581093799051268),(1139,869290396399935622),(1145,12953501750),(1147,52292351196454935610835076),(1150,455617247167162834287646662729),(1158,128657491853396),(1159,869292046204256390),(1160,1062977070777671843),(1161,986377389238960260),(1163,34088551882774),(1165,1026913084486623269),(1167,7563944286425543966854),(1169,11409809565),(1171,1026915284315185189),(1173,11602029752402043787644045980056605914803732529156),(1175,9408947490659057287334),(1183,819750800968704165),(1185,1031423832416919705),(1187,6494033126851788021869),(1189,1148549307223376006),(1190,77380661420831975677231238),(1192,7084256873562899980341),(1208,436900846807425041),(1209,4685936913316762279977),(1210,3468384250457521315862),(1211,4058752127206357917737),(1212,69822255308815611099938950),(1213,900820541996081253),(1215,810740296265998376),(1216,869289847181017241),(1217,137451235696797),(1218,23575861470592067547824134),(1219,11274715176),(1220,609136625549358428175966994597),(1221,9445602257235738886297),(1222,15089733908562725355524),(1223,97311141642300),(1225,2150158270771006118228631549427716),(1226,121501941145682),(1227,680108419080183858),(1228,4026982453),(1229,193140408490553001469529890820),(1230,8707655931444088512657),(1231,436884902144081945),(1233,110513066680473),(1235,2023578),(1236,1044961022799421613),(1238,463904850171019305),(1239,2023594),(1240,8781690607368437842089),(1241,35667370430758769427669033),(1242,140750441783456),(1243,797228950245154852),(1244,1004372544080232558),(1245,12349513892),(1246,4685909894469522219040),(1247,9076870067985375895718),(1248,463901001410486308),(1249,1148544913740734662),(1250,2150158270771006118235229424582662),(1251,1004422574141300882),(1252,8449514108801221181593),(1253,833265447134036008),(1254,1049449226176331828),(1255,140754603040999),(1256,95668115996756),(1259,1026920232185536612),(1261,69218419556783805007446152),(1262,11879653440),(1263,8707655931444424056965),(1264,8523364146487569604777),(1265,98967589756989),(1266,8707908161613006905520),(1268,47834460618777),(1269,5839167556),(1270,7342335623273948921894),(1271,101167217803427),(1272,101167217917992),(1273,619044377214654560520776073350),(1274,9445881513402145833161),(1275,828762948092846230),(1276,101167352037526),(1277,869295345141883030),(1278,3691421732),(1279,1148553160883396786),(1280,574469467638996418572978274436),(1281,1153061709118496951),(1282,56631627382820),(1283,9076626847213192241302),(1284,8560158544446727987336),(1285,17114218666),(1286,1112518865702125732),(1287,53332018692121),(1288,1153061709118619879),(1289,69823915515782244624121992),(1290,1148519072331612310),(1292,1040432681274597526),(1293,1062977070912282820),(1294,70126146975197199200444552),(1295,1031419433027993733),(1296,1031425481348817032),(1298,7969930299079227113481),(1299,8560118009301034098824),(1300,1013430875927879833),(1301,572024229395619902),(1302,95118293147732),(1303,53332220223556),(1304,1148555359436939479),(1305,9076766459352336187539),(1306,1153061709118447831),(1307,16778633379),(1308,106115221495968),(1309,999887088878067862),(1310,7416419876731041923208),(1311,59380138180693),(1312,17114259626),(1313,1026915276597567525),(1314,33550569407079832275255302),(1315,8523395679382683590806),(1316,1044961020786090148),(1317,486445941139071012),(1318,137451235827885),(1319,9408879927316784357544),(1320,6174507059),(1322,67077457846357),(1323,9445881511201578803369),(1324,69825297104947),(1325,48384216432691),(1326,396363501016678453),(1327,3136275292690844131353),(1328,3837319124235667931153),(1330,139653010940059),(1331,499958389490360388),(1332,531476438982516743),(1334,8523710524),(1335,6174728277),(1336,14647012061241271173124),(1337,25692736069540179337207812),(1338,59380540940324),(1339,8523364151435908800665),(1340,1153061707910537414),(1341,129208187396292),(1342,16778502291),(1343,7969961814379738636420),(1344,4161200135),(1346,14362787959),(1347,1148555360443678945),(1348,8302034753246813757600),(1349,1004400035360940166),(1350,193137991266166129909121024006),(1351,311984466277931287501548421126),(1352,1153027618821578897),(1353,131403183644834),(1354,9445881507354093740233),(1355,16778715290),(1356,3800358072196287201288),(1357,981870491076845714),(1358,486445941139144740),(1359,100063477383175),(1360,1040457422434017446),(1361,7932928714643804045465),(1362,83019033739289),(1363,8560320698774203957381),(1364,40134926082070),(1365,8707786537483153735837),(1366,9445795929614049476777),(1367,455615133428830169469295992983),(1368,106115221422129),(1369,8707903660214080315556),(1370,1053968771273293926),(1371,486445941139087396),(1373,3726638666390681714724),(1374,396356902134743065),(1375,382846103252631577),(1376,108308070072405),(1378,454914145805574217),(1379,454916894853079113),(1380,3837377679278167588900),(1381,436895897461399574),(1383,3579096243397449687062),(1384,4685909893919766388768),(1386,486445391383535689),(1387,414379550068875332),(1388,126455314186407),(1389,31435318297265438485454865),(1390,968375087236694163),(1391,999917878961954963),(1392,129757876101284),(1393,1148542164492017842),(1394,125909249663177),(1395,50583374045209),(1396,67103352950386161659338793),(1397,531485236082286662),(1398,123616244075262640916799494),(1400,391847256133091353),(1401,752158315597078536),(1402,999917878962077875),(1403,9076766473646993752159),(1404,414379549934452789),(1405,414379549934395428),(1407,55529028624425),(1408,1582191373794443236556237485244420),(1409,67626139844693),(1411,53332220223570),(1412,8523364146487770816665),(1414,8523710556),(1415,292185285143130405016711774231),(1416,101167217877155),(1417,8633995047142119637016),(1418,140204243271902),(1419,31435650374687562276151304),(1420,30240126844950),(1421,15053020595190753755202),(1422,1144019866924589109),(1424,1053962173935091798),(1425,396347005456244744),(1426,70125113957525223174881433),(1427,396364599655604232),(1428,69826907979838),(1429,6174507061),(1430,11073413173),(1431,127005204226211),(1433,46731391868936),(1434,4990007617582793217391283436707893),(1435,140203236565190),(1436,8523579452),(1437,135252212498582),(1438,15772082349),(1439,4353827965997123420182),(1440,553993337607725124),(1441,414379549934518332),(1442,125906363785385),(1443,129208187396260),(1444,140750441807905),(1445,1107986675685253289),(1446,140754603131102),(1447,77379554490086765215948960),(1448,9445881510651823202480),(1449,14832853170),(1450,292183169190877664491053064261),(1451,140203706269879),(1452,8560284664479895593158),(1453,4353854987594887520281),(1454,1062975419295539364),(1455,75566571413370964899242118),(1456,74357129233564152391721113),(1457,35666780062882019517325337),(1458,100617260425342),(1459,1035937875927687239),(1460,140754602934447),(1461,14698340509),(1462,9445881512850846253229),(1463,8781695141208057897161),(1464,977387233823948953),(1465,120408536825988),(1466,463904850171043881),(1467,1031430429688012966),(1468,7416460407477615337608),(1470,12349530247),(1471,311984466314865308045613858822),(1472,743144521957285941),(1473,109961364119641),(1474,8634085144973324542048),(1475,8523395679932774949014),(1476,1013430877136019603),(1477,8191327264457341984921),(1478,1582208708279871308746537518120969),(1479,414377898519330841),(1480,85772108750980),(1481,193137990638882247014325813254),(1482,9224480048819295674536),(1483,29620711947609596695445539),(1484,70126220762173494709846185),(1486,140203706269911),(1487,7969885235041178214486),(1488,9224480048819228442774),(1489,9408902454662783312048),(1490,117657945448533),(1491,123708011552928),(1492,963835197349601287),(1493,824253850907336857),(1494,1035923032588361830),(1496,1148547663124029613),(1497,12949965645805820968966),(1498,973056536625236998775969464324),(1499,9408902454662380519569),(1500,6494033130150792765585),(1501,140204578537635),(1502,8560320698774136848516),(1503,414379549934559237),(1504,1582191373794258791633498526580740),(1505,1004356049392304160),(1506,16778698906),(1507,55529364168745),(1508,128657491853484),(1509,999917878961684551),(1510,105558753910837),(1511,1053962173263904832),(1512,1053962173263806516),(1513,50583441154067),(1514,382836206641291283),(1515,3837107435809445978117),(1516,14623090145007869045209964046367006724),(1517,436897545118228497),(1518,2576128492272046993798200480104454),(1519,3837377679278167629860),(1521,463926291654434857),(1522,3763460089245669244944),(1523,14462634679850527547410),(1524,463926292661215268),(1525,1053962173263822902),(1526,1008892082800304153),(1527,262470492148165809933201719312),(1528,963875879145414709),(1529,119688341966159519812812806),(1530,40878466961410817424006821977403351122),(1531,5905784839),(1533,1062976521022054601),(1534,53332421574741),(1536,98966449619076),(1537,8117288055794293727372),(1538,1053962173263708200),(1539,31133418946813199529615398),(1540,69827176611919),(1541,237708063957665923211175526406),(1542,572024230804463647),(1543,136127570000526976178834296865758493327364),(1544,52232909946965),(1545,427890347474149401),(1546,292768063391211537),(1547,172883715516359266756832274683508545830942),(1549,5906276419),(1550,105784551419032553904578590),(1551,58156300983702769641168045028365811742),(1554,48384216547405),(1555,973052910733338980513516994626),(1556,490942942824538189),(1557,53332220174368),(1558,75566940325728392431321220),(1559,396339309344661509),(1561,48380659310599),(1562,4353900032386247475235),(1563,70730610074174941738565696),(1564,3837251552646923583513),(1565,1008905833407086688),(1566,99516675235864),(1567,468400752277372933),(1568,396352504088174609),(1570,396351403972616217),(1571,1148544911861424294),(1572,106115154485412),(1573,486445941138989091),(1574,486445941139087401),(1575,118479416146543790589607942),(1576,100067638698036),(1577,436884902009765913),(1579,9445746397716005068960),(1580,51682885672982),(1581,9445746397716005101728),(1582,1062975421308764229),(1583,1107991623487627430),(1584,1148524020133961894),(1585,8302025737800416338077),(1588,3837377657284981891077),(1589,572010484829167686),(1590,807172572763133262769930436646),(1591,119686534126683053747281926),(1592,247607957051727731906119254020),(1593,19607695129203419520865495694713159684),(1594,1031448570488430677),(1595,564532698138107373520033136656),(1596,51987721358538431929761808),(1597,17614096578917603432241712414689796112),(1598,1062976521022021796),(1599,69219341839909105148010557),(1600,6571748327399539154355085660913689),(1601,50583441154115),(1602,53332488683599),(1603,99517346365572),(1604,15369412773),(1605,125906430894258),(1606,31435318297265438485454873),(1607,123157450342496),(1608,3579064697305511960584),(1609,1157550457016320096),(1610,292766963879583761),(1612,396343706921345032),(1613,752698978318211617057430175752),(1614,1819489437118480400),(1615,963869836932489302),(1616,38387490409368233041166385),(1617,3837377679278167367685),(1618,125906430894253),(1619,4026966035),(1620,1071983718397567139),(1622,2109588495269298967992738181750792),(1623,69825498619964),(1624,58337054090504974547550261),(1625,3984965149813753159748),(1626,99516675235919),(1627,67077390770268),(1628,1153061708850094302),(1629,788225053888381068),(1630,382846103252623385),(1631,118210453495961),(1633,5922721126019523259307649279262724),(1634,499956736397221924),(1635,4501537032622934736915),(1636,15052993565896005427204),(1637,99516675235924),(1638,71333449467818695030186139),(1639,436899747295649815),(1640,48384216432659),(1641,8707732492637753811089),(1642,127008962420909),(1643,15436521574),(1644,67076719550524),(1645,981896880563921043),(1646,53332018872345),(1647,6510272597),(1648,819754648856576054),(1649,67076316897340),(1650,1153052362061512813),(1651,32644834507276465109377092),(1653,100617461899288),(1654,1153027619828375712),(1655,572024230268117079),(1656,572024229194113079),(1657,69825297129527),(1658,3837386668332997222408),(1659,140203504967863),(1660,14499438109751106387972),(1662,1144013822027309182),(1663,29319919509874975954878481),(1664,828761848245624916),(1665,819743653069250706),(1666,999919527893639261),(1667,38387305919409498479984711),(1668,140200082071702),(1669,101167217877161),(1670,55528894382085),(1671,8707854107422362206348),(1672,212947450041573385342862540804),(1673,2576168112700459921436119235354674),(1674,436884902009823263),(1675,8523427186985137283222),(1676,2028429149014349121198275170451460),(1677,35667370430758769427931209),(1679,205521622862499596563317391364),(1681,572022031244836955),(1683,2576170576490284032236265043787782),(1684,10201342041),(1685,982954919263072627079889969158),(1686,4353854988144777797702),(1687,1004356049123803168),(1688,74356907868128918665347224),(1691,6161744005855139651654),(1692,8707642418445713186880),(1693,14647012065089696374790),(1694,21103644591356310488466182758950109190),(1695,9408663734191557648528),(1697,3984965149811873849380),(1698,1582191375305858819537499725021188),(1699,436884902009708561),(1700,8449387998665067561094),(1701,815240603466145924),(1702,119687567288492211101597762),(1703,119688157624837165476757564),(1704,5071117445933276399537911514669189),(1705,17614096561584326929975633642000613382),(1706,973056536625205464232729034756),(1707,35667112104275346490728470),(1708,3800421139085892444185),(1709,148379895306585960579731324446134734209028),(1710,35666558697440188184322073),(1711,1582191373794627758048966672064521),(1712,7895778485578060464195),(1713,436900846605959193),(1714,436900846606229529),(1715,815244452360765524),(1716,2555846082063747991168796903096350),(1717,9445804952208480247977),(1718,3726625148993857298457),(1719,35667112131297494145056841),(1720,35667370430758767548620841),(1721,436900846807162889),(1722,140754603163879),(1723,1153052362330144913),(1724,127008962355369),(1725,69823915659915026832359586),(1726,15033639008),(1728,8560158544446459527332),(1729,982954919004746136508650536964),(1730,91882088771732427979923472),(1731,3837377668281373466660),(1734,4353900032388126613551),(1735,980477830959744093445263982598),(1736,572022030170857527),(1737,77380661366798129219289256),(1738,207996898847158477818741964804),(1739,572022030372397118),(1740,7181475900),(1741,55528894308371),(1742,140200686059696),(1743,59379802636373),(1744,125906430894243),(1745,60755311621173496046141574),(1746,1112484776747786402),(1747,12148088985),(1748,1026919682362613907),(1749,1053967671761666148),(1750,125358017388681),(1751,7969822190145161576581),(1752,328789163828871193),(1753,1153061708850012379),(1754,70125113957525223174865049),(1757,7951019038277249810684646955024390),(1758,1153061709118619823),(1759,1153061708313092311),(1760,130307430326404),(1761,117659892129878),(1762,117269383594356077916061712),(1763,125356473352292),(1764,7084364964908001017920),(1765,70126146975193350909526149),(1766,8449514110450958409861),(1767,572024229798092847),(1768,8449545644995675234437),(1769,1107986675685204131),(1770,70124486732196270763475077),(1771,869290396399902854),(1772,1107986675685277831),(1773,7785341243557791547526),(1774,75566940541931965434445970),(1775,140754603131118),(1776,125356473598052),(1777,69826908110942),(1778,864774695432921112),(1780,2150185509078721673959301611405318),(1781,119688157602319167339905084),(1782,463926292795432998),(1783,3579091737048036671505),(1784,999917328065290387),(1785,12148113561),(1786,8560320664682497769557),(1787,7268485587786690797638),(1788,8707894651363544899717),(1789,135252279746726),(1790,454911946580967497),(1791,1040457421293019305),(1792,1112518865903722660),(1793,14623232151585051086842252609250861065),(1794,17114046611),(1795,53332018733109),(1796,1144042962843959422),(1797,2555821323262962247516906628186118),(1798,9371846778646071795783),(1799,9371761230047985303678),(1800,1126029111405682842),(1801,12147957844),(1803,1148555360443310255),(1804,6107603004),(1805,53332153114649),(1807,9408668240540568117401),(1810,463901001746030614),(1811,8052344420216445943558727882973190),(1812,9076667379610442473622),(1813,119988322805682997972582406),(1814,4362510372),(1815,212949262803023434589264822288),(1816,9408970003158629277846),(1817,55531847393340),(1818,55529699713065),(1819,9371972910221762240575),(1820,531485236149411907),(1822,137453651771549),(1823,14698299549),(1825,121508987576373),(1826,1153061708850028766),(1827,13540261456164526620678),(1828,3579064689608527888401),(1829,572024230804963375),(1831,224854423347252),(1832,12215296054),(1833,1148553157863170223),(1834,486445941139349577),(1835,59380406591561),(1836,15771918490),(1837,534943488494844467983945707837240998150148),(1838,74357424408490929508909206),(1839,1153052362061488304),(1840,140204242903215),(1841,100067706159158),(1842,116004651466837),(1843,396343707391172625),(1844,31435650374687562276347921),(1845,531454995149824019),(1846,6641512467009475428400),(1847,391847256133115929),(1848,3394597273061157969925),(1849,53199119402182096639008866),(1851,54429986775078),(1852,125355600715860),(1853,12148080680),(1854,121508920295477),(1855,8486529193584326156325),(1856,7969898772232433369169),(1857,1008906933993021536),(1858,101716972716072),(1859,55531176370249),(1862,783714856385847430),(1863,1338772745269375909803418336673796),(1864,60755311661705892692476038),(1866,55616971036922052972101768),(1870,105564659425316),(1871,105563653611584),(1872,12886155328),(1874,119988433544700833395154950),(1875,269896318663066720822047588356),(1876,38387748641263419956805654),(1877,3837251556495415623705),(1879,68010194704427980441092230),(1882,59380608049219),(1883,468429893161033796),(1886,12282405033),(1889,140200014823574),(1890,140200686059680),(1891,531481937547378695),(1893,125357748199527),(1894,1031449119707775108),(1895,454914145738465353),(1900,887299847174111366),(1901,99517413433428),(1902,4353854989794112364566),(1903,14647012067838475444230),(1905,21103969142096409530707908500962541574),(1907,1126030214742556826),(1908,33551713352943919494979625),(1909,269902968788200386592122716226),(1912,118209782390937),(1914,12147392536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18042fe82891b49 0x3643ef86251ce6 0xf8c6098e550ffe 0x2ca4390866702d2) (w 0x328c1e087db083a 0xec43d883bd0c32 0x55c0068dab088a 0x59c0a9815902aa)) (q (w 0x1bdc58685330a72 0x1b5427e86a70aea 0x1964327800b06e6 0x261220ec2570cc2) (w 0x395c3ef4487816a 0x16d424c80d100da 0x5a4153828911ee 0x111460287db042e))) (q (q (w 0x5540ab800d1b56 0x198420e816702b2 0x2c03a864f0cb2 0x1b5404583730d4e) (w 0x59e3838e1080eb 0x107643d87091789 0x59e045830902ce 0x34f42c5c3e3182d)) (q (w 0x2b9c25c86510942 0x3104234852d0e22 0xabc3ed81770066 0x15d4003821d0102) (w 0x13f437b87d50116 0x163636a86a7091a 0xe4409a83711c5d 0x328c1be838106fe)))) (q (q (q (w 0xdc627e8c410c32 0x1a6c3ed8593032d 0x21dc312869f084a 0x199c13988850792) (w 0x2ca439083e30a92 0x1f403880db06e2 0x95c37b87d508c2 0x123427e86191946)) (q (w 0x34c00786d50d4e 0x201c0b3858d01ee 0x21e41b9888310e6 0x356c2e34273825e) (w 0x164e2aa83450b96 0xdc459483df0e41 0x14b438886510b8a 0x9cc2c983c308d2))) (q (q (w 0x12342c680f701a6 0x21e4353812f02ce 0x1bdc3ea880710e6 0xdcc44186191946) (w 0x162a0b3c6d509fa 0x12e41b886510942 0x14b45e9871115ce 0x21ec246803308d2)) (q (w 0xa343ed817702ba 0x87401582ad055e 0x22c3538575000e 0x1f54403887310f2) (w 0x220c36a84fd0dee 0x3da139c16706e6 0x4bc0b3827301ba 0xb9c2e6416780ea))))) (q (q (q (q (w 0x2d4771427390d2 0x189c1cd813b110a 0x199c0cb869f0332 0xdf467887210a92) (w 0xc2436a89f11d0a 0xb9c37b880710f2 0x2bc06d817710d2 0x3c20e848d00fa)) (q (w 0x1a9c097827301ee 0xa2415786d509fa 0x22c10882a9051a 0x21ea0bbc86905ce) (w 0x1dc04080af02ba 0x1f443d4081800e 0x3c0ad815f015e 0xa340bb808101ee))) (q (q (w 0xb9c15782a90512 0x4bc0b388690422 0x22a0adc0750116 0x198443d8709178a) (w 0x36406a41678cb2 0x1a9c2ba838106e2 0x186465186f70faa 0x1c8206ac6d509fa)) (q (w 0x66409a80d50536 0x9465980d10966 0xa9c14480af0932 0x1b5435386190056) (w 0x21cc1b9888310f2 0x2c3429986f7100e 0x8740a984fd0c9e 0x57c07b80070fb6)))) (q (q (q (w 0x59c0ae812f0116 0x36632c866110f6 0x21a41be8ebd10dd 0xe6c6098a4482ef) (w 0x6640bb8b290e42 0x2bc058849900be 0x21a401582a70512 0x1c10e87db01b2)) (q (w 0x59c0af815d01ee 0x56c32c866110f6 0x1d443c88070dee 0x22c27e86a7025e) (w 0xcec45f40758daa 0x1c841f183e90cce 0x4d445c8391167e 0xd1c0808127032a))) (q (q (w 0x1ec19380af06c2 0x5c14981eb051e 0x38fc4d3836f06da 0x1b5427e838d025e) (w 0x95c40786f70612 0x3ac3f38e590022 0x12ea06cc16f0116 0x7841b741278ef2)) (q (w 0xa3c29f8eae82b7 0x4471f836f002e 0x56c06c81679cb2 0x1b5435380eb0fce) (w 0x22c079808b0612 0x141c35c812681b3 0x65c080812d066a 0xdf467885490b2e)))))) (q (q (q (q (q (w 0x2bc1938e850696 0x5c147848d00f6 0x1b543538e3f06de 0x4410b88890612) (w 0xfa46ae41279cb2 0x4b6283841f1172 0x12f430b870f1ca9 0x56e45e87791162)) (q (w 0x22e40968049164d 0x49c3f3412d8a0e 0x4bc075816f02e6 0x1bdc045837309fa) (w 0x1f9a06cc07501b2 0x1a9c06c80eb02ce 0x1d436a808b0612 0x3b9a06cc08b01e6))) (q (q (w 0x42c60b41278e0e 0x19b415d866b0662 0x14cc06a41678e42 0xdc409a84a317a6) (w 0x13f437b8c090722 0x2f946ae40d58daa 0x141c45488b902ce 0x199c45f85971952)) (q (w 0xf8c2a48c131822 0x310406a8b290e42 0x1f54456880f0aea 0x124c1fd86f7117a) (w 0x1a9c27e837302b6 0xd2c74840d58daa 0xb4c6e0812c82cf 0x1c842a486670b2e)))) (q (q (q (w 0x59c454837d19e2 0x222410b82f30c62 0x1f9c249801101aa 0x3cc0b5816302b6) (w 0x1b5427e86a70dee 0x5540a9808b06e6 0x21ac03a80d902ae 0x1b4068407580ea)) (q (w 0xf5452d81dc8117 0x366431c863b181e 0x9743db8ce318f6 0x2fcc6178abf04be) (w 0xdfc1c086f7130a 0xe7409d80b51866 0x1d459c853914da 0x1bdc60440d589fa))) (q (q (w 0x35636a80d501b3 0xf52096cc951cf5 0x75c182861d0006 0xe041be8131020a) (w 0x4161bf8c6f0f6e 0x2aa409b801f07a9 0x2fdc63787b7020a 0x1aec73d810586fe)) (q (w 0x1c7c60e849f13d2 0x366431c86370fca 0x2fdc63d87630136 0xdfc1c083190aea) (w 0x14cc53686f7025a 0x13f403a8b390a72 0x302436a86a701aa 0x22f2096c6d50dee))))) (q (q (q (q (w 0x22a463c8b451b32 0x10543cc8e6282b7 0x14e4327815b05ce 0x68459c8a6d0a66) (w 0xe041be807501aa 0xc82096c12d06fe 0x484436415b9d4a 0x27a435d815b114e)) (q (w 0x1f9438f8c1d093e 0x31bc3b186390c6e 0x68460d8bf718f6 0x364353857501aa) (w 0x1bdc096837f0702 0x193c59c85390a66 0x1d436a84fd14da 0x56c082888a8243))) (q (q (w 0x307424f89e90d76 0x18e431b87e50e3e 0x31bc3b1809b1b32 0x15d460d8bf718f6) (w 0x29b437b80d90d4e 0x2ce429c85330daa 0xe041bf84fd00ea 0x4b409080d50342)) (q (w 0xad431b8c7a81ab 0x29b439085330a72 0x2e406c86f71672 0x3541cc819b072e) (w 0x1d603a86d509fa 0x356020804504f9 0x1c14082c7371469 0x230445d88b90243)))) (q (q (q (w 0x1be4228874c825b 0x1c5438b8b431906 0x121c09d415b9c32 0x5be27e839d1866) (w 0x2120bbce670739 0x37846cc81d7850e 0x1e2409681d3194a 0x42c195825f1602)) (q (w 0x30bc60d809b065e 0xb4461981350276 0x4bc194839d06c2 0x5bc12b8075071a) (w 0x30cc5478a0f09fa 0x13f403a816f1882 0x224a0b7c4fd188a 0x194c38b42178a92))) (q (q (w 0x38646cc89c50a72 0x5bc159839c84bb 0x2a4c0f586d082df 0x29f4396836b0962) (w 0x1fc2139c7051c7e 0x28dc53e829b81e6 0xa6a153c8c1110e 0x14fc041817501ba)) (q (w 0x23044438e090016 0x1c14383870912d2 0x246441a89c48537 0x2fb4082887e85a7) (w 0xcee30e8eaa860b 0x20021b8c0750259 0x28dc64780f3020a 0xc1414d8a7d06e7))))))) (q (q (q (q (q (q (w 0x6640d2829b06e2 0x2ea4705430580ea 0x386418284bf1126 0x66c03a83790db6) (w 0x13f40b781a50342 0xf7e0798c2c86e3 0x79c1f1c0f30fcd 0x107653e88a90dda)) (q (w 0x33845b286ed07bd 0x29f420e8487946e 0x2a1a258c3090536 0x3b0c1a58ad90cee) (w 0x21bc37684b39a12 0x12fc09584b117da 0xdb40978371060a 0x6640d2829b06d6))) (q (q (w 0xa9c184807502de 0x5bc0cc81a50536 0x134458416f80ea 0x165c3a385070276) (w 0x2bc058848f0e9e 0x2f2400881d30a7e 0x1cd416386491526 0x22b445c86eb0ac6)) (q (w 0x2f541b98c331176 0x38fc0a9836b09fa 0xc241b6815514fa 0x42c2738134860b) (w 0xe441bc837b060a 0xc241b6816302de 0x42c2738114860b 0xc14440810510fe)))) (q (q (q (w 0x4ac20e411582de 0xc241b6812d097e 0xc2403a812f090e 0x4ac259430594fa) (w 0x21bc44086ed020a 0xdb40978115060a 0x1d4153830906d6 0xa240b1836e822b)) (q (w 0x25a446088870b6a 0x454382829b108a 0x15246b2411580ea 0xdac14783e28537) (w 0x1d12153c30914fa 0x2c43af8bd51ce2 0x13dc00881d3015e 0xf8c456880f0a6a))) (q (q (w 0xe441bc837b054e 0x55453e8153022a 0xa9e184816f06da 0xdac549829b16ad) (w 0x2a940f3429b8612 0xa9c45486ed0536 0x5bc08a84f70722 0x329424e81e483cf)) (q (w 0x5a466684b9055e 0x19dc34386910612 0xa341b687350e5e 0x20020f2c30906d6) (w 0x1bac14dc0f314de 0xe446b1854903ca 0x29f408a853509ee 0x7960b781e7146e))))) (q (q (q (q (w 0xaba070c66101c1 0x1cd439786870d22 0x8740408d630a92 0x28dc1b683910ffa) (w 0xdac4358289051a 0x4541b680dd0612 0x79e184816f03ca 0x160c5b380491d01)) (q (w 0x16441e184cb0272 0x14441fc849f0216 0x1b4c37586e910fe 0x5bc1c8812f03ce) (w 0x45429a84f70aea 0x20415741e783ca 0x3743fe4081843a 0x1cbc34386910102))) (q (q (w 0x1bb46b1854916ae 0xa3414481e710de 0xe440f2886b146e 0x5bc1b5836d022a) (w 0x38470441158612 0x38fc53e81550fe2 0x23044438a37051a 0x1d41b6836b022a)) (q (w 0x3cc70740e18612 0x2304443800b022b 0x1d4070870502df 0x79629289c681c3) (w 0x25020f3c6d91a59 0x11c427e81e70242 0xa9e03a894f08de 0x2514182c1a51855)))) (q (q (q (w 0x38607084fd054e 0x354a045c2f30115 0x1c545a180bd0df2 0x13f42c18c531c32) (w 0x252a153c1a50a6a 0x1cdc397872d0ace 0xe2c0ad87ac86e3 0xdce29a84fd00ea)) (q (w 0xacc1b981871ac5 0x25021b9c1a518a6 0x39721f1c46f1a5a 0x158c35e86c70b86) (w 0x166c33d85b4883b 0x121e246853f0e62 0x121c33b80430839 0x107639b85630e62))) (q (q (w 0x204c463825d11ad 0x250416944b1919a 0x230c70388ec85a7 0x56c6828bd08967) (w 0x1f9424386c10cea 0x156c436872f0e62 0x234c0858c590a92 0x23343828737146a)) (q (w 0xdec4cc8e19102a 0x15d427e80e100ea 0x318c6d98bea82b7 0x22a431a8a0d0e6e) (w 0x1714327899311de 0x1c4c0f780210786 0x14e4437832114ba 0xbf417f852d0a66)))))) (q (q (q (q (q (w 0x205c18e8b2b0d66 0x56c46188e511be 0x23520adc4fd01c2 0x233440988c7054e) (w 0x12cc1bc837b1332 0x320adc0e102b6 0x121c36186751c7e 0x31642a4872f0e62)) (q (w 0x1cdc51a88d30216 0x38144108705102a 0x21b446189e30016 0xa9e0ad837501c2) (w 0xabc4bf81ef1381 0x19dc34888d913be 0x1fc39787350d0e 0x289446544f793c6))) (q (q (w 0x16446ac81390786 0x14441fc88d90216 0x4bc37586e911a6 0x152423e84f709fa) (w 0x235429a8d630b06 0x2c7028821054e 0x278c43688c30e0a 0x56c1c7839106ea)) (q (w 0x264a0adc0e109fa 0x18ac5db42a79c32 0xacc25888a70cbe 0x342227bc0b1059a) (w 0x21b403d808b06c6 0x232c27b839d0332 0x2f44080818307d6 0x19d40f38c5911b2)))) (q (q (q (w 0x126446985490cee 0x28d4397872d013e 0x4bc39b83711b66 0x20540ad86ed071a) (w 0x397a03dc4fd01c2 0xd041b1827105e6 0x1ca462c8101068e 0x121c46985490ace)) (q (w 0x20543768737083a 0x1c0c3808bd10d92 0xe34097807b10da 0x34203dc0e102b6) (w 0xcc01284690532 0x2f44410853f091e 0x1e453e8e3f0b6a 0x29343398b3d0016))) (q (q (w 0x29044368705061e 0x1ec138c81513c6 0x311203dc15b01c2 0x12fc5d4429982f6) (w 0x11c41f1439d89ce 0xacc19d8200883b 0x1ecc1c583d50572 0x143a087a90efe)) (q (w 0x1c4c01085c50e8a 0xa645fb83b714ba 0xbf417f85390642 0x13f418e8b2b0d66) (w 0xdd40ad832900ea 0x35444ce400580f6 0x208403dc4910cc2 0x5640ab8bd105da))))) (q (q (q (q (w 0x21b459e86730016 0xc3c4f18a4106da 0x20540ad832906e6 0x38400288d5119a) (w 0x193c5af88ba8677 0x2204190871303de 0x20ec1ba831d0d66 0x56c19d83739c0e)) (q (w 0x14942b74005800a 0x1c14002415b8326 0x318c71f8e08800b 0xf0c4c988c10c6a) (w 0x221c1908a5d0042 0x14e417c82fd05fe 0x2cac18e852d0a66 0x24a44a7884309fa))) (q (q (w 0x381c4b4838d163a 0x38419dc8db00ea 0x27ca002c075000a 0x128425c40e1802a) (w 0x38622280e08717 0x22ea222c52d14dd 0x4b2243c8b9146a 0x1403a8399034a)) (q (w 0x6940828018825b 0x28dc07988010732 0x4b653e8005025a 0x21fc1cc810517d9) (w 0x316a096c12d000a 0x144cf44f78a7e 0x4b6382812c8adf 0x2eca2c5c0050731)))) (q (q (q (w 0xcc4237855b0562 0x2ea40858d5d1126 0x16622adc4bf09ce 0x39422c6cc570a26) (w 0x66c0d081a50ab6 0x1b641cc83971c32 0x4b6096800500ea 0x29f4139828b07bd)) (q (w 0xc1c37687051482 0x1d45b285630b87 0x17ee3768b4d060e 0xc1c6ec834b1019) (w 0x17ee39b85fa8c77 0x2b6407b81251d85 0x87c15482af0056 0x974441865f19aa))) (q (q (w 0x21ac3cc8869059e 0xe5c0cd81a1059a 0x21cc40388790732 0x1409785fb10fe) (w 0x1a46741889e8bf7 0x323c03c8bbb1299 0x30ec32f82af1556 0xb3c45d825d12ca)) (q (w 0xe5c64a819b059a 0x251448e80050732 0x1a5e41d88811072 0x197c154828b191d) (w 0x22ec12e8c931876 0x32540cd82cd059e 0x1a4434b8399072e 0x257448e89451072)))))))) (q (q (q (q (q (q (q (w 0x15bc00280750bf6 0x18ec25f85c284bb 0x1e6443545c38dda 0x1cdc2e145fb90d2) (w 0x1c1450145c38bf6 0xdb40958ba10e6e 0x4bc2e182570e0a 0x170e25f83070dda)) (q (w 0x2c3828a7d1859 0x220441d88bb01e6 0x1bb42b7825d0b86 0x2612096c12d060e) (w 0xe641cb819b0342 0x3ac400425d800a 0x23aa2e1c00b01e6 0x23c22fdc8d31332))) (q (q (w 0x166231dc8d91cde 0xfac0f38549132a 0x238a348c4e7093e 0x18ec34888cb1cde) (w 0x144c2fd858b0332 0x21ba2c5c005025e 0x1a46436863b9332 0x230c4718d6d11dd)) (q (w 0x38640cd81a10ab6 0x2cdc5428399072e 0x4841fa85fb0b16 0x15d400280750e6e) (w 0x23544cc84b28b17 0x156c09088d28967 0x15d403a86db1332 0x6840cd8e19072e)))) (q (q (q (w 0x2faa090c0050732 0x315c6318b6d0ac2 0x297429683c31152 0xb3409088c31656) (w 0x13f41cc83970332 0x1a4400284930e6e 0x12ce2b784b28243 0x4b425981210b15)) (q (w 0x2aa40808d088243 0x4bc12e825706c6 0x97640988cd071a 0x16a438a8eeb0e25) (w 0x12ce70c86af0b46 0xe5c2598d8d04b9 0x232c46c86d70c22 0x97600288cd118e))) (q (q (w 0x1bb42b187371699 0x36341e58d448ab7 0xe6452f819b0342 0xc741cb86110d6e) (w 0x20d44a089191266 0x324002855b12c2 0x1c1467b80e08ab7 0x1584246831d05f2)) (q (w 0x14b40cc85990b3e 0x1bb40028b2b0732 0x156c25f85130e6e 0x138a12ec25d025e) (w 0x158c5a7455b8a92 0x3422c5c7370926 0x29f4410807900c2 0x21b437a800b0ce6))))) (q (q (q (q (w 0x12c2030c8a7102a 0x1a94304862b1b1a 0x12cc03087130c9e 0x6640cd81a1059a) (w 0x236436b8399072e 0x18600288cd118e 0x1c4c1b881ef128d 0x1acc38288b90642)) (q (w 0x1bb443f8837063a 0x6860028397059a 0x1c4c01085c51a31 0xbf417f832114ba) (w 0x2cac29c831d0d66 0xfec0d084e7073a 0xe640cc858b0192 0x27ac48c41a1800a))) (q (q (w 0x6642c581a10766 0x2a520d0c0050732 0x68403043718e6e 0x18612e84930e6e) (w 0x36fc27b870117a1 0x19dc39b85631462 0x2cdc74388d68343 0x6640d083f511a6)) (q (w 0x68600283991196 0x684249898f16a1 0x68639b800510da 0x20fc45e870516bd) (w 0x17143278ae11106 0xc8452e871303de 0x68427e831d0d66 0x186090812d00c2)))) (q (q (q (w 0x15bc46a870506e5 0x9762b5872e8343 0x4b409080610341 0x1b6036841e80c3) (w 0x2ba090c6e71ab9 0xfbc59f412d9b7a 0x5be03a816e8343 0x18403a833b00c2)) (q (w 0x158429e869280c3 0x11640b1805e8677 0x1fc05782e513be 0xa241468bd102aa) (w 0xdac71f836d1042 0xdce005881514fa 0x1f9a258c5631699 0x13de00780070022))) (q (q (w 0x9f4395868d0b29 0x2d6c02080450a92 0xb9c7288a8507be 0x1e6410885c301d6) (w 0x12c418482730016 0x49c29386d08ad7 0xb9c27b41278c86 0x49c35082f385e6)) (q (w 0x32e433a85670b0e 0x49e29f853d01c2 0x9ce258830904e5 0x3ac17380d507bd) (w 0x18c4139800b0422 0x12c4093856b0a26 0x35639b8309025e 0x2c400f83ff0ead)))))) (q (q (q (q (q (w 0x2bc1da813713d6 0x554147812117aa 0x74c4d3836b02a6 0x3cc075839d0fce) (w 0x1b4c18484fd000a 0x1bac45c810b09ee 0x49e3768e5104ae 0x304c4f5823705ed)) (q (w 0xcc46ac8135026e 0x335c65a810b16b6 0x13f4002800b0b86 0x1ba4728812704ae) (w 0x35436986eb0dda 0x38fc0f58ddc81ab 0x3ac616810506d6 0x41627b830901e6))) (q (q (w 0x3cc3f381e1135d 0x1bb41b080eb064e 0xc241c6812f020a 0x12e43878a4a820b) (w 0x328c6208d1f18e6 0x1b6c41f81ef0c32 0xd847288ca5064e 0x4bc02180451d86)) (q (w 0xc2427e8005071a 0x642093c0611cf6 0x2c845f58cd70216 0x110437586ed0dd2) (w 0x49c21f8c2d086a 0x3ac73d83b10fb2 0x354082800b01e6 0x22ea06ac309000a)))) (q (q (q (w 0x7ac1b5410599ba 0x1f9c082849d0da2 0x41618480f301d6 0x22e4454810b1595) (w 0x22ec08286eb0dda 0x358c24e8af6820b 0x69429a84b90536 0x30b400c83bd0086)) (q (w 0x3cc00584fd01d6 0xa6a093c1050612 0x3cc07580190a6a 0x41400581270dd6) (w 0x123c5e840d581aa 0x267402f8bb90c8a 0x17e109807f05ca 0xbe436d8997032d))) (q (q (w 0xdcc461856702aa 0x16d402f8673015e 0x208403f82131976 0x17e00588151c0a) (w 0x2c6c31a8c6317a1 0x30944c6852d0a66 0x347c18183010972 0x230c36d8c4118e6)) (q (w 0x233440984fd000a 0x9c400d8033118e 0xcec0058e051042 0xcec02f897f00c2) (w 0x35403089e3000a 0x4ec00f805c8067 0x13f402fc535097a 0xcc46a8257034a))))) (q (q (q (q (w 0x15c648410581aa 0x1f4c3af8449090a 0xb3c68f8e5b096e 0x39b460a8c2f0b06) (w 0x204c09788c30db6 0x69429a88c7119a 0x2f42093c00509fa 0x38fc3ed882100f6)) (q (w 0x260c59e87e914fa 0x49c1878a4d1482 0x2354082897f06c6 0x278c40a800b0066) (w 0x1841c6812f01aa 0x1ee508824e8067 0x3560028c1518e5 0xca082c1f713f9))) (q (q (w 0x292a019c06106ea 0x21fa093c30103fe 0x1cdc437810b146a 0x18b4093888282a7) (w 0x9f4387801f0c12 0xc0c02484b90976 0xcd409b82290d72 0x13f417381530662)) (q (w 0x21bc36d880710e6 0x21b4435821104ae 0x10ea00fc061000a 0x30541cd82cf1602) (w 0xe543a48338824f 0xc0c18081270336 0x220c30c8ca301aa 0xd844348ca5182a)))) (q (q (q (w 0x184002838d025e 0x1b6c43c887309fa 0x17c44040d590de 0x35412b801f17da) (w 0x7e435886d09fa 0x1bb439b8a3500f5 0x21ac3cc812f146e 0x20407187fc80bf)) (q (w 0x1cbc33b86871742 0x3594166854916ae 0x17c5f688810736 0x2cf45e28a370f32) (w 0x21ac00f86ed149a 0xcc23a800510da 0x163828061071a 0x5ba00fc0f3190d))) (q (q (w 0x7f46c14033800a 0xcc58e88da80bf 0x1d40028061071a 0x1f2437d8d4e800b) (w 0x1d6104827a8067 0x28ca03dc247188d 0x1445b40818626 0xe64099891681ab)) (q (w 0x11cc7238670824f 0xfac30885ea8267 0x78c19f41538db2 0x13cc55d416f83be) (w 0x8fc74a419b8792 0x131c0878be483c3 0x196c00a41eb8992 0x1ba449741ff8cc6))))))) (q (q (q (q (q (q (w 0xcfa127c627046f 0xa241b742718dda 0x20bc155427391ce 0x2b44d3428f851a) (w 0xbde1e2885c8537 0xe5a19cc54f0999 0x1b5459487211942 0x332c43e433b8dee)) (q (w 0xe5637c8cb686e7 0xe6e0758da11065 0xdb21cec54f1125 0xaf46af43b181ba) (w 0x8cc0c8860f066e 0x1cbc0c9836c878b 0x1854755412d825a 0x2f9402881368877))) (q (q (w 0x2bc4119822f030e 0x127c2658893066e 0x3cc1cd422f8216 0x1c043818c368737) (w 0x277414144418d8a 0x68c09c444983de 0x19dc6ef413980a6 0x123e1148546890b)) (q (w 0x12c640e83751029 0x4f609e80db1a05 0xcdc19981830225 0x1d1402784088227) (w 0x39a44e2875f08fe 0x12b408c84d889e7 0x189c5cc88ae8233 0xbc23083e689ef)))) (q (q (q (w 0x5340a084d8805f 0x16d4163836e8283 0x55c150814708ca 0x2142163c65f02e2) (w 0x51c0cc81bf157e 0x55c16382a111f2 0x207410682211066 0x7bc4388e9d02e2)) (q (w 0xb1e2d78ab28543 0x336c464816d1065 0x146c35d416d8016 0x2e3c3878ab687cf) (w 0x214447f84618642 0x11960fc86191d3e 0x214228dc4e503cd 0x329c15345279d3e))) (q (q (w 0xa8452488aa854f 0x20cc5c4816c8543 0x11e40f7800b0cbe 0x240435c831d063e) (w 0xf641ee89e90976 0x39f431582a10786 0x23fc232890509fa 0x38fc66d416d8a4e)) (q (w 0xc5c0ab81750106 0x5d40aa8d488543 0xa84419807f0442 0x664455881d0016) (w 0x23fc0b688f9157e 0x11944828e7d0a4e 0x4041fb84d882db 0xfec554861f0a2a))))) (q (q (q (q (w 0x177450687b907aa 0x114424e8901131a 0x7dc0f8864f0786 0x12f45838a6f10a2) (w 0x2e042bc826f1b3e 0x23fc29a800b17a6 0x1194482881b11ea 0xa86455816d1206)) (q (w 0x240c15084f511fd 0x434279416d82da 0x16a473b8337057a 0x17b42a886b70b56) (w 0xfac60381530a96 0x54e30e86d90466 0xa863ea83c90b25 0x3ac63a85b31b91))) (q (q (w 0x2f41334465843e 0x2f60d180510b06 0x1d6c5ee819d1ac5 0xacc0a544f38a6a) (w 0x2f42798cc50e42 0xe5415085930b8a 0x241430c8ca30faa 0xa44288bd308ca)) (q (w 0x23d448486d50dee 0x5b4462881b11f6 0x23fc29a84f50aea 0x2ff45378d688053) (w 0x160c0ce84f50af6 0x2ff45f7414b89ea 0x164c2e280bd0296 0x14d427a861917a6)))) (q (q (q (w 0x3ac4888dc88297 0x21440a589050c56 0x23fc40d88fb11ea 0x1c640b688c50c9e) (w 0x231407788f90052 0xc8c1ef414b82da 0x11040758e011222 0x24141cd821f0c56)) (q (w 0x13d4651421f903a 0x52a191c61911fe 0x87c32883230ca6 0xa4327816d118a) (w 0x74c539402991f2 0x4dc5838833199e 0x15c5df80f30652 0x14d412b885106c2))) (q (q (w 0x13d41cd80eb01de 0x52e0b688c511fe 0x328c3868bd30541 0x18740a589050eb2) (w 0x206c47d88f50052 0x22ac47f853509ea 0x14d427a8d9e8053 0xa601488ff0297)) (q (w 0x15ea0b6c05f1c59 0x320e9c4e90906 0xc8210fc6570cba 0x2aaa150c3191cfe) (w 0x1c243838ab5067a 0xa842d382eb0016 0xc6432788bf110a 0x186455b42a19146)))))) (q (q (q (q (q (w 0xc644b58e7f0542 0x1c1c55a42a184ae 0x18403243238e12 0xcf6139817480c3) (w 0xe9a1efc3d10e8d 0x1bac39642e185c2 0x119647388848883 0xdc62c5858906e1)) (q (w 0x25d2274c6bf1c89 0x41c09a829902fa 0x14b43278b0c82fb 0x149e52a895889e7) (w 0x73e05080a9039d 0x11f434c8b490b01 0x1a7435087310a92 0x152e1d588e70cf6))) (q (q (w 0x25622a8c4f512b1 0x236418e86b9160e 0x23622a8c55119ae 0x15441c68cd70b4e) (w 0x1ce4175854a8aa3 0xa240b282aa8a97 0x25622b5c8e704e6 0x15ac66b88d9028e)) (q (w 0x2104483865f05d6 0x1ffc1918a7c8adf 0x22fa191c07f0106 0x15be2a888850ade) (w 0x372a03ac23f00e9 0x15bc4b5457980c6 0x375c7298d3e8adf 0x1ce43f686ed1522)))) (q (q (q (w 0x25622c3c34f05e2 0x21040ab827304b6 0x236445f8885120e 0x193c293458999ae) (w 0x2c2c487ff1a72 0x25bc37b8885117e 0x149e2a889070e72 0x21042a88465120d)) (q (w 0x25643278a3e88cb 0x241c17888bf0ad6 0x11940e788410aa2 0x1544483835b0aea) (w 0x11961ad83a6839f 0x140c01181cf0755 0x149c178846510ca 0x22144208551120e))) (q (q (w 0xea417088e68047 0x8940138b78839f 0x23c43278b5f0ce6 0x210435b82fb0b92) (w 0x236445181f90b76 0xa8418f800b19ae 0x186444288bf0b76 0x228c0fc8551120e)) (q (w 0x335c46c856f0046 0x24e40cd8958804f 0x8c45181f9004e 0x8e66b88d90ade) (w 0xeaa013c16304e5 0x3e401381551132 0x58e02f87c881f3 0x66e037835b0505))))) (q (q (q (q (w 0x2974112c0210641 0xb863798b608543 0xdaa191c00b0645 0x2cc2044465861e) (w 0x15462758ea88a4f 0x73a07cc0f90679 0x8c4b3873d1082 0x25640028907110a)) (q (w 0xf6c6b6456f90ca 0xc8c07c43db89fa 0x236444281711082 0x2194002890719ae) (w 0x3e41cf814681f3 0x210444281c5117e 0x23642b7802312ce 0x2194002890719ae))) (q (q (w 0xbc41d5402392b2 0x22fc5d6802281f3 0xc540f2836c8047 0xc5c0f240138026) (w 0x4c549836b06de 0x4e382872d0e5e 0x2742011c0231109 0x337c4e8432382e2)) (q (w 0x44003800f0032 0x20dc052809d014e 0x1921cfc8190de6 0xd3441988090962) (w 0x1c007880506a2 0x11476188450022 0x2742032cb7d0086 0x1c0078833000a)))) (q (q (q (w 0x29c052809d0022 0x11f4544456f80ca 0x7141f580570812 0x20a439e8c568b13) (w 0x20dc03284f10b12 0x2df41a7880d0c26 0x15cc0e286f10046 0x10c0228ec316d6)) (q (w 0xe7c40c856f0de6 0x20541c68323014a 0x274053856f0692 0x1ff440c8b7d014a) (w 0x1960088007001e 0x19402180451675 0x17c41f40659032 0x20541918a28873f))) (q (q (w 0xdf440e84db06ae 0x15242b188451652 0x20ec414880509aa 0x13d427c84fd106e) (w 0x10c007880909ca 0x2740238011000e 0x19436d80a7014a 0x14843fe432389be)) (q (w 0xc64008800f000e 0x29bc5cf857c89b7 0x15be19180470086 0x3f44cc81bd0961) (w 0x3c00384db102a 0x392c5c940fd80ca 0x211405d80ff181a 0x5042a486eb0af6))))))))) (q (q (q (q (q (q (q (q (w 0x2c0c41b849d09aa 0xdc2b78a6f0972 0x6436d8047105a 0x1940088809025e) (w 0x10c07e81510646 0x14d4003800f0082 0x1c00780191012 0x14d440440fd8022)) (q (w 0x44003800f0032 0x50639c872e81ff 0x202226dc1a30b05 0x3c07d456f9cca) (w 0x1ff22b9c0fd000e 0x1c0078ae71996 0x15bc69845898022 0x11c0088007001e))) (q (q (w 0x269a2b7c0650652 0x13542b786eb14ca 0x10c2b98589106e 0x4407e83cd008e) (w 0x33fa07ec0ff0646 0x12fc28840ff8346 0x17c100451181fa 0x4dc701801d03aa)) (q (w 0x2dfc6578377171e 0x1e8c3a781a51046 0xae43ae877b0ec6 0x67441681a3006e) (w 0x2024191853517a6 0x1c0078019079a 0x1b6c19a83370022 0x7dc5e0420180ca)))) (q (q (q (w 0x15be0328823105a 0x37d213ec2f104f9 0x203441f85eb0c5e 0x1f0c715805f07da) (w 0x21141c180cd0e9e 0x194411882d006e 0x3e22b9c3fb03de 0x2ac413245898e72)) (q (w 0x194194880d06be 0x1d3c550839e8b4f 0x21142b983831082 0x20b401b85a70b12) (w 0x144441b80451046 0x1b6c19189fd0632 0x9f4406439f80ca 0x10441180371c56))) (q (q (w 0x15ce30481ef008a 0x162641f8aa11081 0xeac1d482f106bd 0xe0c3f887390b4f) (w 0xcbc1cf85730e9e 0x20b401b8007001e 0x27f418c81030652 0xe7e0328011079a)) (q (w 0x114020863104f9 0xe7c2a3856f101a 0x27f40f788090a2a 0x68c0cc806501fa) (w 0x640d2881d033a 0x8040988007001e 0x28f213ec011079a 0x114020835505e2))))) (q (q (q (q (w 0x328c550883e873f 0x98c1198bc11082 0x1940228823105a 0x186430985888adf) (w 0x16a46134573808a 0x1f0c1f685eb0d6a 0x99415980cd0ebe 0x20b401b89ad0466)) (q (w 0x99201bc0651046 0x1d246398b010566 0x2a8441f8ca303e6 0x15cc2b780371082) (w 0x20245fe839f101a 0x114411882d07f6 0x144441b86db0646 0x69440e819d0346))) (q (q (w 0x40c003800f0032 0xf34100813100ca 0x145413e88150022 0x1c74307403781fa) (w 0x18ac406883f135a 0x107a022c0650c62 0x291c01180451582 0x10402184b9093a)) (q (w 0x152429a8323008e 0x399426e404188fa 0x152402087f10dd6 0x10c29a8d630b06) (w 0xdc2888837008e 0xc8c40480fd0a2a 0x1c0078019079a 0xc8c58340378022)))) (q (q (q (w 0x3c00c80370d72 0x29c4e88011000e 0x98a00cc0a5013a 0x148201bc261016a) (w 0xbec0a740418022 0x3c0038833008b 0x6205ac0650022 0x443fe80b50a42)) (q (w 0x2dc205ac007001e 0x1f9c0de80fd05d6 0x1c00c87fd016a 0x163400cc00f0022) (w 0xf344498549097e 0x71439e80650022 0x1ff418c8041088a 0x64003800f0022))) (q (q (w 0x2d661e87fc8083 0x1c0208833000a 0x2042020c011001e 0x443fe81c5174e) (w 0x207400c8007001e 0x158c6c88844800f 0x201428484d50a92 0x10441b8007000a)) (q (w 0x19436d80470086 0x29c05289d10032 0x14cc1c5400f813a 0x205425889988023) (w 0x1c1c68065001e 0x3e3828440800f 0xfda00cc61f0045 0x177c12840418bbe)))))) (q (q (q (q (q (w 0x11e2ef86828087 0x8a032c5df07f1 0x19dc011409d8b5e 0x29e2fe8022814b) (w 0x8a07ec6030045 0x180401142018bfe 0x9f6303802284a3 0x209212ac5df04a9)) (q (w 0x189401143238bbe 0xe7e31080228717 0x18ca1e6c6f10045 0x18a401143f78bbe) (w 0x1106311802287f3 0x8a222c6270045 0x1ba401144b18dde 0x91e12380228a23))) (q (q (w 0x8a2b7c5b70045 0xfcc01145738cf2 0x906120802287e7 0x8a122c2450045) (w 0x2a84011424b8496 0x16365a880228b13 0x1d4a2d7c5d70045 0x26c401145b58bbe)) (q (w 0x170e33e80228b6f 0x8a2ebcba30045 0x2fec01145fb98fa 0x17fe46780228bfb) (w 0x8a300cbf50045 0x35d40114603966e 0x185657080228c0f 0x8a30fcd7b0045)))) (q (q (q (w 0x29e401146219436 0x18965b780228c47 0x8a313cd790045 0x1814011462999aa) (w 0x18ce53b80228c0b 0x8a321cb2f0045 0x364c011446b88d6 0x196e4f080228c8b)) (q (w 0x2b6233bcb870045 0x19c01146798bbe 0x94e2ef825280cf 0x8a33ecd170045) (w 0x89c01146839612 0x1a365188022844f 0x8a348ca4f0045 0x27d401146939386))) (q (q (w 0x1a9e4e780228d2f 0x8a360c9790045 0x2ec401146cf9ad6 0x1bbe4df80228dd3) (w 0x8a177c2ef0045 0x262401146f19432 0x1d4e2ef8ba08e53 0x2e523abca130045)) (q (w 0x177c11e47718bbe 0x177e6ff8022847b 0x8a3ccc7dd0045 0x8dc011407b80f6) (w 0x93e1278022846f 0x8a27bc4f70045 0x121401142c7858e 0x18c424b806c8047))))) (q (q (q (q (w 0x1216002880880db 0x1eb62a98c0d0af9 0x21ba3d8c8f311b9 0x354405747918f22) (w 0xabc144836706ca 0x1fc0aa889908f6 0xd96003845708c6 0x328c0088bd31325)) (q (w 0x1ed61f68c3486cf 0x29fc08f83511b5d 0x2be00380ae8f83 0x1d92339c0070ce5) (w 0x1c5454765800e 0x1c9e00387268fa3 0xb0a17ac00705e9 0x1c3ed42c3800e))) (q (q (w 0x1f3e00387ce8fa7 0x20aa0a3c007028d 0x1c21a47db800e 0x1f76003882e886b) (w 0x28021dfc007077d 0x1c21f47e1800e 0xf0600383c0887f 0x23da1ddc0070775)) (q (w 0x1c44c47e9800e 0x1fb60038b728fd7 0x17fa3f7c0071225 0x1c47345ff800e) (w 0x20160038dda8fff 0x247a406c007121d 0x1c3604811800e 0x20560038dd68d83)))) (q (q (q (w 0x368a177c00705dd 0x1c0b34819800e 0x22e003808a82cf 0x3b6212dc00704b5) (w 0x1c746481d800e 0x9ce0038272903f 0xa3a096c0070259 0x1c19e428f800e)) (q (w 0xdc60038370867b 0x15aa2a5c0070a95 0x1c2c3456b800e 0x73e00381ce8b0f) (w 0x32c2013c007004d 0x32c0574007800e 0x32e1d482c1031a 0x27e2029c053162d))) (q (q (w 0x208e406818d8236 0x542412c6ed1bbd 0x9740574829902a 0x20ae222825084bb) (w 0x462416c0a50e55 0x6d417a411987e6 0xcf241ac3a7105f 0x1f743f5829702aa)) (q (w 0x6404e82368fbb 0x20de1ad8b24846f 0x13da41cc2bd0ce1 0x1f3a41dc34f05e2) (w 0xc3c138483f8ffe 0x1b0403783f49083 0x17fa03dc35300f6 0x18bc55341c7838e))))))) (q (q (q (q (q (q (w 0x1b061aa89ee8bff 0x93e2b78241049d 0x81c12084451b01 0x398441f8012840f) (w 0x37ea009c6eb0e72 0xdf419d483f879a 0x1e5618987949087 0x3422422c6311b69)) (q (w 0x2e1242dc353022e 0x15ac13986610cb2 0x1c0c12e48659176 0x90c55789fa84bb) (w 0xb5c0574885902a 0xd5c6ce42d785ca 0x1eec63642e585d6 0xf241b387cd045a))) (q (q (w 0x1ad400884bd072a 0x323c46a488d8972 0x25540058865000e 0x22ec48182eb1102) (w 0x35f44aa8861000a 0x6c43f583a690c3 0xffc5f1486599da 0x1f12440ca051532)) (q (w 0x14dc2c1416382c6 0x14dc6a6489988fe 0x179a44ecc2b1b1e 0x35ba44fc46f08e6) (w 0x141464648a389de 0x324309889e914b 0x295c3b2858a915f 0x1822c5c4930e6e)))) (q (q (q (w 0x22ee49e876586ea 0xbc44f285d10335 0x162c4a788bb11f6 0x124c212842300ca) (w 0x1096316850d00de 0x22ca2c5c2f1106d 0x65a2e8c06f13b6 0x10740aa856d023a)) (q (w 0x21e440f893d09ea 0x3242e882df05e6 0xb7e2818304832f 0x16040cc87cf10f1) (w 0x253c430847108da 0x216428182df11f6 0x65e4a78861032e 0x13f420e837111f5))) (q (q (w 0x109442c893d000a 0x364064894f032e 0x17bc3088229125a 0x11cc23780c9113e) (w 0x227a0cbc8af112e 0x3240cb89490c16 0x11cc064871e832f 0xb7e0cb86af08e2)) (q (w 0xdd447d81c50f9d 0x1adc18e430590f2 0x65c16f894f060a 0x13d429a857a832f) (w 0x11c4236893d05bf 0x65e0cb8861060b 0x11b42bd85351279 0x18341b4437188e2))))) (q (q (q (q (w 0x2292212c46f08da 0x13e449e456d8c3a 0x253c382868c8ba3 0x17be0cb80c901b2) (w 0x2184306c5351909 0x174449e841d0bde 0x185c1b445d18192 0x12c41f980fc8bdf)) (q (w 0x5400687d881fb 0x3c0ad468d802e 0x385c361836d0cf6 0x1ce43ff8b690e0a) (w 0x2182007c7cf038a 0x1cec430415b838a 0x1cee39e8860838b 0x21822c2c58510c1))) (q (q (w 0x6fc43041c38386 0x1cde39b8860837f 0x2182244c48910c1 0x1234430453f8a7e) (w 0x158e2b18860891b 0x21822b0c56110c1 0x159443045678ace 0x124e24988608acb)) (q (w 0x218224ac49510c1 0x143443044998932 0x141e28388608a1b 0x2182284c50910c1) (w 0x14f443041cb8396 0x157e2af88608a7b 0x21820dcc1b910c1 0x6cc43041b7836e)))) (q (q (q (w 0x7360e688608367 0x21820e4c1c910c1 0x1654430459f8b3e 0x16662cc88608b2b) (w 0x21822cdc59b10c1 0x167443045978b2e 0x150e2ba85428b3b 0x126a2b8c5750ae1)) (q (w 0x15d42a0449b8aea 0x14562ba85148a83 0x1cfa287c5750a1d 0x1ce45b445758aea) (w 0x46628581188e7b 0x22a2c5c6310b15 0x140409c408b813e 0xce636f83388273))) (q (q (w 0x14a36fc6e31add 0xd6c27b40538a02 0x14061ad888489ef 0x3a3a0bfc6e102fd) (w 0x5ec0bc46e1807a 0x5ee1c6825a82f3 0x7aa003c38d000d 0x1b7447e41eb8dce)) (q (w 0xf1637283c484b7 0x1b9628681cb0b3d 0x141c39fc1e71281 0xbd42b986a28f9f) (w 0x11bc28d481f815e 0x16c128483788e2 0x11bc23685ee90c3 0x2162442c4f910f3)))))) (q (q (q (q (q (w 0x31241a688fb000a 0xb4a452c307064e 0x124c35248af8ac6 0x20de41b893c9167) (w 0x22ee24f84e5098d 0x227a45fc0d9129d 0x232630585a30dae 0x1f62467c6d501b1)) (q (w 0x233c4a7420f841e 0x1b64457894e91ab 0x26404b808f0daa 0x22be216842b084e) (w 0x15b6237846d0ad9 0x22fa44fc5a3113d 0x1cdc4a748d98ac6 0x182c44f48cf919e))) (q (q (w 0x22fe39b88be91bf 0x3c43ec48e786e2 0xd3408f86470de2 0x23ec00288590a12) (w 0x253c16988e5038a 0x1b5c36c86db115e 0xdc447386d30daa 0x25c04785d1119a)) (q (w 0x10b421584270132 0x1b2c31946d3927a 0x23ec002869310b2 0x239436a894f127a) (w 0x1b6416983f30db6 0x26404b84270856 0x1ce436b842d011e 0x1b4c49686d5129e)))) (q (q (q (w 0x18cc18288be8c67 0x18cc27a88ce8c67 0xb7c24a4633927a 0x474057806b0846) (w 0x24f4238846d0cee 0x108a16fc50b07e6 0x1594057806b092a 0xb7c18286778a16)) (q (w 0x162404e86250592 0x250216fc39f07e6 0x11c423782df0a36 0x1a4447d42df927a) (w 0xb4c12b893d000a 0x10ac16f8859106e 0x23c04c8097084e 0x36228dc8d5085a))) (q (q (w 0x19c34646918db6 0x134c25584ad077e 0x1a444a785c30ac6 0x90447283050a0e) (w 0x12c41f985890cb6 0x25c047883705a6 0x10b421584270132 0x216400288fb073e)) (q (w 0x146c44b893d05be 0x110410c818080cf 0x24b42e888cd013a 0x88c10742df80ce) (w 0x83c00c85d8841f 0x14242b183c30c8e 0x2164288841d080a 0x1a442b68305129e))))) (q (q (q (q (w 0x274237846d0db6 0x1744466893d09f2 0x24b416f88970c3a 0x11b46fb43bf80ce) (w 0x187449e84f908de 0x19c49682df112e 0x1b4438188d485bf 0x174c32e868d095e)) (q (w 0x60410782df14f6 0x23941e683070032 0x24b42e888cd077e 0x24f2033c09d00ce) (w 0x124c20d42df910a 0x106a1dfc3f30a0e 0x1cc220ec3f30a0e 0x10741f144418ace))) (q (q (w 0x124c1c5893d08e2 0xefc16943e386e2 0x25c04784e509ea 0x10b421584270132) (w 0x188a1dfc38b127a 0x1b644a782d307e6 0x26404b808f0daa 0x18cc216842b084e)) (q (w 0x1f442ca44af8716 0x221449685070b3e 0x15cc4a786f703b2 0x117c34d86a5014a) (w 0x2524319893d08ba 0xfcc39f41d980ce 0x24f4238846f0846 0x7641f08dad0f9e)))) (q (q (q (w 0x19c49e847108de 0xe2c16f892c83b3 0x19c4a4837103b2 0xe2c1b4892c83b3) (w 0x24f4237846d0c12 0x171a16fc0671292 0x29430b83c919ca 0x1b54257894f125a)) (q (w 0x2524319893d0d52 0x24f216fc2df00ce 0xda6033894910f2 0xb7c1b483e31259) (w 0x183424941d983b2 0x24b20ecc1d9127a 0x11bc23681d90bde 0x7660338949127a))) (q (q (w 0x1a6c35285650585 0x117422f85950b3e 0x124c1df84231b5a 0xb4c49683f30716) (w 0x137c27284f509f2 0x26404b808f03b2 0x24f4216842b084e 0x24f2033c0670c66)) (q (w 0x19c0cb88cd114a 0x4f4249859c83b3 0x76428384d50c66 0x252430c889e827b) (w 0x12b4402820f112e 0x3644a786eb09a6 0x19c0cb88cd0dae 0x83c46f894881b3)))))))) (q (q (q (q (q (q (w 0x141c06c813c83b3 0x233436b81d881b3 0x19a09ec067032e 0x4f445241d99192) (w 0x19c0cb88cd127a 0x167209ec50715be 0x1672107c495039a 0x1a3409484890372)) (q (w 0x1b1c380870309ae 0x18cc348894f0e5e 0x4a609e88e50a0e 0x5441d6811d1019) (w 0x476283806f0396 0x48c16fc67b015d 0x1cc409486c709ae 0x1a444a786eb0e5e))) (q (q (w 0x65c4668355023a 0x83c09e88e500ce 0x35c208ec6330a0e 0x11cc23781238c26) (w 0x225a094c0670dae 0x4f44728129023a 0x233416e808c823b 0x1442c8067032e)) (q (w 0x15142ca4369927a 0x2b8c2ec83d9081a 0x954077830b0b66 0x18bc4e482830582) (w 0x36428386330432 0x225c1ac806f027a 0x233449e800510b2 0xda44a78067032e)))) (q (q (q (w 0x31dc091811d11f6 0x11bc09e88e503b2 0x26404b808f08e6 0x1b5c216842b084e) (w 0x250c44b40d980ce 0x2e2c57a88e515d2 0x11cc00288590a12 0x13e42128c770082)) (q (w 0x25c49e80d9125a 0x23c04c84270856 0x19c0cb88cd085a 0x11bc69b8b76823b) (w 0x18440cb88cd08e6 0x1b5c27c842518ee 0x10ac04b893d00ce 0x10b40478099084e))) (q (q (w 0x23942848b8a811f 0x225c2b6812910b2 0x10408e88fb011e 0x236403380d9125a) (w 0x2ba047c0670dae 0x22ec4a040978372 0x24f4238846f011e 0x19e18280670dae)) (q (w 0x23e27a85350b1d 0x22aa04cc21913ad 0x215206cc84b000a 0x1407980eb0016) (w 0x3bc06c811d81de 0x3cc00588328247 0x3bc09180d901d6 0x2e457983428253))))) (q (q (q (q (w 0x14409b813b0202 0xe543ea83668277 0x186427e85351606 0xf1409b413d80ce) (w 0x5f6033810b02fa 0x32cc25184530b25 0x1864456880f0976 0xcb42f5419780ce)) (q (w 0x91c37741d98d6e 0x956246859e8433 0x2c02141c0671335 0x19c470430580ce) (w 0xcb60338bd88617 0x1f221a1c0670e9d 0x19c3ae436780ce 0x26e033809a86d3))) (q (q (w 0x1d8a1b8c0670ebd 0x19c06643bf80ce 0xf860338b1a819b 0x1d321f1c0670f99) (w 0x19c3a1440d80ce 0x109e0338430884b 0x1f12215c0670a75 0x19c4e2442d80ce)) (q (w 0x117e0338c4e8863 0x303a236c06717e5 0x19c639446f80ce 0x11ce0338c0a88e3) (w 0x1d22244c06716fd 0x19c6a7449580ce 0x135e0338dba895f 0x1e5a28dc0671bd1)))) (q (q (q (w 0x19c6f5453b80ce 0x15b60338b928a8b 0x2bb22cac0671519 0x19c1a245c380ce) (w 0x17460338d26868b 0x28a2f7c0671c05 0x19c63740a380ce 0x188e0338b8c8c1b)) (q (w 0x164a319c0671325 0x19c259459380ce 0xf1603383c48967 0x54a153c067054d) (w 0x19c446415380ce 0x58e03381628cb7 0x11ca019c0670065 0x11043e940678166))) (q (q (w 0x1edc1b344418e6e 0x144441643d387a6 0x1a463df87e48d1b 0x207a349c0190c41) (w 0x1aa639d81cd0372 0x167c2118b591b59 0x141c1f986a9083a 0x15c220ec4930716)) (q (w 0x1f040a446cb8a4a 0x19da0a4c3510396 0x16241f984d50496 0x2432125c50d023e) (w 0x21f226ac7070e12 0x3b6c46846779db6 0x22dc516887c8da7 0x114c31b842c8ddf)))))) (q (q (q (q (q (w 0x1bc63fa866e88a7 0x17a10cc3cd0431 0x1974486473f994e 0x19ce38286728e87) (w 0x1d2637585630e5d 0x24323a6c6311165 0x21f23a7c6610cb2 0x56c1d5475d801e)) (q (w 0x3c46d088088ebf 0x22da3b1c35701d2 0x1e5e46886778cee 0x2f323dfc4930845) (w 0x1b4e45b86d3071a 0x2ba093c37d024d 0x1a820e6c1b9039a 0x1b5459447c18fa6))) (q (q (w 0x1f2605286ce8f8b 0x2ab23e6c47d1a5d 0xb9c13d47cf85ce 0x8441a58247088a) (w 0x34040758d668fa3 0x1b4e369887c8fb3 0x96e277854f04b5 0x20162cc84570b39)) (q (w 0x387a3ecc7d910f9 0x25c2ce481f860e 0x124c2b1820f0e7a 0x83e2b0868c812f) (w 0x13a639884e90d1d 0x1a6a04bc507012d 0x2ba347c5d308aa 0x184468d482d8386)))) (q (q (q (w 0x19f408b8756906f 0x1d763ae8bcc8eaf 0xd0c1678379072d 0xc6a167cd151a8e) (w 0x294437c845102c6 0x386438a8b430e2e 0x299c0994859994e 0x179c53081850576)) (q (w 0xf242718b3f1bda 0x33b2099c3eb0b46 0x14d439d45e78e76 0x2ac05648799b3e) (w 0x5c44ad40ab952e 0x242419e811511b6 0x196414740ad8016 0x6fc286859e822b))) (q (q (w 0x2f5a442c493051f 0xd943f8488d83f6 0x564704800b02ae 0xe340b980ac86cb) (w 0x34405740ad86ca 0x94157828908b2 0x5543f8803108f6 0x2c041817502ae)) (q (w 0x11663f6836c86cb 0x1c240ac833d00fe 0x1f7401383651c12 0x1fc08a4027815a) (w 0x10e42218cdb0fe2 0xaba013c00b004e 0x18ca056c2e900ee 0x1abc2e387af079e))))) (q (q (w 0x4561ca8c4b0e22 0xd140f98301172d 0xadc199433d8e8e 0xcf40ed822b050e) (w 0x109c1b386330f12 0x4561ca81150ca6 0xccc081822b0e89 0x1ed20edccf9176a)) (q (w 0x41c1a183050f7a 0x9c44342878216 0x91c41f40279182 0x361c6958032856f) (w 0xce54e86510636 0x19e09a8067026d 0xe3429a89dd082d 0x33d89ca)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(3,869289846576422965),(5,11611168925),(6,128657491853445),(7,17114341533),(8,6107627605),(9,140202162528428),(10,128657491853459),(11,128657491853475),(12,15638241382),(15,99517346365597),(17,140754603130982),(19,17047232638),(20,864777446627999785),(23,15302434957),(25,17282012708757215071920667066680770566),(27,468396903785332753),(32,13423403111),(33,819747502366670951),(34,4362526773),(35,1144045712696524903),(41,3837359656632313913361),(44,9740061028098951421956),(45,100067035119783),(46,29319845709392280750858244),(47,119989614136321549866778630),(48,69824693149756),(50,14362927207),(51,237711086272214958134509355014),(53,905319193217540233),(54,905332389907341457),(56,756688309946753156),(57,900803498022609028),(58,70126146975197199670255779),(61,77076917031147808721412198),(64,1108003718182658195),(66,3726467505962992566307),(67,4482927558662444386088048768786577),(69,7674750851107746095244),(70,125352848924696),(71,6510256188),(74,7416487432919978786868),(75,9445881501855260352608),(76,99517145063524),(77,1823983139865886726),(78,15369789542),(81,144295842330118956928087767470562292736006),(82,17114718310),(83,9076870068534930620518),(85,619028357102712619032512872605),(86,8707732492637753712773),(87,11678236816),(90,815240602794885144),(94,257520848017082000808675057681),(96,77380661420835825108852808),(98,756693258285949060),(99,8560118005452542083217),(100,974901),(101,9445602261634322325655),(102,1841997538375368710),(106,11543257113),(108,105564660236373),(112,9224480051020600803506),(124,140750441750688),(126,8560307181928007909478),(127,3579091737044815364113),(130,30240126869509),(136,1044961021390299300),(137,688330328327437770552456183826),(138,1315885540961315527074406171265710829753909252),(140,9076766468696171503718),(142,815246650846650433),(144,3247018808627530489881),(145,864790644794236993),(147,38386678585976561416445977),(148,105565264257109),(149,117658147291287),(150,9445881521099733614736),(153,20937734515468317633197828346332389382),(156,436889297707253777),(157,4989928379747691700914454547079185),(158,250093207523016222935410221062),(159,17046904958),(160,1148555360443547841),(163,6494033124647932264501),(164,7969961819877565210720),(165,7248552021),(167,4362510386),(169,2089328376143321511229624991162374),(173,106113677893728),(177,2211045117289995720523604235010054),(179,7416415375880193605790),(181,14832353435),(182,119989614136328148010287110),(183,1107986675685171363),(184,121501739647029),(187,3246919723936156688401),(188,572022027553349663),(189,7121222428106892681269),(190,255046176716752412443918278681),(191,571991241227755547),(192,1044961022799577252),(198,828762947891486873),(200,463904850170945558),(203,425881902322606845162953187332),(205,70125113998057619821199513),(208,807172572689278726433300611094),(213,8707908163813707972808),(217,88521357631584),(219,88521357598816),(220,106113677910112),(223,88521223381088),(225,88521223315552),(226,141304358510688),(227,7121267469051036377190),(228,88520954880096),(229,106113677860960),(230,106114550341728),(231,140750441873565),(232,4056937535863762914958918949142660),(233,3579091739247999787025),(235,737844303674773939675023573027),(236,35667149065308140458106903),(237,7971279148033941493983188487290884),(240,55617339989819574940057736),(242,122606016749714),(243,423386749323616326),(245,2069038538899434169059723526389776),(255,1067479020399337619),(256,9076870068534930358374),(258,810732049928790068),(259,869294245227552870),(263,9445881521097921052768),(267,1004350551364132889),(268,1071982617677865062),(271,130307497607301),(274,37937178124293),(275,1044943977483362406),(279,2393542236975084184354286167466009),(283,140203101831270),(284,10846928735012546469922),(285,10847144907794660253730),(286,128106460422247),(288,92919941062758),(290,96218610196582),(291,100616656707686),(292,13423386765),(293,574473397164594660909236666464),(294,819750800968704162),(295,140199075274854),(296,1071984267951915110),(297,819752450236145767),(298,9445723876418326364256),(300,8449509604644857815080),(301,55617339782617703767531593),(302,9445881518898898387088),(311,53332018634788),(312,1148519072331612326),(313,869289846644121754),(318,9076870065234516426854),(321,21762362033678585266511876),(323,10779734354274032176319467837779868041422905065476),(327,77379369959587933332906080),(328,137454725513379),(329,128654404575399),(330,3726656682439263985724),(332,48382739734553),(333,9113520335361215348888),(334,118209782292633),(336,396363500479750149),(338,486444290798067748),(339,2150145890765781392725942449782788),(347,101167352062054),(353,131403519107230),(355,1062975417483559014),(359,119687235102965552768163846),(361,529870376669163829950157144080),(363,97318390276254),(366,125906229338152),(367,140203772854416),(368,8191327264458147291289),(370,1148524019999678617),(375,7121267468501817434214),(377,11879653534),(378,12953460894),(379,83571407069208),(386,163424709612943488351884935172),(389,18112881600836621668677578244063543300),(401,100067035111527),(402,1107986675685179542),(406,1785015469830959972325855796076548),(408,34088551759894),(412,4685909892270431715350),(413,4685932398172464201788),(414,58337459959403145318817877),(417,1783450743219552262),(418,30529029805961730265759748),(435,1783483732595408962),(436,1751925545827958790),(439,1392794),(440,1765436344710070278),(441,12148031572),(451,92369244815400),(453,15638012006),(458,7181475932),(461,8449473578054647521344),(462,4685909891720541560857),(463,128108474212454),(464,55531847458889),(472,16778674323),(475,720963),(477,108312768168068),(478,109412279795844),(479,1805968741356404742),(480,124805442584708),(482,2089338273013363050635665013391369),(483,7248289845),(486,16577388646),(489,262470492258837264976979705860),(490,11953940561512800755716),(491,11953940565911115702276),(493,454910296507981849),(495,982954919705794484847643869190),(496,1837526928123854914),(497,1769972933713297474),(498,125357748953220),(499,4501537032623471943730),(502,179226167279687),(503,179227241021511),(504,179227241136199),(505,118210990497894),(506,14362935495),(507,1049464070926041191),(508,128106594902118),(513,35667370430758769427734575),(518,1806001730732261442),(521,74357129229057803381031049),(522,1062949029674328227),(526,77379665139018312492826720),(528,70126110225834137408020616),(530,1751958535203815490),(531,1824016129241743426),(533,32040076413534074370097218),(534,4021867644610805334082),(536,262470491963644309505084358662),(537,436900846807654432),(538,112710814679172),(541,3800358068347996520473),(542,89070979194964),(543,120407396073604),(544,1148548758742868064),(546,15637749862),(548,8560118005450527997989),(549,1148538865957134493),(553,4095668131704727093314),(556,137453651574916),(559,14462819345579271913478),(560,3837377677626752401433),(562,16778715306),(563,1031448573240443021),(565,15772000358),(566,14610393299268996825094),(567,16617135009828138798816199331970859012),(568,2393487760056462351299445629517828),(569,29016581061176261829853190),(570,105563585749045),(571,1044961021390069893),(572,105564659490869),(576,18445188629502782599727253331441336326),(578,729663412841750553),(579,9445881521094766886998),(580,38083524784854321131028486),(582,14027432032),(583,91813382119477),(585,14027399264),(586,163424709428498568361369796612),(588,14026940512),(589,941364485729419361),(596,14647120165776485146642),(599,14610370803813130453052),(600,16577650790),(601,463925193149530172),(602,963859391236481110),(608,83567246286872),(615,257520848090868980952139612177),(616,1053962173263577112),(618,16845996116),(619,970583378695953333385852747782),(621,3579082729849251635217),(625,463922444504834121),(628,633902377584723815548248727590),(630,4685909891718998056985),(633,15906611327),(635,7121267467952061620326),(640,58337423097463289532391577),(643,119311441666144),(644,119311441272928),(646,119310501748832),(647,119311374549089),(648,17114783846),(650,119310434631777),(653,262473817026188621641226010630),(656,89070979194932),(659,31435318297265438485389329),(661,999920078253867165),(669,4460688068079215394915491723459994948917936146),(670,121510732996704),(671,121509793472608),(672,121510666272865),(673,14832336993),(674,14610370801064351383612),(675,34088551882790),(677,77077728732925247171076184),(680,4686004472810408919062),(682,50033685340228),(684,12913153249393756520478),(685,1004359347591618633),(686,7099155351487940967603626408411166),(687,122610245099616),(688,140202699612256),(689,140202699579488),(690,122609976205408),(691,140202699120736),(692,572010484829167638),(693,8707732494287625265309),(694,19344510362924130062434310),(695,15235047526),(696,1144036915529629793),(697,16040452198),(698,141304291393633),(699,92919202783284),(700,70126146975193350909665413),(706,122610379333728),(707,1148524020133863577),(708,1031442525658071142),(709,905329639316308121),(710,9445881498006969516134),(711,50583441154108),(712,50583374045252),(713,141574247927619703263784386341938000871428),(714,19345137646807024857645062),(715,8191345279406278180960),(716,9445732885817342558304),(717,9445732885816805687392),(718,9445732883617782431840),(719,9445723876418527690848),(723,9445602260535011967128),(726,14647192232167689969698),(727,8707894634869326946406),(730,109962437927015),(731,8781442908838841098342),(732,1126035161941237907),(737,15089873537195483340806),(742,1062946280693899397),(743,1423172670715256868),(744,314473947251642101741538902022),(747,9408902454660233035878),(751,1031433178601300070),(755,869295894763405408),(759,1785062510947989906970636508667913),(760,128106528039079),(761,633895425966095133300089233584),(762,33551602663466231138893870),(763,1153052360249286801),(764,77378373718302819108585624),(765,1062975419631042662),(766,1062975419899781222),(767,8449626709787021705349),(768,40878466949001495932560044426695204946),(769,140203102093414),(770,8781618563517892575334),(771,140754603163750),(774,14610114065644726198278),(775,495452590638030889),(778,129757741351014),(783,69218936178212807294337126),(784,1062977070777794662),(785,180759195041015678651917811721),(786,8781695138458540515430),(787,125905692598374),(788,125906229502054),(793,262470491963644302907209203716),(797,100066027601973),(801,95119098536038),(802,77380661366798127004450918),(803,9076798002144061104275),(813,1315885541293805072659735594036600373441273862),(818,16778698922),(823,1648378493627318318),(824,1648386740300103726),(825,1148518521904537744),(827,1482836),(828,94019519832167),(830,8449433037409784873062),(831,1044961020786016365),(832,2576168112700570624422408457125954),(833,7933005282983690838118),(838,1153061709118423142),(839,77380034168492423705805005),(840,2875719),(841,129757741613158),(843,9445881513400602271846),(851,140754603040870),(852,8560226105037402456160),(853,35737685082148),(854,59380406329385),(864,869294245227561123),(869,1144036911503073377),(871,9445804952204587901030),(873,5637677117),(879,3800452665933491224649),(880,163424407381515613989675089924),(882,77379369959587935748825184),(884,1148547663123554406),(887,1253460),(888,1783486482448433198),(909,2576158204948905274243567503949862),(914,69826371108926),(915,574464631271698236443916009613),(916,609136625364764877852272533606),(920,140754603065566),(921,62870636635070971071570060),(923,17249067104),(925,17248559200),(926,140202632290479),(927,119989614136325399231373318),(928,14351864145614343290884),(929,1067481769916973140),(930,14499438098204019703812),(931,14647012050793696116740),(932,1153061709118365792),(933,14794586003383372529668),(934,9445795925764081000544),(935,130306759041108),(936,140754603131115),(937,9224480022979698409575),(939,8449433037409784758374),(940,454916894383218748),(941,1416241615949024695872086655212401595296907270),(942,140193370185781),(943,1153027619291373664),(944,1053962173263970376),(945,1031430429687881812),(946,69824693149749),(947,1049448671051579432),(949,3252503),(951,99516675227801),(952,9224480023530461003879),(954,109961431023668),(955,3318049),(956,1026930677746671685),(958,3219749),(961,3252519),(963,3219755),(968,12215148598),(970,9076626847212990832787),(971,688180),(972,574464024742419781414476505113),(973,3187039),(975,3219773),(979,3350845),(982,38387896309796549945917471),(983,3837377684775725506565),(984,12214337590),(987,3252549),(990,3252551),(991,8560262138234951237728),(992,9445804952206936744094),(994,8523595838),(995,4353927054535982620710),(996,9445881513398253199462),(997,13422501913),(998,1004417622379003936),(999,9445795929614049452201),(1000,824258249222332518),(1001,11879686302),(1002,67076987985997),(1003,3285357),(1004,101167217844308),(1005,869295345007591577),(1006,990898032773275805),(1007,900808995714924616),(1008,70125667436400930001584260),(1011,94568872820868),(1012,6383343651911002882180),(1013,106114751766686),(1014,14698307716),(1015,120407396147332),(1016,1144003375592931454),(1019,1026909785281298532),(1021,69826907758642),(1022,89070912028804),(1023,106114550341789),(1024,963859390498111574),(1026,9445732883617581105248),(1028,89070240825428),(1030,106114751733918),(1032,923333042776555660),(1034,106114550341785),(1036,7416419875631530279070),(1038,108312969625746),(1039,9408668240540769443993),(1040,810737003167514676),(1041,58337460022481032725184665),(1042,140754603065527),(1043,4058752127205888016406),(1044,65289115531160426537730184),(1045,1071965574308085862),(1046,783714856452989024),(1047,106114751668377),(1049,864780198695960640),(1050,1153027619828277401),(1051,4353927053985891147849),(1052,1648386740300103743),(1053,106115154387046),(1056,140200082071718),(1057,4685932398172464185399),(1058,7416419876731041906841),(1066,729666712316706840),(1068,27808540860935700136501254),(1069,1148518521636069523),(1072,71939646448133430381445222),(1074,1153027619828375709),(1082,819744202422255670),(1084,1157531214354776149),(1085,128657491853468),(1088,3800484182882397790244),(1090,9445723868168767873120),(1094,3837377653436489867269),(1097,423386199433338905),(1100,436897547534540832),(1102,8032096675654088038385333802631174),(1105,4353895523839958990921),(1114,119860459053203),(1158,128657491853396),(1160,1062977070777671843),(1163,34088551882774),(1165,1026913084486623269),(1169,11409809565),(1171,1026915284315185189),(1173,11602029752402043787644045980056605914803732529156),(1183,819750800968704165),(1192,7084256873562899980341),(1208,436900846807425041),(1209,4685936913316762279977),(1210,3468384250457521315862),(1211,4058752127206357917737),(1213,900820541996081253),(1215,810740296265998376),(1216,869289847181017241),(1217,137451235696797),(1219,11274715176),(1221,9445602257235738886297),(1222,15089733908562725355524),(1228,4026982453),(1230,8707655931444088512657),(1233,110513066680473),(1235,2023578),(1236,1044961022799421613),(1238,463904850171019305),(1241,35667370430758769427669033),(1242,140750441783456),(1243,797228950245154852),(1244,1004372544080232558),(1245,12349513892),(1246,4685909894469522219040),(1253,833265447134036008),(1254,1049449226176331828),(1262,11879653440),(1263,8707655931444424056965),(1265,98967589756989),(1268,47834460618777),(1269,5839167556),(1270,7342335623273948921894),(1275,828762948092846230),(1276,101167352037526),(1277,869295345141883030),(1278,3691421732),(1279,1148553160883396786),(1283,9076626847213192241302),(1284,8560158544446727987336),(1285,17114218666),(1286,1112518865702125732),(1290,1148519072331612310),(1294,70126146975197199200444552),(1295,1031419433027993733),(1296,1031425481348817032),(1299,8560118009301034098824),(1301,572024229395619902),(1303,53332220223556),(1307,16778633379),(1308,106115221495968),(1309,999887088878067862),(1311,59380138180693),(1313,1026915276597567525),(1316,1044961020786090148),(1318,137451235827885),(1320,6174507059),(1322,67077457846357),(1324,69825297104947),(1332,531476438982516743),(1334,8523710524),(1335,6174728277),(1336,14647012061241271173124),(1338,59380540940324),(1344,4161200135),(1355,16778715290),(1356,3800358072196287201288),(1357,981870491076845714),(1359,100063477383175),(1361,7932928714643804045465),(1364,40134926082070),(1365,8707786537483153735837),(1374,396356902134743065),(1375,382846103252631577),(1378,454914145805574217),(1379,454916894853079113),(1380,3837377679278167588900),(1383,3579096243397449687062),(1384,4685909893919766388768),(1386,486445391383535689),(1387,414379550068875332),(1389,31435318297265438485454865),(1390,968375087236694163),(1394,125909249663177),(1395,50583374045209),(1396,67103352950386161659338793),(1397,531485236082286662),(1401,752158315597078536),(1404,414379549934452789),(1405,414379549934395428),(1407,55529028624425),(1411,53332220223570),(1414,8523710556),(1415,292185285143130405016711774231),(1416,101167217877155),(1417,8633995047142119637016),(1418,140204243271902),(1420,30240126844950),(1422,1144019866924589109),(1424,1053962173935091798),(1425,396347005456244744),(1427,396364599655604232),(1428,69826907979838),(1430,11073413173),(1433,46731391868936),(1434,4990007617582793217391283436707893),(1436,8523579452),(1438,15772082349),(1439,4353827965997123420182),(1440,553993337607725124),(1443,129208187396260),(1445,1107986675685253289),(1449,14832853170),(1450,292183169190877664491053064261),(1454,1062975419295539364),(1457,35666780062882019517325337),(1461,14698340509),(1466,463904850171043881),(1473,109961364119641),(1479,414377898519330841),(1480,85772108750980),(1486,140203706269911),(1490,117657945448533),(1492,963835197349601287),(1493,824253850907336857),(1501,140204578537635),(1502,8560320698774136848516),(1505,1004356049392304160),(1506,16778698906),(1507,55529364168745),(1508,128657491853484),(1509,999917878961684551),(1511,1053962173263904832),(1512,1053962173263806516),(1513,50583441154067),(1517,436897545118228497),(1518,2576128492272046993798200480104454),(1519,3837377679278167629860),(1521,463926291654434857),(1522,3763460089245669244944),(1523,14462634679850527547410),(1524,463926292661215268),(1525,1053962173263822902),(1528,963875879145414709),(1531,5905784839),(1534,53332421574741),(1536,98966449619076),(1537,8117288055794293727372),(1538,1053962173263708200),(1547,172883715516359266756832274683508545830942),(1551,58156300983702769641168045028365811742),(1554,48384216547405),(1556,490942942824538189),(1561,48380659310599),(1564,3837251552646923583513),(1567,468400752277372933),(1572,106115154485412),(1574,486445941139087401),(1576,100067638698036),(1580,51682885672982),(1582,1062975421308764229),(1583,1107991623487627430),(1584,1148524020133961894),(1588,3837377657284981891077),(1589,572010484829167686),(1592,247607957051727731906119254020),(1594,1031448570488430677),(1599,69219341839909105148010557),(1600,6571748327399539154355085660913689),(1601,50583441154115),(1604,15369412773),(1605,125906430894258),(1608,3579064697305511960584),(1610,292766963879583761),(1612,396343706921345032),(1613,752698978318211617057430175752),(1614,1819489437118480400),(1615,963869836932489302),(1617,3837377679278167367685),(1618,125906430894253),(1619,4026966035),(1622,2109588495269298967992738181750792),(1623,69825498619964),(1629,788225053888381068),(1630,382846103252623385),(1631,118210453495961),(1633,5922721126019523259307649279262724),(1634,499956736397221924),(1635,4501537032622934736915),(1636,15052993565896005427204),(1639,436899747295649815),(1640,48384216432659),(1641,8707732492637753811089),(1644,67076719550524),(1647,6510272597),(1651,32644834507276465109377092),(1653,100617461899288),(1655,572024230268117079),(1656,572024229194113079),(1657,69825297129527),(1658,3837386668332997222408),(1660,14499438109751106387972),(1662,1144013822027309182),(1667,38387305919409498479984711),(1669,101167217877161),(1670,55528894382085),(1671,8707854107422362206348),(1672,212947450041573385342862540804),(1673,2576168112700459921436119235354674),(1681,572022031244836955),(1684,10201342041),(1688,74356907868128918665347224),(1693,14647012065089696374790),(1695,9408663734191557648528),(1697,3984965149811873849380),(1701,815240603466145924),(1706,973056536625205464232729034756),(1707,35667112104275346490728470),(1712,7895778485578060464195),(1713,436900846605959193),(1721,436900846807162889),(1723,1153052362330144913),(1728,8560158544446459527332),(1730,91882088771732427979923472),(1731,3837377668281373466660),(1734,4353900032388126613551),(1738,207996898847158477818741964804),(1739,572022030372397118),(1740,7181475900),(1741,55528894308371),(1742,140200686059696),(1743,59379802636373),(1744,125906430894243),(1747,12148088985),(1748,1026919682362613907),(1749,1053967671761666148),(1752,328789163828871193),(1758,1153061709118619823),(1761,117659892129878),(1762,117269383594356077916061712),(1763,125356473352292),(1766,8449514110450958409861),(1767,572024229798092847),(1768,8449545644995675234437),(1769,1107986675685204131),(1770,70124486732196270763475077),(1775,140754603131118),(1777,69826908110942),(1778,864774695432921112),(1782,463926292795432998),(1783,3579091737048036671505),(1784,999917328065290387),(1785,12148113561),(1788,8707894651363544899717),(1790,454911946580967497),(1792,1112518865903722660),(1794,17114046611),(1798,9371846778646071795783),(1801,12147957844),(1804,6107603004),(1805,53332153114649),(1810,463901001746030614),(1811,8052344420216445943558727882973190),(1812,9076667379610442473622),(1813,119988322805682997972582406),(1814,4362510372),(1816,9408970003158629277846),(1817,55531847393340),(1818,55529699713065),(1819,9371972910221762240575),(1820,531485236149411907),(1822,137453651771549),(1823,14698299549),(1825,121508987576373),(1828,3579064689608527888401),(1829,572024230804963375),(1831,224854423347252),(1834,486445941139349577),(1835,59380406591561),(1839,1153052362061488304),(1844,31435650374687562276347921),(1845,531454995149824019),(1852,125355600715860),(1853,12148080680),(1854,121508920295477),(1859,55531176370249),(1872,12886155328),(1875,269896318663066720822047588356),(1882,59380608049219),(1883,468429893161033796),(1890,140200686059680),(1891,531481937547378695),(1893,125357748199527),(1894,1031449119707775108),(1895,454914145738465353),(1901,99517413433428),(1902,4353854989794112364566),(1903,14647012067838475444230),(1908,33551713352943919494979625),(1912,118209782390937),(1914,12147392536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c178873b074d 0x105e1688cf486cb 0xeb221cc54f12e1 0x110e39d83ad8396) (w 0x94412288150749 0x199c1ad82f1088a 0x153c21c84ce88f7 0x1e2c2008c9a899f)) (q (w 0x133c2b683690b02 0xcbc23d88690c3a 0xe3445184c70992 0x12fc1fa84ef025e) (w 0x153c725880707f6 0x28ac1c28cef0daa 0x774715837688f7 0x1c4c64d804f0e8e))) (q (q (w 0x19bc35a86370c7e 0x1fe42e88cef08f6 0xd0c21987a30f16 0x15b41df83690136) (w 0xcac1978847099e 0x18742a7810b021a 0x13ac403887302a6 0xdf44388383070a)) (q (w 0x99c0fd888283bb 0x12543c582d50032 0x21cc311880706d2 0x1c4c0fc83768867) (w 0x18dc3d087b907ae 0x843198747131a 0x74c2058267089e 0x94421984830872)))) (q (q (q (w 0x8a411586230cce 0x129c252833719de 0x132462c86b90d62 0xdf41c2838303ba) (w 0x54c30e854f0db6 0xfd4275880710e6 0x17d2010c4bf07f6 0x15ec0e9c40b089e)) (q (w 0xccc15d86230902 0x1bfc37e810f021a 0x28ac4ba872514b2 0x21cc30e81530042) (w 0x153c27586db100e 0xfbc3de86f08043 0x1c9435886fd098e 0x7762a784eb1456))) (q (q (w 0x74a133c0bb0af5 0x94430481dd1ae6 0x15ec114866707d2 0x1ac426385e50902) (w 0x43c52c83330576 0x358439286fd12ea 0x28ac37f8a81097e 0x74e2a786db09d6)) (q (w 0x188c02c80030475 0x1d543c2844f0816 0xda404d81eb0ba2 0x1204304857b03a6) (w 0xaec1f485e504a2 0x199c19984c70452 0x43435886ff0dfa 0x28ac3928a59021e))))) (q (q (q (q (w 0x1b6c5408d6112ea 0x13b42a784eb097e 0x16616e89e28007 0x43e35785e319dd) (w 0x131a0e9cb0f0e35 0x7762a786b5021e 0x13220e9c1d3066d 0x2282195c6b90656)) (q (w 0x18dc2e48019088a 0x8ec0ea86090cde 0xf5e04e85d483ab 0x15f42bd80bb0ad9) (w 0x99e133857c8867 0xec221cc21b0bfd 0x2d540f540df81be 0x7ae133849f096e))) (q (q (w 0x13ac0f3826717c9 0x14d41958c6b1a26 0x153c27586db093e 0x1bdc0018383070a) (w 0x99c329875a8763 0x234223dc395161a 0x10c2240c3fb0762 0x15b423f810b1dba)) (q (w 0x15f4133857b0c6e 0x153c27586db161a 0xc1c1838506fa 0x11fc29a88d088ff) (w 0x120446586f719de 0x378a240c8c71026 0x3b3a24ac54f0db6 0xe6c47f89050a6a)))) (q (q (q (w 0x19da1cdc00306fa 0xe6c4e58851073a 0xc1be88710052 0x217402b8b268737) (w 0x21a21cec4eb1136 0x14d40f540218042 0xd5c1aa839d09c6 0xe0c2a784eb0db6)) (q (w 0x22da0f5c39b0006 0x11fc29a84a79db6 0x29a425f8d61092a 0x1256275854f0db6) (w 0x1254010833d10f9 0x15ea010c39b03d6 0x13ac0f3859107fa 0x17842f281d283d7))) (q (q (w 0xe0c1c28be503ba 0x13340eec54f0656 0xcf62a7810b01fe 0xf8c31b83770e25) (w 0x17941f787bb0f3e 0x1ef41b3439b866e 0x1aec087863d07de 0x14dc298839b0986)) (q (w 0x841be81dd04ce 0x12fc6b086f70902 0x13ac6f180030656 0x21c2010c6db0a9e) (w 0x55417a40298052 0x42c0108338821f 0x12042758e1310ba 0x77401081e683bb)))))) (q (q (q (q (q (w 0xec2010c4eb0a9e 0x7762a7853503d6 0x1fe412b81d504a1 0x1ad41f485e50f0a) (w 0x133404d839d0452 0x3fc19e8b190992 0x199c0ee885d0216 0xe0c1c2854f1bc6)) (q (w 0x1b6c2758a9f0006 0xe010832905f6 0x1fec23f85350ddd 0xc19482fb153e) (w 0x8436d854f1bc6 0x3fc1d886ee81ff 0x254443840038006 0x124c24681aa81ff))) (q (q (w 0x27400c865f0d36 0x29c49f8e0083ab 0x21aa0eec09d04a2 0x199c39d800303aa) (w 0x11d442141d58006 0x75643981d510e2 0x7560ea8aff1105 0x178c26384e510f9)) (q (w 0x26b438e81d30d6a 0x1b6c0ea86130466 0x72c00341d385f6 0x1c841be886b10e2) (w 0x74c00186db0dee 0x260443541d390fa 0x11d44cc41d58396 0xc0e9886903aa)))) (q (q (q (w 0x1cec1d4887083a7 0xc1ab81cb071a 0x2320eac1d310da 0x2320f5c12f194a) (w 0xd6443489730c52 0x21c41be886b03d6 0x74c436812f03aa 0xeac0cc813483a7)) (q (w 0x42c438873b05d6 0x74c42384f10006 0x1443e41d590d6 0x7560e9884703aa) (w 0x167a07cc73b01f1 0x5340e743398926 0x2184491414d8e76 0x22dc17a869909c6))) (q (q (w 0x1c7c33389b50ebe 0x5342cc859f0a92 0x73c37b815b06b6 0x3e41af414d8e76) (w 0xca40e7814d067b 0xc39d815b0db6 0x212a0a6c4bf07ea 0x16642a48893136a)) (q (w 0x12fc0e783570a26 0xc39d867702b6 0x224c2a485988737 0x5361cd814c873b) (w 0x12fc289839d10ad 0x1c458439b9262 0x24c41cd80ef1196 0xc39d815b029a))))) (q (q (q (q (w 0xca419e81ce829b 0x1cec0a68493051e 0x29a147c00302b6 0x178c0aa838b134e) (w 0x1d7c35d82f50b42 0x1c8c38f832b0cce 0x1cec36d81e707d2 0x19dc24f86f70006)) (q (w 0x167c2a484df051e 0x56c0a684930b36 0x144a0a6c0030e76 0x79e2cd85990926) (w 0x3f62b7824101f9 0x90627a853510b1 0x6de0e481b7015d 0xa3e228844d0809))) (q (q (w 0x1944019873f095d 0x1c5430b85370e26 0xbbe17784f68067 0xd4c17885010749) (w 0xcf625a887e8657 0x27e21cdc62d11ad 0x9ae195835304d6 0xcaa1cec9fb1051)) (q (w 0x21c2cf43b18062 0xfbe2c387f0810f 0x254c4ad825b06c9 0xc4c08b8add142a) (w 0x110a1fec2ef06a6 0x254c2c3895b04b6 0xd4c40481e31546 0xcac136827705de)))) (q (q (q (w 0x9b449883fd0062 0xd4c1ce41e38656 0x78e31881e284db 0xd4c0ef8823144d) (w 0x39c43e42778656 0x9dc1d8839d9012 0x9a41d241e383c6 0xd4c12188150656)) (q (w 0x9de290886c84d3 0x9a42c5850f06c9 0x634406844286cb 0x20521d8c26906a6) (w 0x2f7c49943fd8596 0x15a4706440592be 0x7bc2c38405167e 0xa0430482ef0dae))) (q (q (w 0x9a41a9818d101a 0x13d41b2826d0202 0xcac10481e30762 0x63440682810c62) (w 0xfba140c26906a6 0xa0401888010ad2 0x9b408081170762 0x78e0f1832b06ca)) (q (w 0x9a40f1811f13f1 0x5141d241e386a6 0x78c13a835304d6 0x63417941458656) (w 0x1d61a9823f00ea 0x2ba0c6c0611261 0x9640c641e38486 0x3a40a288f904ae))))))) (q (q (q (q (q (q (w 0x1f7c1898d3f1276 0x636034806300ea 0x3752134c0ed10ed 0x8fc138426b80c6) (w 0x1f7c5d588b084db 0x634510426984d2 0x24ec04685bb0ece 0xd4c097825710b6)) (q (w 0x9a4458814511f2 0x2fc40308952831b 0x24044b18dc311a6 0x33c6e84269828a) (w 0x126406840cf9b9a 0xd4c188826c84e3 0x9a614e833d04d2 0x54603481c902a1))) (q (q (w 0x9da136c0ed10d5 0x27dc13b423f847e 0x1bb45a5427586a6 0xd4c097808d11b6) (w 0x1bb42b488da84ef 0x355c2ef428191a2 0x1b6425f83f51196 0x33c0f1827e853b)) (q (w 0x287403288210436 0xa74037862f0eae 0x40413484bf06a6 0x2ba067c11b022e) (w 0x1384067811b04ee 0x78e13a88d104d2 0x232c03680351031 0x1ec032860b0266)))) (q (q (q (w 0x46c40984bf06a6 0x23446d88d70db2 0x234413484e1019e 0x78c050812f04ea) (w 0x45c1a98dd31042 0x9d413481010502 0x1d42bc88208143 0x34fa067c35305e6)) (q (w 0xd4c1888209018e 0x16ec3ca88210736 0x8fc1a988db0dda 0x1bc28687be818f) (w 0x234412c806083c7 0x28412b839b03c6 0x12fc33e80650b76 0x33a063c0c704d2))) (q (q (w 0x31c08b811b0736 0x288413640c78b76 0x18e063806306a6 0x23446d80a10e6d) (w 0xb7a063c063025e 0x1b24396872f0ace 0x236c37680a11a7e 0x31c031812f011a)) (q (w 0x21c0b9859e819f 0x21e0e4806901a2 0x281c41082290f29 0xd4c0a1802b1bda) (w 0x232c043811b84d2 0x194068802f00da 0x12fc03d82f30932 0x236c376826911ae))))) (q (q (q (q (w 0x31c031812f011a 0x33c0e48069013e 0x1dc138402f8142 0xb5c0e481171042) (w 0x1a41a9809f03c2 0x126408d80d080db 0x12fc28688cb00f6 0x236c376826911ae)) (q (w 0x1a4031812f011a 0xbc16b80a10392 0x542031c0cf013e 0x33c017806300da) (w 0x9f2017c3530142 0xb9c422406387ea 0x1b631881e280d3 0x1ee328865302c5))) (q (q (w 0x12a2043c4970115 0x1802045c0d70216 0x27e24f84e10a9e 0x7e453801f10d5) (w 0x22e2050c3c30cfd 0x31e272884b0292 0x15b2067c05f06cd 0x2b4472582670f5a)) (q (w 0x22da06bc54d0dfe 0x181a08bc8a71c86 0x37cc06c411b8e6e 0x1cdc3a44143914e) (w 0x50e0a188b68293 0x2af207ec3f901f9 0x89475341518726 0x361c6a182fd05fe)))) (q (q (q (w 0xd4c15b41738636 0x78639b858c8393 0x91a0f1c7050235 0x22aa104c2290f8e) (w 0x38c43a440d581aa 0x1cdc45c811f0ac6 0x230426f84f509ca 0x203c1ba806110b2)) (q (w 0x22dc06a884b115a 0x121a08fc8ab0286 0x199c25988370e0a 0x221445888250046) (w 0x18443588c10dda 0x32445684790a6a 0x35442588ab0286 0x35608f852d116e))) (q (q (w 0x14d403087371181 0x35445b88ab08f2 0x21aa06ac143023e 0xbd41d5411f801e) (w 0x1cf40e6859a8287 0x1cec3a6421b8e72 0x8fe62480d4844b 0xe9c1d482bf0ffd)) (q (w 0x1ffc16280aa84b3 0x2ae232830f0746 0x96405582f50749 0x2ae06a84651306) (w 0x21aa0dcc1b905e9 0x32c1d340ab8156 0x6f409a884a8197 0x354080819910d6)))))) (q (q (q (q (q (w 0x249c63a873a84b3 0x22dc06a86c504c2 0x1a542fd426d84ae 0x186430988b1117a) (w 0x9b6166826d0c3a 0x203407d802b1805 0xa4a138c3a5028a 0x9b444442758c96)) (q (w 0xe9408b822904e2 0x229c1a080cb04b2 0x1b2435e833f01aa 0x8fe435823f0156) (w 0xd0413a80e306dd 0xc4c05586bd067e 0x13d406340ab847e 0x22dc06a84df09fa))) (q (q (w 0xea40dc83a6818f 0x8fe06a81b98e76 0x7bc45b826f114d 0x96611f80c70156) (w 0x2040b780310fcd 0x5be06380ab0de6 0x2304065c7390195 0x22dc06a8c590a9e)) (q (w 0x4040b788b9047e 0x2302136c0d518be 0x127c36c86ed0aa2 0x9b412c4271916e) (w 0x5bc45c823f04e2 0x9bc11f416f8202 0x31c05581ef116e 0x5bc4fc81df003e)))) (q (q (q (w 0x30e200fc0c70156 0xbd43af40ab8c3a 0x260c6cf816f8a6a 0x22dc06380d510d6) (w 0x21ac4c1816e83bf 0x50a0b7c8b701aa 0x1d043d98c810332 0x12f40fb81f108a2)) (q (w 0x77c0b78b8f17a6 0x2224456880f1306 0x31c43585bb069e 0xd2445383511096) (w 0x5be06a801f116e 0x2e3c57c81ef18fd 0x7bc62e84ba83bf 0x1c3c18e83210d72))) (q (q (w 0x5d20efc64f03be 0x45c0f78467021e 0x7c06a834910d6 0x36c457288b0821f) (w 0x56c3af82cd021e 0x1c1c5e481df14aa 0x2dac0b786c50dea 0x212c1a7888910d6)) (q (w 0x3541a488a706a2 0x43e45b80c7003e 0x22f4521861908c1 0x212c1a78889021e) (w 0x3541a488a706a2 0x331a087c8b7003e 0xc7c0f88e2b0b5a 0x21e408741178192))))) (q (q (q (q (w 0x5be45b80c701aa 0x77e69d870f1c4d 0x17741a184030031 0x23041e187ad0e42) (w 0x1ce45ed8a2f0a6a 0x1be431c86370e76 0x77c327810f0192 0x229c1a8884b02de)) (q (w 0x3541a788890692 0x22b445b80c7003e 0x14e4614423f901e 0x8fc30485dc84b3) (w 0x28bc0f789270786 0x9641b3873b04de 0x440b7864f03be 0x2224453884b021e))) (q (q (w 0x7c1a7834906a2 0x203c06a88b7018e 0x26cc444401f915a 0x1774304862d0032) (w 0x22a436d89fd03de 0x18dc31c864f003e 0x2f22063c651117a 0x126406ac48d04ba)) (q (w 0x1bac2b1821b0e7a 0x2643098888821f 0x22f430485dd0c42 0x26604c8b5c82df) (w 0x26444489b30d25 0x1b6c06388a702de 0x18e400f88a90c9e 0x26632888bd0c6e)))) (q (q (q (w 0x1c7c39083850ab1 0x4bc08f80d8818f 0x10743bc411f9182 0x22b440784bd0cb6) (w 0x16ec00f88a90db6 0x36439d88b90c32 0x141c2cf416f825e 0x56c0cb87790926)) (q (w 0x1cec0b7852d10d6 0x328c2dd812f01b2 0x11c20b7c8b90c32 0x4f45ed830108be) (w 0x4f630c8ca30db6 0x3a1c085817d0341 0x1b6c216813d02de 0x9641b387bd07c6))) (q (q (w 0x22b400f88a9023e 0x17142e7413d901e 0x1e940028a2f19b2 0x22a408f86f7084e) (w 0x964456842d003e 0x21ac0ad83ae823f 0x22c41ed88a706aa 0x277408f873b044a)) (q (w 0x22b409e8889085a 0x4bc06c80050c9e 0x12345e4411f84b2 0x21ac0ad852b0b36) (w 0x152424e852d0e76 0x1c7c25d84bd145e 0x36400f88a90db6 0x14b4087413d825e)))))))) (q (q (q (q (q (q (q (w 0x1ce44f484bd1172 0x2304517812f01b2 0x18dc04c83c3027a 0x47a04cc6350df2) (w 0xeb204cc0990022 0x222445589dd06b6 0x22a417d8aff029e 0x12ea087c737003e)) (q (w 0x1ae4180830307be 0x4f66f988a6823f 0x10b404c884b021e 0x22b4460801104b2) (w 0x22240528604821f 0x22a4114822b046a 0x22c43a38113003e 0x1ae425188b90ed6))) (q (q (w 0xd9c21683c907a2 0x9645178b0714de 0x1b6c456880f0022 0x230404c801f1152) (w 0x110a087c10f0a6a 0xd6c4ee8779145e 0x16ec04688ab1096 0x444568259085a)) (q (w 0x44a0bec10f0132 0xc58382290946 0x27740be82250b16 0x47c3b5884b0c9e) (w 0x234455880f06ce 0x22b412c842d0b76 0x7c45486db0022 0x45208fc10f0132)))) (q (q (q (w 0x203c29a8b070946 0x18646518011115a 0x5f600f88a90db6 0x1a0453783ed17c5) (w 0x16742cf85490a5a 0x1b6c1fd84930a1a 0x164a0cbc3670f7a 0x22c43bc8dfd0946)) (q (w 0x5f439d81cb032e 0x47c44486191946 0x10b42dd808d1156 0x43c37b801104b2) (w 0x7c45488ad101e 0x331a087c0991096 0xf0c2e9411f8606 0x2b6a0cbc4bb02fb))) (q (q (w 0x16741df83e908fa 0x142425887e509a6 0x127424f88b9018e 0x26cc04e8019032e) (w 0x1c7c2a4880f0c3a 0x72c39d83850706 0x1b6c390837d1156 0x16720cbc01f1152)) (q (w 0x65c45884930a1a 0xdf4455873b0396 0x1b6c38f87210a92 0x212c327801f1152) (w 0x18e437c842f0132 0x43c32888bd0c6e 0x1b6c30989b2832f 0x1a6c16080d48343))))) (q (q (q (q (w 0x64288869d1aee 0x35639b80a5046e 0x193c06a81971181 0x68432888bd0c6a) (w 0x43c31c86371112 0x28ba06ac01f1152 0x27400c80d502fa 0x7c45488890342)) (q (w 0x22f431b86390c9e 0x1f9a06ac10f0ca2 0x18b448880f101d2 0x21ac0de8a3882fb) (w 0xbec0a788ab06b6 0x22a406a817d114e 0x264425864f003e 0x2660878651117a))) (q (q (w 0x22c45de81ef0155 0x27410086250452 0x199c33480190962 0x3cc206879b018e) (w 0xddc45e87a30f3a 0x53418c88b902de 0x23041af86f714da 0x1439d800f039e)) (q (w 0x44456884b01b2 0x21ac29a85390a5a 0x22a444486db1b3e 0x3bc063c099003e) (w 0x157c5e440d590d6 0x14242cf8599091a 0x3c460814d1172 0x35445384790e76)))) (q (q (q (w 0x14b431a86f90e26 0x14d443580c7037e 0x26400f88a91b3e 0x43e166826481ab) (w 0x117c1ea875f00aa 0x8cc3098b7519a2 0x45c0fb8e2b0e76 0xbec57f89fd08f2)) (q (w 0xf8c4358535101e 0x4406a83670f6e 0x1bdc6cf8539115a 0x7c454888914da) (w 0x3bc45340d58132 0x35643580c701aa 0x4f44cc800f08f1 0x21ac06380d51182))) (q (q (w 0x21aa063c01f1152 0x367c2968599037e 0x158c00980d90a12 0x4f2009c7370132) (w 0x22143bc80591332 0x367c29689eb10d6 0x7c45488ab01b2 0x1cdc06382570132)) (q (w 0x262a06ac0131172 0x31c06a82f10e6e 0x14b410b81e6822f 0x22a408b884b14de) (w 0x4c45c8737003e 0x212c2a48b62822f 0x45c0e681cb0e7a 0x4c45c849f01aa)))))) (q (q (q (q (q (w 0x4e00f88a90db6 0x31c07c815b10d5 0x18402c808c803f 0x7c45580d9000a) (w 0x31c12b80131182 0x164a009c099147e 0x171c3d7870b023e 0x164a00fc5390b46)) (q (w 0x1ad425180599d6e 0x1be437d83668133 0x22dc27c8012818f 0x36639d88aa81ab) (w 0xe54388865307c1 0x146c026840681f3 0xccc1f883010e8e 0xaec33687bd1cd6))) (q (q (w 0xe0c2a6872106ce 0x185c36d800317ba 0x64c365404d89fe 0x4f60b88884822f) (w 0x4c27e80ef1095 0x2320a6c8a7116e 0x154c0c4416f800a 0x75a0bec10702fe)) (q (w 0xd0c3c3874500be 0x2c642a3818306e2 0x48c45b419785f6 0x48e1c689e310d6) (w 0x5220ebc4f50025 0x4c45b41df8e0a 0x86e0eb88b6842f 0x85c27281491171)))) (q (q (q (w 0x52610d88b70e0a 0x23040918061116d 0xf9c1b341238292 0xc6c59c873f0b7e) (w 0x1bdc53686510ca6 0x2774318869c8293 0xcdc01b8286842f 0x1d1467c82bd03e6)) (q (w 0x39ac1f687bb03b6 0x1b6c119860f17c6 0xe140be41db8c32 0x48c06c417d833a) (w 0x4f40a640d98436 0x75c00984fd1096 0x36445b886b0246 0x1c1c18a82908027))) (q (q (w 0x4c06a88b081b3 0x230c01088d28027 0x254c00188e88043 0x48e0d9882c81ab) (w 0x7bc6cf80a1145d 0x28627a853504de 0x100a09ec2b90471 0x1284319414d857a)) (q (w 0x12da0cec4b70946 0x69c1b841d78a5e 0x1534691419f833e 0x12940848430834f) (w 0x4261f586df099a 0x1d6a039c41900e5 0x4a10dc2671c96 0x14426422585d6))))) (q (q (q (q (w 0x12da11cc8d10457 0x13ec1e48ca30132 0x13ec09b40998c36 0x37e4009423f80ae) (w 0x9b6524801284bb 0x3e42a68e4b08f5 0xdc2138c6d50a6a 0x232a13ace4b04ce)) (q (w 0x167213bc8d70c2e 0x1cdc397427f836e 0x8e628682388503 0x150205dc0bb0a4d) (w 0x2ba148c435087e 0x85400942939476 0x217c0028952853b 0xae64d48012856f))) (q (q (w 0xef215fc00510c5 0xb0600b800d002a 0xf5a106c20d0025 0x24440748621103a) (w 0xb5e24986e4858b 0xb7e08584e7026d 0xd5c16286870751 0x181a177c573102a)) (q (w 0xbec35543118e72 0x5fc0bc81888627 0x5e62a98385199e 0x1f74327856b028d) (w 0x66a0bfc17114aa 0x6da0c4c62f042a 0x124c13f42159b7a 0xcae36b8aea84ff)))) (q (q (q (w 0x213219ec65f0025 0xdfc19d43539332 0x1f5219dc6f71b9e 0x21721b2c3cf1682) (w 0x158c346437f89f2 0x17dc009439b8e6e 0x6432e868e8747 0x2bc03b8a1e875b)) (q (w 0x1c141b6815d0fde 0x124c1c586a880ef 0xebe17b885082bb 0x25c1bfc37f10ad) (w 0x2e9442e40978e76 0x1bdc4dc8ae88763 0xec404b8867079f 0x25e69484df0db6))) (q (q (w 0x68435a8b0710b9 0x1ad425c43b1812e 0xf5e39d83aa87ab 0x4343198c3f059a) (w 0x211c3dd815b07da 0xf54299853907c6 0xcdc401885307f6 0x2a621eac6db0d6e)) (q (w 0x425d83ff0406 0x10943b4877b0226 0x8cc299853907c6 0xf7e25c83eb0db6) (w 0x214c1ef83d510ad 0x16a42d586b50632 0x217430986b70466 0x25c0d085ed0762))))))) (q (q (q (q (q (q (w 0x8cc30986db0c1e 0xec66528012812f 0x25c1b0860f10c6 0x4a04bc2570652) (w 0x37941ba817f82fe 0x213442e8cd9108e 0xf5604b81a10d5e 0x4c423873b10c9)) (q (w 0xca412b835f1bca 0xf5404b8353109a 0xd4e166843a812f 0xf5621d8c3f1a21) (w 0x68430784b312ad 0xf7e30986db1c72 0x220a1f7c7ef02c1 0xb3439d83ab02b6))) (q (q (w 0x209c08585ed07aa 0x24840d085ab107a 0x1b6c30982331cd6 0x2af41f643ff920a) (w 0x100e281889d0f7a 0x4c404d87931935 0xacc1ff84030346 0x42c08383d5071e)) (q (w 0x209c2f685ab0b52 0x20f473581a112ee 0x184c36d860f1242 0x4c604b83df0466) (w 0xf7e3e18bdb0199 0x2af21ffc09b1939 0x5441ff44038172 0xacc083803b0806)))) (q (q (q (w 0x3340258c9882a3 0xfb43dd87c30e8a 0xf54159810702a2 0x54630982330076) (w 0x1f2c249862b0845 0x6c058807109be 0x1eec3e18745019a 0xacc0a8850507da)) (q (w 0x41c2d583e907aa 0x6842f689770076 0x1b6c73588271c72 0x4c4119861304ae) (w 0x42c413401b812e 0x25da083c2330c26 0x39ac0d085ab02a2 0x41c00d85030bda))) (q (q (w 0x209c04b86db1c72 0x255a00dc2330c26 0x183c0d086b5160e 0x41e1dd85da812f) (w 0x378c2a482890525 0x334c2a580270263 0x40400d86db037a 0xaa43098233104e)) (q (w 0x54604b865f05d6 0xa2440a800710f9 0xa417582a902a2 0x54604b865f0036) (w 0x3a40788b11020d 0x197c436810786ae 0x6842d080970026 0x4c446d42938036))))) (q (q (q (q (w 0xa4c0de8cd30a96 0x1b6c17582a9020e 0x8cc41381010036 0x197c30981a10b42) (w 0x54401480970026 0xacc1ff40978026 0x25a083c261006e 0x60c01d810703de)) (q (w 0x184c4bb8233104e 0x41e024810e812f 0xfb2087c55d0b01 0x2dc02a810f0d22) (w 0x10046614055882e 0x43c08983ed0002 0x1f943b6877f0f86 0x1541df809b019a))) (q (q (w 0x1df410140018466 0xe4c0cf8261187e 0xde41be82330002 0x44e1c8831c8003) (w 0x10044cc838f04c9 0x1f943e1810f07da 0x44c02a83bf019a 0x60c01d82330c26)) (q (w 0x4bc000837906fa 0x1b6c2f6860f0036 0x8cc41381830076 0x25c0d085ab0d6e) (w 0xd0a000c61312ee 0x30fc13287471ae6 0xe4c1b48dc480ab 0x434262805505a2)))) (q (q (q (w 0x25c1bc800102a6 0x25dc01d81830b56 0x209c71c81a10bda 0x611986130db6) (w 0xed4298853707c5 0x254a02ac3ed0f76 0x1542bf854915d2 0x13d426f81a10b52)) (q (w 0x170c00084ff09d6 0x3343098417016e 0x1f0c1bd803f06f2 0x427f84eb07da) (w 0x8cc30986db0bda 0x25da02ac61312ee 0x13d44a940978c26 0xc7205bc00109d6))) (q (q (w 0x13d4468895b0eba 0x2ba42a4871f0d6e 0x1b6c00084df016e 0x6c3b181a10d5e) (w 0x427a805511fe 0x427a860f12ae 0x1561f585ec8003 0x23e205bc8d31196)) (q (w 0x3360b88871110a 0x4361dc83750965 0x43406681cb1369 0x8cc02a80010036) (w 0x4c36d86130342 0x108c08386a4821f 0x24c428684930c56 0x6c009865f021e)))))) (q (q (q (q (q (w 0x184c11980550002 0x4344ad41078db6 0x1abc262871f1212 0x1cdc71281a10bda) (w 0x8cc30986db0e76 0x43c4ab410d8002 0x6842d1810d020e 0x124c31586a4820f)) (q (w 0x72c39d89b4821b 0x6c4cc83751202 0x19408380130002 0x41ab81b8820f) (w 0x1f4c009410f8036 0x184c27485670227 0x197c20a8c9e8263 0xdf44b181310026))) (q (q (w 0x44bb810f1202 0x4c630982330036 0x1cdc480837d12c5 0x184c4bb81310e76) (w 0x179c00941318002 0x4c4307895e82a3 0x235a098c10711a6 0x54e083810f0c1e)) (q (w 0x14b41e1859111a1 0x143424982d70836 0x1cec08780b7139a 0x184c36d81530b76) (w 0x194000801b0466 0x12ca05bc131020e 0x231c46881a1040a 0x2dc083801b118a)))) (q (q (q (w 0xf0c4f58676821f 0x4249862b0836 0x54e087813100ca 0x2f1407780e903c9) (w 0x24ec39b87050182 0x6c47c809706fa 0x184c11980550002 0x14340a940c18db6)) (q (w 0x400d810f0182 0x5aa060c0b70262 0x6dc13f859f0ace 0x4c5e2836b0512) (w 0x38dc39b83090e0a 0x24dc482850d0926 0x30404b860f11ae 0x41c0988055016e))) (q (q (w 0x8cc30986db0652 0x50a02ac0010036 0xdd448481cb0e76 0x158c2b289990e3e) (w 0x68457486af0a92 0x402a85090db6 0x77c46d40b78036 0x402a809706fa)) (q (w 0x439d40c1816e 0x142436d83ce820f 0x43e00d800100aa 0x1c04381845717a1) (w 0x158c3a485990b3a 0x154284810f11b6 0x6c00081cb016e 0x2dc06088c5020e))))) (q (q (q (q (w 0x3062848ae8816f 0x154284856315d1 0x152083c01b0002 0x15600d80010182) (w 0x255c1be876311fd 0x47400940c192b6 0x1c7c08380b7110e 0x1b6c2a481a10d5e)) (q (w 0xd5c6d08cfc821f 0x25b4060810f1212 0x1b6c0d086af0e3e 0x183c04b80b70036) (w 0x6e02a8549020e 0x1d7c423810b10fd 0x1cc42b185670fd6 0x25c46564055838a))) (q (q (w 0xee42f5409780a2 0x2e413240b7876a 0x2ce2b680b30183 0x50a083c2e50025) (w 0x2c72087c73b0aca 0xaf42a3411d804e 0xa2400941318576 0x5ae0bd801282a7)) (q (w 0x1720bdc4550c41 0x9bc29a8b33003a 0x17620a8012803b 0x1e620cfc4f90529) (w 0x7a090c12107d2 0xb520d0c0990792 0x17a401b8261198a 0xf8c319878d045a)))) (q (q (q (w 0x762101c6d70c26 0x26b40c881011796 0x816174801283b3 0x4a108c2110025) (w 0x884009422d85ce 0x87610e80128443 0x4a105c20b0025 0x198400942138426)) (q (w 0x9fe32c801284df 0x4a144c2af0025 0x198c00942938552 0x1f603e8012852b) (w 0x4a041c0830025 0xab400942a98556 0xab617180128557 0x4a145c28b0025))) (q (q (w 0xa34009407f80fe 0xabe16c8012851b 0x4a159c2db0025 0xa5c00942bb85da) (w 0xa8e1518012852f 0x4a14fc29f0025 0x2824009407980f2 0xb5e526801285a3)) (q (w 0x4a16ccaab0025 0x51c00942db967a 0xb8e3ed8012828f 0x4a172c99d0025) (w 0x22d400942e78fd2 0xbae685801285d3 0x4a176c9b50025 0x11dc0094369946e))))))))) (q (q (q (q (q (q (q (q (w 0xdee2e6801286f3 0x4a005c00b0025 0x189c009438f9022 0xe4e4ef80128723) (w 0x4a1daccbb0025 0x9cc00941ff83fe 0xefe367801284e7 0x4a1e7c6290025)) (q (w 0x11ac0094007800e 0x100e37480128803 0x4a202c56b0025 0x16bc00944158c86) (w 0x10663ee8012882f 0x4a20ec6730025 0x110400944238f92 0x109e3e88012884b))) (q (q (w 0x4a0f5c1eb0025 0x1f3c00940ad815a 0x10d63a78012885f 0x4a220c7c10025) (w 0x9ac009406980d2 0x6260c4801284d7 0x4a03bc0770025 0x4a4438401380aa)) (q (w 0x4a615f890480ab 0x3415fc48510a9 0xf44564444d802a 0x4a6094895688a3) (w 0x11564748005109d 0x13e42c9445791ba 0x109a233c6190792 0x554173446b8c16)))) (q (q (q (w 0xb94702839306d6 0x5c22642e586da 0x20e409e85e885cf 0x363405c8d84827b) (w 0x1e0409e83970732 0x29c43a2878f0fea 0x182c0648ec705fe 0x7e40fa81fd0b46)) (q (w 0xdb409587528173 0x14498412b861e 0x20d41d4413d90ae 0x151471980c685ff) (w 0x38fc173439382da 0x329c1c9439785b6 0x3d601580f48727 0x18640ed82331119))) (q (q (w 0x14013890883b7 0x18ac24d402792b6 0x1a74144845b0186 0xcf439c82250d42) (w 0xd844dd40c39912 0x322400086670186 0xca412b812f079e 0xdd476f82ce8187)) (q (w 0x245428181a51866 0x30c014800511a2 0x642eb42cf804e 0x73e0e7887686c3) (w 0x7bc1e18a0d1bbd 0x73c02b80ab0816 0x1a8434e847d0c56 0x430982330cce))))) (q (q (q (q (w 0xb3c39c822506c2 0x4bc19e80c306be 0x140c1948257004e 0x95c09785f88187) (w 0x35543c641cf8652 0xe402582d5050e 0x3314131803704c2 0x184c11986db016e)) (q (w 0x6440c383c4850f 0x31c41ea810b0992 0x39ac05b804b04be 0x1adc2f583010d72) (w 0x42c724404b8466 0xad41ef83ff07da 0x17ac0258c9104ca 0x25a025c2330d6e))) (q (q (w 0x1cc424481990a92 0xcdc0c182bd0756 0x8cc1c6804b135a 0x2f8c41e404b8cce) (w 0xc640254097807e 0x8940138739039e 0x1b6c04b86130002 0x2c424d404b8a06)) (q (w 0xad41ff86a31cbe 0x15c21d83f71922 0x199c119825707f6 0x2c402582868163) (w 0xe342818001012e 0x12e11280270e72 0x104400680150fc1 0x1d443818bbb081e)))) (q (q (q (w 0xc442c686451cbe 0x144405287390716 0x2942888dde812f 0x9c39c804b0163) (w 0x2c4443404b8186 0x21fc43e806109c6 0x1434284854910ee 0x2c624682550b36)) (q (w 0x365c2a68e4b0b29 0xb8c18781c6816f 0x9bc58982728187 0x1c0de840504fe) (w 0xb41494187844a 0x21f452a864f0552 0xda421f811d0dee 0x1494384815f0e7a))) (q (q (w 0x54c1b781cb044a 0x17c434f402d902a 0x142c020857307fa 0xc43f864709ba) (w 0x1af422d8e290f62 0xe3c137811d022e 0xba40728a0b06d6 0xb40b0831701c6)) (q (w 0x20540da815306de 0xb6112838d0396 0xb4072c00710f9 0x45e3568868805b) (w 0x3940cc801d10f9 0x476016884704ae 0x4740e680f50769 0x39401683190426)))))) (q (q (q (q (q (w 0x193c08b40098012 0x1162072c33d1106 0xda407280090fde 0x9fc137887b0e12) (w 0x58c5c7892a8013 0x140c3d683e304ea 0x3961b38a710192 0x1fe40cb82350cdd)) (q (w 0x99c04d87450b2a 0x15340d382bd04ea 0x140c3d680e51b2e 0xac41ff409b8192) (w 0x39624180ab1b62 0x11941a886791081 0x211c31d80f58e0a 0x1d240954117910e))) (q (q (w 0x23c43781c50dda 0x1c1408b812f1332 0x7940a04117910e 0x3d43a9812b024a) (w 0x3d63828a970dda 0x211c00984fd17b5 0x4c40c18489005a 0x6c7128b750cce)) (q (w 0x221c08b80f510de 0x3d6434838d100e 0x6e208bc02d1331 0x45c423835f1ac6) (w 0x2dd438e80070332 0x21a418c886f0036 0x36a40b0411781ea 0x9bc572818b0526)))) (q (q (q (w 0x1c2433c887b06de 0xc3c3a983470d8a 0x386c0e6411d85b6 0x1af437982d710fe) (w 0x2af40808877023a 0x8940038199026a 0x13f408b88690632 0x14d427a89bc823b)) (q (w 0xb8c0e5887f0332 0x45c08e8847197e 0xb465740f581ea 0x45c6ce8886822f) (w 0x3d415681cb06b6 0x7bc0048292822f 0x27ec437899913fa 0x4d408082ad02a6))) (q (q (w 0x45c423819909fa 0x732004c0f502d6 0x45c4238009003a 0x3d412b816b0332) (w 0x3d62b0887a8013 0x158c0098c5910fd 0x21bc39e867b0a92 0x6e41d58349039a)) (q (w 0x244368107044a 0x12c4234013838a 0xd241ab886910de 0x4c004886d06aa) (w 0x12c0094117910e 0x1cc26c404b910e 0x9ec06d823d017e 0xdec19187fd04f2))))) (q (q (q (q (w 0x193c37582930512 0x12e46cf887f093a 0xab410886c115ce 0x13d429a800910da) (w 0x4c194812f022e 0x4e0258869110e 0xc1c50a80cb18c1 0x21b4009811710de)) (q (w 0x3672009c8870012 0x45c4438ec5105e 0x1dba009c013108e 0x1743fe404b9b42) (w 0x21b4078822501d2 0xc9a039c64f0012 0xa2401580f7061a 0x80a05fc22510da))) (q (q (w 0x114443480f701a6 0x2fc0f78211043a 0xe3443988070022 0x182c2d1800910da) (w 0x1944329884709fa 0x1ff2039c0730c9e 0x322418682890056 0x220c6d082251916)) (q (w 0x193c004886d00e6 0x1bdc52a81b88057 0xf82015c02b0026 0x14cc1bb80738f4e) (w 0x1bdc58687130a72 0x21cc12c840c817f 0x19541e481da8197 0x1f5c06584290aaa)))) (q (q (q (w 0x13f40ea83770f46 0x201c00d8669017e 0xd5c423835510d2 0xac436834910de) (w 0x21cc1c680090026 0x114c0d081da8197 0x2fc06587151c32 0x6c0ea84fd0cd2)) (q (w 0x21a443788470c26 0xac1aa834906ae 0x2443680130dee 0x1b5c4398807071a) (w 0x7c77486708013 0x14cc31b83e30fe6 0x184c00d84530a72 0x4e29980610dae))) (q (q (w 0x3a43fe822d00b9 0x2664436801f81e2 0x21cc403801310d2 0x244388005108e) (w 0x207c1f740138c9e 0x2f14074836901e2 0xae382886d069a 0x85439780b101e9)) (q (w 0x1442387370ea2 0x1bb438285350a5a 0x244388061110e 0x4e2c7801310de) (w 0x7a058c9a310d1 0x4408a401f8c9e 0x1b5c2d187af023e 0x46309870f0e1a))))))) (q (q (q (q (q (q (w 0x3c40748ecd18fd 0xac43740bf9912 0x220c0b78011110e 0x21a44398807017e) (w 0x4c1ba886d003e 0x244388005108e 0x5bc0ef88868023 0x94c0f640138b76)) (q (w 0x1ff42d9828b00ba 0xec4078834d01d2 0x7c00988831912 0x211c1ba886d0612) (w 0x193c0048871000a 0x44272887f09ea 0x158c38282808027 0x18444386eb09ea))) (q (q (w 0x44272887f0026 0x221a008c00910e2 0x1b5c0ec837d173a 0x4e00d86670c26) (w 0x15242b18cf3110d 0x7c00980b0803f 0x14244368ef110de 0x244388005108e)) (q (w 0x7c00982dc8163 0x220c00288470a12 0x21c4008887715aa 0x33ac43740138012) (w 0x1442380b10026 0x4e436800910e2 0xd340f5802b110d 0x244388005108e)))) (q (q (q (w 0xda43fe401f90da 0x1c1443680f101d2 0x7c43781d3110e 0x14423801310fe) (w 0x440a5800910e2 0x244388011078e 0x7c417e831a8013 0x4e116874c8023)) (q (w 0x12c444381d510fd 0x1c3c57d401f8a22 0xae27e8321189a 0xc84058c02d08e9) (w 0x220c48d802b108e 0x72c17140bf84ae 0x221c39b80228197 0x3364065887100c2))) (q (q (w 0x21bc1e686b30162 0x1882011c00905f6 0x13f425d83c3067a 0x6435c8023108e) (w 0x51a011c31f0012 0xd844438caf0396 0xcf4004838d044a 0x46c44340cb8162)) (q (w 0x32c43880610482 0x2443988070162 0x7bc19e85d481d3 0x2fc04e80190046) (w 0x57417640238012 0x1443880a10e76 0x1a5a050c8770012 0x336444384930e6e))))) (q (q (q (q (w 0x3a443886f500c2 0x211c058833d0196 0x187444188770142 0x2401186090c32) (w 0x28600483ce8047 0x159c137848d0881 0x1a9c398870310f6 0x2fe39b80a50c0e)) (q (w 0x4b42b083a310f5 0x29428887370d1a 0x27fa065c7050802 0x221c18480a50a22) (w 0x21c4050800902de 0xf92074c02310da 0x11a4144838b006a 0xaec248807d0d3e))) (q (q (w 0x54c057407d84de 0x2c541b6836b0326 0x150c074887b00fa 0x100438283090196) (w 0x5bc4438511014a 0x21b400488710142 0x26443b407d8046 0x201c0838097108e)) (q (w 0x14d412b800910e6 0xf245174097844a 0x1eb472782708133 0x221c37b86d51672) (w 0xe344398807012e 0x1f41d0853509ea 0x211a04bc02310da 0xeac1ab8199157e)))) (q (q (q (w 0xeaa050c73b0372 0x24050887702ba 0x21b404b82250e76 0x21ea04bc07d0046) (w 0x28630386a70e06 0x26ec02582231721 0xf3418383490682 0x2ac423404b8012)) (q (w 0x1854162887703de 0x1c1c43d865d0bfa 0x16c1b7836b0a52 0xc2400c82570452) (w 0x2ac197823e8197 0xbbc0f78721108e 0x80443b81810cce 0x75443f80cb0b12))) (q (q (w 0x1b54025886f003e 0x2400c809d0dee 0x1ce41d680a0803f 0x27400f8887014a) (w 0x2403e80971106 0x16da00fc02310da 0x5ac0e6857302a6 0x240dc835510da)) (q (w 0x8e00f886905e2 0x7600e8199028d 0x7c434835505d5 0xe34011801d10da) (w 0x8e00f886905e2 0x21a4657802d0aed 0x110c0118847003e 0xbc4011884706b6)))))) (q (q (q (q (q (w 0x377a011c01f10d2 0x1444052802d8e72 0x8e0048023110e 0x93c116826b1a95) (w 0x211c1ac8009088a 0x21a40118871000a 0xb740b7404b803e 0x1f4025888680fb)) (q (w 0x21c40028847003e 0x2fc443401f8046 0x21b405880610482 0x21c40028847003e) (w 0x2443988070046 0x3f408c87e08013 0x62200fc3f900de 0x2443e4023855a))) (q (q (w 0x12e19e86148013 0x1d4c03b80e31535 0x1bb416b836906da 0x5da03bc30f0e0a) (w 0x1cfc0b9407d8c1a 0x2863278292812f 0x182c24c80a50d45 0x182c05240ab8c12)) (q (w 0x9e0138866817f 0x9a065c15b0011 0x6fc0044027827e 0x142c258801e81c7) (w 0x3a60f889fc803f 0x782078c20f004d 0x78c01340f58926 0x3be077800881ef)))) (q (q (q (w 0x241207ec0051135 0xa4447410786ea 0x45e0648c50822b 0x19b4357814d0e49) (w 0x46e54f84331c96 0x408d871d16e9 0x39f4462400182f2 0x47618a843c8237)) (q (w 0xe340b88419028d 0xc2441081bd023a 0x47618a80ed062e 0x3c41982f9029d) (w 0xc5c18a80ed1042 0x1d94419400f8612 0x20240078027023a 0xc5418b80ed1042))) (q (q (w 0xadc480400f8612 0x49609e88f8823b 0x1b2091c1230011 0x541738c05077a) (w 0x223a036c017001a 0x184c45040fd81fa 0x5bc4ab412b8c16 0x6cc004412d920a)) (q (w 0x5063278e56827f 0x232a0a5c1c30011 0x9720a6c8d71caa 0xdd4093414f87ba) (w 0x56e0de8008824f 0x33ba0aec00b0a41 0x20c687415f8dee 0x5ae29e800882c3))))) (q (q (q (q (w 0x3ac00441738b36 0x220bbc81d01d7 0xf640b0417996d6 0x5fe0bf800882c3) (w 0x60600483091c7d 0x1fb20c4c0eb1065 0x2743848e3d029e 0x5845e78009067a)) (q (w 0x100408d833d0012 0x4bc0c380b082c3 0x61e1a481b88163 0x1a083c1071331) (w 0x646083818b8196 0x5fe1c686f702fd 0x12243d58e2b006d 0xaf45e9817f0712))) (q (q (w 0x14d47128b750306 0x8cc095819109ea 0x95c41e89210036 0x9a01bc107071a) (w 0x1444052817f005a 0xdc0c5817f004e 0x158c013402d820e 0x16fc1f3842a806f)) (q (w 0x366438a87130ca6 0xe6c26582d2820f 0x22404880931d8e 0x1704185803b007e) (w 0x7d40fc80c90ca6 0x11420e88e2807f 0x109439b80f50156 0x171c30b860b017e)))) (q (q (q (w 0xfc38b842b089e 0x1ac437b86fb004e 0x343408386f50d5e 0x366465380050636) (w 0x301201fc3750192 0x1d4421286a1091a 0x2e428880a50846 0xbec6cc87190e6e)) (q (w 0x1acc38981f90c9e 0x1f4236409186ea 0x244013833b0f8a 0x5b418585170a32) (w 0x329c0fc81fd17ee 0x1c4c52882fd1b32 0x98a03ec3750d66 0x38b2048c039007a))) (q (q (w 0xfc004407d80fa 0x305a01fc3b700fa 0xe0437085190bd2 0x49c3908b390e3e) (w 0x199c01386f70676 0x18c4009869f0e6e 0x142788915045a 0x124c0fa81fd03f2)) (q (w 0x194c327803f0f96 0x170465385bf0ca2 0xe3407e83750192 0x30cc1c9403f83f2) (w 0x1f61ba81a50a06 0x1f41e3803f1c59 0x9a01fc005122a 0x3cc004407d8e6e)))))))) (q (q (q (q (q (q (w 0x2e637782f68157 0xe6205fc0e70011 0x325476f860d08da 0xb641cb40c98676) (w 0xcf414e822d061e 0x114474812f0012 0x2e43cb80c91136 0x11641889150da6)) (q (w 0x23401fc03f0f2d 0x255a022c04512ae 0x1bbc42e403f807e 0x1c14013403f807e) (w 0x185205cc045011b 0xfc13081ef0cba 0x640bd869e8193 0x39e01f82cd067a))) (q (q (w 0x1140138229046d 0x187407380c9007e 0x29605280268193 0x112c00440e7808a) (w 0x1b4c38b890d0a5a 0xfd40d5864f0cae 0x39c06486030032 0xfc04e8045004e)) (q (w 0xe4444d40c99262 0x1d0a064c03f0192 0x39e1cf85fb168e 0x7fc2fe84031219) (w 0x39c110820d1012 0x8342dc881c81cf 0xcf402580e70c42 0x27402280270a22)))) (q (q (q (w 0xfc064839f0172 0x23a436989988173 0x39e71e80088193 0x114013830f0e0a) (w 0xa3432640f3921a 0xfc2d886570cea 0x3d602280270e0a 0x197414e82e50011)) (q (w 0x9c187870501e6 0x8b407a803f008a 0x1de253807681e7 0x2c21e83630ee1) (w 0x2403b87050dda 0x114013838d01e6 0x234406480b9007e 0xfe047800b8cee))) (q (q (w 0xdd4004815d1099 0xfe0058005007e 0xec01e8b19102d 0x3e00780088077) (w 0x9a022c0050015 0x2c47f40778ac2 0x186030800a8173 0x462005c16f0015)) (q (w 0x18ac08840c98962 0x1d6316807481e7 0x1c8207ac7090b71 0xe7c12541078dee) (w 0x46625081d68223 0xd92093c3b307a5 0xee4259412b8a72 0x4ce371813282bb))))) (q (q (q (q (w 0x19a0b6c6e7045d 0x1b540a4406797ee 0x5be641819c8293 0x9a084ca690211) (w 0x1bac013417b8dda 0x64638080268317 0x9a0c9c703004d 0x1ce401341978a22)) (q (w 0x68633a8026833b 0x9a0d2c67b004d 0x159c01341a7838a 0x6d639880268367) (w 0x9a0dec72d004d 0x1cac01341bf8e5e 0x9e39a80268387 0x15c2023c719008d))) (q (q (w 0x1c642ba41c58e32 0x55e0ab8008838f 0x220b2c1650011 0x5a4004415582aa) (w 0x5660ac800882d3 0x22041c0830011 0x70400441bb8376 0x3b607680088383)) (q (w 0x2203fc07f0011 0x6c4004407980f2 0x6be0d780088363 0x220e7c53f0011) (w 0x184c0b0400982ea 0x6f20bac61d11f2 0x9fc22041d3834a 0xdc2ad890083ab)))) (q (q (q (w 0x5ce0a5817283af 0x20ca0ecc13f015d 0x6220edc0ed017e 0x2341b641898156) (w 0x78636281ec83bf 0x19a0f1c07901a1 0x79618289170532 0x2bea0f5c0ff0641)) (q (w 0x6540e240a38146 0xdc480419589b2 0x71626f84e50b32 0x554004829706dd) (w 0x7f65e3890483db 0x7fe42884fd0171 0x263425d8c251991 0xc8418e81f70d72))) (q (q (w 0x4ec0d641f7994e 0x1dcc55f8cbd079a 0x34ec0fb82f911ba 0x5d4008831d1332) (w 0x214447a881b0172 0x16ec014831906c6 0x7f412b8ea103fe 0x166c09f811282eb)) (q (w 0x1e400441ad8d4a 0x7f6052882a83ef 0x78614581e106d1 0xe9c1d5881506bd) (w 0x80e0e080ae83ff 0x65c0de420f831e 0x234052819d0427 0x64416080a6842b)))))) (q (q (q (q (q (w 0x8760cb86c50326 0x1af4361805b06d5 0xb844804223879a 0x36aa117c4df09ca) (w 0x2f3a11ac1930322 0x7340a8423785ce 0x736108827a82a3 0x29211ecb0d0349)) (q (w 0x1400588490c1e 0x2c34052423f8cce 0x8fc447801b0483 0x54433b84570252) (w 0x199c327852d047a 0x8da094c0ef067a 0xb240a8823d82d6 0x118c0778129039a))) (q (q (w 0x4a634586410d0a 0x54632084630479 0x147c33b822f1b3d 0x193c2968bcf0a3a) (w 0x4a40a8864108c6 0x14742f98760839b 0x8be26f84f90b3a 0x6dc117852d1b3d)) (q (w 0x193c33b800b034a 0x1904343868508c6 0xcf40a886890d16 0x4a60948187039a) (w 0x9020c3c4fd1b3d 0x30120dbc64f0a5a 0x6dc0b58beb0036 0x6de320866708c6)))) (q (q (q (w 0x4a40a88359069a 0xd541a481b682a3 0x9f2094c12902a2 0xb0400b80150782) (w 0x5ec0de4151801a 0xdc0c581c2836f 0x7360b584348387 0x8be327852d19ce)) (q (w 0x73611783c90399 0xdc2ce86890369 0x21744a980b90396 0x137c3e584ef09f2) (w 0x1d820e5c07d039a 0x1d820c9c1930322 0x72c231864102d6 0x14b45378930839b))) (q (q (w 0x64c0e681c31266 0x72e23181cb00fa 0x3b2c052821d0425 0x1f423181cb0c12) (w 0x70c537895e8397 0x8d44ab807d0a5a 0x36aa0e6c4630396 0x72c0e6864102d6)) (q (w 0x6d20e5c33d08c6 0x16140da41cd806e 0x5c00a83bb0836 0x195c315821f0582) (w 0x72c249807d08c6 0x89428682368427 0xb0424986a30836 0x5c00a800d0776))))) (w 0x1b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136200170558174712865529352221513977963131643986518040),(1,69825498636343),(2,5704785945),(3,106113610194997),(4,120957017735308),(5,15301861441),(6,633897239834502952654326014048),(7,1466521),(8,32988905938979),(9,1153051260469190752),(11,128657491853475),(12,15638241382),(13,60480052191273),(14,53196315114235139595763737),(15,7933005268139209949286),(16,7896026217644439642164),(17,1031434828539830425),(19,1126035162746568830),(20,105559626350633),(21,31435797935118356008173593),(22,8412165704307228188713),(23,6752319071829623316532),(25,302087898541575205822409383942),(27,122609975935072),(29,12214247431),(31,12080390209),(32,13423403111),(33,819747502366670951),(34,532505),(35,1076488965479981159),(37,15369273446),(38,11602029736067659326807038243826720089420366741510),(41,3837359656632313913361),(42,105565263667264),(44,141574248130451229660619896995975551565828),(45,100067035119783),(46,129754520223907),(47,119989614136321549866778630),(48,8523358268),(49,74357719574409956944035942),(50,14362927207),(51,29017466585963740006653974),(52,905324691513966745),(53,905319193217540233),(54,70730204146716775429972008),(56,756688309946753156),(57,1427699362033139778),(58,1031424931324518553),(59,122610244370528),(60,1187981),(61,269901457261869369297337466886),(62,17248010336),(63,1155205),(64,1108003718182658195),(65,1679501),(66,3726467505962992566307),(67,905316444572622988),(69,119989208389033215431745559),(70,2056318),(71,6510256188),(72,57177356402695),(74,7416487432919978786868),(75,8052374134706360839973468725747718),(76,454916894584643657),(77,778599035955807758868416209728753886853790152119092822020),(78,15369789542),(79,4990047234985534171455083749498965),(80,96768433094765),(81,144295842330126387288775567319994015621126),(82,16040050790),(83,9076870068534930620518),(85,1482885),(86,1062955625938559109),(87,11678236816),(88,869278846426783797),(89,2109529069008961982502910709399558),(90,815240602794885144),(91,21103969179240354066210739760404758534),(92,1572948),(93,3837319124235667644433),(94,257520848017082000808675057681),(95,1253523),(96,3837107435809244585992),(97,106115154255974),(98,756693258285949060),(99,217711557312578),(100,968384431072108646),(101,12953329760),(102,633883334198592281802164404277),(103,2150185509078647855449013489909766),(106,963870384339034196),(107,21103887997606946652376657574936903686),(108,1925283),(111,2048147),(112,9224480051020600803506),(113,10805780576),(114,1967594299905833838603212238823430),(115,16779010226),(116,30240126869539),(117,1482899),(118,1253509),(119,1482905),(120,9445858986051112845408),(121,125907840344228),(122,135255098613907),(123,8456552544),(124,15053092658833045274690),(126,105564390883353),(127,864775245390127157),(130,30240126869509),(131,69826908110910),(132,1315888263552598453396394824613616171721367568),(134,9445795941158921568352),(135,1004420927356928096),(136,69218936178213356043026528),(137,1450142),(138,105564391350336),(139,12215287927),(140,436899197540278340),(141,121508921245760),(142,117660630319190),(143,4501537032622934777875),(144,574442565386721367666364702745),(145,11678261344),(146,109964048924744),(147,32039855012065095822385156),(148,1076490617901981792),(149,55531243479117),(150,125357211508836),(152,61026586763311),(153,2555841132721848326258724927250438),(156,436889297707253777),(157,4989928379747691700914454547079185),(158,109961363914817),(159,10805829728),(160,130298906583113),(161,140750441676958),(162,106115154387097),(163,792721501052207157),(164,38387121312337929938812934),(165,10805715040),(166,68916151226370660313505844),(167,1062975421309067397),(168,74357719610440953254690918),(169,1433771),(170,1302683),(171,1269907),(172,1794203),(173,12953329817),(174,56631493304380),(175,69826371133527),(176,8449514114849272807488),(177,2211045117289995720523604235010054),(178,10805797005),(179,7416415375880193605790),(180,1269901),(181,14832853088),(182,217903744187074328510515716121),(183,2150163225553809895234319899738116),(184,121501739647029),(185,9445732885267049750624),(186,7084009126654858666025),(187,108314043392162),(188,1794231),(189,16577388670),(190,572010482681241625),(191,869264553581125685),(192,1794229),(195,59379802611737),(196,105565264298048),(197,16577650814),(198,900820542130692168),(200,16846250110),(201,1130515670078832712),(202,4990024949650259334720143267717217),(203,16576921702),(205,70125113998057619821199513),(206,17248559230),(207,454914145604149308),(208,16040943742),(210,16040452222),(211,141300197212256),(213,8707908163813707972808),(214,77379960363496232195850336),(215,10805829785),(216,12953329823),(217,122606217838688),(218,140753462083710),(219,1153058959533727870),(220,12953518176),(221,10805780625),(222,1153058960071049342),(223,1153058960070918270),(224,12953329809),(225,9445858996502446194784),(226,5192841610186456062963574966493248),(227,141300130111585),(228,100616656592998),(229,1067474621144481888),(230,1153052360919990368),(231,14832738400),(232,4056937535863762914958918949142660),(233,1153058960070533246),(234,1153052362262839454),(235,552179290609664534924084453440),(236,95668317323360),(237,105563989155904),(238,4827797863493787298636242756108390),(239,11946639486),(240,97867676287139),(241,936845490254913672),(242,130683051744391510835262149544408349016068),(243,77379443800614570726457440),(245,864775245390061604),(246,120958158635167),(251,120957017735313),(254,891805646093008998),(255,77378373718302819108634792),(256,9076870068534930358374),(257,106114550341790),(258,12953460881),(259,869294245227552870),(260,55314591999032214910992485),(261,12148056227),(262,15369281699),(263,122608499933345),(264,12148088997),(265,71939831055207199555960928),(266,12953043046),(267,9445804952206466949184),(268,1071982617677865062),(269,11602029752402043706506979018667421191080977350662),(272,15369281669),(273,135800961687654),(274,1581233),(275,1044943977483362406),(277,810731501515186228),(278,1450153),(283,1053962173263904920),(284,8006792250477536354356),(285,10847144907794660253730),(290,96218610196582),(291,100616656707686),(292,13423386765),(294,819750800968704162),(296,1071984267951915110),(300,59929289990221),(301,55617339782617703767531593),(307,436900847076179985),(308,100616656592982),(309,8560118009301034016901),(310,127558718357668),(311,1941709),(315,1026930678283706420),(319,1941739),(321,21762362033678585266511876),(323,274853821217828904958502928409),(324,129754184581260),(325,1400995),(327,4021858630813608386630),(328,995384587889705057),(329,129754184630436),(330,15906676941),(331,11879669901),(333,9113520335361215348888),(334,15369314469),(335,15906201741),(336,396363500479750149),(337,15906250893),(338,486444290798067748),(339,2150145890765781392725942449782788),(340,129754184630412),(341,129753781928076),(342,12953460905),(343,12953460911),(345,1450159),(347,117657945423937),(348,127558718603445),(349,1450129),(351,729666712316706881),(353,131403519107230),(355,1062975417483559014),(360,1044941228570124424),(363,16778715311),(365,1925303),(367,391859900516605960),(369,106115154313369),(371,1053962173263577153),(374,17181450400),(377,11879653534),(378,12953460894),(379,83571407069208),(383,140750441873561),(386,163424709612943488351884935172),(393,35737819324452),(401,100067035111527),(402,1107986675685179542),(405,60480052568134),(406,1785015469830959972325855796076548),(408,34088551759894),(412,9445723876418057928800),(414,1941733),(417,1783450743219552262),(418,30529029805961730265759748),(425,6530611312989726621721),(435,1783483732595408962),(436,2048163),(439,1392794),(440,1765436344710070278),(441,12148031572),(444,127558718431365),(445,129754184622213),(447,109961364054040),(451,92369244815400),(453,15638012006),(456,15369314406),(458,7181475932),(462,89070710587476),(465,140753461944465),(471,105563317854232),(474,96218610172044),(477,108312768168068),(479,1153052362329628774),(480,124805442584708),(486,16577388646),(487,15369412710),(491,106114684551264),(493,454910296507981849),(496,1837526928123854914),(497,1769972933713297474),(504,179227241136199),(505,118210990497894),(506,14362935495),(507,1049464070926041191),(508,128106594902118),(512,1925222),(518,1806001730732261442),(521,74357129229057803381031049),(522,11342733414),(523,1062975419295539302),(528,70126110225834137408020616),(531,100617462030438),(534,4021867644610805334082),(535,1153051260939215017),(536,262470491963644309505084358662),(538,15906586708),(540,1031448572972048517),(544,1153052362329948318),(546,15637749862),(548,8560118005450527997989),(553,4095668131704727093314),(554,100065759207478),(555,105565331324982),(559,14462819345579271913478),(560,3837377677626752401433),(563,2048733842747781322038237747789828),(565,824258248953372773),(567,16617135009828138798816199331970859012),(568,2393487760056462351299445629517828),(569,29016581061176261829853190),(583,91813382119477),(585,14027399264),(588,14026940512),(600,16577650790),(608,83567246286872),(616,1053962173263577112),(618,16845996116),(619,970583378695953333385852747782),(621,3579082729849251635217),(633,15906611327),(644,119311441272928),(646,119310501748832),(650,119310434631777),(669,4460688068079215394915491723459994948917936146),(672,121510666272865),(682,50033685340228),(709,905329639316308121),(715,8191345279406278180960),(716,9445732885817342558304),(717,9445732885816805687392),(718,9445732883617782431840),(719,9445723876418527690848),(723,9445602260535011967128),(730,109962437927015),(759,1785062510947989906970636508667913),(761,633895425966095133300089233584),(765,1062975419631042662),(768,40878466949001495932560044426695204946),(770,8781618563517892575334),(778,129757741351014),(783,69218936178212807294337126),(786,8781695138458540515430),(793,262470491963644302907209203716),(818,16778698922),(827,1482836),(832,2576168112700570624422408457125954),(833,7933005282983690838118),(854,59380406329385),(915,574464631271698236443916009613),(916,609136625364764877852272533606),(921,62870636635070971071570060),(925,17248559200),(930,14499438098204019703812),(931,14647012050793696116740),(933,14794586003383372529668),(940,454916894383218748),(944,1053962173263970376),(952,9224480023530461003879),(954,109961431023668),(955,3318049),(961,3252519),(968,12215148598),(971,688180),(975,3219773),(979,3350845),(982,38387896309796549945917471),(983,3837377684775725506565),(984,12214337590),(990,3252551),(997,13422501913),(998,1004417622379003936),(1004,101167217844308),(1007,900808995714924616),(1014,14698307716),(1015,120407396147332),(1019,1026909785281298532),(1026,9445732883617581105248),(1028,89070240825428),(1036,7416419875631530279070),(1038,108312969625746),(1040,810737003167514676),(1049,864780198695960640),(1053,106115154387046),(1066,729666712316706840),(1068,27808540860935700136501254),(1082,819744202422255670),(1088,3800484182882397790244),(1094,3837377653436489867269),(1097,423386199433338905),(1100,436897547534540832),(1102,8032096675654088038385333802631174),(1158,128657491853396),(1160,1062977070777671843),(1163,34088551882774),(1213,900820541996081253),(1215,810740296265998376),(1219,11274715176),(1228,4026982453),(1233,110513066680473),(1235,2023578),(1243,797228950245154852),(1262,11879653440),(1269,5839167556),(1270,7342335623273948921894),(1278,3691421732),(1299,8560118009301034098824),(1308,106115221495968),(1311,59380138180693),(1322,67077457846357),(1334,8523710524),(1335,6174728277),(1338,59380540940324),(1355,16778715290),(1364,40134926082070),(1375,382846103252631577),(1378,454914145805574217),(1379,454916894853079113),(1383,3579096243397449687062),(1384,4685909893919766388768),(1386,486445391383535689),(1387,414379550068875332),(1394,125909249663177),(1401,752158315597078536),(1407,55529028624425),(1411,53332220223570),(1414,8523710556),(1424,1053962173935091798),(1425,396347005456244744),(1428,69826907979838),(1430,11073413173),(1433,46731391868936),(1434,4990007617582793217391283436707893),(1436,8523579452),(1440,553993337607725124),(1443,129208187396260),(1445,1107986675685253289),(1449,14832853170),(1466,463904850171043881),(1473,109961364119641),(1479,414377898519330841),(1490,117657945448533),(1492,963835197349601287),(1502,8560320698774136848516),(1505,1004356049392304160),(1511,1053962173263904832),(1512,1053962173263806516),(1513,50583441154067),(1517,436897545118228497),(1518,2576128492272046993798200480104454),(1523,14462634679850527547410),(1524,463926292661215268),(1531,5905784839),(1534,53332421574741),(1536,98966449619076),(1538,1053962173263708200),(1551,58156300983702769641168045028365811742),(1572,106115154485412),(1574,486445941139087401),(1588,3837377657284981891077),(1594,1031448570488430677),(1601,50583441154115),(1604,15369412773),(1613,752698978318211617057430175752),(1619,4026966035),(1623,69825498619964),(1630,382846103252623385),(1631,118210453495961),(1640,48384216432659),(1644,67076719550524),(1647,6510272597),(1656,572024229194113079),(1660,14499438109751106387972),(1667,38387305919409498479984711),(1670,55528894382085),(1684,10201342041),(1688,74356907868128918665347224),(1697,3984965149811873849380),(1728,8560158544446459527332),(1731,3837377668281373466660),(1738,207996898847158477818741964804),(1740,7181475900),(1741,55528894308371),(1743,59379802636373),(1747,12148088985),(1749,1053967671761666148),(1763,125356473352292),(1777,69826908110942),(1783,3579091737048036671505),(1784,999917328065290387),(1790,454911946580967497),(1804,6107603004),(1810,463901001746030614),(1813,119988322805682997972582406),(1814,4362510372),(1818,55529699713065),(1831,224854423347252),(1835,59380406591561),(1844,31435650374687562276347921),(1845,531454995149824019),(1852,125355600715860),(1853,12148080680),(1882,59380608049219),(1891,531481937547378695),(1914,12147392536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7e45e88a6f0ced 0x118c327852d14ea 0x341c58631180a 0x72c03e84631b56) (w 0x6d2006c27f0426 0x9fc59040158366 0x7340b58463001a 0xb9c0b8400d80fa)) (q (w 0x17cc5e8850d121a 0x72c249807d08c6 0x4a434586410d0a 0xbda006c16b001a) (w 0x13cc0064129808a 0x72e0ba888e801b 0x23ba0e6c4f91589 0xa6c5a54213861e))) (q (q (w 0xdaa10ec30f0486 0xa54056421f82a6 0xc5441040ad8442 0x1eb410d422f862e) (w 0x9fc1378bd08437 0x8f60aa836c846b 0x8f211fc08d043d 0x6c417a423d811a)) (q (w 0x2412120c3a70752 0x554057424b8e76 0x7041d5424f86da 0x8fc11e82f5015e) (w 0xc2411f42538612 0x554065814284ab 0x199c00d80a484bb 0x98606583aa84bf)))) (q (q (q (w 0x1bdc298854d0435 0x9ce0558dc684e3 0x9d623783051551 0xbec0b6805705bd) (w 0x2414f836e82db 0x5540a1427982b2 0x36ac04181cf0012 0x50e06587090e0e)) (q (w 0x2284127802d0425 0xeac1568205055e 0xb6482827311ae 0x2414065814312ae) (w 0x84e24c87328287 0xda406f80ed0fed 0x218c1c6812d011a 0x92c0a180df808a))) (q (q (w 0x7bc05040df81be 0x2bc5c7818702a6 0x7040d8886305ea 0x235c046802d02b6) (w 0x24144ab853504e6 0xb6482819d01be 0x2407680bf0521 0x5541b7828b052e)) (q (w 0x4b60ad83a505ea 0xb4139817f11ad 0xb648280df12ae 0x9cc016803f01bd) (w 0x37e04681d2805b 0x7e45f480ff02e9 0xb444788f90172 0xfec06680b88287))))) (q (q (q (q (w 0x1620a1c07d0286 0x16635a84a30f5e 0x50c0bac0ef1189 0x95411e80ae8287) (w 0x74e0468368830f 0x92e18982a51195 0x186412581f90299 0x395c471414d805a)) (q (w 0x6de04681b68497 0x92e53a80a50496 0x2b54139c0a5036d 0x92c0fc88cb1186) (w 0x53603e802d029a 0x16840e1824d00c5 0x65c046836901be 0x232c1e488810b96))) (q (q (w 0x97c194807d0626 0x1c2c0b740638c32 0x232c23384f9023e 0x7ec0f988c71026) (w 0x18c0fc85c50b7e 0x18e32986510db6 0x232c4618be904e5 0x37f208fc07d1c5a)) (q (w 0x204c46584f900b2 0x47c0fc85c5118e 0xb430c814d00c6 0x3c41d1815080c7) (w 0x6dc2008187049a 0xc2412a808d06d2 0x47e052819700fa 0xfdc24c82bb0d49)))) (q (q (q (w 0x1f4184811f030e 0x18e0778062823f 0x69403581e3015d 0x340d981130882) (w 0x1434249859f0b3a 0x50c071807d00c6 0x361c668805e80c7 0x202c448897f1116)) (q (w 0x193c3288367023e 0x13e409585551cae 0xb444a86170792 0x1ae03188910286) (w 0x3403681a10881 0x167c0d98077039e 0x143403e84930b3a 0x38c031806b00db))) (q (q (w 0x622031c0b90286 0x47e046806b86d2 0x18640fc84610171 0x50e0318851005a) (w 0x4fc0a58255015d 0x50c08f88c4829b 0x50e05582be823f 0x4f4249801503a9)) (q (w 0xadc5d28ad70792 0xb9c0c881a10386 0x1f4296816b039e 0x37401282be802b) (w 0x1e424c81f701a2 0xda411e81870226 0x21340a68309011a 0x5600280151c6a)))))) (q (q (q (q (q (w 0x2e2068c23f015d 0x18c016811f002a 0x37607e8848802b 0xce200ac063002a) (w 0x9bc23440638a1a 0x361c03d8e5681fb 0x185c1e48cd10aaa 0x38c06680ff038a)) (q (w 0x166a03dc8f51036 0x2f3c03b817303b2 0x1de13f826f034a 0x18c424980130d46) (w 0x1ec42883db11f2 0x277405c88c50236 0x336184818680f7 0x395c327828900f2))) (q (q (w 0x1da08fc0b90422 0x124c00986a3001a 0x1ec08f88f90c62 0x1de00a802d13ba) (w 0x1da03dc0a5077d 0x2340df407780fa 0x31a01bc0370316 0x1c5c389805f0a72)) (q (w 0x17e6538eb51a86 0x2464063c1630625 0x242c063411f91d6 0x47c272813311c6) (w 0x193c329801300f6 0x329c6cc8e1900be 0x84a009c3750076 0x31e11680e300f2)))) (q (q (q (w 0x8ba068c23d01a1 0x31c00980d101da 0x3c43b040139b4e 0x9fc13780630326) (w 0x182c30b807b001a 0x1b2009c0e30026 0x4cc0c6406381c6 0x139402f864f00f6)) (q (w 0x25ec0fe405f84d2 0x18c1fa805f0c16 0x369c01783751752 0x9a427286d904ae) (w 0x33a009c0b90026 0xc4c6538d991c32 0x50409e402f86ea 0x52c03c80870512))) (q (q (w 0x2134108822d019a 0x200c427812b005e 0x2e4272800510a6 0x7d4319402f856e) (w 0x329c1508d990642 0xdd442c85330a72 0x144018853109a 0x1a8c333820880bf)) (q (w 0x4f43188493067e 0xd2c23584270266 0x1394116805f060e 0xadc017817b0db2) (w 0x2e400280131006 0x1f401b401380fa 0xb400a80770026 0x5604686648027))))) (q (q (q (q (w 0x4c06581a705d9 0xbe60081f68027 0x4c02fc03f0229 0x3ac05580b480c7) (w 0x4a036c08d06d2 0x1b40314077822a 0x4c036803e80c7 0x1ee0dd80d080db)) (q (w 0x1dc043c0050171 0x3ac0a1406380c6 0x1b0c5e1802680ef 0x13d429a808d00f6) (w 0x6bc05781a50332 0x277446281470376 0x268c0e688f8804f 0x2e429a802700f7))) (q (q (w 0x154462402790a2 0x95c05c89dd003a 0x74205ac01300c6 0xa4c03c807f0646) (w 0x1c2c01940c78512 0x2d401340338e1e 0x4e0318013005a 0x9e05c8d29147d)) (q (w 0x1fc068830f10e9 0x18e0e9828900f2 0x4c043806d0025 0x1b60e980768027) (w 0x37c1d5820f037d 0x6f203bc19d011a 0x1e60ce80a5011a 0xbb203fc1b10405)))) (q (q (q (w 0x4c0ce801302b6 0x2d61fc819a810f 0x2122066c19d04a5 0x33e17f83a7055a) (w 0x56c06fc225028d 0x33e0ce80ce81e3 0x56c08fc19d05d9 0x4f60e080d08267)) (q (w 0x67403b85a70d86 0x2124156834f00ef 0x4c0678013010e 0x6f4361823e819f) (w 0x674112825f03fe 0x21720a0c08d04ae 0x34410281c1028e 0x21c426835f061e))) (q (q (w 0x33c12b8013071a 0x21c0ce8240810f 0x4bc03b40878026 0x2bc0d281b7044a) (w 0x67408f81b10382 0x33e0b2836e80ef 0x1de04380770025 0x4e03b80cd0025)) (q (w 0xa0a03bc3551cf5 0x1fc51c40878706 0x2342066c34f043a 0xd4341411f94aa) (w 0x182c13b801f016a 0x40c09c401f805a 0xb43408633009a 0x47a01ac0130daa))))))) (q (q (q (q (q (q (w 0x81c42a404d8dee 0xe0c03340b59092 0x1c74247860480cf 0x13f4090411f8cce) (w 0x1e0c11d8e6a8243 0x4e61b883430e8a 0x50e057815306dd 0x2064209818f0749)) (q (w 0x5360ca84d28297 0x160c327847d085d 0x14d427a8013161a 0x66400981c702a3) (w 0x58c56388f882c7 0x58e29a802d028e 0xb40b1807b1189 0x199c083407b8a6a))) (q (q (w 0x9c41f1821708be 0x4ac32786510346 0x1b540168b0d02a2 0x54629a84f50026) (w 0x85c1498649008d 0x59c01380a90c9e 0x23e40a888dd084e 0xebc0e3881b11ea)) (q (w 0x4c00589dd00f6 0x393c07c40278422 0x1d64054c119008f 0x7446280270792) (w 0x23d44ee807b075e 0x1bdc016800b111e 0x9e29a84f50026 0x1ee00980b1195d)))) (q (q (q (w 0x7c2d189ed0841 0x208446980c90a16 0x9ac51382290006 0x1bc2c580691186) (w 0x1b5401689a30c62 0x5141ad82250026 0x2b1c03d8774803f 0x14d4016807b003e)) (q (w 0x5fc009401f804e 0xc8c0508a5480d3 0x52a037c0130dee 0x12c412284ad01b6) (w 0x946c0806f016a 0x217c108835505a2 0xc1948225109a 0x11a012c6310026))) (q (q (w 0x1bdc054404784e2 0x14d46418013195e 0x11a037c4f5005a 0x32bc37b86d51026) (w 0x4c58686510256 0x13d401685351906 0x18cc35c80848143 0x2ff45838229050a)) (q (w 0x8446c0829317ee 0x1bc1e885c50142 0x193c3288c8317a6 0x18c40128b0d0256) (w 0x14d427a8013005a 0x1f7a012c069044a 0x31c05580eb040e 0x8441aa8b0d0c9e))))) (q (q (q (q (w 0x4c19480251196 0x9603482250a6a 0x213c037c2111891 0x11f426d4085909a) (w 0x199c336869f17ba 0x320c10d8d070656 0x193c32886531d8e 0xb42d1860b14aa)) (q (w 0x13d400986f70daa 0x20ec3d840a18a6a 0x89431880850142 0x232c03788e2810b) (w 0x7c0348025010a 0x7e009800b004e 0xf240cf8c830151 0xb40058069003e))) (q (q (w 0x14d427a80130dee 0x1ec013401f804e 0x261a012c01f070e 0x7c0128849003a) (w 0x4c0058027044a 0x2e41ad812c803f 0xcd2012c01f1136 0x341c045832b0e3a)) (q (w 0x194c138821b06ce 0x168c35d8b0d072a 0x4c37b802d0daa 0x2b3c6f1402785f6) (w 0x49c6ca86690206 0x1c3c53a85c703ea 0x52401385310a6e 0x343436a85a30c16)))) (q (q (q (w 0x9e009802d05f6 0x21d2037c1530595 0x1af41a3407b8f22 0x32c11283d6810b) (w 0x2a602e81888143 0x9fc11b870900d5 0x369c4ee80a904de 0x284009800b111e)) (q (w 0xd7422489fc80d7 0xb5a054c8c508ae 0x2a41878243010a 0x2ccc09a80490202) (w 0x13f41ed88f90c62 0x6640718123075e 0x223c01689dd028e 0x1ac00580a1118a))) (q (q (w 0x16425d40498026 0x78202cc61909fa 0xc24105805d136e 0x171401588c50312) (w 0xebc30c80590c9e 0x2c05088f51036 0xae01680130092 0x1c1c11b808301f9)) (q (w 0x23140c483690e12 0xac586852d0d5a 0xf0c1e488f90926 0xb402483af00b2) (w 0x2c050881b11ea 0x2c0ba402b8026 0x16605080130056 0x28402c81f903d5)))))) (q (q (q (q (q (w 0xb4024802b0016 0x28405c402b8026 0x7b417a402b8056 0x2b4413381a88093) (w 0x1e9420687770a9a 0x14d4009800b0f46 0x194400583770056 0x320c38a8b0d0ca6)) (q (w 0x13d437b85350f5a 0xac00986d5005a 0x7e00f802a80b3 0x166015806900b1) (w 0x2c0518099008d 0x194c32886f70e2a 0x4c36a8c83161a 0xac29a802d09ea))) (q (q (w 0x4641f14047803e 0x98c64d85c50f1a 0xe401e80890126 0x19440058059008e) (w 0x320c30c8b0d0ca6 0xb427a8013003e 0xac08a802b0a6a 0x7c12b80130016)) (q (w 0x7e57f802c8017 0xaa01ccef511a1 0x2bfc01c4025804a 0xb442e88e9004a) (w 0x56c17140258016 0x2c42e80250073 0x54c06782a8804b 0x6c40e082f5015e)))) (q (q (q (w 0x11e0058796807b 0x34c404401f803e 0x193c329809b06f6 0xac0168b0d072a) (w 0x4c37b800b1062 0xd146ca85c680b3 0x21a02ec00b005a 0x4d448b81370346)) (q (w 0x140c009805d0206 0x14c09c405d8056 0x34c459a83e90706 0x14542d286bb093a) (w 0x4bc02e83fb006a 0x12c441886d5005a 0x4c015800312a6 0xd600588e905f6))) (q (q (w 0x1b54083811f1651 0x1d2c29d405d8026 0x68c09a81030116 0x1aec02e83830272) (w 0xd430b85bd1262 0x16429885370e1e 0x1b5418e831f03ea 0xc4a986f70a06)) (q (w 0x105417d8d0d02fa 0xac47488310026 0xe34005889b005a 0x23a400f889b055a) (w 0xdca01ac00b004a 0x226c01a88d1040e 0xd600588e9003e 0x5a40ac84350511))))) (q (q (q (q (w 0x34c44fe89a703de 0xfec24e80410a2a 0x1b5417d80270d76 0xc4a986f70a06) (w 0xab4097802b0026 0xd401685a31136 0x20c401288e9003e 0x1dc3ec40038016)) (q (w 0x7c44d800311a2 0x26a001c00b11d2 0x1bdc58683950ca6 0x7e01680130056) (w 0x332013c66b020d 0x25c1b34035825e 0xb432880330e1e 0xac29b85310016))) (q (q (w 0xd601a80248067 0x7e404880331899 0x2232019c02d0c32 0x2dc2188c690562) (w 0x1eb405e801f0ca6 0x7e0198711072a 0x7a019c0350005 0x39e402381f91b36)) (q (w 0x1bdc41880331136 0xc194838d0016 0x140c00986d5005a 0x2c48a80250056) (w 0x101a001c00b0172 0x16ec001400b809e 0x7e1e780028027 0xa012c3910005)))) (q (q (q (w 0xf64001402b8c5e 0xce3168002805b 0xa01ac33d0005 0x16c400140478572) (w 0x1762d9800280b3 0xa034c5dd0005 0x1754001406b8bb6 0x2162e9800280ef)) (q (w 0xa043c3dd0005 0x176400140898c56 0x24613680028117 0xa049c0130859) (w 0x31d4001409795ca 0x26e1bc80028133 0xa050cbbd0005 0x6ac00140a39222))) (q (q (w 0x2be5a380028153 0xa058c6150005 0x187c00140198032 0x2de2fd8002816b) (w 0xa04ec09d0005 0x10e400140bd858e 0x3260ee8002818f 0xa067c01308a5)) (q (w 0x86400140d38222 0x1d603a800281b7 0xa07cc20d0005 0x105c00140fd821a) (w 0x41e64480028207 0xa011c0230005 0x884001410d853a 0x12e02580028223)))))))) (q (q (q (q (q (q (q (w 0xa08cc14f0005 0x3cc001411f82c2 0x4e009827481e7 0x36a001c0ad0005) (w 0xf3403c40ad814a 0x2f608680bc80f3 0xe2c1f98729016d 0x2a2093c4b1013a)) (q (w 0x3d440e412b8032 0xe2c05b808501f2 0x27409540f5813a 0x3e43f789a68257) (w 0x4ac08c80b701ea 0xa2205bc437013a 0x24604880f58492 0x9e40e081b10285))) (q (q (w 0xd405b411982b2 0x4ae11283a4816f 0x117c26b802707c1 0x1ef41f88e69051e) (w 0xddc3d0879f0f4e 0x32bc37b861d009a 0x204c465888b09ea 0x1b5446888c3118e)) (q (w 0x840bf80d4804f 0x13605e81268043 0x43415680f50205 0xd7c01e812a824f) (w 0x2432095c04d024e 0x9bc13f8b0d0a6a 0x2dc095812d8c9e 0x1b5406b80268257)))) (q (q (q (w 0x14d446884f51026 0x9e093838d11a2 0x641128b2d0121 0x4bc013817f11d2) (w 0x8409584bf009a 0x262010c0b7025a 0x212013c09d020e 0x6405880a302ee)) (q (w 0x1b42026c021013a 0x243425587090612 0x1bdc52a826f04fe 0x193c2588021013a) (w 0x9c06a404d809a 0x2f2010c021009a 0x45437b8a550c9e 0x7c013c0b9007e))) (q (q (w 0xe0c23840218042 0x27f45ed81f10026 0xbec36a817d020a 0x8410a401389ea) (w 0x2660168068809b 0x13d429a8b4114a9 0x22c03b83c30c9e 0x454222810d0163)) (q (w 0x13401f80b9013a 0x2e404e80b0817b 0x2f402684450422 0x29400c8200809b) (w 0x52052c197013a 0x2f401080a500b6 0x3e40254015809a 0x3e40504021816a))))) (q (q (q (q (w 0x1360b581188097 0x224c090855700cd 0x18202dc4e50216 0xa8c081406186ea) (w 0xbcc0aa80090492 0x8ac4624067828e 0x89401a86a48143 0x2432052c73b0926)) (q (w 0x136137827f009a 0x2d61c580150149 0x9400a835f0371 0x5ac0e78bd0817b) (w 0x33c42a4859701ab 0x1bdc07184930802 0x231446182390142 0x3fc1d741038172))) (q (q (w 0x72c010890100b6 0x2e4081806111ba 0x9400a838b016a 0x2e1e5800a8043) (w 0x2a2025c09d0095 0x43c2cc8805001a 0x64065809d0a12 0x88c128400d8e76)) (q (w 0x16e00c809d014e 0x269c345872900ed 0xfd402d825d04c2 0x27400c873b001a) (w 0x840128015017a 0x324159869e801b 0x2c20583e908fa 0xd400c83cb009e)))) (q (q (q (w 0x33e40c28be68017 0x8a419983310606 0x27446984b10402 0x87a027c813118e) (w 0xfd405380c90d7a 0x199c005804f097e 0x6401a8cf10e42 0x1bdc30e84f9001e)) (q (w 0x284445800506fa 0x27446288c31196 0xeba002c0b9022e 0x2e0cc80e3157e) (w 0x38ac19787e3183d 0x9945548cbd1646 0xb3402b816d063e 0x2c07f8147075e))) (q (q (w 0xbec37b861d09f2 0x206c0e588f9111e 0x1403088dd11ea 0x54010800d0172) (w 0x2082002c025022e 0x5c4486400d817e 0x72a007c16b039e 0x1407b402181fe)) (q (w 0xd40484005802a 0x9600c8225002b 0xe92002c01f0009 0x9bc042404f8092) (w 0x27416d890d005a 0x21c042405b8716 0x1c7c2a48df11042 0x25431282270cce)))))) (q (q (q (q (q (w 0x5fc1c5809d11a6 0x1bdc52a809f0c9e 0xe2c36a83cd013a 0x1a202dc02700b6) (w 0x16a043c0870222 0x21202dc005016e 0x20240ab800908ba 0x9bc04e809b0096)) (q (w 0x9bc01e80190106 0x2dc02d82db121a 0x1022042c027000a 0x1ef40f783f101ca) (w 0x15c1bb87a1004a 0x222c4658cdf0c3a 0x33640948813109a 0x1b5437b85350f5a))) (q (q (w 0x20ec042817f1a52 0x96013805b000a 0x2414480311801 0x3c004c0830092) (w 0x32c02682db121a 0x3e09488d102f2 0xb6c5e881cf0011 0x260bc80cb046a)) (q (w 0x24065812901bd 0x260128005001e 0xed2007c129023d 0x4fc09182c30e4e) (w 0x36c2228067021a 0x2bcc1924031848e 0x2aa40a38101059a 0xd8c30e80570016)))) (q (q (q (w 0x3c47c8031111e 0x2e4462811b075e 0x4a400283cd0012 0x4f406f4009804a) (w 0x1e2007c38d061e 0x452012c0050012 0x24002803f015a 0x2600480f7004a)) (q (w 0x9600480c30009 0x127c27285490c01 0x34c24988d30b2e 0x641e6809d0472) (w 0xc4025800c8063 0x6420080d501da 0x231437b802701c6 0x184010400d8172))) (q (q (w 0x240e48025001a 0x17c07b400d800a 0x1400481c9004a 0x3ea002c01f001a) (w 0x2a5c12781570006 0x382001c30f05ae 0x2636286cd00b2 0x1dc01681191219)) (q (w 0x43401580af0116 0x22743348388801b 0x1440d187a904ca 0x60c18287450e8e) (w 0x2dd47128e6b0262 0x41407482330036 0x6600286d70c26 0x434015826f0131))))) (q (q (q (q (w 0x1b340738008803f 0x135400686bf0013 0x2c340ef400d803e 0x31c03b87ed0c9e) (w 0xdb2010c10d0056 0x150429180210d9a 0x7c26a800d0a5a 0x21741c680191136)) (q (w 0x20c448a88d11a52 0x1b1404b400d91d2 0xb6c48680218006 0x2432006c00d02f2) (w 0xdcc10580d901e6 0x22006c00d0302 0xac05886bf0d8a 0x1ba004c10d003e))) (q (q (w 0x7e0d8807f05ea 0xddc12c863700e5 0xe3428b808f1b3e 0x1502012c53509ea) (w 0x320c012804f01e6 0x2d4a012c53509ea 0x8d408c804303d2 0x7e002803d003e)) (q (w 0x7c01281ef050d 0x2134445801b0cce 0xd7c1fd838d1186 0x26002800d0012) (w 0x37c01e864f1b3d 0x13d429a8009071a 0x845e84009801a 0x3a010c2db02f2)))) (q (q (q (w 0x34004802102fe 0x1a404383ba8013 0x41c01a80890146 0x17405583c0801b) (w 0x3ac006400f81d6 0xda41ce40098012 0x199c34f848b09aa 0x1ec4043889b0036)) (q (w 0xe3401a82250112 0x56c17180050046 0xe3406f888a801b 0x35c12c80928043) (w 0x6c0a08669161a 0xe3400387b11026 0x14d427a80210dae 0x14d427a8c83000a))) (q (q (w 0x4bc0ad800d0046 0x1c01c8008800f 0x1e00480ef0012 0x1e00380890149) (w 0x434149832304f5 0x52004c005006a 0xab4006c10d0066 0xe92010c007002b)) (q (w 0x6c3338225003e 0x7e002888b1186 0x226c42e8b830031 0x20c448a88d111d2) (w 0x660108007071a 0x14dc0598def0861 0xe141c186690a62 0x8cc00d80010e3a))))))) (q (q (q (q (q (w 0x226c27f82fb16ea 0xec498891511d2 0x1c1c685b511a2 0x6409780210dba) (w 0x5140664001800a 0x3e403b40198002 0x19a4084402380ba 0x232c12d88d2804b)) (q (w 0x19b40124027800a 0xfac0af854f00a6 0x1b1c35e814d12a6 0xb6c48684470006) (w 0x10428a885d02f2 0x16d448a80010dba 0x64003893109fe 0x32fc4a94019800a))) (q (q (w 0x24c400c835104b6 0x60028001000e 0x1c00a835f003d 0xa00ac00102fe) (w 0xb6c0a68bd10d8e 0x1bcc003804102f2 0x234c00a8515000a 0xe000800719be)) (q (w 0xe001817f0001 0x35c05988990125 0x1b7437b85350f5a 0x8cc3368669000a) (w 0x204c46388c30036 0x14d430884f5161a 0x9a00ac0051116 0x8400a8351197e)))) (q (q (q (w 0x1c465812f071a 0x541c680f0802b 0x6d2000c0010006 0x1fc0d286a10f9a) (w 0xd411283ab0332 0x40038b83033a 0xc00081328007 0x439d82608003)) (q (w 0x1f2c1bf4001844a 0x89407a806a8007 0x3c0838007006a 0x8b400e40018002) (w 0x23d402f8013000f 0x4e00080b91036 0x26019822d0011 0x79419685ef0181))) (q (q (w 0x414074866d070a 0x6c119861316ea 0xc7c009800901ba 0x4a447a84fd06ba) (w 0xebc050845705f6 0x2600080050172 0x1a009c0010229 0x1e00080130052)) (q (w 0x51c14981530245 0x4e01a810d045a 0x21c01180811065 0x437980350112) (w 0x51c1188352802b 0x2afc65e800b08e6 0x2e00080051036 0x4ec00580150249))))) (q (q (q (q (w 0xd8c004830f0de6 0x13f400980dd0c26 0x4a405083af000e 0x2600280010172) (w 0x107c03880c5005d 0xd42498089010e 0xfac05d800a802b 0xf0c00a8125157e)) (q (w 0x2408e806513d6 0x46c00980dd0c26 0x4a427e80a1000e 0x400283af0172) (w 0x260078046800f 0x2e00080550171 0x4a003c129000e 0x8b400488c5003a))) (q (q (w 0x214405c82570066 0x6cc08940098002 0x22424980fd035a 0x79a007c07d006a) (w 0x2afc0eb8199006e 0x1f408d800f024a 0x2444781150016 0x1400388510172)) (q (w 0x2343b840098002 0x2e22a800502f6 0x5ac0e781a109a1 0x124c00780890d36) (w 0x3e003807d006a 0x2a006c22d0019 0x1be438980cf0036 0x21241b18011054e)))) (q (q (q (w 0x14cc29c82a1001a 0x1c007800310b2 0x284260880310a6 0x2401f80450172) (w 0x1b2001c001000a 0xe0048003000e 0x782003c0010171 0x57406785e90452)) (q (w 0x1b5c59c8a6d0a66 0x1400080f911ea 0x3b40014007800e 0x18c15d80d08013) (w 0x2e1948035061e 0x1c1c1558083002d 0x3e414583690e12 0x3e03a81da801b))) (q (q (w 0x237446280ff1331 0x3c008c0010006 0x76a007c0010006 0x2c0018001000e) (w 0x1e187832103de 0x4e00080ff0005 0x4c0028613000d 0x2314008800f111e)) (q (w 0x3441040018002 0x1ea002c0350012 0xc1ba899901da 0x2a003c001000a) (w 0xdd4030832103de 0x60038001000a 0x600080bf0005 0x80ef0005))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z887 u22 22),Z1825,Z2643⟩,⟨⟨Z292,(R Z3973 u14 14),Z292,Z292⟩,Z1021,Z2026,Z2850⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,(R u57 Z1250 57),Z2241,(R u121 Z3142 121)⟩,⟨(R u7 Z720 7),Z1563,(R (R Z2460 u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1868,Z2676⟩,⟨⟨(R u71 Z321 71),Z3993,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1114,(R u57 Z2070 57),(R u120 Z2909 120)⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z775,Z1651,Z2488,Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u101 Z1899 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z362 71),(R Z4016 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),Z2175,(R u121 Z2937 121)⟩,⟨⟨(R u74 Z575 74),Z4116,(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z1390 u95 95),(R (R Z2376 u106 106) u126 126),Z3317⟩,⟨Z798,(R u101 (R u65 Z1704 65) 101),Z2554,Z3649⟩⟩,⟨⟨⟨Z180,Z3953,Z180,Z180⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4037,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u120 Z1217 120),Z2224,(R u57 Z3012 57)⟩,⟨⟨(R Z647 u69 69),Z4142,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1445 u124 124),Z2411,Z3385⟩,⟨(R u65 Z843 65),(R Z1759 u106 106),Z2600,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3898 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R Z1843 u164 164),Z2647⟩,⟨⟨(R u7 Z303 7),(R Z3980 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u93 Z1051 93),Z2048,(R u120 Z2888 120)⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,(R u121 (R u93 Z1268 93) 121),Z2256,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z728 u143 143),(R Z1577 u29 29),Z2465,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z1875 37),Z2683⟩,⟨⟨(R u71 Z330 71),(R Z4000 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1124 u94 94),Z2086,(R u57 Z2920 57)⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,Z1341,(R u101 Z2322 101),Z3251⟩,⟨(R Z779 u14 14),(R (R Z1655 u94 94) u95 95),(R u57 Z2499 57),Z3608⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z958,(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z4021,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R Z2193 u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u74 Z583 74),Z4120,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1421,Z2382,Z3322⟩,⟨Z802,Z1726,(R (R Z2563 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z184,(R Z3960 u14 14),Z184,Z184⟩,Z997,Z1957,Z2817⟩,⟨⟨(R u74 Z469 74),(R Z4041 u106 106),(R u74 Z469 74),(R u74 Z469 74)⟩,Z1222,Z2228,(R u121 Z3036 121)⟩,⟨⟨(R u74 Z683 74),Z4152,(R u74 Z683 74),(R u74 Z683 74)⟩,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2420,Z3424⟩,⟨(R u65 Z851 65),Z1765,(R Z2616 u179 179),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3902 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1851,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z311 7),Z3985,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u93 Z1067 93),(R u120 Z2053 120),(R u120 Z2894 120)⟩,⟨⟨Z514,Z4083,Z514,Z514⟩,(R u121 Z1276 121),(R (R Z2272 u106 106) u124 124),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z742 71),Z1609,Z2475,Z3548⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3921 u106 106),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R u120 Z2692 120)⟩,⟨⟨Z334,(R Z4005 u22 22),Z334,Z334⟩,(R u7 Z1135 7),(R Z2112 u106 106),(R u57 Z2924 57)⟩,⟨⟨Z551,(R Z4105 u106 106),Z551,Z551⟩,(R (R Z1362 u28 28) u155 155),(R u62 Z2332 62),(R Z3261 u95 95)⟩,⟨Z787,Z1659,(R u121 Z2519 121),Z3613⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,Z967,(R u37 Z1911 37),(R u62 Z2758 62)⟩,⟨⟨Z386,(R Z4025 u106 106),Z386,Z386⟩,Z1199,Z2214,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1426,Z2389,Z3327⟩,⟨Z809,Z1732,Z2586,Z3689⟩⟩,⟨⟨⟨Z188,(R Z3965 u14 14),Z188,Z188⟩,Z1005,(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u74 Z480 74),Z4045,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 Z1226 120),(R u60 Z2233 60),(R u121 Z3040 121)⟩,⟨(R u74 Z691 74),(R (R u93 Z1498 93) u94 94),Z2432,Z3469⟩,⟨Z866,Z1791,Z2630,Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,Z1864,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z316 7),Z3989,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1106,(R u120 Z2057 120),(R u120 Z2904 120)⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,Z1288,(R u37 Z2278 37),Z3211⟩,⟨Z758,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,Z3559⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,(R u101 Z1892 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z342 7),(R Z4009 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4109,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1366 u28 28) u155 155),(R u62 Z2346 62),(R u120 Z3299 120)⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),Z2537,Z3641⟩⟩,⟨⟨⟨Z162,Z3949,Z162,Z162⟩,Z971,(R u101 Z1934 101),(R u120 Z2783 120)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4029,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1210,Z2220,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u93 Z635 93),(R Z4135 u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1434,Z2404,Z3353⟩,⟨(R u1 Z825 1),Z1750,(R Z2591 u122 122),Z3703⟩⟩,⟨⟨⟨Z287,(R Z3969 u14 14),Z287,Z287⟩,Z1017,(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R (R u74 Z489 74) u106 106),Z4067,(R (R u74 Z489 74) u106 106),(R (R u74 Z489 74) u106 106)⟩,Z1235,(R u60 Z2237 60),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u7 Z710 7),Z1558,Z2444,Z3475⟩,⟨Z879,Z1817,Z2638,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z889 u22 22),Z1831,Z2644⟩,⟨⟨Z293,(R Z3974 u14 14),Z293,Z293⟩,Z1022,Z2029,Z2858⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u57 Z1251 57),(R u60 Z2242 60),(R u121 Z3143 121)⟩,⟨(R u7 Z722 7),Z1571,(R (R Z2461 u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3913,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,Z1869,Z2677⟩,⟨⟨(R u71 Z322 71),Z3994,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1118,(R u57 Z2074 57),(R u120 Z2910 120)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R u74 Z1317 74),(R u101 Z2311 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z776,Z1652,(R u57 Z2490 57),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,(R u101 Z1901 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z364 71),Z4017,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),Z2185,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z576 74),Z4117,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1391,(R (R Z2378 u106 106) u126 126),Z3318⟩,⟨Z799,Z1712,Z2557,Z3651⟩⟩,⟨⟨⟨Z181,Z3954,Z181,Z181⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1939 101),Z2798⟩,⟨⟨(R u65 Z424 65),Z4038,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1219,Z2225,(R u57 Z3013 57)⟩,⟨⟨(R u74 Z679 74),Z4146,(R u74 Z679 74),(R u74 Z679 74)⟩,(R Z1446 u124 124),Z2414,Z3386⟩,⟨(R u65 Z845 65),(R Z1760 u106 106),Z2606,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R Z1844 u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z304 7),Z3981,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1054 93),(R u120 Z2049 120),(R u120 Z2889 120)⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,(R u121 Z1270 121),Z2258,(R u62 Z3166 62)⟩,⟨(R u71 Z733 71),(R Z1579 u29 29),Z2469,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3918,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z919,(R u37 Z1879 37),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z331 71),(R Z4002 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,Z1353,Z2325,Z3258⟩,⟨(R Z780 u14 14),(R (R Z1656 u94 94) u95 95),(R u57 Z2503 57),Z3609⟩⟩,⟨⟨⟨Z155,(R Z3941 u22 22),Z155,Z155⟩,Z961,(R u37 Z1907 37),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z368 71),Z4022,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1177 u95 95),(R Z2194 u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u74 Z587 74),Z4121,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1422,Z2383,Z3323⟩,⟨Z803,Z1727,(R (R Z2565 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨Z185,(R (R Z3961 u14 14) u22 22),Z185,Z185⟩,Z999,Z1958,Z2821⟩,⟨⟨(R u74 Z472 74),Z4042,(R u74 Z472 74),(R u74 Z472 74)⟩,(R u120 Z1223 120),(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨⟨(R u74 Z685 74),Z4153,(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R (R u93 Z1495 93) u94 94) u95 95),Z2424,Z3425⟩,⟨(R u65 Z856 65),Z1773,(R Z2618 u179 179),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1853,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z312 7),Z3986,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1072 u69 69),(R u120 Z2054 120),(R u120 Z2896 120)⟩,⟨⟨Z515,Z4084,Z515,Z515⟩,(R u121 Z1277 121),(R (R Z2273 u106 106) u124 124),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z746 71),Z1614,Z2480,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3922 u106 106),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z926,(R u101 Z1889 101),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z4006 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2122,(R u57 Z2925 57)⟩,⟨⟨Z553,Z4106,Z553,Z553⟩,(R (R Z1363 u28 28) u155 155),(R u62 Z2335 62),(R Z3262 u95 95)⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3632⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,Z968,(R u37 Z1913 37),(R u62 Z2770 62)⟩,⟨⟨Z387,Z4026,Z387,Z387⟩,(R (R Z1205 u22 22) u56 56),Z2217,Z2999⟩,⟨⟨Z599,(R Z4132 u106 106),Z599,Z599⟩,Z1428,Z2392,Z3328⟩,⟨Z811,Z1734,(R Z2588 u122 122),Z3690⟩⟩,⟨⟨⟨Z189,(R Z3966 u14 14),Z189,Z189⟩,Z1006,(R u37 (R u7 Z1974 7) 37),(R u120 Z2833 120)⟩,⟨⟨(R u74 Z483 74),Z4049,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u120 Z1227 120),Z2234,(R u121 Z3041 121)⟩,⟨(R u74 Z696 74),(R (R u93 Z1499 93) u95 95),Z2434,Z3471⟩,⟨Z868,Z1799,Z2632,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z906,Z1865,Z2663⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3990 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1108,Z2059,(R u120 Z2906 120)⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3226⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u101 Z1895 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z343 7),(R Z4010 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4113,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,Z1375,(R Z2351 u14 14),Z3300⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),Z2541,Z3644⟩⟩,⟨⟨⟨Z163,Z3950,Z163,Z163⟩,Z973,(R u101 Z1935 101),Z2786⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4033,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u120 Z1212 120),Z2221,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u93 Z637 93),(R Z4139 u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,Z1437,Z2406,Z3359⟩,⟨(R u1 Z828 1),Z1751,(R Z2592 u122 122),Z3706⟩⟩,⟨⟨⟨Z288,(R Z3970 u14 14),Z288,Z288⟩,Z1018,(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R (R u74 Z490 74) u106 106),Z4068,(R (R u74 Z490 74) u106 106),(R (R u74 Z490 74) u106 106)⟩,(R u57 Z1239 57),Z2238,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u7 Z713 7),Z1559,(R (R Z2456 u64 64) u176 176),Z3488⟩,⟨Z880,Z1818,Z2639,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,(R Z1839 u164 164),Z2645⟩,⟨⟨(R Z295 u69 69),(R Z3975 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,(R Z1256 u29 29),(R u60 Z2243 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z723 7),Z1572,Z2462,Z3505⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3914,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z914,Z1870,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z327 71),Z3998,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u57 Z2076 57),(R u120 Z2911 120)⟩,⟨⟨Z535,Z4093,Z535,Z535⟩,(R u74 Z1328 74),(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z777,(R (R Z1653 u94 94) u95 95),(R u57 Z2493 57),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z4019,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),Z2188,(R u121 Z2939 121)⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R Z1392 u95 95),(R (R Z2380 u106 106) u126 126),Z3319⟩,⟨Z800,Z1723,Z2560,Z3661⟩⟩,⟨⟨⟨Z182,Z3955,Z182,Z182⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1940 101),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z431 65),Z4039,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1220,(R u60 Z2226 60),(R u57 Z3014 57)⟩,⟨⟨Z680,Z4147,Z680,Z680⟩,(R u93 Z1490 93),Z2415,Z3388⟩,⟨(R u65 Z847 65),(R Z1762 u106 106),Z2613,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1845,Z2650⟩,⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1058 93),(R u120 Z2051 120),(R u120 Z2891 120)⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,(R u121 Z1271 121),Z2267,(R u62 Z3167 62)⟩,⟨(R u71 Z736 71),Z1606,Z2473,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,(R u37 Z1880 37),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z332 71),(R Z4003 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,Z1355,Z2329,(R Z3259 u95 95)⟩,⟨(R Z782 u14 14),(R Z1657 u95 95),Z2511,Z3610⟩⟩,⟨⟨⟨Z156,Z3942,Z156,Z156⟩,Z964,(R u37 Z1908 37),Z2748⟩,⟨⟨(R u71 Z369 71),Z4023,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R Z2195 u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u74 Z588 74),Z4123,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1423,Z2385,Z3324⟩,⟨Z804,Z1728,(R (R Z2566 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z186,(R Z3962 u14 14),Z186,Z186⟩,Z1000,(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨(R u74 Z477 74),Z4043,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u120 Z1224 120),Z2230,(R u121 Z3038 121)⟩,⟨⟨Z687,Z4157,Z687,Z687⟩,(R (R (R u93 Z1496 93) u94 94) u95 95),Z2427,Z3427⟩,⟨Z859,Z1787,(R Z2619 u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1854,Z2657⟩,⟨⟨(R u7 Z314 7),Z3987,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1103,Z2055,(R u120 Z2900 120)⟩,⟨⟨Z519,(R Z4085 u106 106),Z519,Z519⟩,(R u121 (R u93 Z1279 93) 121),(R (R Z2275 u106 106) u124 124),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z749 71),Z1620,Z2482,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1890 101),Z2700⟩,⟨⟨(R u7 Z340 7),(R Z4007 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2128,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4107,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R (R Z1364 u28 28) u155 155),(R u62 Z2341 62),(R Z3263 u95 95)⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3633⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,Z969,(R u101 Z1932 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u1 Z401 1),Z4027,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1206 u22 22) u56 56),Z2218,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u93 Z628 93),(R Z4133 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1431,Z2394,Z3351⟩,⟨(R u1 Z814 1),Z1735,(R Z2589 u122 122),Z3696⟩⟩,⟨⟨⟨Z191,(R Z3967 u14 14),Z191,Z191⟩,Z1008,(R u101 (R u71 Z1988 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R u74 Z487 74),Z4065,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u120 Z1228 120),(R u60 Z2235 60),Z3105⟩,⟨(R Z702 u94 94),(R u62 Z1513 62),Z2435,Z3472⟩,⟨Z873,Z1813,Z2633,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1866,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z319 71),Z3991,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,Z2064,(R u120 Z2907 120)⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3231⟩,⟨Z765,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u101 Z1896 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z344 7),(R Z4011 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u74 Z573 74),(R Z4114 u106 106),(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1388 u95 95),Z2359,(R u120 Z3310 120)⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),Z2545,Z3645⟩⟩,⟨⟨⟨Z164,(R Z3951 u106 106),Z164,Z164⟩,Z976,(R u101 Z1936 101),(R u120 Z2791 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4035,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1213,Z2222,(R u57 Z3010 57)⟩,⟨⟨(R u93 Z641 93),Z4140,(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z1443 u124 124),Z2408,Z3382⟩,⟨(R Z833 u145 145),Z1754,(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨Z289,(R (R Z3971 u14 14) u106 106),Z289,Z289⟩,Z1019,Z2011,Z2843⟩,⟨⟨(R (R u74 Z491 74) u106 106),Z4069,(R (R u74 Z491 74) u106 106),(R (R u74 Z491 74) u106 106)⟩,(R u57 Z1244 57),(R u60 Z2239 60),(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),Z1560,(R (R Z2458 u64 64) u176 176),Z3489⟩,⟨Z884,Z1819,Z2641,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3897 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,(R Z1842 u164 164),Z2646⟩,⟨⟨(R Z298 u69 69),(R Z3979 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2035 u56 56),(R u120 Z2887 120)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u121 Z1265 121),Z2254,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u7 Z725 7),(R Z1574 u29 29),Z2463,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,(R u37 Z1873 37),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z328 71),(R Z3999 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1123 u94 94),(R u57 Z2080 57),(R u57 Z2919 57)⟩,⟨⟨Z538,Z4094,Z538,Z538⟩,(R (R Z1336 u94 94) u122 122),(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z778,(R (R Z1654 u94 94) u95 95),(R u57 Z2497 57),Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,Z1905,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z4020,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R Z2191 u171 171),(R u121 Z2940 121)⟩,⟨⟨Z578,Z4119,Z578,Z578⟩,(R Z1393 u95 95),(R (R Z2381 u106 106) u126 126),Z3321⟩,⟨Z801,Z1724,(R (R Z2562 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z183,Z3959,Z183,Z183⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1941 101),Z2806⟩,⟨⟨(R u74 Z467 74),Z4040,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u120 Z1221 120),Z2227,(R u57 Z3015 57)⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,(R u93 Z1493 93),Z2418,Z3390⟩,⟨(R u65 Z849 65),(R Z1763 u106 106),(R Z2615 u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3901 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1849,Z2651⟩,⟨⟨(R u7 Z306 7),Z3984,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1060 93),Z2052,(R u120 Z2892 120)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R u121 (R u93 Z1274 93) 121),(R (R Z2270 u106 106) u124 124),(R u62 Z3178 62)⟩,⟨(R u71 Z740 71),Z1608,Z2474,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,(R u37 Z1885 37),Z2689⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4004 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,Z1358,Z2330,(R Z3260 u95 95)⟩,⟨Z785,(R Z1658 u94 94),(R u121 Z2516 121),Z3612⟩⟩,⟨⟨⟨Z157,Z3943,Z157,Z157⟩,Z966,(R u37 Z1910 37),Z2753⟩,⟨⟨(R u71 Z370 71),Z4024,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,Z2198,(R u121 Z2944 121)⟩,⟨⟨Z589,Z4130,Z589,Z589⟩,Z1425,Z2388,Z3325⟩,⟨Z806,Z1729,(R (R Z2567 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z187,(R Z3963 u14 14),Z187,Z187⟩,Z1001,(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R u74 Z478 74),Z4044,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1225,(R u60 Z2231 60),(R u121 Z3039 121)⟩,⟨⟨(R u74 Z689 74),Z4161,(R u74 Z689 74),(R u74 Z689 74)⟩,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2430,Z3430⟩,⟨Z864,Z1788,(R Z2620 u179 179),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z1861,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z315 7),Z3988,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1105,(R u120 Z2056 120),(R u120 Z2903 120)⟩,⟨⟨Z522,(R Z4086 u106 106),Z522,Z522⟩,(R u121 (R u93 Z1280 93) 121),Z2276,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z754 u95 95),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3555⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z935,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),(R (R Z4008 u22 22) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),(R (R Z2138 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4108,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),(R u62 Z2343 62),(R u120 Z3298 120)⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3635⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z970,(R u101 Z1933 101),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z402 1),Z4028,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1209,Z2219,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u93 Z631 93),(R Z4134 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1432,Z2401,Z3352⟩,⟨(R u1 Z819 1),Z1737,Z2590,Z3701⟩⟩,⟨⟨⟨Z285,(R Z3968 u14 14),Z285,Z285⟩,Z1009,(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4066,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,Z1229,Z2236,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z705,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2439,Z3473⟩,⟨Z878,Z1814,Z2637,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1867,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z320 71),Z3992,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,(R u57 Z2067 57),(R u120 Z2908 120)⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u101 Z2307 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z768,Z1650,Z2487,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,(R u101 Z1898 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z361 71),(R Z4012 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1158 71),Z2170,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z574 74),(R Z4115 u106 106),(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1389 u95 95),Z2370,(R (R Z3313 u124 124) u126 126)⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),Z2548,Z3647⟩⟩,⟨⟨⟨Z179,Z3952,Z179,Z179⟩,Z982,(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4036,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u120 Z1215 120),Z2223,(R u57 Z3011 57)⟩,⟨⟨(R u93 Z644 93),Z4141,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1444 u124 124),Z2409,Z3384⟩,⟨(R u65 Z840 65),Z1757,Z2594,Z3750⟩⟩,⟨⟨⟨Z290,(R Z3972 u14 14),Z290,Z290⟩,Z1020,Z2022,Z2845⟩,⟨⟨(R (R u74 Z492 74) u106 106),(R Z4070 u106 106),(R (R u74 Z492 74) u106 106),(R (R u74 Z492 74) u106 106)⟩,(R u57 Z1245 57),(R u60 Z2240 60),(R u57 Z3117 57)⟩,⟨(R u7 Z716 7),Z1562,(R (R Z2459 u64 64) u176 176),Z3495⟩,⟨(R Z885 u22 22),Z1822,Z2642,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
