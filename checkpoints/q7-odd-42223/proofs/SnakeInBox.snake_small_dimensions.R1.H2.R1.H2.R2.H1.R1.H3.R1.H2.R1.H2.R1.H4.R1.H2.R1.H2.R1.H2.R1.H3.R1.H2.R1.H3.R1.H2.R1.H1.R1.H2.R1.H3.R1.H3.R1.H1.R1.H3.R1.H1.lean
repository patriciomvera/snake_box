import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14228488236) (lf 286725) (lf 286725)) (lf 1368103) (lf 3837319128084159954952) (lf 17248936169)) (node (node (lf 918828892453707908) (lf 15436734566) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 119311307415701) (lf 17114816731)) (node (lf 100615582834835) (lf 12550856883) (lf 140202833862875) (lf 3244321)) (node (lf 1318945) (lf 69823216672815) (lf 9076870068535266394310) (lf 12483354682))) (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 5436448837) (lf 1007699)) (node (node (lf 2214731785) (lf 139653278580836) (lf 2214731785) (lf 2214731785)) (lf 4228243499) (lf 1777753) (lf 572024230268092478)) (node (lf 84122774184073) (lf 531458844581576742) (lf 123709622460577) (lf 3244351)) (node (lf 123708011454623) (lf 140200551866551) (lf 15638257893) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 468400752277372936) (lf 1695823) (lf 2056403)) (node (lf 1812111379) (lf 26941189365801) (lf 6241869851) (lf 3162371)) (node (lf 120407194837147) (lf 106115288604825) (lf 15369789603) (lf 3178833)) (node (lf 2886000675) (lf 17248559295) (lf 9224444023324234498218) (lf 12886179904))) (node (node (node (lf 92918464454789) (lf 1695816) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 14027432081) (lf 7986798647)) (node (lf 86321931657349) (lf 12953460909) (lf 123709890928845) (lf 3211535)) (node (lf 2080595991) (lf 12886311068) (lf 9003074085041039229124) (lf 3309923)) (node (lf 6778331173) (lf 125908377182341) (lf 1957999) (lf 11274879016)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1486246157188972620) (lf 17248919785)) (node (node (lf 1216014783430770704) (lf 15034122336) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 59926672416805) (lf 9003002018649834406036) (lf 8255283293)) (node (lf 819742003801809030) (lf 12550824083) (lf 1008928926708908190) (lf 3211559)) (node (lf 35736342700049) (lf 96114251522628260181950494) (lf 9076870068535266164902) (lf 1105999))) (node (node (node (lf 4630683653) (lf 12482838586) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 7315497029) (lf 679987)) (node (lf 5436088337) (lf 7449600047) (lf 5973401673) (lf 140203773386943)) (node (lf 119307280507017) (lf 100617327796375) (lf 9445746397716005126304) (lf 3178821)) (node (lf 106113677893777) (lf 140200551833759) (lf 128108541542568) (lf 10201194520))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 909391) (lf 1728691)) (node (lf 3422740499) (lf 26941055115281) (lf 16846151899) (lf 3252619)) (node (lf 102815008776339) (lf 105565532782744) (lf 8634112179769926238370) (lf 3277139)) (node (lf 11476983971) (lf 1614019) (lf 7315693645) (lf 1695900))) (node (node (node (lf 756683911430455428) (lf 15301640264) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994736874783114616866) (lf 6107619411) (lf 16577781943)) (node (lf 702645114753925252) (lf 11879653521) (lf 1008927827197264028) (lf 3326223)) (node (lf 6375596055) (lf 35738356244511) (lf 9003074083391570215076) (lf 3244399)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 13503584176538449985582) (lf 11274993704)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 10846928735012546469922) (lf 1925325) (lf 1071986469257216176)) (node (node (lf 1695889) (lf 15033172054) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 52232641470535) (lf 8188166236)) (node (lf 13745439023113) (lf 3355738132) (lf 53332555735073) (lf 3162411)) (node (lf 10625612834976808763408) (lf 140200686117051) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 12482953274) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 14027432133) (lf 2007267)) (node (lf 11879456905) (lf 11745452199) (lf 6510288921) (lf 9445881521099197104318)) (node (lf 7969822190145161576596) (lf 9076653869361651925158) (lf 6913040483) (lf 3227975)) (node (lf 123705863905425) (lf 1581121) (lf 8255283307) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 1958095) (lf 1040503)) (node (lf 7748434236364146507923) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 3350935)) (node (lf 981886983952629915) (lf 549471593488007194) (lf 59930162274341) (lf 3277149)) (node (lf 24741763391523) (lf 1613893) (lf 15906726117) (lf 15302099044))) (node (node (node (lf 95117487743109) (lf 1736911) (lf 95117487743109) (lf 95117487743109)) (lf 129205167038635) (lf 14698586323) (lf 1007723)) (node (lf 30238650343447) (lf 450611) (lf 69825498701911) (lf 3211543)) (node (lf 12819112095) (lf 69823350956087) (lf 61029808365639) (lf 3252619)) (node (lf 95119098552453) (lf 1468229559387799623) (lf 17114718439) (lf 139649252048936)))) (node (node (node (node (lf 873787397950718084) (lf 14228570166) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 1925315) (lf 1007735)) (node (node (lf 1695919) (lf 125359358771296) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 4353854988144777773126) (lf 69826438225983)) (node (lf 396334361072549908) (lf 34638307680279) (lf 436899747296051232) (lf 3260721)) (node (lf 106113677910173) (lf 140200686117039) (lf 57731273269289) (lf 10470227992))) (node (node (node (lf 11074183301) (lf 139650460008506) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 13758931085) (lf 2023651)) (node (lf 14027202705) (lf 16040452263) (lf 15034163352) (lf 17249067201)) (node (lf 1269787) (lf 9076653868811560468630) (lf 6913024035) (lf 3244363)) (node (lf 1335331) (lf 35738289045536) (lf 7449960491) (lf 11275567144))) (node (node (node (lf 9740061028098951421956) (lf 15302418532) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8560118009301034123428) (lf 53331750363153) (lf 8523800679)) (node (lf 1243006692703223812) (lf 11879702697) (lf 1567305453124927564) (lf 3326217)) (node (lf 2214846491) (lf 12550774941) (lf 486445941139210276) (lf 3277151)) (node (lf 3020234789) (lf 1459221259681832964) (lf 15906676909) (lf 100066832859176))) (node (node (node (lf 112711552835717) (lf 15034081376) (lf 112711552835717) (lf 112711552835717)) (lf 1053937981860438178) (lf 121510330785989) (lf 8523833435)) (node (lf 47832447049751) (lf 3959873587) (lf 69825364418591) (lf 3195163)) (node (lf 14966579355) (lf 34638576148511) (lf 4353900032388126785574) (lf 1278087)) (node (lf 774711505958748292) (lf 3837319128084159971396) (lf 140203773452463) (lf 13087637548))))) (node (node (node (node (node (lf 286739) (lf 11543429164) (lf 286739) (lf 286739)) (lf 30239321546787) (lf 647245) (lf 16040927441)) (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 26941055131685) (lf 134704738771093) (lf 17114816699)) (node (lf 100615985504407) (lf 12282388643) (lf 123710025195679) (lf 3277089)) (node (lf 35736342749209) (lf 69823216672799) (lf 9076870068535266394278) (lf 12886007872))) (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 100617059360931) (lf 6241787981) (lf 1007667)) (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (lf 7449468971) (lf 53332287348809) (lf 572022031244836926)) (node (lf 101715094462613) (lf 531458844581576726) (lf 9445746397716005191888) (lf 3277119)) (node (lf 88521223381137) (lf 140200551866543) (lf 128108608659625) (lf 105563317338136))) (node (node (node (lf 1237127) (lf 14228652096) (lf 1237127) (lf 1237127)) (lf 468400752277356552) (lf 663631) (lf 2056371)) (node (lf 3422724115) (lf 35737416622125) (lf 6376087579) (lf 3187075)) (node (lf 102814874558611) (lf 105565532897448) (lf 15772475619) (lf 3244369)) (node (lf 11208532131) (lf 141300197744817) (lf 1941613) (lf 1597596))) (node (node (node (lf 92919001325701) (lf 1736776) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 15101206673) (lf 7986667575)) (node (lf 117108525703317) (lf 11879686289) (lf 123709890928797) (lf 3244303)) (node (lf 4228112411) (lf 1564735) (lf 9003074085041039229092) (lf 3178861)) (node (lf 3020201989) (lf 954875284410613892) (lf 69826438324327) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 1695949) (lf 17248886993)) (node (node (lf 1187975) (lf 15302557796) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 9002984002601856041108) (lf 8188166236)) (node (lf 819742003734659206) (lf 3422855189) (lf 1144036915530023070) (lf 3227943)) (node (lf 53328528744465) (lf 106115691405495) (lf 9076870067985174806694) (lf 1695879))) (node (node (node (lf 4630814725) (lf 12482895930) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 7315628109) (lf 549504032302579762)) (node (lf 5436219409) (lf 11879702699) (lf 48934106505241) (lf 9445881521099734106334)) (node (lf 119307280490633) (lf 105015642742935) (lf 9445746397715736690848) (lf 3227973)) (node (lf 123705863938193) (lf 7084410014100092207262) (lf 1925227) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 1712335) (lf 9224480056518695862450)) (node (lf 5570224147) (lf 35737416605713) (lf 14967070875) (lf 3285391)) (node (lf 120407194820755) (lf 1531963) (lf 1876069) (lf 3342675)) (node (lf 15235113123) (lf 1630403) (lf 7315693613) (lf 1736860))) (node (node (node (lf 756688309476966532) (lf 15435874376) (lf 756688309476966532) (lf 756688309476966532)) (lf 96218878664867) (lf 5839151123) (lf 139654554501302)) (node (lf 1237015) (lf 12953460881) (lf 1826911) (lf 3178773)) (node (lf 6375858207) (lf 69823350956091) (lf 9003074085041038983332) (lf 3285391)) (node (lf 95119098552483) (lf 56630687899719) (lf 16040943847) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 12214403126) (lf 1335443) (lf 1335443)) (lf 10847144907794660253730) (lf 1794255) (lf 1153052362329948336)) (node (node (lf 1302663) (lf 15301640278) (lf 1302663) (lf 1302663)) (lf 11611185293) (lf 52232641470487) (lf 884828)) (node (lf 48929945346069) (lf 3355738132) (lf 436900847076180048) (lf 3309867)) (node (lf 10625756950164884619280) (lf 106115691372719) (lf 57731273498665) (lf 15301927012))) (node (node (node (lf 10000375941) (lf 123157785346106) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 15906513101) (lf 2007251)) (node (lf 14026940553) (lf 12819226795) (lf 5973286937) (lf 9445881518900173848766)) (node (lf 7969822186296669536392) (lf 9076653869361651925142) (lf 7181475939) (lf 3342663)) (node (lf 123708011454617) (lf 35738356162593) (lf 7315742763) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 1736899) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289445) (lf 1712209) (lf 974951)) (node (lf 1220629) (lf 97318524526761) (lf 1810525) (lf 3178761)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 486445941139456068) (lf 3342685)) (node (lf 2751766563) (lf 55530505183301) (lf 15906726061) (lf 15436316774))) (node (node (node (lf 95118293082253) (lf 704591) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 14295916691) (lf 1007707)) (node (lf 47830836387863) (lf 483379) (lf 53332690001951) (lf 3227927)) (node (lf 14966595743) (lf 69823350956079) (lf 61029808136231) (lf 3187075)) (node (lf 125905692598437) (lf 113263053914246) (lf 16040911023) (lf 100067101294636)))) (node (node (node (node (lf 1089541) (lf 12214517814) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 1925339) (lf 974947)) (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 4353854988144777773078) (lf 572024230805094494)) (node (lf 396330512580509704) (lf 30239992635415) (lf 123710025212113) (lf 3309873)) (node (lf 123705863954589) (lf 140200686117023) (lf 7047258185) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (lf 216195324652584968) (lf 15906611405) (lf 2023635)) (node (lf 7674638256168252833928) (lf 16040583343) (lf 1794139) (lf 141304358772929)) (node (lf 1270064574955216914) (lf 106115288719529) (lf 13060772241828668530722) (lf 3260747)) (node (lf 2617548835) (lf 4362469408) (lf 16040960235) (lf 11544002604))) (node (node (node (lf 9740205143287027277828) (lf 15436636262) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 8523800663)) (node (lf 86321931657363) (lf 12953460911) (lf 123709890978005) (lf 3178765)) (node (lf 2214846487) (lf 12953428125) (lf 130307497681093) (lf 3318163)) (node (lf 24741763391493) (lf 1459221259950268420) (lf 15906480301) (lf 102265856147496))) (node (node (node (lf 112711552966797) (lf 15301640271) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430763) (lf 121510330785941) (lf 8523833403)) (node (lf 10256632915856673923090) (lf 3691405347) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 12819095703) (lf 69823216705591) (lf 4353927054535982366758) (lf 11275395112)) (node (lf 1026915284316102818) (lf 3246987285079943315464) (lf 9372022478413690945710) (lf 11543314476))))) (node (node (node (node (node (lf 141839281831940) (lf 123156845821996) (lf 141839281831940) (lf 141839281831940)) (lf 56627600613411) (lf 745549) (lf 16040927409)) (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 59926672416811) (lf 9003002018649834406084) (lf 16846250171)) (node (lf 100615985488019) (lf 12282388627) (lf 140202833862815) (lf 3178789)) (node (lf 53328528793625) (lf 96111964126363120197550110) (lf 8781695141208057757862) (lf 1597575))) (node (node (node (lf 1409392645) (lf 105565599039546) (lf 1409392645) (lf 1409392645)) (lf 127005875298467) (lf 7315529805) (lf 811091)) (node (lf 5435957257) (lf 4228243495) (lf 6510288983) (lf 141304358887615)) (node (lf 88520954929289) (lf 531454995955236886) (lf 8302034753247350751392) (lf 3326271)) (node (lf 106113677893785) (lf 140200551866527) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 1368199) (lf 12885606464) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 647239) (lf 1859795)) (node (lf 5570207763) (lf 35737416622121) (lf 14967087323) (lf 3195139)) (node (lf 120407060603027) (lf 105565532897432) (lf 15504007331) (lf 3342673)) (node (lf 11476967587) (lf 17248559281) (lf 7315742821) (lf 1278024))) (node (node (node (lf 92919001391241) (lf 704584) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 1008921229322190992) (lf 17114783975)) (node (lf 117108257235077) (lf 106114751733905) (lf 123709890863261) (lf 3260687)) (node (lf 6375596059) (lf 35738356244535) (lf 8707908163813707907236) (lf 3244397)) (node (lf 6778363941) (lf 1026932878448541828) (lf 69826438291503) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 1679555) (lf 1153052362330144976)) (node (node (lf 1302673) (lf 15436775526) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 9003002017000365523092) (lf 999532)) (node (lf 1253401) (lf 409636) (lf 1843297) (lf 3309863)) (node (lf 53330676293657) (lf 106115691405487) (lf 1908841) (lf 1736839))) (node (node (node (lf 10000343173) (lf 13893058618) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 6241755149) (lf 2023669)) (node (lf 9731940489) (lf 11879702695) (lf 5973401625) (lf 9445881521099734106302)) (node (lf 6789122479188201341064) (lf 135801968320663) (lf 9445746396616225063072) (lf 3342661)) (node (lf 123708011454621) (lf 9371810785588751483038) (lf 7449976939) (lf 14228324376))) (node (node (node (lf 40133852209157) (lf 139650862661696) (lf 40133852209157) (lf 40133852209157)) (lf 128105521160359) (lf 1695943) (lf 16443547861)) (node (lf 10134659219) (lf 35737416572945) (lf 14698569883) (lf 3293443)) (node (lf 120409073868947) (lf 549473243359494186) (lf 59930162520101) (lf 3178845)) (node (lf 8338730055520019054755) (lf 1728707) (lf 7315497005) (lf 1278038))) (node (node (node (lf 1207006482650996740) (lf 17046683720) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 102815948431523) (lf 6107586579) (lf 2056315)) (node (lf 30238247673875) (lf 7084346957107568115856) (lf 53332690034775) (lf 3227925)) (node (lf 10805829787) (lf 35738356211759) (lf 1892455) (lf 3309935)) (node (lf 125905424130211) (lf 1468220762757857351) (lf 17114718443) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 10847144912193109418018) (lf 1925327) (lf 1153052362061512880)) (node (node (lf 1433735) (lf 15435874390) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 47834326425623) (lf 2089087)) (node (lf 18143619768329) (lf 294932) (lf 436900847076180000) (lf 3178801)) (node (lf 10625756967207516225552) (lf 106115691372703) (lf 7047274569) (lf 15436144742))) (node (node (node (lf 11074117765) (lf 125356808634426) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 14832738501) (lf 2007219)) (node (lf 11879587985) (lf 16040452267) (lf 123709622493337) (lf 9408965512754617893054)) (node (lf 7969822190145161576584) (lf 9076626847213796245654) (lf 6778806307) (lf 3162443)) (node (lf 123708011454609) (lf 4362584112) (lf 7449960547) (lf 126454038577176))) (node (node (node (lf 40134926016521) (lf 1597526) (lf 40134926016521) (lf 40134926016521)) (lf 128104447385737) (lf 53331750395977) (lf 974935)) (node (lf 1677893651) (lf 11879702701) (lf 6510321755) (lf 3211529)) (node (lf 10537312397) (lf 12953542829) (lf 486445941139456036) (lf 3211615)) (node (lf 3020202019) (lf 55530236715013) (lf 130307900350637) (lf 17046929534))) (node (node (node (lf 112711552868493) (lf 1695830) (lf 112711552868493) (lf 112711552868493)) (lf 129205167022243) (lf 119311307530437) (lf 1007675)) (node (lf 47832447000599) (lf 417827) (lf 69825498701855) (lf 3277079)) (node (lf 10671579287) (lf 69823350956063) (lf 4353927054535982596166) (lf 3219847)) (node (lf 125905424130181) (lf 44535120453701) (lf 17114718383) (lf 102266124582956)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 1053962173398220994) (lf 974899)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 4353827965996922093590) (lf 572024230805094462)) (node (lf 396334361072549896) (lf 34638307581975) (lf 123710025179345) (lf 3326257)) (node (lf 106113677910169) (lf 105015911309487) (lf 7047258153) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 12885491776) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 14832738445) (lf 2023603)) (node (lf 1204243) (lf 8781505959783715651750) (lf 6376104027) (lf 17248821441)) (node (lf 87421711769747) (lf 106115288719513) (lf 15504023779) (lf 3293515)) (node (lf 2885984291) (lf 12953575609) (lf 16040943787) (lf 12215091254))) (node (node (node (lf 9740205152083120300036) (lf 17047249022) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8560118005452542083208) (lf 12396644407632502292496) (lf 8523800631)) (node (lf 117108257235091) (lf 97318390276241) (lf 123709890977949) (lf 3195149)) (node (lf 4228128799) (lf 12886425772) (lf 128108474179749) (lf 3342687)) (node (lf 55528357437477) (lf 125908377247941) (lf 130307497500845) (lf 105564391079976))) (node (node (node (lf 918820095555379332) (lf 15302516836) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944578930204834) (lf 117112149942421) (lf 8255266875)) (node (lf 10256777044239291965458) (lf 3691405331) (lf 105785658228184424664121374) (lf 3326235)) (node (lf 14966841503) (lf 69823216705583) (lf 4353927053985891008550) (lf 11543830572)) (node (lf 1026915284114751620) (lf 3837319124235667931144) (lf 16040960209) (lf 11543371820))))) (node (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 876635) (lf 16040730801)) (node (node (lf 385055) (lf 1736790) (lf 385055) (lf 385055)) (lf 59926403964965) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 711652314142883974) (lf 12550824099) (lf 140202699612319) (lf 3227941)) (node (lf 53330676293663) (lf 96114251527134608856825886) (lf 9076843046387410583718) (lf 1105992))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 6241755205) (lf 811059)) (node (lf 3288604689) (lf 7449468967) (lf 53332287348761) (lf 140204578824415)) (node (lf 119307817394327) (lf 531458844581478422) (lf 9445746397716005191840) (lf 3350935)) (node (lf 123705863938201) (lf 140200551833775) (lf 15638241449) (lf 10201137176))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 778319) (lf 1859763)) (node (lf 1812127763) (lf 35737416605737) (lf 14967070931) (lf 3227907)) (node (lf 120409073885339) (lf 101717040758936) (lf 15772442787) (lf 3227987)) (node (lf 12013838499) (lf 9445602264933327044768) (lf 7315742765) (lf 1278031))) (node (node (node (lf 684626317392527492) (lf 15033172040) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831877675) (lf 1728595) (lf 17114783927)) (node (lf 117108525670533) (lf 12953460905) (lf 121510330736797) (lf 3293455)) (node (lf 4228112407) (lf 35738356244527) (lf 9003056068993060733092) (lf 3211631)) (node (lf 6778298373) (lf 1026937276495052932) (lf 13503516619794991923246) (lf 14228455464)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1794253) (lf 1153052362330144944)) (node (node (lf 1433745) (lf 17047388286) (lf 1433745) (lf 1433745)) (lf 486415151055323148) (lf 9003002018649834291348) (lf 999516)) (node (lf 18143619768341) (lf 409620) (lf 53332690051105) (lf 3326247)) (node (lf 53330676293649) (lf 106115691405471) (lf 7047274597) (lf 1106006))) (node (node (node (lf 11074084997) (lf 14228602938) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 7315496973) (lf 2056437)) (node (lf 10805715081) (lf 12819243183) (lf 6510288969) (lf 9445881521099733975230)) (node (lf 7969714099905612644488) (lf 7010591510958326464662) (lf 1859683) (lf 3211591)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 7315742819) (lf 10201251864))) (node (node (node (lf 40134925950981) (lf 1597512) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402121) (lf 1827023) (lf 2023543)) (node (lf 10403111059) (lf 11215841098488869093392) (lf 16846119067) (lf 3326211)) (node (lf 981871590655615122) (lf 549473243359494170) (lf 59930430971941) (lf 3244381)) (node (lf 1351717) (lf 1859779) (lf 13429720636300764741676) (lf 15033663584))) (node (node (node (lf 86321394720901) (lf 1736783) (lf 86321394720901) (lf 86321394720901)) (lf 129204227498147) (lf 1522266157846519826) (lf 1040507)) (node (lf 47830433718291) (lf 1466419) (lf 69825498701915) (lf 3326229)) (node (lf 10805829783) (lf 35738356211743) (lf 61029942616135) (lf 3342703)) (node (lf 125905692565667) (lf 1468229558850879559) (lf 16040943791) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 96218610196643) (lf 1794243) (lf 1153051262549885104)) (node (node (lf 1433759) (lf 17046683734) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 52232641372183) (lf 69827243663423)) (node (lf 18143619751945) (lf 1499191) (lf 436900846807679008) (lf 3244337)) (node (lf 88521357631641) (lf 140200686117047) (lf 7047274537) (lf 17046757502))) (node (node (node (lf 13221601413) (lf 126456320278586) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 15906480325) (lf 2056439)) (node (lf 14027071633) (lf 12819226791) (lf 15034163412) (lf 17249067233)) (node (lf 7969822190145161560200) (lf 9076653869361651826838) (lf 7181492323) (lf 3195211)) (node (lf 8265006124671624773776) (lf 4362584096) (lf 8255299691) (lf 139648178307096))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 53331750395921) (lf 974903)) (node (lf 1677893637) (lf 106114751783081) (lf 6510321741) (lf 3227913)) (node (lf 8117288054694580748428) (lf 12953542813) (lf 468429893160960036) (lf 3244383)) (node (lf 6778298403) (lf 1459208065542299652) (lf 15906676941) (lf 94569274638376))) (node (node (node (lf 95118293049477) (lf 15033172047) (lf 95118293049477) (lf 95118293049477)) (lf 837765199746654370) (lf 119311307530389) (lf 8523833451)) (node (lf 47832446984211) (lf 417811) (lf 69825364451415) (lf 3326231)) (node (lf 12819095707) (lf 34638576148527) (lf 4353927054535982596134) (lf 10201653272)) (node (lf 125905692565637) (lf 40136939708425) (lf 140203773485287) (lf 105564659515436)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1679437) (lf 1007715)) (node (node (lf 2214731789) (lf 126459138850916) (lf 2214731789) (lf 2214731789)) (lf 7449485359) (lf 4353854988144777674774) (lf 572024230804963390)) (node (lf 396334361072533512) (lf 279253416822489110) (lf 141302345441489) (lf 3211583)) (node (lf 123705863954585) (lf 105015911309471) (lf 7047028777) (lf 100065759117336))) (node (node (node (lf 7231862348606289805445) (lf 12885549120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468396903785332744) (lf 8707854109071898083468) (lf 2056419)) (node (lf 1543675923) (lf 1450033) (lf 6241869907) (lf 141304291655872)) (node (lf 102815008792731) (lf 101717107875993) (lf 15772459235) (lf 3342667)) (node (lf 6644080675) (lf 12953575601) (lf 15772442795) (lf 12483526714))) (node (node (node (lf 84122371432581) (lf 647240) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 15101206733) (lf 7986798679)) (node (lf 117108525670547) (lf 11879686313) (lf 121510733455517) (lf 3162383)) (node (lf 6375612447) (lf 12483657884) (lf 130307497435301) (lf 3228003)) (node (lf 2751766533) (lf 117111747289221) (lf 1067481769849749676) (lf 13087604776))) (node (node (node (lf 918828891648401540) (lf 15435874383) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064422562) (lf 134704738771141) (lf 17114816747)) (node (lf 87421443301523) (lf 3959840803) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 135805726941351) (lf 12214919222)) (node (lf 1026915284316102788) (lf 3837319128084159971336) (lf 16040960177) (lf 13892943916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229640d84a51039 0x229e25284af10c9 0x229c44884a910cd 0x221c25288889153) (w 0x129425887ae9157 0x126c3148322915b 0x3e4279836f115f 0x3d4253849c9163)) (q (w 0x189c19048b38cc6 0x6245ac20b0aee 0x71413c84198832 0x1694110825e916f) (w 0x6ac0cd809a9173 0x1b7c3b987149177 0x1a3245ec089059e 0x1b4436748bf8cea))) (q (q (w 0xba430a46cf800a 0xafc1da48c188c6 0x9840e1822c9187 0x170c34648c584be) (w 0x1b1c3b88738918f 0xc3a464c0050812 0xbcc18648cb85e2 0x1b1e36486c6919b)) (q (w 0xe8440946c9800a 0x233e17982f11052 0x22436287750dc1 0x2cc30b48d1800a) (w 0x234e2d382e904c2 0x14c446ac1dd0aa9 0x2366231852891af 0xc3a46dc18d076d)))) (q (q (q (w 0x78418648dd85e6 0xba4032825e91bf 0x238e2ec856291c3 0x231245ac6611169) (w 0xe6c173809b00ca 0x73c18648c58682 0x239e105832091cb 0xc32474c1c90459)) (q (w 0x76418648eb83ca 0x1fec1ad87c491db 0x22436886e891df 0x96a478c7330dd3) (w 0x134c34948f38166 0x169c43448f58b86 0x15dc313832491ef 0x1dcc36948f98cc2))) (q (q (w 0x23ee044805d0dbe 0x23f6173819d078d 0x21aa462c3971189 0x73c13048ff8b2e) (w 0x11cc2444901861a 0x12b4432490381ba 0x241e1058576920b 0x1452484c17709a1)) (q (w 0x168c2c1490b89e2 0xdc41da490d8a7a 0x191423a8566921f 0xcd40bd81069223) (w 0x1dd439b49138662 0x245604484090dc2 0x1f8248bc179029d 0xb9c30748f791ee))))) (q (q (q (q (w 0x209c3c080189233 0x246e23980d0904f 0x24763c688710135 0x1fda429c8530031) (w 0x1be248fc2df05ce 0x11c424446f98eea 0x97c0e181fc9243 0xb5c04d492384c2)) (q (w 0xb5c10e825e924b 0x24a61c9832e924f 0xabc495c1710135 0x864181832e925b) (w 0x24c631e8336925f 0x24a610e89290726 0xc421c7c38f0135 0x199c356493385e2))) (q (q (w 0x163c2ab4935872e 0x85c12d49378a62 0x24ee33a868e9273 0x24f633785cb0d19) (w 0x97249fc68306a5 0xea419949418442 0x14f42b049438cce 0x251e0f6825c928b)) (q (w 0x252616f81f304c1 0xcca4a5c21d0135 0x70c130494d8716 0xe6c04d494f84be) (w 0x191424449518732 0x25562e5869292a7 0x255e10e839d065d 0x1a7a4acc3a10665)))) (q (q (q (w 0xe341c7495b89e2 0x1024368873e871b 0x69c097438f8dee 0x257600f83148da3) (w 0x257e1d183a50135 0x10224b0c6670665 0x50c48d49638e6e 0x259e06f848c92cb)) (q (w 0xc8a4b4c6230d1d 0x1a7a4b5c65d06f6 0xd324b6c61d0c46 0x1864350496f8cf6) (w 0x2941fc46a18d46 0x16d42a946a387fa 0x19bc34645b58b5a 0x25ce3ba86c492e3))) (q (q (w 0x10224bac5310aa9 0x26a361c6c30e6a 0x1ab24bbc2eb05b6 0x25ee2c089798c7e) (w 0x25f62f882210b05 0x15824bfc2210b0d 0x26a4c0c5d10a7e 0x6041db498385b2)) (q (w 0x1af40d9852c930b 0x17ac2a18580930f 0x7d41f085669313 0x1dcc375498b8c9a) (w 0x1bae00280d90d82 0x2636372876b0e45 0xf1a4c7c0890712 0x26460d782e50682)))))) (q (q (q (q (q (w 0x7ee0fd800b03fd 0x7fe1058599047d 0xd4c2388175029d 0x187c346414f8c96) (w 0x9624cac5551327 0x198447349978b46 0x10dc01883e291cf 0x7d412e85630ace)) (q (w 0xbcc47649999316 0x26760ba81529337 0x267e15881c904fd 0xdde10383770641) (w 0x1b2e20486cb0e75 0x76c121473b8ea2 0x268e1ee85689343 0x95a4d2c2190661))) (q (q (w 0x73c4664125824a 0x26a62d18562934f 0x47a4d5c6531145 0xd8c19849ad80ae) (w 0x2676067899c935f 0x10224d8c2010479 0xd9447349b38e72 0x16842b149b585f2)) (q (w 0x26e61638242936f 0x54a4ddc2210661 0x784466417982f2 0x26fe0f288cc937b) (w 0xc3a4e0c2c70775 0x15d24e1c48d01a6 0x1b8404449c58a62 0x271e07187d48dc3)))) (q (q (q (w 0xc8a4e4c3eb0af1 0x24ca4e5c0f50cc6 0x3b446849cd83c2 0xbc418649cf81e2) (w 0x14dc29c88c893a3 0x121c319848e93a7 0xccc15b892a890f 0x11641ff448f866a)) (q (w 0xccc12583389257 0x275617883248497 0x10224ebc2010671 0x12e4243473f8e7e) (w 0x276e21e807c93b3 0x1602494c33b1251 0x1b5a4eec6650be2 0x3ac24e46d78ee2))) (q (q (w 0x27861b1832093bf 0x1262395c7710e55 0x1b0400249e38c4a 0x19bc34f49e58ee6) (w 0x11a4276849893cf 0x18b4318897e93d3 0x27ae4b4830e92ff 0x9e24f6c26d0399)) (q (w 0x14fc2fd45bd8b7a 0x158c40f49ef8a7a 0x27c631c862d0cce 0xf1a3c0c7810135) (w 0x27d619d89f385ce 0x1a3a4fbc53d13b9 0x266c41949f98cde 0x27f64b488ec93f7))))) (q (q (q (q (w 0x15924ffc9690619 0x18522b2c56b0c62 0x1ac22b5c4510896 0x2ea358c6b30c6e) (w 0xea404d46b380ca 0xb944924a01874e 0x280e4cd87a0924b 0x1f82502c1d913a1)) (q (w 0x16543f748ff91fe 0x1ef247fc8ff0b3e 0x2032503c80d06ae 0x1f643de899b06ae) (w 0x7940ec87ec9413 0x1ac41b188e69417 0x113c40b87e51102 0xbcc5034a0d88a2))) (q (q (w 0x283e1868a0785e2 0x28461ca83930135 0x26aa509c0eb0935 0x178434e49ab8ca2) (w 0x34c18a4a1586c6 0x28661ab87d4942f 0x252a50dc5a70ac9 0x252e19983310206)) (q (w 0x278250ec4d313f1 0x1d942e749e18402 0x28860e789d0943f 0x184a511c2f111bd) (w 0xbc41904a258bb6 0x20e42788830944f 0x195c40d4a299066 0xbc44734a2b8caa)))) (q (q (q (w 0x28be0f08806945b 0x15e24bdc5f112f5 0xc7424e4a31892e 0x1b963b586e49467) (w 0x26361c3898d0111 0x1ab251ac049025d 0x7cc2b24a378bee 0x1dcc37f4a398bb2)) (q (w 0x2240c886ff8dbe 0x1bfe37f80889477 0x28f635c85f10c1d 0x245251fc5d90ac9) (w 0x4ba520c4f909ee 0xe44358499d933a 0x29161ab87f69487 0x1702523c5ed0d59))) (q (q (w 0x1e02524c6450c82 0x199c19c4781905a 0x292e02180450f2e 0x202526c6430d5d) (w 0x1acc09b843d0066 0x1dac381403380ca 0x1dd43b347038e32 0x1c6620485e70e6e)) (q (w 0x4ec00286c70df5 0xb8c16a809a8d8f 0xd6446e88248e6f 0x1dcc3b185ce8ed7) (w 0x1c1239ac4090e6a 0x140f486c10ee6 0x293e337868a8d83 0x24b2528c5410399))))))) (q (q (q (q (q (q (w 0x17842bb40b5816a 0x1ce43b8875e925b 0x8fa39cc4090a76 0x18412b4a538416) (w 0x1b16362800494ab 0x295e31c862d0ad1 0xbdc17a81df0d91 0x199c34186b494b3)) (q (w 0x144b986f094b7 0x1b96372808892e7 0xf1a52ec5310aed 0x16f252fc3970d72) (w 0x10403542b5856a 0x16f622885fa80d7 0x14221f9c3cb07e5 0x113c2854509889e))) (q (q (w 0x15261e785488a17 0xf921f3c3c907cd 0x11411643e58792 0x8a60228228845b) (w 0x23a2115c0450455 0x10c08445fb8562 0x42e021810a8213 0x1192083c043020d)) (q (w 0x10403344658896 0x1a6020806880cf 0x296a1f1c3c907c5 0x11444f748e98742) (w 0x1176221845c93df 0x13ea27ec44709f9 0x111c27f44fb888e 0x179e22485e689ff)))) (q (q (q (w 0x17a222dc44308b5 0xcec49345e98892 0x25262d38948924f 0x255a4b5c2f912d5) (w 0x163c4ba49578602 0x23f61a088fc92eb 0x1c6246bc59311ad 0x198c45847198892)) (q (w 0x266600689989163 0x124a5c33f1295 0x1b8c04440058d9a 0x1b7e36f80888d9b) (w 0x1022044c6e70111 0x1d2423744098e7a 0x1b9e3a5846e8dc7 0x14ea237c74708dd))) (q (q (w 0x1d8429d473d8ebe 0x1c463b987108a77 0x1b7236fc7730dbd 0x1dd436246dd8eea) (w 0x1d1e3ba89628d8b 0x1bb2398c7710e61 0x1dc437946ed8ee2 0x1c1e3b887068de7)) (q (w 0x11ba385c7710e15 0x1dc439e446f8ee2 0x163ad80048e7b 0x1022044c75b0111) (w 0x1c9c36c44098eb6 0x1bbe39386ee8db3 0x1bf237bc7270ded 0x1c9c38746fd8e4e))))) (q (q (q (q (w 0x1c76393871c8e1f 0x62392c7270e49 0xf2400c43cf879e 0x103620680188793) (w 0x621e6c3cd0031 0x105c00c43cb8796 0x1c9e4288018882f 0x623a4c84f0031)) (q (w 0x1f7c00c474b8ff2 0x1d7e42e80188eb7 0x623b0c8590031 0x216c00c47718f86) (w 0x1dd642a80188ee7 0x623e1c83b0031 0x1e9400c47df9022 0x6642b80188f4b))) (q (q (w 0x107200ac0150839 0x5c20e400d801a 0x10763c2841c802f 0xfba1f6c44507d9) (w 0x11141f843ef888a 0xfce22683f287e3 0xf2a2fdc0450bf5 0x1e2439343cb808e)) (q (w 0x10763c5841c8e4f 0x1d2a3a4c7870e91 0x1dec3ad474b8efa 0x1d7e3cb875e8eb7) (w 0x1dc23b0c7930ec1 0x1e543b947718ef2 0x1dd63c787748ee7 0x1f0a3bcc78d10a5)))) (q (q (q (w 0x1dfc3ef47858f06 0x1e363bb87a48f17 0x231200cc7910031 0x17240f447a58732) (w 0x279436487051366 0x1f0e1e4848c8e0b 0x1f7e31a8649060e 0x105a3fcc0150ef1)) (q (w 0x18e42c44811829a 0xbc419145858b0a 0x1ee40f087d08b13 0x18d4324848c9077) (w 0x2146085812c909f 0x11cc07f814901a1 0xc2448d48538612 0x215e326856890ab))) (q (q (w 0x123242cc0610175 0x1b2221dc43b086e 0x105a42dc2f505ee 0x24fa42ec309060e) (w 0x192a462c3010742 0x1eba49fc64d0a7e 0x1e9a4b1c4a90966 0x21b2482c963120a)) (q (w 0x296e3db89638966 0x298644e84a5112d 0x1ec2531c68709a1 0x22b64568891095a) (w 0x1e34532c4ad0ee9 0x2184257887894cf 0x255c032809a94d3 0x3740808853025a)))))) (q (q (q (q (q (w 0x19416e825694d7 0xcc4081839d0136 0x8640e68639066a 0x29b6180826d03d6) (w 0x23424a9c63112a5 0x1adc30b4a6f8e4e 0x1adc2964a7188c6 0x19042444a7388c6)) (q (w 0x33c0854a758c5e 0x19741904a7782ea 0x158c21b83e294f3 0x23c41f84a7b8ace) (w 0x74411f48f1888a 0x1d6427d4a7d8406 0x1fe600b87f889f7 0x29fe00b80150ee1))) (q (q (w 0x2a0600b8015104d 0x1d2a541c2c70769 0x9a2542c015002e 0x16e4002c0050e26) (w 0x2a1e075896a8e27 0x5c00a800d0f09 0x2a160068a849513 0x13be27784f51229)) (q (w 0x15e2540c00d1501 0x82c2c98a8b8a62 0x1cc41f74a8d8cc2 0x196c4ad4a8f8d9a) (w 0x256a548c67b12b7 0x1552549c67b06d6 0x1b3254ac5310b26 0x160254bc37306ea)))) (q (q (q (w 0x28ba54cc3e90bc2 0x3453f4a2f83b2 0x2a264208a8894ff 0x1a7a3fcc00d0ff1) (w 0x116c28b4a9b86fe 0x5c00a875a953b 0x2a6a54fc7e5001a 0x1a6a54dc67b09ea)) (q (w 0x652550c449088e 0x57c34f41958dfe 0x25cc07e4aa382ba 0xb141b383b492e7) (w 0x2a9e1b483b6954b 0x1be409d4aa98306 0x1be606380fd0de2 0x2aae22184470a2d))) (q (q (w 0x2ab61e683cf0c95 0x2abe11e80210481 0x4624ebc36313ad 0x216c4d94ab182ce) (w 0x2ad60c683ba9567 0x1fe255bc45f0a51 0xde419147f990e2 0x2aee0c183b69573)) (q (w 0x1b3255ec5410ad1 0x80c11e4abf8312 0x12c4d041d183a2 0x7460e886c91343) (w 0x8fa560c36b076d 0xe5c4b04ac38222 0x1cee39d84d892c3 0x2282562c4b310c5))))) (q (q (q (q (w 0xeea563c8990d6e 0x47a564c2cd0312 0x1c6c1684acb814e 0x2b3e1bd869c959b) (w 0x1b12568c36b13cd 0x2b563708ad383a6 0x2b4a56bc5ad12e1 0xc3437080d501ae)) (q (w 0x2a945548ac911ba 0x8942c14ad385e6 0xed256cc6690a8a 0x90256dc2c506e6) (w 0x14d43644add863a 0x19fc35545359366 0x18942bc4adf8bda 0xbe40788ab895c3))) (q (q (w 0xdde17c83769573 0x1c62571c5e30ae9 0x5641a74ae5853e 0x2b9e25e89e682b3) (w 0x5661b48159076d 0x2ba64378ad31085 0x266c400835b0f95 0x2ba641787ad15d2)) (q (w 0x1a6a575c59f1079 0xd8c3584aed8bc2 0x16742cf886895df 0x18ce319856095e3) (w 0x1f3a579c99b1001 0x2bde4028af586b6 0x16cc09d86fd0e7d 0x8a257cc34d069e)))) (q (q (q (w 0x172c46a4afb8572 0x126454c869a91ab 0x13c434d4a998cb6 0x197434f4afd8cb6) (w 0x2c063378aff86e2 0x2c0e31886450915 0x1adc1d08667148d 0x11845124b058d0a)) (q (w 0xbf4362446185c6 0x3bc46842fb85f6 0xc141e44a2581e6 0x9d40e64b078606) (w 0x11a423588c89613 0x2c36311869c9617 0x2c3e26d85010a4d 0x1214244803b07c9))) (q (q (w 0x138c07184889623 0x12d432486351627 0x2b560ef8ad4962b 0xc8a4a6c3011299) (w 0x260a58bc2f106e2 0x72413c498385d2 0xc460f383109633 0xfb258cc2b11631)) (q (w 0x4da58dc6c50e5e 0xeda58ec0d30302 0x2c861b78b1f830e 0x1222591c6751019) (w 0x14f42c34b258c92 0x7bc0fb8418964f 0x2cae367872c9653 0x2a52596c3eb0ae9)))))))) (q (q (q (q (q (q (q (w 0x18a424d4a9583c2 0x3d425389cb165f 0x2cce2a1864a9663 0x245259ac6250ae9) (w 0xf5442d4b378cf2 0x2cde33b8b369673 0x1b6e36f86db00d9 0x17c435b89790b15)) (q (w 0x89419c49798cca 0x209a59dc3030cd2 0xcca59ec1ef03ee 0xa43754a4d949a) (w 0x2d0605f80fa967f 0x15ea59ecb3d0fe9 0xe412e4b438402 0x29641874b45805a))) (q (q (w 0xf442464a59862a 0xdcc1ba8914968f 0x285e0e78a169693 0x29322acc1e10ab1) (w 0xc3a0b9c16f02e6 0x1b34362885b01aa 0x35c42d4a4d8dc2 0x2d3618a830d1697)) (q (w 0x2d3e06984d30911 0x154a5a8c3eb0939 0x13b448a4b538c3e 0x63c1dd4b5589e6) (w 0x24525acc2cd16af 0x2c841b68b5b831e 0xc325aec3b50776 0x26ca5afc3210462)))) (q (q (q (w 0x1a342158b6189aa 0x19cc3474b638d1e 0x122a5b3c4d516cb 0x2d945ae4b698c76) (w 0xbc45af83b496cb 0xdc432e8a2696bf 0x2b7656e811c96d7 0xc925b6c6290939)) (q (w 0x12ac1f5849d0c52 0x1a3a5b7c66101ea 0x23425a7c30f169e 0x13f2103c2070406) (w 0xfac24f47558eaa 0x2dce0c2811c96e3 0xb3a5bac4d71229 0x19c433989150b9a))) (q (q (w 0x1b7c38a868f0d26 0x19c42e3868c96ef 0x1cfc5bdc2cf16f3 0x1c545bb84d509ae) (w 0xdb41b786e90dbe 0x2dde0dd830c8e2b 0x12625bec2df0c1d 0x2b8424c4b7f87d6)) (q (w 0x29405085169703 0x1aac0be86ac9707 0x2d725c2c5f10cca 0x2d925c3c4d509ae) (w 0x1a3c34986710b9a 0x1a325b2cb79170e 0x16844fb4b5396a6 0x8e01183da93ef))))) (q (q (q (q (w 0x26a5c3c52f10ad 0x188424d4b898332 0x2e260d48b889717 0x1b225c6c1e5059d) (w 0x7845c64b8f83ae 0xc343138556971b 0x2e4e31388de9723 0x884334833f0661)) (q (w 0xa7c14d8576972b 0x2e6638586cc972f 0x1454055816b0d99 0x4ca5cdc29d0a32) (w 0x22e25cec13702de 0x40c09a4b9f867e 0xdc44f34ba1867e 0x2e960b585169747))) (q (q (w 0xf5a4a0c33f1281 0x24d25d3c9e50e52 0x188c3464ba98bda 0x7942e5830d1757) (w 0x26c0818336975b 0xd0417282d71422 0x14ce2998534866f 0x14d62e581e51329)) (q (w 0x2ebe33885c50d19 0x13c42ba861f0d35 0xcba5d8c3eb0cb6 0x1f2453f432f9262) (w 0x7b41e585868f93 0x972498c53d03ea 0xf2a058c2590162 0xb409a4a7f8606)))) (q (q (q (w 0x89419a402d8262 0x1a043574bb38606 0x13408f4bb58a02 0x5d4083404d81ae) (w 0x6f414c88d082eb 0x2ede0c783b3069a 0x2ee6228844f0d55 0x284a5ddc52f0c55)) (q (w 0x17d43564bbd89d6 0x1cfa5e0c399177f 0x7d41304bc38e3a 0xdcc2f2869c978b) (w 0x33c0ba4bc78cb2 0x2f26570849c82eb 0x39c5e5c6450919 0xc0c4d24bcd9316))) (q (q (w 0x2f3e0f88260934b 0x97a5e8c2dd00c2 0xcc25e9c259005e 0x23125eac21d074e) (w 0x11419a4bd782ea 0x10d41f24bd98086 0x3221ac48b0912 0x2f3429f84e709be)) (q (w 0x1ab25e6c98b07c2 0x11925edc6830742 0x183c30a8433016e 0x2f76337869a816f) (w 0x2f7e19a817b0661 0x13c44ad86210931 0xf4c1ea88c897c3 0x2f9622c840097c7)))))) (q (q (q (q (q (w 0x27225f3cbaf16c5 0x145a4e4c5910a62 0x63c28c4be988b2 0x16445454beb88b2) (w 0x151410d85829517 0xb94030826097db 0x8741ce833097df 0x19c12e4bf18602)) (q (w 0x19c493425d8162 0x11c1f94bf3811e 0x244e5ec891287e7 0xb5c5f9802f04b1) (w 0x2c9a5f9c927043a 0x7c452a4b278b46 0xe2c180833094ab 0x8843348b2697eb))) (q (q (w 0x18e4316856297ef 0x2cd659a849c97f3 0x164629885910aa9 0x2c4a5fdc02701b1) (w 0x1d7a589c63b0c5a 0x2ff64428017002a 0xf561ea81e70aad 0x2ffe02a804f11a1)) (q (w 0x1baa600c20b16dd 0x2bc0344c03803e 0x30165ce810a815f 0x301e316863914f5) (w 0x18ac2bb85b70bd1 0x7260e4822a8b6f 0x2ff6442800d17f9 0xeec1b3818f0d99)))) (q (q (q (w 0x3744294c09876a 0x2a064168a8090a7 0x2c4a542c7ff1509 0xc1c5844b13896a) (w 0x26de29e89b69613 0x2f025eac66717a9 0xb7452a4bc18d72 0x1f7e18487de94ab)) (q (w 0x5ca4bdc66512f5 0xcec5f941738752 0x2f363268bcc97e7 0x123a498c5a31261) (w 0xcfc536448f97b2 0x2cd632f8b3494db 0x29aa277c44709dd 0x111c5204a6b867e))) (q (q (w 0x2cc63318b309483 0x2d52457c663115d 0x196c5f04b55888e 0x2e6e5558b9a8cb7) (w 0x2f8622684510b09 0x302e02280470b09 0x1a0c33f86811501 0x2c262a38b08981b)) (q (w 0x29b20b9c66702e5 0x3c5354a6d8022 0xd04032812c94d7 0x18ce3228632981f) (w 0x17020a3c14714c5 0x9c613885d30bd6 0x2c5a608c5f50c1d 0x82c1924b178cba))))) (q (q (q (q (w 0x1ab2609c2f10cc2 0x7ac4f64c158cfe 0x64a4f6c3070a8a 0xcf419946ff8dfe) (w 0x77c0e986c8982f 0x73415983ac9833 0x2f9a159cbdf0662 0x2d2e18a830d1696)) (q (w 0x306e2e484d70d25 0x3f260ec59311a9 0x1c1260fc6e50dea 0x17442b14c2183c2) (w 0x291e33f8a469847 0x1a6a612c0890ed9 0xc52613c69f0552 0x170c4b84c2983ca))) (q (q (w 0xc34143868c9857 0x183a616c2f306a2 0x2f02219c6150866 0x10c42434c2f8c86) (w 0x30ce051811e9863 0x126253cc37b14f1 0x15e42bd86250d32 0xfac33184a911ce)) (q (w 0x24aa61ac5990416 0x177400b492b80aa 0x30e617889ca986f 0x256a61bc5d5186d) (w 0x17744d14c3b8cde 0x86c4f649a383de 0x189c30d832093db 0x2cec09183308c37)))) (q (q (q (w 0xc7a091c669044a 0x227a18fc3270c3a 0x2fc404d432783c2 0xdc461c4c3d97be) (w 0x31064b88884987f 0xc9253cc2f914f1 0x290a076c2fd01da 0x3102521c44f08a2)) (q (w 0x31162e18c438d72 0x311e2d382e70ad5 0xdb40ed842d0db5 0x1a4c40b809f02ba) (w 0xeec1da828d051e 0xb1c337888511d2 0x110422784510d1a 0x1adc5b28878813f))) (q (q (w 0x110422784510d62 0x10b61b183b4851f 0xa3e4878885051e 0x1adc43c8b2116e9) (w 0x1a345bc88850ce6 0xb2c30a89710d26 0x114414782bf0586 0x1f942d384410896)) (q (w 0x7944ba409f813e 0xd8c3588884851f 0x113c22883b512e2 0x15ac42082bf0db7) (w 0x2dd62d385c3188e 0x1d1c16182cb0dc1 0x205c45884d716ca 0x199c43c88a910ea))))))) (q (q (q (q (q (q (w 0x2de444286730d6e 0x110434989710d1a 0x2102624cb750b86 0x2dd65ba8c49188a) (w 0x310e2e18c43188d 0xed440b8283013d 0xc34540836311d2 0x188c33686750d6a)) (q (w 0x11444b8868d110a 0x104c20a844f0816 0x310c4208b750b86 0x1ffc20a840b0bbe) (w 0xd9460686b4813f 0xb2c48a4b7586c6 0x27e04f87e49887 0x2a02622c0bf0649))) (q (q (w 0x23a44424c4786aa 0x114433a866f1502 0x104c20a844f0816 0x2a041ac87c89893) (w 0x1054205868d0cea 0x27e04f85c30826 0xe5c40b82f91419 0x1ae452186b1105a)) (q (w 0x11444b8888513ee 0x312e117844d089e 0x1a346248b65102d 0xb1c22086b710f2) (w 0x2104176856b1882 0x2442ec87ff1896 0x27c11785c30132 0x8a4624868c8123)))) (q (q (q (w 0x22044ee8be10a8a 0x2646158885152a 0x21f411785c3089a 0x29e2048c09f0122) (w 0xbe441640998416 0x8a640b8a43141a 0x21d2176ca951101 0x19b4346456b8caa)) (q (w 0xbb462086651772 0x21f404886090b86 0xb1c36d42ed813e 0x221462482288db7) (w 0x1b6c42089710d1a 0xbb42ec85a10ffe 0x27c11780910c12 0x266c41640918b86))) (q (q (w 0x1f241ad83570ffe 0x27e20984150816 0x2aca114c4ad10e9 0x23b45bc84d509ae) (w 0xc52176c44113fa 0x27c42046db83b2 0x125624a8578813f 0x1c12506c2f90641)) (q (w 0xc3431581d7018a 0x2f9c5d7868d10b6 0x194c220853507aa 0x27e4521c4d50a62) (w 0x216c1874ab38cde 0x1ffa5dcc44117ce 0x2acc29a88dd188e 0x210420984150816))))) (q (q (q (q (w 0x1ae435e888510f2 0x21f444088610c26 0x1f942d385a505ce 0x112c2288841013e) (w 0x21f204fc58d0122 0x220448a89f70b92 0xed4473818f058a 0x2c842268441076e)) (q (w 0x2ace0c786e8889b 0x16dc24b876f0a2a 0x187c31083250af2 0x16de220868f12d2) (w 0x1ac4216c2bf0859 0x113c22886b70c26 0x22025f0c0910896 0x21f42d08861165a))) (q (q (w 0x16342d785ad0b8a 0x2a8c05389149883 0x16b414f842b097a 0x1a744b889f9076e) (w 0x19bc1b8890f0d3e 0x2f844fc8884988f 0x6ec05f87049897 0x11045138589089a)) (q (w 0xfac430444d804e 0x29a42db831d093a 0x1ad4332888110ea 0x2c84226836306da) (w 0x3124442830d102e 0x19b431086730ce2 0x1a4c34789f912d2 0x21e4227845113d6)))) (q (q (q (w 0x1a3a226c58d1896 0xc32226c44d0c32 0x2e4c1ea85b790b6 0x21f44308be703c2) (w 0x163443c84410b42 0x1cd462088748c33 0x15ac22085a90a96 0xa442d4c4b845e)) (q (w 0x135430c8c4a989b 0x21e4226868d09ae 0x290c5dc4619813e 0x2204430853107aa) (w 0x1f942d385a510fa 0x163443c844d0c32 0xd645404619813e 0x1f2430c86751103))) (q (q (w 0xa0420984150816 0x21d4620873a8c33 0x2202521c42b0882 0x1f24440c9e706d6) (w 0x10542058a43097a 0x22144b8850d0826 0x8418a441397c2 0x104a20ac0d7023e)) (q (w 0xa0422686190ad6 0xdd45ff4413813e 0xbd417b83b50486 0x2b6c0ec88ed058e) (w 0x21f42d387e510c2 0x11045f08bad110a 0x13c121444d8b1a 0x76416382ed0c33)))))) (q (q (q (q (q (w 0x21f42d387e510c2 0x113443c858d175a 0x27e04f84130ffe 0x2a5c176c2cb16ad) (w 0x113630f85768827 0x126a521c1010669 0x30642878b41018a 0xc3434788750de6)) (q (w 0xc3c3f281871812 0xd7417982df0776 0x210435f88e9105a 0x3124534856b078a) (w 0x11042278451062e 0x20b643c810d057e 0x113c205845116e9 0x21f40e78bf88817))) (q (q (w 0xed42058a2313a2 0xb7c42086bf0fca 0x20b440b82bf05c2 0x112c22886110c1a) (w 0x2d92205c09f0122 0x1ffc43c82bf0882 0x29a61e2884090fb 0x20b440b840b10fa)) (q (w 0x24404f860d0c22 0x1492205c4510896 0x27e41dd84d30302 0x210415f844b089e) (w 0x12d4438444f910a 0x102c35e86b7089e 0x24404f860d0c22 0x179a205c4510896)))) (q (q (q (w 0x218434d849907d6 0x101c25f84bd10ea 0x1d4c3b7850d09b2 0x10ac551844f8dd2) (w 0xeec56d89711592 0x1eac15f844113f2 0x1af4420856b0816 0x183435b88850cde)) (q (w 0x27c30882df0fca 0x8a4048844b08a2 0x113a3f2c40b0f56 0xed44b883730b9a) (w 0x27e41dd81890306 0x19bc3f287ff0452 0x15ac35b8841110a 0x184415f84410d7a))) (q (q (w 0x112c048809f0c1a 0x8a620587ab08a2 0x1eac53482bf1569 0x1834308822910f2) (w 0x11442258091013e 0x3ac24f40918816 0x8a623983cc813f 0x2342205cb990429)) (q (w 0x35c36744418376 0xd941da444b81aa 0x11461808334889f 0x108c28b456b81d6) (w 0x35436747ab8a2a 0x150c34282708fcb 0x1ffe264864a84e3 0x205e05980b904bd))))) (q (q (q (q (w 0xee242803b0911 0x265a416c1d70e09 0x24445d48419262 0x26e048809a90c3) (w 0xe323d2c0910f49 0x2444bb438d8122 0x123e048848e90e3 0x252a39bc0910e6d)) (q (w 0x2444a848758122 0x21f6048895e90f3 0x2d2442c0911401 0x24450840b58122) (w 0x5e04880169177 0x29aa468c09114d9 0x24400a494b8122 0x36048800c802b))) (q (q (w 0x2e224a8c0911305 0x2445e6495f8122 0xcde048833692ef 0x24924c1c091186d) (w 0x24461e49258122 0x7cc29e88e28123 0x282c51787d691c7 0x1f3432f87d2932f)) (q (w 0x160e2f885829403 0x28461008363065d 0xeda534c29d1499 0x59c08e4a6b86c6) (w 0x10c022832e94db 0x2d962fa809a96af 0x2dd63288655112d 0x27da5c4c8df1125)))) (q (q (q (w 0xc043254b9987e6 0x2f3600b87489773 0x2ee25f0cb991129 0x3ac08e4bb98d06) (w 0x18745f08b8897ff 0x222a5c4c6550ca6 0x2e245ba4be191be 0x256618089589713)) (q (w 0x2e2632a8b890fd1 0x30de1ee85dd0ac9 0x1dca61ec5410c95 0x310600a8017001a) (w 0x312635c85f11269 0xf22625c35b1011 0xf7420e8015002e 0x340fc4c4f87c2))) (q (q (w 0x3400b801898a3 0x5c3ba4c53802a 0x14b262ac00d002a 0xc1453f4c319862) (w 0x315e627856694ff 0x2c9a62cc21d0135 0xce262dc22114fe 0xfe262ec3a10602)) (q (w 0x316c3254c5f884e 0x31862d1853d1316 0x16942f883f30b09 0x2dd45c48a2b0442) (w 0x2e2602483fc96eb 0x2252631c67f127d 0x2dd632a865316ea 0x29fa632c5e117b5))))))))) (q (q (q (q (q (q (q (q (w 0x191c110858717a6 0x5860b086f897a7 0x150e2fb85430b15 0x1be62d285f10b09) (w 0x2b92633c3f30b15 0x275c11d4ae58b5a 0xe412b49d7876a 0x18c0168133016a)) (q (w 0x31ae2d1899898d3 0x2f4c5a280b50259 0xcfc110832f066a 0x61c5db40b580c6) (w 0x89c081809a968b 0x2f6444283310666 0x38402f8136976f 0x31b627586b080bf))) (q (q (w 0x313a637c3630bc2 0x23c0db4c71927e 0x251e10c8946836f 0x31ce5ec888510e9) (w 0x313a63ac2250b0d 0x2e43074c778d02 0x17e463340b98c1a 0x31ee4a888b898f3)) (q (w 0x1d8263ec4df189d 0x31fe0068015002e 0x26a640c0c10dd5 0x543c64c838346) (w 0x2df62d28b7c990b 0x6760d7819d0135 0x321e1f081f710ad 0xcda51bc67f146d)))) (q (q (q (w 0x8841974c898442 0x29fc19a4c8b867e 0xcfc11080b5164e 0x29fe06d87d4816b) (w 0x1fda646c0b30c21 0x323e3e0882506b2 0x321600680171909 0x316a5a2c0c11689)) (q (w 0x18d4323822118d6 0xff4351805898b7 0x3246024812c98d7 0xd3a63ac54518e9) (w 0x324e33d82f306d6 0x259264ac04f10b5 0x1b324b2c3010202 0xeec1ba818f0b6e))) (q (q (w 0x7641638adb076a 0x36c0708778992f 0x36c07087749933 0x309c38c869a9937) (w 0x327e0f08314993b 0x32865ef812918f5 0x16942c38647066a 0x328e19f82210cd2)) (q (w 0x2eca652c5a118e9 0x38c64c4bb38cd2 0xed40ef8b449933 0x2b0446688dd069e) (w 0x20bc179867b06d6 0x143c64e4ca790de 0x32ae2d68c9c9953 0x2bf4656c4d509ae))))) (q (q (q (q (w 0x19bc4fc897109e2 0x25c2658c803195f 0x329c3f34cad995a 0x2b0428789e6994f) (w 0x32ac5ee4cb386d6 0x135426b8cb31452 0x32d633789f912e2 0x170c450864d136d)) (q (w 0x233434681cf03c2 0x1fc444788390cea 0x32a265ac56d196a 0x27045bc84d509ae) (w 0x15b4658866f13f2 0x135c64e4ca986b2 0x27e45bc84f109aa 0x32a43f487d70cde))) (q (q (w 0x26ca654c3590ada 0x90c26a84d7192a 0x2de416381d911da 0x21b4405859f13fa) (w 0xd6465488830fe2 0x16b438c4c95996a 0x2bf4654c4d509ae 0x19bc4fc89710f9a)) (q (w 0x1f543dc856d15b6 0x11145474c95992a 0x3ec064830e951f 0xdd458f40c99682) (w 0x25c46548bdc963f 0x32a62788adb13f2 0x215a658c3591009 0x7841e888990a7a)))) (q (q (q (w 0x2a41218401039e 0x170c37f82cd00aa 0x21dc33789711546 0x227456d88670b3e) (w 0x32d44e08cb0996b 0x1bfa65ac7eb021a 0x2b040ac83b5014e 0x20cc179867b06d6)) (q (w 0x2b6c43b810d196a 0x22243e7889d0fd6 0x162a64ac4a1192a 0x78410088490a7a) (w 0x29c02a82430482 0x126c05f8c18996b 0x1884380830f061a 0x21461381910c46))) (q (q (w 0x32d42f08bdc810b 0x2160428a3a8323 0x2140ad8b8b1545 0x167c278883f0322) (w 0x646337884c810b 0xc340ef81d30dd5 0x1c06314846b061e 0x1bd4372866f184d)) (q (w 0x6444ad4b8b8192 0x1c0424d8b8b02ce 0x13c4042851708b2 0x4341f98845107a) (w 0x128441f8669062e 0x3254423884d0fba 0x11445ec8ca0810b 0xcfc11086690602)))))) (q (q (q (q (q (w 0x32560138c808323 0x233446e834f03ae 0x224c179867b06d6 0x191c6334ca19062) (w 0x1a6c1b185e10662 0x13c4110866912b6 0x75c05f86ea996b 0xc3c18683d50936)) (q (w 0x32d4311861f0c42 0x2a4c41a88290b36 0x2c9c0c88ca109e2 0x884334810d07e6) (w 0x328a549c4a1067e 0x2a4c3cb8ca187e6 0x2f7c4a84a93810a 0x32840424ca397b2))) (q (q (w 0x212549ca930f22 0x19ec65a41918322 0xcfc4228191104a 0x2a4c423884d010a) (w 0x126c2b58824810b 0x19a465a86210cf6 0x64642284f10442 0x319a2b5c66f0d39)) (q (w 0x63c3724a938576 0x2c7c35083b70bca 0x32de16583ba9943 0x1bd437984131941) (w 0x300a209cb1f0192 0x90c601c2f505ee 0xb1c0ec88ed062a 0x1f1265cc7bb1943)))) (q (q (q (w 0x32f63e98cbb87d6 0x1bfc1b580a70769 0xbcc5608aa502b2 0x28437f4cbf8cf6) (w 0x2b6c1ba82431983 0xb1c54181d91382 0x20cc658ccb11987 0x165c43b810d197e)) (q (w 0x1f3c44e87eb1136 0x43447f8cb8998b 0x2de45ad89c09973 0x13c43808b7e96b7) (w 0x2d6c40187fb198f 0x2b6c4fc84d509ae 0x186464b4cc9963e 0x21ac40482c703b2))) (q (q (w 0x2e0c12146199992 0x24540f082cd192f 0x33265ee85e30e6a 0x135466483591451) (w 0x2b6c58f84d71966 0x332e140897113f2 0x18646658ca91129 0x186608684a1010a)) (q (w 0x21cc5d8cbb110bd 0x23fc30c844910fe 0xaa42bd4619810a 0xb1410483b51953) (w 0x13cc06486f50dca 0xfac24c849d1256 0x225c2cb870110da 0x43430c88831146))))) (q (q (q (q (w 0x18662508085062e 0x332e5b186f30191 0x2bf41f585e3093e 0x19bc3f487e109e2) (w 0x1fc43f787e3163e 0x128418b810d0c32 0x33243e94619810a 0x27e44b884d709aa)) (q (w 0x33362788adb163e 0x33342248bb110fd 0x23fc3e68cb90502 0x18643ea87b90942) (w 0xb3437f4619810a 0x33125d8c3b5076e 0x28ea30cc0850c32 0x14542898aa30152))) (q (q (w 0x331c41e4cb9984e 0x1f74423884b108a 0x12840868619109a 0xac40e44619810a) (w 0xac628783b68393 0x2b4441b4cc593ce 0x33364c2812c998f 0x19e42f28bc3059d)) (q (w 0xee43d584130cee 0x1f1c24d869f0d42 0x3164197441389e2 0x65c6414bc396ae) (w 0x1940d1812c98b3 0x1f0e1e687c29907 0x196a667c3eb07f9 0x24bc3a4877507d6)))) (q (q (q (w 0x18c032809b073e 0x333419f89570082 0x104c3e6465b867e 0x2dc2209c69f0c42) (w 0x1d14379845b01f6 0xdcc3e686e9152e 0x145c3d5841306ea 0x60404d8aab013a)) (q (w 0x3c05e894b10a6 0x104e1178317021a 0xd3c5608b450769 0x9c179836b0cf6) (w 0x1d16179830f061a 0x20c25a2c4f10f99 0x3346310867b0936 0x334e4148b711061))) (q (q (w 0x331c668869f06d6 0x28a4223874499a3 0x32f424f4cd599a2 0x106458c4cbd8f9a) (w 0x4b41a9835900c6 0xccc0cb813f0c6e 0x24bc5ab832f1786 0x2c66180833f1906)) (q (w 0x259458c836313cd 0x178c1c74cd781c6 0x32421584d51542 0x25c44fc866f17ba) (w 0xe3e6688cc7163e 0x145c1dd80ab152d 0x18c09681811556 0x196c1b1892f0ee2))))))) (q (q (q (q (q (q (w 0x178c5b1465b867e 0xc3c3118afd1542 0x324379865b01a6 0x4342098b1f0f9a) (w 0x1f4c19f8957062e 0x4341c78cd7197a 0x259458c438f862e 0x2b041db883106c6)) (q (w 0x2d1407189f90a1e 0x128425b838f09e2 0x2fa2209c619010a 0x13542f18915031e) (w 0x2f745e38b1f09ae 0x21cc432866f13f2 0xc3c3768bfa8cb7 0x1a6c2f18b63061a))) (q (q (w 0x18a4310846b088a 0x196e32d849b093e 0x19bc4fc8cad17b9 0x1c6c5bd465b8cb6) (w 0x13d4223808909de 0x13d61ac880289df 0xeec5e384ef0596 0x27e4215850f0f9a)) (q (w 0x13c444a866f0d1a 0x104c0758cd50cb6 0x8bc04284a1021a 0xe7c04d44138c32) (w 0x320c4ab89651632 0x26a277c33f01c6 0x384641812d032e 0x8045c04b1980c6)))) (q (q (q (w 0xfac5488363065e 0x211441e88250b2a 0xcfc250884309de 0x1e0c042884b0c32) (w 0x28442bc4a918826 0x126431086250d3e 0x104c54887c09423 0x21145b8883c9523)) (q (w 0x212c2508a9101d6 0x2112548c413010a 0x104e2098a9109e2 0x62548c93d113d) (w 0x6f464a4b4581b6 0x23341a788dd069a 0x2dc633d836b05e6 0x1e4408684ef1066))) (q (q (w 0x1b14384821096f7 0x2fee1cf892e97d3 0xd8c34c8b43065d 0x12dc5bd87ce9687) (w 0x3860708b4496f7 0x8044a888e504ad 0x127431486250af2 0x1e44433859507d6)) (q (w 0x1bfa5a2c8910942 0xedc1da80a70586 0x32b64a88256992b 0x3ac08181291689) (w 0x226c30c833f16f6 0x104e2098847010a 0x95a5a2c93d1131 0x6dc1d64b7b843a))))) (q (q (q (q (w 0x29ac5e1417182e2 0x320c0968181032e 0xb7404d41b7867e 0x29ae0f5825705a6) (w 0x1bac663c1bb0af1 0x2fc24e4cd193a6 0xac6688cd788d6 0xffc46688dd0842)) (q (w 0x13bc024883907fa 0x1e5c441810d036e 0x16543ea83eb111e 0x32b20dbc3eb13d2) (w 0x15e410088e50f2e 0x4a424e86290c4a 0x165419f80eb0206 0x1284451886d07d6))) (q (q (w 0x13bc4e381b689df 0x228c250888f10da 0x22740428619112e 0x17a2042c413109a) (w 0x60451a44138ece 0x7644e089d709df 0x13546644619858e 0x27e434684f10856)) (q (w 0x165c3fe88030cde 0x90a4e3cb1f15b6 0xb1c0ec89c109de 0xd642cb89c709df) (w 0x129427a49d7810a 0x2142cb84ef13ae 0x28d625287cc93af 0x1f3427884a51991)))) (q (q (q (w 0x1a344fc842b09aa 0x2b6c58f87c70cde 0x165c04284ef13ae 0x275e601831489df) (w 0x4346508359138d 0x328427a49c78b2e 0x165c08689c7094a 0x1294380849a938f)) (q (w 0x3ac4e387cd09e2 0x2002277c10d09de 0x43407183591942 0x1b145ac86e0938f) (w 0x1f1c17a82f703be 0x2b6c58f830f062a 0x165c27780d3138e 0x271e055851689df))) (q (q (w 0x178c48a818f0776 0x13545e38bdd163e 0x13c425289f909ae 0x1f8c3f48c038cde) (w 0x38c3dc44ef89de 0x32cc60188309993 0x13bc33789f91542 0x336646e87be89df)) (q (w 0x329e0698ca701c6 0x2e9a664ccc90fcd 0xfac22d4cdb8852 0x2a8c0b38517093e) (w 0x1d0439183850106 0x135c26a86c30d96 0x2bf46138cb90bc6 0x211427884a51876)))))) (q (q (q (q (q (w 0xd2c41f8317021a 0x126a1c2c4ef0cde 0x314454884509e2 0x74c0ef86eb017e) (w 0x209417988dd061a 0x13bc3ee810d070a 0x13be4c28134870b 0x1f3a28bc5311839)) (q (w 0x165c43b810d1962 0x1b0e1c288470fd6 0x211c3618cbf1065 0x4341c288770fd6) (w 0x1b0e5c98556870b 0x13542158b5b09e9 0x25c44fc8b1f15b6 0x126a391c7cd10e6))) (q (q (w 0x261638085ad1996 0x19bc4b88bdd163e 0x1294278887f183b 0x25c44c28bdc9963) (w 0x129427887fd0cde 0x23b40758b2e930b 0x43458f89850c32 0xd6425284f1062e)) (q (w 0xc5c65886690602 0x1c8c1c28085021a 0x18643e38c1c8c33 0x43439184f1094a) (w 0x2d6c4004619862e 0x2d645c5849a8e47 0x28a441884a50e02 0x19bc4fc8aa11966)))) (q (q (q (w 0x186418b810d163e 0xe1465787e88c33 0x135439146198c32 0xd6456d8b1f0856) (w 0x1f2c437897113f2 0x48c1b18cc48e47 0x3743e9877113f2 0xc0439180e301ca)) (q (w 0x48e30c8385194e 0x48e0918cc90c31 0x2de464e46199086 0x1c8e1ac866f0fee) (w 0x129465c84d509ae 0x434337884509e2 0x59c24d4985907e 0x26164c287c09453))) (q (q (w 0xd4411282630399 0x2f40608b070f0a 0x121c375884907c2 0x73c0e981e112a6) (w 0xc34069802709a6 0x19ec17988dd1276 0x43430c8985104a 0xe1442587dd010a)) (q (w 0x219a091c1230f06 0xd644028cc30b3e 0x4343e78cbf1066 0x48c42387eb10ee) (w 0xfac04f8a108247 0x11441d643858b2a 0x114049809516ae 0x5c419743ad8086))))) (q (q (q (q (w 0xfac431417188a2 0x1866020813288a3 0x34c07581710261 0x188c310830f0936) (w 0xcfc3348221196a 0x5c627880850246 0x20c41db8301135d 0x5c24c2c8730e8a)) (q (w 0x15145494171894a 0x5c60b887cc935f 0x13c424d86211969 0x12941c2883c9423) (w 0x31ea549c33f09e2 0x12940c84b2f8206 0xe144314191908a 0x221c278833f111a))) (q (q (w 0x1924583848a96b7 0x320c031848f0c6a 0x38c19f81330262 0x26c5f88cd4994f) (w 0xcfc09b81a3195f 0x329c08180eb01c6 0x32c40328cae9963 0x2d6c65380eb0206)) (q (w 0x48c19f8085075a 0x22344378c0296b7 0x28742444caf910e 0x18ec65780e3143b) (w 0x22a40428b5b0c5a 0xe3c075865a96b7 0x1f2c08687cd09e2 0xe3e0918b5b146a)))) (q (q (q (w 0xcd463483050ef1 0x19a419f8c8b1766 0x3ac508465b8442 0xcfc45588870cb6) (w 0x2f742f08c668cb7 0x2614269850f12a6 0x2844110866913f2 0x38c65380eb1152)) (q (w 0x5c432d8669067e 0x2141c78669075a 0x21120b8c123067e 0x64442581231526) (w 0x5c6091833f02e2 0x24bc04d839d1065 0x3840d1819711ba 0xcfc099813501a6))) (q (q (w 0x2d0c27740e18f22 0xc3c58e83b68323 0x127459a86290d32 0xfac2ca819101d6) (w 0x16541f58b89070a 0x224424383d110ce 0x134c44d833f01c6 0x21444487cf13f2)) (q (w 0x5c445488470246 0xcd418280188323 0x26921c7c6691766 0x40c00c809b135e) (w 0x18c032838f0202 0x8843348791067e 0xcfc59780e0871f 0x6441c787cf0f22)))))))) (q (q (q (q (q (q (q (w 0x386091808502e2 0x20e2091c187154d 0x32920b8c3591276 0x2a9456a41918cd2) (w 0xd6436d880a871f 0x223a1d6c8dd1072 0xa5c04d44ef81c2 0x1bd40cb81a30dca)) (q (w 0x13cc07580c9025e 0x38c3808499093a 0x13bc3cb8085021a 0x38418b889d1106) (w 0x225c1f5892b0faa 0x228c2cb886d095e 0x2cfa064c0e1113a 0xc3418a82f505ee))) (q (q (w 0xa4668830c832f 0x27ac4b4849d017e 0x38c24384d30e02 0x165c2778085021a) (w 0x38444e89e91106 0xffc22a87d507a2 0x22742cb83eb07fa 0x324024886d01c2)) (q (w 0x1fc44518a61112e 0xf8411440c981c2 0x5c426984870912 0x1934650880b0322) (w 0x38c4268797021a 0xbd417b86ea82e3 0xc3418a83d50323 0x2284114c1e11726)))) (q (q (q (w 0x21b41f9859f02e2 0x21407084ef021a 0x3843f880c90faa 0x5c60dd86ea8193) (w 0xc3c1868579004e 0x1274314862508d6 0x16541f581b701d6 0x225c530886d021a)) (q (w 0x6de071889d1146 0x31ea32dc1e51721 0xaca37ac33f0f2e 0xc0c2a289ed03d6) (w 0x202c37a80630ebe 0xfcc59388a1175a 0x88465381010206 0xcfc3cb81b70cd2))) (q (q (w 0x213404284ef0192 0x21607087d501c2 0x32621a803d0915 0x3861b8836b1019) (w 0x6de31586970aed 0xace2f082010b09 0x1bfa277c0a7138d 0x70c57d46978152)) (q (w 0x14ca37ac5870b02 0x2d7a299c42b097a 0x20743f5870186e2 0xf923c8c847010a) (w 0x313c24648ab806e 0x126c58f8b8a930b 0x206c2788c1c935f 0x271e250810d102a))))) (q (q (q (q (w 0x271a4f6c4f11601 0x27b43f449c78e02 0x2144e389ed8fb2 0xbc461a8722938f) (w 0x19bc65c84d509ae 0x2094086883f09e2 0x284641e8c3b06f6 0x271c40787dd108a)) (q (w 0x211a530c4a1010a 0x298440e87eb0e02 0x61c5594a61810a 0x29844e387c09527) (w 0x20624e3ca610f9e 0x143c5d14a61810a 0x29841b889f9076e 0x82c52e4a619086))) (q (q (w 0x28763268a1c954f 0xc3418a8c4d0aad 0x2e4c34685c516c6 0x287440f859d03c2) (w 0x205433787bd01c6 0x27e41588afe943b 0x26ba158c66f06e2 0x22945ac846709e2)) (q (w 0x43440a8a1d1036 0x271c04289ed0e02 0x115c374470194c2 0x115e2f387190ede) (w 0x313a012c0250dd5 0x2842452c4710b56 0x1f744078845094a 0x1c043e080850e02)))) (q (q (q (w 0x16641f58b808e03 0x1c043c844a38946 0x216c0ea830c8e03 0x26be0f6878a8f23) (w 0xbb636282ed0dc1 0x26ba4e3c1f317f1 0x78c37549af83ea 0x2ac28c49ed83aa)) (q (w 0x27162c789c49423 0x25c250ec1e513a1 0x135c26a8afd1956 0x19bc4fc84f11806) (w 0x21415888151036 0x126418e8ae08563 0x29862ca83eb093e 0x1c8a559c59b0b69))) (q (q (w 0x13c43e0883d14c2 0x129461d837b104a 0x129465c84d709aa 0x20fc086884509e2) (w 0x214158880f0cde 0xa7c55186fe8563 0x1a7448783b7014e 0x19bc1b88877021a)) (q (w 0xac44238085103a 0x29c14d84408563 0x11061da83b7144e 0x81a176c1d505d9) (w 0x17345ae405580aa 0x2fc22047238512 0x2d72220c0270b12 0x243e5908b791886)))))) (q (q (q (q (q (w 0x190434386851309 0x202c1ac87d4930b 0x20e433886730e46 0x274449d868f0d26) (w 0x202a391c89d1106 0x243c530c83906b2 0x2744220836d06ca 0xbc4441830f1642)) (q (w 0x1c8c26b84d50faa 0x21340428823113a 0xb0c48740858562 0x12c43d642b196ba) (w 0x2b5629f85628e47 0x2b86100804904b5 0x2bee0f081d90e69 0x11be42d846f0c55))) (q (q (w 0x310a580cb830239 0xa942bb4b1d96f2 0x10042ca83f0965f 0x2f7c65643f187f6) (w 0x2d0e2e2868a967f 0x2d6e02b859f0485 0x1b825c0c5d90c2d 0xb0c58e4b898312)) (q (w 0x26ee33489ba963b 0x3425c5c065026d 0x2ec25d1c105027a 0x2ec656d83b702be) (w 0x84a5d9c0570481 0x2afa0e0c34d0382 0x57c37f4abf8306 0x307615f860e9807)))) (q (q (q (w 0x2f3600a800d1799 0x51a5c4c1831711 0x2ec434f414789ba 0x310e33483309763) (w 0xc3a626c2fb0645 0x19412b4c6985ee 0x10e621c88aa9917 0x150a455c66918e9)) (q (w 0x199451b45438cca 0x25663338958946f 0x23fa62ec66718b9 0x2dd45134c75845e) (w 0x16265ba8588944f 0x303a4d1c5411345 0x199c5dc4c0f835e 0x238e2d088e29773))) (q (q (w 0x244262dc63d18b5 0x197c4e449118c9a 0x259606f89649393 0x27525d1c3051745) (w 0x138461849d596ea 0x2f4e31e8bd29863 0x32225dbc669176d 0xcfc6394c898cd2)) (q (w 0x29ae0088a6a98e7 0x2c62553c593154d 0x2f640484b19800e 0x2d62d180b48123) (w 0x1a5a630c66918c1 0x2dd45af46978886 0x2dce0798b7296bf 0x2cfa251c65f0945))))) (q (q (q (q (w 0x112422b4b3f97b2 0x268e32689a288af 0x2a9a5ecc66718e5 0xc040484aa78cc2) (w 0x2d633480b48123 0x2dca630c64d18c1 0x19d46164b73894e 0x14ce2238532985b)) (q (w 0x300a176c1e305d9 0x300e1db83b5014e 0x884334863f18cd 0x19ec0e08a7898e7) (w 0x5c55641c185f2 0x2c344e54aad801a 0x72c2a44b0d8cba 0x88419c45498b7e))) (q (q (w 0x17242a945bf8cd2 0x179c387876e9943 0x1a7415385b90382 0x70617c8a7912de) (w 0x32962ca858f10d1 0x329e06f80e70f19 0x12242438471189d 0x32b6314830c9957)) (q (w 0x121202ac04f00a9 0x19043428687189e 0xf344d18016995f 0x11c4627848701ca) (w 0x32c634c85749347 0xf22659c1d51191 0x1584455803d807a 0x32d629e85a1136e)))) (q (q (q (w 0x32e61f080e5090d 0x10e41f284370529 0x308e29f8c229987 0x3d458682b3063d) (w 0x2c3623484988567 0x11a424d4cc5897a 0xec06f83c89993 0x2db44e54485890a)) (q (w 0x37c073801896db 0x121624284889997 0x2d3460c80d514b1 0x2db607a8b6c99a3) (w 0x33562d685370ae9 0x192a66ec687189d 0x175c2b04cdf8d0e 0x1b7c3a0845c99c3))) (q (q (w 0x1d06342893e88bb 0x24fe2e685c70e7d 0x2de4671c42b0e75 0x24fa672c97113f2) (w 0x12ec6274ce789aa 0x12f45724ce98aca 0x2b964b889f90856 0x2cc2675c2f91395)) (q (w 0x129c4854b3189e2 0x83c10689ce894f 0x1f82485c3210646 0x16742cd886b172a) (w 0x1e625cac3010b1e 0x33b63d0879d06b2 0x1b0a677c3590ff5 0x32c41c246c383c2))))))) (q (q (q (q (q (q (w 0x2234254853107d6 0x1f9c19f89bb110e 0x218c5ca83010452 0xd8c32887ad105e) (w 0xd643de422986d6 0x8a40708cb18fe6 0x3864458371127a 0x7840cbc1970d85)) (q (w 0xec404287ac8453 0x1e32678c6510d2a 0x64a679c00f000e 0x29c55182cf0e06) (w 0x1a741da83b7053e 0x14343378bb08327 0x1944678886f01c2 0x2ec649e888a8e07))) (q (q (w 0x14345d886510325 0x19bc38180e119e2 0x64e3c886c881c3 0x852381c1e30629) (w 0x33bc414421587d6 0x1f141ac882899df 0x85c0e64cf18ff6 0x2a5c55f8cb6842f)) (q (w 0xbfc132896e99eb 0xbfe3378aa084cb 0x1a4a550cc330775 0xad43564c338b9a) (w 0x245e265891699ef 0x2d9267cc18d1555 0x1adc35786ad0a0a 0x2ac60ae8ab099f7)))) (q (q (q (w 0x107620e80151559 0x33f641983651039 0x23ea67fc3490665 0x2ada47dc0a3058e) (w 0x1aac2f6841d09ca 0x2ade336868e89cb 0x139627284dd11b1 0x1392680c3a10661)) (q (w 0x1abc2fa887d10c2 0x22f2272c6830d56 0x2022681c6cd19a2 0x341e41b8d0586b2) (w 0x342640383591069 0x14a25b6c66316d9 0x21862fa85fd10c2 0x342e17882f31019))) (q (q (w 0x33ea46cc1ab11b1 0x1ab2686c667110a 0x199c04d88850bf2 0x254440b86148bf3) (w 0x2efa687c5f10b4a 0x34325dfc09b10fa 0xfac3c34a7394e6 0x344e263850a9a23)) (q (w 0xfa264c4c90a15 0x51a030c06103e2 0x260c2b441478a02 0x2e3e0f38b8e9a2b) (w 0x345e4e881e31499 0x1fe417485d714e1 0x34662fa85ed123a 0x345e4e881d51a2d))))) (q (q (q (q (w 0x16462e581e50b21 0x64a68dc1d513a1 0x26cc68ec30f01aa 0x1a34349862309ae) (w 0x35c346867316f2 0x1a3a5d5cbab061e 0x2d3431189b309aa 0x171c1448d1f861a)) (q (w 0x216c68e4d218b9a 0x26cc3398b629a3b 0x139c26f8c529a47 0x2eac6908ab49a4b) (w 0x34860f682589757 0x338237cc2210df1 0x313c2b44ce1989e 0x15941f080669a4f))) (q (q (w 0x17642d3894911a6 0x34c5a34d2983e6 0x34ae26086c6968f 0x1d5c27f4d2d837a) (w 0x13bc28c86f3097a 0x44e055811301fa 0x122256ac5d515a9 0x149a245c48b18fa)) (q (w 0x105a0bcc15702f2 0x31f632383051316 0xeec165871511b5 0x165459a4d2f831a) (w 0x8044bc888d07d6 0x1dbc19285e907e6 0x1b8437488fb05f6 0xb0c1b1836f003e)))) (q (q (q (w 0xedc08c811d0596 0x3d443786950776 0xbee32b8887095a 0x5d458282791189) (w 0x2afc17d417592b2 0x347461c8b7906da 0xbc4443830f01ae 0x21bc40c8d2f1112)) (q (w 0x175c30b42799002 0x1a0c67b88c485f7 0x141468c48fb8cce 0xe8435786ad176a) (w 0x25e62d386670d06 0x1a3426085cd0e75 0x2de433a8c2d1276 0x33dc4bc882e99ef))) (q (q (w 0x2eb4445886f0a1a 0x2eac44449799002 0x2004437827912f2 0x34bc35b888884f3) (w 0x32ca4bcc80110de 0x347c06b80d509aa 0x5ac55887ab0a2a 0x35c46e4bab831a)) (q (w 0x2eac366898f1a3a 0xb2c16188db16f2 0x2eae258818d0776 0x9e44bc86b71112) (w 0x9e634a886f1002 0xdb44bcc2c30769 0x19cc27e849a9967 0x12f424d4d198c42)))))) (q (q (q (q (q (w 0x1a3c346893f08d2 0x1b9437487591a32 0xdb41b788bc9a33 0x4741dd83b70146) (w 0xbe41b289ca9a3f 0xedc1b78d169a63 0x21cc1dd82cb0586 0x1114223849e9a67)) (q (w 0xedc1b78d199a32 0x12b41dd82cb0586 0x143434a8d3301ea 0x32cc68b4d339456) (w 0x32cc68c4d1790e6 0x62468b80f5095a 0x143434a8d330306 0x18a44804d179456))) (q (q (w 0x5ac08e849b0092 0xb2c161898f02ce 0x12b41dd83b7057e 0x34740f18b4c9203) (w 0xed41528ca89a3b 0xfac68e8abf0586 0x204c5cc88210b2a 0x2eb440f85a71202)) (q (w 0x345c40a881b19ee 0xd14515850d0d2a 0x347a480c3b1021a 0xdbc0dd8a4d0312) (w 0x30e419289d106da 0x3d4256830f01ae 0x1ff43f9880305e2 0xd4a480ca2b1202)))) (q (q (q (w 0x72e00981cb122e 0x32da48bc0c50c55 0x3d468c4a2b8312 0x2aac6974b999122) (w 0xdbc55d4ca9831a 0x28ac6548b989577 0x4344568abb1966 0x63468f4b998cae)) (q (w 0x1ff4401880501ea 0x1a5408688ad1732 0x2eac40e47fd9202 0x1a543fe88150fe6) (w 0x30942f447fd9202 0x109c2a948158892 0x24060ae8a6c915b 0x15e25ccc1e10485))) (q (q (w 0x309632a83eb0b2a 0x32a60d8819d0109 0x22f265bc5a704c1 0x5641da8299050a) (w 0xa1633a868d069a 0xa66239847102a5 0xf22599c67f1665 0x41a68bc0931746)) (q (w 0x1804357410782de 0x255441a416f8d6a 0x255634786750fea 0x34665d78b79100d) (w 0x77468fc5cb1329 0x31dc32541dd8b3a 0x31e2631c48d18c6 0x10c30c4c77843e))))) (q (q (q (q (w 0x301660281328c33 0x1ff263cc5a513b9 0x19c448a4d2f845e 0x1464349868f084a) (w 0x12c428a816b1556 0x16944be4d33831a 0x27c19c497d8cce 0x27e33386ad0c86)) (q (w 0x29aa5c0c5a71701 0x2de45b14a6b8432 0x126407c8a8e9a6b 0x106c2ef4d378936) (w 0x19942c14d39881e 0x1a7269dc5a50b07 0xa8e1be834d0546 0x137428088d91a19))) (q (q (w 0x153448b437d8d02 0x79c0eb86eb11b3 0x19d446688dd0d1a 0x1b2248bcb7505e6) (w 0x23665f3868d11b2 0x26ca5e5cbcb10ad 0x34fe3498d3d89ae 0x329c2464d4196f2)) (q (w 0xd3c0b2869e994f 0x335439a416586fe 0xdfe346868f0856 0x340266ac15d1981) (w 0xc046214d018cce 0x350e2cd89949887 0x2c7464e850f0775 0x19bc58f865116f2)))) (q (q (q (w 0x127a6a2c4d509ae 0x2b941da4d4789e2 0x19bc32889e70d3a 0x2d0a6a4c36b15cb) (w 0x1a1466e4b438ce2 0x2cd4637849e99bb 0x2eca637c0f516da 0x23344124bb38b32)) (q (w 0x35362f88bda9a97 0x121a6a7c6750c55 0x2a226a8c0e707c2 0x2b3a2eec5dd0baa) (w 0x277c19a4acf8cf6 0x29324efc64908ce 0x6ec3894d53804e 0x29e44b7869d017e))) (q (q (w 0xa8c013837b12d6 0x6f406080048e27 0x25bc1a7869d0b72 0x3282002c2a3004e) (w 0x11ac2348b0b17c6 0xf1a2dcc62b07aa 0x22ec09a810310e2 0x13c1ff4ca180d2)) (q (w 0x245437084550d8a 0x2f4c4dd4d559256 0x7d45f74d578b4a 0x27fe26989fe97df) (w 0x18aa4d4c53d1351 0x1cec2a68d59897e 0x24ec5d7868d0856 0x356e33a82f316ea)))))))))) (q (q (q (q (w 0x1fda6aec4e31085 0x7842ce83591a3e 0x31926afc1e11a96 0x203c2ba8c658cce) (w 0x2dd418689d10c4e 0x27dc42583eb1a96 0x1adc41e884507e6 0x12f457685c09ac3)) (q (w 0x1e14627827513f2 0x29d46a8848712a6 0x34c2e184b512ca 0x25c442184bb101e) (w 0x1fdc67289d1062a 0x21343378d4b06b2 0x35745ba883f1ac2 0x2bac6af88490a1a))) (q (q (w 0x26dc326884295d7 0x2bb63fb88490bb2 0x1cd425483eb1989 0x31431585af108a) (w 0x2374347842b0dd6 0xbcc5ba883f0d1a 0x1fdc1ac88250cea 0x74c576884b107a)) (q (w 0x2bac0e781d903be 0x31a2575cd5f0f46 0x19344c24aed81aa 0x11c42ee8856930b) (w 0x1776326848d0c8a 0xff4634c3eb1089 0x20f447f84b300ae 0x17744db83d11096)))) (q (q (q (w 0x8bc1ac8d4b039e 0x17643268aeb1aba 0x1daa6a8cd5f1092 0x33923b5cd5101a6) (w 0x240442689f915ce 0xa6c1008a4d1a02 0x15c5ad823f0592 0xd245ba883f0966)) (q (w 0x2744407822f021a 0x167c0ec830d05de 0x1fdc0ec8d4b107a 0x210c575850d0ed6) (w 0x74c17a830c8ed7 0x77c06b831495cf 0x1dae5758ae70ed6 0x90c14d82151089))) (q (q (w 0x20f42cf83fd047e 0x2324384801f0052 0x2de417a82f70e8e 0x13544e8830d062a) (w 0x76441f89fd09ae 0x12bc41e4215908e 0x211c3fb821513fb 0x16bc31542158ed6)) (w 0x23244528b4e95d7 0x19340868aed0972 0x114b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576168112698947117264945696514069),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,1459221259950268425),(18,153135582879563789),(22,7969822190145161576581),(25,300845505733192607123278528083850012336273),(29,9003002018649834406021),(30,887299847174111366),(38,396356901530705925),(42,193140711054053807001964789769),(47,65288783381671362860032133),(48,59243748495756043683463301),(51,83572548509828),(52,92368641532036),(53,92369178402948),(66,1144037463540572278),(68,1824000733125787664),(72,74355837817346209709605008),(76,572013781484757033),(77,95668115996806),(79,348491517697090588978451510142279854252102),(87,92369782382724),(88,8560118005452542083217),(90,69823915515782244624154758),(91,9445804950008987254945),(92,1153052362330144913),(100,73752887684684622807212180),(112,1026937271796375576),(118,531454995149824019),(131,88520887820434),(132,100066162573463),(133,100066162565266),(137,1405078991356090908174813227884780383088295953),(145,53330676506655),(146,455615133428830169469295992983),(163,9408852907918647320733),(167,2787928028211416319570259757664395228337070226),(172,549474892626935839),(176,405371249087438871),(178,4686022498751911182367),(183,9408965512754282348734),(184,1439012684131106701316),(185,9445881484811621900447),(186,5172571578472925672287693580812440),(188,348486532727092357294774105299609697009804),(200,28039157293060),(201,218256078159876),(202,29017097651082266016989200),(203,468429889335492632),(206,869290396399902854),(219,2576158204948905274243567503949862),(224,314473646569875838660472397864),(228,126455314186407),(229,619038634411056911275171012764),(232,982955825293259964260374749202),(238,6778363945),(253,125355869667493),(255,3800358072196287201288),(259,193135270371347694958948777988),(266,864785696991739945),(267,68310876637340193592213667),(276,57181382975512),(277,1035923583082487970),(278,1035927981531652258),(293,74355948493304303560343689),(302,70124486700667224745771140),(306,571991241496305699),(312,129208119943341),(316,77076843194631911740080153),(322,23576451838470466994241552),(327,59380540940333),(332,959382731590189211),(337,4686022498751911182383),(344,262472608100391528860559532077),(345,574474000999981850562608422937),(346,131403183644834),(374,240183944073130178505932521490),(381,9445777926760882086064),(383,8523792463),(392,55528692809733),(399,34088551759894),(403,1035953265466220581),(407,855785096552431766),(411,609124836751509062139663032454),(443,531457195314110505),(446,77380661308244184016330886),(447,2474746156930646931135429555568684),(450,3732416491514034475475223639154761),(454,869299743993495686),(455,193138293349988529233780162576),(470,1144000625470939156),(484,887298196832829572),(485,109412279795844),(486,950348591616016516),(487,1022406185653944452),(490,468429893161000965),(497,116561924366468),(498,125358017388676),(499,125358554259588),(502,179226167279687),(503,179227241021511),(504,98530701312902803938115592),(505,199),(516,1824016129241759820),(517,252563344060155608334577418256),(518,923326993851793540),(521,1765480330611736622),(522,48380659310597),(523,986377388634980484),(524,1058434982672908420),(526,75566940623005555088785586),(534,12819243073),(537,1153052362061488304),(538,73752887684684622807072900),(540,15302434957),(541,9003078578194030895252),(544,292177425723188213143291805717),(549,224852409786389),(550,4538430527368699109414),(551,35738087776304),(552,116555145470023),(555,274854729019146898384798203934),(557,1513254010118275088),(558,29017208394613596604317712),(560,1153052360249286801),(562,123159329734800),(567,982961267783963188102464421892),(578,604181238061297200778131513478),(579,990910679573102740),(581,604185469781294710348062105748),(583,74355727132375418508853392),(586,292185285143130405016711774231),(593,31133418946813199529615398),(595,4685909894469454659609),(612,139654822879390),(626,42540468488706491214318255210933493894),(631,436900846807425041),(634,102814873993260),(637,14757827656764711682078),(638,12913288357932669026334),(639,12913288357382577635358),(644,123160269373598),(645,139652943790238),(651,56631627194409),(665,32946955272710130493440004),(666,6980149293),(669,14905446649199623692322),(673,1148547113099509926),(676,126459139874987),(684,486445941139210281),(690,1062977070777794724),(693,69826908110910),(705,1148545463832297638),(706,1071984270166769830),(708,4161200150),(712,56631627423789),(730,499958389490360388),(731,26642513924),(732,166077403320548737723493462580316843950114),(734,1144045712696983726),(735,8523251546600273944726),(750,4645216557236049977347021074497600),(755,1648378493627318318),(756,1648386740300103726),(764,633902378359527602342855835782),(765,126456052408487),(780,972878684850651271),(781,54429986775078),(793,1062977070777917636),(813,57181383196717),(843,3542139679013033197592),(848,69826371108926),(849,3837319124235667931153),(856,1153061708313116862),(857,62870636635070971071570060),(864,30224768984008544149979140),(865,57181383196713),(866,216056316706820),(867,3320567072149536391172),(868,218255339962372),(869,1806001730732277836),(870,1783468336479453200),(871,224852409729028),(872,68010047053911997807755400),(875,3252489),(876,3350793),(877,3020234772),(878,3219725),(879,1751943139087859728),(880,1765453937969971216),(881,1801489334743490578),(882,1805986334616305680),(883,1837518131762454546),(884,1842015131635269648),(885,153135582879563780),(886,3252501),(887,3350805),(889,3252503),(890,609136625549358428175966994597),(891,3350807),(892,1148544911861538985),(894,3350811),(895,29017097570010325697363984),(896,76775054551657472173531254),(897,3020062725),(898,18112881600840248593723887170487468036),(899,3252517),(901,3252519),(903,3350823),(904,3186987),(905,2576168112698836418786104929722389),(906,240183944073206745197961347088),(908,4095654622005155168302),(910,3350833),(913,116558433886297),(914,3350847),(915,89070240825423),(917,3252549),(920,3252551),(922,32947139744651717431099436),(923,97318390186118),(924,262474119626695511910847709218),(925,3911142140323983638604),(926,14647192232167689969698),(927,1837526928123871308),(928,74357608907455764484284594),(930,572010484225024059),(931,1769972933713313868),(932,89070240825416),(933,774708206148550700),(938,14462814860124271362078),(941,756693807639068712),(943,1144003375592931454),(944,1026909785281298532),(949,1013415479811244073),(952,89070912028804),(953,1035916984536039526),(954,89070240825430),(956,116559105376388),(960,837765198806908986),(962,864780198695960640),(965,819744202422255670),(966,729666712316706840),(968,218256078299140),(978,631419546219453162339865665670),(981,436900846807654432),(993,604181237950387018668943917188),(996,128657491853468),(1007,66498779234051551420006532),(1010,1841990940970098692),(1020,128657491919052),(1022,77075736389987489166983193),(1023,74357940935343790536409266),(1032,8080516166485946712196),(1034,4649079464410648657936),(1035,8560230603689764896913),(1043,837758600931737658),(1046,18112881628078557489857710166020079620),(1053,125355601133605),(1056,609136323243927384943985213586),(1063,990909029164671124),(1064,455616946485482163241080733832),(1065,959369535638675603),(1066,7859155233203050152083),(1067,8707894651364685938852),(1068,62870636635070970534658181),(1069,26642636804),(1070,986391134744920196),(1072,5192928280196925664567703113015430),(1080,106114751643782),(1082,609123930057148854766536884358),(1084,1148524020670529670),(1086,1148522920890466438),(1088,4746623650773219385934072639111233),(1090,1148522920622030982),(1106,2553740253627208835118980715612369637479751684),(1107,794713),(1108,1835097),(1109,1044962120432017571),(1110,3984965149814424313933),(1111,3468384250457521315862),(1112,3579064714899979952159),(1113,3579060208551909056537),(1114,4058752127206357917737),(1115,52594619603403980974112900),(1116,8523224525002375504008),(1117,869299743725060230),(1118,23575861470594267242283024),(1119,884795),(1120,9445804950009054306449),(1121,11878801470),(1122,1148520721598988442),(1123,1941626),(1124,32039854985043495507607556),(1125,450580),(1126,483364),(1127,140200550924339),(1128,6899906537418279641241),(1129,77379960349964539169898641),(1130,468429893160771625),(1131,486445391383207977),(1132,20273120510146405223582829555342286852),(1133,53330676531225),(1134,483348),(1135,6778404905),(1136,8560118005452541993105),(1137,1099005318040756393),(1138,1351730),(1139,463904850171019305),(1140,1148548761762881719),(1141,6778404909),(1142,3355811881),(1143,12952600620),(1144,3763523139640452431888),(1145,70125409069397757016703121),(1146,1941725),(1147,128099816112168),(1148,4058752127205888016406),(1149,633902376145720155115045011610),(1150,9445602264932320272537),(1151,15436415081),(1152,396351403905458184),(1153,9003002018649833939091),(1154,1245273),(1155,35667370430758769427669033),(1156,75566055071195379099230367),(1157,2393579372455331024838282736435204),(1158,9076870067985375895718),(1159,240187571330339487295050465325),(1160,8560320693827207323812),(1161,74355727132375418844414098),(1162,32039854985043496313012240),(1163,6778478616),(1164,9445804952208547520681),(1165,7859114700806403817619),(1166,116559910781072),(1167,97318120980524),(1168,9003002020299303198868),(1169,574473093789329028645026594948),(1170,869292046204256390),(1171,8560158545546373832840),(1172,869295345141883030),(1173,31435650374687562276347921),(1174,8818075149170713051174),(1175,7010591510957722460310),(1176,74357461333478982599090322),(1177,3691282452),(1178,9445881521099196866743),(1179,56631627382820),(1180,70124191579785292424700040),(1181,753723),(1182,8523653165),(1183,1837528577391312941),(1184,70126220757662197494259848),(1185,9408668240540568117398),(1186,9003074085041173471428),(1187,70126146975197199200444552),(1188,1031425481348817032),(1189,64382199801014222205427859),(1190,9076667381809868628118),(1191,8560118009301034098824),(1192,97318121750662),(1193,1022438076189417620),(1194,125356809224284),(1195,6899911046515867852950),(1196,1148520721666203798),(1197,572024229395619902),(1198,2415992837),(1199,869290396399935622),(1200,9408708773487305965718),(1201,139646433173529),(1202,7859155249146438557843),(1203,73752592523266994365243539),(1204,753715),(1205,69822948237334),(1206,69825297104947),(1207,571991241496346666),(1208,1040492),(1209,25993897523213369436422148),(1210,59380540940324),(1211,8560320691625230835845),(1212,35738289037357),(1213,9445881511203122495678),(1214,1148544913740587177),(1215,9039949558238112309417),(1216,1099007517265797316),(1217,1067479020399337635),(1218,9261296970277437530260),(1219,8302025743848535761049),(1220,1108014716520554694),(1221,8560320698775009304709),(1222,311984466314865314643757482000),(1223,311984466277949306299178270736),(1224,9445602264932320223377),(1225,884835),(1226,59380608049188),(1227,125355869667365),(1228,604184865318429923084078465157),(1229,3959791657),(1230,539807145985594446414204797064),(1231,128655344099495),(1232,3837138964855463813125),(1233,38884564093266932654053281404462186630),(1234,9076653869361651851427),(1235,1351739),(1236,9003074084491282948260),(1237,17047535735),(1238,3246955742287815188500),(1239,8449428533810962776118),(1240,752158315597078564),(1241,1783483732595425356),(1242,463906499706937385),(1243,1099008066954502308),(1244,3837215526049129201672),(1245,8523251547150365376681),(1246,6778478633),(1247,6778478637),(1248,35737148137504),(1249,9003002017000365522994),(1250,531485236082286662),(1251,9113754549483296104617),(1252,463926292795432998),(1253,391847256133091353),(1254,55529028526100),(1255,193135270555792614949463916548),(1256,450596),(1257,31133492715770148257153028),(1258,3691298838),(1259,28039962624009),(1260,8265132254051043573908),(1261,995381289220677764),(1262,1148545463832297670),(1263,4989995228812229313033366214991942),(1264,860279345967980594),(1265,4353877509441516658758),(1266,213857293451268),(1267,69826907979838),(1268,4353868500592994476102),(1269,753684),(1270,202682325807570962),(1271,1144045712361414830),(1272,77078134754982088820949046),(1273,9445602264933326987424),(1274,9445602264933259878560),(1275,140203236565190),(1276,1040476),(1277,1008908577555193897),(1278,105559626555456),(1279,1810468),(1280,15436316791),(1281,837753096594858008),(1282,3691356201),(1283,12953501747),(1284,869294794915364909),(1285,125355600224293),(1286,531458844850053158),(1287,12953501732),(1288,3579082729847171317777),(1289,5571448186699267104850),(1290,1076465322825826422),(1291,1351829),(1292,139650930270334),(1293,1062975419295539364),(1294,6778445869),(1295,14610312257018176045100),(1296,1351735),(1297,6778445865),(1298,215425142586392244015402713092),(1299,4161200166),(1300,35666780062882019517390879),(1301,35737148006417),(1302,56629010030633),(1303,125355868626981),(1304,292185285143130409415026720791),(1305,292180448849484069200078495783),(1306,10469777497),(1307,1153061708111863998),(1308,1044961020786090153),(1309,23576414872910430543740944),(1310,9408902454662783312048),(1311,1044961020786090148),(1312,38387305910397901178519568),(1313,74355727132375418844422291),(1314,842267698854887468),(1315,1153061708850094270),(1316,1071986469458567338),(1317,855784546460819582),(1318,23575750736078931868385284),(1319,8523710556),(1320,8449410519962276364451),(1321,3837386668332527419400),(1322,6789181034780523896965),(1323,1112518865702125732),(1324,26642554900),(1325,139648178307161),(1326,4353927054535982620710),(1327,9408708773487305949344),(1328,1144000625471078444),(1329,8191345281055680061594),(1330,729663412841947161),(1331,729666712316706905),(1332,193137688518112311398983925764),(1333,55617339989819574940057736),(1334,3246910701343672049672),(1335,3286111874179291240596150509764612),(1336,9408902454662380519569),(1337,631424986201295598368830259334),(1338,1130524467246309524),(1339,12215083159),(1340,69822948237350),(1341,73753035317191154599231620),(1342,3837170490052855488520),(1343,1143998427992055934),(1344,1053962173263855674),(1345,35738289020969),(1346,1053962173263740972),(1347,83021651206199),(1348,1053962173263904832),(1349,4353895527687310065702),(1350,463926291654434857),(1351,3763460089245669244944),(1352,1035953267144441901),(1353,15089873544343584096289),(1354,59380540940329),(1355,14610393306415957008400),(1356,40878466961410817424006821977403351122),(1357,572022030372134943),(1358,831925026319285443900576366608),(1359,1053962173263708200),(1360,3246919708542524096529),(1361,572024230804463647),(1362,35738087710761),(1363,495452590638030889),(1364,35738087579673),(1365,53332220174368),(1366,5071211541165355067697819817230470),(1367,468400752277372933),(1368,396351403905458196),(1369,499958389288804420),(1370,53330676416537),(1371,2056284),(1372,531457195313979417),(1373,35737819144217),(1374,9003074083389556687011),(1375,14610172622886114959385),(1376,69823350923296),(1377,31433584114150981452881941),(1378,14227808281),(1379,1157550457016320096),(1380,35736879570961),(1381,3246847647099859902472),(1382,14905257468874591666192),(1383,572022031244550199),(1384,572022030170857531),(1385,351316509022560281),(1386,9003069581441411424420),(1387,8523735147),(1388,1071984270166646947),(1389,69823350825001),(1390,2109588495269298967992738181750792),(1391,1153061708850094302),(1392,8560081976655387877385),(1393,38387748686308213397405766),(1394,69825834000446),(1395,335907),(1396,116560716038185),(1397,4501537038671725346866),(1398,204819),(1399,1153061708313116735),(1400,15301681193),(1401,116559775752233),(1402,123158255738976),(1403,123158255108140),(1404,20272937941219549022894557490112086034),(1405,32947139699609123953123365),(1406,572024230268117079),(1407,572024229194113079),(1408,29319919509874975954878481),(1409,1022435876964696212),(1410,1148547112696766647),(1411,887309743919513732),(1412,1058448727910678691),(1413,32039744327098153717481476),(1414,4353854989794112364614),(1415,77380661308244186231382176),(1416,73752887702700670785831116),(1417,1112512817314111641),(1418,1013427026160492697),(1419,69823350890518),(1420,55617007930405251917725829),(1421,3173164278886158188548),(1422,27203708975713964217704478),(1423,69825498456095),(1424,53330676473887),(1425,102266796204086),(1426,9003002018649834152084),(1427,9076838541686392299686),(1428,8671001134076987064454),(1429,178672921362436),(1430,35667370430758769427931209),(1431,35667370430758769427734575),(1432,4685909891718998056985),(1433,77078097897524392185446578),(1434,33249297426088779860983830),(1435,38387933023129164310626320),(1436,1787984582302801971),(1437,1040435979809480854),(1438,8449446546009173213228),(1439,609122116668419432823647404168),(1440,10256632915856673923093),(1441,7181475932),(1442,1026943868866396205),(1443,9003002017000364482581),(1444,314468809833471633321965903888),(1445,4501460470879043747865),(1446,26642513945),(1447,9002984002601855434802),(1448,35667112104275346289401878),(1449,59380608049220),(1450,32040113316027771239383056),(1451,104465954168967),(1452,53330676359185),(1453,328789163828871193),(1454,262472608100391528860559532080),(1455,35738289102889),(1456,14610298741271021862988),(1457,1783492529762345038),(1458,1148549307223376006),(1459,794715),(1460,9113790569483148492948),(1461,69823350890534),(1462,3247018808627530489881),(1463,3800421132487614578713),(1464,69823350923288),(1465,436896994691325960),(1466,119),(1467,3355762723),(1468,876589),(1469,55617340003333672759754888),(1470,9445804952208480247977),(1471,35667112131297494145056841),(1472,9445764404414980137129),(1473,436900846807162889),(1474,1153061709118496927),(1475,8707894644216719245411),(1476,14462598670296438546457),(1477,65288783422205408773832849),(1478,11216075287318893994000),(1479,218259836411922),(1480,57181383196708),(1481,6778806313),(1482,7010605021755530354789),(1483,4353900032388126613551),(1484,468429889805295624),(1485,119687235224578136406892576),(1486,7969822189595405746312),(1487,8523220017553987543176),(1488,65288746528717261757423752),(1489,7748456757111532191891),(1490,3579064711051554848799),(1491,2804229396312455528452),(1492,9445881521098995540151),(1493,38084742337527627343306777),(1494,827437),(1495,876645),(1496,125358553686061),(1497,3800358068347996520473),(1498,9445881518899301408958),(1499,77077544224957612397109392),(1500,9408938480159858057399),(1501,1022384193541914674),(1502,8227927965295285297234),(1503,633902378359595158536289648774),(1504,1148555360443310255),(1505,57430765657765662059315344),(1506,70126146975193350909526149),(1507,572024229798092847),(1508,292185285143085369019565654038),(1509,604186074244222532060219474068),(1510,128657491853384),(1511,70124486732196270763475077),(1512,8560118007651766509701),(1513,70126220762173494709846185),(1514,9408668240540568248489),(1515,9408681751338913300631),(1516,9408663734191557648528),(1517,9445881518900173562039),(1518,69826908110942),(1519,9076626847213796245663),(1520,125358553055273),(1521,262473817026211141840735059986),(1522,31435650374687562141933576),(1523,1783492529426800718),(1524,16322195845417702990692356),(1525,3579082729848782200849),(1526,9076870068535265927331),(1527,70126147015730145602445445),(1528,9076640358562769789097),(1529,8560158545546373832856),(1530,9076667381809868628134),(1531,1040457421293019305),(1532,1112518865903722660),(1533,56524071293054690513903766),(1534,1144042962843959422),(1535,680091924392255496),(1536,3800421132487614603289),(1537,29017724903441614231683096),(1538,65288783480748355303391368),(1539,9113736533434378256516),(1540,119687235161515096971542558),(1541,130857454854279),(1542,140204578537530),(1543,7121204404911619604625),(1544,9445881513402212679855),(1545,56628540153878),(1546,9445881518900173955262),(1547,74356059205296692592320662),(1548,218255809880082),(1549,6778789965),(1550,1153052362330144817),(1551,212949262803023434589264822288),(1552,18112881628078557489857708516551311364),(1553,1099007517265797284),(1554,463924643527991334),(1555,572024230804963375),(1556,6778363924),(1557,1941631),(1558,3959791642),(1559,1148553157863170223),(1560,77379554463064067738435732),(1561,6174646317),(1562,38387195193896963911598121),(1563,8560320691627646886052),(1564,47832917008409),(1565,69825498636350),(1566,75566940623002805772632227),(1567,572004985794387993),(1568,1053968771273293926),(1569,8523251548799699968166),(1570,4353679326865300561939),(1571,572022029097115703),(1572,1148555359436677303),(1573,1035934027704221740),(1574,14499672300780288917508),(1575,1053968221517553861),(1576,70730204146700837344026786),(1577,1053965472738410592),(1578,128657491853398),(1579,604185469892033728732838142116),(1580,783714856385847430),(1581,8523427187535832834217),(1582,1148520721598955670),(1583,31435502800738821360656454),(1584,75566387153117803982545065),(1585,42374132442590650273090883088098410644),(1586,1153061704890245231),(1587,1108016365720846502),(1588,864747758203494464),(1589,5354813653491273922465216791248900),(1590,1153061708312854623),(1591,42540468171751524251965301497614753817),(1592,619044377030187124733630783666),(1593,1130534363857346729),(1594,15435898921),(1595,9408947490108965511337),(1596,1148544913740710057),(1597,69822255308815611099938950),(1598,4706086070781728003655163123613830),(1599,1053967671761666148),(1600,153137232348356612),(1601,55616823408919120069165201),(1602,1053962173263577112),(1603,8707894651364685750405),(1604,69822587350213336656715910),(1605,55617081717386495296479377),(1606,8781713156152967176329),(1607,105557411708972),(1608,6789122479188201340937),(1609,69823350923290),(1610,29017097655594662542688280),(1611,257520848090868980952139595793),(1612,89070979195029),(1613,729669461565677654),(1614,314473646569893875051563532364),(1615,6778331156),(1616,348485036797887850068848486601854429479044),(1617,74355727132375419582750886),(1618,15301681255),(1619,4949452701291341560548644437032984),(1620,76773209737630265895862390),(1621,73753109104164151171391636),(1622,679972),(1623,75869098223371226418159803),(1624,102816551452716),(1625,35737819275309),(1626,604186074318050032504494243974),(1627,8449437544858776797320),(1628,8449599696438547390597),(1629,85768819892295),(1630,8486204900325758533654),(1631,38386936898943137553391640),(1632,29017097570010325697363977),(1633,68916040527927558104449156),(1634,4353850486194484994118),(1635,35667149065323534627414051),(1636,4353854989794112364566),(1637,8265100700813488201824),(1638,55616233081580814252646462),(1639,31435871735624143573909512),(1640,26642554905),(1641,56219404507604096649740310),(1642,29017097646578666389569545),(1643,4353827965996116385811),(1644,12483526676),(1645,4021714505177285935108),(1646,1130529414847176891),(1647,74357940935341590908985522),(1648,604185469892033728732838142157),(1649,4021867642411983519822),(1650,572009935274623021),(1651,15053034109838933213229),(1652,71335257478450639304687707),(1653,391847256401567769),(1654,83566776385560),(1655,86316495093804),(1656,4832313388),(1657,89070643503128),(1658,980486897386778786308576092185),(1659,52781793108013),(1660,436897547668693017),(1661,77078245480478680806457478),(1662,8264979114614571147327),(1663,609124534778335602060003836054),(1664,9408681751889541742758),(1665,23575861470594266571153424),(1666,1035930729169338412),(1667,1035914232803573804),(1668,1026907033414615084),(1669,12483739699),(1670,9408965501206054174854),(1671,5192928277777118418234261931958406),(1672,74223947800647),(1673,139652943732894),(1674,604183958513348725470259347619),(1675,519994362848713737483528077444),(1676,15302230123),(1677,3691356195),(1678,26642587673),(1679,57181383008292),(1680,70126146975193350909771939),(1681,1783483733065187404),(1682,8634085154322931490912),(1683,604186074428730512342263701668),(1684,77379702023489913466724504),(1685,3431247536591793700868),(1686,28109111892680148032569348),(1687,9408659227293394673689),(1688,391848905669009433),(1689,240188176235921611682650202128),(1690,1783492529158209581),(1691,19608181976366408559500213862661472272),(1692,130307430506668),(1693,1148544913740472486),(1694,14610298741271021961294),(1695,14610307753418347462734),(1696,14610307748470075277357),(1697,59380406493220),(1698,38387158345455809426104365),(1699,38387748641263419956707350),(1700,69825834000443),(1701,105565599039524),(1702,9445881518899703799991),(1703,531478637602889778),(1705,193132550140657091455962226704),(1706,9683608118112069390824661834409544188642365521938),(1707,8523251547150365360297),(1708,4501537032623471943730),(1709,454916344157528101),(1711,864777446896435241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac1f585af0e71 0x229437580c519ae 0x13542ee883d108a 0x1a3406984d309ae) (w 0x24ec0e781df03a6 0x352c179867511ba 0x211c5ba883f104a 0x357c42183591092)) (q (w 0x211c4fe82150ed6 0x199459942158ed6 0xaa407b8d548bbb 0x14e429b861b064a) (w 0x27a42bd84f30c4e 0x82c1f584a3184a 0x231a30dc59f0caa 0x82c60f47398cea))) (q (q (w 0xfac637476b91e2 0xd7a452c6530b2a 0x2e3c5a548f18bb2 0x2d324fec66f17ce) (w 0x34746824b33971e 0x101c14485ce9697 0x1d9455f84d90776 0x152c43f8b4b0e9e)) (q (w 0xb2c6834b4b8856 0x2d3454b8abf0776 0x2d2c1b5837310fe 0xdcc28689f912e2) (w 0x1f4c572836b106e 0x20dc1ac87d29697 0x172c40489bd183f 0x227c2ce8327132a)))) (q (q (q (w 0x5741528cc098df 0x5761da823d0486 0x33063478ce70d19 0x19142398d150799) (w 0x260c55e4ce78c9a 0x17442eb800c9a0f 0x134c246888c9a2b 0xc5434783d101a6)) (q (w 0x19b4320862f0d86 0xc9e44f859d064e 0x16b435184910d35 0x1b3c39a86cd0dce) (w 0x2dd406284bf1832 0x74c0ef81d90856 0x16bc39e8a1e8dcf 0x59415186e70c56))) (q (q (w 0x318c43584a11146 0x2374069888d0912 0x1904321887f05e6 0x10ac269854b0c6e) (w 0xf440e981d90d1e 0x1a342e181cf0ad2 0x18bc1938b750cda 0x7644048c1f0c7e)) (q (w 0x1b9e68287d28547 0x34c41b89851119 0xa8c186831505e6 0xc9c336868f09a6) (w 0x1a1c3428c408547 0x8bc47f82a2864f 0x1cf633688c68547 0x18fc39e88e50ac5))))) (q (q (q (q (w 0xa8c3f785a70c5e 0x18fc670473d85e6 0x1a1419385a70c5e 0x1fbc39e88370d0e) (w 0x110418743278546 0x30660ac89d10e7b 0x195c60c4c1f85f2 0x306633a836505f2)) (q (w 0x2c842204d4b90fe 0x2f626a8cb7506ca 0xcfc08083051906 0x8646458bd89aab) (w 0x339a645c33f0606 0x228a673c47108fa 0x19d433788370722 0x2ac40af88ae9abb))) (q (q (w 0x1a2a6afc0f10232 0x35026b0c67309aa 0x1c2c62785c30976 0x150410985670ac6) (w 0x2f405f8773064a 0x308c4bb830f05da 0x7640ea87ef0b4e 0x2dd443f864d13a2)) (q (w 0x287444f4d6385e2 0x34146598a211ac6 0x352c41b888d1642 0x26fc44f4d638fa6) (w 0x359e257886a9acb 0x59c051802114d1 0x46408f83b70776 0xc3c17a8315031a)))) (q (q (q (w 0x36437686fa94d3 0x18ac1a880c50276 0xa2439a85af0b66 0x1a3448b84d709aa) (w 0x2dd443f86750d1e 0x233401382f3021a 0xedc1b486fb91ba 0x35a40c386fa9ad3)) (q (w 0x16bc29d46fb906e 0x19d434689170c56 0x1bb406c8003018a 0x63c1b38c090112) (w 0x1bec1dd83b5030e 0xbcc46e88cd004e 0x4345ba887f106e 0x26944bb87728a77))) (q (q (w 0x227c37dc33f0b4e 0x34140ec81e50fde 0x35a64b283a10cce 0x1bec3f788ff1371) (w 0xd644048bad113e 0x7c4b283a10cce 0xbd408682f70dd6 0x22346b48315061a)) (q (w 0x358c41087d30a76 0x21fc5d58d048a77 0x14cc39a46fb8f6a 0x44c249862b0b5e) (w 0x340c27780a3023a 0x24ec34684d709aa 0xbcc55486751756 0xa743e986fb106e)))))) (q (q (q (q (q (w 0x29a41db83bb01ae 0x14ec3da818d15da 0x2dd443f88a31ace 0x351468241139ac6) (w 0x1f4c3a2883713f2 0xe3a089c11310fe 0x35c381438f96b2 0x14ee68e8d348a67)) (q (w 0x14ea237cb7508dd 0xd6c41b88090cea 0xd4237dc87f06ae 0x1bec3da470385e6) (w 0x1bee089884b0fa6 0x1e944518c3b1129 0x6943ca83c706c6 0x44c425834105ce))) (q (q (w 0x135456b87189373 0x2bf44fc82a909ae 0x228c44a866f12b6 0x212c2d389b90d72) (w 0x266c62549b98226 0x2b5e3f78357106e 0x1bec089884b1372 0x348237dc7d3113e)) (q (w 0x18c5e249b98432 0x6746178bd89757 0x1ae452f86671322 0x20225e2c33b05ce) (w 0xd5c1ad8837137e 0x44c42586fb0fa6 0x1bee1ad87d28227 0x2692625cb8f1365)))) (q (q (q (w 0x18c0328773110a 0x3486333833f0f2a 0x34d60ce81271251 0xf6c014802b0625) (w 0x34841828bd88627 0x2841ff4d2180ca 0x358e33d80049a8b 0x29ca389c67b0e25)) (q (w 0x20da6b3cd0d0356 0x20243e9835719ee 0x1bee37d811310fe 0x227a67bc36b1ac5) (w 0x1adc4668d5b1a52 0x3524451880910fe 0x212c44681131136 0x231c5384d698df6))) (q (q (w 0x2d2c4518d0d05d2 0x226c3ca83270b4e 0x227a6b5c7b50226 0x20846b48d6b11d6) (w 0x22341798d4b0cea 0x1b9a6b4c6fb1096 0x35a441b868d0b96 0x1f4c4758d048dcf)) (q (w 0x35a441b86e70c46 0x2f544d281748dcf 0x1ff418083a10cce 0x2d2c45186b71a52) (w 0x8bc3da86e7113e 0x44c44d86fb1096 0x5d66b48837111a 0x1b9e0ba8c6f0fdd))))) (q (q (q (q (w 0x2b5e3e9817515ad 0x1392637c1d91a09 0x256444a8905177a 0x208417786290cce) (w 0x1e5463789d1061a 0x2d2c45186b716ea 0x2b5c42587d30f6a 0x1fbc089889b0dce)) (q (w 0x2aa436644e582ea 0x2b242728837154a 0x21fc56b884b19a2 0x19340ba87ef0f6a) (w 0x16f20bac88d0dce 0x166c43544e58576 0x1b9e0f285cb132a 0x2b5e1798d5b0619))) (q (q (w 0x20da637c11310fe 0x1b9c4048c6f06b2 0x2c142eb8c408dcf 0x20dc1be82e914e2) (w 0x228c33a86b71a1a 0xc9c2d38b4b1ad6 0x226c3ca86e7113e 0xd2444687b50226)) (q (w 0x1bec4258175068a 0xb5460841758fa6 0x32e4481877285ab 0x44c44d84b50c9a) (w 0x5741dd437d82ea 0x5d4086887f18ea 0x34140ec82c70226 0x3412373c7ef0fa6)))) (q (q (q (w 0x183a37dc7d3175a 0x1adc4a88a7116ca 0x18ec43086aa8ee7 0x31040a384dd0a02) (w 0x1a0c3ca85d10bae 0x51e089889b0d6e 0x3fc1a981f5116d 0x33ec0bf863d17f2)) (q (w 0x2341d28505027e 0xa040a38773012e 0x1bec44f85a71a0a 0x69c3ca86830dce) (w 0x44c44d81750fa6 0x3fe27b8ce4812f 0x9d452485e10d36 0x22542388aad0ba2))) (q (q (w 0xdf41ee84891206 0x2dd443f87950c9a 0x121c58a8b130cde 0xd6440484b514ea) (w 0x228c44680e309c6 0x44c44d8175012e 0xd644048a910fa6 0x25e3e980971146)) (q (w 0x4fe04b8d49106d 0x12d419384e314e5 0x226c0ba81a70f2a 0x20dc6a588210226) (w 0x4fc451888d012e 0x25c41b8d650fa6 0x75c2a685b8827f 0x1a342e28895119a))))))) (q (q (q (q (q (q (w 0xbcc5ba887f0b36 0x21ac04b88370cea 0x4fc4a48808828f 0x227c6a58821067e) (w 0x5d404b8837028e 0x34846a488a2827f 0x5d46a58821027e 0x228a09fc097106e)) (q (w 0x1e543e98cbf1ace 0x434089889b10fe 0x4fc3f782a302ea 0x25c41b8d4b1042) (w 0x25c41b893b09a6 0x4fe25a888c812f 0x5d4089889b012e 0x44c09f889a812f))) (q (q (w 0x704451413f82ea 0xd8c45d88791042 0x1e541178341078e 0x25c42581b316ea) (w 0x51e089889b02ea 0xb9c1e38d5d0d1d 0xd54404417f8682 0x25a449d88ed106e)) (q (w 0x70604b884b09a6 0x134c0e0817f0fdd 0x226c35e81750366 0x5fe04b884b0226) (w 0x35741c68147106d 0x1e541a082e7078e 0x5fc09f898708c6 0x25c42581b30d7a)))) (q (q (q (w 0x51e0ba81131136 0x119c09784a91425 0x32e42448069112a 0xf44361889f0c9a) (w 0x261c231888d090e 0x4fc29384eb10d6 0x6cc35e817f11fe 0x44c44d80971096)) (q (w 0x2dd40a387ef02ea 0x208419e8ca08383 0x70406980e51196 0x5fc4c38463028e) (w 0x212c0d987950d7a 0x44c44d8175012e 0x1d2a04bc88d027e 0xd5c3b8411386b6))) (q (q (w 0x4fe0088007001e 0x14ec0a3c3590e95 0x643c4866f0ee2 0x1e5c0088007001e) (w 0x22c04a878118ba 0x1dfc02180450126 0x1ddc19e808482eb 0x2543c08c5d02ea)) (q (w 0x10c02280930116 0x5d63bf8b570c9e 0x1ddc3b88b130ef1 0x5fe0088007001e) (w 0x331439d853715c5 0x1e1c3c4859507d6 0x14344b889f90856 0x3c3b841c1895a))))) (q (q (q (q (w 0x1e5a151c011000e 0x10c0228c5d0382 0x5fc33480970c9e 0x1e040ba877f0f1e) (w 0x5d6049808b012a 0x25c427b85e319c5 0x1e244fc869f0d3a 0x1434337878f0c9e)) (q (w 0x30ec00c417f812e 0x1e3c0ba836302fe 0x44003800f0cd2 0x2543c08c5d0f2e) (w 0x10c02280930116 0x338c4b841758efe 0x13dc4ad878913f2 0x194434e85e30d3e))) (q (q (w 0xc0419c83630cde 0x10c0228c5d0f2e 0x1e143c7836315ca 0x1c18083390716) (w 0x31743cb8011001e 0x1e040ba8043008a 0x1dfc04a80930116 0x4bc0d3877082eb)) (q (w 0x3c0bfc30f01a6 0x10400880070086 0x5d448e84b505e6 0x70604580950126) (w 0x2a9448a80c515d5 0x2dd43c48b59071e 0xc9e1798159061e 0xcfc12b842d065d)))) (q (q (q (w 0x10ac26a83270ef6 0x2334346868f039e 0x1c00781c10032 0x5d433a80410022) (w 0x706022877f0086 0x15d2193c78915a5 0x331439d89d30b5a 0x25c3c383eb0b2a)) (q (w 0x14346ad879317ee 0x19543bf80470f12 0x2d3a1a9c1750856 0x292c31a86490972) (w 0x643a288db06c6 0x23343bd80d706a6 0xbcc193830f15da 0x24c48e877f0f12))) (q (q (w 0x1a3c346808b012a 0x33cc007800714ce 0x5d433a878f0022 0x266c08941c18382) (w 0x3c19d877b0ee2 0x5d43bf8011000e 0x59469688cc8227 0x35c06a834d069e)) (q (w 0x44679830f13f2 0xc9e1798b750cea 0x1c00781a50ee1 0x32643b843538022) (w 0x4b40088007001e 0x104021832706a6 0xcbc1b183970f2e 0x1dfc02280430226)))))) (q (q (q (q (q (w 0x44e0ba81c10f06 0xed446682830009 0xdac33d830f12de 0x5fa002c2f30ca2) (w 0x1c021800f05e2 0x128408980410022 0x33cc259878682eb 0x1e3a0bac01102ea)) (q (w 0x3c0ba8019094a 0x126a0bac011000e 0x1bac585817f817e 0x1eac3c981d7175e) (w 0x4bc24481810c9a 0xc3c18680d3004e 0x13ac2848471098a 0x24c02087890086))) (q (q (w 0x44003800f0032 0x5d4178878f021a 0x5ba0e0c1130cae 0x5ba141c4890c5a) (w 0x1c520b7c6830c76 0x5bc14184d31422 0x1e041b1825b0d06 0x35441db822f057e)) (q (w 0x6943c283430776 0x24c04580450f12 0x3c00c8317012a 0x18640e08011000e) (w 0x10c069812f0302 0xbc418681cf0082 0x3c3b8811302ea 0xbc41878011000e)))) (q (q (q (w 0x694097416f8226 0x5bc042877101c6 0x44c32b80410086 0x5be0088007001e) (w 0x44c0e0c0d31195 0x1c0b787788507 0x29ba0b7c011001e 0xa9449980210376)) (q (w 0x22bc314846b064a 0x464050850f0936 0x3c07a8d5f0236 0x44c32b8011000e) (w 0x19d40dd88d88043 0x44c1788789119a 0xd4e35c86ae864f 0x1d2c19383590f01))) (q (q (w 0x35c47583250ee2 0x2474326879305e2 0x22c0088007001e 0x8407a80950126) (w 0xc9e0ba81130cae 0x13c41bec3530ebd 0x247424484670936 0x22c0088007001e)) (q (w 0x10b626980950126 0xd944b5837d0f05 0x44003800f104e 0x51a1bec3630226) (w 0x1dc43c2836d121e 0x1e2426b84d5085a 0x14241be8363064e 0x3d401080d30126))))) (q (q (q (q (w 0x33cc32b81750f1e 0x3c00c811302de 0x1de20a3c011000e 0x34c26981471242) (w 0x5d43c783270042 0x3c00c816f19e6 0x1de20a3c011000e 0x44003800f14ea)) (q (w 0x30e4089437d89a6 0x12243bc442d8f1e 0xdf421681470c76 0x1e3c01080d3064e) (w 0x1c007801909a6 0x5d4008816f19e6 0x2acc2d087928043 0x115c5478c0b07ea))) (q (q (w 0x2bf42f085730f2a 0x126c0c5862108d2 0x351c1c184a70a26 0xbc419282a509e2) (w 0x195c0ba8c3901ea 0x13144a941478226 0x11435a858b0a12 0x17c43328093008e)) (q (w 0x22c04a8093123a 0x1d7c0898c3906c6 0x5bc6798021028e 0x44003800f0032) (w 0xc4606b8310864f 0xdf60898d111165 0x46408e801f0d91 0x26341c3818b0e42)))) (q (q (q (w 0x61428a43f58f12 0xdf423583f502d6 0xc9c04b820d1276 0x30e419282a5028e) (w 0x1c007801905e2 0x3d4010865702ea 0x440b78cf30226 0x44c1b68d32828f)) (q (w 0xee414d86e0830b 0x2940c2831f189a 0x145428c801f09da 0x6344588119023a) (w 0x643c480f5028e 0x5bc6798007001e 0x44c32b81750022 0xa0c55b878f0042))) (q (q (w 0x62c58040218042 0x8625c8020814b 0x2c9a0a3c05714a5 0x335c1f587950cca) (w 0x23b417687930ef6 0x1dc41ac877d143a 0x11046a8836d0f02 0x214458830f061a)) (q (w 0x11c02287890f0a 0x6404a80930116 0x1e1c0088007001e 0x5d417880210f1e) (w 0x1d7a0b7c1130cae 0x2fc24d84f113ee 0x1e543c986eb018a 0x1dec30d8a2303a6)))))))) (q (q (q (q (q (q (q (w 0x1dc40d288510682 0xc3c18680d3004e 0x24c02380410f12 0x1c0078019062e) (w 0x1e3c3c3810d0022 0x195c0ba82f10042 0x1b42010c16f0226 0x1fa020c0410086)) (q (w 0x30c4587817906b6 0x1e0c3af81ad0d76 0x33cc07a8d3112d6 0x44c045878f0082) (w 0x44413877109c6 0x10e0108007001e 0x2ed4326853d1a4d 0x150c33285c30f26))) (q (q (w 0x1e5434681cf1ab6 0x1aec4528675119a 0x25ac3c183630ebe 0x1e3c07a8d311872) (w 0x1e2425a8cf30f0e 0x842868047008a 0x3c008811302ea 0x7040214045800e)) (q (w 0x3c4138113008a 0x1c3bc8011000e 0xeda021c011001e 0x12d4020404582b6) (w 0x1e0c09f80428083 0x1ddc020891c808f 0x254049808b0ffa 0x1df4476877b062e)))) (q (q (q (w 0x1d7c1ac811305e2 0xa8c1878c4701a6 0x841788043008e 0x1e240088007001e) (w 0x185a003c1130cae 0x1832007c2e70b4e 0x15b433540118ba2 0x1062d080968043)) (q (w 0x16f2021c8b9012d 0x14f404b40478ada 0x24e2bf80968117 0x25a04ac5f1012d) (w 0x161c04b41138b02 0x5be2c28096827f 0x8b20bac58b012d 0x15b411541798ada))) (q (q (w 0x8ae2b685fa830b 0x16a2116c669012d 0x168c04b42838ada 0xbb62d280968547) (w 0x25a18fc56d0f49 0x88404b43278cca 0xdf62a280968443 0x25a1dcc5eb012d)) (q (w 0x17cc04b43f58bee 0x8961128096885b 0x25a10dc21b012d 0x89c04b421f843e) (w 0x129e4ee8096844f 0x23fa276c97f012d 0x2b6404b453d8ada 0x151651e80968a87))))) (q (q (q (q (w 0x25a2bfca99012d 0x2e1404b458193ee 0x161e4a080968b0b 0x25a2c5c9b7012d) (w 0x25ec04b45a19676 0x169649880968b47 0x25a2d4cb27012d 0x210404b427184e2)) (q (w 0x7262b681c88b7b 0x25a2f5cc67012d 0x22ac04b40b5816a 0x17ce62480968be3) (w 0x25a2fbcc61012d 0x28dc04b45fb928a 0x193e2b689aa8c33 0x25a332c56d1401))) (q (q (w 0x238c04b466998f6 0x1b465be80968cd7 0x25a373cbd3012d 0x243404b46fb98b6) (w 0x1dde5db80968ee7 0x25a3bdcc89012d 0x2fdc04b46f58dea 0x1dfe4dd80968efb)) (q (w 0x25a3c0cc73012d 0x32d404b478397da 0x16fe2df80968f0f 0x25a159c2b3012d) (w 0x2e7c04b47899312 0x1e4e2b68cbc8f1f 0x25a37cc6f9012d 0x343c04b45f98bf2)))) (q (q (q (w 0x160e2c180968f2b 0x25a3cbcd3b012d 0x355c04b47a592fa 0x17762ee80968f57) (w 0x25a3dac9a9012d 0x31e404b47d398ee 0x20266a680968fdf 0x152204bcc43012d)) (q (w 0x15b427245498ada 0x17d41cc86b089cb 0x14ee337853a8adb 0x1cea04fcc6d013d) (w 0x25c434785c9198a 0x14c42ba85e30cde 0x14345ba872707d6 0x88409f48218b36))) (q (q (w 0x359a413c2ed045a 0xbc43c58bb90906 0x34c1e683cf061e 0x105c54084e3181a) (w 0x1de40038419081a 0x209a241c75f0ee2 0x1d8464f875b1042 0x640e788570e92)) (q (w 0x1f0c0698a69062a 0x170c4fc878b09a6 0xf241e58971187e 0x1c3bc83cf0e4e) (w 0x12f4440475b8eea 0x1d2c3b889fd0e76 0x2ebc2e489f915da 0x19343b08971127a)))))) (q (q (q (q (q (w 0x1c9c20b84190eb6 0x1c3288779081a 0x172c511882c8eb7 0x19cc2e188570ec2) (w 0x1a4c06b81cf0ce2 0x27ac4e88aed0d1e 0x1f0c5dc84d30f16 0xf341e787270792)) (q (w 0x105c540875f0ef2 0x1e2e0038419081a 0xc4433981d71841 0x25a43478693061a) (w 0x20865d78aed175a 0x237453484830031 0x2d4a241c72701a6 0x166c39d83d30b92))) (q (q (w 0x1d845d787270e92 0x1d6c24187c30c9a 0x34f4003877909a6 0x1d845998baf0e4e) (w 0x1d6c24187c30c9a 0x1c576877909a6 0x1cdc28e861287a7 0xfac04a85850d56)) (q (w 0x1adc3ba8749198a 0x135434680190b86 0x2eb43a583d30ce6 0x18b4317864d0ec2) (w 0x1d7c24187c3090e 0x134c3bc83c90eb6 0x434533800716ea 0x1d84326878a87a7)))) (q (q (q (w 0x27ac06988211276 0xf4c3bc87270eb6 0x32c440643d394ca 0x354c1b389788907) (w 0xc340ea830f1552 0x130449f472785e6 0x19d4346893b185a 0x1c9e51587268eb7)) (q (w 0xc7a04dc0070135 0x1c1c6431f800e 0x1e2e0038870871b 0x21d239bc0070e6d) (w 0x1c43c482d800e 0x2106003887c906f 0x22ea425c0071109 0x1c2064851800e))) (q (q (w 0xf3600383cc881b 0x105a20cc0070831 0x1c1e74417800e 0xf2600383c8879f) (w 0x21723efc0070fbd 0x1c408485d800e 0x218600389509023 0x2c1a435c0071651)) (q (w 0x1c4af4871800e 0xcde003833690eb 0x2d243cc0071249 0x1c33440b5800e) (w 0x676003819c8cd3 0x1f0a3bdc0070ef5 0x1c3c347c3800e 0x21f600389a28f0f))))) (q (q (q (q (w 0x17e2242c0070909 0x1c63e45f9800e 0x1e56003879490ff 0xf2440c007177d) (w 0x1c62c403d800e 0x22360038ca8910b 0x2f1244ac00719cd 0x1c69a489b800e)) (q (w 0x227e233848c800f 0x85a451c2e50d65 0xcc210bc30704e6 0x3d44b54273942a) (w 0x11602284409157 0x2c64220c1030135 0xeec0ec815c9163 0x22de19f877e9167))) (q (q (w 0x21e445cc103065d 0x1b521e1c3410786 0x16e02d806d0dba 0x226a036c33d14bd) (w 0x21441e346d5872e 0x1eac03288508dbb 0xabc42583aa9137 0x183c05c817d1082)) (q (w 0xbb405cc6ad0d56 0x293437f42af812a 0x199c5ed43ab90ee 0x23660ce81349177) (w 0x67405680b30d65 0xcdc1c98851129e 0xe4e1a08219134a 0x4d2471c8511059)))) (q (q (q (w 0x17bc04d48ff80ca 0x17dc23985bc8bdf 0x5ba2dec22d0442 0x254355490d85da) (w 0x24963228568923b 0x1ab2498c3570f9d 0x27624a0c327012a 0x25166298c4f09ce)) (q (w 0x160e020808b0b05 0x25464028a050fd5 0x22424afc8eb1131 0x9641a087b11872) (w 0x226410082e70b4e 0x1cf24bcca27143a 0x25e442383b702b6 0xc8c4a889d1039e))) (q (q (w 0xbc44028b7510ee 0x25462a083ce8e7b 0x257a4bcca051009 0x16024afc80505e2) (w 0x1934444497b87e6 0x1a340e785c30b16 0x25ec44e866f13a2 0xaa42f4495f92be)) (q (w 0x25fe66b86ea92fb 0x27440f181d5061e 0x434448886707d6 0x219a4c3c2f116ea) (w 0x211c35c87b1114a 0x1fac18b889d0ffa 0x257c45489870f62 0x20ca3fec80512f2))))))) (q (q (q (q (q (q (w 0xdec42389319262 0x224239ec73d06e2 0x256239ec73d0ffa 0xd7c4628019019e) (w 0x26c43a82b517de 0x26e40b98bf3016e 0xcec17386b914be 0x2de2d3873d103a)) (q (w 0x308c2e18ce9127d 0x73c0f1868d0d9e 0xc3c18a862305ea 0x1222067c64d15da) (w 0x193423884df0972 0x11cc0f6803c82e7 0x14fc3a08c230ac2 0xad632685a70ba2))) (q (q (w 0x34c15a81731289 0x20cc18087cf019e 0x2dc42382790e4e 0x207440288770cce) (w 0x169c11787b10e7a 0x33d41ab8846816f 0x279c6138c2d1066 0x26cc25e84c10f9e)) (q (w 0x27e44b88b790b9a 0x347405b889d0cde 0x1ec44028b7510ee 0x2dc5d68898816f) (w 0xa9411d40b7900a 0xc5455f8117019f 0xb1c1dd8a831a3a 0x24c20b9c1d910ee)))) (q (q (q (w 0x1ec40b988471336 0x2de40280b70fd6 0x34020b9c2011a01 0x1d06100823b8602) (w 0x23341778d011065 0x15e23fec1d911da 0xbbc313883302e6 0x5ce5ba830d119a)) (q (w 0x187c41987410af1 0x1d065ba868d117e 0x158c469864717b1 0x222432687410b86) (w 0x73c0ec87eb0b4e 0xfac2c8889902e6 0x201443385951122 0x5ce39e881d016e))) (q (q (w 0x211c3f582c71165 0x43443b833d067e 0xb1c4d887fc918b 0x3ac5a847fd83b2) (w 0x18a44ac88911152 0x2dd4466830d1066 0x234e4338595118a 0x31ac25d86d9127d)) (q (w 0x170c2b283d1189e 0x22a461183eb0e82 0x78c444864d1122 0x1fac2d388d3039e) (w 0x231408688770ffa 0x219c2ca85911132 0x1d0435c88468e83 0x219c2ca88c502e6))))) (q (q (q (q (w 0x2dc39e881d100a 0x1d062e5828e82e7 0x226237cc3f30df1 0xfcc2cf85811a3e) (w 0x1be43f581d910ce 0x1cf440e880502e6 0x13dc00d88c882e7 0x17342f8857f0032)) (q (w 0x18a417a82f70b8e 0x764186868d0082 0x2264045877d0fd6 0x21dc45483f3127a) (w 0x40411688910cde 0x1cac18986a28033 0x18a42e689b31482 0x12742f185e512e2))) (q (q (w 0xfac1c284f7166a 0x24f443388a90b2a 0x21dc07588910032 0xe1200cc33d16ea) (w 0x21dc44888a901fe 0x219c40e833d16ea 0xc4e44e8b75010a 0x2d44a689fb0fd5)) (q (w 0x64189833d045a 0x207444e8b75010a 0x201439e80b702e6 0x20140b9889d168a) (w 0x2de0d78b8a8033 0x5ce1be821b0f2d 0x74412080510d99 0xc4e1b88ae483a3)))) (q (q (q (w 0x19142a084b90909 0x308c2ec85631a4a 0x193400c81f30b4e 0x15fe3e78889021a) (w 0x20ca39ec3590031 0x226443b835915ae 0x15fe3e780190afe 0x290a3cbc9a71065)) (q (w 0x267c14a47fd860a 0x2f6415c8178900b 0x119432385410c22 0x193461b87b50ac6) (w 0x2012462c5a705be 0xf8a03dc41100f6 0x96403d8085118a 0x169c0318065147e))) (q (q (w 0x2dd456b88991292 0x6443b82df0f9e 0x1a342e187970762 0x20cc33a857f0f62) (w 0x207467e8a0c80f7 0x33f460f48c59066 0x2dd403d833f103a 0x19d42bf87b110ee)) (q (w 0x4044ac407b9066 0x641ac87ce8aff 0xc8a03dc07b11a7 0x2dd44e8830f008a) (w 0x22a4667404585e2 0x24c643385951122 0x211a4a2c33f0afd 0x1f3c00c807b06b6)))))) (q (q (q (q (q (w 0x226e44d804280f7 0x67410e81251251 0xb74169809a824b 0x257e57a8018929b) (w 0x2da24bcc73d1065 0x2bdc04249878c5a 0x20ca4c4c0190502 0xfdc54648d391a6)) (q (w 0x31944c441ff83fe 0x15c1fb87b10aea 0x207446688330ca6 0x164c298855703fe) (w 0x1fac44c886703c2 0xfac44841ff80f6 0xafc30785e10aea 0x2a542e181ff0486))) (q (q (w 0x164c329828303c2 0x2264298807b0fd6 0x233446941ff90ce 0x17840798b348aaf) (w 0xa6c055861308ba 0x165c5ad823f057e 0x164e229805707d6 0x2af45818ccb0f9d)) (q (w 0xf442c981cf10ae 0x15c1ff83fd0842 0x176443b87b10972 0x22a4444864d0032) (w 0x1fac2cb886707d6 0xc3a2c9c1ff00f6 0x8144f282f719ae 0xf6c2978729184a)))) (q (q (q (w 0x10841e8802b10ae 0x152c44483ff07fa 0xfac45480190bb2 0x1ec3f5859710ce) (w 0x2312210c65f03fe 0x21435883a51096 0xb841718737108e 0x13ac1fc84530c26)) (q (w 0x178442b8b7f07a2 0x30942bd852f0c4a 0x22a400c85d91112 0x1fac2cb886707d6) (w 0x164c32f81ff00f6 0x1fac119842085c7 0x27a119c2e300f6 0x1cdc30280850752))) (q (q (w 0x13f2042c01905c2 0x1094211875d149e 0x5a422e86e9080a 0x15d459a862516fe) (w 0x184a1d2c65f07d6 0xe942f0860d010a 0x642ec887708a6 0x165c43383eb1152)) (q (w 0x8042c981ff0cbe 0x1fac105881d0412 0xef4380408580f6 0x1aac19c8335113a) (w 0x2dfc24e84eb01d6 0x197c43383eb1152 0x82c40e82010b26 0x1784656807b0fd6))))) (q (q (q (q (w 0x14bc31f86470aea 0x642ec885714ae 0x165c43383eb1112 0x1fac171865f03fe) (w 0x2120ffc23300f6 0x7fc1e883f90d46 0x219c1f588a905c6 0x21603d87eb0b2e)) (q (w 0x224404281cf0aad 0x24041db82d0810b 0x4744b980870106 0x1c5c55f82d0810f) (w 0x8e465641ff814e 0x3cc480816b0936 0xb1416684ad1a06 0x8e44eb830c8467))) (q (q (w 0x5ac454849a85a3 0x27444c7862902ce 0x194c43b88cd061a 0x2e1a171c6951122) (w 0x219c4988c2507a2 0x8c40f088990bb2 0x8cc16882e3039e 0xeec1db82cd058a)) (q (w 0xa0443b88470d7e 0x1fac32988890032 0x216448808500f6 0x222442b83d11261) (w 0x2eea118c0190bb2 0x284375823108d6 0x74c44c83ab0312 0x56455281cf03be)))) (q (q (q (w 0xbcc46688dd137a 0x1ec3f586530cea 0x257c42380851122 0x162a042c7cf12f2) (w 0x193404285d90f2e 0x1f3c39e88890032 0xd644de8832810b 0x1ec3f580190f9e)) (q (w 0x1cd200cc0851132 0x2c7c58e407b9896 0x2164fc84d509ae 0x2932118c3590f41) (w 0x2aac53480d70f22 0x63425883bb0596 0xa7458f8aab19ea 0x63425883bb11b6))) (q (q (w 0x115426b85188467 0xb8e5d78d3e85a3 0x15f408e849709fd 0x17a404180a309de) (w 0x1c6c3b681bb059e 0x274c68e8b4d0eb2 0x348c36584091192 0x236c14e84d709aa)) (q (w 0x29a406b8aed0776 0x6342588b751556 0x109468e8734874b 0x14645cd88210ce6) (w 0x236c1d286930d1e 0x12c40c68aab0776 0x2e6c26b8b60874b 0x11242ba43ab9556))))))))) (q (q (q (q (q (q (q (q (w 0x12a45bf43bd888a 0x11262588cf88843 0x2dd41de859510bd 0x11765ba82fe877b) (w 0x2dd442f842110e5 0xef61de8625088e 0x21ca24bcb2b07b5 0x38c3e345578952)) (q (w 0x110c28984d3091a 0x74c24b457d888e 0x18a4235830d03c2 0x111c22288730932) (w 0xfe40278b750806 0x110c2cf855707fe 0x1ce4415404f888a 0xbb417383570a8a))) (q (q (w 0x18c42be4403877a 0xfcc24c84a708ce 0x20fc22487a910e6 0x11145ba87c70806) (w 0x1f8c176888310de 0x12bc22383bd009e 0x220c1de897a8807 0x111422183f8888f)) (q (w 0x100e20183d1095e 0x100c2cd844710f5 0x26a17fcb7505fe 0x5bc31f821f0b0a) (w 0x1adc46083f3094e 0xbb422e8883012a 0x6402787e3077a 0x7cc3da404f85fe)))) (q (q (q (w 0x6b400c421f8c9a 0xbfe35d8018835b 0x621dec4b50031 0x6ac00c44038d7a) (w 0x69e0d380188357 0x62221c4e30031 0x138400c44478d6e 0x117622f80188893)) (q (w 0x6222fc5010031 0x141400c44978a06 0x12d628d8018894f 0x62270c51f0031) (w 0x148400c446388c6 0x140628e801889c7 0x620d9c1b30031 0x137400c44db89b6))) (q (q (w 0x6860d0801889bb 0x620cfc19f0031 0x6d400c419b8336 0x6c60d88018836b) (w 0x62281c52d0031 0x149c00c45058a46 0x147629480188a37 0x6228fc5250031)) (q (w 0x143428440198a56 0x119628684648a13 0x13a225cc50d0971 0x143425b44e98a1a) (w 0x143628686be896f 0x2232290c5a71471 0x1ae42b64523811e 0x149e32e8ace8a4b))))) (q (q (q (q (w 0x2da0d7c1af1145 0xe8447d40b78682 0x14ae32f8b7e8a53 0x492296c3411135) (w 0x103c67041258682 0x15b604687948aaf 0x10820a3c599028d 0x19943c9457d8cbe)) (q (w 0x59633d81648b27 0x2292222c4450ed5 0x198c69b46058956 0xe1632c83848ccb) (w 0x1c4a330c6611215 0x10b430a465d8cba 0x141235bc09b0f16 0x217a282c45d0892))) (q (q (w 0x6cc098404f809e 0x1af62ce86c28d77 0x26a35fc0410acd 0x133c32547018bea) (w 0x131c3ff44cd899a 0x189c18d8578898f 0x133e00b8c508637 0x1df2389c2210ee5)) (q (w 0x4c0fc471b87e6 0x117428141f98012 0x1ce6027898e8e53 0x274a39ec04f139d) (w 0x13c382475d809e 0x1b3602786cc8e0b 0x1b7a3b5c04f1365 0x13c04446df809e)))) (q (q (q (w 0x1b8602786e08113 0x1ba2372c04f0dc9 0x13c39f46e9809e 0x1d1e02787468e7f) (w 0x1022365c04f0d95 0x13c48a4409809e 0x1cee027873a8ee7 0x2a5a39ac04f0e69)) (q (w 0x13c0ca4791809e 0x1e4e0278a24832b 0x2be23cac04f1319 0x13c38a4797809e) (w 0x1ea60278b5c8e2b 0x81a3d8c04f1499 0x13c5b14207809e 0x1f3e0278be28f8f))) (q (q (w 0x30223f1c04f17cd 0x13c37f47eb809e 0x1d1602787448dff 0x2a4a3ffc04f1475) (w 0x13c59b481d809e 0x20ae0278c949043 0x2bea419c04f121d 0x13c158483f809e)) (q (w 0x211e02788bc8563 0x2afa42fc04f1805 0x13c5c44867809e 0x156027805490df) (w 0x1982439c04f1691 0x13c6724661809e 0x21ee027893e90ef 0x3352142c04f0509)))))) (q (q (q (q (q (w 0x13c1bf4883809e 0x16e602785b886ff 0x102a444c04f1a81 0x13c30d440b809e) (w 0x22360278a688c37 0x1c9a1c7c04f071d 0x13c29d4727809e 0x224602789fc8a77)) (q (w 0x30623adc04f0eb5 0x13c0ae4899809e 0x226e0278d0282bb 0x22ca44ec04f1981) (w 0x13c07f48a3809e 0x74602781d081ff 0x112452c04f15ad 0x13c0ff4045809e))) (q (q (w 0x1ee027807a83ff 0x348a042c04f0109 0x13c17148a9809e 0x2860508194809f) (w 0x2bba171c20916a9 0xafc39b83b5094e 0x1cac3b548b3888e 0x230626b88bd87ae)) (q (w 0x42462c3271239 0x110c3ea40118772 0x112426d8bfc9193 0x19346118c5691a7) (w 0x6d40d086b691f7 0x232444746b78806 0x7e40e2803c9193 0x174434285c104e2)))) (q (q (q (w 0x22c1dc8c231302 0x242e14b809a8d0b 0x1e42487c59f10c5 0x24565728ac919a2) (w 0x20bc48ec3590f95 0x200249fc36b1263 0x24543d6495f927a 0xb1c45149159086)) (q (w 0x25e448e880092f3 0x2b94086836b105e 0x24564878843122a 0x29c14f8aa31135) (w 0x260633783b5076e 0x262621585ad0e69 0x263633784bd0d1a 0x1a7c1b58359105d))) (q (q (w 0x2dd4140898d0f96 0x26364fc854b0cde 0x26024c7c7690bcd 0xa044c680e1127e) (w 0x8b4389493f96ea 0x18ac062830e8e27 0x2dd45c7854d05ee 0x185c35286109303)) (q (w 0x200454187e68d4b 0x1b1a4c6c73710c2 0x1c0c1a681630182 0x9c0e9883f0b66) (w 0xe9448b89309347 0x169c176888b0b8a 0xc1441649318fce 0x18c03287791096))))) (q (q (q (q (w 0x199c645833f04c2 0x5862498160934b 0x16cc2d787030c56 0x1ec27780a3023a) (w 0x135426b80d5108e 0xc3c1dd836706d2 0x1c8c0c688db0d1e 0xbcc33a89a50f5a)) (q (w 0x2dd4498891d105e 0x1f9c16f8281039e 0x1fe248ec8190d2a 0x1aac56f84610d02) (w 0x118635886671096 0x113c1db80a70509 0x176c2e987f89263 0x6b426e851c9353))) (q (q (w 0x118c27186dc89bb 0x11c047846489c7 0xb04164873c9357 0x51c5d98a7d03b6) (w 0x620a3c20b00ae 0xa7c3b941db88c6 0x29c34e8aa30b5a 0x19bc32883b7076a)) (q (w 0x210c4b8868f0856 0x28c404349b18cde 0x28c2778be9023a 0xedc423871706ca) (w 0x75c5cb8b8f1552 0xeec06a80d703c2 0x1c8c0c6830f061a 0x4342c78531114a)))) (q (q (q (w 0x236a4d9c2f316ea 0x23144a0845f06c6 0xd9448e49b78d02 0xedc46688bf071e) (w 0x63418780d51552 0x1aba1c7c80105e6 0xd8c1b285a713e2 0x10ac4d187970fce)) (q (w 0x73c33a868f117e 0x2aa457688dd119a 0x200444585d905e6 0x26dc4d9838f08be) (w 0xe3e25d888f0d02 0xec41c7836b1361 0x6d404d438f8976 0x1cdc30941a18342))) (q (q (w 0x1e5e32889e68e6f 0x239c23180950c25 0x1b4248ec363106e 0x129c35746d1812a) (w 0xfcc08943a98752 0x2e604a80b90c7e 0x26c625484f10709 0x19824d9c2c716b5)) (q (w 0x20dc30c4661813a 0x10cc30a85df08c6 0x9e22a2c545012a 0x117c46245df845e) (w 0x183c15c89ee9377 0x226441742b98ac6 0x274e55a87ac939f 0x18362b084310c19))))))) (q (q (q (q (q (q (w 0x1eb24ebc1ab0135 0x2c6453d49d98e4e 0xcfc08186470c6a 0x223c33389d9105a) (w 0x20641b1836b039e 0x200422783b5119a 0xb7c17482d910c2 0x223a227c5a7057e)) (q (w 0x1fe408b85ed1582 0xf4422984310802 0x17642908b810c1e 0x2b143938801071e) (w 0xbcc18788630b4e 0x1d144158d62871f 0xbcc5ba836b02ca 0x269444c881882cb))) (q (q (w 0xe3c3d68165111e 0x165418788cd039e 0x113c2d382f310c6 0x1d1444741658f96) (w 0x1bac0628d4e871f 0x113e41782f316ea 0x1a544528baf0749 0x1d163f381651116)) (q (w 0x113c3a28cf7111d 0x23344df802703ae 0x5944458531061e 0x20bc1798b750fce) (w 0x1d8c388826882cb 0x101c26085cf0e06 0x24ec45f842b1346 0x23b44de81d30cea)))) (q (q (q (w 0x5941878aa5119a 0x1cda0b2c82f05e6 0x17b456f8269894e 0x1c462ca8b2c889f) (w 0x1d1635684631095 0x20024d2ca1d1115 0x178449f87131762 0x1f9c02288190d3a)) (q (w 0xec45ba891506d6 0x15b43bb49158cea 0x1e94110833f0c8e 0x26dc4d482788adb) (w 0x15b431f87ad055e 0xc9c1d887e70f4a 0x20044d4861284f3 0xd8c2318a83131a))) (q (q (w 0x2542c289410bf2 0x26a41348460855f 0x19fc22e87f884d3 0x118422f82af04d2) (w 0x206413c899b1002 0x245444780951132 0x2e40208be084d3 0x26f444540b9864e)) (q (w 0xec417980b90bb2 0x15b43f38af30173 0x26a436887e684f3 0x26dc39388010172) (w 0x226440c82790f5a 0x20bc0b28269071e 0xc0c182875e8173 0xb141b683b482cb))))) (q (q (q (q (w 0x2c845ac86cd04d3 0xac014831484f3 0x5960b288e28057 0x36c6418ba30135) (w 0x1d1c20942af8202 0x104e1538814871f 0x25fa230c40309c5 0x16b438844e387d6)) (q (w 0x19c4346856d8b5e 0x16f437d8ca28b0b 0x19a22d7c22d0442 0x2ec04d45bd80ca) (w 0x77c06b89328bf3 0x1dde20189188cd3 0xc345c88b391151 0x13ea471c9950b8a))) (q (q (w 0x28408d44fb8d96 0xdc402240a18232 0x245627884ee8233 0x246620181b3078d) (w 0x24fe1aa8a050f75 0x1c6620084270e31 0x12641f78731131d 0x256c35086210cee)) (q (w 0x144a1f7c4f1094a 0x2e0c38c497f8152 0xfa40b7858d07de 0x115c28982010bc2) (w 0xa9c31084990ae6 0x22bc07c896d0642 0x256c33c86a10cee 0xfbe2788657094a)))) (q (q (q (w 0x15402c80010425 0x1b4c38684270802 0x1b7c04486651042 0x115c2c6851307de) (w 0xa9c1f4857302de 0x178419084990402 0x3dc31086790cee 0x256c350896d01f2)) (q (w 0x13c42528657115e 0x15c457e40019662 0x12540db40598c3e 0x189402c8498836f) (w 0x6dc192405989e2 0x18a418c849a836f 0x10417687ec8633 0x16342f385ad0aaa))) (q (q (w 0x325a1f7c2130376 0x115e27884a5122a 0x158a24ac5ad0bcd 0xd6c40345718116) (w 0x1ffa332c8490fa2 0x19de28a85130152 0x67233cc97f0a29 0x33243b942d785ae)) (q (w 0x16b43ff845501ea 0x293c28a86790a26 0xdc427884a50cae 0x115600083810706) (w 0x11ac2008029040d 0x29424d83250a22 0x15c07a811b023a 0x1f9c3d684550b3e)))))) (q (q (q (q (q (w 0x13c400083190706 0x6da103c657094a 0x2a3c02c856f0ae6 0x13c418c83810706) (w 0x13c407a80a5093e 0x6de2d6868c80b3 0x5d210ac2150f81 0x134c24489530c5a)) (q (w 0x80423383e90972 0x126c24f845507d6 0x407a805913aa 0x12942788bdd0bc2) (w 0x1e620bac1c10cae 0x5d43d187a106ae 0x5d6000837b06e2 0x1db411783ef02dd))) (q (q (w 0x18941f485730e1a 0x127c04482070402 0x29402c89d50936 0x17840ba87ad01ea) (w 0xe041c184f117ba 0x16632b84a50002 0x1bbc06c80c502fd 0x25c401385ad0e7e)) (q (w 0x126a052c30d061e 0x29207bc46b01ee 0x2f7433b84d709aa 0xe041788059021a) (w 0x13c400083710706 0x2d3a000c657094a 0x19bc02081130c76 0x193404585e105e2)))) (q (q (q (w 0x1f2c00083bd07e6 0x29651187d080b3 0x30d43e2405980b2 0x1f0202cc2f100b2) (w 0x82c3df8b6b127e 0x136c3e440998132 0x104282851b0d0a 0x13ac3e081b30806)) (q (w 0x149c34d83710f7e 0x26411786570d3a 0xef405280590c9a 0x26630f80010f96) (w 0xffc22984030031 0x124c0d989d500aa 0x13ac3e0846b0922 0x1a6c1b883830c56))) (q (q (w 0x167c337869d0132 0x1f2c1de87c50952 0x16417880010cae 0x25bc1438d6280ab) (w 0xdec46688dd117e 0xae202cc2f10f7e 0x100c17382590c9a 0x28743e885a70f96)) (q (w 0x170c178830d039e 0x2641aa87ba8133 0x195c02c869512e2 0x4643e040598682) (w 0x402a87b900b2 0xb240ca811c80ab 0x1665ad80570582 0xfac1eb842912e1))))) (q (q (q (q (w 0x1c442c783d88133 0x127434c8625166a 0x1f1204cc099093e 0x45c0548cbb07f6) (w 0x1c2410980990f62 0x112c39680d50d8a 0x2c5c05080d70376 0x16244ea83830702)) (q (w 0x1543cc80f5095a 0x1f1204cc6570002 0x1ec404c811d00a6 0x12b458b80a101ae) (w 0x16241c183810002 0x1e6407a89d50376 0x10a41ed409980aa 0x100433780a58d1a))) (q (q (w 0x8d408e80a90f8a 0x1ec404c8a2300a2 0x27540dd844b0e5a 0xe0c1c080a101ae) (w 0x3d42568b170b12 0xc3402a87990002 0x5f4285405585e2 0x266207845d0a3a)) (q (w 0x2752050c15b108d 0xa6c423417581d6 0xb2c16186cc82ff 0x8d60d8809a840f) (w 0x75436482070fd5 0xf32160c8cd0246 0xfac4ef431988e6 0x18ec19f85af0432)))) (q (q (q (w 0x6c40cf809a8703 0x10a421283f8833f 0x7d41f08bca8363 0x26043e343838c9a) (w 0x135c34685c511c6 0x1b721e6c68f0b36 0xcfc12b812500ca 0xf663bd852c87af)) (q (w 0x24640b289b10ee9 0x18f419f812500da 0x194428874907b2 0x596182830300c6) (w 0x18f40b28249066d 0x1dc407287ca82cb 0x4b418183051932 0xb9c12b81250652))) (q (q (w 0x1f0a0b2c33f02ca 0x23c219bc64d0706 0x159c1e48d1710a6 0x18b431d8c0717f2) (w 0x4ac04d882d0c72 0x9845d5821d00ca 0xcfc2d382591372 0xfbe1e083c502ca)) (q (w 0xabc068814b09d1 0x26c43af4455867e 0x1154248c7750e92 0x26c21d83e5091a) (w 0x98403180650256 0xf6448c8609096e 0x24bc49483ef078a 0xccc31d862d12c2)))))))) (q (q (q (q (q (q (w 0x4ae1e08165067e 0x11544ed84111009 0x10ee19f82af0136 0xf94661841104fd) (w 0xabc1af843b091a 0x124404d8853067e 0x1c0968c0f00c6 0x24bc49483c507b2)) (q (w 0xccc31d862d12c2 0xf0419f832f02ca 0x374248427f877a 0x9fc22ac0e50877) (w 0xf0449783d9077a 0x9fe0b2833f12c2 0x4ac13f84b71231 0xfbc19f83c1078a))) (q (q (w 0x27244d888a08257 0x124e49e87fa84ff 0x9fc274c86910da 0x124403780710f9a) (w 0x26c036860b0d66 0x80410e82191232 0x40c094825704c2 0x1c1f7812b0202)) (q (w 0xcfc1e083c507b2 0x4ae4d88402800f 0x22fc25e870f10f5 0x2f24347849f0422) (w 0x20e413586751016 0x12a40dc8217039a 0x225c436875f07d6 0x9fe14b864f045e)))) (q (q (q (w 0xf061ec833f0255 0x9ac3fd893d11ed 0x8bc1e08749039a 0x404081809b04fe) (w 0x20b431c832f01d6 0x18c0328bd910a2 0xf0c12c858d04ae 0xc5c1ec8165067e)) (q (w 0x24f42d388928783 0x1dd40e6826b1006 0x40c04d827f0782 0xcbc31c80eb0202) (w 0x1945ec8851105a 0x96412b858d00c6 0xf6419f83170786 0x1104098427f82ca))) (q (q (w 0xf060ce833f016e 0x8641e1cc9b0f99 0x1c13f821d0782 0xf1409583d8878b) (w 0x36c3e2412b867e 0xcfc016812b0e92 0x8741e0819d0432 0x218a095c00704fe)) (q (w 0x8641f7c74901ca 0x4ac00383c10202 0x2f22282c27f043a 0x163428283eb0952) (w 0x40c090887904c2 0xcfc1e2812b01d6 0x9fc10e83c10402 0x4ae1ec8653000e))))) (q (q (q (q (w 0x16541e2c6531791 0x1d7a282c4a907d6 0x3ac4b0802d14fe 0x8040b2833f0a0a) (w 0x8741e0819d0432 0x4ac1ec800704fe 0xcfc4b0886c805b 0x144408083ee8a23)) (q (w 0xf0410c8165005a 0x4ac003827f043a 0x1c35c8896800f 0xe5c4c840078256) (w 0xb6003816517b2 0x1b72092c2d70249 0x124408082e7181e 0xb400383d9067e))) (q (q (w 0x264404d412b824a 0x4b40b2c1030656 0x86422a812b00c6 0xb41ec833f043a) (w 0x22e2016c007024a 0xf5c095c879077e 0x59213fc007067e 0x59613f821d000e)) (q (w 0x2e82016c02d04fd 0xf1c5e18249096e 0x494003833f1322 0x4d216bc16504fe) (w 0xb5c4288065096e 0x594092833f005a 0x19412486dc805b 0x9fc0928007067e)))) (q (q (q (w 0x20421e809885af 0x55423081ae8133 0xb44f983bf10a2 0x59416b812d026a) (w 0xb60038125067e 0xefc13085a70fa2 0xcfc003812513e6 0x27243e2400785ae)) (q (w 0xf6413f8201000e 0xb5c09683c3005a 0x49413f821902ca 0x3943ba4007867e) (w 0x2144197402d81ba 0x1c19f824500ca 0xa4c0aa8098824b 0xe420184610d66))) (q (q (w 0x67419f8125025a 0x214417280071252 0x24a40ce812c8133 0x24a446c4155867e) (w 0x6be0f8849282cb 0x1b54436893d11dd 0x3740aa427f90d2 0x7b413f42938202)) (q (w 0x7d413f42d7800e 0x218c14982d70e92 0xef409b427f800e 0x24f440142d78366) (w 0xcfc4d882e59126 0xf6400381f503e2 0x2f242098b34877f 0xf5e15385e88787)))))) (q (q (q (q (w 0xfbe45085911015 0x7d436a81f1077e 0xe416b83d9000e 0xefe13f8007067e) (w 0x104e1ec833f1361 0x214423180330a05 0xcfc0f589190806 0xce0d9800704a6)) (q (w 0x246420181db10a1 0xcc20b850b0366 0xef416b8ba101c6 0x94c19f84130366) (w 0xce34a8293000e 0x1dd40f581ed05c9 0xa4c13f80070066 0x1b541f74033877e))) (q (q (w 0xf6400381eb03da 0x76c36a875e83b7 0x9fc14983bf0066 0x4d44d880988067) (w 0x2584443819d111e 0xc140808929065e 0x223a04cc3d9067e 0x200444586d5127a)) (q (w 0x1c3bc81eb03da 0x214423086b2826b 0x26c40d98919026e 0xd436a888f110e) (w 0xcc04c81350072 0x94c1ec833f04fe 0x592019c007048e 0x8042824099867e)))) (q (q (q (w 0x253c12f87490eea 0x2645d080eb10f2 0xf64493819d067e 0x1b5421d40998526) (w 0xcfc28280eb02aa 0xa4c1ec87750e92 0xef419f825f0402 0x22e204cc2e70132)) (q (w 0x4ac4a74135872a 0x4ae003833f0386 0x225a0b2c50509d1 0x80436a816505ca) (w 0x3ac081887904be 0x7d401c81f102aa 0x1c1ec833f0132 0x12dc27040998256))) (q (q (w 0x97c42c832b1322 0xf0408188790136 0xcfc01c803502aa 0x264493819d000e) (w 0x36c3e540358066 0xd43bc810102aa 0xce019812b0132 0xa4413e898717e9)) (q (w 0x2cd42f082bd0ef2 0x1d242ca83eb0952 0xf6401e87750832 0x91409a809b005e) (w 0x484094810101d6 0xcfc092806510a2 0xbe003803304a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(2,8523358267),(3,869295344739188889),(6,128657491853445),(7,9445795941159391469737),(8,9445791439210440949862),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(16,139654554108007),(17,1459221259950268425),(18,153135582879563789),(21,565253),(22,959355791340642390),(23,869295344739172505),(25,869295344739098760),(29,9003002018649834406021),(30,108312969625746),(32,15638241382),(33,6789226074625289551974),(34,4362584119),(35,1144045712696524903),(38,396356901530705925),(39,1783484832845406298),(42,85770430505015),(44,15952520982222702031013980295349346326),(45,22972247011919756517253124),(47,65288783381671362860032133),(48,59243748495756043683463301),(51,83572548509828),(52,92368641532036),(53,92369178402948),(54,9408708772937080242329),(61,32947139699608022293979154),(66,572010483352477741),(67,3389833063860107213990434397728939787367284740),(68,222654191878160),(69,15369789542),(72,74355837817346209709605008),(73,135805726416998),(74,17114718310),(75,7010605022307299934310),(77,11678236816),(79,42540468468883128537408631608762359878),(80,14811038588914364720537616),(82,1459233356188786692),(87,92369782382724),(88,8560118005452542083217),(90,8449433037409784873062),(91,7969862727489610219665),(92,140751716958273),(100,73752887684684622807212180),(103,2324505951910792298504),(112,1026937271796375576),(118,531454995149824019),(123,4353854988144777551891),(127,572009935610241069),(131,88520887820434),(132,100066162573463),(133,100066162565266),(137,9076870068534930620518),(140,8523358263),(145,53330676506655),(146,7121267464102697156745),(154,7121271975399778410649),(159,9076843043636752203878),(163,257522660704686531363129729047),(167,2787928028211416319570259757664395228337070226),(172,549474892626935839),(174,257520544789322773185970839576),(176,3505286743604634804247),(183,1071984267951915110),(184,1439012684131106701316),(185,140199075274854),(186,10133889062),(188,819750800901554279),(191,1807979099599990407184),(194,783718705347706983),(200,28039157293060),(201,218256078159876),(202,3542063117819367899152),(203,468429889335492632),(205,88521357631584),(206,106114550341785),(207,95668317397088),(208,106114550341728),(211,88521223381088),(213,88521223315552),(214,106113677893728),(215,6235742663978391478344),(216,4021858630813608386630),(217,106113677860960),(218,106113677795424),(219,8188190827),(224,1220663),(228,94019519832167),(229,619038634411056911275171012764),(232,17281079596588255268336518619606491154),(238,6778363945),(252,94569275629715),(253,125355869667493),(255,14610042008051426533401),(259,1783461189855322142),(266,12885426217),(267,8338770590665645785251),(269,92919941062758),(271,8707894644215175782502),(272,100616656707686),(274,100616522457190),(275,100617059360870),(276,57181382975512),(277,100067035111527),(278,16577388646),(280,779209057398898712),(281,572010483352444953),(282,783714856452956256),(285,1148520721666203814),(293,74355948493304303560343689),(302,70124486700667224745771140),(306,571991241496305699),(308,35737819275305),(312,129205167038566),(313,4990064553454429348398346990993526),(316,1783478783115190313),(321,128108406833255),(322,2398355985198087471120),(327,59380540940333),(332,959382731590189211),(337,128108473950310),(343,519990433839854038631796908179),(344,32040113293503725050454061),(345,574464024742419781414476505113),(346,74357608907455762940706985),(348,5192925805827967506366335093629092),(352,3578961116714045161476),(360,436897547534540832),(362,9445881513402212671661),(363,64382421166437909448949856),(369,2150190462955126252158751932211216),(374,15637749862),(381,9445777926760882086064),(383,141304358510688),(392,55528692850693),(393,69825834000439),(396,117112149655684),(397,35667149065308140458106903),(399,77077581158982553905078375),(403,17114783846),(407,855785096552431766),(411,584376917663399179345076584594),(425,9408965512753543913662),(443,531457195314110505),(446,15235047526),(447,302093036734698111710867800108),(448,2787904883859402901661390362400350883019415625),(449,71335072956957907634782341),(450,455617247499204227614418591817),(454,106115691405456),(455,4649079464413601824814),(457,74357498064845240215560345),(466,38085074491528537723699225),(468,77380661420849018107584608),(469,119687567288489461315674144),(470,1144000625470939156),(476,16040943718),(478,119311307055200),(481,171521921191283753743001431220664599232528),(482,31435871735624143372337174),(484,108312768168068),(485,109412279795844),(486,67076988084297),(487,124805442584708),(489,729663412841750553),(490,468429893161000965),(491,1648386740300103719),(497,116561924366468),(498,125358017388676),(499,125358554259588),(502,179226167279687),(504,98530701312902803938115592),(505,199),(506,140203773485158),(513,17248559200),(516,222658218901580),(517,30829600855720030204313616),(518,112710814679172),(522,48380659310597),(523,120407396073604),(526,75566940623005555088785586),(528,4353895523839958990921),(534,16040452198),(537,1153052362061488304),(538,73752887684684622807072900),(540,15302434957),(544,824254399589310608),(545,121510330343520),(546,1744463027303781914697658664108048),(547,17249067104),(548,121510330736736),(549,224852409786389),(550,4538430527368699109414),(551,633902378211976196341974278240),(552,116555145470023),(555,38387232132428803246161937),(557,1513254010118275088),(558,14027432032),(559,140202699612256),(561,14026940512),(562,114912656490593),(567,119990389043708177997250564),(577,100059450884140),(578,73752592536779443454361757),(579,990910679573102740),(581,604185469781294710348062105748),(583,74355727132375418508853392),(586,1648378493828644910),(587,122610244640864),(593,31133418946813199529615398),(595,140202699120736),(602,122610379268192),(603,14564360289),(604,14563868769),(611,9076897086833958805682),(612,139654822879390),(614,9076897086833690034331),(615,8634058123376567058597),(621,121510733455456),(622,77379443796107674778837088),(625,2393579375478567992134538283360260),(626,1144045712696664167),(630,9039949540095163703398),(631,436900846807425041),(634,102814873993260),(637,32040076422541273759055902),(638,12913288357932669026334),(639,12913288357382577635358),(640,122610110832736),(641,9445723876418527690848),(642,463918595274227734),(644,122610177523809),(645,139652943790238),(646,141304291393633),(651,56631627194409),(653,9445732885817342558304),(654,9445732885816805687392),(655,8191345279406278180960),(656,125907236135081),(657,1144002826306986102),(658,140202632290479),(660,77380661137087606228795546),(661,3800452665933491224649),(665,3020103685),(666,6980149293),(669,69825498292249),(670,11275149415),(673,1071984266945257574),(674,5192928278080973294708295220379744),(676,125359560679527),(683,73753109117679898526916813),(684,486445941139210281),(690,1062977070777794724),(693,69826908110910),(694,4353922552585622577225),(696,9003074085041038721126),(702,463922444504809545),(703,9408681751889541537939),(704,140203102093414),(705,140203101831270),(706,531483586814730313),(707,70124449807177977076711526),(708,4161200150),(709,1099008066819752038),(713,702618173027581974),(720,855784545454309478),(721,9445881511200907837542),(722,74357387276285060783947878),(724,9076829517442761146470),(730,499958389490360388),(731,26642513924),(732,20273120522527922085387385568550600738),(734,55617339971799128445427814),(735,7010587004609315913830),(750,9408938485107660308582),(751,9408794335282215788569),(755,1648378493627318318),(756,1648386740300103726),(757,1108016365384810598),(759,131407411396752),(760,1044943977483362406),(761,1148555356886458470),(763,75566313294082264026914918),(764,62870636657588969543925896),(765,9003074085041038983270),(770,77380660758732454326886425),(774,633899053370824349284533289165),(780,1153061708111528038),(781,31133418919791601765507113),(793,1062977070777917636),(813,57181383196717),(814,38385571736290644273176597),(816,43827361269562908573114372),(818,125351036977196),(820,30239321432069),(821,1099004214770999398),(834,73753146011168043328405606),(843,3542139679013033197592),(849,3837319124235667931153),(850,9408902454661239791792),(856,1153061708313116862),(859,8560226105037402456160),(861,65289115531148881464295520),(862,6778552361),(863,9003042556542897651814),(864,30224768984008544149979140),(865,57181383196713),(866,216056316706820),(867,3320567072149536391172),(868,218255339962372),(869,220459195646028),(870,217706389553168),(871,224852409729028),(872,9445881513398253199462),(875,3252489),(876,3350793),(877,3020234772),(879,213858098855952),(880,215507366297616),(881,1801489334743490578),(882,220455168622608),(883,70124486763724767159984230),(884,224853215133712),(885,153135582879563780),(886,3252501),(887,3350805),(889,3252503),(890,609136625364764877852272533606),(891,3350807),(892,140200014848102),(893,8449437548707738624102),(894,3350811),(895,3541982045879048273936),(896,140203772854416),(897,67074169061402),(898,2211045117288815011800500217724932),(899,3252517),(901,3252519),(903,3350823),(904,4353927053985891147849),(905,1071982617677865062),(906,29318849486141356111101968),(909,125906363687014),(910,3350833),(913,116558433886297),(914,3350847),(915,35738087694361),(916,9445723876418326364256),(917,3252549),(920,3252551),(922,4021867644610805334060),(923,9445804952206936744094),(924,38083487868852574695440400),(925,477434343301267532),(926,16624427273292065200537604),(927,224307486343244),(928,6913040429),(930,633902378359595186577259028576),(931,216061149134924),(932,89070240825416),(933,774708206148550700),(938,14462814860124271362078),(941,27380899885),(942,3800475185030400983044),(943,1144003375592931454),(944,1026909785281298532),(949,217710416576588),(952,89070912028804),(953,3911115109377417396240),(954,89070240825430),(955,8781713156154108223584),(956,116559105376388),(958,1031433178601300070),(959,7010591510958326489190),(960,1130534360636006502),(961,9076870068531105128550),(962,864780198695960640),(963,73753182891128349166551142),(964,1108014716520284262),(965,12953460894),(966,729666712316706840),(967,6752301057431114416230),(968,1783495275789672464),(969,26295833830209098598187012),(970,38083524784860919274651664),(971,8523595838),(978,1148542162075721830),(980,32040113293503725050454064),(981,7010591510958192271462),(984,1697253593662961614852),(986,9003074083387744747622),(993,73752592523240602864861316),(995,217711490449505),(996,128657491853468),(999,32040260867454665727688722),(1001,9408947487356763840614),(1007,8117526761969183522948),(1009,217711490408545),(1010,1841990940970098692),(1015,1148542163082354790),(1020,128657491919052),(1022,9076626847212990832787),(1026,584378427566128469632441680012),(1028,9445881518896750977126),(1032,986391133604241540),(1034,4649079464410648657936),(1035,8560230603689764896913),(1038,1842025578270933025),(1043,1017922379719188582),(1045,3542067630215893598232),(1046,74355948493304303560368272),(1049,29319771881897334705340461),(1051,140200686117008),(1053,125355601133605),(1055,4021867639112307384357),(1056,140200551866512),(1059,1807988108998335512592),(1061,140200551833744),(1063,990909029164671124),(1064,106115691372688),(1066,7859155233203050152083),(1067,8707894651364685938852),(1069,26642636804),(1070,120409074065540),(1071,3542202739855123136536),(1072,11879653534),(1075,1783461189653897241),(1077,1058471818124632210),(1079,1765446791144415257),(1080,108314177724548),(1081,38387305887873854989656080),(1082,106114550341789),(1083,69825431552045),(1085,224307687669805),(1086,4746650890291373614996738452693138),(1087,574473397312222656696186904738),(1088,77380661420849018376011920),(1089,3542058614219740479497),(1090,95668317429913),(1092,1783484832576913453),(1094,436897546728841236),(1096,572012684523020306),(1098,69218862436267560658968708),(1100,4362559543),(1101,1807988108997664382992),(1102,224308560142381),(1103,9003002016999425605715),(1105,31435613377602877854654488),(1106,6778781755),(1107,794713),(1108,217710416633932),(1109,572004985391734809),(1110,3984965149814424313933),(1112,455617249233495442757501714565),(1113,9408911431621575180353),(1114,4058752127206357917737),(1115,7010587004609315938406),(1117,1153061708312830135),(1118,3911115109379162546180),(1119,884795),(1120,32040113307022220983836676),(1121,11878801470),(1122,1153061709118423142),(1123,1941626),(1124,139652808818784),(1125,450580),(1126,483364),(1127,140200550924339),(1128,6899906537418279641241),(1129,9371999953267587006560),(1130,468429893160771625),(1131,486445391383207977),(1133,53330676531225),(1134,483348),(1135,6778404905),(1136,8560118005452541993105),(1138,1351730),(1139,463904850171019305),(1140,1148548761762881719),(1141,6778404909),(1142,3355811881),(1145,70125409069397757016703121),(1146,1941725),(1147,128099816112168),(1148,4058752127205888016406),(1149,8560320698775345209508),(1150,9445602264932320272537),(1151,65288783422205408773849233),(1152,396351403905458184),(1153,9003002018649833939091),(1154,1245273),(1155,35667370430758769427669033),(1156,75566055071195379099230367),(1157,10604380207),(1158,1071965574308085862),(1159,14227939369),(1160,8560320693827207323812),(1161,74355727132375418844414098),(1163,6778478616),(1164,7121298997547969486944),(1165,7859114700806403817619),(1166,42540468463932275369824750559830622249),(1167,97318120980524),(1168,9003002020299303198868),(1169,574473093789329028645026594948),(1170,9003074083390563582116),(1173,31435650374687562276347921),(1174,8818075149170713051174),(1176,2398355985198423097384),(1177,3691282452),(1178,9445881521099196866743),(1179,56631627382820),(1180,70124191579785292424700040),(1181,753723),(1182,8523653165),(1183,869297542889136169),(1184,1153061709118160998),(1185,9408668240540568117398),(1186,9408681751338846199955),(1187,70126146975197199200444552),(1188,1031425481348817032),(1189,64382199801014222205427859),(1190,97318390276254),(1191,8560118009301034098824),(1192,125909316288644),(1193,1022438076189417620),(1194,125356809224284),(1195,6899911046515867852950),(1196,1148520721666203798),(1198,2415992837),(1199,116559776309349),(1201,139646433173529),(1202,7859155249146438557843),(1203,73752592523266994365243539),(1204,753715),(1205,69822948237334),(1208,1040492),(1209,25993897523213369436422148),(1210,59380540940324),(1211,8560320691625230835845),(1212,3837355148632962441240),(1213,17114636390),(1214,1648386740300103743),(1216,1787996129591074853),(1217,1067479020399337635),(1218,9261296970277437530260),(1220,4095668131704727093292),(1221,8560320698775009304709),(1224,9445602264932320223377),(1225,884835),(1226,59380608049188),(1227,125355869667365),(1228,604184865318429923084078465157),(1229,3959791657),(1230,539807145985594446414204797064),(1231,128655344099495),(1232,3837138964855463813125),(1233,2474723869777703116789721506029589),(1234,125358553096237),(1235,1351739),(1237,76775608143153411220365409),(1238,3246955742287815188500),(1239,8449428533810962776118),(1240,55617339782617703767531593),(1241,2693517393479137001497),(1242,463906499706937385),(1244,70126146975197199670255779),(1245,9445881521097921052768),(1246,6778478633),(1248,35737148137504),(1249,9003002017000365522994),(1250,531485236082286662),(1251,9113754549483296104617),(1252,463926292795432998),(1253,391847256133091353),(1254,55529028526100),(1255,116560715325495),(1256,450596),(1257,954846690396348464),(1258,3691298838),(1259,783714856452989024),(1264,860279345967980594),(1265,4353877509441516658758),(1267,69826907979838),(1268,4353868500592994476102),(1269,753684),(1270,202682325807570962),(1273,9445602264933326987424),(1274,9445602264933259878560),(1276,1040476),(1279,1810468),(1281,837753096594858008),(1282,3691356201),(1283,12953501747),(1284,869294794915364909),(1285,125355600224293),(1287,12953501732),(1291,1351829),(1292,139650930270334),(1293,1062975419295539364),(1294,6778445869),(1295,14610312257018176045100),(1296,1351735),(1297,6778445865),(1299,4161200166),(1300,35666780062882019517390879),(1301,35737148006417),(1302,56629010030633),(1303,125355868626981),(1305,292180448849484069200078495783),(1306,10469777497),(1311,1044961020786090148),(1312,38387305910397901178519568),(1314,842267698854887468),(1315,1153061708850094270),(1320,8449410519962276364451),(1322,6789181034780523896965),(1324,26642554900),(1325,139648178307161),(1326,4353927054535982620710),(1328,1144000625471078444),(1329,8191345281055680061594),(1333,55617339989819574940057736),(1334,3246910701343672049672),(1338,1130524467246309524),(1339,12215083159),(1340,69822948237350),(1343,1143998427992055934),(1345,35738289020969),(1346,1053962173263740972),(1347,83021651206199),(1348,1053962173263904832),(1349,4353895527687310065702),(1357,572022030372134943),(1358,831925026319285443900576366608),(1359,1053962173263708200),(1360,3246919708542524096529),(1361,572024230804463647),(1362,35738087710761),(1363,495452590638030889),(1364,35738087579673),(1367,468400752277372933),(1368,396351403905458196),(1370,53330676416537),(1372,531457195313979417),(1373,35737819144217),(1374,9003074083389556687011),(1377,31433584114150981452881941),(1379,1157550457016320096),(1380,35736879570961),(1381,3246847647099859902472),(1382,14905257468874591666192),(1384,572022030170857531),(1386,9003069581441411424420),(1389,69823350825001),(1390,2109588495269298967992738181750792),(1392,8560081976655387877385),(1394,69825834000446),(1395,335907),(1396,116560716038185),(1398,204819),(1400,15301681193),(1406,572024230268117079),(1407,572024229194113079),(1409,1022435876964696212),(1412,1058448727910678691),(1414,4353854989794112364614),(1416,73752887702700670785831116),(1420,55617007930405251917725829),(1421,3173164278886158188548),(1424,53330676473887),(1425,102266796204086),(1426,9003002018649834152084),(1430,35667370430758769427931209),(1431,35667370430758769427734575),(1433,218259836313618),(1434,33249297426088779860983830),(1438,8449446546009173213228),(1439,609122116668419432823647404168),(1440,10256632915856673923093),(1441,7181475932),(1443,9003002017000364482581),(1446,26642513945),(1447,9002984002601855434802),(1452,53330676359185),(1453,328789163828871193),(1455,35738289102889),(1459,794715),(1462,3247018808627530489881),(1463,3800421132487614578713),(1464,69823350923288),(1465,436896994691325960),(1466,119),(1467,3355762723),(1468,876589),(1469,55617340003333672759754888),(1472,9445764404414980137129),(1477,65288783422205408773832849),(1478,11216075287318893994000),(1479,218259836411922),(1480,57181383196708),(1481,6778806313),(1482,7010605021755530354789),(1483,4353900032388126613551),(1484,468429889805295624),(1485,119687235224578136406892576),(1486,7969822189595405746312),(1490,3579064711051554848799),(1491,2804229396312455528452),(1492,9445881521098995540151),(1493,70126146975193350909665413),(1494,827437),(1495,876645),(1497,3800358068347996520473),(1500,9408938480159858057399),(1502,8227927965295285297234),(1504,1148555360443310255),(1505,57430765657765662059315344),(1507,572024229798092847),(1508,292185285143085369019565654038),(1509,604186074244222532060219474068),(1510,128657491853384),(1511,70124486732196270763475077),(1512,8560118007651766509701),(1514,9408668240540568248489),(1515,9408681751338913300631),(1516,9408663734191557648528),(1518,69826908110942),(1519,9076626847213796245663),(1522,31435650374687562141933576),(1524,16322195845417702990692356),(1525,3579082729848782200849),(1528,9076640358562769789097),(1529,8560158545546373832856),(1532,1112518865903722660),(1533,56524071293054690513903766),(1534,1144042962843959422),(1535,680091924392255496),(1536,3800421132487614603289),(1538,65288783480748355303391368),(1539,9113736533434378256516),(1542,140204578537530),(1545,56628540153878),(1546,9445881518900173955262),(1547,74356059205296692592320662),(1549,6778789965),(1550,1153052362330144817),(1553,1099007517265797284),(1554,463924643527991334),(1555,572024230804963375),(1556,6778363924),(1557,1941631),(1558,3959791642),(1559,1148553157863170223),(1561,6174646317),(1563,8560320691627646886052),(1564,47832917008409),(1565,69825498636350),(1566,75566940623002805772632227),(1570,4353679326865300561939),(1575,1053968221517553861),(1578,128657491853398),(1582,1148520721598955670),(1583,31435502800738821360656454),(1585,42374132442590650273090883088098410644),(1588,864747758203494464),(1589,5354813653491273922465216791248900),(1592,619044377030187124733630783666),(1599,1053967671761666148),(1600,153137232348356612),(1601,55616823408919120069165201),(1602,1053962173263577112),(1603,8707894651364685750405),(1605,77075773301490041740353689),(1606,8781713156152967176329),(1607,105557411708972),(1608,6789122479188201340937),(1609,69823350923290),(1612,89070979195029),(1613,729669461565677654),(1614,314473646569893875051563532364),(1618,15301681255),(1619,4949452701291341560548644437032984),(1621,73753109104164151171391636),(1623,75869098223371226418159803),(1625,35737819275309),(1627,8449437544858776797320),(1628,8449599696438547390597),(1629,85768819892295),(1634,4353850486194484994118),(1635,35667149065323534627414051),(1638,55616233081580814252646462),(1640,26642554905),(1641,56219404507604096649740310),(1643,4353827965996116385811),(1644,12483526676),(1645,4021714505177285935108),(1646,1130529414847176891),(1647,74357940935341590908985522),(1653,391847256401567769),(1654,83566776385560),(1655,86316495093804),(1656,4832313388),(1663,609124534778335602060003836054),(1664,9408681751889541742758),(1667,73752924587170621149184163),(1668,1026907033414615084),(1669,12483739699),(1673,139652943732894),(1674,130307497607301),(1675,519994362848713737483528077444),(1676,15302230123),(1677,3691356195),(1678,26642587673),(1679,57181383008292),(1685,3431247536591793700868),(1687,9408659227293394673689),(1688,391848905669009433),(1689,240188176235921611682650202128),(1692,130307430506668),(1697,59380406493220),(1698,31435318297265438485389329),(1700,69825834000443),(1706,77075773269958246540673171),(1708,4501537032623471943730),(1712,7248552027),(1713,314472435577827226393774432277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324445895f111d 0xe4c31d81290c5a 0x4d404d8bd504aa 0x71c0f581ed048a) (w 0x4840038065005e 0x1e19f8033024a 0x18b41cf8c2304f5 0xb7c0818bdf065e)) (q (w 0x29444dc82ab10c2 0xcfc181821903da 0x301c06e80d0805f 0x9245ef81770c76) (w 0xc14031833f10c2 0x87404d40338202 0xcfc019817704b2 0x52c47d403380ca))) (q (q (w 0xcc1258bc30c72 0x19419f80dd1236 0x1d244318101060a 0xd3a019c063005e) (w 0xe7441482f30cf6 0x246c09c81770136 0xcbc1b1886301ba 0x2f644368033048a)) (q (w 0x1943a483050202 0xce017833f00c6 0x26c41489450a45 0x97c0e7821d119a) (w 0x4b40b6886104c2 0x194c19f80dd1236 0x404182858d0066 0x218c2ca858f10d2)))) (q (q (q (w 0x2c643e240358b2a 0x2eac43082d90206 0xbc01a80998e92 0x16342ca858f10d2) (w 0xbc04c4035867e 0x2eb43fd4099867e 0x30c66d40c985be 0x25d4015812585ea)) (q (w 0x794614865b061a 0x4ae0318bce8253 0x1d2410c81eb04b1 0x32409487fb0256) (w 0xd404c8869067e 0xcc4467830c8133 0xc32064c33f0cce 0xa42148ba705ee))) (q (q (w 0x1fec6148975126e 0x52e0e781b903d6 0x21b406482ef0619 0x91c0a58749035e) (w 0x26411788f7039e 0x52e01a85348193 0x3945ce8235026d 0x219425084a510c6)) (q (w 0x267a0aac063067e 0x199c35a88e90cfe 0x11ac234870482cb 0xa540b284eb0936) (w 0x154c2da81d70b86 0x1c401f83d11722 0x3ac081832b0136 0x17843fd801b0a62))))) (q (q (q (q (w 0x20a2038c0e510ca 0x218c0388959122e 0x14c42bb810d045e 0x194c01a81550402) (w 0x1fec16f8257043a 0x1c619f80630296 0x25d20a5cd6311b9 0x30a4475865b024a)) (q (w 0x13340a9412583ca 0x4dc0ab847f0a92 0xd640818329065a 0x2c64442803f052a) (w 0x170c26987c500ee 0x95c10e897113f2 0x39409287fb05be 0x18c038886d01c2))) (q (q (w 0xd419f810d0036 0x8bc04c88f70b4e 0x1c60648007107a 0xdac092c14b1199) (w 0x322c414886d05e6 0x1d043fd82df11a2 0x52e003883d0ca6 0xc0c64582e917b1)) (q (w 0x1c40a5874882ab 0x8bc04c88f70192 0x2661818bd880e3 0x1f12064c2d316f5) (w 0x148a0a5c0d31aaa 0xd8c1998bc30cce 0x4b40c0816d076e 0xcfc43180dd1236)))) (q (q (q (w 0x4041828007107a 0xca0b2c0710ca6 0x8bc094886911ee 0x20a2094c165006a) (w 0xcfc2bf814b11ba 0x23dc01989488297 0x52c43680e10a96 0x20f419f810d045e)) (q (w 0x255c04d4033800e 0x252c29181498292 0xcfc34a8c931052 0x246c09c8007107a) (w 0x4e618280dd0202 0x1940a5c3631999 0x21b43338bd90666 0xcfc01980dd0272))) (q (q (w 0x1c41e8101060a 0x194c03881290ff6 0x34c06d8cd88067 0x199c0a5833280e3) (w 0x36e0808305067e 0x194c2918a7f0259 0x15fc03880da8253 0x40419f80650252)) (q (w 0x754367875a80e3 0x2f446e88cd004e 0xe7c31d833281b7 0x255c0a4809b01a2) (w 0xcfc06d88390253 0xc140388bd90202 0xc140388bd914fe 0x4a6182812881b7)))))) (q (q (q (q (q (w 0x30944e485390d81 0x225c0a4c1710273 0x20e446e88cd004e 0x2f6406d8a7f0252) (w 0x2f4182810100e2 0xcc19f810d045e 0x36e1cf809a80e3 0x27b2094c2a717d1)) (q (w 0x2643ba414b99ae 0x1dd204cc06300ca 0x320c58c809b17f6 0xcfc4ab896501c6) (w 0x14d427a41658f9a 0x225c0868b711062 0x5b63e68007108a 0x5b60b6859b10c9))) (q (q (w 0x2c20b8c5a712ed 0x150410b809b0b4e 0x5c43ba821903da 0x20c44b281650206) (w 0x5b4449888716e2 0xcfc08688970f9a 0x2eaa0b2c007108a 0xba465b416d85d2)) (q (w 0x5c60fa8063067e 0x266415683291631 0x18d4323833f1756 0x6be19f88b082ef) (w 0x2f643e685a702ed 0x35520b8c17102ca 0x1c43ba41779936 0x1c4228171038f)))) (q (q (q (w 0xfcc3be81650d2a 0x7b404c8b3e82e3 0x5c400983030432 0x5c60b28667067e) (w 0x5c444982ef11d5 0x200c16f812a83b7 0xc0c3ba833f03b6 0x1be40b241db860a)) (q (w 0x30a40c8830c846b 0x6460b88893021a 0x6c4308261039e 0x916032808d067e) (w 0x2184032833f1245 0x9140b28bd9011a 0x5945ec81711006 0x29ac5e881c6848b))) (q (q (w 0x2340328235048a 0x211419f81db17b2 0x71e0b28695000e 0x6ba0bbc17702c9) (w 0x1dd43e6803f00de 0x91c443802d00e2 0x211410e8219049e 0xb60b28695000e)) (q (w 0x6c01fc1e50321 0x20c2037c1711126 0x55468081cf119a 0x64619f81650606) (w 0x1ff40c8806f0ee9 0x199c0e382ed005a 0x552016c33f02ca 0x1840d7406f83d6))))) (q (q (q (q (w 0x1f340648c9b00ee 0xcfc03880990eea 0x59434a8007108a 0x1dd2030c16500de) (w 0x18412381f10ffa 0xbb4016880300de 0x594333833f038e 0x267c3058c14805b)) (q (w 0x2c641ac80bb0656 0x3243338885035e 0xa5419f825704c2 0x17842e187cd05be) (w 0x194c10085770aa6 0x10c12b80350a62 0x224c0b2833f05be 0xb401b83d102e2))) (q (q (w 0xf2440181650132 0x201201bc02d007a 0x10e208843700ea 0x1a92030c00907c9) (w 0x10dc2188043048e 0x2f6419982dd00c2 0xc14080857f0ffa 0x199c19f8803006e)) (q (w 0xde016817102ca 0x5441f380dd1235 0x5dc4a18061081e 0x2418281010afe) (w 0xb40b88165067e 0x5c401f88928087 0x10c1e4801b006e 0x269c59f402d805a)))) (q (q (q (w 0x86404c8d011062 0xcfc01680130606 0x20b2016c1650cce 0x1cfa01bc6490c76) (w 0x1f4c220403f8e1e 0x2f644258647065e 0x10e110822d067e 0x21b2030c2a50769)) (q (w 0x2542f5406f8b3e 0x7f4033825680eb 0x41c0da80090026 0x1de19d832f078e) (w 0x185430b85bb09c9 0x26620185a708c6 0x100c05dc1a1078d 0x2ee17f80ba8193))) (q (q (w 0x146a083cbd712b1 0x5460d383bd0886 0x1d520aac3bd0d75 0x1274295874701e6) (w 0x59625583eb198a 0x5c606f80e70819 0x5de24e862106fd 0x2cd20c8c4471281)) (q (w 0x240439c41af87d6 0x6d614e8057059a 0xd8c03288c304ad 0x8b411088b70122) (w 0xcfc1ae83010fee 0x335c09441c78fae 0x14c44e483eb0e22 0x9c0e781d7038e))))))) (q (q (q (q (q (q (w 0x12a418b830f061a 0x71e5ba87d7005a 0x4a64e481290e21 0x8840488bdf0b79) (w 0xbdc1ea8129045a 0xc5c0e3862705ea 0x166c19f835d0602 0x71e5ba87d7005a)) (q (w 0xbd417b802b19b5 0x76e1868b91132a 0x2c20e3c1c70ff5 0x8843fe80910b4a) (w 0x7f619f822d0546 0x2c44a381f50e95 0xcfc3fe809100ca 0x1f5c19f88e08123))) (q (q (w 0x255c06d832e8163 0x1d2c0f6821681b7 0x36c08181010136 0x18e431689990162) (w 0x1f5c19f835d0122 0x201c2d381c7100e 0x201a048c7d7038e 0x2c63eb81c70b4e)) (q (w 0x20044a5898b0e95 0x26c40cf8c250a5e 0x201c0fe802d067e 0x864100835d038e) (w 0x2c43eb8091043a 0x5b43a540db8ff6 0x36c405857f17b2 0x201c04882190162)))) (q (q (q (w 0xc043eb833f038e 0x25dc3dd409186ba 0x12e424540b18b4e 0xad432687bb01be) (w 0x200423983010cce 0x1f5c1ae880b0122 0x14a40a1836081b7 0x2c41e980db088e)) (q (w 0x1f5c1ae88011016 0x2c6048879d0fee 0x7b45dc847111f5 0x1f5c2d380b10a82) (w 0x202c400864d06ba 0x2fa417a8b768163 0x12ec39a40db95da 0x12343fd8c710ada))) (q (q (w 0x192c2a0874b01be 0x287a0a1c64d0a96 0x73c3fd8b4d0ada 0x2dd42fb814317f2) (w 0x1f5c2d389770a96 0x200c4b8842b0b86 0x1e743dd89f909a6 0xc0404888010162)) (q (w 0xad4627414386ba 0x169c31d84710c66 0x18fc66e856082db 0x25c42e1816d0286) (w 0x169c400864d0602 0x2c61ae80b10fae 0x8420a1c4b30ff5 0x50c3ce41c7854e))))) (q (q (q (q (w 0x71c2bc41438122 0x1c241f681c78aea 0x75c57686c50e5e 0x12b45ba893703ce) (w 0x85e298858f0966 0xed211ac4430f75 0xce2122c2a9053e 0xb3c1b180a317fe)) (q (w 0x1fdc43383bb076e 0x2443ce835d0602 0x642123c7170286 0xbd404342498d06) (w 0xeec02680a30c56 0x219c3c885310a56 0x1a6c61389e70bce 0x172426c84bd097e))) (q (q (w 0x19bc4b889f91122 0x1da43a78717175e 0x21e5ba8aed1666 0x882125c2450bd1) (w 0x182127c20114ba 0x1862988577172e 0x92c12782470df2 0x1da45d7859b0fae)) (q (w 0x199c5ba8aed1666 0x50c3fd80871016 0x2443ce80b1100e 0xeda043c3170fee) (w 0xb140ff87b114da 0x15c5ad82f510b6 0x76c186802b0966 0x16740f086c31592)))) (q (q (q (w 0x8a2048c0870fee 0x24404380b18b3a 0x50e56487b08123 0xed466882c503fd) (w 0x72408341ff876e 0x199c1178809020f 0x2e920e4c3011a02 0x6d444d84d708b6)) (q (w 0x63455a8b9b058a 0x202c0e484470962 0x2b2466887430f22 0x4341a4831703fe) (w 0xd2c3fb8087045e 0x2b2466886cc8393 0x1fd40ff836906ce 0x72604387f70392))) (q (q (w 0x1bac23684bd0af9 0x77c0e989a30b16 0x1fec187830d039e 0x200c17985c30856) (w 0x24ec33a868d0c9a 0x1cd20ffc8070fea 0x1e1c2b683eb198a 0x24440385c30856)) (q (w 0x138a114c4a916ea 0xc342c081df03a6 0x25c4311880b061e 0xfcc25482290d1a) (w 0x1e743dd89651006 0x7240ff88070c9a 0x1fec5ba80870122 0x7fe1f581b08393)))))) (q (q (q (q (q (w 0x73c2c588030952 0x19cc18685c30e6a 0x1a3c4b486930ce2 0x201c32680870b3e) (w 0x20043fd81c90122 0x2ee40e58528810f 0x1ae4357830106ae 0x12e2048c667072e)) (q (w 0x1eec5a7887500da 0x2443fa82f30cea 0x1e2c2658bc108e2 0x1a04357845f0a0e) (w 0x199c04383970d72 0x14c438887fa80db 0x200c036864d100e 0x1a044a089350bc2))) (q (q (w 0x21c35c839716ea 0x12fc03d406d9002 0x18ac06288cd1276 0x2dd4187868d0b8a) (w 0x1fd4048c67505e6 0x250429883570393 0x72e3dd841f0d72 0x24d440385ed150a)) (q (w 0x1ae41cb862f0c9a 0xe5c0e54229810e 0x1a0c0e441cb810e 0x726298841f0396) (w 0x72e35c867f1751 0x1e943eb8b930121 0x17cc404863f0fea 0x21c35c86670392)))) (q (q (q (w 0x134c5e54091883e 0x237449d81cf01a6 0xd5c3dd41c9919a 0x1fd2127c087048f) (w 0x313c2eb824f0392 0x2a141148091100e 0x184a048c0870396 0x1ae435384a70f16)) (q (w 0x14940d0851c8453 0x1b4048424f8d72 0x170c0e4406d9002 0x9461818c3c8123) (w 0x313c54285d70ad1 0x202a129c275038a 0x1fea12ac06d12e2 0xfcc3c3427d8b3e))) (q (q (w 0x9fe326858b03f2 0x6c439a84f71619 0x6c625483eb0ada 0xa4621484250801) (w 0x2dd43fd81b11005 0x1f5c13f854b04fa 0xd5c043427d8b86 0x265c46687bb0fea)) (q (w 0x1b4405880104fa 0x80403b427d84aa 0x26c4545854b0806 0x165440183eb0362) (w 0x247c19d87ab0ff6 0xec412a827d000e 0x1b4405808716ea 0xbcc5ba812480ef))))) (q (q (q (q (w 0x1fd41b1880b024b 0x1b403b80870716 0x1de12387f480db 0x21e32b8597120d) (w 0x264447e87010c1d 0x6c635c831f05ce 0x3112123c6750fe9 0x9c11f425585fa)) (q (w 0x19cc3b5423f803e 0x22c35f427d8ce2 0xbc432e88cc84ff 0x200a149c06d0fe6) (w 0x54437584eb01ee 0x1b43f98657021a 0x309440140f79002 0x9642a2834482a3))) (q (q (w 0x434697891f05da 0x2fc2c186eb132e 0x289c2c482010376 0x9c0e7806d0fe6) (w 0xfcc3f7429f888e 0x18bc3208c63132e 0xd8c4a0863f0c86 0x34c4008327053e)) (q (w 0x18143ce429f888e 0x1b43f983bd1006 0x200c30284e28557 0xab603687f30cae) (w 0xab40dd81bf02a1 0x111c14f87fb004e 0x5220a8c8010886 0x18141f5861b19ae)))) (q (q (q (w 0x9c03687f30cae 0x14dc2d68576853f 0xb4413e88a90d1a 0x275437586c9021e) (w 0x195c186802704aa 0x91a156c59505e2 0x1b043fb83cd06ae 0x9c03680d51a5e)) (q (w 0xa7c40142478fae 0x1fcc178830d02a2 0x5ba14fc7fb00da 0x265c15ac2ed07e6) (w 0x201a15ec0950b06 0x19043368c63079a 0x250431f86430c5e 0xaf41008a2706c6))) (q (q (w 0x34c400829f064e 0x1fcc178830d02a2 0x1baa14fc7fb00da 0xbc41878027048e) (w 0x13a123c06d0fe6 0xf345c786730e0a 0x201c5178d1903ae 0xc3c013825512f6)) (q (w 0x1b43f982f10cae 0xbb41f985a2809f 0x272440142bd888e 0x1fcc5138363057a) (w 0xab418742d380da 0xbc416984af009e 0x265c0eb806d0fe6 0x91c0a8404f8a96)))))))) (q (q (q (q (q (q (q (w 0x12a424e846b1196 0x1fcc5ba880307d6 0x91e0eb81e100da 0x265c12380950569) (w 0x12a440142478a96 0x1eec14f880a855b 0xbc43fb830f0232 0x3da15ac06d0fe6)) (q (w 0x100c3a580270372 0x1fdc65c8903061a 0x41878119077a 0x1b43f982f10c9a) (w 0x9c30d814881ef 0x2744465815119ae 0x3dc405858107d6 0x43415686570f76))) (q (q (w 0x1b43f983f31006 0x526275857c81ef 0x25c45d7854d0b71 0x5460eb859b0cde) (w 0x91a14fc29f0f75 0x8043dd86eb017e 0x75c0a8880b009e 0xbc4465830d004e)) (q (w 0x1fcc32b80f7100e 0x13e401810d00da 0x12e207bc6351649 0xbfc3574151809e) (w 0x272c69883630fee 0x1fd4123c06d0fe6 0x150463182ef0fbe 0xb4e326804f0f3a)))) (q (q (q (w 0x20443fa82f9048d 0x11c422f84d105a6 0x13c3ce88030d02 0x1fda123c06d0fe6) (w 0x1f5c15582ff1a5e 0x200c12383271802 0x13c3ce892102a2 0xf84326806d0fe6)) (q (w 0x54603687f30382 0x91e03689cb0fe5 0x21743fa837b0249 0x200a092c06d0fe6) (w 0x1e7417c837b048e 0x91e03687f3009e 0x1a3c34689890d35 0x15044088a6309d6))) (q (q (w 0x91c3fa8cdd0c96 0x1b43f986570cde 0x49425d864d0a96 0xf8423881511016) (w 0x91e52287ba824b 0x1fd2010c06d0041 0xacc1bd8371048e 0x84020880307e6)) (q (w 0x313c0a8880b024a 0x1b43f9804f0f3a 0xd5c08c87f68043 0x49603687f30f76) (w 0x127410083eb0b05 0x3d4405865713aa 0x54603687f31006 0x270a123c2ad08ce))))) (q (q (q (q (w 0x13c3ce824705e2 0x84326806d0fe6 0x231c0e44125824a 0x840e4c6750c9a) (w 0x1a3a010c1250fea 0x652092c62b097e 0x65608e8ab906ee 0x2d0c34585c90e7d)) (q (w 0xaae33a83cc848f 0x4b609680eb0b11 0x1fca004c00902a5 0x15620a9c06d1132) (w 0xc8a159c9cd168e 0x137c3dd42d386de 0xb7620d87fb0042 0x2002172c4af0ff5))) (q (q (w 0x239442b42dd85ba 0x16540ff42fd8a7e 0x1d2c18485dd1006 0x94c17e83e108f2) (w 0x2a142f6853f0b82 0x19b43398735083e 0x1a3c2e185b11016 0x1fd434989f912d2)) (q (w 0x193416e854b02a6 0x7fe26987fb1002 0x202c6688d2f0fad 0xb4446d88a906e2) (w 0x13c2d5879d031a 0x1fcc3fd81ff0042 0x7fe172880100da 0x7fc3fd8235009d)))) (q (q (q (w 0x7043f942359002 0x4640a8425380da 0x1fcc156879d08ce 0x54611a87fb00da) (w 0x6ec2ee8c010d81 0x232c4ea880b004e 0x152c08c8aed13a2 0x200c07a87fb0042)) (q (w 0x1f7c03687f30f3a 0x19340a8848d07c2 0x1fd412981ff0886 0x1eec11a880102a6) (w 0xa6c05380a08043 0x289c2c483b5076e 0x1fcc01088071446 0x288c42340a180da))) (q (q (w 0x2841b6836f100e 0x54603687f30042 0x13e3ce804f0ff5 0x54416687d71a5e) (w 0x1fcc05083711016 0x110a0a9c80100da 0x2ac0a984d30a32 0x20043dd83b302a2)) (q (w 0x110c02741518142 0x17243a387a910de 0x201c34786930ce6 0x2841b688010f76) (w 0x5441dd80211a32 0xad2027c06d0fe6 0xdc440583b1088e 0x134c03687f30142)))))) (q (q (q (q (q (w 0x13543d440a1809e 0x54402780a109ae 0x1b43f980211a32 0x8415687fa8043) (w 0x15346ac876a8043 0x172418689f91302 0x13e33789710b8a 0x28632689251385)) (q (w 0x1fdc465829300ed 0x54603687f30042 0x843fb893b00ed 0x1fdc35c829f09a6) (w 0x232c0a8880b0042 0x1b43f987fb055a 0x1b607a8c128043 0x121a03bc4730215))) (q (q (w 0x8044ea410b8972 0xd340b186c682a3 0x101c133867d0e06 0x78c363415385e6) (w 0x2a6c18680c70986 0x25ac1a782650d3e 0x31e33d82f116ea 0x4ca0b1c99b105d)) (q (w 0x1232057c131015e 0x66c4eb41ff942e 0x188c0f1830c8337 0x8d6444868d0326) (w 0x2cba129c2a50421 0x5a421042658552 0x1c342358089093a 0x15d415381c717d2)))) (q (q (q (w 0x1b820b4c65307d6 0x17a2133c187031e 0x1fa2149c7690f22 0x2a408e429f805a) (w 0x113a156c05307fe 0xd5401042b58ba6 0x17b43a282b485bb 0xb861708020856b)) (q (w 0x82171c53705c5 0x135c61942e5947e 0xc7e659883305fb 0x28cc612432b96ce) (w 0x12a432b861f0c42 0x2a46a2432d87d6 0xce62798a28865f 0xd360d982ff078d))) (q (q (w 0x8b411086fb04e5 0x1bec3bf42738e26 0xda6329844c86ab 0x5e21a6c3410699) (w 0x23c0598393929e 0x10cc1cac465102e 0x7cc010439d8c2a 0x74217805a83e7)) (q (w 0x16da00ec28b051a 0x2d640ec86cd12ba 0x16e16383bb030e 0x76411e859f0039) (w 0x2d641da82a50542 0x7602d82c7156a 0xed44cd8a050e71 0xb1c1dd818716b2))))) (q (q (q (q (w 0x3400a83ca80b7 0x7bc0104187802e 0x147424b878a83df 0x8f620186b70c2e) (w 0xef424b806b0bf1 0x17f40d085030a3a 0x5bc040842d0bfe 0x100c20783f306ae)) (q (w 0xe4246406b89b6 0x11c403583e10ace 0xe6045864d09b6 0x8e1ff802307f1) (w 0x2712035c5a7138d 0x217432540818ca6 0xa862ec8020851b 0xb8e2bd82e30ae9))) (q (q (w 0x1e621cfc4bd0e75 0x18421dfcc8509be 0x21ea1e0c2e908c6 0xdd406580fb0dee) (w 0x1e5c295849f198a 0xfcc3be80ff07d6 0x194434787a70f5e 0x25c449e87b30cde)) (q (w 0x329a065c317120a 0x5741e881cf157a 0x134c3d3859f0802 0x19342e1866f0d1e) (w 0xb1c3d6893d0f66 0x220c1ba86970f32 0x2a0c56d89c112e2 0x14ac3d3415d920a)))) (q (q (q (w 0x11cc3d783f30f0e 0x21dc25e84bf02ba 0x19bc34780cb0f36 0x1ecc32689710b86) (w 0x32e3d68905127a 0xdc457f8cb310bd 0x32e33780cb0f3e 0x19bc5e3837315c9)) (q (w 0x194442f869e82bb 0x8c61b5823086e7 0x19bc0ae879906e6 0xeea065c0cb0042) (w 0x19bc042889d103a 0x16b45ee408582ba 0xeec0c7850f10e6 0x63e26b8651076a))) (q (q (w 0x19441d9850f0d3d 0xdcc11883b686e7 0x1e640428021031e 0x32c5b3868f12e2) (w 0x175c30640cb8cde 0x178438842318082 0x93410e80ba8797 0xf2c219809f0506)) (q (w 0xfac1cb854b0a62 0x93626b89a2813f 0xa0e17c83651261 0x1baa1e5c0cb0f45) (w 0xf9e11f83d984aa 0x21c11f85390dd5 0x165c609830f017e 0x1cf21f7c2f10416))))))) (q (q (q (q (q (q (w 0x43c11f8add053a 0x2abc58d43ff8222 0x3d4449440d9766 0x82c2cb8aa711f2) (w 0x224566440f87de 0x1b3c39680a48827 0x2ac4d68401047e 0x26b2052c057014e)) (q (w 0x2941ff84130766 0x3c41058597028e 0x8fc56540a5853a 0x1ccc36286e90096) (w 0x3c405283ed0e5e 0x165c105840d053a 0x22d430f8539120a 0x3b447c80870af6))) (q (q (w 0x152c10585970cae 0x23e2025c3ef081e 0x12c105859701ea 0x32ec3e6404b87de) (w 0x2966838020810f 0xfba078c3eb0af5 0x82025c04b021a 0x266c010414786b2)) (q (w 0x1e6407a87cc847f 0x8fc1f7c35b06b3 0xb2440a423f8f46 0xfbc0108b7903a2) (w 0x8fc07680f5108a 0xde453c8377136a 0x82c17c832511ce 0x74632b804b0b2e)))) (q (q (q (w 0x23340ef81d307b1 0x74411fc10d11ba 0x820e8c6570416 0xb43ee42c986b6) (w 0x1bbc06c435b901e 0xde62c781da86ef 0xfb4339838f0101 0x9543988981041e)) (q (w 0x1724375804f1152 0x79c0eb82f1094a 0x12bc2588379175e 0x3584460438f96ea) (w 0x2ebc1c786930aa6 0xde40f3858f0a62 0xaa45134379895e 0x32041a7438f854e))) (q (q (w 0x7540f1830f0cea 0xdec063434f861a 0x7540f187e4818f 0xdee18688dd0eb6) (w 0x354225887b0469 0xc345b3830f03aa 0xbcc1bd43d985e2 0x30b4260873a86f7)) (q (w 0x22fc34785c70b9a 0x64c13e43ff8cea 0xa041ae440d8b9a 0xd86140836086bb) (w 0x8216fc2df0041 0x7ac01041f783ee 0x7c60f8802083d7 0x82207c5db0041))))) (q (q (q (q (w 0xa041af44138ba6 0x7ee14081fa86bf 0x8203cc0790041 0xa0413d4295852a) (w 0x9de140827684f7 0x8203fc28100fd 0x1754010426d84da 0x9be13780208833)) (q (w 0x82135c26b0041 0x2524010407380e6 0x107e43580208837 0x82210ca550041) (w 0x19ac01044299306 0x10de61b8020885f 0x8221dc87d0041 0x2b54010443d8a42))) (q (q (w 0x113e1408d2e889b 0x8222acb810041 0xa044aa445b94d6 0x11b61408d3888c3) (w 0x82138c2710041 0x225401042d585aa 0x87e10f802088ff 0x133a0fcc28103f1)) (q (w 0x2534010448b8502 0x124e14085de8923 0x82267c6d10041 0x321c01044e19166) (w 0x139639b802089c7 0x82095c12b0041 0xa0401c42b5856a 0x1ae03580208073)))) (q (q (q (w 0x158a010c3ef0041 0xc6421a42818852 0xf4e1e9878c87df 0xa52006c015001a) (w 0x169c611407d80fa 0x151c13785c0852b 0xa14022880c84df 0xed41db8d0b014e)) (q (w 0x1ab415a83631082 0x104c30984630cfe 0x16e2142c5ed09c2 0x163c5ba82f1065a) (w 0x1f143e687bd0a62 0x3600b800c865b 0x4744808ac90889 0x21bc1fb80db076e))) (q (q (w 0x1c4403080810aee 0x1bac0ed824b0966 0x30c42d86c50ed2 0xc54186802b05ea) (w 0x2ebc29889d1126e 0x15da00bcb750b1e 0x2e32030c97d04a6 0xed41db8b97014e)) (q (w 0x1da43848061014f 0xbdc42d86c50e2e 0x79c298858f16ea 0x29a061c1e103ae) (w 0x29e5ba858f0a62 0x1b8a129c66f112d 0x16cc3814429818a 0x111607a89d4886b)))))) (q (q (q (q (q (w 0x2cb212fc39304bd 0xbf415843938b32 0x13a600e82428563 0x81610682050fb1) (w 0xb4a27ac02d1035 0x53463840f981f2 0x53666e830910aa 0x9f2169c14502ad)) (q (w 0x2ccc184c7e31836 0x93445f450795da 0x19d446688dd1276 0x144e5b3851185e6) (w 0x229428acbad14c1 0xb243ea45218faa 0x2ac402988468a47 0x14e14e89ad023e))) (q (q (w 0x162c16680db0271 0x34c455481cf1136 0xa7457682a1119a 0x1f5444b8a61076e) (w 0x148c42683bb009a 0x2284326886d12c6 0x14142fb411f8a42 0x5b42218985112e)) (q (w 0x36c06983010faa 0x2aec0b38ab11046 0x346c3d845238fe2 0x30942fb45278e72) (w 0x2614238861f04a6 0x1744469800d0d1a 0x36c06985c30bae 0x2aec55885231046)))) (q (q (q (w 0x20e41db804d0a4e 0x1c9c16582c30fe2 0x258c08683bb058e 0x47c29088a110da) (w 0xcec5f980c8809b 0x2132129c2e70b4e 0x1dda291c04d1432 0x14742e884630bde)) (q (w 0x169c201850b189e 0x26c03389388a4f 0x13743af846303da 0x123429384cb028a) (w 0x6b417384030532 0x193422185a712ee 0x15040f688fa8533 0xa640a0813d0ebe))) (q (q (w 0xbea0a0c5a712ee 0x804222429988ba 0x157c2fb825b1046 0x13242e8848d008e) (w 0x147430b86151a26 0x23c0468463015a 0x225c0a0815700fe 0x1f5422181ad12ee)) (q (w 0xa64326810d01a6 0x266c3f882e70b4e 0xbcc18784031072 0x13442685231072) (w 0x223c29088a1023e 0x76416e8838809b 0x2332056c31511ba 0x22fc33a893b049a))))) (q (q (q (q (w 0x10343e3411f85e6 0x50611a8b790326 0x35c08f883905ba 0x2a7211acaed015a) (w 0x9e426b816b036a 0x144c69986cd0e86 0x236c16282cd19a2 0x2d9c11a884d0776)) (q (w 0xeaa11ac04d12c6 0x1192126cb790326 0xa841ee82b911e6 0x93421e81f308aa) (w 0x228406b864d0b4e 0x141c446850d057e 0x1fc41d883bb11b6 0x1345768235111e))) (q (q (w 0x64c454423592c6 0x21b416882c916f2 0x2bb411a884d082a 0x1364b1804d0faa) (w 0x162c0e78b5b10d9 0x8d41dc8c1c846b 0x94a11ac5d10082 0x208c41c87f10716)) (q (w 0x9e646588dd015a 0x96a15cc0df05a5 0x149a168c1ed0436 0xae42468157027a) (w 0xb443af831901be 0xa64326806700fe 0x169c4bb840305ce 0x18f40a885a880ff)))) (q (q (q (w 0x16a209ec0df1236 0x7b410d8a510c7a 0x3d413d813d0ebe 0x225c1ab81090996) (w 0x147400883f30a16 0x1fc047808d08c6 0x23240268181021a 0x169c4bb8403062e)) (q (w 0x4644787d50592 0x24041f584fd093d 0x1d5c2c484bb112e 0x64c08b810f17fa) (w 0x78c4658aed052a 0xb2400889d1039e 0xb9c2d382990faa 0x296c436864d009a))) (q (q (w 0x100c32b810d111e 0x185404984c68023 0x20e43c5885d0072 0x8f40ca84970542) (w 0x100422980a90a3a 0x11c424683d107c2 0x8d4069855717fa 0x300408d80410116)) (q (w 0x15c2cf889701ea 0xec420180110fe2 0x1934464804d0302 0x4344478a5b10da) (w 0x9a43d840118cae 0x21344e8866903a6 0x43c0a8825c8073 0xd144e888cb039e))))))))) (q (q (q (q (q (q (q (q (w 0xe43f885a712ee 0x21340c481830faa 0x223c02683170022 0x4541e14011821a) (w 0x16541f5858507fa 0x21b444b83f30efa 0x296c5ba81830312 0xf3a01cc3d1021a)) (q (w 0x159c322854112ce 0x25dc32688c90072 0x169c02687d5111e 0x123203fc0111046) (w 0xc5418c80d30072 0x25dc03f81cf03da 0x223c32688c90b4e 0x1343ea80111046))) (q (q (w 0x90416380728073 0x313c100809b0572 0x10b43af83191a2e 0x44c2f88789027e) (w 0xfac020808b045a 0xf84436859f112e 0x34c1d6407f87d2 0xf441fe807f0127)) (q (w 0x29203fc86d0b3e 0x1e4c0d740a583de 0x2684152840b102a 0xb1c5418b790482) (w 0x167c02b81b9014a 0x138c0e789b2814b 0x2943af8d150ad2 0x1234322847108e6)))) (q (q (q (w 0x15c03f88970126 0x60c3ea80390fe2 0x232402681810312 0x223c52d886d0c9a) (w 0xe60088823021a 0x18a402c815f0935 0x9e447681d9021e 0x213444b86550592)) (q (w 0x21b40868a5b0072 0x1c6a02cc7d5009a 0xb9c12988510132 0xe442680590fe2) (w 0x4608680111046 0x4600885211141 0xdec01cc3571071 0x1f540c6884d0592))) (q (q (w 0xc32008c04d0022 0x25a43498671107e 0x117c3e4404d8d1e 0x1fe33383a880b3) (w 0x1f32049c3390dc1 0x26619387d500aa 0x129c207845d09c9 0x186435886810f92)) (q (w 0x29622380951282 0x1ef202cc0591189 0x179c34d40998132 0x21cc04484bd0eda) (w 0x19440ae89f906ea 0x4643ea40898cde 0x12f434d40a982e6 0x1ef41f988268213))))) (q (q (q (q (w 0x2a61be87c10152 0x193408ac2a10b15 0x23343e881cf0237 0x4f63e5899b137a) (w 0x274408dc11b1075 0x9b40e682250f7a 0x1efc183837d0f96 0x4fe05487b9027a)) (q (w 0xd24145810d0049 0x8940e6809704c6 0x281417b83630f7a 0x1b6c47682c71506) (w 0xdf40dc813f03b2 0x1ee409e87bf060e 0x53a012c7c10152 0x1684116848b0d0e))) (q (q (w 0x1a141b187bd0aae 0x2a0c502864d0082 0xdf400987cb03f6 0x1ee409e87bf060e) (w 0x940e287c10152 0x4341a48912812f 0x1ef41ea822d0dd6 0x16740ed8b9305ee)) (q (w 0x1f4418689d1062a 0x73c0e1809703de 0xc1c0dc8013004a 0x2a43dc813d0f7e) (w 0xbdc08b86ea8027 0x23b44e08243003e 0x46a012c1d90db6 0x25e0e787cb045e)))) (q (q (q (w 0x19b43df83270519 0x25c434688bf0faa 0x10dc2e187c90632 0xa8c10f844d1316) (w 0x4c3e5864d0116 0x2e3c10982548153 0x8b404c411b8e16 0x179c08487048133)) (q (w 0x19bc0ae897113f2 0xe84124410996ea 0x2ebc28381090faa 0x2e3c3b481e703ae) (w 0x96419f879915da 0x8840e782ed05be 0x141c45241098f72 0xcfc3cc81090f7e))) (q (q (w 0xb7c08a82590fa2 0x73c3e0822105da 0xc2209ec0970f72 0xdb40eb80a50236) (w 0x1143ea87d106c6 0x73c5ba83130152 0x1f0446580970f72 0x46e09e87bd0153)) (q (w 0x1e943df8d490fa9 0x1f4405487bd0212 0x1ee408d86310c9a 0x25e3e087cb012e) (w 0x170c32584e30631 0x34c34684d3130a 0xc54177862312d2 0x1f2c326808b061a)))))) (q (q (q (q (q (w 0x23343df80990026 0xc2422e40a9812e 0xf7c03c885b087e 0x11c418c87c90036) (w 0x170c4b484d30f96 0x1f1203cc6230d1a 0xf445c881098b36 0x134c1388079091a)) (q (w 0xc3418a896901a6 0x23343df80130f96 0x4e05487d1012e 0x2e6456482c51135) (w 0x209c1fb80f30f72 0x1f341f984990936 0x1f3c37584bd0966 0x2dd40ed8b9107aa))) (q (q (w 0xbd43148627175e 0xc544e887bd05ee 0x18c4084830d12d2 0x25c05487d10026) (w 0x92009c3610f82 0x3474415407995ce 0x34743664097840e 0x932079c6ff0153)) (q (w 0xedc1dd888d01ae 0x426576818d0962 0x15f203cc2c700f1 0x108c62f411b89e2) (w 0x5d209eccc50e76 0x1efc360814d041a 0x15041e78899017a 0x158c1f080270c8a)))) (q (q (q (w 0x10f403589d11196 0x152c00982a10b4e 0x8bc3e087cb0c9a 0x5da09fc36103e6) (w 0x4043e689051976 0x152c329814d01d6 0x5363e285950f96 0x6ec0a7cc250f99)) (q (w 0x237446680270d82 0x12ec05e814d0f7e 0x14bc3228541079e 0x1ac2b18c4f07c2) (w 0x169c14a843d0f8a 0x19342a580130542 0xd840f9822f0f96 0xf9a035c13f0f7a))) (q (q (w 0x1cf209fc8cb0416 0x74c0ef83e71592 0x82c0228c1306da 0x165c32988cb13a2) (w 0xdcc44d885e829b 0x19bc4fc87971546 0x226a0bac3b5076e 0x2d0452c41778306)) (q (w 0x65636683c30de6 0x6540ad815f0b25 0x1f3465d84a90b0a 0xb340ba81770f8a) (w 0x194c1db83b5058a 0x1ee40a6859706c2 0x56e3e0801300d6 0x12a40b581670b25))))) (q (q (q (q (w 0xdfa0afc7c50f9a 0x1ce433789f9198a 0x1f3465d84a902be 0x57e2a586530f8a) (w 0x1f32083c1070475 0x1f1415482a501e2 0x5342cb865302be 0x56c1a587c10026)) (q (w 0x3c61b0806b0f72 0x1f3465d84a9065d 0x3c416683bb0f8a 0x4c03587b90b2e) (w 0x2aa40a140f18f82 0x23340ef81d3154a 0x32ec254849c82b7 0x1f340afc6530f8a))) (q (q (w 0x1bac05f80c502eb 0x23340e981df02b6 0x4c07887bf11ba 0x1ae3e0806b0f72) (w 0x11ec23b843b01d1 0x11cc23f841f08e6 0x138c46e87bf1772 0x31606987cb0c9a)) (q (w 0x3174100814f0f89 0x134c4f540cd819a 0x10ac2c2816481d3 0x18a434687cd0f8a) (w 0xc3c4f5888d0c46 0x1e64074803b0942 0x1efc066877101ca 0x14bc322854111ba)))) (q (q (q (w 0x4c3298695018a 0xd843e087cb0c9a 0x1e4201dc06b01a6 0x16b426c869d16b2) (w 0x1d3c3b285cf080e 0xdfa062c42b14b2 0x1f1425d8595010e 0x3143dc843d189e)) (q (w 0x14fc4b8866f13f2 0x1f2c2a580130ca6 0x1ac06983610f82 0x169c3dc40cd8faa) (w 0xc540e780c50ac6 0x194c4b8866f13f2 0x1f2c326854b0026 0x1ac06983610f82))) (q (q (w 0x2622062c0cd0faa 0x19bc34e8797097a 0xec06240cd92e2 0x1ef40e0806a8077) (w 0xee1b082a10076 0x85c035c8671541 0x574346855103c2 0x2e3c38b80a70f22)) (q (w 0x2ebc31180c305ee 0x1f044658315061e 0x316009803b0fa2 0x1e6407d815f0059) (w 0x1bc40538375018a 0x2e3c36280c30e2e 0xbd417b883b03ce 0xc545d787bd0c52))))))) (q (q (q (q (q (q (w 0x1f4400988cb061e 0x1f32062c7c10076 0x18ac18581db0afa 0x19cc34784bd097e) (w 0x4c298858f0ca6 0x396062803b0fa2 0x75c03083170659 0x1c743b38017014e)) (q (w 0x1d1c4fc804d0e1e 0x194c2e4873b0e7e 0x2ebc00985310b1e 0x39401d87d10f82) (w 0x1a4c213873a809b 0x163c072804d0aa6 0x1f445d780130a62 0x2fc0ba404d8076))) (q (q (w 0x15543468b8f0c42 0x31400985310b1e 0x76a072c03b0fa2 0x1a241e680e99302) (w 0xc24009858f01ca 0x1c52072c03b0fa2 0x1ea41bc85190156 0x29c1328061103a)) (q (w 0x25a418681e103ae 0x1c743b380e513f2 0x306c385873f0e8e 0x2ebc026830916ce) (w 0x163c32987c1018a 0xec3e880130a62 0x2bb429981408027 0x1ee42d381b08077)))) (q (q (q (w 0x1604302861b0f32 0x4c02a87d50d72 0xb8c4f18392809b 0xa9c27584a280ab) (w 0x1542f085e90d62 0x114c22c800f0f72 0x16042ca8cbb0046 0x4c3ea83970d72)) (q (w 0x8e1f987c50a96 0x119c31484b9169d 0x32741c2852b067a 0x1ef4011866f09e2) (w 0x1024395876d009a 0x4c2e185cd0ed6 0x2de45b387cb0c9a 0x1c42011c3f30f8a))) (q (q (w 0x1db42c08c2507ae 0x1f5430f84d70812 0x8c4b8868d0d26 0x2de45b387c507e6) (w 0x4a011ca350f9a 0x1efa026c02305ba 0x1f1a026c04d0a26 0x3040f484350e0e)) (q (w 0x9c45f86750006 0x10a42d686ca8007 0x18ac0dd81390aee 0x10ac001875d0d82) (w 0x24ec1798b67004e 0x19d446e88cd117e 0x1ee410f85950f7e 0x1f14011854b0f96))))) (q (q (q (q (w 0xb7401182a1009a 0x922001c0230026 0x454009835f0722 0x1ef4178830d039e) (w 0x2dd400187cb0c9a 0x242011c0130be6 0x19fc34687bf189e 0x8c33686830d02)) (q (w 0x162a011c7cb0c9a 0x233445f81cf0b86 0x1363df87cb0c9a 0x17ec3bb8685189d) (w 0x12f434d80410bc2 0x13416e88770976 0x19bc4fc89710b86 0x193400980230faa))) (q (q (w 0x8e5ba80030f96 0x12f425f857d0f89 0x286c3dc404d8e76 0x25a418688ed039e) (w 0x8c2e185cd009a 0x2dd400187cd16f2 0x32ec2c6813c809b 0x123425089110f8a)) (q (w 0xc3406981cf090e 0x1a4c31184d3061e 0x2de43e6804d0d1a 0xc01187cb0c9a) (w 0x24445f404d96ea 0x4c02682dd0f7e 0xb72026c7cb0c9a 0x1efc66b827d0326)))) (q (q (q (w 0x1a3c4f58425003e 0xfe41fe893b0d26 0x32ec2c284a9027a 0xf443e285950f9a) (w 0x2dd40018013009a 0x145c04a40038046 0x1e2c3dc84a70d62 0xc3e882e105ce)) (q (w 0x7e00983970d72 0xcec3df883b1199 0x14941a980bb0d06 0x199c00983970006) (w 0x145c16e4023803e 0x292026c3970492 0xd7c25087c5013e 0xc3e881a10e52))) (q (q (w 0x112400f83970d72 0x4c0e5845f0f92 0x8c3e686550f96 0x235c113807480ab) (w 0x18fc11485c3081e 0x1f4402680551782 0x1f2422e86670006 0x4c0e5802308be)) (q (w 0x3246178bd48047 0x13633383970676 0x7c02680230f71 0x278403a401f8026) (w 0x145c29780990322 0x7c3de865711aa 0x8e00187d10b3a 0x239c207841300b1)))))) (q (q (q (q (q (w 0x4c35c8363123a 0x136011801f0f7a 0x82c11f80210649 0xbe4011804d0322) (w 0x7c3de86570026 0x1ef449f80128043 0x170c1594023803e 0x1174224824f0452)) (q (w 0x1904340867f0f92 0x8c3df80210c5e 0x7c3de80130f96 0x8600187d10b3a) (w 0x20dc25380950d61 0xb84175878b0a2e 0x1ae400187d10042 0x21c04040218026))) (q (q (w 0x1f4435885e1012a 0x8e00986b90006 0x12b424f8cbb0579 0x8c27587cd06b2) (w 0x1ef432b834d0f32 0x843dc82e7003e 0xd0447f40238026 0xc8c0758359077a)) (q (w 0x20dc3df81a105f2 0x8c1b183910732 0x1ef432b80210f72 0x7e00987cb003e) (w 0xb7400187410fa1 0x1ef450e82dc8043 0x1ae400187d11176 0x260418440238026)))) (q (q (q (w 0x13646686750d1a 0x1f4401180558f7e 0x4a011c01f0006 0x15401180950042) (w 0x7e00187d1003e 0x8632882f3009d 0xc3e8801f0faa 0x4c49e82dc8047)) (q (w 0x7c3ea80030fa2 0x1eda001c0230f7e 0x6b400140138022 0x1a40468076803f) (w 0x142c059851e8047 0xc4326892100d2 0x1561de8443090e 0xf4402a86bd1141))) (q (q (w 0xef40aa84870206 0x34c11782d70886 0x1560d2833d015a 0xc056811f0071) (w 0x1edc447805516ce 0x208c42680030022 0xbd403780248073 0x9601c82c711da)) (q (w 0x24ec01cc3eb0279 0x20e425487870b56 0x51c44b83f30876 0xef422184891206) (w 0x38c43682a116ea 0x156447864d0006 0x1bc02a851314c1 0x2c445040558006))))) (q (q (q (q (w 0x294202ac10d00aa 0x15202cc22304d6 0x960098823004a 0x4a02ac2c90005) (w 0x943f88823000e 0x4c4032844080c3 0xcda034c19f026e 0x29d424480710702)) (q (w 0x223c2e183bd0c9a 0x1df434784d30d1a 0x2dd443683f30952 0x22944508675005a) (w 0x1fc44118007109a 0x69c001406f804a 0x1de221800280eb 0x2fc431d80818912))) (q (q (w 0xcfc1de864d00d2 0x34c0378839111e 0x21e41180250fe2 0x2eb4048c1470005) (w 0x1bc41c80871142 0x30a4048406f81a6 0x71c662803e810f 0x7f401a83eb0b0a)) (q (w 0x20e421580871142 0x189c17a82f30d1a 0x12a418789eb0c46 0x1fc40168b7510da) (w 0x4c0378823004a 0x21b41558514807f 0x25dc3af403f807e 0x1fc441185a7005e)))) (q (q (q (w 0x22843be8071004a 0x443db83f3007e 0x213441180250fe2 0x46447800300c2) (w 0xa8421b822b00f9 0x9540a0842f0592 0x98412c80650402 0xc5c1a082e71756)) (q (w 0x169c187802716ce 0xbc45ba830d039e 0x2284008888f0c9a 0x11544d5860e804b) (w 0x10bc16f82a1086e 0xc7c32682950b4e 0x223c012884d0a1a 0x22845b3830d039e))) (q (q (w 0x42012c01105e2 0x2264530403f8656 0xfc00880618006 0x20e429a82dc807f) (w 0x213443682ab0b36 0x4b2012c025007e 0x38c001403f80ca 0x4450e805480df)) (q (w 0x5ec1c683ae80e3 0x96409880b7056e 0xc3446581cf01a6 0xd0400882f1062e) (w 0xf1c03888a10b4e 0x2ff2038c34105ce 0x2874030407d9242 0x1ca403e40618022)))))))) (q (q (q (q (q (w 0x223c326829511a6 0x73c06980611142 0x1c4426830d1196 0x1c6012801105e2) (w 0x9403883bd111d 0x2132038c02500ea 0x1c4012840300c2 0x110c14a8caa80c3)) (q (w 0x2284447864d077a 0xc340e7802500c2 0x4446580d305e2 0x4fc08a40258006) (w 0x28140868b750b3e 0xbc418681d3039e 0x4451188a10c9a 0x223c43680250fe2))) (q (q (w 0x24cc56189d48023 0x4a012c1d30406 0xc6424240118022 0xa030c0030027) (w 0x14c4413407186ae 0x26ec008407d8a5e 0x4412487da810f 0x2661b1837106ca)) (q (w 0x27e43985cd12e1 0x1f72052c3eb1791 0xcac40c40a7842a 0x2c605c8842815b) (w 0x33fa05bc19b0005 0x1f6a05dc22d0b7e 0x22ac40f40c5800a 0xab2071c8351126)))) (q (q (q (w 0x166c094816901de 0x2422072c3eb1392 0x6ac28140ef892e 0x14e466340f188c6) (w 0x47e086890481f7 0xa094c4850005 0x69400140e781ce 0x4c66a48828825b)) (q (w 0x2d7a09bc4df0005 0x167c409801106e2 0x53e3378afc827f 0x4c40afc30119bd) (w 0x1e242ab8bcd08e2 0x167c2c6864d07e6 0x165c045813f045a 0x222098c90f0022))) (q (q (w 0x4fe57285cd0b8e 0x5a65b3898912e1 0x167c2ce813110d1 0x5d6463858a8263) (w 0x73c46683571051 0x20f4326800302ea 0x167c2cb8af1121e 0x4c6008866f0262)) (q (w 0xd1c31b80ef0191 0x133406840c98dea 0x8b44388787020a 0xef424083f30192) (w 0x181c04d84970a36 0x11c426d823d08c6 0x10b41dc81a1189e 0x17ec1f085710116))))) (q (q (q (q (w 0x138a064c4030c9a 0x29dc09740d18832 0xef426d848881df 0x1c441a410588e2) (w 0x15346ac873a825f 0x2ebc347868d0b92 0x75c0f0870482f7 0x154c2cd8cee8323)) (q (w 0x644349873b084e 0xc440bd861f0ce6 0x2eb457688a5061a 0x2a7a0c8cb75175e) (w 0xa14270861308ba 0x30c1938095099e 0x2ebc5d68695088e 0x1a340f085c305e2))) (q (q (w 0x1ac3c840c38c46 0x30c008815d0f2e 0x2ccc38284bb097a 0x2bb40f081e70616) (w 0x25a417a8baf175a 0x25ca035c6230d1a 0x28c0ed811d01ca 0x219c24a83bb0b1e)) (q (w 0x2bb459987b10ed2 0x2dd40ae831501ae 0x1e5c34d83750286 0xc5406b868d02ba) (w 0x9c468540c396ea 0x1174606800d056a 0xc9c04a84e10c26 0x30c0088017088e)))) (q (w 0x1ac39d84bb097a 0x25a434685c30b92 0x189c17a82f105e6 0x2ebc5d6810d0c46) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,156),(2,8523358267),(3,106115154387097),(4,981886983952621701),(6,1053962173263577153),(7,9445795941159391469737),(8,2080894),(9,73752592536779440233095300),(10,128657491853459),(11,3726674696836431110169),(12,9445732883617782431840),(14,436884901003075593),(15,12953329760),(16,8523653179),(17,64383085240225610276610180),(18,468404600568045593),(21,565253),(22,100616656592982),(23,8560320675132556468377),(25,824251650809847880),(26,824251650809864295),(27,7785381783651287769232),(28,2393586807955097382300294400630857),(29,53332354113561),(30,108312969625746),(31,455613017476545894949145002039),(32,15638241382),(33,9408663729242681507942),(34,4362584119),(35,1144045712696524903),(37,60480052191273),(38,6778789947),(39,69826908037170),(41,217899512134945349225232408596),(42,1581100),(44,69217755483005449894387756),(45,4649016391475877224489),(47,65288783381671362860032133),(48,9003002018649834012804),(51,83572548509828),(52,534845714311278601930317922400),(54,463918594066292761),(55,14295441557),(56,1581243),(57,86321394720812),(58,10805780576),(59,14832803936),(60,57178967089193),(61,32947139699608022293979154),(62,891813342875525219),(63,9445881521095505600608),(64,9002984002601855647840),(66,69825498456109),(67,9445858986051112845408),(68,38387305941917050518102032),(69,15369789542),(72,1531948),(73,7950996747800424300402180851351568),(74,17114718310),(75,3542067630216162156574),(76,50778647991986764669968424),(77,11678236816),(79,38387305887867807541338128),(80,71335072956957909446852658),(82,292185285143085369019766980630),(83,12886278208),(84,207190323884138512),(86,954863183070765101),(87,65288783417697960654438532),(88,140751717007546),(90,8449433037409784873062),(91,11678261344),(92,140751716958273),(93,58035449928506808560959590),(98,837761898191003688),(99,572010482949873709),(100,4848080273097439036620231328710752),(101,83571407069208),(102,4686004474460078850092),(103,2324505951910792298504),(104,8671001163217266319404),(109,1992455547536340623364),(112,1026937271796375576),(113,8412553067206328221721),(115,14295408773),(116,14647264293610287046728),(118,531454995149824019),(119,65288709594693968510222472),(120,9445723876415105015904),(121,3541982052476319416336),(123,990910679572963476),(124,4353823450300854714399),(125,4353900032386247467043),(127,572009935610241069),(130,9002997513396912554080),(131,77075920911479125285470311),(132,53330676391961),(133,8117526766915173908577),(137,9076870068534930620518),(138,1099004214166470700),(140,8523358263),(141,4685936918815998361673),(143,729113),(145,53330676506655),(146,549504032302653490),(148,9003002018649834406050),(149,70124486732194070666453036),(150,12953329817),(151,125357278396474),(152,17046511657),(154,7121271975399778410649),(155,14832853205),(156,2089303612807477411444746507927556),(158,2393586807954839114369714738503750),(159,4685963943161064955920),(160,436898644898234372),(163,12550643756),(164,1004359347591594057),(165,292180448849430012258909618197),(166,56629211357225),(167,69826371133527),(168,11207630870),(169,3947868968893152378884),(170,64382421166437909583265888),(172,549474892626935839),(173,35738087661593),(174,8523358255),(175,74357940935341590908985527),(176,3505286743604634804247),(177,116560715161641),(178,171521921191281275747487143581850997956633),(180,4685972949262955946028),(182,71335072925431611939766441),(183,1071984267951915110),(184,959379431444684949),(185,140199075274854),(186,1099004214166634598),(187,19646852556846721954684944),(188,819750800901554279),(189,4501537034272940376101),(191,1807979099599990407184),(194,783718705347706983),(195,128657491853511),(199,38387416599872842165133360),(200,707120673277231129),(201,218256078159876),(203,468429889335492632),(206,106114550341785),(207,95668317397088),(217,106113677860960),(218,20937125966416439450017518172783321113),(219,8188190827),(227,5963320608758734235036160794886178),(228,125908377174075),(232,56628808704041),(238,6778363945),(245,92919806844972),(247,125905155678252),(248,92919806599212),(249,125905424130092),(251,125905155432492),(252,92370050900013),(254,8449451059505949515878),(255,9003002017000365523109),(258,819747498070695971),(272,100616656707686),(274,100616522457190),(278,16577388646),(280,77380255538426858006224998),(281,572010483352444953),(290,7449616431),(291,1837535724955205722),(292,1148522371134308448),(293,1648386740300103745),(296,75566940623002805772673187),(298,531454995149791251),(303,574459795531526292528778248295),(306,4353900032388126728239),(307,1765464384605634593),(311,9224444023324233981996),(313,567032155332675947987733495910),(315,837765199679471661),(318,26576117836),(319,1099004216314462310),(320,604184865318429941775440568364),(321,35738087776296),(327,59380540940333),(328,4021858630813608386568),(329,119687751796449950673780752),(330,1099007517063979172),(332,9445777926760680521824),(335,100615582302248),(336,15906676780),(341,55531847360571),(342,31435318265738588806365201),(343,519990433839854038631796908179),(344,3911146642272665657389),(348,66499000712063581489881228),(352,3578961116714045161476),(362,9445881513402212671532),(367,11879653420),(368,12953460780),(370,1044961020786016300),(374,15637749862),(382,6510190637),(383,141304358510688),(388,26575937633),(393,69825834000439),(396,117112149655684),(397,35667149065308140458106903),(403,17114783846),(405,53330676473901),(411,584376917663399179345076584594),(423,279255615845802008),(426,8449464570855527096422),(429,7084238822330750910504),(430,12886425645),(436,554003234286264358),(443,1841985443143499780),(445,3959791641),(447,302093036734698111710867800108),(449,71335072956957907634782341),(450,455617247499204227614418591817),(455,7449534511),(458,4706036548645614849227783704207457),(462,5192886188118014228760866107220065),(463,477434343435509836),(466,38085074491528537723699225),(469,119687567288489461315674144),(478,119311307055200),(479,8634071639125398847512),(480,8781713156152497414240),(482,31435871735624143372337174),(484,108312768168068),(485,105563317854232),(486,67076988084297),(489,729666712316706881),(490,468429893161000965),(492,53330005303321),(497,116561924366468),(498,125358017388676),(502,179226167279687),(503,73752887684684619585847428),(504,98530701312902803938115592),(505,199),(506,140203773485158),(511,6442934317),(513,17248559200),(516,222658218901580),(519,15906480172),(521,15906725932),(523,120407396073604),(525,1031425481080111148),(526,75566940623005555088785586),(528,6789163018731337588780),(534,16040452198),(535,1099004214502015020),(537,1153052362061488304),(539,8560320691627646812204),(540,15302434957),(542,125907236102188),(545,121510330343520),(547,17249067104),(548,121510330736736),(549,224852409786389),(550,9003069581441411350572),(551,9408659225637147746329),(552,116555145470023),(554,9445764404414980104236),(555,38387232132428803246161937),(557,55617339971801877559967788),(559,140202699612256),(560,125356808568877),(561,14026940512),(562,114912656490593),(566,130307430506541),(567,119990389043708177997250564),(577,100059450884140),(579,990910679573102740),(581,8634058123376298598445),(583,74355727132375418508853392),(584,97318121750572),(585,9408794333625968861209),(595,140202699120736),(602,122610379268192),(603,14564360289),(604,14563868769),(614,9076897086833690034331),(625,8707894651364685422636),(626,9445804952206936621100),(628,31435650271091025273757732),(630,9039949540095163703398),(631,436900846807425041),(634,92919000907830),(637,32040076422541273759055902),(638,12913288357932669026334),(639,12913288357382577635358),(640,122610110832736),(641,9445723876418527690848),(642,463918595274227734),(643,6778789913),(644,122610177523809),(645,139652943790238),(646,141304291393633),(648,53332354228265),(649,6510043177),(653,9445732885817342558304),(654,9445732885816805687392),(655,8191345279406278180960),(666,6980149293),(669,69825498292249),(670,11275149415),(673,1071984266945257574),(683,73753109117679898526916813),(690,1062977070777794724),(693,69826908110910),(694,4353922552585622577225),(696,9003074085041038721126),(702,463922444504809545),(704,140203102093414),(707,70124449807177977076711526),(709,1099008066819752038),(760,1044943977483362406),(793,1062977070777917636),(816,43827361269562908573114372),(818,125351036977196),(820,30239321432069),(834,73753146011168043328405606),(849,3837319124235667931153),(856,1153061708313116862),(864,30224768984008544149979140),(866,216056316706820),(868,218255339962372),(869,220459195646028),(871,224852409729028),(875,3252489),(876,3350793),(879,213858098855952),(882,220455168622608),(883,70124486763724767159984230),(884,224853215133712),(885,153135582879563780),(886,3252501),(890,609136625364764877852272533606),(892,140200014848102),(894,3350811),(901,3252519),(904,4353927053985891147849),(905,1071982617677865062),(909,125906363687014),(913,116558433886297),(914,3350847),(915,35738087694361),(916,9445723876418326364256),(917,3252549),(920,3252551),(922,4021867644610805334060),(924,38083487868852574695440400),(925,477434343301267532),(926,16624427273292065200537604),(927,224307486343244),(928,6913040429),(931,216061149134924),(944,1026909785281298532),(949,217710416576588),(953,3911115109377417396240),(956,116559105376388),(960,1130534360636006502),(961,9076870068531105128550),(962,864780198695960640),(963,73753182891128349166551142),(964,1108014716520284262),(965,12953460894),(966,729666712316706840),(967,6752301057431114416230),(968,1783495275789672464),(970,38083524784860919274651664),(971,8523595838),(980,32040113293503725050454064),(986,9003074083387744747622),(993,73752592523240602864861316),(995,217711490449505),(1020,128657491919052),(1022,9076626847212990832787),(1028,9445881518896750977126),(1032,986391133604241540),(1034,4649079464410648657936),(1043,1017922379719188582),(1045,3542067630215893598232),(1046,74355948493304303560368272),(1049,29319771881897334705340461),(1059,1807988108998335512592),(1063,990909029164671124),(1066,7859155233203050152083),(1067,8707894651364685938852),(1069,26642636804),(1071,3542202739855123136536),(1072,11879653534),(1075,1783461189653897241),(1080,108314177724548),(1083,69825431552045),(1085,224307687669805),(1087,574473397312222656696186904738),(1088,77380661420849018376011920),(1090,95668317429913),(1094,436897546728841236),(1100,4362559543),(1101,1807988108997664382992),(1103,9003002016999425605715),(1105,31435613377602877854654488),(1106,6778781755),(1107,794713),(1108,217710416633932),(1110,3984965149814424313933),(1115,7010587004609315938406),(1118,3911115109379162546180),(1119,884795),(1125,450580),(1126,483364),(1133,53330676531225),(1134,483348),(1135,6778404905),(1138,1351730),(1142,3355811881),(1146,1941725),(1147,128099816112168),(1149,8560320698775345209508),(1152,396351403905458184),(1153,9003002018649833939091),(1154,1245273),(1157,10604380207),(1158,1071965574308085862),(1164,7121298997547969486944),(1165,7859114700806403817619),(1168,9003002020299303198868),(1173,31435650374687562276347921),(1174,8818075149170713051174),(1181,753723),(1186,9408681751338846199955),(1192,125909316288644),(1193,1022438076189417620),(1195,6899911046515867852950),(1198,2415992837),(1204,753715),(1208,1040492),(1210,59380540940324),(1212,3837355148632962441240),(1213,17114636390),(1214,1648386740300103743),(1218,9261296970277437530260),(1220,4095668131704727093292),(1225,884835),(1226,59380608049188),(1229,3959791657),(1230,539807145985594446414204797064),(1234,125358553096237),(1235,1351739),(1239,8449428533810962776118),(1240,55617339782617703767531593),(1244,70126146975197199670255779),(1246,6778478633),(1248,35737148137504),(1252,463926292795432998),(1253,391847256133091353),(1255,116560715325495),(1256,450596),(1257,954846690396348464),(1258,3691298838),(1268,4353868500592994476102),(1269,753684),(1273,9445602264933326987424),(1274,9445602264933259878560),(1276,1040476),(1279,1810468),(1281,837753096594858008),(1282,3691356201),(1283,12953501747),(1284,869294794915364909),(1285,125355600224293),(1287,12953501732),(1294,6778445869),(1296,1351735),(1299,4161200166),(1301,35737148006417),(1302,56629010030633),(1312,38387305910397901178519568),(1315,1153061708850094270),(1329,8191345281055680061594),(1338,1130524467246309524),(1345,35738289020969),(1347,83021651206199),(1348,1053962173263904832),(1364,35738087579673),(1370,53330676416537),(1373,35737819144217),(1374,9003074083389556687011),(1379,1157550457016320096),(1380,35736879570961),(1384,572022030170857531),(1392,8560081976655387877385),(1394,69825834000446),(1396,116560716038185),(1398,204819),(1400,15301681193),(1409,1022435876964696212),(1412,1058448727910678691),(1416,73752887702700670785831116),(1424,53330676473887),(1425,102266796204086),(1434,33249297426088779860983830),(1438,8449446546009173213228),(1439,609122116668419432823647404168),(1446,26642513945),(1455,35738289102889),(1459,794715),(1462,3247018808627530489881),(1463,3800421132487614578713),(1465,436896994691325960),(1466,119),(1468,876589),(1477,65288783422205408773832849),(1479,218259836411922),(1480,57181383196708),(1482,7010605021755530354789),(1483,4353900032388126613551),(1485,119687235224578136406892576),(1486,7969822189595405746312),(1493,70126146975193350909665413),(1494,827437),(1495,876645),(1500,9408938480159858057399),(1502,8227927965295285297234),(1510,128657491853384),(1514,9408668240540568248489),(1516,9408663734191557648528),(1519,9076626847213796245663),(1522,31435650374687562141933576),(1525,3579082729848782200849),(1529,8560158545546373832856),(1532,1112518865903722660),(1538,65288783480748355303391368),(1545,56628540153878),(1547,74356059205296692592320662),(1553,1099007517265797284),(1554,463924643527991334),(1557,1941631),(1558,3959791642),(1564,47832917008409),(1565,69825498636350),(1575,1053968221517553861),(1578,128657491853398),(1588,864747758203494464),(1589,5354813653491273922465216791248900),(1592,619044377030187124733630783666),(1599,1053967671761666148),(1601,55616823408919120069165201),(1602,1053962173263577112),(1605,77075773301490041740353689),(1606,8781713156152967176329),(1607,105557411708972),(1608,6789122479188201340937),(1612,89070979195029),(1618,15301681255),(1623,75869098223371226418159803),(1625,35737819275309),(1628,8449599696438547390597),(1634,4353850486194484994118),(1640,26642554905),(1641,56219404507604096649740310),(1643,4353827965996116385811),(1646,1130529414847176891),(1653,391847256401567769),(1654,83566776385560),(1655,86316495093804),(1656,4832313388),(1668,1026907033414615084),(1669,12483739699),(1675,519994362848713737483528077444),(1678,26642587673),(1679,57181383008292),(1685,3431247536591793700868),(1697,59380406493220),(1712,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c00b81910005 0x2a444d40178a0e 0xfc41e880a080d7 0x73c0dd858b0272) (w 0x1cc45a686c910b6 0x28615080d501ae 0x72421e81470fb5 0x31418080ba8153)) (q (w 0x160404c80110fb2 0x2661b183b1085e 0x1fa43f083eb07f5 0x191468b809a8177) (w 0x158c1a2821d0432 0x169c0f9841b04b6 0xf8403380990176 0x2ac15080a907a2))) (q (q (w 0x1ac04e8ac90596 0x34c07581670222 0xa7415f83f30006 0x4341d889050776) (w 0xa241864099876e 0x15dc1b486270d1a 0x21ec34640bb96ea 0x126c36c862108d2)) (q (w 0x2ec2ca886500ba 0x2de44e0829301b6 0x160466981471a3a 0x2aec1ba816b0022) (w 0x474051806b1552 0xeec1db829d0132 0x24141f9800301ae 0x227a02ecb75021a)))) (q (q (q (w 0x13ac22f849b189e 0x111c3338a470d5e 0x1e441b680111026 0x20a44c28d1d01e6) (w 0x110c0698b7510ca 0x43c0c181890006 0xc040b6409986c6 0x1fa440d8bb90b86)) (q (w 0xda4052852f0d1a 0x9141b682a504ca 0x43448280f300f2 0x16540c1818916ea) (w 0xa9400880a51062 0x165468e80f30f22 0x60c0c48b750132 0x43448283ff021e))) (q (q (w 0x26404b83b48133 0x4fc4b840978306 0xfcc04b85810022 0x2b9204bc05d0312) (w 0x73c0088b4d0f22 0x173a04cc1150b02 0x30e26c80bb880e 0x1d3c3b2868d0856)) (q (w 0xc345a6862312d2 0x101405d40c5802e 0x21942ca82908177 0x10ac34786210936) (w 0x9f426c868e81cb 0x1d3c05d84fd01ca 0x100205dc7650eae 0x108c24d88650b2a))))) (q (q (q (q (w 0x19cc13e84fd084e 0x2ec34686930c42 0x5c3ab886702ba 0x60c5ba810d120a) (w 0x2860508cee8177 0x19cc338873b0846 0x110c3468693117e 0x4344828cd10006)) (q (w 0x109449d80a081cb 0x28666880030856 0x204c3728d171215 0x136428280730ea2) (w 0x313c347846f0572 0x110c03d85ab0ce2 0x6ec4ea81bf0006 0x1b240dc83e10632))) (q (q (w 0x1ec339812480f7 0xf841e980e50142 0x1b2405481b9037e 0x31418580bb19a2) (w 0x45c08780970132 0x1740c081890306 0x434221890507e6 0x35406b80d316ea)) (q (w 0x111c008405d8006 0x3842a580cc80f7 0x19ec347836b0ca2 0x211c1da4097905e) (w 0xedc0ae81890306 0x2ba404b882f06d6 0x20ba04cc097021a 0xed41b580a18122)))) (q (q (q (w 0x2ee287839e8153 0x19bc347818f10ed 0x7f42be8862818b 0x12fc45187e7005a) (w 0x10ac05d80c516ce 0xdac41783bb0d1e 0x32c05485c7076a 0xaba054c66f0d1a)) (q (w 0xf044ab8003006e 0x27c2f0810116ce 0x1a6c3bc882f06c6 0x26e45d58ad10f2e) (w 0xb419f85a71482 0xb1c2e382cb0fce 0x1a3c21585c302ba 0xafc328866f0d1a))) (q (q (w 0xdc0488096806f 0x206201bc0cb0152 0x2d201bc0370232 0x2eac3bc8101006a) (w 0xcfc01783b5057e 0x1f9c2c681191032 0xd5204bc6950262 0xcfc04b8363006a)) (q (w 0x4c43f381191032 0xd606580370d2a 0x33444338791076d 0x3ca01bc15d1592) (w 0xedc06680978306 0x27e33786510d1e 0x34743a687630185 0x27c1ba87910dbe)))))) (q (q (q (q (q (w 0x19bc346868f0856 0x51c5158034813f 0xedc1b5882f0006 0xeda054c0350312) (w 0x1e4204bc035012e 0x25e01a80971a3a 0x2a404b80910131 0x1944066868e812f)) (q (w 0x51c05c40998cde 0x25c28682330006 0x57401a86950762 0x222c00b80e0806b) (w 0x5c4454035806a 0x2a60a3882e812f 0x194210845b0ef1 0x88402187fd011a))) (q (q (w 0x4aa021c327067e 0x922046c2df05da 0x20bc1b18b8f0612 0x4444c804513a2) (w 0x2e605e80b5806a 0x232c12d80bf02a1 0x2d43bc806303e2 0x206416f82ed02e6)) (q (w 0x222c01a80110086 0x206405c80970f5a 0x222c01a80110086 0x282021c0970f5a) (w 0x272443140a19132 0x199c01687fd0402 0x440508819067e 0x2f7c24840b5806a)))) (q (q (q (w 0x7ac18182191916 0x218a05cc667067e 0x7c412b8201184a 0xb405c877900c6) (w 0x2e616f8531067e 0x2d405c80a11031 0x1eb402180350022 0x2a2021c88b012e)) (q (w 0x10c3f3888b137a 0x12a443140438006 0x10c3a0888a812f 0x28601a80110df2) (w 0x28440c89a50085 0x2840ee87e68143 0x13a2021c0431116 0x111c05840a183b2))) (q (q (w 0x25604a80108153 0xd4058c97b0021 0x167c03c40b58086 0xec4054407990c6) (w 0x51a054c0350022 0x2d42cb810d12f2 0x41a05cc0030152 0x2a41d880b90692)) (q (w 0x2d43f380350022 0x20640a680b48173 0x335a05cc7e70172 0x1bac443809708a2) (w 0x232c4e8802703aa 0x2d405c84930ca6 0x96a04bc0350022 0xf8c005803102f2))))) (q (q (q (q (w 0xb7c21e82d50532 0x7cc2d384470542 0xd40088317012e 0x2e05c80b50086) (w 0x218422f82990ff1 0x111c523807f0d5e 0x206433383a10b4e 0x2a434180b90016)) (q (w 0x2e02180350022 0xc601a84930021 0xcfc0178bab0ef1 0x24204bc5a7128a) (w 0x4404b87ad0062 0x274a04bc043006a 0x25c15f82e917b2 0xc0400580350022))) (q (q (w 0xc442805e812f 0x2f6419f8bd5096e 0x17e00580350022 0x199c10c81ed167d) (w 0x2a65ec8065067e 0x4040018c991905 0x2f6402f80a90ef2 0xcfc01a80110086)) (q (w 0xb042488256806b 0x4cc5ce8cd70652 0x218c25b80d307d6 0x6c0fa8063061e) (w 0xbbc18283030ef2 0xcfc01684a5006a 0x2c05a86530086 0x2f9200dc097105e)))) (q (q (q (w 0xb9442383d10146 0x218c11785950b4e 0xeec09183b706ce 0x2c0c6882f016a) (w 0x1eb404b804303e6 0xc4005801b0e46 0x1f9a00dc01b0f5a 0x20ba018c01b00f2)) (q (w 0x6c3f3800b0a26 0x2a00dc0310122 0xc0a3801b015a 0x2e00d8819139e) (w 0x6e190829b04cd 0xc632684110aad 0x57404c8375108d 0x58408e4035806e))) (q (q (w 0x28c27783510c56 0x1b0403581bd037e 0xbcc0ad88cd06ca 0xa745b386750246) (w 0x2bb40c683bb11b6 0x5c258888d01ae 0x5c0018d0916ea 0x4ec37e87528087)) (q (w 0x6f41a884c109b2 0x22fc06b86c10856 0x23740ad88cd1276 0x20d433a82f31552) (w 0x5c0218aed028e 0x17e39380438006 0x1fc07886671101 0x2b1c40f868300f3))))))) (q (q (q (q (q (q (w 0x219c3c88cb30022 0x2c22183bb0312 0x20d402180031a3a 0x27a03fc3b500be) (w 0x10c03f82c30596 0x1a0c03c844e812f 0x1fb404b8011158e 0x20d4021807f058e)) (q (w 0xc005844300be 0x187c09e868e80f3 0x1fe652871107d6 0x20241b18c39103d) (w 0x92c03f83270492 0x21a402f8835088e 0x34743b48b791126 0x2dd403c84a10086))) (q (q (w 0xb2c149405f8d2a 0x12f41dd83b70d36 0x19bc4fc887710ce 0x2de402f801102ba) (w 0x4245ba80431a3a 0x215a00bc0170086 0x23da021c64508fa 0x158c5dc8011006e)) (q (w 0x17e005864d0a96 0x4a203cc45f0021 0x73c021805f0a82 0x170c4658813062a) (w 0x20a418786230d1a 0x1dc00b864d11ba 0x24b411240438016 0x9d458485c10402)))) (q (q (q (w 0xf845e6858d0632 0x1224490856307ba 0x32bc0218953090e 0x2c03b80170c9a) (w 0x73c46e88290c4e 0x170c4658813062a 0x2dd418786230d1a 0x191423a88568087)) (q (w 0x21545de8a6280ff 0x150463883c91022 0x123402f83e10c72 0xbbc03b864d130a) (w 0x204c46e88290c52 0x10c03f88651196 0xc3c311868d0b86 0x2dd408f8315039e))) (q (q (w 0xa02fc00b002e 0x25e005807f81be 0x2af404b80e7082d 0x1934021805f0902) (w 0x188c34685c30016 0xc540e78017061e 0x2f340b88002812f 0x2af42b4853f012e)) (q (w 0x170c021805f0902 0xc5431181cf0d1a 0x2c00b864d061e 0x2c00b864d00ba) (w 0x10c02983b68087 0x188c34683150512 0x2c326805d061e 0x5da029c11f002e))))) (q (q (q (q (w 0xa245cb80530312 0x5d42ca868d0c4e 0xc3c3118315039e 0x2c00b864d00ba) (w 0x1ce2029c04316ea 0x6240c18265013e 0x165402983bb076a 0x188c31381cf02ea)) (q (w 0xc3c46e83151196 0x19342a5804300ba 0x10e5ba800b002e 0xe942bb8671036d) (w 0xdbc480823901b6 0xa742a5806b006a 0x73c08a8ab511b6 0x50400580170c9a))) (q (q (w 0x2bb45b3888d01ae 0xd60218b75023e 0x1a6434686710749 0x14640dd85771312) (w 0xb3405584ef0d82 0x2ad446d854b006a 0x5c32681cf022a 0x223406b81410016)) (q (w 0x47c576818d16ce 0x1f1a01ac04316ea 0x187c29c85370d92 0x19340e78115006a) (w 0x35c0a0800b002e 0x47c5768b67111a 0x2dcc1f640358086 0xdc0da82370712)))) (q (q (q (w 0xa741bf85770422 0x189c39089d1119a 0x2e6c311868d1312 0x50446d8ab5169a) (w 0x1ccc00b854b16ce 0xbd436287090896 0x223406b8035061a 0x47c5768043031a)) (q (w 0x12e4009403796ea 0x4540fb81ef0027 0x2d345cd84d3006e 0x2c326810d006a) (w 0x5040018ab511b6 0x6345b3888d01ae 0x5c021811f15da 0x2e6c2698012806b))) (q (q (w 0x73c0fb81ef169a 0x2c326810d022a 0x5040018ab511b6 0x6345b3888d01ae) (w 0x5c021811f15da 0x4740a780fc8027 0x28c4c486f10712 0xb3c34686c50106)) (q (w 0x1c845cd862305ea 0x23344e8830d0e2e 0xa7400b854b169a 0x35c0a08ab511b6) (w 0x2bb40c68b67111a 0x4c2cb8043023e 0x12e44904013806a 0x15946118c4f09be)))))) (q (q (q (q (q (w 0xd42c68013039e 0x5c326810d0542 0x50406980030016 0x2bb45b3888d01ae) (w 0x2c42009c043023e 0x18ec31684b50a02 0xd60058842802f 0x34201bc33d0269)) (q (w 0x1c5f940438a7e 0x17616f845480a7 0x162017c5a7005d 0xc0c43f405983de) (w 0x1ae30e831a80bf 0x8c2041c1ef0501 0xcfc03440978116 0x26633180f880d3))) (q (q (w 0x1c4204fc0410d09 0x19542b640a38cbe 0x29632f80a48153 0xe12055c6510d35) (w 0x4c4bc40ad8952 0x13e328804e816b 0x4205cc65f02c9 0x199c00840bb8d06)) (q (w 0x31633f80108187 0x42065c6810021 0x1ae400840cd864e 0x3561d0801081a3) (w 0x4206dc6a90021 0x17d400840df8bda 0x3961cb801081c3 0x42078c3a70021)))) (q (q (q (w 0xe6c00840f38732 0x3f61d1801081f3 0x42083c3f50021 0x129c008410985fe) (w 0x4463588010821f 0x4208bc6ad0021 0x1aac008411d8d5e 0x48e34a850a8023)) (q (w 0x1432023c695008d 0x51400141258d2a 0x4ae27380028253 0xa098c1a30005) (w 0x1cc00141338352 0x4d60cc800280e7 0xd3a001c1570005 0x25d404a413985e6))) (q (q (w 0x4fe6a1883c8277 0x1392070c0e1022d 0x178408841438826 0x1bc03b8486828b) (w 0x53606a8116828f 0x1e120a8c1371241 0xff20abc07f01ce 0x2020adc3eb0956)) (q (w 0x2432040c3bd00de 0x4cc04d415d812a 0x586501879a8267 0x314089c1870225) (w 0x596066863f0196 0x5b606180e50239 0x2a220b8c0c30021 0x88412c400d801a))))) (q (q (q (q (w 0x1ec0b8417385da 0x21c066811282e3 0x26a043c07b02ca 0x194079c0f901e6) (w 0x19615d804704be 0x2f32089c0c30299 0x45a0a6c0cb018a 0x207a0bbc0c301e2)) (q (w 0x48c06d4179940a 0x23d400c8613098a 0x25406881168033 0xbac06883c68247) (w 0x60e00988448303 0x211a0c3c899103d 0x62625783bb09de 0x49e0938131091d))) (q (q (w 0x25407981650245 0x21c46384131819a 0x45a0c6c47907c2 0x64606f818f8186) (w 0x147a0c7c0e5031d 0x22b4123419580ea 0x13dc52086e90b92 0xd8c08b419989f2)) (q (w 0xcac04c807b1056 0x16a04cc01305e2 0x2a0c163801d019e 0x1ec3f68a0b003b) (w 0x2ec08980d5116e 0xbcc1788835103e 0x4c3d9809505de 0x161c158881e80b7)))) (q (q (q (w 0x50405e876100c6 0x2de400987b316ce 0x2ec04c8892817b 0x33404a8899106a) (w 0x1e040bb80688133 0xef403d8099103e 0x282c1768783017a 0xc340698027039e)) (q (w 0x254445805b061e 0x16e00987b3019a 0x2d7c513817f0769 0x2f6195881e8133) (w 0x33e06180d50665 0x512069c0df0225 0xd8c24f8b3509d6 0x38e18b80e2828b))) (q (q (w 0x185421984630261 0x100c4244131812a 0x36e06d851c82ff 0x5b200cc0190a05) (w 0x31c41a416d80f2 0x68618b81868337 0x20d20d1c00b0cc9 0x68633280910342)) (q (w 0x1cc059899d0005 0x1d403c80f10136 0x68440f800502fa 0x24441a851b0a06) (w 0x68c03b806f077a 0x199400987b300ea 0x1e40c88c7e80e7 0x1cc0d0881f000a)))))))) (q (q (q (q (q (q (q (w 0x29d42188091106a 0x1bc0a3851b0a06 0x1d40d18077077a 0x1ce33280130f66) (w 0x2e2c41640b382fe 0x2b1c039417d867e 0x2cc0488835000a 0xcfc28987ec80e7)) (q (w 0x4c3d98073030e 0x2ce04888350cca 0x22fc43480a90e69 0x1fb426b82df02e6) (w 0x144c3478b67039e 0x61c0598675119a 0x19940398091106a 0x5a434740739126))) (q (q (w 0x3ca059c66f029e 0xb9c1e38363007e 0x34450287ed0682 0xfe0378073025a) (w 0xf94001806301dd 0x1fb456387290872 0xef403b814702f2 0x222c037807300ea)) (q (w 0x222c01f8849017a 0x4c201fc81f00e6 0x282c18640638212 0x329403140bd85e2) (w 0xbb403140ef8b1a 0x25f459a413185ce 0x5a607a89cb07d6 0x54c09887691126)))) (q (q (q (w 0x78c0ea8aed0326 0x1c441a80ef13a2 0x2f41738869023e 0x4c42482f100e6) (w 0xfc3d983d90f66 0x207a01fc81f00e6 0x46442440bd817a 0x1bc543815481df)) (q (w 0xd0403888351116 0x207c03980bd01de 0x1c407140bd807e 0x2f43d980131092) (w 0x66a05ec03f103e 0xfc05e80ef00e2 0xd7201fc073103e 0x1ca403c8c7f01a6))) (q (q (w 0xef453a8ac70a36 0x1d4445807700de 0x1cc42480130f66 0x266c09740bd807e) (w 0x1cc3f680bd01a7 0x7c07289f4817b 0x3c40be40e38212 0x1bc1de80f700d2)) (q (w 0x4c03b87b300ea 0x2f407188491116 0x7405ec03f0186 0x3be0398a0b0fda) (w 0x282c03888cd1069 0x3bc424807301e3 0x3ac10080a481df 0xc0406a80cf0662))))) (q (q (q (q (w 0x75469540a58186 0x23346168cd703c6 0xbcc33a815911ba 0xfac052883508c2) (w 0x129402d8869194a 0x4c3d9802d067e 0xfc0398b751092 0x4ba02dc0ef017a)) (q (w 0x16c00387b306f6 0x16e01f807301de 0x1cc4248af10169 0x1cc3f680d30fda) (w 0x1cc0428848817b 0x1cc07880bd00b6 0x33e29d87b2817b 0x21a441380ff0159))) (q (q (w 0x1bc1de895307e6 0x1dc3d9802d067e 0x1cc424888b0026 0x34e02d80bd007e) (w 0x34c03883ff1069 0x21403940d380e6 0x33a075c0d300b6 0x34c0758849000e)) (q (w 0xfc039805b017a 0x16e087851c807f 0x1ce05d80fd01c1 0x44a05ec0df02ed) (w 0x2400140bb8176 0xf9408780790122 0x1ec394851b0872 0x51c037807700ea)))) (q (q (q (w 0x1cc04d4003877a 0x146c231810f002e 0x2603d87290a06 0x16740f08013032d) (w 0x43c25a8142802f 0x8840ae407381be 0x195432b835a819f 0x19d40bd88cc81a7)) (q (w 0x3865ba882505e6 0xfa075c03f0122 0x79409f40ef943a 0x3ae01f80eb0b96) (w 0x33e1f98033019d 0xd72001c0030069 0xef403a80770012 0x33b2001c003006a))) (q (q (w 0x166c3d34009914a 0xfc00180090a6a 0xc00980ea8007 0x62004c0550007) (w 0x42407c80f308c6 0x41c08b40198366 0x6203ac0cd018a 0x305a00cc0f90f16)) (q (w 0x40c01b81850606 0xfc0ee8008806f 0x16342c7806281d7 0x18e087878b132a) (w 0x794031813b0221 0x3ac07787d901ca 0x42401f80090b96 0xa3c09840098006)))))) (q (q (q (q (q (w 0x2401f80550b96 0x2c05340038006 0xa41bb873e8013 0xc545c88b6705ee) (w 0x26542e285c911be 0xfc014c59d03c2 0x2443ed40638006 0x1f6450e828301d7)) (q (w 0x2445ca853481df 0x3bc02687db01aa 0xc031803f0f36 0x4c0534063814e) (w 0x134412406380c6 0x1a241e6404d8122 0xc026803e81ab 0x6e1d9801a809b))) (q (q (w 0x62410980a309fd 0x6c12a829d12fa 0x264c0f380d9008a 0x75c17887a91642) (w 0x1bb43a389951196 0x1b2c3ac876b0e16 0x195c6b084090eda 0xedc14e83888037)) (q (w 0x126c28784f30776 0x6c06c80bf09ea 0x1dac39f86ed0e4a 0x358445f84af045e) (w 0x18844ca81e709ae 0x2dd43468623061e 0x33b200dc693175e 0x6e00d8045917e)))) (q (q (q (w 0x2c8404c836d0ee5 0xfac0b9409996ce 0x244406833f005a 0xb7c11786d718d6) (w 0x73c2a880990612 0x25a430f830d07aa 0x17242e2893b0d1e 0x6c06a84af17d6)) (q (w 0x6c1558cec8037 0x19c445e85528037 0x79c26b84d50c3e 0x2664ca86930d1a) (w 0xc2205fc93b19e1 0x26405f868901d2 0x22fc678401b8036 0x233406784828133))) (q (q (w 0x166c04c854f13a2 0x153c4668cec8133 0xfc00d8099008a 0x4c02680630006) (w 0x2eb401f401b809a 0x204a00dc01b008b 0x32cc419404d819e 0x266009879e80c7)) (q (w 0x6740c080370135 0xde19e80e50186 0xfa04dc2db078d 0x142400840bf8e82) (w 0xf1c0b2846d01f2 0x25417384330c1e 0x6c00180d105da 0x2062008c0bf019a))))) (q (q (q (q (w 0x42067c7e7000e 0x6c09687e10682 0x79468f803f0b36 0xf644094011807e) (w 0x254068818f0f4e 0x10cc17387e081b3 0x16342cd80d902ca 0xc29a809501a2)) (q (w 0x4401f80bf0036 0x4ca001c03f03ba 0xc02a4011826a 0x198407940038036) (w 0x25c4001401b86c6 0x3662f0856a817f 0x382077c04500a9 0xc1e5803f0026))) (q (q (w 0x38607780450122 0x51a010c021191d 0x178c0cc86a307a2 0x19bc1f580ad0aea) (w 0x12a42cd83bd0ca2 0x5ba078c003007e 0x87407882ed085a 0x20f40378069052e)) (q (w 0xfcc03e833f077a 0x217a034c03f005a 0x272405182a70d32 0xc01f8033015a) (w 0xb619f802d021a 0x1b9c19a812107dd 0x88404684ed0be2 0xb4176822d0f1e)))) (q (q (q (w 0xfc1f9807d00d2 0x1141de80ef05be 0x342a016c0e1067e 0x11401f804f0122) (w 0xb601680338006 0x13e01680ef0fb9 0x13c022800501d5 0x82002c02d0006)) (q (w 0xc010c03f008a 0x1400b802d81de 0x3bc0104005807e 0x1600180050016) (w 0x1e32005c12b077d 0x1f8200bc0e700fe 0x86002803f01aa 0x171406a80e90ed5))) (q (q (w 0x1354001866f007e 0xc4fc800509ae 0xbbc4168020808b 0x22418689f9013a) (w 0x17140018ae506c6 0x1400980290b92 0xfc2a7822d007e 0x4c1e580450b1e)) (q (w 0xcc001803f005a 0x152c001c0bf01de 0x860588002800b 0xa8417080c90c1d) (w 0xa600184030082 0xc404a8789010d 0xc066808b0082 0xce38d8002805b))))))) (q (q (q (q (q (q (w 0x193401fc47102bd 0x32c0b640458006 0x133400a404f8212 0x1e2406e81011236) (w 0xfcc271878710e2 0x10401882a10ac2 0xc116808b0c9a 0x1f6326800280d3)) (q (w 0xa043c5a70005 0x14fc00140898542 0x2762a08002811b 0xa058c5650005) (w 0x158c00140bf8ad2 0x3562b08002819b 0xa06ec3e10005 0xf7400140e18aba))) (q (q (w 0x3ae2ad800281d3 0xf6a077c5d70005 0x7d400140f1800a 0x3f60f6800281f3) (w 0xa07fc5d10005 0x215c00141038836 0x43e59e8002820f 0xa089cbf90005)) (q (w 0x313c00141178c66 0x4ae4d780028243 0xa097ccb90005 0x17c0014131887a) (w 0x4ce226800280bf 0xa09acabd0005 0x141bf405d80ba 0x4fe66e80028277)))) (q (q (q (w 0xa0a1c7870005 0x10400141558b16 0x22e04580028083 0xa0acc7b50005) (w 0x15c4001409f813e 0x57e19b800282bb 0xa0b6c3830005 0x1c4c001416f91f6)) (q (w 0x5de13f800282e7 0xa017c02f0005 0x9cc001417984a2 0x5f6217800282f7) (w 0xa0bfc1ef0005 0x10dc00140838106 0x25e04b80028303 0xa0c2c4e30005))) (q (q (w 0x164001418783e6 0x62614c800280b3 0xa08ac1150005 0x3c001418f852a) (w 0x3260648002801f 0xa021c0430005 0x5d400140318062 0x1600280b282eb)) (q (w 0xa059c9510005 0x170c0aa4003831a 0x283a0c6c07d12e2 0xa20c8c18d039e) (w 0x29a014c07d02fa 0x30ac0ac417d82fa 0x203c0538a2100fa 0x5660c883cb0026))))) (q (q (q (q (w 0x64400081191089 0x214002881a832f 0x65e0c88197101e 0x6661768313014d) (w 0x66403e8c2b02b9 0x4ac37a415d9442 0x18ec23980e107e6 0x22c03e8081028e)) (q (w 0x65c0ae818d077a 0x542070c1590322 0xea095c07d0972 0x56602a803b96ce) (w 0xb20aec0e10041 0x269c087402d87e6 0xc144388301017e 0x5403f8150817f))) (q (q (w 0x10401887890286 0xfcc116807d0116 0x42a00ac15d0972 0x5203fc0dd01ce) (w 0x192a00ac53b0112 0x233418c87a1027e 0x45406a81cf02fe 0x22c0c2807d0082)) (q (w 0x8b40458185017e 0x1143d040bf80fa 0x103c20988bf190a 0x8b404580bf0b86) (w 0xc404f8c8481cf 0x39c0b080450082 0x1f404580150066 0x5f200ac15d045a)))) (q (q (q (w 0x4c00a807d0052 0x150c0fc803c8063 0x3240ba803d81aa 0x1f4019808b0082) (w 0x27e615866f008b 0x4c04f8033014d 0xc600a815d0062 0x112014c0290795)) (q (w 0x19bc014868d0b86 0x57400a80310796 0x32401e8154802b 0xa603e808b0082) (w 0x154053803302b9 0xf601d80318026 0xa60ae80330051 0xa2022c48b02ed))) (q (q (w 0x1d4090804501de 0x5402780e50212 0xf403e815d0066 0x2540b940298062) (w 0x4c01480a70063 0x572014c01502ba 0xf60148089017e 0x104091809702c9)) (q (w 0x8b407280d1012a 0x54018815c8083 0x760ec801c8063 0x1e8c018879b005a) (w 0x1f4014803d0082 0x384034801502ba 0x5540fc8142802b 0x1f44b883f30b86)))))) (q (q (q (q (q (w 0x8407080150066 0x301401180ae802b 0x8e097807d0912 0x20ba014c0150069) (w 0x5040608071185a 0x2d9c187830d004e 0x206400a82f100aa 0x20ba014c029002a)) (q (w 0xa400a805507fe 0xa600a803500e2 0x2ba43f3833b02f5 0x1c43378651002a) (w 0x8400a80350052 0x1c40b180ce8043 0xa402a8317002a 0x5400440218042))) (q (q (w 0x2601480330042 0x107200ac03b0f41 0xc640c28043081e 0x213c322864108e2) (w 0x123431d807d091a 0xec0b0402180fa 0xeac2f183868053 0x1440c5871f0482)) (q (w 0x59c39e86c50d92 0x28b460980ed071e 0x19a4012820b0096 0x9600486530b2e) (w 0x26a016c1590f59 0xcf4003803701a2 0x332018c00901ca 0x4d2019c52f0b86)))) (q (q (q (w 0x31c418403782fe 0x78c0a0403d8002 0xc3c616830d0182 0x15401e880d16ce) (w 0x9201eca0700e2 0x11c646402583a2 0x2240c780dd00ce 0x1f40c381310206)) (q (w 0xec3d340418012 0x11629d87a08087 0x1c4022837b0f5d 0x14c02080431362) (w 0x1c19d808705ce 0x1c0168009007a 0x5fc0664007807a 0x1f4030402d813a))) (q (q (w 0x1e6a022c07f0083 0x18a408d404b8a76 0x12c29d88ed0f5e 0x15400380430012) (w 0x30ec22b80928087 0x179418687470c52 0x129426a84d70b8e 0x7644fc8971029e)) (q (w 0x14f432c87e110ca 0x1c4418404b8012 0xcf44d8829f1336 0x10c02a804b0012) (w 0x22003c007007a 0x3046164025804a 0xec0a087a1007b 0x78c038804396ce))))) (q (q (q (q (w 0x154503830d061e 0xf1c02980108097 0xa419d808705ce 0x1c07280d100e2) (w 0x192008c04b00aa 0xb9c1e3839d01be 0x240688341010e 0x50401e87da8053)) (q (w 0x2d9c476830f03c6 0x4b40148071061a 0x440038055140e 0xa409680308053) (w 0x13ea003c0070022 0x2ac34e84bd02d6 0x10ac2e1860f0bc2 0x19bc347897116f2))) (q (q (w 0x21c20180090ca6 0x1c43ed401185ce 0x154003801107fe 0x1a6c27b873a8023) (w 0x170c2e6860f0bc2 0x19bc4b889f916f2 0xb9c00484030ca6 0x1cea014c007010e)) (q (w 0x171c2e6803d998a 0x19bc4b883eb0d1e 0x1c01487e10097 0x15400889050ca6) (w 0x36430740298012 0x2432989710b86 0xb9c1a0891906c6 0x12a027c403010e)))) (q (q (q (w 0x194c02787e10952 0x44014800900aa 0x12a409e4011800e 0x1c4418882907d6) (w 0x25c42e380090ca6 0x165c02a899b13f2 0x4600880070012 0x47428e85fd0225)) (q (w 0x2f3403c80298222 0x6c03e8077031e 0x27440e781e310c6 0xb9c0848189029a) (w 0x6e004801f05e2 0x3c30a88f501b5 0x204a007c0f308c6 0x1c00887a70036))) (q (q (w 0x1e406580288037 0x1f403b818f18aa 0x2de40b44029910e 0x12e00485950f42) (w 0x12c0a981690dd5 0xfac66b81930ed2 0x7c2ca86530052 0x7540f1830f00e2)) (q (w 0x62418681cf120a 0x24084808705ce 0x1a4401981c68053 0x206409e870900fa) (w 0xfac57681530d8a 0x206c3cf880d1646 0x21c32989050052 0x78c0e780710b2a))))))))) (q (q (q (q (q (q (w 0x24503830d03aa 0xb9c084800e8053 0x21c00f8029001f 0x4404380550036) (w 0x4400380e3000e 0x54c0b487e88037 0x75422587db0ede 0x2744465807103c6)) (q (w 0x2bb43f087d905e2 0x1e6c00889050a7a 0x7e00480550036 0xa1c2be84c306a1) (w 0x71c348862510f6 0x1b140a98709027a 0x233406b81d50d9e 0x1f6c179867511ba))) (q (q (w 0xfac18b8aed00e2 0x2414329853d0fd2 0x7c00487e10f36 0x6e00380550036) (w 0x1a34418842b0171 0x5844148b7912d2 0x23b4311862900e2 0x2411780551336)) (q (w 0x6e00880070036 0xd8c31281490221 0xf140358321184a 0x165432983eb0952) (w 0x3c4f9401f8012 0x6cc08480870682 0x78c37588dc801f 0x15f44e8820508d6)))) (q (q (q (w 0x44427587e9003e 0xc7409c401f8012 0xfac2548b350af6 0x17843f480090ca6) (w 0x1f843ed810d003e 0x42403880090a7a 0xef43f3401f940a 0x154502801f0032)) (q (w 0x3c02a8a09001e 0xc4003801b0022 0x1c008801b0366 0x83c0b58794800f) (w 0x2dbc5b6849f055a 0x3d40a2400f81ea 0x165432983eb19d6 0x10c41ca40118012))) (q (q (w 0x21c02e813105be 0x4c41e40198012 0x4c1e5401b800e 0x943ee401f800e) (w 0x7c00384b1101e 0xf2c092853b0032 0x56a00cc007068a 0x4c408183d10092)) (q (w 0x2de409e401f8012 0x60c1f5801f13f2 0x6c2ca83450cb2 0x1c1e58019023e) (w 0x1b43ee40198012 0x7e0038009101e 0x7c04c837116d9 0x6c00c818307d6))))) (q (q (q (q (w 0x1c00483cb023e 0x119404780468033 0xb7c074818f0c1e 0x22402e8131030e) (w 0x7e004808700fa 0x7c0098007014d 0x1c1e581250076 0x56c5708c24804b)) (q (w 0xf44066852f0306 0x224098818705be 0x21c00d859500fa 0x60a014c0070012) (w 0xa44fc8b790072 0x47c32c801b0b2a 0xf2c01280070012 0x55c0104029800e))) (q (q (w 0x22403b8037000e 0x13dc1e8887700fa 0x15c0c180ad02b6 0x2400d85950fba) (w 0xa41a48013000e 0x1c00c83cb004a 0x134200cc007006a 0x4dc095812900f2)) (q (w 0x55c31f86450166 0xb406680dd0242 0x21c0c381310266 0x1c03e80890032) (w 0x1c01a8007014e 0x8605288248037 0x6c003803b0f45 0xa60e28276804b)))) (q (q (q (w 0x16543298011001d 0x2c2007c00907d6 0x4603e811703fe 0xb6443080b700b5) (w 0xf441fc84530c2e 0xfac2ca807b0022 0x2403b883d108a 0x3ac2464031800e)) (q (w 0x17c0bc864b02ae 0x3fc00680cb08e2 0x1f4043803101de 0x6406187a3023e) (w 0x82006c00700ee 0x165400c83491336 0x3400480070fba 0x20f4422800f101e))) (q (q (w 0x6c012807b023e 0x3600380190f46 0x34007c0070069 0x37c0628170801b) (w 0x86009800c8037 0x63c09080170255 0x21c0c38131005a 0x1e8200bc08900fa)) (q (w 0x1e6c5b380910a22 0xf200bc021002e 0x22fc49d80a90856 0x33b400483eb0ca6) (w 0x241401087a70f5e 0x23940c74017802e 0x1f4269800b12d2 0x23740f180428017)))))) (q (q (q (q (q (w 0xfa00ac015119a 0x3f404c816f0186 0x12e4022832b013a 0x64043800b002a) (w 0x34010801700fa 0x2c00e879a8017 0x5c00680190042 0x27ac0a5830c8017)) (q (w 0xfac5bc813d12d2 0x24143d385950f5e 0x5c329800d0026 0x1c01a80090016) (w 0x309410488148017 0x4ec30f86710146 0x241f585950ca6 0x4e086800a801b))) (q (q (w 0x13c4407833f0159 0x1f7441e88450002 0x600380090016 0x464002829f0fb1) (w 0x4042800b003e 0x4ea000c007024a 0x244412867518d2 0x60454484bb107a)) (q (w 0x61c043807d0266 0x20f42ca80070012 0x50200ac0070012 0x274446581e319ae) (w 0x40464883fc802f 0x57c1e88871024e 0x170c008816d0082 0x209449d88bf09a6)))) (q (q (q (w 0xcfc061802f014a 0x21141f58017101e 0x1f7441e859501a6 0x2d9c00480070016) (w 0x1f740698087002a 0x4600580070002 0x226400ac0911061 0x5e005829f1036)) (q (w 0x1f84026828319e1 0x3ec37540198016 0xc3c186802719ae 0xfac4f4813b0c46) (w 0x194c00b80190b2a 0x4400080130012 0x2c195804c802f 0x2c03184f48033))) (q (q (w 0x31ac0f1895c803b 0x3c2009c01307fa 0x1cac36b80130056 0x741f588a90027) (w 0x2d9c00c859505fa 0x1fa200cc00916f2 0xbf4454801307d6 0x2de400c853d0fc2)) (q (w 0x4400b80010012 0x144c6784001914e 0x2d9c28880148023 0x13cc2be40138002) (w 0x194c09d800d0c42 0x1400483eb0b2e 0x4c1f5892b13d2 0x400886530b2e))))) (q (q (q (q (w 0xb1c05040058012 0x242cb822f014e 0x229c0008005000e 0x63a000c00b00de) (w 0x4bc09083c901fa 0x20403b814708e6 0x1f408283bd0fba 0x1600580070002)) (q (w 0x63c0b781211605 0x403e8105077a 0x12006c0870016 0x8a002c00b00de) (w 0x1f4040807708e6 0x460058001077a 0xef403e89030045 0x42009c00b0002))) (q (q (w 0xc5c1a1822f062e 0x460038005045e 0x15f422984eb0329 0x12241e8846707f2) (w 0x403e83bd090e 0x2c00483eb0952 0x1cc0148106802b 0x2ec05e80030b82)) (q (w 0x31406f801b011a 0x27e4544807b0186 0x5426988f50892 0x20f4008880f108a) (w 0x1f408280050b2e 0x2400580070002 0x1222001c00b00de 0x3f407c831913fe)))) (q (q (q (w 0x1f41de800d039e 0x52002c00b0002 0x1f843f4800100ee 0x1600480050a7a) (w 0x1e00383430025 0x67c30086030a05 0x1f402c808304de 0x2c07f8001077a)) (q (w 0x242cb80b4801b 0x1f0c0908007001a 0x29d424380f712a6 0xc1de8903025e) (w 0x14117807d020a 0x403b800b0002 0x7800b00de 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h3 h14 h26 h28 h33 h42 h56 h58 h60 h62 h64 h94 h100 h107 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4008 u42 42),(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,(R Z1844 u164 164),(R u120 Z2890 120)⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2158,(R u121 Z3143 121)⟩,⟨Z522,(R u121 Z1274 121),Z2411,Z3471⟩,⟨Z758,Z1571,Z2641,Z3908⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,Z952,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z339 7),Z4157,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1143 7),Z2223,(R (R Z3235 u64 64) u191 191)⟩,⟨Z574,(R (R Z1363 u28 28) u155 155),Z2479,Z3609⟩,⟨Z794,Z1592,(R u120 Z2674 120),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z1958,(R u121 Z2940 121)⟩,⟨(R u1 Z392 1),Z1183,(R u37 Z2285 37),Z3317⟩,⟨Z629,Z1437,(R u121 Z2523 121),Z3689⟩,⟨(R u1 Z823 1),(R u94 Z1636 94),Z2748,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z179,(R Z4104 u100 100),Z179,Z179⟩,Z1022,(R u120 Z2053 120),(R u57 Z3014 57)⟩,⟨Z477,(R u120 Z1223 120),Z2366,Z3384⟩,⟨(R u7 Z716 7),(R (R u94 (R Z1552 u90 90) 94) u126 126),Z2588,Z3773⟩,⟨(R u26 Z879 26),Z1758,Z2806,(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2896 120)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4133 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1089,Z2166,(R u62 Z3166 62)⟩,⟨(R Z544 u107 107),(R u121 Z1280 121),(R Z2430 u107 107),Z3500⟩,⟨Z775,Z1579,Z2645,Z3919⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4053 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨(R u7 Z343 7),(R u7 Z1149 7),(R u60 Z2231 60),Z3257⟩,⟨Z581,Z1381,Z2485,Z3632⟩,⟨Z798,Z1598,(R (R Z2697 u100 100) u124 124),Z3949⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,Z1002,(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨(R u1 Z401 1),Z1194,(R u101 Z2316 101),Z3322⟩,⟨Z637,(R (R Z1446 u90 90) u124 124),Z2537,Z3703⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R u62 Z2770 62),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4108 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨(R Z487 u90 90),(R u120 Z1227 120),(R Z2379 u126 126),Z3390⟩,⟨(R u7 Z723 7),Z1556,Z2592,Z3821⟩,⟨Z887,Z1765,(R Z2830 u56 56),(R Z3991 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u3 3),(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z322 71),(R Z4140 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1107 94),Z2181,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z548,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2450,Z3517⟩,⟨(R Z779 u14 14),Z1583,Z2650,Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4057 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨(R u71 Z366 71),(R u71 Z1167 71),(R u60 Z2242 60),Z3261⟩,⟨Z595,Z1389,(R u57 Z2490 57),Z3645⟩,⟨Z802,Z1606,(R u37 Z2708 37),Z3953⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,Z1008,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z436,(R Z1206 u56 56),Z2325,Z3328⟩,⟨(R Z649 u69 69),(R (R Z1472 u30 30) u157 157),Z2560,Z3746⟩,⟨Z865,Z1712,(R u120 Z2780 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z285,(R Z4115 u42 42),Z285,Z285⟩,Z1058,(R u121 Z2096 121),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z499,(R u57 (R u26 Z1239 26) 57),Z2388,Z3424⟩,⟨(R u71 Z739 71),Z1560,Z2606,Z3854⟩,⟨Z902,(R (R Z1791 u3 3) u33 33),(R u120 Z2837 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4041 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z332 71),Z4147,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),(R Z2191 u171 171),Z3231⟩,⟨(R (R Z569 u28 28) u140 140),Z1353,(R (R Z2461 u64 64) u176 176),Z3548⟩,⟨Z787,Z1588,Z2657,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨(R u71 Z370 71),(R u71 Z1174 71),(R (R (R Z2274 u100 100) u107 107) u124 124),(R u120 Z3299 120)⟩,⟨Z599,Z1393,(R u57 Z2503 57),Z3665⟩,⟨Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2716 37),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4092,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1018,Z2029,(R u57 Z3010 57)⟩,⟨(R (R Z462 u14 14) u42 42),(R u120 Z1215 120),(R (R Z2351 u14 14) u42 42),Z3359⟩,⟨(R u7 Z707 7),(R u94 Z1534 94),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨(R u26 Z875 26),(R (R Z1736 u33 33) u42 42),(R u120 Z2792 120),Z3982⟩⟩,⟨⟨⟨Z292,Z4119,Z292,Z292⟩,(R Z1072 u69 69),Z2148,(R u57 Z3117 57)⟩,⟨Z512,(R u57 Z1248 57),Z2401,Z3443⟩,⟨(R u71 Z746 71),Z1565,(R Z2618 u179 179),(R Z3898 u14 14)⟩,⟨(R Z911 u90 90),(R Z1839 u164 164),Z2850,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4009 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,(R u37 Z1873 37),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1077,Z2159,(R u121 Z3144 121)⟩,⟨Z525,(R u121 Z1276 121),Z2412,Z3472⟩,⟨Z764,Z1572,Z2642,Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z340 7),Z4161,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1145 7),Z2228,(R (R Z3236 u64 64) u191 191)⟩,⟨Z575,(R (R Z1364 u28 28) u155 155),Z2482,Z3610⟩,⟨Z795,Z1594,Z2677,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4070 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121)⟩,⟨(R u1 Z395 1),Z1184,(R u37 Z2291 37),Z3318⟩,⟨Z631,(R (R Z1442 u90 90) u124 124),(R u121 Z2525 121),Z3691⟩,⟨(R u65 Z840 65),Z1641,Z2753,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z181,(R (R Z4105 u42 42) u100 100),Z181,Z181⟩,Z1023,(R u120 Z2057 120),(R u57 Z3015 57)⟩,⟨Z479,(R u120 Z1224 120),Z2368,Z3385⟩,⟨(R u7 Z719 7),Z1553,Z2589,Z3810⟩,⟨(R u26 Z881 26),(R Z1760 u100 100),Z2817,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u101 Z1889 101),(R u120 Z2902 120)⟩,⟨⟨(R u71 Z319 71),(R Z4134 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),Z2167,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z545 u107 107),(R u26 Z1296 26),(R Z2434 u107 107),Z3501⟩,⟨Z776,Z1580,Z2646,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z344 7),(R u71 Z1158 71),Z2232,Z3258⟩,⟨Z587,Z1384,Z2486,Z3635⟩,⟨Z799,Z1600,Z2700,Z3950⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,Z1004,(R u101 (R u71 Z1988 71) 101),(R u121 Z2945 121)⟩,⟨(R u1 Z402 1),Z1196,(R u101 Z2317 101),Z3324⟩,⟨Z638,Z1447,Z2541,Z3706⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u62 Z2771 62),(R (R Z3971 u14 14) u42 42)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4109 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1050,(R u57 Z2080 57),(R (R Z3050 u107 107) u124 124)⟩,⟨Z493,(R u120 Z1228 120),Z2382,Z3412⟩,⟨(R u7 Z725 7),Z1557,Z2593,Z3823⟩,⟨Z891,Z1773,(R u120 Z2833 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4038 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u3 3),(R u101 Z1895 101),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z327 71),(R Z4141 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1119 94),Z2183,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z550,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R Z2456 u64 64) u176 176),Z3524⟩,⟨(R Z780 u14 14),Z1584,Z2651,Z3928⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨(R u71 Z367 71),(R u71 Z1169 71),(R u60 Z2243 60),Z3262⟩,⟨Z596,Z1390,(R u57 Z2493 57),Z3651⟩,⟨Z803,Z1614,(R u37 Z2710 37),Z3954⟩⟩,⟨⟨⟨Z159,(R Z4086 u42 42),Z159,Z159⟩,Z1009,Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z440,Z1209,Z2329,Z3351⟩,⟨(R Z651 u69 69),Z1499,(R (R Z2562 u58 58) u178 178),Z3749⟩,⟨(R u26 Z866 26),Z1724,(R u120 Z2783 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z287,(R Z4116 u107 107),Z287,Z287⟩,Z1060,(R u121 Z2100 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z500,(R u57 (R u26 Z1242 26) 57),Z2389,Z3425⟩,⟨(R u71 Z740 71),Z1562,Z2613,Z3866⟩,⟨Z903,(R (R Z1813 u100 100) u107 107),(R u120 Z2839 120),Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4042 u107 107),Z35,Z35⟩,Z947,(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),(R Z2193 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),Z1355,Z2463,Z3550⟩,⟨Z788,Z1589,(R u60 Z2661 60),Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨Z386,(R u71 Z1175 71),Z2276,Z3300⟩,⟨(R (R Z621 u5 5) u14 14),Z1425,(R Z2511 u33 33),Z3666⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4094,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1019,(R Z2034 u56 56),(R u57 Z3011 57)⟩,⟨Z467,(R u120 Z1217 120),Z2356,Z3372⟩,⟨(R u7 Z710 7),(R u94 Z1540 94),Z2573,Z3756⟩,⟨Z876,(R (R Z1737 u33 33) u42 42),(R u120 Z2795 120),Z3983⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,(R Z1073 u69 69),Z2150,(R u57 Z3118 57)⟩,⟨(R Z514 u3 3),(R u57 Z1250 57),Z2404,Z3445⟩,⟨(R u71 Z748 71),Z1566,(R Z2619 u179 179),Z3900⟩,⟨(R Z912 u90 90),(R Z1840 u164 164),Z2858,(R Z4005 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4010,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z921,(R u37 Z1875 37),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1080,Z2164,(R u121 Z3149 121)⟩,⟨Z531,(R u121 Z1277 121),Z2418,Z3488⟩,⟨Z765,Z1574,Z2643,Z3914⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4050,(R u1 Z40 1),(R u1 Z40 1)⟩,Z958,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨(R u7 Z341 7),(R u7 Z1146 7),(R u60 Z2229 60),Z3246⟩,⟨Z577,(R (R Z1365 u28 28) u155 155),Z2483,Z3612⟩,⟨Z796,Z1595,(R u120 Z2680 120),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4071 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121)⟩,⟨(R u1 Z396 1),Z1187,(R u101 Z2304 101),Z3319⟩,⟨Z632,(R (R Z1443 u90 90) u124 124),(R u121 Z2529 121),Z3696⟩,⟨(R u65 Z843 65),(R u94 Z1647 94),(R u62 Z2758 62),(R (R Z3968 u14 14) u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z4106 u100 100) u107 107),Z184,Z184⟩,Z1028,(R Z2059 u100 100),(R u121 Z3036 121)⟩,⟨Z481,Z1225,Z2370,Z3386⟩,⟨(R u7 Z720 7),Z1554,Z2590,Z3813⟩,⟨(R u26 Z882 26),(R Z1761 u100 100),Z2824,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u101 Z1890 101),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z320 71),(R Z4135 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),Z2168,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z546,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2435,Z3505⟩,⟨Z777,Z1581,Z2647,(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1914 37),(R u121 Z2930 121)⟩,⟨(R u71 Z361 71),(R u71 Z1161 71),(R u60 Z2233 60),Z3259⟩,⟨Z593,Z1387,Z2487,Z3641⟩,⟨Z800,Z1603,(R u37 Z2703 37),(R Z3951 u42 42)⟩⟩,⟨⟨⟨Z156,Z4078,Z156,Z156⟩,Z1005,(R u101 (R u71 Z1997 71) 101),(R u121 Z2980 121)⟩,⟨(R u65 Z415 65),Z1199,(R u101 Z2320 101),Z3325⟩,⟨Z644,(R (R Z1469 u30 30) u157 157),Z2548,Z3742⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),(R u62 Z2773 62),(R (R Z3972 u14 14) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4113 u100 100),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1054,(R u57 Z2083 57),Z3105⟩,⟨Z496,Z1229,Z2383,Z3415⟩,⟨(R u71 Z733 71),Z1558,Z2594,Z3824⟩,⟨Z894,(R (R Z1787 u3 3) u33 33),(R u120 Z2834 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z943 u3 3),(R u101 Z1896 101),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z328 71),(R Z4142 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,Z2185,Z3211⟩,⟨Z551,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),Z3545⟩,⟨(R Z782 u14 14),Z1585,(R u60 Z2655 60),Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,Z974,(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨(R u71 Z368 71),(R u71 Z1171 71),Z2262,Z3263⟩,⟨Z597,Z1391,(R u57 Z2497 57),Z3661⟩,⟨Z804,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2712 37),Z3955⟩⟩,⟨⟨⟨Z160,(R Z4088 u107 107),Z160,Z160⟩,Z1012,Z2022,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u26 Z443 26),(R u120 Z1212 120),(R u62 Z2332 62),Z3352⟩,⟨(R u94 Z695 94),(R u94 Z1528 94),(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨(R u26 Z869 26),Z1728,Z2786,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z289,(R Z4117 u107 107),Z289,Z289⟩,Z1067,Z2145,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z503,(R u57 (R u26 Z1244 26) 57),Z2392,Z3427⟩,⟨(R u71 Z742 71),Z1563,(R Z2615 u179 179),Z3868⟩,⟨Z906,Z1819,(R u120 Z2841 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,(R u7 Z1137 7),(R Z2194 u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),Z1358,Z2466,Z3551⟩,⟨Z790,Z1590,(R u60 Z2662 60),Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨Z387,Z1177,(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨Z626,Z1426,(R u121 Z2516 121),Z3668⟩,⟨(R u1 Z817 1),(R u94 Z1633 94),(R u101 Z2742 101),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4102,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1020,(R Z2035 u56 56),(R u57 Z3012 57)⟩,⟨Z470,Z1220,Z2359,Z3373⟩,⟨(R u7 Z713 7),(R (R u94 (R Z1548 u90 90) 94) u126 126),Z2583,Z3757⟩,⟨Z877,Z1755,Z2798,Z3984⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4121,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1074 u69 69),Z2152,(R u57 Z3123 57)⟩,⟨(R Z519 u3 3),(R u57 Z1251 57),Z2406,Z3449⟩,⟨(R u71 Z751 71),Z1568,(R Z2620 u179 179),Z3902⟩,⟨(R Z915 u90 90),(R Z1842 u164 164),(R u120 Z2888 120),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u37 Z1885 37),(R u120 Z2895 120)⟩,⟨⟨(R u7 Z314 7),(R (R Z4132 u42 42) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1083,Z2165,(R u121 Z3150 121)⟩,⟨(R Z541 u107 107),(R u121 Z1279 121),Z2424,Z3491⟩,⟨Z768,Z1577,Z2644,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨(R u7 Z342 7),(R u7 Z1148 7),Z2230,Z3251⟩,⟨Z579,(R (R Z1366 u28 28) u155 155),Z2484,Z3613⟩,⟨Z797,Z1597,(R u120 Z2686 120),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121)⟩,⟨(R u1 Z398 1),Z1193,(R u101 Z2313 101),Z3321⟩,⟨Z635,(R (R Z1444 u90 90) u124 124),(R u121 Z2532 121),Z3701⟩,⟨(R u65 Z845 65),Z1657,(R u62 Z2762 62),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4107 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,Z2064,(R u121 Z3038 121)⟩,⟨Z484,(R u120 Z1226 120),Z2373,Z3388⟩,⟨(R u7 Z722 7),Z1555,Z2591,Z3820⟩,⟨(R u26 Z884 26),(R Z1762 u100 100),(R Z2829 u56 56),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u101 Z1891 101),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z321 71),(R Z4139 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1100 u30 30) u150 150),Z2169,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z547,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2439,Z3506⟩,⟨Z778,Z1582,(R u60 Z2649 60),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4056 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 Z1915 37),(R u121 Z2931 121)⟩,⟨(R u71 Z365 71),(R u71 Z1163 71),(R u60 Z2240 60),Z3260⟩,⟨Z594,Z1388,Z2488,Z3644⟩,⟨Z801,Z1605,(R u37 Z2706 37),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z157,(R Z4080 u100 100),Z157,Z157⟩,Z1006,(R u101 (R u71 Z1999 71) 101),Z2999⟩,⟨(R u65 Z424 65),(R Z1205 u56 56),(R u101 Z2322 101),Z3327⟩,⟨(R Z647 u69 69),(R (R Z1470 u30 30) u157 157),Z2554,Z3745⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),(R Z2776 u56 56),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z284,(R Z4114 u42 42),Z284,Z284⟩,Z1056,(R (R Z2086 u33 33) u42 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z497,Z1235,Z2385,Z3420⟩,⟨(R u71 Z736 71),Z1559,Z2600,Z3825⟩,⟨Z897,(R (R Z1788 u3 3) u33 33),(R u120 Z2836 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,Z944,(R u101 Z1898 101),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z330 71),(R Z4146 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2188,Z3226⟩,⟨Z557,Z1341,(R (R Z2460 u64 64) u176 176),Z3547⟩,⟨Z785,Z1586,(R u60 Z2656 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨(R u71 Z369 71),(R u71 Z1172 71),(R (R (R Z2270 u100 100) u107 107) u124 124),(R u120 Z3298 120)⟩,⟨Z598,Z1392,(R u57 Z2499 57),Z3663⟩,⟨Z808,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2714 37),Z3959⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1017,Z2026,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u26 Z454 26),Z1213,(R u62 Z2343 62),Z3353⟩,⟨Z700,(R u94 Z1529 94),(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨(R u26 Z873 26),(R (R Z1734 u33 33) u42 42),(R u120 Z2791 120),Z3980⟩⟩,⟨⟨⟨Z290,Z4118,Z290,Z290⟩,(R Z1070 u69 69),Z2147,(R u57 Z3116 57)⟩,⟨Z509,(R u57 (R u26 Z1245 26) 57),Z2394,Z3430⟩,⟨(R u71 Z745 71),Z1564,(R Z2616 u179 179),Z3896⟩,⟨Z909,Z1822,Z2843,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z336 7),Z4153,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1139 7),(R Z2195 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1362 u28 28) u155 155),Z2478,Z3608⟩,⟨Z791,Z1591,(R u60 Z2667 60),Z3943⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R (R Z994 u28 28) u148 148),Z1957,(R u121 Z2939 121)⟩,⟨(R u1 Z389 1),Z1182,(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z628,Z1428,(R u121 Z2519 121),Z3670⟩,⟨(R u1 Z821 1),(R u94 Z1634 94),(R u101 Z2745 101),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z178,(R Z4103 u100 100),Z178,Z178⟩,Z1021,(R u120 Z2051 120),(R u57 Z3013 57)⟩,⟨Z473,(R u120 Z1221 120),Z2362,Z3382⟩,⟨(R u7 Z714 7),(R (R u94 (R Z1551 u90 90) 94) u126 126),Z2586,Z3769⟩,⟨(R u26 Z878 26),Z1756,(R Z2804 u126 126),Z3986⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4122,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1075 u69 69),Z2157,(R u121 Z3142 121)⟩,⟨Z520,(R u57 Z1253 57),Z2408,Z3469⟩,⟨Z754,Z1569,Z2638,Z3906⟩,⟨(R Z916 u90 90),(R Z1843 u164 164),(R u120 Z2889 120),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
