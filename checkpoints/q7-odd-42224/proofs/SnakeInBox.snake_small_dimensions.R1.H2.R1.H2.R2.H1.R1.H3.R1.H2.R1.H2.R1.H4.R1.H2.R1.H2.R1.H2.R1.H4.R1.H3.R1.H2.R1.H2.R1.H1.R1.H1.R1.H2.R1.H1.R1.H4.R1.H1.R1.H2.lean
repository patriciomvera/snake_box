import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 286739) (lf 1477220814650114056) (lf 974935) (lf 117659287601196)) (node (lf 10403111059) (lf 14832804051) (lf 3482023) (lf 125358553464916)) (node (lf 95119098552483) (lf 8265136760400524181660) (lf 3359067) (lf 95119098552483)) (node (lf 101167352037526) (lf 136904835899593) (lf 14228185172) (lf 101167352037526))) (node (node (lf 1122437) (lf 1794243) (lf 141303956299961) (lf 15436529766)) (node (lf 100615985504407) (lf 119311441764553) (lf 3424537) (lf 138555109113976)) (node (lf 56627600613411) (lf 9445746397716005191888) (lf 3408231) (lf 56627600613411)) (node (lf 138001260044443) (lf 7315742821) (lf 10201096216) (lf 138001260044443))) (node (node (lf 40133852274697) (lf 1695823) (lf 16980599003) (lf 1695811)) (node (lf 102814874558611) (lf 6376104027) (lf 3195179) (lf 102814874558611)) (node (lf 162730472669192) (lf 59930162520101) (lf 3252619) (lf 162730472669192)) (node (lf 1859779) (lf 139104127393965) (lf 10469531676) (lf 1859779))) (node (node (lf 1433735) (lf 1728595) (lf 974943) (lf 116561655005256)) (node (lf 123705863938201) (lf 68725987057693) (lf 3162443) (lf 123705863938201)) (node (lf 130303739125901) (lf 13208400242012120989734) (lf 3473791) (lf 130303739125901)) (node (lf 7822338331541218279556) (lf 1007715) (lf 11274936360) (lf 7822338331541218279556)))) (node (node (node (lf 1597573) (lf 7969930299079227113608) (lf 16712130743) (lf 136350985551916)) (node (lf 1745043) (lf 1761367) (lf 3195149) (lf 123159664394326)) (node (lf 125905692565667) (lf 6510338135) (lf 3375457) (lf 125905692565667)) (node (lf 1107986675685179542) (lf 1117020816129425576) (lf 15033491552) (lf 1107986675685179542))) (node (node (lf 1613957) (lf 5436448837) (lf 141303956054201) (lf 1597626)) (node (lf 6715326495144419672198) (lf 136903762043081) (lf 3195163) (lf 6715326495144419672198)) (node (lf 100617059377319) (lf 6913040483) (lf 3539303) (lf 100617059377319)) (node (lf 137451504222362) (lf 59930565189677) (lf 13892780056) (lf 137451504222362))) (node (node (lf 110512261243017) (lf 909391) (lf 2072701) (lf 14362001475)) (node (lf 981871590655615122) (lf 16846135515) (lf 3350935) (lf 981871590655615122)) (node (lf 8560118005452542083208) (lf 1603336999258325028) (lf 3449251) (lf 8560118005452542083208)) (node (lf 55531042054213) (lf 1957999) (lf 116558702215196) (lf 55531042054213))) (node (node (lf 927837191354318982) (lf 6107619411) (lf 17249042680) (lf 14362992726)) (node (lf 11476967587) (lf 105181121531399715324264476) (lf 3178833) (lf 11476967587)) (node (lf 1062944631225090188) (lf 9076870068535266394310) (lf 10470088732) (lf 1062944631225090188)) (node (lf 56630687899719) (lf 2056439) (lf 123156577386536) (lf 56630687899719)))) (node (node (node (lf 1597587) (lf 8560262142083443753096) (lf 1117028512710705334) (lf 1597622)) (node (lf 1745049) (lf 12618104419007622332438) (lf 3260687) (lf 138552827412566)) (node (lf 11342749829) (lf 1008928926708908190) (lf 3490145) (lf 11342749829)) (node (lf 16711622839) (lf 109412288176133265261609002) (lf 16644104312) (lf 16711622839))) (node (node (lf 581639) (lf 6241755205) (lf 1153058410315055288) (lf 14228602964)) (node (lf 18790686742) (lf 123709622493337) (lf 3211559) (lf 18790686742)) (node (lf 6715398561535624495238) (lf 6913024035) (lf 3375473) (lf 6715398561535624495238)) (node (lf 173731159048220) (lf 8389501005) (lf 125354526933016) (lf 173731159048220))) (node (node (lf 9887797121270329483268) (lf 1958095) (lf 141304224653533) (lf 15302418532)) (node (lf 10805813403) (lf 9224371956933029675162) (lf 3211591) (lf 10805813403)) (node (lf 102815948431523) (lf 1062977070778040484) (lf 3187075) (lf 102815948431523)) (node (lf 97926090784102505085681668) (lf 131407344681134) (lf 126454307012636) (lf 97926090784102505085681668))) (node (node (lf 5435957257) (lf 14698602707) (lf 3187075) (lf 15435874383)) (node (lf 1017906985415508131) (lf 139103053766813) (lf 3424597) (lf 1017906985415508131)) (node (lf 16040452267) (lf 9076870068535266164902) (lf 1490951) (lf 16040452267)) (node (lf 127008023060679) (lf 2056403) (lf 138549740404776) (lf 127008023060679)))) (node (node (node (lf 872488965) (lf 1679555) (lf 25233924214) (lf 14228570196)) (node (lf 954848893111255172) (lf 9076770979996205891734) (lf 3277079) (lf 136354743648356)) (node (lf 15369347237) (lf 193520556818512) (lf 3424613) (lf 15369347237)) (node (lf 12416524441) (lf 16040943787) (lf 92369177608216) (lf 12416524441))) (node (node (lf 1630343) (lf 14027432133) (lf 1024123) (lf 15436562534)) (node (lf 14563877015) (lf 123709622395033) (lf 3408169) (lf 14563877015)) (node (lf 22542605918217) (lf 15772475619) (lf 3482023) (lf 22542605918217)) (node (lf 811075) (lf 139104127639725) (lf 92369446043676) (lf 811075))) (node (node (lf 1187975) (lf 6510223433) (lf 139105000063196) (lf 16644595832)) (node (lf 990879889489084556) (lf 51133398294557) (lf 3424585) (lf 990879889489084556)) (node (lf 1053937981860438178) (lf 1892455) (lf 3506557) (lf 1053937981860438178)) (node (lf 125908377215173) (lf 24696963152) (lf 12215189544) (lf 125908377215173))) (node (node (lf 5570224147) (lf 1531274456545771588) (lf 3326211) (lf 16912449615)) (node (lf 24741763391493) (lf 139103322218653) (lf 3359063) (lf 24741763391493)) (node (lf 97318457376912) (lf 128108608659625) (lf 1597575) (lf 97318457376912)) (node (lf 1646665) (lf 991351) (lf 13087637548) (lf 1646665))))) (node (node (node (node (lf 9518817198302440767492) (lf 1477224663142154248) (lf 7986798679) (lf 123156845821996)) (node (lf 14161240211) (lf 14832836821) (lf 3514795) (lf 126458065109076)) (node (lf 11342749859) (lf 1826911) (lf 3440987) (lf 11342749859)) (node (lf 135252279746726) (lf 136904835899561) (lf 14362001415) (lf 135252279746726))) (node (node (lf 13221568645) (lf 1925315) (lf 136905775456473) (lf 16644489336)) (node (lf 118209782161559) (lf 136903762043093) (lf 3473689) (lf 118209782161559)) (node (lf 1324114368157466630) (lf 9445746397716005126304) (lf 3424615) (lf 1324114368157466630)) (node (lf 12550750362) (lf 8389501035) (lf 13087473688) (lf 12550750362))) (node (node (lf 40134926016521) (lf 663631) (lf 16980598971) (lf 1695939)) (node (lf 120409073885339) (lf 104576584825608357357961242) (lf 3522861) (lf 120409073885339)) (node (lf 128104447402149) (lf 59930162274341) (lf 3375481) (lf 128104447402149)) (node (lf 1613893) (lf 1135037413930598604) (lf 13087506460) (lf 1613893))) (node (node (lf 1433759) (lf 5839167571) (lf 909407) (lf 136352864600136)) (node (lf 1335331) (lf 68725718556749) (lf 3195211) (lf 1335331)) (node (lf 130304007577765) (lf 128108608643239) (lf 3506559) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 1007699) (lf 13892911144) (lf 8412634141899923931268)))) (node (node (node (lf 1204359) (lf 8560226109437932765320) (lf 16577781975) (lf 138550008840236)) (node (lf 10537345157) (lf 52232641372183) (lf 3162383) (lf 125358687682646)) (node (lf 15369281699) (lf 6376087639) (lf 3408225) (lf 15369281699)) (node (lf 135252212498582) (lf 1049465172316979368) (lf 15301927012) (lf 135252212498582))) (node (node (lf 73735) (lf 6241787981) (lf 136904835801273) (lf 13423296584)) (node (lf 7895918115861830975622) (lf 136903762043033) (lf 3522845) (lf 7895918115861830975622)) (node (lf 127005875314855) (lf 7181475939) (lf 3359083) (lf 127005875314855)) (node (lf 368669) (lf 8389501029) (lf 116558433779736) (lf 368669))) (node (node (lf 6198790635083801870468) (lf 1712335) (lf 8389501021) (lf 14362894422)) (node (lf 981886983952621714) (lf 14832853147) (lf 3547567) (lf 981886983952621714)) (node (lf 1400875) (lf 1603340847750348836) (lf 3473785) (lf 1400875)) (node (lf 46734143692805) (lf 7449960551) (lf 117658213859356) (lf 46734143692805))) (node (node (lf 1187857) (lf 14430150867) (lf 17249042656) (lf 15033172047)) (node (lf 15235063971) (lf 123709890978005) (lf 3244369) (lf 15235063971)) (node (lf 1062946280693858444) (lf 9076870068535266394278) (lf 11274616839) (lf 1062946280693858444)) (node (lf 98530627489893313900199942) (lf 2023651) (lf 125355600674856) (lf 98530627489893313900199942)))) (node (node (node (lf 1597603) (lf 745549) (lf 2039929) (lf 13423263816)) (node (lf 1286277) (lf 9076798002144061571270) (lf 3326223) (lf 136354475212896)) (node (lf 15369314469) (lf 1843297) (lf 3514795) (lf 15369314469)) (node (lf 101717107875993) (lf 16040960235) (lf 16912449543) (lf 101717107875993))) (node (node (lf 1122439) (lf 7315497029) (lf 1121531562716496056) (lf 14362820694)) (node (lf 153933305790472) (lf 136903762026697) (lf 3227943) (lf 153933305790472)) (node (lf 8486285992611741450374) (lf 15504023779) (lf 3408241) (lf 8486285992611741450374)) (node (lf 565315) (lf 8389500973) (lf 126454038577176) (lf 565315))) (node (node (lf 112711552966797) (lf 1712209) (lf 1153060609606910172) (lf 15435874371)) (node (lf 10537361549) (lf 1810525) (lf 3227975) (lf 10537361549)) (node (lf 129205167038635) (lf 1044961022799544484) (lf 3219847) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 7449976913) (lf 136349911810076) (lf 97926681079912863791333380))) (node (node (lf 11879456905) (lf 14430134419) (lf 3195139) (lf 15436734566)) (node (lf 1351717) (lf 123709890928845) (lf 3473749) (lf 1351717)) (node (lf 16040452263) (lf 9076870067985174806694) (lf 1491079) (lf 16040452263)) (node (lf 7896134315035445444742) (lf 1859795) (lf 12215222316) (lf 7896134315035445444742)))) (node (node (node (lf 2483101701) (lf 1925325) (lf 25233924214) (lf 14362787926)) (node (lf 1237015) (lf 9076798002144061472918) (lf 3326231) (lf 138553766936676)) (node (lf 15369281669) (lf 193520556802128) (lf 3457381) (lf 15369281669)) (node (lf 16711622825) (lf 15772442795) (lf 94568200896536) (lf 16711622825))) (node (node (lf 1122313) (lf 15906513101) (lf 1007723) (lf 16644522104)) (node (lf 1269787) (lf 136904298930329) (lf 3457321) (lf 1269787)) (node (lf 1333088032240467976) (lf 15504007331) (lf 3506545) (lf 1333088032240467976)) (node (lf 1614019) (lf 139104127590605) (lf 94568469331996) (lf 1614019))) (node (node (lf 1302673) (lf 5436416017) (lf 140754468831452) (lf 16912449603)) (node (lf 10671579287) (lf 53332555767885) (lf 3457353) (lf 10671579287)) (node (lf 1417261) (lf 13208400242012121219142) (lf 3359103) (lf 1417261)) (node (lf 125907571875973) (lf 24696946768) (lf 12483625000) (lf 125907571875973))) (node (node (lf 1237139) (lf 186923151433810) (lf 3350935) (lf 16913129596)) (node (lf 55528357437477) (lf 139103053717709) (lf 3424599) (lf 55528357437477)) (node (lf 1515685) (lf 136904835915977) (lf 13422878792) (lf 1515685)) (node (lf 40136939708425) (lf 8121147495) (lf 109962706092076) (lf 40136939708425))))) (node (node (node (node (lf 1106053) (lf 1477224663142137864) (lf 16712130791) (lf 125355869110316)) (node (lf 1253523) (lf 14832804037) (lf 3547567) (lf 136353669906516)) (node (lf 125905424130211) (lf 53332690034775) (lf 3277149) (lf 125905424130211)) (node (lf 135252279746710) (lf 128108474212521) (lf 14362402902) (lf 135252279746710))) (node (node (lf 1155205) (lf 1053962173398220994) (lf 141303956185305) (lf 16912924796)) (node (lf 118209782145171) (lf 123709622509769) (lf 3490073) (lf 118209782145171)) (node (lf 100616656707747) (lf 9445746397715736690848) (lf 3457383) (lf 100616656707747)) (node (lf 16778748074) (lf 7315742765) (lf 109961363914776) (lf 16778748074))) (node (node (lf 40134926082057) (lf 647239) (lf 16846250171) (lf 14227767363)) (node (lf 120409073901723) (lf 14967087323) (lf 3195197) (lf 120409073901723)) (node (lf 101716705222823) (lf 1603340847750594628) (lf 3408249) (lf 101716705222823)) (node (lf 46734412161093) (lf 1067481769849749676) (lf 109961632350236) (lf 46734412161093))) (node (node (lf 1695903) (lf 6107603027) (lf 1720442135784570974) (lf 138551887888456)) (node (lf 2617548835) (lf 51132995575837) (lf 3244363) (lf 2617548835)) (node (lf 792728653582860428) (lf 128108608413863) (lf 10200743943) (lf 792728653582860428)) (node (lf 8412670172895966150788) (lf 811091) (lf 116559507521576) (lf 8412670172895966150788)))) (node (node (node (lf 1335431) (lf 8560262138234951729288) (lf 16577781943) (lf 1523894)) (node (lf 1286297) (lf 12618104422856248672326) (lf 3211535) (lf 126458199326806)) (node (lf 11611218085) (lf 12913153249393756520526) (lf 3440993) (lf 11611218085)) (node (lf 12416639145) (lf 1117020816129196200) (lf 15436144742) (lf 12416639145))) (node (node (lf 188423) (lf 7315529805) (lf 1153058410315186392) (lf 1523791)) (node (lf 1253401) (lf 123709622493385) (lf 3178789) (lf 1253401)) (node (lf 127005875298467) (lf 6778806307) (lf 3391851) (lf 127005875298467)) (node (lf 1024045) (lf 7315693645) (lf 117657945423896) (lf 1024045))) (node (node (lf 7379382255801213173892) (lf 1695943) (lf 1711436586065690716) (lf 15033172035)) (node (lf 1286173) (lf 14967070875) (lf 3178821) (lf 1286173)) (node (lf 163830185680930) (lf 130307766132901) (lf 3506553) (lf 163830185680930)) (node (lf 55531042086981) (lf 909419) (lf 123155772080156) (lf 55531042086981))) (node (node (lf 1140957193) (lf 14698586323) (lf 17249009888) (lf 15034081376)) (node (lf 11476983971) (lf 139103322218715) (lf 3375445) (lf 11476983971)) (node (lf 11879702695) (lf 8781695141208057757862) (lf 11275395112) (lf 11879702695)) (node (lf 98531217785703672605851654) (lf 2023635) (lf 126455112319016) (lf 98531217785703672605851654)))) (node (node (node (lf 873787397950718084) (lf 12175328519692063703106) (lf 25233924214) (lf 1491023)) (node (lf 1745053) (lf 8191327264458147414166) (lf 3211543) (lf 138553498501216)) (node (lf 125905424130181) (lf 1585320401457348688) (lf 3539297) (lf 125905424130181)) (node (lf 136901614297257) (lf 16846266603) (lf 16912539772) (lf 136901614297257))) (node (node (lf 1237127) (lf 5167947789) (lf 1153058409375531192) (lf 15033909344)) (node (lf 153933305790472) (lf 136903762026649) (lf 3326247) (lf 153933305790472)) (node (lf 8486322024707362447494) (lf 15772459235) (lf 3441009) (lf 8486322024707362447494)) (node (lf 581699) (lf 139104127639781) (lf 136349643374616) (lf 581699))) (node (node (lf 918820095555379332) (lf 5436448841) (lf 140754468946156) (lf 15436636262)) (node (lf 14832345243) (lf 53332555817045) (lf 3342663) (lf 14832345243)) (node (lf 102816082649251) (lf 1062975421309026468) (lf 3391869) (lf 102816082649251)) (node (lf 117111747322053) (lf 202317522370640) (lf 138548935098396) (lf 117111747322053))) (node (node (lf 14026940553) (lf 8043744303020015894674) (lf 3227907) (lf 16643981391)) (node (lf 24741763391523) (lf 139103322218709) (lf 3490133) (lf 24741763391523)) (node (lf 97318524526761) (lf 136904835916005) (lf 1523719) (lf 97318524526761)) (node (lf 8486430125394151096454) (lf 137455464104146) (lf 12483657772) (lf 8486430125394151096454)))) (node (node (node (lf 4630585349) (lf 1794255) (lf 3080313) (lf 15033876576)) (node (lf 47830433718291) (lf 9076798001593970114710) (lf 3375385) (lf 136354877866086)) (node (lf 8412490009117514285188) (lf 141302345490653) (lf 3506533) (lf 8412490009117514285188)) (node (lf 16711622809) (lf 9224444023324234498218) (lf 12215058456) (lf 16711622809))) (node (node (lf 22541666164741) (lf 15906480325) (lf 1007707) (lf 16912957564)) (node (lf 155033018785810) (lf 136903761928345) (lf 3506473) (lf 155033018785810)) (node (lf 162730472685604) (lf 8634112179769926238370) (lf 3539313) (lf 162730472685604)) (node (lf 1630403) (lf 139104127590573) (lf 12215091228) (lf 1630403))) (node (node (lf 1695889) (lf 6510223377) (lf 1007711) (lf 16913031292)) (node (lf 14966579355) (lf 68725987057749) (lf 3490121) (lf 14966579355)) (node (lf 11068532857727317475340) (lf 13208400242012121219110) (lf 3383707) (lf 11068532857727317475340)) (node (lf 125908377247941) (lf 974947) (lf 13087604776) (lf 125908377247941))) (node (node (lf 1269907) (lf 186922681647172) (lf 3416479) (lf 117661971955796)) (node (lf 55528088969221) (lf 139103053717661) (lf 3490135) (lf 55528088969221)) (node (lf 1507492) (lf 136904835915945) (lf 1695879) (lf 1507492)) (node (lf 44535120437257) (lf 8121147479) (lf 13892943916) (lf 44535120437257))))) (node (node (node (node (lf 1335429) (lf 8560262142083443769540) (lf 16712130775) (lf 126455380754476)) (node (lf 1286291) (lf 990910679573217476) (lf 3178765) (lf 138552693194836)) (node (lf 11611185315) (lf 6510338139) (lf 3277151) (lf 11611185315)) (node (lf 1107986675685179542) (lf 136904835670185) (lf 15033171975) (lf 1107986675685179542))) (node (node (lf 1351813) (lf 1679437) (lf 141303956185273) (lf 1523779)) (node (lf 118209782210711) (lf 136904298930391) (lf 3522841) (lf 118209782210711)) (node (lf 127004935774371) (lf 1859683) (lf 3506535) (lf 127004935774371)) (node (lf 16778748058) (lf 68726792478821) (lf 10201194520) (lf 16778748058))) (node (node (lf 110512261111941) (lf 778319) (lf 16846119099) (lf 14228676692)) (node (lf 120409073868947) (lf 14832853203) (lf 3277117) (lf 120409073868947)) (node (lf 8560118009301034123428) (lf 1603340847750594596) (lf 3424633) (lf 8560118009301034123428)) (node (lf 55530505183301) (lf 1135037413930401964) (lf 13892812828) (lf 55530505183301))) (node (node (lf 1695919) (lf 5704933395) (lf 141304224751841) (lf 14228774996)) (node (lf 11208532131) (lf 68725718556701) (lf 3342667) (lf 11208532131)) (node (lf 1062946280693907620) (lf 127008828350631) (lf 10201653272) (lf 1062946280693907620)) (node (lf 1630279) (lf 13651140118577370775602) (lf 117659019165736) (lf 1630279)))) (node (node (node (lf 1335443) (lf 8560262142083443769480) (lf 16577650871) (lf 1491011)) (node (lf 1253509) (lf 12618104422856248672278) (lf 3244303) (lf 136353804124246)) (node (lf 125905692598437) (lf 123710025195735) (lf 3473761) (lf 125905692598437)) (node (lf 12416639129) (lf 1117020815994978472) (lf 16643981319) (lf 12416639129))) (node (node (lf 319495) (lf 5436448781) (lf 1153058410315186360) (lf 1695930)) (node (lf 153933305790472) (lf 136904298930389) (lf 3195173) (lf 153933305790472)) (node (lf 127005875364007) (lf 7181492323) (lf 3285391) (lf 127005875364007)) (node (lf 1024029) (lf 7315693613) (lf 123155503644696) (lf 1024029))) (node (node (lf 9887797112474236461060) (lf 1827023) (lf 141304224768237) (lf 15033983072)) (node (lf 1279072873654468620) (lf 14698569883) (lf 3227973) (lf 1279072873654468620)) (node (lf 102816082665643) (lf 1062977070778040516) (lf 3539321) (lf 102816082665643)) (node (lf 55531042021381) (lf 909415) (lf 125354795368476) (lf 55531042021381))) (node (node (lf 5435957261) (lf 14295916691) (lf 3162371) (lf 15302516836)) (node (lf 15235113123) (lf 139103053766869) (lf 3391829) (lf 15235113123)) (node (lf 11745452199) (lf 9076843046387410583718) (lf 11543830572) (lf 11745452199)) (node (lf 98531217821735768159698950) (lf 2056419) (lf 136350717116456) (lf 98531217821735768159698950)))) (node (node (node (lf 1089541) (lf 1695949) (lf 25233924214) (lf 1695926)) (node (lf 1745029) (lf 9076798002144061571222) (lf 3227927) (lf 126459138850916)) (node (lf 11611185285) (lf 193520556818524) (lf 3391845) (lf 11611185285)) (node (lf 136901614297241) (lf 15906726059) (lf 85772107743256) (lf 136901614297241))) (node (node (lf 1368199) (lf 7315496973) (lf 2056315) (lf 15302344804)) (node (lf 18790686728) (lf 136904298930377) (lf 3375401) (lf 18790686728)) (node (lf 1384489) (lf 15369789603) (lf 3457393) (lf 1384489)) (node (lf 680003) (lf 130307900350637) (lf 138548666662936) (lf 680003))) (node (node (lf 148439304372230) (lf 6510223437) (lf 140754468946140) (lf 16643981379)) (node (lf 14832378013) (lf 68725718605909) (lf 3375433) (lf 14832378013)) (node (lf 129205167022243) (lf 1062977070777794724) (lf 3416479) (lf 129205167022243)) (node (lf 125907840344261) (lf 24696963180) (lf 94569274638376) (lf 125907840344261))) (node (node (lf 3422740499) (lf 1744981) (lf 3252619) (lf 16644694136)) (node (lf 55528088969251) (lf 139103322218701) (lf 3539285) (lf 55528088969251)) (node (lf 97318390276241) (lf 128108608659657) (lf 1523847) (lf 97318390276241)) (node (lf 8486466157489704943750) (lf 2023543) (lf 11543273516) (lf 8486466157489704943750)))) (node (node (node (lf 4630814725) (lf 1925327) (lf 141303956300009) (lf 15302312036)) (node (lf 1252047976952643590) (lf 123709622509781) (lf 3408153) (lf 138553901154406)) (node (lf 1368103) (lf 141302345441489) (lf 3359079) (lf 1368103)) (node (lf 1116994424628641944) (lf 1941613) (lf 12483493912) (lf 1116994424628641944))) (node (node (lf 22541666230281) (lf 15906611405) (lf 16980599019) (lf 13423370312)) (node (lf 102815008792731) (lf 1794139) (lf 3522857) (lf 102815008792731)) (node (lf 162730472685576) (lf 1876069) (lf 3391859) (lf 162730472685576)) (node (lf 1728707) (lf 130307497500845) (lf 12483526684) (lf 1728707))) (node (node (lf 1302663) (lf 101553310987325458780586000) (lf 974959) (lf 13893173320)) (node (lf 14966579351) (lf 53332555767837) (lf 3539273) (lf 14966579351)) (node (lf 130303739125925) (lf 13208400238163494748198) (lf 3441023) (lf 130303739125925)) (node (lf 125908377182341) (lf 974931) (lf 109962437656616) (lf 125908377182341))) (node (node (lf 1728659) (lf 186923151433796) (lf 3449251) (lf 123159530176596)) (node (lf 10773348923200854310916) (lf 139103053652125) (lf 3539287) (lf 10773348923200854310916)) (node (lf 101717107859607) (lf 128108608430249) (lf 14227767303) (lf 101717107859607)) (node (lf 1477224663142154308) (lf 974951) (lf 116559775957036) (lf 1477224663142154308))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4e00982248013002411240118022089200ac64f0029154632e80148a93168c00a45418cb2005229fc611002914e632580148a6f195400a452d8b860052295c651002914962ee80148a2717e400a44e38c7e0052264c643002908861108014837b06f400a41bf837e005210cc219002906ee0dd80148383070400a40038992000a25ac4c9096912ce2a084b2892f150424b44d38a82134a265c55309c511ce2a98472898b154c26244898aa6122202bc55100ad12fe26584be8987132c26144d98a9213621f3c55707cd123e2ab848e89fb144c27e44dd8a261372281c5390a6d140629c852489b714e426d43918aba0e42245c55d09150f9e29f83e6872314ac1c8448f8a5a0e42161c5030585122e28082c280af122c02b4479891e015a001c47900051e1e0c686be8def0ccc3d440238012008a198c1b906610e4e1288392841f1bdc10744538382114a168c26d05a11cce1dc87328dc701243714123805e048a0e9c1b303a50c36123830c83a306cc0e841ef806207ba0f6c03103d907ae01881ea84bf090c12f409f805a027a0f0c4090f0d012e0dd81e0806700cc025404d80660132055c035015502a601a80a8826b00dc09a4133806e04ca098c03702610c46127831084eb06fc13a41e38376078a1e8c25107a10cf60e0833c83ef06f40fb41f3837a07ca0fac1bd03e91cf606a873c859b093c16646c7806a1b1a3d7c3cf0f5b0ca41ae472b881607c41b444918922015a24ac0030e5612523d5c29d07d60d52239c47300051ea620683f488fb0b7423e844c8f4f05440d247a5888a06923d1c40f014e06123d0c035006e06023cac62f0f291e7e222815303491aa621c87250d521132258c3fb082d0c961e786388537093c1258324852b0a541f6829a895f12c42a984ae8a5f102c0f8829a892314bc24842c985920b2c0d3479d8c6a0c2431941e583760792374c2630dd210623cdc26304f50b1e16382c505251e6613182908f2f0ccc1b44739808e1ce23cac57700d11e4e04d8303052d1e46080815102c91e3e0a880f0860b09a4182828c88df15442378002899f150426745478a8e152429a46e98dd209e2273c299053609c418844b78d6612da10ac4e704291e360cd84328f1711ac2184789823e062a3c3c191030915561cf845885a30bbc168447d88fa15523c2c50d06351bd613181c904fa1bd41a243cb87961aaa198c32f06621aaa3c1c3e304f51e0608f81868eff07243b444a7854e10c2250c5490941121624284a6891b123402b477d83d21dee194835a8e07014c0b444bb8e0612ea3bcc2b70861120624084ba8eef015c274855109151dd60738182894b0ff4131841b0dd209ea241c11f094a04fc24184bc8ee7096418d4771814a061a272c4e5042913be277875e8edf01140a080b70edb12ec29c84a28ed7145c25c476986520d123b3c0a305311d960e4834a8ec70d243b0c3e504f91d7e0e4827e8ebb0fa43adc2b70eb30e042164757808a02da3aac1970ea70aec21847518146064c0c2474f824a060a3a6c0f902811d2e1f881d505420a1a3a4c41d0e8f02c43a2c54d0d5b144c252445387de0cd435684528e87076c1a9473382a605a2011c733022a05241a88353047a008c0f047418146061a39fc403079e0c241ec828d0a6213e62ae84f88e7b01f439dc2cb01911ce608a81488e6f07741434735866607641bb83528e6704540ef83528e630c3c13882928e5f09b414344e183aa0a1a238c47109c20852396c329068d1cae2a984728e5309741ed439387260f440b881a4859b037416683108e4f098c147472587f21062278c54909e11c8e3908069017e069a390c14f03491c7e0ec834e87ab0f3c1ea471d881e061238dc1f105391c6619b835089c7138c10a47178d2a06b4301471588da115a24dc151035111ee24d821508f6139a0bac17500d11c4e09481808e2306b42f846dd87fa106228fc6dd0a3d1c3e20484328e1b04140a4470b82321c261de835088fb11f42a284188e0f044c0be4705857610d228dc51b082e1c0e240854a8e0306ac30146ff83e2102c14c46fd83b20d4a37dc125030d1be622181a68def06ec0de820c8deb146c29c84f28957121425546f38a66145e2ab85168de3040c0be4239820e05f2107c20f041a08e40f246ef85be13ba376c26304f91b5e086817c88ff11fc2a384168953154c25444ef86361b5c27746eb877a1152260c55309811ba635785448dcf024434246478c8e005221ac46708691b962c0866700d114662a485188c5318a42bb80148dc70e140cc811302911b860c8840908611b7e20382a308611b762ae85308db7015c10a848d0aa6138a36cc2fd08ad144628985108daf155c28546d584d60a62369c6bb0a651b461eb84650d9f156c29845238a92148a366c2df062d156e2ae855a8d97110c1fa46c98a92151a363c0db010202a2362c39f0d870f3c1eb46c186120c5a35fc12b030513ee2af854909f5135613582928927135402b847b09251af60e1827c89eb120c27a46bb8aae155235cc197056b0ad421846b7832210ba35ac19b085d1ace2ae851e88ef000c02b84730aa6123223ac00308ee11d2358c5390a351abe2ab84ee8d5b0bb417b82248d57000c10a84750a821392354c5550aae1512353c62b0c6e18c40e482788d4b03a40ac822384460052351c1d9050d) (q (ReplayFast.packedGroup 6 0xa463b780f304cf1f2c312403b8cf2196c2c9803b0d3e0dec33280fd8522147407e87db09ed03f60e4827f04fa1edc16c83e501fa099a148c6ad0ead00ee19f813700760d641c5862503220a42028c05109121232148c4090ef1099e1a280f700050826215835a839b0b7c284850b0d661abc28b827f0faa1fcc3cd8267039900ee34a82df0c8e1a6c01d85f1070e13bc332403b8c4a064434a84230c4a191c34d82910cca0dec34f82df08120f2c3ea84f10a1a13dc24280b101360c6c05b84f30d6213b435983ff04a600ec1948473038608240f3878106bd11ce1948349068a04e41e9835c87970ca433c865b0b2609841ef826504ce098c348875f0a4e14740e68349068a03f407b83ad07421aaa0e6c329039e07341e581eb09a211cc07b87f487970d7c1ad812107951d7e356851101621e4c18b46478d2a0e041c186650bba17c2215c49303d5108e312869505be1d7c2f888510856108c18d82590cca0e0434d864709ee1214429c7e10161214628a850b090a1abc3ab86470cca0e0434d475f8d2a0b7c1c383830cca13bc34d46478f361d7c32341e3850e00a40f14839807a02da1d4c3a9107111de04e8476909f1284286484d835a06bc2fa85bf02fa041c40d484b8f96041c32c484988020c24232442d880e0a9c21646b788121ada423c381056e1f4a422c6cf07b1210e08c811b021620fa420c11b0a251f4620387d0907f16ec043851290771744049883a907b16f4049853e8fa710243e947b9814a09cc37f42038486091440987b904051d863b0834490771744043853690730cac3f446598126196241bc11906a912b6195834488df11bc2564835827a20ce08f81829063145c35781cf01fa1d8a1d8c5cd010e024c00a42e385c60ec4226482f836e06cc13c401f803e074a40ec32d103920b6199837706a120ae3ec880b0db520a63f5844107761ff2413c27107e91c6e205871a8e9b00f43a644ad895a03fa3f3c7e701691ffe19b81c081cb0504072813e8fcf1f9c09f47f58fea1ffc1d684ca80070eb41d08343042a000c133827c904b0f6c3bbc77704bd208e33d8013001200442a848218d921c922b3c6670acd207e1fe8726903b03dc1a3481b810e024c31447c387b61f0c12e848c803704f400d813e9033021c0498548902f0b5418b48158626104c2364813848609241ec4811845608a413f480f837e07041fa480d8486091c18c401f807a007c0a0423184f608c413e430d900e0c32405c1b7036609f2404c3bd08b1201e13282c104f52016189846c8917099416a83070915200e1318267092b125404f44cd80ae1234266847304ce09ec13e823103a52006124824708c91f0e1ed83d704ae1f0a3ffc7f50696073426547fd8bc61ff2253c407094d13961d684e48ffb002400980110a491f1616f82590f891fee3eb83d889df096427747bd856e1ef232ec117020e19723fcc0e7004e19723fbc3cf07fe11923fac3a106560d1a3f9c26505aa09ea3f8c3cd07420f5a3f7c1d706ee0d3a368c3cf0da11fb6200868e80b7018c02d81788fd710fc1da84588acf00242b347e7823e026c0c54611801218423ecc02d005602ca294c7d90531137e1c083750c5618e424fc3cf0fb911c623884e885230b7c3ab849f0d5e1d7a0e5c3cf03d2100c13184df09fe14a41018201051a0a441ad825503960c2c04e8330869b12fc24287e6823b18342048191085e060c321845b0f960d34073802702391fa607d83468fcf04fc08f8187013602ca3f2c07b01551f8e30b80130012004429f47e1813606123efc0e702651f7612c83d90a7a1f6e24287568fb3029c18882928f8b1f141ec47d78a2214ea3eac2df04f51f4e0c884328fa30e0415484328f9f026c05847cd81e61f2e0c8817c86d304640be417386d20dbc0b983d089f7119427d828c8f931dd408e47c78a2e14cc36147c58a76144418d47c3879a132a3e0c0f302f91efe15487bd86f610ca3ddc47909a607b23dcc4d90a691d6615487588f6f07243b1463f801218fa328c37b06d517e600485f88c9719dc328864a8f6b0c1c36d47b3807e02da3d8c0450281193e004864e8f53099c13d47878126021c2a046438c5e190a3c2c3af0ec9197604385508c8719443214659810e154a32ac2570db5194622b845b087e11041e080088c9f004400985128c9b01143b2876b0281177616f85dd0ead192e22b845b087e11041e085f88c8f1a4415486648c87115c22d843f08820f0431fc013002218a2308c013002214b22b3c0130acd17e600980110a81177612c84a10f0907be122849303dd170e2c685be8b470d4c1a8823d009516360d585f48b171934335858708ed16261d186da8b0b103c06480a701ba0a5a2c0c181030a0fa420681a502a204ca2bdc1510f4a004a2bcc295052e102c0fa456f817e068a1b6c36d07d60dc22b4c0c70441159e00885528abb053c0a884c900d1155e2068786802b162400a45518b2a15422a4c5670a9115062c885408a7f15cc29f45538b02191a29cc5850a7114de2c685368a5b15a4296452b8b1614aa292c56d0a49144e2b7851289c715ec27142d188820b42112c57d044906f601c81bc83ef09340fb41f3849a07ca0fac24d03e913262be84c883df09140f741ed848a07b20f5c24503d507be0da81ee83db06d40f641eb836a07aa112c5790449) (ReplayFast.packedGroup 6 0x176c09e80f30f9618320fac57706d60db419981e70c6e07bc31581f303fe0a8c0e4863083df0aa415986330c6210040f5c26305190716095860c831307340218425023a13bc3ce82ab05520a8c2cf862b0c6206240e181c90c6e071431c8333069e12242278826838b071431686270aea047431a81eb03ea09641ff83d90a621ab435981fb06b60cbc3da41898c5a189c2ba811d0c6a010c3ce82a90c560a8c31882ab0b3e13bc0f581f504b20c1c0f7864307fe09642ba86270c5a143c18d848d05b6132c197860d03120d74359853107b10626251811f0f9e0622102c6b309ad07be31686270aea07d412c830903de07fc26c853507b107d612c8309079e0f340f787b505b6071418d849d03fd07ae12c80410d5a118c1ec4043823a13bc31a85750c4e18b4219860d008618ac1c0837b0c6e18e419483cf07fe07d41848307040a09742ee83d903d61de426983a109c908161ff83cf065211e410484d30d6607ac29885dd0fe20c920fac11d09de10cc021862b06f618e41ff83cf070218dc194860d0c6a15d4313862d03ea0814192843b07421b42102c3ff087a11942b0850110660d720fac11d0c6a07d42ba86270c5a0f64422853308ca145c21d843d0caa1ac20fac25d0dbd010e306811d09de10cc31a825903ea18e41ba837d0c6e176c1c1832d00860c6428a850d0a1e12fc26c8503028208141a183da865b047431a84ef086607d431c83750c6e0df42ed860d07060964196850b06310cb62ba862d08f2047431a84ef086607d431c83750c6e0df42ed860d07061d4c22f83cd04b2189c28b83d507b60eb436d832d0632142428a84f9097e1f341a487b1028204f42cf81fb023e0c140c480a30c650cb6259832d0682048c09e86f309790f5608e863509de10cc0fa863906ea18dc1be85db0c1a0e0c12c853a870715d4313862d08ba118c26f85310a7a14cc29a84bf0a2e13641c180430f9a05021c1c259091a1a9c260832b07520e841c8814d903a05320fac1f90c1a047427784330c6a18bc2bb85750c4e18b41ac83cf07fe07d43b283030f3a107c14a86310146029c2cf8183093e047c2ed8383025218dc03483d50652072403587b506ba0e84290851709591d961e7875384b2137c29dc53b0de7144418c46df8ff60c6235ac26b050d0f5612c8329075a071c1ea86f306891aae21e86da8d4f0c243da81ef038e07fa32ac3ad0db5191e04685be8c87140c1ec44f386720fd2192c25d0ca9073627784f30c5607342ed819b085e18e408e863504b21ad41c18637064a0f64299853b0a2e144418c879d0dbe18c43e2877f0b7e0e7c3234325839a176c0cd8325085f10141be842e8bbb1d4c1ec44f3839a176c1c384ef085e065430644ef8812183226fc25907b110ae1d783d6839b073430643158c8617d215ac6af04f5073620481cd0b3e065c15a863108620aac3198263023a18d415e862b04b210bc277839f08560f6422d831505a6142c1e786af0c720dd4353442b823a18d429d8511062b116c169830906290736277839f0812047431a81cd0a7a14ec242851108b6115416983f10eae0c5c315879d05521d7a0e6c11d0c6a13bc1cf84090aea189c316842b08b61154323863105a60fc42df85dd0c561adc26f837b0c6e18e41e783ff039a0ca41ec831704ba1e7418482a904121d7c29344ef8d6e102408e863509e617d43b2859f032e10c415a82bd055618c4315863309b609642df83db0c8614cc35582d309dd1d9608e86350eca18ac1c0837b0c6e18e419486c30ef314cc28b87cd068d1d9612c804507b61ab629e8485016d13ce35684f30c551ab61c0837b0c6e18e419487c70fd113ce08e863504b20f6c29e8533090a12fc28b87650c6e0dd4356863904b210240cb8431056a0aac318863304c613ca3b2c40901f61d9431887b10d72167a3a9c51f06b51cfe1ad85270a4613f42af828d0deb0f8c42446b18f820d1a323c62f08b6115417882ff0c8d1aae355845708b6110424446ab8c5e0bc417f84890c7e10fc22a44ef8d5e1cfa08ec11d08ce1adc306411d8d560e7c233862f09a2129c31987530c6213bc31b811d0c721bd431582b708620fa43bc8456823b119c277837b06fa1ac408e46f586521bd23a9c6ab08ce0abc3a9477985ee0be4176863f0772170a3a9c2f508ae18bc1f88441087e0a1c11e863e8d57119c35546b18c56119c25386330c6e0b4c39f84f7090a1ac414886388e7f098c13b86a68d6310141bd837d086218ac2ed82bb0d5b1d5c2cf46ab8c5e115422d8441087e0bdc31f4647887e18fa26dc2df04b2136a28ec1e909f510ae22a845b087e10aa250c04504b202dc25184a10a0614341ec8463063110b6233842c885718bc177842a89e707a439f44f1833a1d4a277c62f09de110421f84890c7e0bdc22d44ef88ae1154176848889db0bd4233845689b70c6c3eb83da89a30644306449d89b6143a244c62f076a0eec31f447386660dba215c2fb0c7d108e1c3878c883f101c15184d48807066c36b43cb82de0f2a1e9c0c1034d0f2e076815886bf066c253429183920ca420181e90dea1bb427684f30d66136c1ad83d303fd00ee01d85f103561894305810d0f9500ee01d841f084e0a44332837b07021a7c34d83290c4a0d7c3e781e086bf0ffc1e7849d0d660d744198624807700ec34d83810cca))) (q (ReplayFast.packedGroup 6 0x87410f8217035e05f424480870add1d9e10e821f042e17f40d5808d09111d8e032873d034d126e126824f053e126a3a9c29d0cd11cb6049855c8ca3093412883ef07d20dca2bdc0450cbd15be0838117099113d628b877e8937103c26a423b831a1b5a108c24d04a210143cb41e5830e01ec26441758112025c26440d981b2030404984c882c70bfc17880128213119c17c845680e70ebc361405383361bc2003c135020219442ec810702c605f40ce815100a6059409a833b020213d40ba87670eda01cc078811f0476001c24d8109012a07941cf86510c3216743b186130f4e08440eb861c82eb1d4c09a4163826a19440808107011a067c0be4135893605440298109012a058c27a8227026a15bc0ba87a707de10dc08381690f961db4078839f00d6047c2f687790ee21cb429886b30af612c434c83ff0f591de62a785450a9612fc35d8503027e11341eb802b079e1a0c32982d7065917b62f685ef079e1c942a3c54707ad1dc61eb872d879e15ee392869c82db1f1c3964135826a054402981a3017e05d42ec4135826e0544029810702ca04d407883ef034904d60b6813489eb126c2bd44bd89ea12f23b6c16501e205b40bc4763808a072409f84b90d5e145c3b040b3808a04fc3b680b28ea7194424d815100a6042430f4211856e0dec108465182a20cec096810701e1099e202865082c70544029876309361d9c3a987590d42058c133476782a2014c08381688ecb10240cb87408ec7041c0b24753820e126c0a8805302d20e7c3ac83f9082e152c28183d7079e1a7c19d80f1025a1892093c26b07e9014e24d80530af50406093810082eb00343c8817702e9146e28d872c8db3110c36c4109821205a41db87528eb30f041dc80128ea70efc009473f88ee02c2217c19b085d1ce622a823f08ad1c0e17782fb0fc5126e0618447093510ee20e843b0a891bd622187eb08b20eec3f144bb883a12ec3d846f383921d82374c3350df910ee35786bb08751b7e22380c3034d0b861cb87a483af1834221862503ae0b7417086190da702542de41d78c1a110c31281d706120c5c28581af0d5e16f43cd80950c31075e30684430c4a111422387e307de0c4c30d86d30dbe187c0eb846b0c22188c35481ad073e20dc2f946df8c1a111422387e30886189430d86d3044e15c430786df0c460fe420c86a90a9e15341d384850a220c5c18d824700e202da36fc60d0886189422284470fc61b4c21b83e907e20aa40d781ad0b7a17cc04980870ebe14fc2ac8151020e11341cf87028da70b4c16e874b0c311b460d785bc8933124424c809e8d7f039c2a846b9810e1bc4358c0930aa11ab608381170aa1040619d81010f1d1aae27b827c8cb300bc32c4529836e14a2353c3fd0dd119562068654899b202c266465990262092196c24906590c96121832488ef00b423b4247848e1ed227ec3f309f909a621e82688a5300b4401450f881e14a2011c50f004504161bc8104808f0e140234655832a1afa327c40f0ecd122e21e848a8c870ccc3f7463f880a1ef231dc40f0ee10a76207829c8c53025432c4627811a2062308c4070eb117e62fe864e8bbb18bc31f45778cee17e2243c445090d07de01c81f68ac7010c31d456187d20f4c35281a48abf03b4099453b816a1db409d452782a606a2291c3b908a9148617582f30025147e342826b0d1d11ce095840d08e514762aa83d68a1f0e1439c447386f211ca0f9c45b1052115a0a4c3b508a9045601c81f2809b04540268148825304a40c145018886116227ec287005201ec0e043e5879e0f9214ec273014a0a7227dc5cf01261342277c035006e061a273c07b0309139628f83d6808f011c0ed820a89bf04ac0c340ab810202aa26cc3ff079e0eac1eb853103061acc08f87ac89af0eac16e83d70da6113215ac2df056910d615b843489a7070c37644d18a56021c2e744ad85a6115a0f2c23d03c9127641984010fc2127224fc287011206ea15ac2b5062d127618483cf0f5a149c29184fd0abe1bd414740ab81b602aa0a3c12d030d04560a38073029104161998115020a06f41b744938d5e145c3b144898b8e18421f2c1e908020c2439f83e107ca13ea0f1c26b053e0bd40f1437f8cee0ed41dd85f886e3102c1bf81f106e1121e22184471045117e085817c889f00440048225101d10ee3c1844c884b04f425d841a883f01c41ed43d580e20c621d0c17d0206206a1c1c4050f7d010e021860c869f0b7418b42a384d60a8c2038188815f00fc05741ff880e07fa1a4c4090d7109a6134830b08020f3c28e4341870e0acc219432d879a1b6a15ac2b50a1507fe1548387086507ee1ff83cf0ef507b620083cf0ef9010e02181ed0c7907be08b862883db064442641cd881a04b40c541c584b20c620c4c2990526037c03d80a880871344021411d8f46139a027c057090e013a021c1cd0086109408e84ef0c6a06242ba86270c5a071412c825d04ae18ac15482b30c6618c413181ef0a120c5c16a81fb0802124c36d81ed08760f3427d41fb880215d4313862d079e07ec2b1856109fa1404393860d01361b6c197878106b907ee1e7884908761b6a0f7c2590c560aa4319825704ba15d4313862d09f2156c0f7849303da0f3c42481f588761aaa0e2c3190a12145428684f9097e136436f83c9079e18e40fa811f038a) (q (ReplayFast.packedGroup 6 0x148e0f485c48a43110c38a405d888606940ab805d0e29143e11881f489fb062c07681a48267062c0d2816f0265022e348808b0d0d13ce29681af0aa1136e0c784ef0993110c042808f101d091612287ba897b00b401887990b05051e2068146895b02140478540894f110c22a449d825610340c1449b80d601a2097c40d025e062a240c1910f150f0e37883c302f90b1619d82c488e3100433e44538802172a227c089012e203a21dc4010a7110de014835286930024009834887fb00a41aa43d1876e0d521e1c0270a810ece1ff869e86cb1004348410f821e1c221a4c0110a910c8e0048011002614aa190c2f30aed0b16096836e824b049438642bd87fe1882157c4010c35068617b81a0854f1d941b2864e8537120409f4299880216b214ac3ff08021a32149c3ff0b65085e175821684a30bc417f8576849f0ed41aa41df85f6077a126c27307e9085e179829f042e002400881bd09a9092e0048011002614e20efc0110012004c00a41dd83be0774120c2250022004c0dd421f825a060a01cc03500720a620bcc67f05f217220b1c26b02f1017602e8162800f0174003413580ba04d210ec05d0eb1085e02e8520823b017408e400980ba0022008c05d0021004e02e80128423017422941a380ba1c8a034c05d00d1068602e82c9089d008e1bc8022831311b4256410580520a1a026c2ef05f615da011c333020a008c0264187877611620b8c17107a105fe21f84f282eb07c40c440cb819607c40ba417985421a8a0bac6d502fe0dba0b9c3dd075e1fa20b4c64b05ee0bb42bb843f0a4505963b587b082c3110c404415d8d421a541538690828b1a142e982fd0d41036618b822b0631034e17e82ef05f61222065c33b07e607c415086ff09aa143c01a82c509f903060ca870e80cf0aec233843080bb030430b805d0cf6019c10f8217031a1b5c317848708b205f408983c4818318bc02e8217090e1d8a054c40f0ea102063e7829480cb047c04d818080bb020410f821708920f0c0d681af0c5e17f42e38067021a15f4032805d010e024c2ae81a301a605a2040c62f00ce15f4032805d035a06bc2fe85c702261b5c04380930aba13240d1833701a603c40a2816480cf178c02e813700ce05e406080a90102087410f8217035e06b424485dd0bfa02342b785a901b205740b340c181520304040821d043e085c0d781ad091217742fe80d9035102a604080a90cee032c20b85450d5e0934127817300f6022403f81610cce0e7c1d583b30f3619bc2fe827f0cd204640e187aa82e702042258161843a087c10b8089010e199c0b0848881970934127861707fa1d4a060c08102ea02340608065043a01f4065415d815219dc04087250a96140c2a784bf07d20fbc224824d043e085c1cf83c307ae0f3c339865102e6047c1bb857b027d030605486770b5202040ae83ef086e0684392854f097e061c0608211012a199c04980d3099203c408f813f008a00fc120839f076605a42fe4241810202a433b87250a8a1aec171854b0a060fe432082410d5211f41eb83db05ae097c1e68470842302a433b80810e4a152c281854f097e03cc2b785fd076604f41eb811f079e19443394187810205d610b821d043e06bc2444161815219dc04082e7087505760d28081043a087c10b81af09120f4c040821d00ca032406c81ad0bf903662be806500ba1cb2068c39f02b9022e1848726810319ec0548677043a087c10b86170bba110c0d381a5083a152c28180810bfa1d8c0d5848901a2022a040c0a90cee061c10f821d042e177404080ad083a152c2818443034e036433381a50afa0934032805d049e0584334829d0e5a03220b0c0a90cee10742a286af02c20b4c3cd4161815219dc20e85450a2e153c242821f043a085c2ee84430c82090422c8809073e19bc418881d0f661cfa06cc443034e0bd424d845901560e7c1eb83cf0ce607340ba408b8886019c10f8459073e0f5c1e78673081a022c0ac816101b1022e126825101de03b41b94081843e087410b85dd026e16a422181a5034e087403380650ece022c0648081031e1602045c4430afa019402e83d3011615720c3c0a9043a087c10b846d0bba110c3b840e187c61fda06bc81d024502a606b813700ce02a4108861703221f2c22f811b01c102a605480d7026e185c0c887cb004e1f22054c0a9049a087410f824f042e061c33d84670cda185c3e5856f01120a7404386670cd212240f2c26306120ad20c3c61703221db2070c13303c9035e20486168153185c0c880a90cda129c06b40a98152035e06b80e10b5210240c886b7026e019c03287cb055e1f9432f8187038b0dec3ef40e1881206442188217043a087c24484f106920af433686670602197c26d839f035e116c33d40d781ae1b8430b40d78c2e023435b819101ae19b424e85a903220abc32f40a9880e02a415482ab0cbe16a402287dd08c6185c0e281910ef102a6203824d049e10c41498191033a02a206bc0d70322185a06bc24b049e0a6c07085a9055e197c15b80d706410abe0be80f30edd0a6e25386690496093c14d8323056e0abc15d865f0cce16a4169817d01e61ec425e879a893b1024154837b0cd219cc24e83810cdd1de61a68514826303b409840a9849a019412780a88ee301940d3873d08ad08461ba821081530a5413980a88edb) (ReplayFast.packedGroup 6 0xc2430d8259064a11ac30986110c3d0b6e36b86f1107d0a5e2e78605000e1342147c019011602e42db8235835e165c0d6859b05aa010a09dc1af0b2e06b416d884c815f09cc0528296811702e400c80af0276056c12781ad0b2a1a84312863d0e4a06342a1854f09f2121411a869101160c2404d828f030a1c4c0be80270ac108d60c6840f10a504ee18386d5046a04ec304823b0c4508d630582350c7a0b7c2ea8007010e1ac2183c5b70603166c2cf81af05aa165a127c1ad0b6d02be05c8019060202bc38881ad0daa196c33c86a10e4a153c2a6854b097e144428183070f8619ec0a083a5007e1b6a057c6d5015e17c42f785e105ba093a057c0af05be06bc11ac6d5046a1a82057c6d5015e04ec1d1c6090ac60dae2e98361800e1e1a192c2dd08720eac22684d70ab2118c288834e82770b7421c841908fa15142a686af0a2220bc183813b0635068e0c5840d081e1a3209dc3a3064902be36a86790b2a1a8430585d50c4a18f4392854f090a12fc0d884c7092201ac01f80af034604ec04d83e90f110c062db82ff8b3e06bc0d6859705b7166c16ac0070c4d006600c805d059f1874068c04308861be406881a4830f0bfc0c3405d80321b4402e870104a31a4c392854f0c6a110c24285450d5e161c335871505a61ea43cd82510bd208ec30e425181621ecc24c405d803218d42e6805d076108fe0c686f1076107962e680ed800e0ec200cc01903ca010c0d5806c81a301f4068406d8886069437c807d00da034441e850108ae16f407480ed01de0e7c1c980c302fa1bd421084270c3e0dac0b6862083cb006405c804308861be40d282cd01b6033403e80d1013217cc3638117004a100c0a9817d02d7016c2f9804308860c5422c842108520f043f182cf03c9016e164873d0602016c11f816a83cb079414b861a81b7110c0d286f900fa03442f987a71079034620481910f9613bc01380e9101d01b606a873d0b7a036c0f0404f8b72175c00380870126149200cc6d10daa09442d482df0032158c1b085d2803310642a784c3090a0b4c0ad80190f6602dc03680d10c1a0ea42e1401988321534288880d0a8a145c357854f0986121416a82db05be0b4c0ad8479099e125c05b882b0032034430685c3009e0ea62ed83a1831a0e82027c0b1016e20341d48757007a074a00cc019009d034622181a508b2052c06845a984a21b442d486e30ac50d8622183608dc7110c0d583610ba516a636a823484a30944169846d062b115c221831484a31b4436a82350ac618243cf84430df21c5416582510b5108d620c854f0a8a153424286af0a221ea44068317046a0c6a36ac58f0fb21d1420c42618312093e392854f0a9a14442a286af090a0c5c18d87a9046b0c2412e8479092e093a037c07b03c101460be84090eea189a00bc5650b4e09fc13d826104c616b420786cb01de189c2a48597002e033c0d5831b046a01bc02846d181721b442ce8409032207840c1817d00f6039c01385488da302e423686cd8b3e110c37c845508ae1ce416582e106911a26221845683a71334000809f06121bb406c81d28cfb115c39c867c81830e1c060467d85920c0233dc2db04ae0c6a33bc44306ae030c1a4448f83ea1b6c196832b091d0d5e17f835187821162127c09f0161076e294827a82ef0e041ab835103b61ffa0b3c335049d01561dc81530e66059c0bb80548abb15742e5467383fe186a337c625011a1b42336c08d0ba519a62ea81ad0b75199e0d585128cbf16f40be80870206044429f464188da06ac2e686d90c6902e604880b88c2f0cec3654431879e10c205cc61701721902264c443099205f42fec0e9034902e605c85fd033a183422181a502fa0214047865181d214fa2e3c5c70b75193e13880c88c83185c05c80cd035e1894320860c8c930214047853e8c83110c38a82c90b5118be085811b0a81185e05c808d0b79077e17781de8bfb06bc31245e3810a171e04782390a5916a6180846d0e71160e21c82e3065915ee1dc80110012138a25bc3b90be50f9630d862107ca184a107c11b02161492092c085041a083c0c986e3024a076c01b81ba88631acc2ad835d07c21fda1b0c46d05cf115c22a82e104a1012e004804a832f12dc1b040b985ce10240cb80b9086211ac04882e70352010a26dc8430f9506a6204819709b6110c2c1800f0f9603ac07481a88abb17441f285c4894b06bc2e6411d831e1034051811d028e021404781bc83530fd40d48275859e09d2173c55d0c6a1574349818f011a02442e6867f0af6129416982e70a421a522bdc5830d111576048855c8adf111c1fa455d831e160c2ae868f0d0a0c24131808d056a174a2aec18f0af6063c2c18085011e023420b854309f21574184856f0e4d160e20780a30309034e06985c8860f0c1c40b4205840a08022bec309069d157e08181110aa50a3e2a685110d9a0d3c2ea40e181c20a3a05cc0b9031e02342e68085011e005411c87008173157c204818f017206122afc55f031e15ee0468085011e02442a985c9047206ac2ff455f811a15ec2e981e50abd15ee20c854309f2157c184881f0adf026c1318309011a063c0be8085011e0ad429680e70301157e046818f010a023c05c871d0abb172c29c81ab0472180227ec16f0abd0f561ea8140836f06d40db864906120a32099c4fd0265)))) (q (q (ReplayFast.packedGroup 6 0xb74375821106aa10fc220804a829b006401d8467029a010c221828f08ae115439c85c505da06ac2fd821d0af505360a6803b00320aec13f42dd85ee0f0422d427f88ce09fc30f869708121adc0c8821f05b909fe233827f0086110c147845708aa1ce42de82ed0fc606ac25b42cb8c1a110c37c81a508ae115439c82cb072e1f8a13fc7cb01e609fa16ec409032213bc0c1804306c601fa15dc14d008a006401d846706b20e2c21682bb0d6e187a15dc1c90d6e186c0f681e9040909861768348829b006401d814d04c20a5e2ce846709e20fa408486eb04d3115422b8739076a0bb424481ab0bf1098600c803b08ce0984134840509e10a3e17c868884d30e2c0ce870484c300642cf84670886115422b873902120bb42cb834903560ee42cd414d803200ec23386cd08121d5201dc261029a17c401d8269003109fe0e487b1092612e2134c4050c4a06440f081830c7e026c08f80b381661992130c14d0b6e05340ce808d0baa06ac305808502fa023c147414d829a09820dcc5cf0c0a001c27d41b3836606e41a2414d829a06bc01d8043035a0dac00c8405032207843e581830c7e026c03d8027023e04b411ac0b309c5053611a81ad035e02342dd819d0bc504d624684c10db60cb43f8832b0a6214cc1c88517029900ee01d8135064909860d781ad009e010a09ac135007509460a081db807e01143bb41b590021b3c4094197806200ac0178197027d04d60c881ad035e17cc2de8043026a0d3c2de403b8076189401d81b5035e17440d68607109a04d441d41b5835a17cc0da83690c3d06d61d5815d8f8205b201dc23f00761a7c083c1af00b71f2c41d8107035a181a01dc1b50032010c0ed86790b2602b42048413062609dc12880f90d36211c3328045069a072c0ae86910fa600ec2ea827f0c76117c02d42518812182c14b87cb004e139c04c41db881213640d781ad03b502d60c184830169076e26d85cf0c0a04d427d41b5803206d40ed88470b4a199404681af0b89076e20481db011a023c0428251030504e609c860a84a309442a880e70f9509460d7817d041f039c29641b5803207e410781b4847f02f42f8420f83ca0234047808508be13ca0f2c13b0b6d06d620481b50576076e2db85b309b216c202ec08500b9074e21583af09ea14ca0dac38b0865049622181a480930ae402483850249036e0be808501b506260478085037d05ae0da81b906b504e63e580850d5901fe365817d00fe009c0df411783d20f3c13483d907ae0d6c116825b065e1b6a089c6a1095a110c2fe41038b3e16dc22186f9004e069403e80e90a9103e607d83af02d903d62dc81110a59036e089820e80bb017408681030222144a02ec5d7022e041c2924019802e00642f482770c3a036c0c680f50d2a1f0402e40f5835e08fa076c10b0e31006600c80170c6a187405c85af01b61a4c20c854f0a8a121435780ed0c061c5c07c80f508861c5416987b30f52162a076c0b9002e187431a80db0b5e07940d782510d29006600b827700321a5431a81af0b9a03b438b40db83221f2c20481e10306009c03d80e70029027e267801e811704e405b405b8d62175200bc09f011602e43e080170b3e158c3068575031a036c2ed40178172022c04f80c30f82005c36a805b01aa110c0b5818d0c2a0984311416b88861b542f785e104c10356312818d0be1016e045809f0172030c00b86d502d6036c07986f90886016c30481ab0ba6035438a405b8df201f4221813704ee1c543d383610a82009402d40db8832036c2a68511101905ae36a86790d42036e20c854f090a20e42a685110a8a1abc3ab80b10f6611e424684cf092e13140e980fb01ee06c416f81da802f02e42db859d0b6a1be42218419017601f40d2854f0a8a153425586af0a22062400b40c381e6010c3e0819b032218942ec86f902d61be406680c301aa036c37a82dc82d71b1c03e82cd008609dc2de8099035600942f9873302d50b7607d861e813f0c0404f83a9035a06bc16e83b10bb6063430643b1809e06341b5434f810e20f216ec34f05ba10e42a1854f0a8a15342ad84850d5e14442be87b301621ea440081fe875306441d3c60d074b06b40d7836b8be616f4043800710790c0622480b9049e0c0216ac59705aa167a1a7c419074508ce1b58608813f1f04045c2770032022c04f8233064b0644312423384ee006404f82330be2022c201860b0d720c6e0d585d4852f19740be428f820e1542119c2770032022c04f80b90b6e189420481850306026c13f85d505be02c4427823284ff1fe40be42338c4a10240c1811f030a026c18b83090d2209fc14b866483ff00b424c40bd835a06bc426817d009e009c16d409f84ee0a3c13b808b0826158c00c80bd013e06b41a7830905ba08cc18d85d70c0207fc3b985fa86371b5c0be85e70bb2009c0838407030a02942924233869e0c2411986010be6101c0c281830136047c13f85fb052f011429d427f880e0aa43c5423382fa009c08c8107064a187c295840909cd027e16e84390a121454285855b090a1abc35d8801105e1ea422681ad035e05f401388430fe61e6c058827f052e027c11983a708f502f616e819b0322176418d85090a2a142c24286af0d761ea43d982dd035e10e422686150c1e15c424684a9017a122c17185888637064416e834f0636) (q (ReplayFast.packedGroup 6 0x5bc098404b8666043a024c40d0d39000e02480030b7a02342ce40038152012c00180008153012405486470b3d02a6024804b0002006420b854f0a8a152c25f85170a06027422181a70626165c2cc82f90dbe11641cf82e107b619dc1a4859b044e0eec2d880fb027a05043c280710cb1027604680a880930004024860d0b3a02740d585f2813b110c3d38648805f00ac017813f0ad5012602580010092000e001809c818f0f5c1ec822d04bd000e0c9849d026e036c0be808f0de2000c042852b01e614dc1d7851a813b063404e40498092167c05ec18f035617d411c817d010a07ba024c0cd0096000402480a988861be40c781a5010a1e840be808f01d2088406480630142160435240498886033400c82770df206ac2cd879f0e42012403580a908b20f041a480c7018a0264002806881530bdc1304049882e152c28185450d5e153c25585430ab61b2437c80bb00320c4c2d385a10aca110c03282630f3608c416982d908b20cb402440658922141c032830d08ca02a419682e51022033c11b83da8153099416c82c2813b1124081817c8097000401d85b50ac6012c311406587c6143a025c449031e044c0be4049873e0f5a000c04b008e000401d86a10832151435785430ab61acc27c86790b2604dc00c83130c4a035424e869f079e019402484650616098c20c85450d5e153c24285430d661bb43a480b704620274145801d06620d6a032c49d0d3e165433c85930d22103c3d18129030601a408f806b08621244283830c808f000402585b700761a8400c82770c4a02a434886dd0a86152c3598503008d01261e783e108ba0d7403280e0808f064c24e869f079e02a40fb86910cf2196c2c98137000610ac08b83d90d361994129804700910176403882a809700040d6804b0c1a08ec2fa404b800206b40d7836b026e063405e401f835e0572001c05d02f90006001801f0be2012c01d86a1082e152c28185450d5e153c25f84850d3e19e432d859300320c4c31e8625081a20e43f3803f008a199406b869b06660ddc00085d501ca0e7c416864301da046c24383d30aa1039602286650cf2164c1ed83d703b60f2411582290e561a9c34840018d3619e42c981ab099a1d243058001023207fc269835281af105c2a78485097e1f9c01f848d098a11e425988390a96140c2a285170d5e1fc404581b101f60ebc06b8424811711e43a4809b0316047c09e80f708ea14a43d4823105b21b6a025c01f0be2000c2db803b0d42105c2a784bf0d3e04ec312401f8286012c21c800300320c4c084808b082e153c2a2854b036a121425f86af0d76140c0d6833f0fb220e400f813f0282039407f84af0245007e21c82e3007e01140ed847907b60f64267844b003e20bc13c82650b05042621c808b082e153c2a2854b036a12fc28b86bb0a0610e417181ad035e04d4084415d835a08ca09ac7f1026904ee206818f02fa03cc41a413588720eac35481b3103a0f6c16b8215096a048c09f802b00e204d2045c03b035a06bc1d14003807600641898003011604ec2f885930cf21a840a6c3cf0962152c28183d707b208b42a7848503b602da09dc13b028706bc0d6804f0bb504ee1e78439067e00ec00c8313032e06bc0d681b50746105c2a1854f0a8a152c3598485097e1abc35d850302d60b8c1ec83d703b60944072844b10721ea4237408b8006012c2db8625031e0da4046831b0c15012e1d381ad035e010c0c782d50b35000e025808b0076006418985f10b26196c33c86a10d36105c1e785430a9e15142a586b30ab612fc35788310a061ebc1ec83d7024208b409d843d0006094209dc22d0fee09441a1800304ca0b0413c408b835a06bc084835900760eac04585ec821306e431b408b87560f3c1eb816d0a6214f4359848501161eba025c04b0c4a00ec30f83ab079e0f5c29a847f0c45012e1ac803b0712006402586a10d3616dc20b83cf031e150c2a2854b0d661abc28187af07b2047c12981090d22103c3a0410983f6079c13181ed0cca0ae435e8206809700ec1e7804b0183063c021404b8b6a16c420b83ab0a8d010e0d781ad0276023404285c68077010c01d819b0e0d010e02580190086119c01d80c10c3d012e021804b0032119c01d842f0c4203060cd84090d6e05f40a181828097010c00c846700760d7c01d8019009603040cd8613070e10d2060c03b05220f3c0cd81d30181012e00c803b032a012c084823b0bf60ebc0ae410980760a441e7823b03a61802060c6d70c01012e15b80c0808700ec00c804300961a7c2ab86248097066c09b80bc8087100c0cd81370096010c1c382b70fa602f4312404b8336033435c81ad01260b6a021c043017a1992021c66900861a6c0d6860480870f3c0e981af0c1500ee0258019007604242338043088607cc22a873905da0ed43fe41098096006401d84670086110c08484550e720532084c443094e0b741dc845705da1ff2025c0190076119c025815f0eb61d741c083eb0e16084408485c282bf00ec00c815f015a09dc021846708860a3c22b84550e720bb40a683b90022002404c415f80760064233804b02be1d6c20482970031057e01d80190086119c221845708aa1ce4176814d07720d240ce81a502be05f20a6c3c5072e0692025c0190076053413b84670096010c108c443051e09a2025c3bd0232) (ReplayFast.packedGroup 6 0x1fc04585bd0d8e0be4036845881170634045840f02fa1bc43d080a5004e203a03fc443034a1be4055808300ba16f420882f90dbe1b2c37a8071873603bc19e405d8886069437c818d00ba05f437887a1004e01f411140518886104c2dc82f900a1015e03f80570512000c01783f90832153c24280b101361514357880b016e1f642a585030956150c2ad801906261b2400086f90176022c30a8621079e0f6403880648117063438e407f80ae000c01783f90832153c24280b101360004221801b0bb2103c099405780ae000422181a5000600bc1fc84190a9e1214058809b0a96140c2a286af003206ac036845905a60bdc176879b0496054c300406d888606941cf82e100ba1b0c310405d847606341e5818080af00bc1fc84190a8a1abc00084430826006c2f3879b05a6014622c839f0bd900be02886230036000401d83df08020af415785d906fa066c32f8673085a184c017861c80a3014400d85ef031a017402b85d280bb021c1e1405780a2006c2f7823b017900be12c86ef0fa9006e0008003015a04dc00d802f0826067c02ac60d0df2110c0be81a5004e01f4328402f8002006c01780190c3a01543118003089202b430680c300d901561ef8461056900be00d8003000200bc1ff82bd055e188c216837b06ea09fc309402f803600ec311401b80360fe402883ff0d3a1fb4000800304ee158c221805508da03fc33e40298052059a00dc0190626000c03f8359081a006c2b185750c5a105c2a1854f0a9613e424284bf0a061f9c022803f0062015c27480c708c607ac017401b80fe10341ac801900a2000c000801b05120154017c0030832152c2818813026e153c25f802f0a8a1abc242800108921d5c05887b31016035c04f807903fd0156221840d015a09dc02e8333016a0154365827304e202641bf83fc80bb110c0d286f9081a1a6402e85d305f21b7c22c839f05c20e4c2bb83570c120f2c07d864d0cc607c41b9833b0f0d017634c86750cae163c20680cd01fa198c0f882a50f721cc406480a701ba14ba00dc0010df2110c03f840d06b200641898003015a09dc05581cd0316047c01b808307ea0ccc05984190a86153c2a2854b09f2121425f86af0a0612f409f801b102601f4022803f1016203c02b809309d2031c1e6805d0d16022c2e540b380fe1034000844304ee1be404183f50666000c05680ab0316047c028868f01ee02cc2e94083810609d2059c0510cea195c2c7807f06b21a6405980f281ef1be405581cd0f0d03ce00180f7090a20e407940f78006098c27b84ff0a7a08c413d87f105b2017436d84a3007e0a6a079c485097e02c43d9813d01ee11da059c263000601140e4813f097e1aaa03fc07f0ac615d4081863880ff00640288003026e0004221807f081e04cc04d80b301e61d1c20c40b3800204dc03f840f00a2000c22480b30832153c2a584bf0a0600bc40981030ca6035c34b40b3888604dc2078133014a029c37c869d0d3203e430487a70f3e0cf42a086cb0126193a03fc1370002110c0d284fd0df200640288003015a02ac03f80b3067e03cc20c85430a9e15142a584f9090a12fc3578503097a204c08181a304c6027e3d9827d0462027c23c4103800610642a5850310260064189814c81e70004072c443016a174c072845905ee0bb40d585770f3e1822072c3bd017b06ac30440b588860be436f81870fd615da059c07f026e000422181a509fa000c05686f9015607dc028838901661a7433881a30d2e10642a1854f0a8a152c27c84850d5e140c3f8805d84c61ecc118805d00620a32059c00100320c4c0288003079e065c05984190a96140c409814c8167110c37c86990cc603e430487a702d201f42a080290042082c18f820c80ff04dc0008443034a13f400180ad0df202ac0c583eb00a209dc0fc838d00fe02d407984bb0b1e02cc34e40b5886e168a059c003008a080c34787db039501fe001805100fe1a7420c87db0a9d01fe0018045040600641898051079e065c0a6868f0d3207b40f481c904090146068800180020fe42b18051074a1892028c00107f2158c028800107f2007e00f86a080a3064403f80510aae08fa03fc0510322000c000840100fe0e0c1fb81850306026c052811f025a02cc04982348167000c00080510322100403f838307ee061404d8183023e02cc2e28045016902ce0d780b280ff06443488103035e114c04387cb004e10ea028c00107fe041c1d940038146014400183f904ee02f4311819d00fe158a05ec0a300a2000c1fc83f7031e13bc072866d099202f2072c00300a2028c1fc810e8147014400183f907fe028c311818f01c9028e028866f00a2067400183ff0145014600183f70b3a0fe42da81910532044c02882928227000c1fc859d0b6a06440f2410f84ee06a42b1407f87ee06a42b984c880a30f7c2b184ef00a205f401382770b2e0264007863b00fe0d9c1b1829d085a0c0c15a85ae81cb028c02186a081470fdc277808d021e0fdc22985d101460aac0a3843303120392087c1af035604e202ac40b0666093431740258e66009402a404b86f2012a065c40d019500ae121802a8213103c0934103881a087a065c2a1019500ae01581da81ff110c17340ed87fe10c202ac21b00a9039615582a6806300c412240af881e02ba070c2f503bd036e20682c48153))) (q (q (ReplayFast.packedGroup 6 0x101c15484228043008402980168043016c00b86550006005c204819506820a5401d87cb00de157a00bc00300420124159840704d600e400b802f0fa218440b1817b08a202240bb402f808201240018021005e02b415181f104d60152017c0490042000c0318051005e0e0a028c04900060acc02883810fa5014600b80490042101c135856308861b2c03881a48043000c02482b3008202b402880210092018c00b800300820b3c30681d70ae6069405480670e060ce41cc826680cf0acc04385010726099a010c049012a01040568003009207dc01082b300a2018c00b82cf00060124020860d03ae01542b985bd07da06ac2f987a7089d008615983810041015603180170006010402a82cf0c1a075c16581a5084201c43654051881206443e587d3030601440e240498092000c03380b3008202b40c887cb0fa20e0c013806f013200043408683109603e42ff4067802e034402dc2af00b5018e00b8003056e119c03186e10091018e15b82f509da0fc421f84410067041414381d50481005e00b800101261a1a00bc0330006005c154806d013e000c00b82a9006601b42038041015a158c031837b03e205d41f983f106de02a40d240638006005c154803300da0af402dc03b0c3100ce0018017035e018c01980950b9e1b4c203819109b20e0c02d40638002019a019c40707021f443088163063a085c0bd86e880430764106820700ea008401940178006005c159806300da01a2043c3f306760292031c041015a000c031801700d3027c312406388121f2c0c8863f030601443ef4017802e018c157803b035a17fc0d7806b0ac5018e00b84090f960644013818301ce018c037855280c700ec200843b035e021c2e5405180c61f940f0404980021862017c37b019500960d785ba802f1a1c1b2803a8007158c06b8017000601a40248443014e03340d58609021a1c54012804c802f012406d800380d2000c14480490b22010405680010d0a147c17a829f014a0a1c00b87eb00a20cdc0ee8109061e0b443638578802f0124001828900d2000428f8685053e0bd414381e3047a116422185628007158c02487ed00d2112422180030d26005c3428715009a05143cf80bc8007012403480e5000601240178685018a01240c686228007012400180db8d26010402485ef0942198a001c56300d2110c02480d705ea1a6433181150d1e11641c7839f01ba188c34e85910006036c22740dd83da0f3c27240d78092015a029c19b026e100c029809502fa0224088866701e9031e0d585c880a30fc421f844100a1012602080690ac6031c224819b01a20122063c0ad018e034437c80d700aa15cc363846708520b34000857904d6186206bc0d10595031e08a844301a20b2c02a81a508ce108421380a9059e0f941b7836d073605c2062c089078501a60348562814f02542e94069803e01a431280690002029c3434015812e022400a40bf888e0772034c0bf00d2027a061c0950b7501a603481ad035e136a05fc563000206b40d7806b0bfd02d60d685fe816700042f24093814e1892034c0930c4a024c03480a7881206440be8089012e1afc0c1409380d2024c04f40a5820a127a04fc1af0da5024e0348409035e06443e580950112060c04b820e8107022404b852c80db1024240406980d201b41ff80010d06155c30c406d80da01a203fc0010d0501b601d8687033606b436b85fe80d3010403480010d0e1a042f280fb0bfe06bc318806b8b92001e003862880d301a41ee80010cc21a1c34085e5075605941a3406980761a1c033c1ad035e17fc2e4884b0c310196175832080af0004342405183ba0a1a020c0010082014434280910b6901460ce81910b39013e10e84588093015431240418092024400080410c310126020859c808702542cb404180020104373804100860004204804f0092019c05c80910d0611c4155811c8093000402180490081013e20483ff0172019c024c0910d0d010602185b501a216da00dc09701121522001c409009100060008003003618341d085be8037000400d85da8007000400d85db0b1a08ec3064001808201440008443005e0fe400184190a8a145c357801900361be40d2804f0aae15cc30a85bd0c1e0dac17c86df07a602fc0ad855508b21bd41c982e10c3e0f2c41e87610de61d240718155039e184c034837100d611dc30d404f888606942dc85d905f2103422c804f05c2056c1e5818b01361d22025c18d081a137a020c003005e0fe420c854f090a02c404d85450d5e202c05b87d900a20004221854b0a0612ac2a1855b00320c4c36486f9034a02ec02b805d0ae61854025861b035617cc0a7806500d60104034861301ba0a94297404b8002000c01783f90832153c24280b10136015c02e8443034a052c2a286af101602dc3ec80510a96140c131879b04620b4c16c8459073e18540d585f30096187c20f848e80af000437c8443034a000c01783f90832153c24280b101361f6402885450a2e1abc00c801b0bb204bc0e6840d00ae06ac2eb879f03421164404839f078217ac3fe876103920c3c138871b0bbd015e2b685e102961abc405844304ee179c04182630f3605fc365823105a60b640ac833308b20f042f5839f0ffa123c062849a80a3000401783f9000610642a585030032006c056827700ae110c20986f900a2) (ReplayFast.packedGroup 6 0xe7c1dc80d1068a070c05a407f8172116203dc3cf04ba095c359855b00f6039c232407b879e096412e825706120384197824680db02f4008404180de0202011c04100da008a03ac5ab017e16b2035c443004e18da02bc06b006b019c01a404581660302012c0250be500d613582a100e900960128035088617d201ac0570bf600042ff800300e200d402280910836153c242859b0eae175a022c3ed031a1d3c0534035800217fc02b85fb000601ec1f58065081e18040f480910b3610742a1854d0d66137403f85d7008a08040e181ed0c0a000c2098089006a03141a9407b800217fc03d80910b3501ee00085ff07ea000c02b85fb083a153c24280a701d61d5c2eb818d02f9015e00183f9000217fc012805700f617d422180a680f700042ff8091004a01fc2eb805701320a8430080030166019420e80c70a86048403d4099818603340018099014a0b4c05c82ef083a1534288831706061b0430085f5015e161437c409987da0fc40534057800217fc01280c301ae09ac207858d0886026436581a5066e015a06bc0e3000217fc048859b00fe175c00185f70c02106c2a7848510721ecc07280b0818f175c001859b0bee10742a784850f6620e40728748818b042c420404b866e012a03fc18d0de2031a012c60b004a000404a85fe80eb01d403f84d501be0312063c089012e144a05ac2ef0e5d02b602c839c810702b4048801e80f70c24076406384de018a021c0430b550176402845680ab022404b805480b708e404140518122165a025c3850df9011e0ab87a4807f016c2ff804b00a2016c2ff803f004e1ce40234051807e014434380270291014602d80b4809706b434340478ace031c1788456807f000c30c868100b617fc1d7857f0c8a012c2f280470a1a14d41ed83d7003a06b40d5872904ae118c2e4805d007e0c5a025c05b0d0217fc1d7818d0e4a152c28183d7079e05f4025807b0abd007639280470a9e151429a84bf0a2e0ebc07d814106960f6c20f801d03fa014202dc05b0c6101ae0338075058d016e035868700b61104164845680d706bc03540bb80e2105c001405b8d0e110c34384550e720ee42b3403f8582084c15f868705a6000c06680710afe18c405d8681003e00fc07d8505082e0ba42a785450a9a12fc28b851107aa1d343d880dd099e14040e8805a807f000c038857f0d0203ec20b854f097e050406b803f003d02ee22187eb030e159a00ac01501760342060c26d01821a8a026c005009900e601c86da81cf00e40fa40e5807211da070c0390411037601c847881b700e426540d78072124204ec0390919010604e806d0c760452013c001004e110c3184027888210fc1f781dd01ae0104013810b01120152020c43f0882009c00880130081035e1aa83bb01a3004400980090081032e03080370e3d00e6001824904860f6441085348043008401c4033816600ca064c0b902f103161898310802b0bb400a40c185d6005205fc29f002902f6179801481770bdc00a40b985ea0052059c2ad002900ce1f8843f088200ca00ac0150002025433f4015894a0052028c22903a2014412f408780fa03c201dc33701010066044803a802b000c31a80870d2a006430184430f4e005200cc4130d2a0fe400c86410cfd00ce0708032815701bc054c06507e9021e000867e800b001404340a5800a0292053c005089d028e002849e814300142b44081800a0702031c005037d01560028218805b00b424a4041800a002c2a482190442088c03880b900aa018a005c0030e4a104c005804105a60202020c0050002154c2a186b3037e070410c81bb0442088c05286290a5a06ac2ee85130d9614840b08041055a14ac29c84e303da019429f4081800a00042a9854d0a22153c2428223037a038418b86c1060614e41418080813f02ec37c400b8aa200042a981af0015015618982b101c20152038c3f90005015e1ac8070809b013402b403b8076015a043c08700ad012e0258056813b11cc02b40998c2e015a049c3590ab9023e37b80568047008c02b408d8202015a045c7b900ad021639a805680ff1bfc02b407d825a015a03ac1f100ad01be19d805680db04ac02b40678816015a032c40d00ad01861bb805680bf0dcc02b40598672015a01bc33300ad00d61ac838c801b046419a83d08017025429640058ae6001401a8037031500162b9805f00b201843ca84090b22103402b83e900c2017c02c80010dca025420e854b0a06017c0068005001614b40d3873b035e1654362845880c700042a9405d865a0f5a02bc05700020224341405780fe015c2e880970a6e06bc34f81ab0c72181c22187a680b70e7c1a54057800202543414055844a004c0048011037606fc1434053888a02fa028c4cf09d501362058126809300042d540178826005a017c07d005d011e28c86c902e6105a020c29f0d6900ee39a810b023606f201cc1a7011602ac02e402f888a149a00fc01f000216ac31886190043063c3d0808d0df2027404286f1011e15a402e80a10191007e05186190d0e030400183f9008e16aa001c0170042029c001801f0042005c23681ab0c12192c02685630772129a001c021002e000c05e401f8ac6005c00f400380060ab400b85630f3e019401787a707e2111c14381d50aed00be2c880a507da0fc4227402180ae005e00180170042)) (q (ReplayFast.packedGroup 6 0x7c002402d81960012013c027000900ae0228004805300dc002402580c2001200ec0850009006e1aa8004802b0764002400b83560092002c00f000a00260d78024800b001400a80090026003c005800f00060fe431585db082a00662a7848501221d5c0214013804a003a004c00f004a005400780090c1a002e221800a801306ac06b4005801e0014004818d0051002600a80050012003c0148199008618340eb8025001706ac01a4009801e002400586f1031a187a004c0250356000c1fc84170a8a145c01980b90166035c03f800b005a0e7c14381c3068a0ca4043860c800b005400183f900121054007803300fe0e7c05c80b3000a020c2a28517004a06ac005802d050e006c0e187690155002600180150106010c00783f908261c942a1854f0a9a13e4242851100120a2436081b705a6017422185db001602c43d980e300250026041800f0032110c21f844100120bec3a586328033020c001800f08260074015863300ba0bec177801901a206ac02c80110152006a015c2a100ae013200ec083001e007402180030e4a153c24287d90a96140c2a184f907f206dc06f401d80061c942a682a1004a06ac13580430006104c00d840f0ebe0b4c4028314800b00140018413100a01ac03a8636800b02ec2a58503001e02cc05c803300fe0e7c1eb83cf000a187c054800b004a06ac0164015807e199400183f90056105c2a585030a9a150c2f8869b001e00c413b8003003a18f40598039012e069c06680c50aa20054050806c807302cc1f88487017a138201ac0cd001500c6288865b0b2600d4184831901b2000c27c83f901be09743f88031060a00e201ac63d0c4a000c332865b0b261a44150826b081e025c06f808b006a01042b7403f800600ac2f883f9082e153c24280830eae16da017c0d70c4900ae09b800f01aa00a6378800a80330bf400c401b802e006a011c3ff00f500860418022803f00dc024401580c6028a007c001000f000c2098007089211a401f40078d0e18c400385e50886008430c40078d0e18c4221800307f2003c34084170a96140c014801d000e0f6c1ec839f07920f3c22c8015018602b2003c6870c62000c0078681003e0fe420b854f0956152c2818029003a001c242802b016d001e1d683db045608bc0038019013e033a014c03f102a000a007c687000618c4209803f100a003c01485010fd60eec2b386df0d0e18c401f800308262014023802e805300543d281570aa6046c014402f81b6031400a400f807e000c20988050d0e18c400780db005e0052007c047001e18a2025c33702161bf2023c1ab003100f605e8736804b025400c401b833e03740054019808e173c00d80250032152c2818072804b005c39285d28037006c01285d48037005c2e98725003616fa016c3f1009d009600085c900a2005c2e987250a9e12142a280010b92011c2e7801906520fec2e0800b0e9202dc07185bd01ae16e43d9803d08720394016807700f20f9a00dc01b088600042e485450a2e150c3598017008e173c00c8329100a00940fd80bf01660262023c047009600042e480a5015e122400585bf088e0332025c04700021724025807100160d542df80530199012e00085c9066e002a023c5bd002e174c392854f090a011c00c80010b9202440058597021602c404d805b0b72063402586fb081e024a02dc0170ba600042e480910b2e002c08583370e4a152c281854f090a00643ab85c503b21b141aa4047808e06b42ea40478032000400b85d3004e03241e787250a96140c28e401b8002129c0408688803300042e4800b00b606b42df80010baa006402380d28033006c02d85bf002e019c2808689100a110c03780010b92005c2e983930b7a01940c6807d00be16e408a801d0032173a033c06f00021724033826b0d96031a02dc01b00b616e40c685bc810f0234005405b802e006c00085c9026e16fc04b817b01220224005819f0082029c043401b80021724070805a8017024404480970016006a070c5bf00021724048808902fa165c04b800b01d206b409285d481bf0fec1e7807b07b1004e41c80e48013004c00440b580e202741aa404f84da0a04027401187e2025c066806280130044004800b0a91020605a80d2804b02040124007800e009202dc05b0049037611c8024811b0234012402f805e0092027c04f0049036e0b0802481af08ec01240cd8f4e0092063c15b0b8503163cf80248187054c01240c182b60f1a05ac3b9004902be1db8024814f054401240a5877e009204ec3bd0049026629185ca80eb1a2439c845505920b84191407182320092024c11b00c21d0a021c2ff0b6e010c0248003082601c40d5859f0b2e201436c40718b3e009417f85b708861e9c00d8048808701c4021830680e3093c021c0430886167a021c04900e216c403a83bd0086009203ac07f009101c60388049008709dc0d5804280e30124012807f077202e41a880d104da0e7c0388003082a151428b8075013216940598081064e0fd4032859c81330afc0388003082a152c28185650b42027419583db04aa026204ec2bf00e2000c20a854b0a06151428b85650b420d140e387f107b6026606d825b013901d6001804904ee01c419484150a8615142a586b30a2e140c1e7842b004a0204059807503da1692006c00d0049020605c807f06a2) (ReplayFast.packedGroup 3 0x2001c04880130356000c2098043001e002c002801700320054004800d0c7a00ac05980110072208a00bc1af0025002e00981af001e0014017400980120f3c1fd841d0a86153c2a586b3090a140c0b587d900460f62002c00b0112025c00240098012003a005c01700690026004800b006200a4019801b002f00cc013828508b1002600b80690012007400f80198be2199435080190839007e032818d00410076016801d004a00dc00f803100c600f402a83950181001601d8004807b023c0024039807a001201bc04b000900d605a800480670274002403180e20012006c00d000900860108004803f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u16 := (R u32 (R u31 (R u30 Z1609 30) 31) 32)
  have u64 := (R u32 (R u31 (R u30 Z1610 30) 31) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1842 u44 44) u52 52),(R u63 (R u57 Z3011 57) 63),Z4009⟩,⟨(R u65 Z424 65),(R u74 Z2150 74),Z3335,Z4134⟩,⟨Z891,Z2377,Z3733,Z891⟩,⟨(R (R Z1388 u89 89) u95 95),Z2687,Z3922,(R (R Z1388 u89 89) u95 95)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u101 Z1898 101),Z3085,(R Z4045 u27 27)⟩,⟨Z525,Z2251,Z3434,Z4165⟩,⟨Z921,Z2482,Z3786,Z921⟩,⟨Z1493,(R u56 Z2754 56),Z3946,Z1493⟩⟩,⟨⟨Z159,Z1958,(R u121 Z3137 121),Z4082⟩,⟨Z631,(R u37 Z2278 37),Z3519,Z631⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z2548,Z3854,(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2799,Z3966,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u71 Z328 71),Z2064,(R u63 (R u31 Z3230 31) 63),Z4105⟩,⟨Z797,Z2345,Z3661,Z797⟩,⟨Z1112,(R Z2619 u52 52),Z3884,Z1112⟩,⟨Z1760,(R u57 Z2923 57),Z3988,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1866,(R u121 Z3029 121),Z4014⟩,⟨(R u90 (R u74 Z476 74) 90),Z2170,Z3373,Z4140⟩,⟨Z897,(R u63 Z2388 63),Z3758,Z897⟩,⟨(R Z1392 u95 95),(R Z2695 u120 120),Z3926,(R Z1392 u95 95)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u37 Z1906 37),Z3097,(R Z4052 u29 29)⟩,⟨Z540,Z2257,Z3443,Z540⟩,⟨Z948,(R u57 Z2490 57),Z3792,Z948⟩,⟨(R (R Z1498 u89 89) u94 94),Z2760,Z3950,(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨Z187,(R u37 (R u7 Z1974 7) 37),Z3158,Z4087⟩,⟨(R Z647 u69 69),(R u101 Z2310 101),Z3613,(R Z647 u69 69)⟩,⟨Z1020,(R (R Z2565 u52 52) u58 58),Z3861,Z1020⟩,⟨Z1726,Z2806,Z3971,Z1726⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z2076 57),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4117⟩,⟨(R u65 Z843 65),Z2355,Z3689,(R u65 Z843 65)⟩,⟨(R Z1127 u94 94),Z2641,Z3898,(R Z1127 u94 94)⟩,⟨Z1773,(R u121 Z2935 121),Z3992,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1870,(R Z3050 u127 127),(R Z4037 u27 27)⟩,⟨(R u90 (R u74 Z482 74) 90),(R Z2194 u44 44),Z3386,Z4145⟩,⟨(R u90 Z904 90),(R Z2432 u127 127),Z3762,(R u90 Z904 90)⟩,⟨(R u90 Z1424 90),Z2722,Z3934,(R u90 Z1424 90)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1910 37),(R Z3101 u122 122),(R Z4056 u29 29)⟩,⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),Z2262,Z3500,(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z964,(R u57 Z2503 57),Z3826,Z964⟩,⟨(R u30 (R (R Z1525 u26 26) u29 29) 30),(R u56 Z2767 56),Z3954,(R u30 (R (R Z1525 u26 26) u29 29) 30)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 (R u71 Z2000 71) 101),Z3198,Z4092⟩,⟨(R u74 Z679 74),Z2325,Z3644,(R u74 Z679 74)⟩,⟨Z1054,(R Z2589 u122 122),Z3866,Z1054⟩,⟨Z1734,(R (R Z2856 u120 120) u127 127),Z3975,Z1734⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2102 121),Z3318,Z4122⟩,⟨(R Z859 u89 89),Z2365,Z3710,(R Z859 u89 89)⟩,⟨(R u71 Z1171 71),Z2645,(R Z3905 u27 27),(R u71 Z1171 71)⟩,⟨Z1799,(R u121 Z2940 121),Z3997,Z1799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1890 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4041 u27 27)⟩,⟨(R u74 Z488 74),Z2220,Z3427,Z4155⟩,⟨(R u90 Z908 90),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3778,(R u90 Z908 90)⟩,⟨(R u90 Z1434 90),(R u101 Z2742 101),Z3940,(R u90 Z1434 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1932 101),(R u63 (R u57 Z3106 57) 63),(R Z4060 u29 29)⟩,⟨(R u74 Z576 74),Z2267,Z3509,(R u74 Z576 74)⟩,⟨Z973,(R u121 Z2525 121),Z3830,Z973⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2788,Z3960,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z2028 56),(R (R Z3209 u94 94) u122 122),Z4098⟩,⟨(R Z702 u94 94),Z2336,Z3654,(R Z702 u94 94)⟩,⟨(R Z1072 u69 69),Z2594,Z3878,(R Z1072 u69 69)⟩,⟨Z1752,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z3982 u27 27),Z1752⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z2138 u44 44) u58 58),Z3327,Z4128⟩,⟨Z876,Z2371,Z3716,Z876⟩,⟨(R (R Z1233 u96 96) u120 120),Z2677,Z3914,(R (R Z1233 u96 96) u120 120)⟩,⟨Z1818,(R u63 (R u57 Z3000 57) 63),Z4004,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1843 u44 44) u52 52),(R u57 Z3013 57),Z4010⟩,⟨(R u65 Z431 65),(R u74 Z2156 74),Z3337,Z4135⟩,⟨(R u90 Z892 90),Z2382,Z3737,(R u90 Z892 90)⟩,⟨(R (R Z1389 u89 89) u95 95),Z2688,Z3923,(R (R Z1389 u89 89) u95 95)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 Z1899 101),Z3086,(R Z4047 u27 27)⟩,⟨Z529,Z2252,Z3436,Z529⟩,⟨(R (R Z943 u23 23) u27 27),Z2485,Z3787,(R (R Z943 u23 23) u27 27)⟩,⟨(R (R (R Z1494 u89 89) u94 94) u95 95),(R u56 Z2755 56),Z3947,(R (R (R Z1494 u89 89) u94 94) u95 95)⟩⟩,⟨⟨Z160,(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121),Z4084⟩,⟨Z635,Z2299,Z3534,Z635⟩,⟨Z1000,Z2560,Z3858,Z1000⟩,⟨Z1712,(R Z2800 u120 120),Z3967,Z1712⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2067 57),(R u63 (R u31 Z3231 31) 63),Z4111⟩,⟨Z811,Z2346,Z3663,Z811⟩,⟨Z1115,Z2624,Z3885,Z1115⟩,⟨Z1761,(R u57 Z2924 57),Z3989,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1867,(R u121 Z3039 121),Z4015⟩,⟨(R u74 Z477 74),Z2188,Z3382,Z4141⟩,⟨(R u90 Z899 90),(R u63 Z2394 63),Z3759,(R u90 Z899 90)⟩,⟨(R (R Z1393 u89 89) u95 95),(R Z2696 u120 120),Z3928,(R (R Z1393 u89 89) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1907 37),Z3098,(R Z4053 u29 29)⟩,⟨Z541,Z2259,Z3458,Z541⟩,⟨Z952,(R u57 Z2493 57),Z3801,Z952⟩,⟨(R u32 (R u30 Z1514 30) 32),(R u56 Z2764 56),Z3951,(R u32 (R u30 Z1514 30) 32)⟩⟩,⟨⟨Z188,(R u101 (R u71 Z1988 71) 101),(R u30 Z3178 30),Z4088⟩,⟨(R Z651 u69 69),(R u101 Z2311 101),Z3620,(R Z651 u69 69)⟩,⟨Z1023,(R (R Z2567 u52 52) u58 58),Z3862,Z1023⟩,⟨Z1727,(R u56 Z2807 56),Z3972,Z1727⟩⟩,⟨⟨Z334,(R u121 Z2093 121),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4118⟩,⟨(R u65 Z847 65),Z2356,Z3691,(R u65 Z847 65)⟩,⟨(R Z1128 u94 94),Z2642,Z3899,(R Z1128 u94 94)⟩,⟨Z1787,(R u121 Z2936 121),Z3993,Z1787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 Z1875 37),Z3052,(R Z4038 u27 27)⟩,⟨(R u90 (R u74 Z483 74) 90),Z2217,Z3390,Z4150⟩,⟨(R u90 Z905 90),Z2435,Z3763,(R u90 Z905 90)⟩,⟨Z1428,(R u101 Z2729 101),Z3935,Z1428⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 Z1911 37),(R Z3102 u122 122),(R Z4057 u29 29)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2263,Z3501,(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z966,(R u121 Z2516 121),Z3827,Z966⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56),Z3955,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z293,Z2011,(R Z3205 u122 122),Z4093⟩,⟨(R u74 Z683 74),Z2329,Z3645,(R u74 Z683 74)⟩,⟨Z1058,(R Z2591 u122 122),Z3868,Z1058⟩,⟨Z1735,(R u56 Z2862 56),Z3977,Z1735⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z2106 121),Z3319,Z4123⟩,⟨Z864,Z2366,Z3712,Z864⟩,⟨(R u71 Z1174 71),Z2646,(R Z3906 u27 27),(R u71 Z1174 71)⟩,⟨Z1813,(R u121 Z2942 121),(R Z4000 u27 27),Z1813⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1892 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z4042 u27 27)⟩,⟨Z493,Z2221,Z3430,Z4156⟩,⟨(R u90 Z910 90),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3780,(R u90 Z910 90)⟩,⟨(R u90 Z1435 90),(R u101 Z2745 101),Z3941,(R u90 Z1435 90)⟩⟩,⟨⟨Z141,(R u101 Z1934 101),(R u63 (R u57 Z3116 57) 63),(R Z4062 u29 29)⟩,⟨Z599,Z2268,Z3512,Z599⟩,⟨(R (R Z991 u24 24) u28 28),(R u121 Z2529 121),Z3831,(R (R Z991 u24 24) u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2796,Z3961,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z2030 56),(R (R Z3210 u94 94) u122 122),Z4099⟩,⟨(R u71 Z742 71),Z2340,Z3656,(R u71 Z742 71)⟩,⟨Z1076,(R Z2615 u52 52),Z3880,Z1076⟩,⟨Z1754,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R Z3983 u29 29),Z1754⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3328,Z4129⟩,⟨Z877,Z2372,Z3719,Z877⟩,⟨(R u90 (R u74 Z1328 74) 90),Z2681,Z3916,(R u90 (R u74 Z1328 74) 90)⟩,⟨Z1822,(R u57 Z3001 57),Z4005,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1844 u44 44) u52 52),(R u121 Z3027 121),Z4011⟩,⟨(R u90 (R u74 Z469 74) 90),(R u74 Z2161 74),Z3339,Z4137⟩,⟨Z894,Z2383,Z3746,Z894⟩,⟨(R (R Z1390 u89 89) u95 95),Z2689,Z3924,(R (R Z1390 u89 89) u95 95)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u101 (R Z1904 u69 69) 101),Z3095,(R Z4048 u27 27)⟩,⟨Z535,Z2254,Z3437,Z535⟩,⟨Z945,Z2486,Z3789,Z945⟩,⟨(R (R (R Z1495 u89 89) u94 94) u95 95),(R u56 Z2757 56),Z3948,(R (R (R Z1495 u89 89) u94 94) u95 95)⟩⟩,⟨⟨Z161,(R u37 (R u7 Z1971 7) 37),(R u121 Z3149 121),Z4085⟩,⟨Z641,(R u101 Z2304 101),Z3599,Z641⟩,⟨Z1001,(R (R Z2562 u52 52) u58 58),Z3859,Z1001⟩,⟨Z1723,(R Z2802 u120 120),Z3968,Z1723⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z2070 57),(R (R u63 Z3232 63) u64 64),Z4112⟩,⟨(R u1 Z814 1),Z2347,Z3665,(R u1 Z814 1)⟩,⟨(R Z1123 u94 94),Z2630,Z3895,(R Z1123 u94 94)⟩,⟨Z1763,(R u57 Z2926 57),Z3990,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1868,(R u121 Z3040 121),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z2191 u44 44),Z3384,Z4142⟩,⟨(R u90 Z901 90),(R Z2404 u15 15),Z3760,(R u90 Z901 90)⟩,⟨(R u90 Z1422 90),(R Z2698 u120 120),Z3930,(R u90 Z1422 90)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1908 37),(R Z3099 u122 122),(R Z4054 u29 29)⟩,⟨Z546,Z2260,Z3488,Z546⟩,⟨Z958,(R u57 Z2497 57),Z3803,Z958⟩,⟨(R u32 (R u30 Z1515 30) 32),(R u56 Z2765 56),Z3952,(R u32 (R u30 Z1515 30) 32)⟩⟩,⟨⟨Z189,(R u101 (R u71 Z1997 71) 101),(R (R Z3179 u58 58) u64 64),Z4089⟩,⟨Z652,(R u101 Z2317 101),Z3632,Z652⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),Z2580,Z3863,(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨Z1729,(R u63 (R u56 Z2808 56) 63),Z3973,Z1729⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z2096 121),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4119⟩,⟨(R u65 Z849 65),Z2358,Z3707,(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),Z2643,Z3900,(R u71 Z1161 71)⟩,⟨Z1788,(R u121 Z2937 121),Z3994,Z1788⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z4039 u27 27)⟩,⟨(R u90 (R u74 Z485 74) 90),Z2218,Z3424,Z4151⟩,⟨Z906,(R (R Z2456 u44 44) u64 64),Z3764,Z906⟩,⟨Z1429,(R u101 Z2734 101),Z3936,Z1429⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 Z1912 37),(R Z3104 u122 122),(R Z4058 u29 29)⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z2265,Z3506,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z968,(R u121 Z2519 121),Z3828,Z968⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2784,Z3957,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R Z295 u69 69),(R u56 Z2023 56),(R (R Z3206 u94 94) u122 122),Z4094⟩,⟨(R u74 Z685 74),Z2330,Z3651,(R u74 Z685 74)⟩,⟨Z1060,(R Z2592 u122 122),Z3874,Z1060⟩,⟨Z1749,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3978,Z1749⟩⟩,⟨⟨(R u71 Z367 71),Z2112,Z3321,Z4126⟩,⟨Z865,Z2367,Z3713,Z865⟩,⟨Z1209,Z2675,(R Z3907 u29 29),Z1209⟩,⟨Z1814,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4001 u29 29),Z1814⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1895 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4043 u27 27)⟩,⟨Z497,Z2222,Z3432,Z4159⟩,⟨Z913,Z2464,Z3782,Z913⟩,⟨(R u90 Z1436 90),Z2748,(R Z3943 u27 27),(R u90 Z1436 90)⟩⟩,⟨⟨Z155,(R u101 Z1937 101),(R u63 (R u57 Z3117 57) 63),(R Z4063 u29 29)⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),Z2269,Z3514,(R (R (R Z620 u5 5) u15 15) u29 29)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z2537,Z3832,(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2797,(R Z3963 u27 27),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 Z322 71),(R u56 Z2031 56),(R u63 (R u31 Z3227 31) 63),Z4100⟩,⟨(R u71 Z746 71),Z2341,Z3658,(R u71 Z746 71)⟩,⟨(R Z1099 u24 24),(R Z2616 u52 52),Z3881,(R Z1099 u24 24)⟩,⟨Z1755,(R u57 Z2920 57),Z3986,Z1755⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3331,Z4132⟩,⟨Z880,Z2374,Z3722,Z880⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2682,Z3920,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z1831,(R u57 Z3002 57),Z4007,Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1865,(R u121 Z3028 121),Z4012⟩,⟨(R u90 (R u74 Z472 74) 90),(R Z2164 u122 122),Z3372,Z4138⟩,⟨(R u90 Z895 90),(R u63 Z2385 63),Z3754,(R u90 Z895 90)⟩,⟨(R Z1391 u89 89),Z2693,Z3925,(R Z1391 u89 89)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1905,Z3096,(R Z4051 u29 29)⟩,⟨Z538,Z2255,Z3439,Z538⟩,⟨Z947,Z2488,Z3791,Z947⟩,⟨(R (R (R Z1496 u89 89) u94 94) u95 95),Z2758,Z3949,(R (R (R Z1496 u89 89) u94 94) u95 95)⟩⟩,⟨⟨Z183,(R u37 (R u7 Z1973 7) 37),(R u121 Z3150 121),Z4086⟩,⟨Z644,(R u101 Z2307 101),Z3602,Z644⟩,⟨Z1018,(R (R Z2563 u52 52) u58 58),Z3860,Z1018⟩,⟨Z1724,(R Z2803 u120 120),Z3970,Z1724⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z2074 57),Z3302,Z4115⟩,⟨(R u65 Z840 65),Z2348,Z3670,(R u65 Z840 65)⟩,⟨(R Z1124 u94 94),Z2636,Z3896,(R Z1124 u94 94)⟩,⟨Z1765,(R (R u57 Z2929 57) u58 58),Z3991,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1869,(R u121 Z3041 121),(R Z4036 u27 27)⟩,⟨(R u90 (R u74 Z480 74) 90),(R Z2193 u44 44),Z3385,Z4144⟩,⟨Z903,Z2409,Z3761,Z903⟩,⟨(R u90 Z1423 90),(R Z2699 u120 120),Z3933,(R u90 Z1423 90)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1909 37),(R Z3100 u122 122),(R Z4055 u29 29)⟩,⟨(R (R (R Z567 u10 10) u16 16) u28 28),Z2261,Z3489,(R (R (R Z567 u10 10) u16 16) u28 28)⟩,⟨Z961,(R u57 Z2499 57),Z3823,Z961⟩,⟨(R u32 (R u30 Z1516 30) 32),(R u56 Z2766 56),Z3953,(R u32 (R u30 Z1516 30) 32)⟩⟩,⟨⟨(R Z269 u5 5),(R u101 (R u71 Z1999 71) 101),Z3186,Z4090⟩,⟨(R (R Z674 u10 10) u16 16),(R u101 Z2320 101),Z3635,(R (R Z674 u10 10) u16 16)⟩,⟨Z1051,(R Z2588 u122 122),Z3864,Z1051⟩,⟨Z1732,(R u63 (R u56 Z2811 56) 63),Z3974,Z1732⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z2100 121),Z3317,Z4121⟩,⟨(R u65 Z856 65),Z2361,Z3708,(R u65 Z856 65)⟩,⟨(R u71 Z1167 71),Z2644,Z3902,(R u71 Z1167 71)⟩,⟨Z1791,(R u121 Z2939 121),Z3996,Z1791⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1889 101),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z4040 u27 27)⟩,⟨(R u90 (R u74 Z486 74) 90),Z2219,Z3425,Z4153⟩,⟨(R u90 Z907 90),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3776,(R u90 Z907 90)⟩,⟨Z1430,(R u101 Z2736 101),Z3939,Z1430⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z1915 37),Z3105,(R Z4059 u29 29)⟩,⟨(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),Z2266,Z3508,(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z970,(R u121 Z2523 121),Z3829,Z970⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2786,Z3958,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u56 Z2025 56),(R (R Z3207 u94 94) u122 122),Z4097⟩,⟨(R u74 Z691 74),Z2335,Z3652,(R u74 Z691 74)⟩,⟨Z1067,(R Z2593 u122 122),Z3875,Z1067⟩,⟨Z1750,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3980,Z1750⟩⟩,⟨⟨(R u1 Z401 1),Z2117,Z3322,Z4127⟩,⟨Z868,Z2369,Z3715,Z868⟩,⟨Z1220,Z2676,(R Z3908 u29 29),Z1220⟩,⟨Z1817,Z2999,Z4003,Z1817⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1896 101),Z3083,(R Z4044 u27 27)⟩,⟨(R (R Z519 u15 15) u27 27),Z2250,Z3433,Z4160⟩,⟨Z917,Z2478,Z3784,Z917⟩,⟨(R Z1445 u96 96),Z2753,(R Z3944 u29 29),(R Z1445 u96 96)⟩⟩,⟨⟨Z158,(R u101 Z1939 101),(R u121 Z3136 121),Z4080⟩,⟨Z628,Z2276,Z3515,Z628⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z2541,Z3835,(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2798,(R Z3964 u29 29),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u71 Z327 71),Z2033,(R u63 (R u31 Z3229 31) 63),Z4104⟩,⟨(R u71 Z749 71),Z2342,Z3660,(R u71 Z749 71)⟩,⟨Z1109,(R Z2618 u52 52),Z3883,Z1109⟩,⟨Z1758,(R u57 Z2921 57),Z3987,Z1758⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3333,Z4133⟩,⟨(R Z889 u26 26),Z2375,Z3724,(R Z889 u26 26)⟩,⟨Z1375,Z2683,Z3921,Z1375⟩,⟨(R (R Z1839 u44 44) u52 52),(R u63 (R u57 Z3010 57) 63),Z4008,(R (R Z1839 u44 44) u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
