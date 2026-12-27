import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1572871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 909391) (lf 1080995317913600174)) (node (node (lf 1695889) (lf 16107503728) (lf 1695889) (lf 1695889)) (lf 90673421238059478307602444) (lf 136354006204568) (lf 14093884496544365527102)) (node (node (lf 117110136348821) (lf 2031811) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 1008928926708908190) (lf 3457327)) (node (lf 990879889489035404) (lf 106115624206496) (lf 136905372803241) (lf 3514795))) (node (node (node (lf 4630814725) (lf 2031751) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 1008921229322190992) (lf 132507057856721)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 53332555816989) (lf 3326211)) (node (node (lf 86871620378758) (lf 16913129596) (lf 86871620378758) (lf 86871620378758)) (lf 1396149973103820838) (lf 123709890896033) (lf 3391803)) (node (lf 10671579287) (lf 6778560517) (lf 68726792478821) (lf 3441003))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 128104447385737) (lf 121510599237781) (lf 2089209)) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 139103322218715) (lf 3490065)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 12752216218) (lf 55531981545509) (lf 3490121)) (node (lf 10625756950164884619280) (lf 876623) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 6510288981) (lf 14020102025499227553852)) (node (node (lf 46732801122309) (lf 16107700336) (lf 46732801122309) (lf 46732801122309)) (lf 132503030800529) (lf 8265136760400524181660) (lf 3490077)) (node (lf 120409073868947) (lf 4228341791) (lf 1062977070777794724) (lf 3408215)) (node (lf 123708011454609) (lf 5167947789) (lf 8855504637150434525356) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 1695751) (lf 1597573) (lf 1597573)) (lf 10773348923200854310916) (lf 1712209) (lf 62129856946257)) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 6241869851) (lf 140203706269886)) (node (node (lf 7822230220957885309074) (lf 17047249022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363464596172608667668) (lf 70925010329693) (lf 3391797)) (node (lf 4228128799) (lf 106115624206496) (lf 7449976939) (lf 3424613))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 5704933395) (lf 1085498367919587504)) (node (node (lf 14026940553) (lf 13087703092) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 53332555767885) (lf 3514795)) (node (node (lf 31337759301653) (lf 125358553464916) (lf 31337759301653) (lf 31337759301653)) (lf 1396149972701069334) (lf 1013431976714764448) (lf 3244349)) (node (lf 14966579351) (lf 125908377247941) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 1677860873) (lf 138548666662936) (lf 1677860873) (lf 1677860873)) (lf 8560081976655523119240) (lf 120960776315028) (lf 8523849851)) (node (node (lf 29138736029715) (lf 125356808634426) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 139103053766813) (lf 3375385)) (node (node (lf 972865490711117960) (lf 139654083887216) (lf 972865490711117960) (lf 972865490711117960)) (lf 33539064504349) (lf 13134550210374361710628) (lf 3260747)) (node (lf 106113677910169) (lf 1794253) (lf 139104396091621) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 129204361715875) (lf 6510288921) (lf 14020102025498287898684)) (node (node (lf 117108257235091) (lf 1695811) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 9298167940976408625308) (lf 3178785)) (node (lf 51129237069845) (lf 8523341871) (lf 1612349146718289958) (lf 3539287)) (node (lf 2885984291) (lf 14832771277) (lf 1957999) (lf 3244417)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 62127843418129) (lf 111225898279995991999184944)) (node (node (lf 1140957193) (lf 11543371820) (lf 1140957193) (lf 1140957193)) (lf 1062946280693907620) (lf 104576584825608357357961242) (lf 70926889525345)) (node (node (lf 1677910035) (lf 15034081376) (lf 1677910035) (lf 1677910035)) (lf 12148048020) (lf 106389051217826615441096736) (lf 3522869)) (node (lf 4228112407) (lf 811075) (lf 16040960235) (lf 3359079))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 51132995625029) (lf 1085497268139327664)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 53332555702301) (lf 3211529)) (node (node (lf 84628054252200188107210772) (lf 139652204838996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94905178124558541550665770) (lf 827491) (lf 3350935)) (node (lf 53328528793629) (lf 1026937276495052932) (lf 62129722466349) (lf 3457393))) (node (node (node (lf 684626317392527492) (lf 98966515908636) (lf 684626317392527492) (lf 684626317392527492)) (lf 1400875) (lf 5973368855) (lf 8523833451)) (node (node (lf 15944596496389) (lf 139650460008506) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 139103322218701) (lf 3490073)) (node (lf 50031738724379) (lf 68723570860061) (lf 130307766132901) (lf 3457357)) (node (lf 106113677893785) (lf 1794243) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 918828892453707908) (lf 1573032) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064422562) (lf 5973385241) (lf 16980476124)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 417827) (lf 8523620447) (lf 3178789)) (node (lf 121506840682651) (lf 106115691405471) (lf 1908841) (lf 3277151)) (node (lf 11208532131) (lf 15906480325) (lf 7584210991) (lf 10470088732)))) (node (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 62128917192721) (lf 111225898279994892218925104)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 122060556427418) (lf 3227907)) (node (node (lf 2080563219) (lf 16107823216) (lf 2080563219) (lf 2080563219)) (lf 3825524759) (lf 106390194929469984315408416) (lf 3473719)) (node (lf 10805829787) (lf 6778626117) (lf 1941613) (lf 3506535))) (node (node (node (lf 73735) (lf 13087473688) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 1812127763) (lf 138550545711156) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 68725718556701) (lf 3211535)) (node (node (lf 88520954929289) (lf 138553498501216) (lf 88520954929289) (lf 88520954929289)) (lf 94905178124557991190806554) (lf 811043) (lf 3375433)) (node (lf 53328528777233) (lf 1477237858288402440) (lf 68726792233005) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 10469629980) (lf 24740957921293) (lf 24740957921293)) (lf 58827831861283) (lf 188022394601494) (lf 8255135803)) (node (node (lf 46730922074117) (lf 1695936) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 121510330736797) (lf 3244315)) (node (lf 102815008792731) (lf 68723570745373) (lf 129757943210148) (lf 3473749)) (node (lf 123708011454621) (lf 1679437) (lf 130307497500845) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 1695912) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538393350181) (lf 136903762026649) (lf 14093889002893577404510)) (node (node (lf 117108257235077) (lf 15302418532) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 6376087583) (lf 3457325)) (node (lf 720662262378037388) (lf 140200551866543) (lf 7584161893) (lf 3408225)) (node (lf 1351717) (lf 15906480269) (lf 140203907735787) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 1572999) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 1712335) (lf 1144045712696787118)) (node (node (lf 1302663) (lf 2031784) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 136354476007576) (lf 17114718399)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 11363464596172608782356) (lf 1144036915530023070) (lf 3522863)) (node (lf 1302559) (lf 12953567408) (lf 136355549880548) (lf 3539297))) (node (node (node (lf 78582687194285503361908741) (lf 16912449543) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499013) (lf 1080978823360118928) (lf 132507057856689)) (node (node (lf 14026940557) (lf 102266661453876) (lf 14026940557) (lf 14026940557)) (lf 7449468971) (lf 68725718605909) (lf 3449251)) (node (node (lf 86871553228934) (lf 17046683727) (lf 86871553228934) (lf 86871553228934)) (lf 1396149973103820822) (lf 123709622460577) (lf 3440955)) (node (lf 12819095707) (lf 55531042086981) (lf 59930565189677) (lf 3457387))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 128104984289417) (lf 119311307415701) (lf 2081016)) (node (node (lf 84672462880915) (lf 13893058618) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688749) (lf 123709890977949) (lf 3391763)) (node (node (lf 972865490711134356) (lf 139653278580836) (lf 972865490711134356) (lf 972865490711134356)) (lf 104466155389082) (lf 59930162274341) (lf 3539273)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 139104127639781) (lf 3539315))) (node (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (lf 129204227498147) (lf 729173) (lf 14020102025499227422780)) (node (node (lf 83418980732527781374738436) (lf 2031808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607889) (lf 9298167940976811344028) (lf 3522845)) (node (lf 981871590655615122) (lf 8523341883) (lf 7449944103) (lf 3424599)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 9298240007368015970476) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 1105999) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 6510223437) (lf 70926084202577)) (node (node (lf 1695919) (lf 102266124582956) (lf 1695919) (lf 1695919)) (lf 97318390243469) (lf 6376087635) (lf 70927023841393)) (node (node (lf 7822230218758660702340) (lf 14227767375) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482916) (lf 53332690051105) (lf 3424565)) (node (lf 6375612447) (lf 12953452704) (lf 7315742763) (lf 3457381))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 745555) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 12080242740) (lf 11879587985) (lf 11879587985)) (lf 91277957943850287122169894) (lf 68725987057749) (lf 3522821)) (node (node (lf 31338296188951) (lf 131955623329876) (lf 31338296188951) (lf 31338296188951)) (lf 3825639449) (lf 1013431976714698912) (lf 3277117)) (node (lf 14966841503) (lf 125908377182341) (lf 62129722662957) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 139648178307096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044928033423917192) (lf 118761551593620) (lf 8389615723)) (node (node (lf 46730922074131) (lf 131953878499386) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 123709890928845) (lf 3408153)) (node (node (lf 1269787) (lf 16913465468) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 13134568224772871192612) (lf 3293515)) (node (lf 123705863954585) (lf 1925325) (lf 132507057823949) (lf 3219847))) (node (node (node (lf 112711552966797) (lf 11544100908) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 729113) (lf 16980476124)) (node (node (lf 99516339626131) (lf 1597519) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 1826911) (lf 3277089)) (node (lf 85837127663781805736280084) (lf 8523341855) (lf 196819561496614) (lf 3359067)) (node (lf 2886000675) (lf 15906513101) (lf 7584211051) (lf 10200743943)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 7584096337) (lf 111225344864161882050265136)) (node (node (lf 5435957261) (lf 13892943916) (lf 5435957261) (lf 5435957261)) (lf 8707655931444491223180) (lf 14967087323) (lf 1729453183866896480)) (node (node (lf 2080579607) (lf 15301640271) (lf 2080579607) (lf 2080579607)) (lf 12148048020) (lf 106390194929471084095537184) (lf 3359031)) (node (lf 6375596055) (lf 1614019) (lf 15906726059) (lf 3408231))) (node (node (node (lf 13221666949) (lf 102264782405656) (lf 13221666949) (lf 13221666949)) (lf 385063) (lf 51132995510293) (lf 1007715)) (node (node (lf 1204243) (lf 125356405981236) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 68725987057693) (lf 3227913)) (node (node (lf 84628054252196339615170568) (lf 125359358771296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 94905178124558541550665754) (lf 7181475939) (lf 3547567)) (node (lf 53328528793625) (lf 5436383241) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (lf 32438747504683) (lf 6376022039) (lf 8523833435)) (node (node (lf 29139004497941) (lf 1572931) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 123709890863261) (lf 3522841)) (node (lf 32437673615379) (lf 33538661785629) (lf 128108474179749) (lf 3375445)) (node (lf 123705863938201) (lf 1925315) (lf 132507057627309) (lf 3441021))) (node (node (node (lf 647185) (lf 1376323) (lf 647185) (lf 647185)) (lf 1417261) (lf 6510288921) (lf 16980476124)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 417811) (lf 6510338079) (lf 3244331)) (node (lf 121506572230805) (lf 140200686117051) (lf 7584161893) (lf 3318163)) (node (lf 11476967587) (lf 13758931085) (lf 69826572574767) (lf 1376263)))) (node (node (node (node (lf 4630585349) (lf 16107044871) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 1810525) (lf 3252619)) (node (node (lf 188435) (lf 2031695) (lf 188435) (lf 188435)) (lf 4228276247) (lf 123710025212065) (lf 3506487)) (node (lf 10805829783) (lf 5167947781) (lf 62129722712165) (lf 3539303))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 139650057355316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 68725718491165) (lf 3244303)) (node (node (lf 88520954912905) (lf 139653010145376) (lf 88520954912905) (lf 88520954912905)) (lf 105015911211163) (lf 1876069) (lf 3408201)) (node (lf 53328528744465) (lf 12101532535098593280008) (lf 110016382146554406048989228) (lf 3391859))) (node (node (node (lf 24740957888517) (lf 13892812828) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 188022797303830) (lf 2072701)) (node (node (lf 46732801155093) (lf 14228652116) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 139103053717661) (lf 3277083)) (node (lf 102814874558611) (lf 11658900734477227884572) (lf 1062977070777794724) (lf 3490133)) (node (lf 106113677861009) (lf 6241787981) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 1187975) (lf 14228455508) (lf 1187975) (lf 1187975)) (lf 59927477723173) (lf 136904298930329) (lf 14093889002893577404478)) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 8523603999) (lf 3506477)) (node (lf 990879889489084564) (lf 140200551866527) (lf 136905372803301) (lf 3440993)) (node (lf 29140078338083) (lf 8707854109071898083468) (lf 140203907735727) (lf 12080021511))))) (node (node (node (node (node (lf 1204357) (lf 1105987) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 1827023) (lf 1974385)) (node (node (lf 1433735) (lf 16912810108) (lf 1433735) (lf 1433735)) (lf 130304007577771) (lf 1794139) (lf 17114587327)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363446580124630417428) (lf 1843297) (lf 3178801)) (node (lf 2214846491) (lf 12953567392) (lf 131957033566376) (lf 3375461))) (node (node (node (lf 10000343173) (lf 16912539772) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 696403) (lf 132506789224625)) (node (node (lf 10805715081) (lf 12886376500) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 51133398294557) (lf 3457285)) (node (node (lf 1253401) (lf 17047347326) (lf 1253401) (lf 1253401)) (lf 1396146674166186006) (lf 1013431976714764496) (lf 3506491)) (node (lf 14966579355) (lf 55531042021381) (lf 68726792478765) (lf 3309933))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 121510330671253) (lf 16712016089)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 139103053766869) (lf 3424531)) (node (node (lf 972861642219094152) (lf 16644964464) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550750362) (lf 13134568226422340206660) (lf 3195211)) (node (lf 106113677910173) (lf 1695949) (lf 130307900350637) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 16644276252) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 5973385241) (lf 114852675792889672121417788)) (node (node (lf 86321931657363) (lf 16913006716) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 3440927)) (node (lf 981886983952621714) (lf 69823216705583) (lf 7449894951) (lf 3473751)) (node (lf 1335331) (lf 100344827939109294114897932) (lf 9298226494919463764140) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1695879) (lf 1335431) (lf 1335431)) (lf 99517145063587) (lf 7583965261) (lf 70926084202545)) (node (node (lf 927837191354318982) (lf 12886310956) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739076749) (lf 8255168603) (lf 70927023841377)) (node (node (lf 7822230220957885309060) (lf 14228774996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482900) (lf 70925010329681) (lf 3473717)) (node (lf 2080595991) (lf 565315) (lf 7449960491) (lf 3506533))) (node (node (node (lf 11074117765) (lf 11275534360) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 679955) (lf 1085498367919390896)) (node (node (lf 14027071633) (lf 13893009460) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 53332555767837) (lf 3547567)) (node (node (lf 31337759301641) (lf 16644735060) (lf 31337759301641) (lf 31337759301641)) (lf 1531963) (lf 1013431976446263456) (lf 3326269)) (node (lf 1318945) (lf 954875284410613892) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 92919001325701) (lf 11275567132) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 120960574849172) (lf 8389615707)) (node (node (lf 29139004465171) (lf 16644522042) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 139103322218709) (lf 3424537)) (node (node (lf 32437673631771) (lf 17047683198) (lf 32437673631771) (lf 32437673631771)) (lf 33539064438813) (lf 13134568226422339960868) (lf 3342667)) (node (lf 123708011454623) (lf 1794255) (lf 132507057823917) (lf 3375485))) (node (node (node (lf 918820095555379332) (lf 12080971828) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 6510288981) (lf 2072812)) (node (node (lf 117108525670547) (lf 1695939) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 6510338139) (lf 3359011)) (node (lf 85837127663781805736230924) (lf 11732696719070832476190) (lf 196819964198950) (lf 3277149)) (node (lf 6644097059) (lf 14027432077) (lf 69826572574827) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 6510223377) (lf 111225898279995991998988336)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 14832853147) (lf 3162371)) (node (node (lf 2080579607) (lf 15302516836) (lf 2080579607) (lf 2080579607)) (lf 4228325415) (lf 106390194929471084095471648) (lf 3408183)) (node (lf 6375858207) (lf 1613893) (lf 16040943787) (lf 3424615))) (node (node (node (lf 13221798021) (lf 12886147096) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 12544200349672429731908) (lf 1007699)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 68725718556749) (lf 3260685)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94905178124558541550600218) (lf 6778806307) (lf 3195205)) (node (lf 18143888220177) (lf 1477237858288402500) (lf 68726792429613) (lf 3506545))) (node (node (node (lf 1155085) (lf 12886179868) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 188022797303890) (lf 8523833403)) (node (node (lf 46731190542357) (lf 1597632) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 139103322218653) (lf 3162395)) (node (lf 10404368998033204142098) (lf 68723570810925) (lf 130307497435301) (lf 3391829)) (node (lf 106113677893777) (lf 1925339) (lf 139104127590605) (lf 3473789))) (node (node (node (lf 647199) (lf 1597608) (lf 647199) (lf 647199)) (lf 26941055131685) (lf 136904298930389) (lf 2089087)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 69825498701855) (lf 3309867)) (node (lf 121506572230797) (lf 140200686117039) (lf 860261) (lf 3342687)) (node (lf 11476983971) (lf 15906611405) (lf 8523735147) (lf 1376391)))) (node (node (node (node (lf 2483200005) (lf 16107233392) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 5436219409) (lf 16644407340) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 53332555817045) (lf 3285391)) (node (node (lf 253975) (lf 2031823) (lf 253975) (lf 253975)) (lf 3422871575) (lf 123709890961617) (lf 3522871)) (node (lf 12819112095) (lf 6778691653) (lf 68727060930667) (lf 3359083))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 10134659219) (lf 12886425658) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 105180088500219139439820828) (lf 3260687)) (node (node (lf 119307280490633) (lf 131956697071716) (lf 119307280490633) (lf 119307280490633)) (lf 104466155389082) (lf 57731139264581) (lf 3424585)) (node (lf 10625473221738958618640) (lf 647245) (lf 132507057873125) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 188022797254678) (lf 68726792364093)) (node (node (lf 29139004465157) (lf 15033958496) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 139103053652125) (lf 3326235)) (node (lf 120409073885339) (lf 1564735) (lf 127558718357668) (lf 3539285)) (node (lf 123705863905425) (lf 5436448781) (lf 9298240007368016167116) (lf 3383707))) (node (node (node (lf 1302673) (lf 15033761888) (lf 1302673) (lf 1302673)) (lf 59926403915789) (lf 136354476007636) (lf 14093889002893577273406)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 31339638464533) (lf 105785658228184424664121374) (lf 3522861)) (node (lf 990879889489084556) (lf 1144019871287591070) (lf 132506789388457) (lf 3473761)) (node (lf 55528357404707) (lf 663631) (lf 140203773485231) (lf 12080701492))))) (node (node (node (node (node (lf 1335429) (lf 1597575) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 1958095) (lf 70926084202605)) (node (node (lf 1433759) (lf 17047027838) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 6376104027) (lf 140203773386943)) (node (node (lf 7822122132367603810436) (lf 17046683715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 53332690051153) (lf 3375413)) (node (lf 2214846487) (lf 106115624206496) (lf 1925227) (lf 3391845))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 6107603027) (lf 1085498367919587536)) (node (node (lf 11879456905) (lf 12080144436) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 68725718605853) (lf 3482023)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973103722518) (lf 8302034753247350751392) (lf 3522875)) (node (lf 12819095703) (lf 97926681115943859833552900) (lf 68727060930661) (lf 3211631))) (node (node (node (lf 1677795333) (lf 16644243480) (lf 1677795333) (lf 1677795333)) (lf 1044931881915957412) (lf 120960776315076) (lf 16712007896)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 1369121227842879504) (lf 121510733455517) (lf 3178773)) (node (node (lf 972865490711134344) (lf 138554572243056) (lf 972865490711134344) (lf 972865490711134344)) (lf 33539064504365) (lf 13134568226422340206628) (lf 3244363)) (node (lf 123705863954589) (lf 1679555) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 102816082649251) (lf 794713) (lf 14020088513050138345532)) (node (node (lf 99516071190675) (lf 17047224446) (lf 99516071190675) (lf 99516071190675)) (lf 434227) (lf 9298154428528259072156) (lf 3522847)) (node (lf 1286173) (lf 69823216705567) (lf 196819964199010) (lf 3490135)) (node (lf 2617548835) (lf 14027432133) (lf 9298240007367613317292) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 62128917192781) (lf 111225898279995991999184976)) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (lf 792728653582860428) (lf 6376087579) (lf 70927023743073)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 12148048020) (lf 106390194929471084095537232) (lf 3506485)) (node (lf 6375596059) (lf 680003) (lf 109412288176133265261609002) (lf 3539301))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1744981) (lf 1085498367650955440)) (node (node (lf 14027202705) (lf 116560312827956) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 68725987057741) (lf 3178761)) (node (node (lf 31338296188949) (lf 138552693194836) (lf 31338296188949) (lf 31338296188949)) (lf 94902964506261946789871642) (lf 1013430876934635680) (lf 3277119)) (node (lf 18144022470681) (lf 1026932878448541828) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915941000) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 46732801122323) (lf 138550948364346) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 123709890928797) (lf 3473689)) (node (node (lf 32437539397651) (lf 139654889193596) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860077) (lf 130307766132933) (lf 3440973)) (node (lf 88521223381137) (lf 1925327) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 12483625018) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 53332287332377) (lf 2072796)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 483379) (lf 69825498701915) (lf 3391779)) (node (lf 88521223397517) (lf 106115691405487) (lf 196819964149798) (lf 3211615)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 8523751535) (lf 10469212167)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 7583965201) (lf 111225898279995991730552880)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 14967070875) (lf 3195139)) (node (node (lf 204823) (lf 16107044943) (lf 204823) (lf 204823)) (lf 4228325399) (lf 106390194929471083827036192) (lf 3424567)) (node (lf 86441664369572614550798358) (lf 5704884293) (lf 130857723322538) (lf 3457383))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 95668720124038) (lf 12544200349672429731860) (lf 1007667)) (node (node (lf 1812111379) (lf 16644472884) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 51132995575837) (lf 3162383)) (node (node (lf 84628054252200188107194376) (lf 16644833376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94905178115550791936065562) (lf 876643) (lf 3227973)) (node (lf 53328528777241) (lf 1477237858288304136) (lf 59930162339885) (lf 3539313))) (node (node (node (lf 24740152582149) (lf 13087506460) (lf 24740152582149) (lf 24740152582149)) (lf 58827831877675) (lf 1540282755513466902) (lf 8255266875)) (node (node (lf 29138736029701) (lf 1572943) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 139103053717709) (lf 3195163)) (node (lf 87421711769747) (lf 68723570810909) (lf 129757943210180) (lf 3424597)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 139104127590573) (lf 3506557))) (node (node (node (lf 647215) (lf 1376335) (lf 647215) (lf 647215)) (lf 59926403964965) (lf 123709622493337) (lf 70927023726687)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 3959840787) (lf 8523604059) (lf 3391789)) (node (lf 121506840682645) (lf 140200686117023) (lf 925801) (lf 3375457)) (node (lf 93469629776035) (lf 14832738445) (lf 110621361578709332567638062) (lf 11543085063)))) (node (node (node (node (lf 4630683653) (lf 2031623) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 1080987069898670284) (lf 132507192107185)) (node (node (lf 82209907429036952849055752) (lf 138550008840236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154468903) (lf 68725987057755) (lf 3293443)) (node (node (lf 87421443301523) (lf 16912449615) (lf 87421443301523) (lf 87421443301523)) (lf 4228177943) (lf 123709890961569) (lf 3359035)) (node (lf 14966595743) (lf 5704818693) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 128104984289445) (lf 121510599237829) (lf 1666398938913718322)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 123709890978005) (lf 3293455)) (node (node (lf 119307817394313) (lf 16644866148) (lf 119307817394313) (lf 119307817394313)) (lf 12752216234) (lf 59930162520101) (lf 3457353)) (node (lf 10625756950164884652048) (lf 745551) (lf 139104396091627) (lf 3473779))) (node (node (node (lf 9887652997286160605188) (lf 123155772080156) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 102816082665643) (lf 1777753) (lf 14020102025499227553884)) (node (node (lf 46732801187861) (lf 15302393956) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 9298167940976811344076) (lf 3375389)) (node (lf 102815008776339) (lf 4228341807) (lf 129757741613220) (lf 3359063)) (node (lf 123708011454617) (lf 6241755205) (lf 9298240007368016167084) (lf 3408255))) (node (node (node (lf 1433745) (lf 15302197348) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651620) (lf 123159866671256) (lf 14093889002892771967038)) (node (node (lf 117108525670533) (lf 2031683) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 140202833862815) (lf 3359023)) (node (lf 990878240020267148) (lf 1144019321196232862) (lf 136904835899561) (lf 3490145)) (node (lf 55528894275619) (lf 778319) (lf 1144046262788374734) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c2ad4b03884a10da580c5e90c5d1c2e324870a95ff07440ef84e293f30e141c581a713f12bf656586a306012bee101887e95f30b744fc4af7884a116257ac5b50b5e24f2274c4130c31138e27483c909c5293e16f83888e171c2c527866295e716541374af184421562577c20b04c20a3a576c15b02f52bae174834b060d1f1621584ed08a91a563e4869500011cde3e2873695d3045c09946b38f8a1aca573c3b508aa1d7c39c49f18a261d8e4f8876295cb173c3354ae385a60e0a570c0a5004a04ec0284adf92ea1f3256ec30315b7266c21b4ad98b02191a56bc64f134712cc331474d8e9a0f0a384c46f01b612ac09b89a30e112b5609b8ad3934a0c0a568c2e706492b3e20a83b8959b0d2c5054acb8c6e18ec3338ac98f16151a563c42508c60e7421c89ff0a892b162bb839f158615ac2b382310bd6258a561c5370a72258a560c4ab086d2afe31a8436957b0b9c5364abb822604444b64ab985ce0c124bec34b12f929de255893a8eab0e7453b47098e121d5455bc305156b18f421b4ab38cce2ac65208436955716042bf8aab12912abe33089bb0c312ab608b83229557169c4a1433d82b20cf2554c57f0ab91c1616c82cb01190b1e163870500f12a9e3c58544954b104c551c1b70a31282632f878b94121e2a550c473151d1b4e2d386608d9b1f1c36646ad8d5a1b4a35cc6b900f12a7e4d28136953b14c42b34a9b92d60c1a54cc35d07112a5e080830c952b06940b24a93843e0c2a548c22506212a3e2098518951b126c21e47478e8e0f0a4f1c9a30ea91ee629884250872278c3dc875295170ed421a850708a91ee63ee87b89513142c0984a87873a15e42a64a8581be2a0e2568a7c9503228410185710a62152253ec46d14f929fe1ce89ee94fb0e7421e4a7b81b610e23b6c5db0ce51d261d4855e8da31db434ec3c30d3a1d22138c06b053107d615981f504e11a9e3c086d08d471c2c38686a30d4e1f4c3c586670c66151a53cc265052d29de298854494eb01fc16c837f071129ce2a386330cc129c6262844c94df036c184475f8fba1d7a536c355060129ae05f849502c529a60ed82dd07111cbe35e87a90e5d1b1e2bf82210495038e00080e30d2a1f243634a6784420eac2ae499d933a1c7a3edc7db0fba1c1a532c2cf0119298e2de855694c303e42254a5f85c60b440464a5d81560ac40464a5b8bde13c433f4a598a62151a52bc3230642046c119823112d9295620c861894a719243304a5192fe1982527c7c70fa52936212845694970edc04b83b4949314c42b44a478caa0cc2522c6370cf9074e0e881d311b9290e15d82b1049929063e987578f8e1d5a518c2d3146128fe1b18322947b077c1c54a3b81f60c4251cc6370cc528de16f824e946b0ae412647458bde183a370c74507851aa635486e086f70de41bd808c9467237c2e488e09463082c1224a2f84c20d12516c0f509b61122500c36f140128ae278867c944306641a08345033a2882514c2c90119289e4d987cc944b0dd41bb808c83e309340f8824e93971a4425585188f23272c3c84a2393360c1a510c2b50119287e2eb8558943b08441854a1b8b92156250cc599142f126c3354a1587e2284e1f7866a942311ec3234a0f8c9216d43304a0d92ee15aa505c64f0cc528263d987d4940f0b4c10b824e940b077c23d8146940725ac2a443f9851e0a441fc806c94030dc404649ff8f161ecc3ac49fd8dc21e043eb49fb855e067404646e38d5a1b8a37cc7b30df11bde37b87ac93f30b3404649f78f5a1e1e3e8878693eb083418549f38ba219b24f8c6a30ef527be212843893db0d5c25c86668daf1f2c36b46f78fa21bda4dec9bd0ea927ae073830c93d327a416982d711c127a644682df1135279e1698217048927962eb866c91e323c400a49e3884a18fa4f0c811121a02323c4c7c70f11230646087ff0029277e10f831293bb237c0ef893293b7077c29749d985be18a24ebc2df0499275616f862e93a715fc32349d18cf2273e4d98776939b03ec18649cb8fba1eaa4e4c3630cf91c4e09887130fba1b224e3c07907861ae43e58744938b11d42678448938311d44e049c389b619ba4e0c4cd08911dfe3c0877e937f144c3e7c7cf137b1f443bc49bb92f21eb24dcc9b30f5526de077830c8f2b1f1c3ca471d8d5a1c724dac57f0ab126ce3ee87da93631e543e387e0935f13c428949ad8fc21c5e3e3871693571f844d4c7c70ec51c463568710934f04cc4d2c70913471f4436549a18b3219824cfc63f0cc61ee44cec7dd0f99266e3ad870e933303a422449978972198a4cac1f9049d264e3dc863e93230b7c0e48388931f126c32f498d86aa262e1018300931307d411b4987839a078404649858af6260e2e6855893030ba4333830312ff25843e9475b8d521d6a4bec2e9060525ee14c829503e609c24bcc7d10f9d25de3c289758fba1e424b9c7dd0e2525c6002800f045525be0b6816b00b6053c0a6896d800201e434b87cb0d711a6e00086998d361a624b5c70d12d31ecc3c5496785ce0c0a4b2c7d10ea9258e00083c30d321f143a349618d461c2a4afc64f0cc1257620e82e10c5d256e0ae834492b31f4438447058d6e1f243824957842e0c2a0ebc33b0529071e0eb81c70119255646488c5073a10d21e9c3d30029254e11985f10ad1254620784b10a31) (q (ReplayFast.packedGroup 6 0x16b432f4ba9922623dc40b89c6974f012409b4ba582aa0cca5d1c06b07f52e8615283248b530d84191459b8b52166c2a1874d0d4210a40658438973f13ac33e47bf921a1efa59ecb9916792e7651085cf11c12e6e2e885db172d2e662e485d5172f246400980090022005259ec93d122a173c009800916792e56174890897270dac1b486b8918303ac07e88c0972306e428c4b8f81d603f43d14b8d85de2dea5c5c49d0a252e2620784a90a1d2e1e21b83df08712e161ae8b4c97070e3c1c684389703109c243843696ff06240c5867c96372c6c0df4b7d88020ffc33c4b7b871e0e444c94b6b8caa13d45b54b798caa0d945bbc5f30cf52dd643c8009002600443b54b7383f20c2a54cca9916992dc62758b6f8bde19e25b6c427093a10da5b5c3670cf92da64dc861096cf170c33847bf80121efa5b2c5c90cd5288646c8a2096c7175c33548ed801223b201cc03b007204ca39dc7870e752d863c7854896bf17542e18b29915a2ca25aec5910c012d6e3af86c896b327dc3084b578caa28aa5aac00f000e041a5a9c65516992d4633c89ab08a92d3e24e84a90e992d362f7867a9513045c212846f0e0e1c3c3af86a70eb62a225a5c5310ad52a264fd8a89086d2d26062830c91e3190446848d5801223c236dc5d10ce50ce600488d480f301e435e86f50db609740aa8338968f13bc27a89c683df095429c81ee968b19044344b438c8222825a0c64112612cfe449889b0b9e23d600488f4967b00443c04b3b885210da59cc64111752ca6009801100121e72510c013002200243cf490981b60c0a482c5ab150d1b3e39f86ce920303ac18648fd881e271a47cc58d0003000437a825c91eb0044009876691e3004c00888c091db004c00887968f7f004c3df48eb8c82239a46ac01300221e82454c25312d9223e1cf843c90eb19bc46748578aba156441cc3f10759068603e82e4813f016420a809e818306840608122902b23cc487881312d920461698380901b2ca4008480782b60d023f8c2e70f8e0c0c3f6c9590e290bae17582ed0d351f761fa83f108991f463e08340867b0b2c16c8a01067a02323e5c49506891f2609181408f8f0b9c19147c385ce0c823e0c16107a11efe00887b28de300bc03642098d2a1a6c37887470b6608223dec8d904ca002446c826104ca00443cf47bb8106288200ac81d00291ec640a87b08f5320943d447a38fda1e8a3d0c8210f411e7e401879e8f3b1ff43ce47b3902223c23cbc7f10f2d1e0640c87808ee720a43b9476b8fea1daa3b3c7f90ecd0f5e40683d68e63202c39842b380860aca39ac80d0e690f5e40383d68027004c1eb400980120f5a008c01107ad005647e80148f6323d400a47a9920a00523d1c83900291e8648080148f3f235400a479d915200523cbc85700291e0647c80148ee7242400a476b90ea00523b3c88f00291cd647680148e6323ac00a43d187a200521e3c3c700290e4e1c980148d431cc4350472d8e621cb236ec7310db90f0e3b983c280f31dcc03c40018ee6000235ac7a90d691b863e586e08d2f1f2c34b47338f961cd2355c7c90d551b563e486d485571ccc15541978e66065a011c73300451bf639986fc8dff1f1c37f40bb8f8e02ea39ec7c70e791bbe3e886ee8dcb1f4437246bf8fa21afa35bc7d10d6d1c863e88720813f1e0404f47518f021d9a3a0c7810e811b9e3d986e68d8b1ecc36246c18f661b0234fc7b30d3d1d3e3d987b08e971ecc3cb473f8f661cfa376c7dd0dd912463ee84908d871f7436141ef8fba07ba31fc7bf0c7d1c0e3e0863e8e031f0c31f46ff8f7a18fa377c7bb0c7d163e3d0858e8ddb1e742c746e78f46163a372c79f0b1d12463b5849087cb1d3c1f246c58ea20f921e1c74b07850aae38182aa8d871bfc15546c18e020aaa0f7c6ed03dd1afe37781ee832f1b9c0cb46bb8dca065a05dc6c501751ade36180ba813f1b0404f40798d7e01e2355c6b700f11a9635d807880471aac011469f8d4a008a000c69f00011a863508000958b0e5c562496f869a25ba561c46708a927e602089f8957700ec55d4a7580fa29d253cc391158528860448a2093f711944fd4a5b8d1e296a52ec5c714f128fe1778a3e8bef10042fb44fd87fe13f21d3c38d074d012e01c804a9313101c52e43ad87260eb2029c03f00a5014601f80508847100c21144218806108220fc403083d048e02081228243010409042b385662622300c4070c0108de0218236875f0e4c1d743b187260ec22ffc4070bfd140e20285028a0310142804603880e180a579c2b715e52b8601f8ae094d705cc5354a498bde292259bcabf0cc527ee212811708ad1af635e80788d2f1a5c00047278e661c9a38fc7dd0e3d02ae05589fa966b1f4c3334b338c76151a4c9c7dd13252cc60aa8336965f098419f426384c607da596c0e10d33055400086990db12ad655a830296570fd41fb829495632ac43314b2984ca0cfa593c3e907ea18b2592c5cd0ac12c8e1ab834b10a52c860b1834096232c441484b1f85a60e2a58ec4fb09ee271a58dcb1b00f106f603c81bd16371adc3e486e8963317342ad4b178bd218a258ac07f00fa0dfa589c405080614b2397c6490cc50db61b6872f00f11af63d486bc9623166432f4b0f892a0d02586c8c7161713c44684b098c9219f2583c1ad070d2c160b384e68ab7) (ReplayFast.packedGroup 6 0x45c2358c8b08b218f431c8325191b2fb42b54c8b8ed21d9438e874b064a18ec2b54c8988de12ac2894c2b90ea233c32486751066045c4638b0d14561f9c3f2871d0ea230aa643c325190718f422c49cf8cfa273c2894c4d822e2bda624c0cb01b21a5a604c0c70d352da65a685ef16d125565138b4c906720cc4aa886e8e77151439d83b482331d7c4ba873f12d204624aac64111a225546048c4c988721d462188ce9813320c6248bcb1811312660b8875119e1924624865e99071f344ba8c82989321d446788bd182e192424d8c49118e077c29786470a5210242b8858118fa13ac4dc88ca989321d462488ce989b31344514c438b0215fc62188ca990b08bc63bc1f9048d31364aa86470b02232c4688955182e21d44678c7718c5305e43a88cf0d163026604864692ab234443a88cf08be11ec23c88c7118a1a342558c4d084a305c4aa84350afe0e5464288a306aa222c63dc21b0ab9305e23c88c5084a31ec22f8c16990b11e4462842510ea233c23d88c70956117c4aa8437018a277a641c64713a61604640c8c9188e232a63fc875119e2344324867b0c8e31f62c085ef119531ee23d8b0c98f3074407a814292ab21d4467847b08f2231c4aa88c498ef0d5459188bd11162c7e0e88b1e98eb127c639c64d0cc531c6331866107c6127c3a34b0786ba2c1a624c4ab18922312637c57b0c8d31b627984ed138d31ae3a5875892ab12ac4aa4c698d721a9434b82eb01920c0a08cc39d0aea14c43aa85490f8a292c2b3856b0b66168410381ff054e0462633c0db18ce1f643e987110eae2ad2633c0db1472198c484863515b531963458a5298c715c443a88cf0afe31444644c61885613dc2f78b5098bf1674325866098bb17cc2f689c6937f26fc3314c5b805200d41254c598afe086c1234c57882615dc3a24bcb90ea233c2d785a711162ed446443bb97960eea62ac5a70af22aba629c679144e294a628c5a7188a2b7c5294c4f8aee0ee2626c425118e12ac4688b0d0c92198c3e6875f1585312e32f87cf0a1d312624d84b3089203d44294c478ae63112524c57314912a4607d8a90988b17bc54e4c438b4e2322620c57b0ab930fe5fe845a94270eb42ea8a128a2f104c28b47138e261f1a61ecb4d0c66159a614c71b0e2e1d443f08c28984b30942ab4c3b828e052405e8122971312a41cb8b89137a10d261cc42508a930de1da856712ea1ce261ac10f028d30ce079830c986318e42b34c2f81f2112c014814491fb106447e4995932a1522616c117185711a4556863d08ad189e31c854a856315ec2ab83e70c62189c15886029853115c31a8a2a984f155c2ac8a15184b00d41d64c2385ce036c544890891ab131433747918f22159a43ac8d50ae221d4463864111a22c34437857f0b02232446585310d1e17bc2338c218ace1e643ca87510fc2115431a8bda8e8b1a3c3a24c1f860a04364cd8a7c82130424002810c983b075460dc2dd0715235660d88a310ea19043238b0d11a926ee2568c1891ab117c337866d093626ec60e88c501be1094429845509921d8446a896512a9307623c84db1066034c42949bb8936117c1738c19118a11e426289bb10662354445832b022e232410183051826116a60dc8750c8e190422f866f09360c3458680c50882231460cc425086e305e3a98c0b8ebe11525fdc9650ec121d65fd88c910ea23146058c158b3219b2609c7510e1d21d632d84cd10e9302e2ba8c0a9823036c3f84c0b8a6210942318c0b073a126c607c545181b27fc21a4c0b88c61094298839d158e15143c2878d0ebe1d0422c8455076a0edc2758409024e149423d8832833f067c2814c098b02232a4aac425085e118c4aa49bb8cda19bc2e389ba980f08541854c0588f2191a601c45716b604c24ddc8c3098a26ea600c1b702612ffe2e4866c97fb1d443cc4bfb8cde19b426088d49437133433748d59186170c2ea88d49377135c46a46658afa286a30ac665137618525fcc99b06052fde1038304979f2ab45e789fa94cb0b845324bf18ae203545f88947110a15fc5f9894097eb011c4b64bf3873a14c42388ac713de1d4c3ac89750e7e159c30483b497e316044424bef81ea11225f6c74b0e312fae223844917d300cc1d74be7885610b44b144f988b2116c216869b09f12f9613681f689f31d1c27c86a48233271c3a384f30d36046452642f185e20bcc34b47338e661ac24f8c46f13e227ea4dcc6791372183a5f1ca53137618425f0c8c106192f7e16d838697bb25a43ea866097b713c433c4bd98cc226ec3074bd788da10f45b68397138d2f5623f864697a70b6c1c549e393c604ca5e8c5450c7210d205cc33301720cc4199858b02aa1b743a64bbf884e128c5df8662979f1d4438d49d193a2143a4f7c46513dd2f3623784ab1782197a5e5c73f0eb12f262328b02939711bc20c81bb13952f1e1b182ef16ae26b45564bc588de2b025e1c36106be1a925e0c7d30eae10f25dfc7d30eae10d25d7c90f175d2ef6214843897770e141c582d914490bde17b84290ddd265e3278351132d16a617781130b512ee631c856a976f1d1c29a869a966318f42148b3096ef1b845c98b77138d2ed6112830a97670d2c45247a586c619ea2ddc5bb07861e925d8c42708692ebe40988f3138d1b460d98113026912f636884bc975b06341994bab896a))) (q (q (ReplayFast.packedGroup 6 0x93a526c5130eee1de43af8965149a04a45e44ca58b4e32946624b378c7a2cdc1834cd597f62932669c32b117533461b18b52999f112422380ef0725333615a826e99970cac4574cc9865622c2663c03f00860932662c5a71981330e5c986b909ea19f2660c5310ae6151a65fc24d197b07c411b4cbb8eee1f34287865f081216643184cb98bae158256fcadf0cbd32de19588ac996b0cac45a4cb38c6218bc15d85910c0532be2f787cd12ea32ba658c2ef06c60ca2657c5310ae615a2656c8a5065620d2655c38f071a10ea653c0d7008e04da650c053028d327e0a18025028d2cce5998306966f1c3c4b0875b0fa62cda64ec4b91791326649d89390d1624d2648c247014e092a640c0df01a620fa4dfc4b3137d31fe1ab88e4934719244d148ed90b623b263ec7950fc21e643a884550c6a19e2610c46709e23084319863916a131ce48e85c30baa0ce20abc0e5018605040ab81cf0119173e48e85cf0b7e0ce25cfc635173e1262631c2b5057207da621c34d066530ae55f865e982f192c2d0866097c310e431c85449797150c2cd842708712ede1ae87c696d3104c2874b0d8a662eda564cac9141d129e2538c72947b0b4c51e419b8292066c0a24b0b8892111c062839514060c2252cc1ff0d3528de0668696940f137457248cd83aa2332478c2df048d09c616b8270919b071404648c182f605e41fb806e90eb086c2ac486f83a20e2a419c01b074d1ffe4668127824e1ffc47841279066049c19588a310de21d44ab888a90eb20cc093832b1146281c18547ff9066049c19588a3117a1ffc43a835d070622f243acb6910ea233c324886f161a2c2c5b48875119e29644608a3714a52da641981270656228c45e886f10ea233c60b868d0ffe117c4638475118a3284588cbfb18992c2e63e8b11144e19ea460c833024e0cac451812510ea233c52c8a530b322f2c46088cb0c6202a4584c30f004a014252cc875119e19d441981270656228c45e886f0f9a1f4c4d98757161231fc52c867516152c3641981270656228c3ff88bc94b3231c23a8ca1118928de41981270656228c45e886f1796230451b88ca940f21bc43a88cf06b20d5442988a3041a2f82460c86f10ea233c10f8217194d049e45e8b0d11e22304022886f10ea233c09388a30ffe29643a987cd1622191c503824f1116087c4648ca1141e23143468475118d2c4643a88cf0c9221bc2c08c4311961a2c3304a5990de23c44ba8a590b0215fc6404a598ebe25cc4788b0d024e228c3ff886f118201144198647049a117c1178117190d1ffe4378875119e0b0416f88cb0d162f2c2f7857717c5049e58688f111820114437883310ea233c17387ff05be0b4c465888b0d1616bc5888a530f9a1f644b9871106060c0409381f9064a08bc12547ff94b2222c3ff838a94b32c34460804510de2c44126822f14b12c461738875119e23c4324886f0b0215fc62188cb11921a2c528898c94b30b9c460804510de20cc43a88cf049e07e455e870712e62c423ffc2e7161a230402288330ffe214c06983030e0e1c344b9896914b208bc588c11706492966437824d18b209142b88c43119207e452c47ff961a23c4460804510de21d446788c30ffe07540e281d9011a231c1c182b90d1a318c1264b0d90ea233c43788bd11e22c3445183551646222c169838319320d74463868d18552c3643a88cf10de22f4478864911861ffc58682c105be0b4c16682dd1196222c046868b17960d644298c91038a23241c2857306ba2da2586c875119e21bc45e88f10cea23040228383071606741bf82b913ce0914445820d06b22f8442949e38c96169433048c1918222f24d8c75f189923064f18875119e21bc58882df11961ffc461864111a21a2c32482d3111616bc16e82cd011a26c4419838506ba068c64f864708be045c5868a530cbe0d641aa849b10a6228c0bd830b041a2302586c8330f9a1f644b986ad0f8e04cc5a488a293c721d4467886f16220b7c46587ff11861904468868b0c920b4c44582dd059a02340d681cd038a231c42989e309660d6458689be962323c458888c710ea233c3468c9c9947009c0284c9f90ea233c3248ca310dd2c4658889b1106621d446788c30ffe32641c1838b10a60d740d681e1144a234464f88c501aa12e409b8ca98d9625945e44c9f90ea233c324886f08ea327c3238ca38ae216046218b6911952c46235883293c711a441949b1906621d446782c11362328c45e89e311462c8c64c88c708de21d446789b10582328c43788bd13c6228c5918c99118e12ac1aa888b1066036c46187ff07060e2c60e81ad038a289409b8709011a234436581f9056a192434689791621278e4d888bd16920b04419811708ca278a653c88b0b6a2322652c78b14a5328e4d882c11066045c23288bd134e228c5a489e393c632865a48425106621d44678bc9178a12e44638853193307641c549a788ca045c17380db134e24224d8cc990c8223144638475193e0b0443788d1117a191c1c185710b0215fc1ae88cb119231fc4d88c4498c721bc2c08c631195327e4378641182e234264cc875119e326445e86410a0a0b044688c9d9856326e1ae838299331a344784c978ede13f264ac3e7075d089e16d85cd0aae1564318822707ce0eb2649c395088d3246185821517c1323e1cf84389917) (ReplayFast.packedGroup 6 0x212c23c88bb1a5a04ec450820317c904ee3208d2f0122334c425847911ce07e4696813b0a862f964e989428a8719042bb81051276119c434860b0a6215ac3c9879912f21d0469983950a86111c24d8d3117ca253a69ac5c70cd934c6348866882770b4c117824502760e2a048c1f9018a34b43208d2f11760b9c434860b020a24ec4918827120e0c0c383870f0e1a25d435386a90e821dfc4b48d31128614c410188a11a6a3004425847901d2111c24d8d37129215cc209846712a6313c1da856700320e642f5816d0a2202446364d378a62160416b8247045e15d42b54c01822e11a46004ca38b02191c23c8ca29a6b190443481051276182c69680c51a5e22ec17383031a621c3c3a0870712ea0e544a18531075e119c2ba83f107ce34cc2b389490bd2160416b862a9a67104c2bb83b49a6315fc2ae84430c8d34be3208d3713ea221a305c6411a5e22ec3058d349a5f19041ab8353129e22843378be58cda171c26284d71a49182e320830d061608440f988a106b20d344a788e7024e19bc1a2833f06e229aa082c64110d234c408288bb0c161904185821111420d64697460b8c82350423a86411286221c305894f099a19ac22383f1075d182e320847515b22524106830f01f6212c08b89251246209c483846b03ca11d42d3860b072a0e641d08447093634ec2c38be708b21d843b289790e96199c58b864f045e2f94093460b8b4e15d429885450e761e143c4875f18621f4c22c860b0c6a1982082cd330209350623a8647192b15fc443410585f234c4007847507de0414320800f08ea221c473864703be160464a84bf099634fc211852d0a0606a40d58a0504860e2269fc07d009e34f60918146992b111c64a852e9a7712fc26580129a730e841038548803306b40928045012a051c09181830d4a1acc02583a100321522698c4750c8221a44918827120e1dcc0598d33128634c469c88bb05ce0fbc2ba80c501d2212c08b8cd319162b4c2358303046608c40da81af0e1e1a94353869b008e04ca69cc6410ee611d407783ee9a6319046988d378c8234d64db87729a6734a46964d3191760d5c697ca1b129d34b632088869a5717142ac4ad388d62b4c0984d298afe11d43234a67824a15fc53385771a4f322c1178c909a4b249400980110ee5348e2cc85af0ab2086c4504d21920227d452687729a3f0f9c21143fb8a6215d42a3428380c6001401a802705060a1c1a080b107f605c40b14ccd86de0d140f9826e979f13c45e747d182c2003c00283d50fa233341a24d1d86820d141b7826e9a3715dc618c75f12ea30c422c4d19873a10e268bc9ab17b534564bc865e9797170c33649f783fe2f2a3a2c5ab1a2627dc3a24c91992201441254d13840616ac6604c93865622da622c383070a0b34466412d865621b2094c1f10c8232b447388e11072237c0948d1111b904a62bb85ef188a1e4c3cc878712f21d043a8812911b6344c23a8c930259344e24d84cd11ca19242d3868b0cbd04b623585310aee30dc1db8409025a116c27585250a8a13342d388e4825311ac1ce81289a2315dc2f7868f184120e62bf89d3043e277c687855d0ab2110c41c4d0f80661572686c0d51505342e5138b529a1327fc5434c1784ae1bb25a5c76308b52c5e2ba8b4a9613305c63842e182060c3a012c025061d0b3e18c856a83e307c42c08b1705c232b4167822f161207e4106821d043e20d42c0864711be117c3cf8cb3136e236a683c3990742258a659c5310aea0e746268cf50a910b3e2c081f1195a2c5c17086470c820b3c584821f196620d2682c39d0a9132ce22f88e711be15d42988cb30ad6236c3cc84750ea223742788d03822e116a659c39d0aea14c46594b099612092a167c1f1195a2c5c16789f5046d32ce2b581298f261e644b2875113de04a457b4b178b02191c0f886411a0611d4659840908362c5c656821f13be157401983ac996718c4659862e962f16043238d0308ea117c0f888db11be0e742ba85310e7630dc2cc8b169a0716043208ca283e3160432082df0c8e07c4651cca30c5218bc1f584211a0301fc6804ca3996618c4681807f0576328a681c60307961084680c0a9197d33fe19588489967164430e8603196601fc651ca431946091a67ec6490d1a19e24aec6290c5e0fac056842083e30b7c0f88247049a009c028807f12ba107430185910c6107c616f8cb30a4610741c482b9046e001c02881f099ab218407e8cd48d7f0bbc298823104aa07f42b586bf0f2533ee22c87510e05163e2f582570b1d33e61c5838306ea233267bc4250972035455943bb873a104c1dd8a7c99eb1d443c64c8d991a0ca2679c5ab04062a6c6604cf1822e30fc2b347cf88e6104c34887ce97a3199c3e987570f122f42677c35504060c1a3c8c7910c1d33b62558ced0ea91456275851499db1e2c33443ef889611241f783ae8f9f06dc25985190f9e19a2675c54919d303140fc830e99cf198431a845899cb169c5ee8cc499c7091c013824c97732ee422c495b84de256a095c4690d1a04aa59bcb3715613386110824e99bf0d6442e4cdd920229344fa87b0949b03f4526412b89e204aa66dccdb0bc12d5e1b18b5699b70f542704cd98b4e2f8a66ac78101d62182526c21d062504be24d866e82571094526812f025633545604a4d88d212ac5264cd7808a)) (q (ReplayFast.packedGroup 6 0x1d54563873b0f0a17dc067841712ea047434d89530d49150e32080191262118c212824b873a19b43378599093630343aa413b8c820c2c0fc813b1096006449881570d9e250a11ccc6b0871055e23184250a6215d41ce85490f0a1e343af87410eb611641db8439021e011406281448277190442580191262191423d893b02760c3c06280f301ee04f4434885712862a0c3a98975110e20e41258943045e2c5a09dc641109611ec49d845f003224c421281f9110e087c4a185310aea0e742a487850f1a1d7c3a0875b1515047e320884b0aaa117c322847b1276047c45d86651692190400c8931084a0c344f5803101e61dcc4348215095a250c21b813b0ea5047e22f86450cca07e4320847b12760064498854311ce221c4a18221041e086c3b988a10472047c11e813f0715047e320801912620b9c2128829124a093416682dd011a072408f8157028221a406283530f4d08e611c823705720e0a3d3c4ad0edf2b6c18346658c82006449888870cca22ec2a189430da315742ac83f1075a001c363c04d0d8e0ab612782ad046d150e21285310aea150a332c641003224c441c8943073a19922aac6410aaa221a367c641042a08a44f587728c17264c3c245558c82155445d860b0c8d19963058641003224c423184250cca0c3c06280f708721d4c09d8857128519960fc821f128614c42ba813b0f0a1522305c641003224c423184250ae215fc4a18531073a04ec3a9878519d610e22aac641003224c4212809108c615dc323857f128614c42a1c39d02761d4c3c2843905fa152209dc75f12ea116418c8b1681232b644a440198c8200642a188870122334c425812188f21552048c641110e150c45d813b0242250c00c80171246209c483809108be191423c8475109624ec2ba8c8b022e08bc11982310496011420a860b0d9204cc36880c912d9182e4b9875f0f8e116c22c81950cc9105620a81bb07721b3c09a40918c82221c09089430a8622ec00c80170aaa212c08b860b018a03fc0198869088e1e9c4b9875f0f8e045c4918827120e15d42358c8b046608c422d8459032a10ac21686970ede1ae427e84150092024436783b88f4f22ec17386c90e0e0244181893b06ae13344a7460b8c82006444385551096112c1ca80290c151996216896c8c17190409089430aea322c118822f08d6045c4438543117604ec00c80171246209c483824b048a16044a485f715020b4c47345f78f0a1e343af8d1b0e8211642f583b5081a2f9a2aac00501f20134617819b8336048a2a1c13b05c2006209dc0190c8204ec10e88868277190400c80350062112c23c884b022e04844a1857508ea24ec0fc8923104e241c45d8cd305ce322c44382330462086445085f70276034c4344121803219040908221110d048600c83ab0c8232542ae40198c820064443410584ca0d1200cc0190c8204144a18665109615542a181f90c160fbc23a893b0242228469085f682431904105877302b6201c06181a7024117de320857519a6322c118823311760b9c23581171246209c483813b0192035c34b87a70bee26344e245f78aea1c1c3868c3112d20fec68985a30bed04ee23585750a620c14383870f0e1a1d7c353896902620fec69c81bb0275182e2a181f90aaa190400c81050cca212c08b80c5020203b445d8cd30ee60b9c18281f30e0e0cfc4b98bb68a8715543208019020a199442589430aea182c08080ed1176334c3b982e719160794117823303ee098445082030a860d544e245558c82006408286651096250c2ba88d105de1554305810101da22ec669877319160794473822f046632445338a311142080c1a3854294cf090c5708051162a0e22305c64100320414332884b128615d41f7830f0c8a334c69345558c8200640828665109607e42aa8d2105de190445d860b069627164e1894e8aab20a4492835d0aa9199623c80f507dd182e45d8cd306021fb45564555988a239a2a1c8bb0aea14c44918827120e031407a830710961c1c387870d022e334c235875f0d4e25a409983fb1a72012409dc5a30b6e13e2082c13b020a0064320854303f2087c10d88a10aaa253c320857f0c16190445d83550afe348c173811719a611ac5368d290e0e258449d875f0fa61a44673455589b611342aa866a8a8704ec082857f0c820c3c2a1860b980a212a2a1c64119a6299a09dc1050032190408080f501da212c3b98cd3041e299a082c57f003219044918827120e252408280c5020203d407688bb109607c43b982e7022e079410785590cca17344a7846b11420d5418187f115a61c1c387818912e61d7c353832508b204cc119842d00922fd2082c019138a190409d40198c8234bc45d82e710d2182c082893b0032212c08b8cd3036e034c5694019803234b423c89d307dd02466698c00803334b43208d2f11760b9c434860b020a24ec06280910276006466988e7109611e407487730c8e15c42bf894308ce104c18387070e1e1c344ba874112d22c5c1dc8d13045e011451888a08033190443481050c1634bc45d8d2d018a024449d813b1246209c18487070e1e1c344ba86a70e821dfc4b48c01109611e407486470ae215fc4a18467082614c45858cc10ace0ee44a9849b0c0e006428c413b8276239a048cd2d0c82041447380910277252416f8ca281231904697809119a6) (ReplayFast.packedGroup 6 0xb9c00c84071ab60cfc1ae8d3714b62444508883d1abb32dc5564d37803221e4203857f1a6d356e20189210032101c04583cf04de279469bcc471229284e201892110f20f14337866d080e18141e68089079e003c003826d1a6e058c1a282610bc215fc2ae8647087e284a6a1c40310f2101c1e6808b011208dc159800f04da058c1a24bab8aee11ac08b8c309723101c3028879079e0f144ab830b043e1782504ca5b12211b9e2f686e6883310645c848e9843a3522404c0c901ae1a82201c4031239101616083828807236443c84070806101400c86490d1617bc6a18911141220f423581171a361f34404890d08ea191c292857f093624542d3865e9013236443c80191a862444504883d08d6101c2f781171a361f3436485770d1619244748809084a1d545d58b510eca26a43a587e1188e159c2b68b4d122a14dc1198315107228c4456804901b604ca6accc4712ee1b3a6abc4ab18cd355608b8b3e9aa701441224d518b5a12ec3344d4f8b5e1982666cccd068135360e88380994b32941844d4b8c6a2dba6a4c0f70625351e1ce85a7086a2906520865e9a8b24446a1cd11080d282623d8a089a7719b44904c5d84323172697c4f108b532ae118869698c7085c1894b1385de32aa506c4f114562c1c2894a0983be2c4a4eac7870d9d26d62988a0d0d9d246650486ce880f101c43c48f18afa087c4784407923226d4201840713aa23624dac58112390df6390871484db34bc64889f5001a00643208d41051a349446e888d114a09b41ae8a5b0fbe1e1c68988df041e26d463185d50b860df469d8a209a8300646488d11122134ee0d584c9169109b61a0833f02ba09b466980129a6f083c10585e09a5f2394490800d1a4b30745008c44936b083c4da4b599a462382514cb5919810a361468261068a05645148d2510e134b63f08b4c94e71c344b089690fa629ca692cd25001a098419e838a9a531f7c33d4d25801a23341b78b2e956f036c255846f0cbe1f643e987110eae2ada675cceb1a4a2522693c9a50261349632d86911931348e34588e69a43036c423428d851a2cba514c00d15de0b545144a2f852a0a3c2cc81f90a8d1d2610985d90e91165e3248a2a86f70b9c556428d84c20034517806b00ca004c500837b068a068c1be8c63057a0a342cb4d0791ba238468888e699e3176c2e3801299db2d3445a4ceb8d1a3262673c96b061133662d3854c99a719b4659c3f50cdd32ae1b18320947325644bc8a390605329606e82ea945f057451749f781b62fdc4fb83049947032c59d46098ca613bc33c86090a1d32561b7834296b317bc5ac4c9189aa19ba636c62f07d618a2635c26d06893186255843c98bb01a414c4c4d8cfa0aa433c426b86de09ac19f4c2b8b6a0e745e84c2792ca25e46154c2392ca2ada608c2df07152f9e1aa85b504062f9a5f9c5bd0ab12f9e3278aeb12fe199a5f2c25f051d2f8e0ae834097af164c19f4bbf83aa01840c04bb7899219ba5cdc5bf0cd92e662d984af0cd12e3e25c842508c62ac25c4c15d02fd2df625680df084a118456e4b7788f62b625a4c15d09312d1e02781408563172c1584ac7884e2b1a20ac04908290eee23683ba967f0cac6084b318656308a3e8c00b0fa12c76255868d0c92198c3e68b0b8ebe179e21284f11585177e2ef83cb0bcd17de2bb85f695b72df45bb4ad799562f5a562c38d15892b1e31a8b30882b11cc20a4ac1871a341a555c46b19e10eee2bc83ba951715d46764a1394260ec2540c40118b923f61fe88fc8e270cac3894a7787fe31b2533c46d171128c61ff8b1c938b1a2c5f149b187fe2d1a4d3c68b19b125b62358cb2929f194c6304925871e2f9a47ac57717e5027e0dc809e91a31a2c65247bb86a22b5a3d3c32b134d1d562318c4c84e3174c13846f18c9a2efa0f7c2f503dd1b3e2ba87548253049409446658a862cfa2aac07d0f7503ce0798b8e8a87171c5cd43398b862e6209dc89311e9047e48e833882330fcc37840198c8200644988119023e036c5a488ba823f1904443811f003224c408c84650a8604ec66945438c82221c08f8019126204642aa85431175155623282e7060a26c4383454388ca04ee5498cb31285047e320811f16e622ea08fc1190c8200644988543110e047c2bf813a8a8704643208019126207e408f83950aba04ee1ce8942823f11942128b1114f5046632088870a8619044258019126204ec45d82e7023e20a44918827120e118c08c89430da207e4110820f0ee602cc10d88a10aaa253c508893b184e17542e485c312923494242866506020d1c3e881268ccb1c1c38789750e822b1469945558c8204644a180191096150c368821b11420884107877303f224c4231813b1176047c2128355157a1c1c38789610eb61d7c3e98459021e15541ca85570b321994508893a8ccb190400c8931084a12ac5608667018a037c32780c310d2056c09345558032190442585430232250c36881f9027622ec08f821b11422af4387875b1262118c212855514ee10d22aac6411096150c50841198c820064498857508c6150c425813b117610944918827120e191c23d893b0232092c4a74119873a118c21284ab086a1d4c08c87588a8719044258019126204ec45d8923104e241c2b886450afe16044a1894908c614c40ab839d040e07fc2a1894f1556)))) (q (q (q (ReplayFast.packedGroup 6 0x1c343ad8969073a030c53e86391b611c066da87070e1e1c34388897313661a9c3ad877f12d20b9c63f88350f8e044c46e80db0be612b442a84a9093611bc5b68b9f117a19c438089051002234c46f8b670baa28840ae849909d6362c0dd8516973f200446986550cfa2a042858ba68e03223442a865b11a6235c196867106b636a45b185c70e56237c510869d02ba19442998b9f0e0117ce2378b6d1002234c46b84370c6a19f433d84f50be617b447e851903762b5a6dacc7f106a036c55c495b96ce17544ad8a20950319ec540867c9b6710a44c94db19432152a6d7c75d1b5b1c4455c4a8189ea2a026d5c637060d36a626e876c984725646114da78ca613bc33e4c7f98fe239a6d2c0f704520c4a6cfc0cf17f22ef263fcc7f11b91b1e00386c6987b17bc4ba89b31879366e2ba85310dde33ec3c982ce91d327d447489eb0f612bc657883ac8d8f15fc3634d6d8b862bc2683c98d12fe283a63fcc7f10e2238c23c8d069ad703ec6b2c30f043e359263fcc7f11b532c60878cb098ff21c463f8d9b114931fe2368d9f11ca12ac324868d024a2c7463f84f11002235c5618d6b1ad9368e146879e8c4f1f4c3c487570c4e10d26d0c0c50625367e46d8da108be367a6d0c87111c6341e56c8d069b3f10946838bff11be092e2ba824a9b3b170c2ac43a581c20e946ce899b087936760708bf69b3727d44f588e90f3d359e4fa8d6706192ef60678bbc8cff10041ff867e97cb0b245f24d9992fe259a6cbcd7d061d365626284d7179628825b4c4f108ce2da26c9c4c516513646481864916f52ca619f8b29068935ae6b587769b1f13241a98854986730cc42a4d8d8c0a341a6c5c67f0cfa194c5404b3b819e2cea594c1a302c5281e503866f0cda13242df8b289b13056c0828010812f025c28c4b9d898a2e726b5c75f1ad5361e11180e704221e7a6c2c0df12cd360e01d803d064d30a60788c289b0319bc669866d099216fc5ba44038eb218cc2014d7f845208543b54d7d87de00d422549158b0224526a5cd4b08ad245648a824c9af707e40ab4c3f962e119c61f4d799a22218a6bbc75b0fc935d6688889a947312cc51c49cf89e2273a5c5c4ef171508e6212839d0472311a6b9c57f0b0224cc62389348c7f311c3a5863e9377037c4dd4d719a2222d26b7c20d043a1ec2606c20d043a1e7a0e7c20d043a1eca0e1c04d01e2073c0a081c30119073e02781cf02811526298839d181a1522694c6ef1a512ad64ac8965156935b662685130a1e2dfc04d81bc82cb05940d18178960712b406f8b029ad713c461c4d6980762bda652cca506012eb607a8bac9acf039c07b87a096d31a3c5b44ac3884a1f943a88ac2975b039407887b2937f19244df40b9975a02e26b2c30f043a0fba6adc9f5061a356c18543b7876e292c0254d6388122f626b0c4d719f300240098cf89abf10241da4a61875629826aec70f0eb62a126adc0310f4135161ab88649a8701341f74d4183b607240464d3b8292112c01483ee9a6f22742e985c1023d172e2e585bd023d3496110820f0f41287e10d8a1e9a3b17642e2811e99f300443d14cf180120044009878094272134509886a996f03c407287a0988b104c39d4c2981ca1e7a449c2f911252fa6497834b11892eee2e1855e976725ac2a54b9d89ae2be21efc3df07692e461a4886695f3004400480130f612996204862c94bf0eac1d483d70022004c1c945d78bae19ba52dc8e10b7e2e72517c6cf13fe030a512c6cf1265284e26485c716e9030e23880c2941313342034a0195f621aa2a7c54f0cd502060408d24851b020414649f981022be24d0c08119e1261e0408cf89243020462248cd8102233248ec081177524560408a6480130204004401181020042406c08110191c160408704867b020419e40138102004a055c081015524460408a24921b02044fc48ed8102297a46cc081130d230e0408a00811b020404641c78102071a456c7d31341224e3ff8bb311c921e62648a2082cb05e40c0849502c9216e035828f165600c40c0483d91ca0d54446473598fe2152385c85506921ffa322c447006611222ebc4c509ae047a203c447089228545f4440392d215121e7c71112110f3605480af04990f163858300867724b443284db129504e626d84c509ae23b2061c39d14f50206040891c811313c4614408191b20204044408b8f0e344a044c4031a75020604088c310f200642038605079e0f140448ae3112617842bf864715260d8c4568347011620f40618d550e2e24343f084751411022e43c857f02720062044c081003219d4045808906fd0206201892110f200642038089079e19b43378b91115a0b9c509833b0e2a1c6438b89590f0e1d2c3f080811a8215fc2eb885b1ab6224c68e833f06a629ac1ae8a5b122228444e0883d121a32dc484433b9426100c49088790cda2e4400c808b079e34dc3c280810afe175c137833f06ba030c41e813994223512061c8ad05ce3572040c08110f2101c2018921078a19b46a083cd000a01b46a185990c0a0f3c48a85e10ae614c466082d315c607e41c58245145e2b84028833b0272030a1e6c879080e100c490866d1a82284c6a18599079a02241e7873502c60d1468e8287050a2794123838b048a24543228ae10052112c367890c9a6f284c4d98975080624843368b91115a) (ReplayFast.packedGroup 6 0x15cc4d3440f87aa2c821fbc5ef13890ece2318af717fa15b21d1c84d043a1e5a1cfc21f1afd0d6e1ad8217041a08743b3435b90d6088c108876a860b0bbc3ff42f785ee219a017c02f07590bee4d58a4485ef03f43d442a7873a189c32f42a196560fdc59382b712f504de26e82f681672bdc5ad8132812f0874106801480f322046c0884c80bf21ac4f98880802f31fc41a88d711a6200446e88db01b611bc6c5801711ca1a342558c670e6a20f44498355012e07e417d80b306ba04dc47088e3130a237c0ff820710e227a4138805f0b320a445f187bc80bf12ac324868d08de2f3432f8c270a820e8c3e687d30d961de44c9875700f2017c213842903761a5c35086b90e9a0aa415086ec826f31fc41a88dd11b6362c00b809708de239434684ab18ce07e441e864901b6238c438813711be169c153413791b6237441a857f026e16642ac41378afe19243468bcd072a31ea059c46f11ca1a342558c6703f21cd4449883d051a0d5406d880111a6235c09b88e111c621c44f4827104b6237c0ff8207060a16642d0829105321ef403484850f3e02cc10443058c921a34153c39d1799096e2c08982826f07e425586490d1a11bc06d88e3026e16642d3887111be15fc2b08395169a35dc21e413789561924346846f0cbe309c3e987790fbe1d5c2f9409798fe23746c5883508de239434684ab18ce20f41aa864901b6200446988d7156e308c47185990e2a1de43ef8871026e23844f482a700be096c46f85a10b66025c1b48304812f036c23784ab18461de40dd80970e110c164e38daf16d90a9e2c085990c921a3440088d30cf619f42f485890c56102428c81bb04b6237c2d989b1054e1f0a12dc58110e904de63f883501b623742378d8b11ca12ac61187df0ef219243468ab71002234c46b859d0b5a272c3048a810dc22e4a02fc68d09ea0624644401798fe23746c588db106a005c02f813684b30a942b4405f802e017c63f88e3076623746c5883511b611bc06d880111a6235c196825910aa06dc256830511be07fc103820306b6256455a82fb08de036c4b28b6d086e10f465189f70c6a18e41d1869b0de61d1c2f686e50542096a182c871095a06dc23780db06b60c1455a435b8d1e1de454743058afe0d4c50f888c84b30d7432d8871081e09b446f8a5d040619c444685c70bb6096200bcc7f11ba20d446d801714b62cc200bc05f06ba31fc46e8d8b11b6005c24d84ad10aa238c43883b3081e237c41a80db0ce2166455c870d12d22a1a12ccbe31441005e46e868f00be31fc6c588db106a11bc06d8c2311c61de43ef801714de1c1c387871f0eb621c4552835d02ce096445e840f0d6909662378ca3087a10dc347880111a6235c5bc836708260e7c28c81bb0d722b5c36b869704b22b1a00bc8dd0d1e362c46d883501b611bc611877910e22a946c5883511c60d7406d843111be005c45e82e9183d005e6c5883511c610c446f816701b6196c40088d3065a201c136879f002e29f43ae87590e2225a418282eb0e52344c1ad4431881e22f41a3888d04362d8c6ce8878881f15fc32d880704da1e7c6b6887912b619c21d9c36311790bde2ea867080bf31fc46e8d8b106a236c380805f026f238c0978a5b11c207e423780db10e216044b3870f0eb610f41ce839511be28cc2b0407988de10f428c83b3026d017e63f88dd1b161c0441a88db08de036c34788e300be01e4254849d05ee22f45ca87070e1e26cc3538b9e85ef21c403c84ad10aa126c32d80db04da19c42cc895b11be07fc1038203111a36a42e38a2102ba103c31b8bf905ed103e24e84a91002234c46b840f0fce1f8c38889090c760bac1a2874704a21b9a17bc635018501e6347846f01b62ad43bc87df0be61d74388896680bf238c46e8c7f1b161c0446d883505f6017c24d887100f222f432a8347111a2d8c46f81ff040e103c3ef89650caa07fc103840f0fbe1e1c24e84a908de200446988d70b360bdc58686ef086219462bc854485ef0bdc2a08bbc881f1a3c23780db1002234c46b867b0cfa17b42858b4f0e260444350407991ba017c2568855093a12a424d82fb0d1e196c40088d311ae0cb4338826d12b6237c0ff820704060d6c394872b0d361a7421486510a6617b4694405f85f623743478c7f1b1620d4237880111a6235c02f88bd0caa0d1c1a4840f0ea61d5c4b9871f13661dec5b58b790cf619f42f684ef11fa28fc19081110a32079c0dd8078881f223443881f908de036c21e8395081e1ad653e88de881f15fc65c405f98fe20d446e88710d1e11bc6c787570ef62a943ad832d05f62374347865b1002234c46b8c7f106a059c1368a5d0ce216644ad88df03fe081c101888d06b636a42e387290e561cb4510869b0d6a017c24284290e9a1944299870280bf1d5c3bd875908de103c1d185190d8a06ec02f495b8b861754510815d16c60d144ad82b5068129760fc84dd099221e46ce88df0406223452e8d8900d21e7a6cec57f1b39363e63f883501b62f22552caa510a921e626e88789b17344443888e116cf07c4471470191b6237447187010d1e04bc63f883514b629bc387875b11c2237423780db087a0e541ce887111be28cc2c0855694b7238433789f30cda22346c78a5a8e0331fc41a88dd11b62cc463f883511ba236c06d870111c22ffc46f8ab90e1e)) (q (ReplayFast.packedGroup 6 0xc34105830a952302241b4836b022e11a427882e70c92116c3b489a90e221c743f08c03064a2f6c2b184148d8f06dc36349df954e197a4e0cad910e11b2e61988db01f611e415289c10d9623824e0c9c11952237a4e0c2a51382239461988db152222342d789de99530a944e088e51866236c2d389de828b00a40a249c19866236c07d8641138231fa619cc3311be32a4152847b1af60c3a654c2a5018a237c32088e7192a08e44704c33885e167443849df88f630cc3e9878901f60c3c22581f9072a277c46f85310a95277e07d89df10e130ce61980190cea1a345ac88dd192b2ddc4384c339866294c4754c33992a22341ac8c32992b0c346c3830a8cd316bc1ac86688cfb0d9c199818f0cf931c62628d60854f16d41534aa58bd62a92606c2e904060d1c1804bf591862f5a5b3c2b904890cf6132833d052925de466825f192922f65b388708d6b11bc6ab41c78986071a2adc57f0ab508b606a8c00841732a4116820b11c219d44388b6718fe2ddc471422d845a21c2151c36506620a8c33d422d91c6082c470822d0ce32ddc152c64118fd08b610588e1045a237423a8ad8845b082c45e88eb106a238460688a5006207e4152800f01da08b442a86710d6a27cc47242a591d620d460688a5006207e43cf81e5018a2ae4383870f12e61d7c35382e7018a200446b88d308d213c408b837b08ae0c940988133054a0dac21681bb17e922f610588e1181a229401880c503f221c410d820f111a1e7c05f80e901da20d442a835316ce0c24383897311c6006408b837b147e0d741a088bc84db3654337420b981a229401881f910e209b44bb821b04161e7c07480ed10aa238c6388ccf11ca19046914c71906a237c0628cd9088211d446e8c6918e1336646f857919b223942d38ce514e636aa66cca090c8236324bbc87112ee3364471857f0c8e006423a85ef11ba15dc6104cd98c0a238c3208cd916b223924bbc88d181a229446f88e300321ef6689870b92ee311a136c871181a22940188671111a0d1c1aa8353117a2154076879f04da238a338cc0d114a00c4105879f017e03b439a870b068a0a1c33884c509ae1ef266cc66f0cda11042a88646999f286c46e868f11d532e61e483d50bc132a6473864111c53036606887098e319bc4724c0d81de30324ffc9ff0dad278e2668446855b278c638419b80520ab20a2c19b0289328e10f857d049d064e0c987c6871f0e3c22c4c9d898a2dd2644c11715a52e262638b889907169c494458b8b1607ac14f800098f7349c4b345d79a6a175a634c5a70f9d316e566897f12f9314618f8b1698932e6c2eb4c2d898e2e5a612c7470c9a31c2175c2eb1849309e23a8446984b0c0c0648b46984716d460fc20307f5300e55e81fb157a08046344bfd92020c2c54b81ce971b14c45554a59971a259a332c20714b1150e2a186650b7e226a5fcc1170e252f766548c009763035464e4b3d916e26d644189b510c9180657c85bf12690ce619c8b3d0b7e24f22cac19309f90ade2ca82b70c012e8e213843696b711946b48b5b007106460ca8190973f1b5c5fd84a883db312417881ed0ddd06460c4819118052e7606d86e708ca2e3608b8d2696db10946014b6b9a3a22720f6c1ed06492d8e66e887c85eb0bd412a8a4687e7135436d402f87e600ba5b0cc250ab12d3e1008308968f1a6c17581fb14d92c362518bb09577002c00187a286430c84191823304622aea31dc63b0a9526be23489ae8113045c23484f10111084600a821111351ad640380d30d690bee32486d28113022455682fb18592c0e5f68c4695e3164c1a24ad78b861efa564c2ef15592a7e0698a9e887f191c21f8556958f21f423a8a08953f2a7c18445b9893e16962dc85a50e992ade251842715612ad64db8d5a948b080c5224aa58a6e159a540c11712e61d7c5404a8f81a61fc2537ca6f08912a1e4db81030f512a066418aac94ff19146674a6f888e1914076839294bb1d7c27c4a57820603bc00a4487890e10ac22a45d38836174c5d14a458b6a2b22514ca1313321e82509c3ab01f2113a4fbc5ef0aee159a4e5c2e90ffd1b2e3658d96937f00f42b549bb8b66151245fc8bf0caa2e324dac9011ab51bce65b86f2935726cc4b9818f031a291419149a784c22ca24bdc883108e359c45b428387920a0a011c0d100451b1e346897a8a9315d42a4459f84421b1a2c7c59f0b1d268e2308b02850701f4141499b9b06295a12dc21b04b5008e1d08022930b15dc62849838ae628a24bdc357137d08e6231823892b70e4458648fd88c226ea43cc5751369163e32b858e8e8b15cc3a242ed85da367a0e1c0030385201e34689a28e5b0fd450945978d1a165a395c1db168d1ca62668b9c8e13196c675470185da0c0a379c18100d21e82376c55910ae17642e280088dd3118c4b3899b14fd1b560aa86d50dd11b9e17389088daf118c53f413b8baa04ea158c3cb05611b2e23d8c6e85ef219c07582f6838f071c0be46b592fe0c22315c4c309a63622313c9010c130d6c18545f38c5e18c42df86028047016c102804700462d822f6c7951a5915062bc8540855b0ab462d459d843e15fc2ce8d0f061d167610f857f10ad166e02781488b1315f42e48589142a2bc22c4c57d0b92155a2a0c39d0b4e2f7466c4215842a08a400a44a9884a118c22a44318bde) (ReplayFast.packedGroup 6 0x2d3a454c47901f60512013c0270161223e32a89c88aa70d3c6a741af822606bc0984035861e112c01a855307dd1e964ff89048e0334246864371861a0c2c1b88a6b15e23332374c1b502d91b9603e80a71a790b4616883828d77087417046b183920e1233bc333133a1982338c97702f916e633185b90cc119a609f8a4312b919462d386508c5706dc54f45d381921c022c4c893107a0a34614828d030205ec034815b0f3d12ee00b88e288bb125c54a445385d219544c9445189661a44334444587160e0c0ed88c2854719541998a47029a053c45442638122220400e887a8413327c65041e783b60e2a00ec4790c8e15ec0a280fb08f20064323857b03ce0514151844701d203e4062857110fe21b429882e704c608244f984d7098a1fcc43b8ac716ea1dac426886b08ce13c42c381e50039098e24d8a09099612fc442826306ae0d545918797134e213a131c64905ce14c43f9887710e62dd43b5858703ca114c1178451088a1d8413187931406159c1cc83a1124a1172131c1f904c6280222ec649133e19dc22e44458f0e1bbc69c858c854703e41d78445142a0f9c4ed8209910a21b4426820910f905161f7844b000a0512104c59706ae1f7c4bc880683cf03d40e88d3a8123079c15184790c82024432381210ae216042bf8d6b07de20744a388fb122e206c49e8531116a031407a80e90c920b9c431801506ae07942c4845308a21fc4104879b0f261c443c386ef060e34e40fc858d03ee17d42d082510dc908261ab82e70c9214c432385710ace17d42e9842d08562b045018203040e08242c689250f1212ec59a45d38a62191c2b885670c92366c37784670ec235cc22e81df09d619dc294849b133d1636216842b124a2b044dd445185ce14c408e811b0632259c383870f0e1a25cc4ba89930e8225a42b38451085634e42fa899b1582292a229c2e70a622c5c64687930f321e5408d87870dde1d043f08d3908a210ac22986970d021ac42fa8ac1076d16262b8822f046a08ec6468d411869079e0f382a392560b7c2c08b77198e0a8a2b1cc6d12ba18bc1c48b1508410a8e1c1838b1a820af44ae41e788f219043238ad9012204842b8857f122e206c6b58a2d14120fbc49e84070a6222d44318935018a03a426b84c505ce119c2788015172e07942c3801d0a8619b200ec20306a6280c183839907421c1c4928c0a80030a8c00e8a47066619ec2c681e9016e000205ac2a3003a0d8c51f8b13148e19ec05a81e711f103be0778d6488870b9c18043f387e62c8c5c843f391720d4442843e199260f5e08b8a8e87630f5c009800900220e4c22342a58b6e0a041f0854c84e31d7c4d98d4a841719543d241bb809206ec09a402b86aa341a00bc02b002e20d2015c8e10ce221c200bc017114a0b9c47088710b02191c22f8129022e00ac46d80db0416239421288e10032192467d853111be096c138420b91b6005c452887111c2296c2c486e911bd00ae08b8017114a0b9c47088710b02191c22f84750c82237447384f108b61da43b0875f13521ab438e89790fc20dec192836906d600ac47289c310aa06460698c00805723842c0880111ae234c67e802b0ac617d424f84af082a271a00bc0170619042e279814d08b626a435d410981b2223a015c8e10d1a192465d872f05ae0fca00bc02b002e190463f81291069005e470801711be15ec08486470416237c2218c02821300ac152802b002e237c470857b17a9005e01588dd018a005c45286cb106a11cc5e2811711b6040442a8c010d921d7c6978018802f190401588dd018a239c63f8017106a22f42358967022e1c1c3af8d2e8057238464a8835025200ac4e088db03222f7446f402b805606444e083b111b6237c06288e1114a042c08489f114b6224c1f9862b0ba636245a484eb173d27c64e088db0322237c45280c50dd127064e088e0917b00ac52d88930e6a0fcc0768da287e7296c41e419191c2064446d847518dd06464708505018a200446b842f084a118c438883916ee07c445288350212045c0b382e707e61e9c4b38a591aaa0124383819112e62e8458d43f391c2296c12d883c8057238401880330056310446f42719072229441e86e7038f304c3aa402b805630cc452402b91c222f446e83f3005600c44018a33107a224c39a887113e209c45f285c1001205740e34a3391c222f446e8a3311b6270623a89c098bb16d43674a33917a237406288e110e22ddc0f886e887e722f446e8033006203144708a3318ba229452d82e71952236c29883f3073a15d450143f3914a080c446887107e62ddc0844a0394060c1a654c475099a191262ec031006628cc619c10311b62f760628bc58d9620d44d2c6d711d71d4c3af8754917b031445e86cb020603f441a88db10aa12b40948bdc917b141415288eb11ca229428288bd01fe2f1245ec8a514b6031447088bd186626944b34c3391c222f441a80c518022152519c8e111be28cc2bd856091d70314470865b11d6236c08180ff01f2229442a8735106a22f44b3870f0d4e3002601cc4111c123ae47588a50a0a10bc5e2c641002f005c47348eb91d61b2c41a81291002235c46981ed8d1a07b20b2c19d02c927c613989e918b907b6255864909e21094044811713e227ec1b5836903761da43b086b90e3a25945e280d903d904a60948870954f))) (q (q (ReplayFast.packedGroup 6 0x84e57b8cf50d9d075e21781d708f2045c422421180922b3a0ebc92b021e006408b88450bb231e4617836306360c7c18b8863119630142bf893d07de35ac58b80c5116a1e6c388830306a603dc44d419986ae201a0b1c75f12ea2ee207bc829088a072438240bf81ee27ac00a406183ae232c0cc8060801f003c130828d16510186470806102c602fc00a82110bba178c1098261165e100c16c828f014220a2108c94700c2084445a88e1017e005413782831292245c40d88fb050a117c4a2847908ea211449a870909e21b1c431828d1522226a142c3f107ea111a137c35706aa218c146889a817f084445a828302c6252400780bf128a251c217834106ba17641428b970bc60d14144826f098e12fc4318935055b0d5c0698d99100d09be338826e850b0fd41f887dd088e0314076845f08ea218c5fc81b712690a0e0b18945042210bc65a88450bb2220423c835d0506266400a82850bc6177c1f8820f15510a1614682d3057d084618589b7042a084413985de8333232c470816307d502fe00a87b3017e0ab20b1c42f07aa164c5eb835d03320ce42a185d9050a058c65a428582c622d414283531386218a142c2e713161c1c4b9837a83332f5c1ae8af10b260f5421789470bb2058c45a8cb50332056c137c86301a60d5c08b87f08333164c1ea8821165230744404163936e2a5c594406184de0d14470826f00c20f5400282850622058c0cc81a3070a2382188c4db01fe112a142c599128e0a144a48649000a0c44225849b099e24d4384865f0f9a26cc4a38bd706ba165a225cbbf10410c461ea8b28850b0f5400280ff1651018613788e107d60cfc18888b506ba100c142886301fe01845df8b8907ea2e5a188c007000a295c18882150446177a142c285128e10bc4a4859905f20d5c4a285d9196a034c22589668bb32514131884484df164c13783eb8cde135c2628b9684df164c13783eb07ea30b21f5c0ff0b261134142c3ab07e21772137c863128e164c003800511c225141f582850bc609bc1e48087056a2c82225c9610fa61dca142c3ab129219242c98599050e0a142ec830b172e22d41ab87730f9a1f643eb89b30e221dfc42d844d0896126c25f845f126a1c2450647738c92294c33387090936309a1f5c945128e164c4a485990bbe177412f828707ea0fac18588b506ae22f44b087d314a61c2423a87730a5d22f63ee885b818a03e44b3832b1089000e00189da9053000c48a42bf80060afa168c00305a10b8e00182e2904b000c45e4671800619c219ec003067920860018bf4903b000c4bb44458006111240cc00314dd202e0018a7e900b000c6a0408180060202401c00313f11ff600189868ff3000c49047f5800623323e0c00312391ece00187c08e0b000c382439380060e4a1e8c00307a10f4e00183d2878f000c1e340ab800602aa3d4c00312211e8e00189888f3b000c476477380062362201c00311850236001808c855b1f745cb42a380322512141c3f5161e2e5a0ebc641128905c61a682a2810b320c495408380060fa41fa806902b205c4382885b0532075c12f8283011901ee27a8b7f0a25010e069835712cd010632482ac801b12e406f8357001a0c1c38789610eb61f4c01bcabf0ccd003631b863d1565002e25586910af20e742d384030c6a18e44ef4003801a000c00580370f621ecc4028042807f34443b94037801a000c005876b104200340058003007e11ec3d1807b010a020c23a89e1084a117c02180370f3a0cac06d8b1101861e042bf875510ae1da40fc8dac807f1ecc0218821007e0034001800b0c8e15fc3c083af0082190450487730f52111c62385a70c921a2c24d8ade8f67003400580030ed517de2c28646808728cc40e403f93ae200c2fb85991042010c01f800d0006002c40e880b08be11ec23a8abb0f661fd401b87fd01b62c4436b88190baa17642bf88250ff2093400c83550aee0b041fb480b81060f2440185f707d60fd42928a4b0a0520166888a4b0ee5100e1ce846d0d2212ac6a38403086917de2fb880390420034001800b0f62275c320881d1a2220a22fbc7f513ae20742fb882108ea132c1e480830c82140c22383e70a4917de410800d0006002c3d984250082117c23d8abb006e1ff406d8b110dae29ec40c83950afe155a01bc803022e2084021803f100a202c01b883913ce20643fc896d073a16ac10281fd0bee1b3a020c00d0016000c3d98821007e01044018a050c8e2aec2bf881911ea25b406280db03f20c4c3fe49d79006275c3fa4a4b8c822082519c00d0006002c3cf89d790421604021803f13ad25ae4c5896b1a2528b616f857d0c6128562518ba294030d246c243ed87da108a4ffc0d717ed0ab61aa82ac80031c7c4d9871112fa000418041a9835208224f8c1a70411276e222838505ba230a2a9c64f0aa5180e15e860293930d542d78c64938304bc5e449bb8fca1dfc5b449a78caa02d24cec3010caa00024aec4ab1415086610c8be4924b19943a3491587160e1416c88c28bff193455b440f8d1e006215fc3811a82072411a8267081e17fc15f490585d20d2c18042d185c6075446688c305a10b8e1c2838b05c6230a47cc373070522f616f858118220e0c45e819d1222230c04682bd0ac522f603f807d014a32f448a4337809a3382175c2e9066d0ab615682eb01ae) (ReplayFast.packedGroup 6 0x324442c42c986a6262a14bc4010acd0a0e1468818831b000447388e31a22005a0c2c9250b7505a633d867906d228c2000c00110f900365658550800324dc006884100020fc4664400d801a0a5c42f408b85aa0b24046400d926e003446e82d3030a059c0458933043615fc62c859f049e0acc02783f8811719041f888b105ce022c0c281690cb624ec324818d19321604602892701be16720c6c185011619241f888b106ae063449a8581180a249c10cc0df171d06364c2808a830b00044208185199105a60c6893701160d5c22f86470bbe15fc4994119873a10ec31c86508003000432089368003000408c8933001a086c2e6857d0ab104660c288b1000224ec10c885f01160b6446383510c9e003413988f310260bbc1b189370b02191c08c845f124e060c25c8d8508520e94383896112e61c7c3e987c30662162c4f64119980a0f5c42040019276086442f808b05b2231c1a8800d04e6196c4798813126a32640c288b102320d8c00041198116086442f82d9118e0d4400688dd05a62b3433884a71aa2317c17d85991266086c0b4836706ca2ebc04789370ab615fc62c81191a560a0a0b4c2e906a2193c5a987e70e221c9c4be816906650006174864f0f9a00043ec42d9831a022c10c885f06ae237400682d305ce0b6442080d312ce1c1c4b9838306ba2ab216cc8dd001a0b4c2224219801a237416982d9118e0e2c006828d0fea20740ad816f04321ec216cc8dd0ff2237400682d301160614458834b05b207e410d8905126625843e989370ffa24ec41289350647169c63242d985b22374006829705a60a3c034806507161fd415c8d5285b3237400682d3056a1fd41c54297801a2c7c46e40b585d20d2c3278acd18b60f143e689730e3e26cc05a428383ea0a4a13bc2650b8a0a5a006c00d031b22c40c2c3f1126d00de4bc896506b212e401b413d83b6166a048c5310c160fea006c897001a024449b813d10f9060e06f84b915b904f609e835d0b02191c46e82df132229a41c48669011904f61ae808b06aa2104195813d0af621f400c88dd06c60b7c463864707120b4422f81ad10be034c52c413d92660b9c420832b01162634071c70d12d2308a048c93710fa022c44b89350b5e00341ae82e706aa196c4878813027a24cc00c857f06c61924632868b06d60da446387cd0fb21f4c4d987110bde2dbc27b809114da0c0c0fc820103f603140718927084a033c37f8a79102a12d416284110c29038e2ac87dd17ae178a048c019011624d41aa85af18ca1f342f78975062a15dc2b6400d8116225c1aa80e3126e003449a85af012104f6101808b126a0d544688282812300643248c650d162552006c93710fa0cac42088dd011618142c082df01223014323845f027a060c499864105622d842cc85bd001a217c0e880810712180c2b1418391ba0cac420893710fa1604602813d084a191c22f82e7011616d4006885f0102231c3278d9a827b080c16c893281c7225c17380e30f86060c38689690116237409e8c23126504f643e893705ce0c8c3e1818312c21f4c38389b3045e043c045865b0afe006432081851932191c16f824d05622ab44208c05027a1cac09f8b6108420e242de86030c5d0616045864906aa19ec52985e90b3216bc4ec8934830724dc117808b06aa196c4c58a6d126607e443e857f11ba006412386410c920b7c64c89350b5e255452940e391ba038c463808b112e0d5438a895910fa25e40c182e7060624dc040885f1b0a034c13188408307022c1aa85af18ca1b1a071c08b112e0d54173871512b20c0c062887d14da07ec10081f9131624cc38d86a712f21c8448788f31026193c198833304ee095c05b86610cce1a8424d848902d21d3434c84b5030606340c2892701c6237440186a3126a1a2c363c019126d1a8e2be844908be335c09a46718696257a2efc08b0c8e190400c85810e12261449a459d873a1ee22a8c6a3060d0fc61f8855110810fc643e85df12660fc42ce45df87e2249c46e887d19ba217c06a808b097214c4238839d087a1d644b48651104a24d22eec4b914822ec22a1c4b918550fc643e89f507e1022e2a1808b11621546474887c8a8717742a1808b116224dc49c85df0c8e0c2c3368cd30aa221f456c89f512ae0fc466d45df8bbe11fa300c1ab0709177e2ee808b1162110418645dd8cde24e22a1c08b16c622c2225c1c90f390fc64db87b11ade0b82045c08b126d0c6e17a81708623100c1a0427984f609e4308408b811624e400c88dd124e0c4418d884101b624cc1ce84710cde126c21e875912d23054512431b8cde24cc24d831b112e03dc0938425073a118c21a87530a62114a1f5c349060d0c6e212820308c61522188c9270cde126c33689e519a6170c44b8af90992217c06f835305ce0c444208927084a118c16c876e86230d4c06f82f919923614387875b17910b660fc887d0afe1b4215fc3190ad9022e49c801901161ca43374285822e28fa045c08b0cd6170c49983cb07aa180469a87bd112d022e69a88971386217c15f884108f2301443e828515b235cc0458932857f0b9c1a9858705f2204c479890f01a63324235811710fa2b4c0da82851266080c2ba853113161fc4645802314061c1c1b4823107322972142c5c30afe10fa045c93501161e4a141c641127509be5de80e112b5)) (q (ReplayFast.packedGroup 6 0xf74049874d13661dbe3b7868f13622dba3b7c80f11de1b9c1ae8a310d011d362d5878519811d1e1ae86e68e63105c30946b192561ac44988929061607e443d86c7112a2ff466f88d08e531b1c497866d06e219ba2aac383070a1554401470990060e220e7c30b1202073a0a7c14f02a21852373c383070a073440146e585320a4405086a1833a1a82370c92d0da3135446d46c792ae21ea35ec1cd03c20232358c6411259135630284d504c60d7435883828cff1a3433f46b189aa1814131835d0d571ac43ce44d589aa21ec1ae86aa89ab21ec2c0864709aa217423f86a583b2304226ac87b0b02191c22f883f09aa32045fc81ad1821135626a858110f5135630286bd06ba098c352864710f60b7c3178c1108fe1352352c6a50d7b1aac43d46b985c60e0c2aa879c8d570b7c1c146a58bd222bc3238641126218141ae860304c6164441f811710f60b7c0f88631107211fc494841d0a6215d42018567118a1e6c38e8a3e8d47193c4c046a1856a023234ec3570a9d19fe1ab84b3078919f6414838303c2100a056c2d30c5e31b421080ad182119de26084cd1441031e0a780c702d519a639b83fe8c2f104c3a08751189e116422d8047085a13cc294c69b07e10c0e17483030e0e25cc2d48a89155a14a43d3835f012b02542de4437884a118c21b4013802630920c2c013030907b600981ec84df004c13745b9802616e2020c013008104ae009812a8b1b004c2c6455b8026156a0b8c01302e1169600985a48c2b004c4b1432180260c82305c01312b506f600981bc858f004c163460180262c222f1c0131581177e0098cc28173004c05c44f9802613e21b6c01306d917160098bc28b7b004c58d45bb80262e4a2cec013138d12f600984bc8787004c1e1459b80261a722c5c0130dc1134e009874c8913004c35e443b80261ae2200c0130d550ffe009874687e3004c35243c1802629e21dfc01315890ef6009899a874b004c4b742d59a4224b20d0c08703410a5e07580fd111a28743cf418d8c0a12ea03bc5f10586185a009c013123501ce0e6808c8027004c485846310ee06344558013121620e421d40138026247c14b891b00e601d6346801880e7246c0c688ab052e0f041df83bd00ee01d403983ff080200642338c7d07e2134a14bc013123e0a5c489891b07fa12241d28571122e169c009891f05aa0062244c6471235118620d84cb0a410a5e48d887707fa274a009c297122e246c009831b9a22006214bcbff0026119c009831b122614c414b87990ea21184485891b031a22ac1ff845b022e22a441d446187fe118461c431b863615dc48b431b97fe15d4489401392360c6c46b818d1156122441d841113d6077c323800107160e1437282af0c4a0c2c3368013047e171c17244d390ee20e45d44489831a22ac1ff830d0cde031424d84751216119460c431b8912235c33784c109a6180428140138cde334c260801283db0d3418d412b825607b21f0c2f907c1042e0d8810a8ac7193c33b455b831206f22a8c6550cf9153e1958a588a5f0cac63d418386ae060a296c355148914ae3458984842311cc108419186560642131c12504c506ee23981ba8a530cac5ce437b86560dea1f9c32b0dcd0cb619683f28a0b15f458c447d8a0a11f20f1c50503c5139628284e489c3141427044df8a0a137a241c505090511fe282847e88431414210441f8a0a107a280c5050a01138e28284e2800314b400045278a4e0002292c52b0001148e29480008a431494000451f8a5e00020eec1dd000107860f080008397072c00041cd839a0002261c4c3000113062608000897f12fc000451d8a3e00020efc1df0001146e290800089ff147400044d58a46000220ec41d0001134e28d800089a313fc000441b88360002265c4cb0001133e2698000899b134400044a7899e000223dc4d5000111de23b800088eb1334000441188f600021fec475000107660ec80008027004c00880090e610f5e16f844485f711a468142d587fe10041fe86490d1626e20c6c8d71236153c16a818d1226246c43b8411122e311c3c987950f0e1f84689889105f628f400042fb8d1e19fc1ae8ae285ab0bec16a418d85aa063417dc32b10750b5617d887705aa244c1eb88d685ab0b5448d840107fa14c425389170b4e15cc3c8868b0a9f190449144a792360bec43b841196ee00042c08c0508ce104448544898c82246a21dc41112250f3e508800085f70bec41d82d51236000423983ff080219044918cfd0fca1d4468142fb90760bec16a891b07fe117c23a890b01b612a446b8c190ed221dc25c871110b225f404087fe85f7246c41d83ff080221dc323857f0ae22e3448942d585aa0bec235883a85f7246c17d8a1105f60b5422f891f079e118c48543cf899a278c2a7840685f70b54233800085ab247c17d890b10ee246c1ff8411122615fc0c6883b0c8e11fc50f8c3905ce22443b482d5079d104620083fd0a6215d41ce8c36831b246c43b857f142219041eb818c87e314c42ba829687af246c2bf8a11003200046888825122d0bee48d8019123e0bec50d8001123619d4347818d122e209443b43a595b221da17dc91f05f60d9650d800085f7247c33782fb0eee1d7c48d849b00320ffc20083fd13a218d422a42fb87fe0ff4287849b0cde247a16cc35514a10b561aa8353123e) (ReplayFast.packedGroup 6 0x1e2445d87738f5e315a18ec20b117505c600c836302e1084e430887d0ee6219c2d3864f0a620e8c42e88790d9e118c212878504260c744c943a393ea0e8a3b9c9f50746024c3368773105621842cc888988e2045c109487d90ca218400c885110d6219c17486550a62311c3c987870dde344c212808902722172435c85110fa15cc435487d8d162d12435c5a70ce21f4c3c4886b1a260222435cb4504e6169c33887d50e9e1f344d9871f06960ba43f7884f8aa22de42f7809c874726dc1d182e10f2d19a61c2838b06ee200a09cc66f1a6a04e21d3c38d0cd20e9a04dc0490772026c09a448d8ebe10ac4c9848d08a920be34d811d07e10aa621484270c29096615482588fef0d3432a8c4305ea053a3d4c7110f0e2cca3c8c2c514a904de4e1808910f61e4449688db09aa024c040892b115e2314173834712d624a433781370cda132456b479191b61e4423d81d901260e2c1c2887b1006332c0d5883f0a461044496479190f624b446d84d50ff2307449587a91a2224c2394c2f90e27324c42346cd88e6211a001c729000514062598aa2834b125c0d2850089eb18e42c64197822626ac27a81968ca711ec3374609889e147a2e1c9a712091486325864d07fd0276308809d0c1d0bce1798db289df07641c543cf870a0e0c0e6879c813b027416343c193d6182209dc4ef0ca62e2c626813300f606f2044c3c1113604ec44f8521079e049444e886b03e2223400c868d178e02243ff835d0d710f0630285210782227209dc88d0a420f3c09d88990b862224366884f10d627d41868713112a1d9e686875912d230543674713936e040c3b346cd8b86222409d88990a421b340628101112a0c2c0fc87b30f1a1d6c0978a7c8d9b20bc2e1c3cf06560b9c2e1884f10d61fe460e87a911420d7429083cf179e270c44a45c390d622741e780d30a4206dc234819117f21b341ae877b070619bc4f486410936228434789ae8277227429083cf0b86213c0db886b0afe0064323845f1526222408b80d30e260d741b187ff0cde19b4587813a8b8719b433784c9027514861e781170b8616643c888990a42225423282128a4314841b2889e8f23148444f85c302761c0e260866e8b871484336889e8277170c09d4521913a1fdc32385710e060f3c435857f1132169c29880190c921a2c2f78c470f222aac3c9840909d625e44c785208fef21ac381889d10fa15dc1fe8895084a117c1e787f7003220e4324868b0bde222408b8b511a360ecc17380db065613ec36482330306025243ec7031132169c43e488b9622030a43ec89d07fa225421283cf11ea28bc062882f861a2222381c89b113a21ac2c08703113a191c1fe88950eaa0f3a381c89d0b02223432383fd112a0f3c3b0896517621a94427463f8a7616121e0cd750031058e3af897502c61f142b5811b07810f3e417886b113a2d0c44e83cf0afe22642c0889b111a35d40ef8703112a14c4001888b05de1954212863e8e07104444c8d6b028a222407a884f0e06227c203c475080d1c0e1ab852a879f22741e7887d0c822284323888d08f235d41eb8895084a209444585e711320bbc32a87510a621c0a43ec89d113e0f3c00c868d0c9213c44468c0508ce35d444a84a905be12ac561875f0eee28321e7c3cf113920962e4857b05622d820b8c68b1049016e02d805905de05c243bcab51105217e2ba854290b732bc19140738fca01cc1c448598aea14b2420c3470406280a3f2c1e107111f8e2f786810fca1f8c3a8874b08aa18e44fb483b8a3a0e22412cd0b0aa5208631786310b22180a40ecab512591756387870d0eb625a45f040118baa170c0084815975a2172409cb87170218de2c58c96866b05440a6859c865f0cbc31b833483bb013c0ee81468ffb130400847f58c922cda3cdc2e90f351f761cc85b70e751ee60ef847702910fae17483ea8f6714c42ba8d048f63250c688893c87630f4c1e883c709ca0ec23d3cd7910d105c617a81708f370d1c679444f889e347c0548148839707740e5808c8ee727ac42689f50f2e0e8c6a44457885a046c22b476f826606f4289474d909a2a5c43d4729859a2012099c1330a2516fe2df8c9c8dc319b433785bf18e104ce04d850e812b04c404a81328da3166c3b844e98d2213a2273c82905a62b8c20180a1014a0a3c1598244892b138c0e681e10e0a100c046825f16560d0c24a84e68d8f019418846b586aa1ad2358c465084a1522010c0191299007e010801f061119ae370892a87bb13ac2048520812721ec4968839012624b2172c4c1099a1efa152c08f064109fe266866a81271b44363892d11b61ac4497809304fe0f74185830d12e200c432082a5162a0e2c15782e487bb1ac449788db0d8e024c1c2830b061a25c401882a58cde19b466981770bc2041c1ea84e103bd09fe46d86b1125e1b1c336872919a62f5c2f0409391b61ac404988c50e521552049c1cf11b624ac4948b730125073e5a0892c8127024c160838306ba1b1c44a82c5039e21742b985ab101e23bc177827f0f0a15341d08c4703da1c9c3cd427f92ea311a049c6550bde1b1c44a81cf10ba0d342b985ab101e23bc04986130f561edc3d689b30dfa1e1c13f8281054a095c12980590edd024e049879b188d024e32a85ef0d8e22540e7885d069a16ac40788ef0dfa09fc140825704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc154484b8eba1c4447080d305f221041a9834901121ffc65a8ab9110207e4273426993ca02241a9826910831d7438883f284d3034c4e04235846a09a40fb425f84be0222001c0030889064e0ca8192851f0a3c04442838506022205ec147017a0522141c4a7050520ce0ef883197a602223fdc093115d1f7640283888f83102c3ee479f80fe021c0f146c7908e19bc3e088430f3e211423d84750d8e20ac41f8d3501121fec418864110960c3406282388ff70b9c64082031a260d4c54d47c18cde2f2c363479f8cde2e6c36346eb8032211a363c4c10d8d1b4e17488408d8f133467c4225844a0222358ca1d011117362e680888cff25042bf8884853b186414e860e891315f443a41c189121bac0e043b9877220cc1da467b898233c210ac9eb180e085405f83128ca31354495458f8b1e1942267c1d31126162414684c3099e36243cf4651920a02d424f84e286fb19241778363069e28fc1be83328c1719242da86668bdb1304266811e8b1f0b9c33f453783b2130c0ae86c702f9138e4b087d30e0e1c7c4b982e70d1a19241b1834b159a19c451f84af01710b662d782d914d912561a98b7c886b045c06d846501651016320893e87f30ff4253844887a30b7c1e68849085e0f44278867509521d843b287870e960fe44a088390b3e032c15888fd075a0ad44338a630c5e180c6a643f9962e32143d943d18b0234444a343cd885e13c409289fb08fe1d944e98ad90e9625046238946878f1c445ca43b185d20d245be432784360222056c68d0b020b7c05688311072210c2ba8c21063b17a412dc62f18da0ad2056c4f10b0207c416f86490d1a19d417380ad1086096c158808906aa0ad4318862f0b3217a462942b59a021082056c5810d1a15d40158c21011217a4056428b88fe2b620b2c6cb1069024624d81650516024c57f831d09c612540e681e10d7a049c382838300320ad41858bb50caa2cac0fc8217044601b414a8599064e210c21282ef01210c9e358887e863b28740ec890102ee0c4c11182f085172a5c0b2828b070626dc50e8273061a040c18e81e10d420d6c1fc428b936e287438281cd038a0c9a0b2cbd30f820e2c414838514ea1c140d581a302ca0a2c1d884cb07fa108c00043b1936e2874193c30d063b040c22083b08517040414542f1878e0f4426f416582ca024c1c582d310521f045e982730c4e0bc2145c313051605e2178c49b1102213444282f10d16221a178c12701aa265c3e98757179105961c2838b1052059427182f082cb1c1450e890101e60594145831285e320a43e0832d14ea0e2c169882d045b104410441358a6e163a06cc0cb116d03461778363148d032e06588b501a2160443640d181a222cc29885750c8222ec06588b5114a036441885ed063a301422f88af09e20e7421285e715ce1d94204874b10da159c16f8b0081b3032c45a88a501a222cc2ba812501b221b456c82df03e20ff464588af045e31dc4b640d9819622d432088bb114a034445985310aea13c408b8aab10da30fc2f482df045e18bc63683cd0841034606588b50c8222ec45288a70ff615ec06c860b08be21b416f822d106207c408b8d2f0ed21ab438e81bb147e1ffc0408851036e300409a80d1008a093411782f0845b036432088bb019622d427882b10af63014457882516c212a445c85990ec2192434684ab1a290726592808881b3032c45a857b0c8e190445d80cb116a10441fe8831115e045c43681f10eaa1da406c871d147e228a065c3270c8222ec3fd8651106208b445984050392117c1fe88af188e032c3c9422d864e08b445783fd0c1508b632888310aee190445d85ef045a22e4324868b0eaa045c4d483b30fc2082c33d8315086908b6193865110621d543b089650459194619385ed0822182e323857f10d90c9e3208d1111750c96255865e85e30c9c1788324886b1ffc3aa80d9914a03643b08965045a22e45d88851010221b2116c66d0cde130423d8b5f10a222cc095c0d50dad036632088bb114e1fec278812b13f622e43b4875f0cde1ab43bb849b045a2da44288a071169032e1ce842512ca1e1c36b8435161a194406c80cb096a182a30bcb4b0a2d08463a082111916045c11882330c2d13a62d384e885b70b6c044461189ae2b922f6c4110639101645c840508220ff441888af0bda11ec42880d511e917b633788b8880b14ec0e48b3887bb19243e987af0fc2197c307867909360f720e4c8b30af21814452831d106217bc435846b022e311c45c8d1b0f2a19242d3868b0f561f84676861106ba10120d4c07d039206a218ec6d30bda00644528d71063917b62f688b916721b4c435c8b3116a35c460a8c47080e1e4c4ea88ae8bdb0d7445980190a62192436988b513ee1a2c2f646d395b221b2178c2f10b7519a63478bda8b1b1a3432487530eae26cc3e9877b0cf6197c28c85e90b3229921b3c669100a0dd41668382865b0e141c58b15034e0abc046431d83be0e120b8c5a70c9e196c298857302e20c7419686d30f9a1f544ba89b30e9e00642f7867b16f226fc1b3809c863b05c404482d30ae614c42d3864f02ce0c7427782e9069619c443c87cd0fa607fc103897513261e244df841317b217ac2c6431d82e221ac04482d309de169c45d831d0f56315a18ec8bb0bde26cc18e48798b4e193c6728cc50696) (q (ReplayFast.packedGroup 6 0x160415e825a803b190430286250896007402f87ff10422214320860510161ae406582a705b60e2c1c181d106ba11141318827120e178443446b990161ae40484821928625041b18263163a202e1a5834f0122032a35cc6050b6a00641b1868d1516098a2f0c39d08da1782222c3630d1a098c4ae87d30eae2a1442642a784061814327801906c61a3413184ab08da0a9a02fc62708950076225812500be007400c835d06c61114093405f80be21fa358c66f06e219b202fc6050896194431286b1019615d40ab8afb00bd1ac62ba86050ca2190444384f1173e33a40ab46258c0a005c20881df0c8e18941c5469d800a014c05e467780fa27c2312c1df0f3a18940d480008897181400b4445870a112c2224627888a1ae405582e28a0f034c51c43b58af6160443f41578f661e343a087850ebe0e740ab8463084a12a420883b50a0e15222fbc46b084a222a2f0c0df03ad1636069869c891320b4426811707f108965988842840f20841c440f38afa2fca073c66f19a62f2c2608a2081230f04073830d0d62089407982f701260314048882b061607e4541875912d21eca073c2250d620c3418585e1040e210c073878086b733044c18785065b0b044d98297970a0e0a112c2f70126089429d8019012211bc09286270d620c34062830b08fe04bc32385f710220b6c4188297070606b4255835d0b1a29f2112c30b044a04bc43f42f7861626dc1ad40918c820242116c32d05ae08b214bc84917e20bda048c627052e0c34062830b025e122400c86b10a7617dc40880910cee21b214bc30d07fa104414b43dd8b4e1a2c3238571061617bc0fc83dd0f12331233bc3fd1015189e4038870891319dc18688790bc221fa14bc45f012600642128627002e122414b860511ca21545ac86490972351c33bc5e111bd189e049867710f2189c4268875110a1d545fd8bb090f304bc373829507161af45708b6690eb212c33784c1099a2dd2436c0930dae1d644b482390d9e1ecc05f859903f20b6c41886e5079d19de403882c891319bc42586768113122404444cf899e022229bc53701110246048808884e709cc65c413784e604da09cc13901110a8615080888edb1db4044467d8cfa0222273c4e701111b963728088834309cc0d0427784ee022207bc0f70111003e00780888117022c044437184e60dc2425cd35011120a641480888107020c044433d867a022241ec27312e120464f980888baf175c044480d97ca0222282c5050111041608280888ddb1bb404446f38de602223fcc27310790a3614680888fa3318c04447499342022238bcb2f01111c163a480888db709cc3e846d395c60222113c227011117965ef80888bc32ed404445db901a02222ecc8110111174638280888b8f1b6c04445c1965602222cbcaef01110c4e1398af285af29d404442d393ce0222032c0650111018e031808885130a2404442cb85960222038c27300e1099613280888553171c04442a584e61792143c28701110a6613985e080d301a4044426184c2022214ac2d3011108ae139822a80df09cc037429385260222148c295011101ae035808880cf019c04442698bb60222111c2910111086e14c8088842f170404442158ba20222103c223011107fe16b8088825f085c04440bf8052220204bc215127902061ae82a5080501865e086668053251400ac8e100c20054422812f10c60a8c45a89f513d602fc04b4015805222d400a88391279005600a87530ebe1d540304015805222d403080150256218a014c081005224f2040c06101020aa4134875d128e1c441ab83f2805300a43ff8061010211c406d839d03fe251c25c8357087a1d643ab89690fa6081c611808883ff036c425813d951a19ba014c0610102036c217813d011227a4014893d10961b5a0ebc64f097210f43ae87570e221f4c0ff83ea805315fc10d824f10ae00a4554413d8102018423880db027a251c25c8be7127a2c44154413d80c2020406d826903ae24f2040c06101b60be440d8863027a02043ff8cb506260d1c181431393d213ba0ebc531073a15d4369413d85f232d404087ff05d2018432087f912920d745e74061827a1ffc03080031089018609e87ff0102218c3288313116a034c65a82e703ae0184336894706ae0fe41ae8385035a2b4a09ec13d0031070e2e2810b07e104f609e88630ca20d8c0e185d887f3034c19587f08387075c18988b5196a070a189c9f5136e295c04bc0970625070e06983490fe104f632881d7002a04bc45a832b00320d8c51f87150e2e25643f0813d1386251a09ec97d018a165c1fc412f908a074409e8c1d0ff221bc486812f059a070a0a1c0cf165904be00a88b50c8225240e88081183a21bc3ff82d3100627a40d181ab11820314435846d0286251c278812f183121ae20888518002148c1f4842282870d1c58e413d908a074432885d901ea11e41ae813d0286052440880c1009a230200ac90113ea293400a480792ae0222151c8e1100e0a8c42882a9150a24f2428cb0b0ea514fe4f2808883ff07fc29f89ec900f25142088851100e24f2428c4110c8e15c40ef80df073a1b5c5cf84630eb213ac39f8d5f00010aa64a282a9128e09a442289a30822201e4e98880855312e406f8436840f0b4c33e880711f225220ffc7570fa61d4c0ff82070c9e0ba44f689930b42) (ReplayFast.packedGroup 6 0x233a0afc3511415041608288648117081c1e74067867e0d0412f816102be02342ed808b00ce086a0cfc487097a0f6c1ef405f8cca017a09ec251044504164268855020a218400e88630426214c09e819b0b56006462387930f0e307c36780cb074621720cdc2950cf904f609e8018820b007408286410f4e04fe2bf89d307fa2aa442b80070335041610f80cb064e15fc3f7864110d2041409383470c8e04f420883fd1056093442e413d803a35e2082c20f04421e5c1938011020a219a008c66d0db60042082c21f01960b9c19381f9003a218c324868b0b5e0d5416c8c6506561f3441589b316de13c420889d280570b9c0154083803a3512004c3550696007442387ff03a20a3409e8cb7020a1e84034817902ba020c0048217067904160ad810502f201940358403161e047a09ec28d196e2bb437940b386aa03dc59140ad803a312203cc0db09720d5c420843c803b02cc00e882d0c0a005c059801d00f200640568ad907fa1944212813d0d4a20aa09ec605002e02cc03c801d003202b456c83fd0ca2089c22f81f10c9204f406580911072217c421413d88be0b9c0c140b38c0a005c03c8019027a14c4059868d027e032c42c82db071606b40eb824b033e2132125c605002e01e400c813d0a6202cc346813f0196216416d838b003a075c1c1819d03c6029403f8581197d075e302801700f20064059868d027e0b443ff828b178d04fe3028017027e135454b80790166075c259813d0aea00643468c210bd2092c426858104b5092e03c80b303ae12cc302801705be21320ebc079027a02442da8605002e04fc26a801901661a34324865f0fae1dfc0eb81ad036e0e2c16f8a971099075e00c807901661a344d7413f80f204f400c80b30d1a19243028017095604fc06580910b6a246209fc39d09561a3432480db018629f45e682db0eb216644b487b303f20e2c3728382827b006403c80b30d1a19243028017003a0ed4323847f027a2a5c09f81b7033f12cc2398117135e1d8c697413d876a006403c80b30d1a1924302801701960a2c09e82ad027f11cc426811705be096c69785e91a2d04f630280170166006403c868d05a22f1c3ff40b38c0a005c05984d507fa191c1da8605002e02cc26a864107fa191c2bd813d094e132c25f849b0ae22b64113801900f2007409f809105b6032c64d8488827f14c42da860b16ea1fcc3e687d30b0e11ac08b875f12ea1e2458b845b08b2151411884f7085a178a09ec4470c8a0ebc1e4841b08c2067c28f40b380f202cc125813c818716d41ce80db040604fc061863d0c722ecc677413f840616d43ae87590e2225a431d8cee827b02cc1ce8605002e11c403c82270032196c00e809105b604f409f80cb0cfa036c3ff86d70ea61d743af8d910e2235a45ca81d703e22132059c2270166071e0e383f2851700740f8812c849b036c1958302816702cc0658605002e093443086a510fd093641c884d12020e7c18540b3849a11c4217822700f20064324864101660ac45b0859919ed09362bd858110fe16042b88471044e01e43028017073a093406d88730fe60a2c16d813f0cfa21340eb87fe8517036c298839d040616d4501863d145d093603c80cb0122092e2da8888844f01e4302801710160f3c093820788060784171413f8c0a005c16d84ee827b181400b809105b619f44e580ca80f304f456c88850c0a005c09e813f0a7601e400e86c7080e19442388226827b04fc03c8605002e007422f83fd0ca2081c12586c701aa0e74408824d0f661e343ad813c849b07e4101830b0195092e42480d51349081e302801700f2081c03c8605002e0ff4328845f027e089e212824a840f219c3528884827f01e43028017003a190409f857b0c8e006422f83fd044e19444128849104622143aa811703e220e43b480cb0e221ab438e80db086a1f1c1f9813100920dac1b483530b7904fe30280791282098c43080b38c0a005c00e884310fe0ed40f88ad905be117c1fe8651022e1d5406a876901661ab40228131049a32fc0d6813385720e2203cc605002e007400c80790266194409f8207108611bc1318861036e035443f81f1022e13c45b64263976e0ce433642078c82209209fc605002e04cc328801907a22212099c605002e01e400c801d0c8204cc42489411046240c2bd84690562045c4428d2f03e220e416f82b50ed2032c10386ad0e3a1f1c0d681bb02622b442dd8ca7019232aa099c079027e21fc1da8b650b9210fa03cc0790266181400b84d5027e098c26b866e84c719bc2df866c827f181400b801d0c82160416f89c30c220ad4103879f0be504ce30280170a6204cc00c88850b020b7c2788575063a2aaa03cc133003201e41e6888480f310bc00e828b0c0a04cc3b3807882670074424882d15b204cc217847e82670074370883e80bf18045cc8520803b181400b801d0af619046028647104a1044158805f110a190400e857b0c8e10441588c0516c21664113801908be181432881250d1a1924255865f0f9a1f5c3af89b30efe35a425586490d1a13c458e8a2b0a2604cc62683590ab5017e16f82b5040e18bc402813f148500763208605003a160400b8ad905be017c20887dd100a0b7c65f8207009e10841e5860318d9017e00e8ad908220b7c2c0805f071204fc521825a80bf007456c841105be))) (q (q (ReplayFast.packedGroup 6 0x30c06d847111c60b9c03c810503b214dc2f284c30ffe0d741a5864f12fa16a419987c306620bb4386814b02aa07ac0be86d90d36015433280470d3d025e2ea870f0e1a1d6c4b480970a9507ce38181f2845b0074649422b850a2322114c25504ae1852104c1df071507ce5cd801d023e133457241a988ea0b920b8c3311886094c19a4169859a0e02081c88510fe002c43d41018d1603ee15888828023004444140e988060d0a008c8710032040443d801d017e024400887ff0caa040c603830b10fe07e40748885069e03ea074c675006a040c080830d16aa007405f80e90d1e194a074c103180e21fc18581f900221ffc32a809101d200741ad80be820700443ff86550cea00d4416810110f6007405f8103110a0c2c0b4846f0d1e05c41cf866f1202126c08281b706c6273a0b8c30b02e202420b4c09102d205c61158031061905a61cf866f1796334c3fe41038616007405f868b012200443ff834f0caa040443d81f9020608a42a0887e8207040443d809100221ffc00e80bf0d16195433a8035105a03a43b589010bba0412008c675006a20b4080887b012203a400e80bf061a0c2c01881030ed608ac4808011020a2214324868b0bb9040e080887b061a031418581f9180e21fc048801d0f4a02fa080c101136e0c3454b830b02061dac0f98169110a364c337416982e221fc217874d139a20b404880e9003a02fc1ac822d003a1f3c05f4101939a20b400e80bf01221ffc0b482c105860b1443889b702e221fc1c1838b061a04040828209110a08b422889fd035108b61fe83dd003108260ce820903c60d92104c07f03af19041bf41a98fe621cc0628101020604143b581b7096607941d241698c8205a20b8c9b7180e0e7c170876a82d3008400e80bf02d22214048834f01d215dc1fb41698042007405f81579a220d92074c01d017e16642d7866d1109025e31c853d087100d600e8035017d021e1e186f4806b025c09280e9082200d4065808702c900d604b80e900a600d4010815708f6041406f823882af19bc04b41498ca60412074c053004200d404b8c150d9e1e243b9409780423444029801d0822191c31f809711ca03a4090c1df007d025e0748021006a014c04b868b024203dc3ff817101ee077c1164121804200d402980e90822025c06581210042014c19187d30b4e014c01a87890d9d048639a81d3099e03c40a4804d10e103ee345854081d3008420886470ae2014c01a80970196080c0ab4097812216ac6ac405380a603a42088021003a344404b40e980a6104422f80350042007409280cb01d2206c15184f1020a179c3af89a90eee1f8413189470c9201d42558c4d00f61dba074c053051a1042059c5ef0cd102a642581d70cf619ba029c01d017e0084029868b054e192401a85ef01520074323858513ba10942318b5109d621ac057c04f017a34fa054c03508c600842f7868b0c9200d400e85770152126c25c810503a602bc4e9851f0a46102427581a90a0626e41e485af084603dc16b40af806a02a425c810503a6126c010865b0d9622942c485770bde1a2c324842516a221c4275857f01f6358c29340a98aee00842f7868b006a192421780a90d96229417388710afe167c07d88570cbe07e419387cd05b230c418b8c3c815300740ef89d3015206a428183c90926147c21180af071502a60ef801d10d6000403e80a91875014e0108053014f3444158405380a6029c07388de814f014c043c035003a00840ef80870052000c3ff865506c6118c3f184eb10d62c54534408783be191c00e85850a7e02cc0438123017a1a74008807f014e2c540394087810e069c0d080728167077c1048147014e0e2a029c67f0c8d00d6010801d017e00d446d887b1a2210440ef89d31252311c3c9878704ea00fe14a838a806b007405f80b3004200d4472826d1a2211e42034035804202cc01a801d017e00fc4428169052a0e2c68881de807f11e400e80bf06ca19bc33684c500a6274c0908003028a1ffc07482590e9200fa029c479003a02fc0108d1100a5096623c801d13a6051420380c50f361ec20b4c01d017e30143de867e806b11e401a40b380420074059847905161042059c2a7056202cc46d8169094e2fba0b4c0210d96229434586490cb61cd40b488df0b4e0c8c3e687d30faa25d44d987890e9e1b2c45288010bde14c42b98b6f169a344c12c8195832a02720b4c0210d96229432d87351002234c345864910e215fc2f7857701f631945ec87cd082e10344ba89b3154a05a207dc5990b5e0c9c2ac40f591260a0c39a40b380420a9c158868b0c9200740ef803501f6014c09089d307de03a407a8d3f016621ac2758b6f0fbe25e4331849b088e347c28f40fb854e00d417c802105621a2c43d89d3125205c429887ff10b2066a029c64703be00742c28a6101f603a40298147024601f40d4886a80a7014c03e80a90a3e000425f850281f7077c3dc844900a612fc03e80a90a06000201ac64701961fec07d80348563007405f42a7803a02fc146cd1100410a2e688892a84eb007449587fb13a6344c494425b81ea0412125c8190209089e2d684af1a61061e0c387c684430b0c16282750b8a10ec0a6832e84270d4c09bc137020906f625381048317312c28c818b0379081e2338d3283e3076408241d7899a1db20b0c8491592) (ReplayFast.packedGroup 6 0x24fa045c347000e166424d81f3003a18144a588ff05b224fc32485310d9e0e7460787850f1a2f4431e89730eb6042421e80d507c60c5c12a888301021552039c01d11c600741fa8591023e12fc04983e303e601cc152861f0c36022c4238405046a0902045c59903e600744a5835901161ffc327833c825304240f6407380e608ec0c64073803a0af41e788e2800f01cc30d861f080a07cc1fa859103ee08d412382bb003a047c25f8237000e04a442b82a482530f04094823b8d7a20c20fbc405003a10d2039c01d00e61c4c210840480e707cc1fa840500e608d40fb823b031a20cc152857d048328ec19b8856847707cc1fa840500e608d40fb81ff0c460a946d2855d14760eb211ac21f054a04ba0fbc073080a0fd40f9812905be07dc35e851b0c5e15f416982a505721b4a0fbc2df03e60e2441882a50afa087c47884150572001c11b4133803a00841ba84610d7a1074240800080e710141fa81f3003a0f5410b813308961c4c09482df01de01c458280730a3a13fc41d84410c5e0c3c12083d101621182077c1f1071501ce202801d089604a416f87130266164c10b83f5037a03bc03883d3041a10540fb82350c4208ec03986bd016200040d5808c88c30ddc1ba808c88971014061818c888b252c49f80d90c1610fe3c58c228267007447181330c460f5420283f503e600741c581f103be2c1435d87128267001c202818d05be18bc671851b026608da094c129106910d638984218186238a20ac62f049e10740284405803a220a169c8f1054a1f4457082d2868f181423282d884ab09544a541078ffe0d1c06c403186160c3441e8031020d0ec649687ff0762036210ac5b7096201741cc86c4832b0b7c0ec409785ce0b7c0f9801d125a11b41ce821506da025c0ec82d4812f08541018599012e0b9c55c8307068e06521b6c20301be2a0c1a98a22832b18143ff8627045a0b620abc06502f9005e00b88e2822b1f643888042802f005c43840f5846616f203ac2090891005e00b88df080a274a019c5ef0f9a1f544ba89b30e9e254c5b781951699005e00b8573084200d441a8cad086a322c119846b022e1084452840502ae239401988db002e234c40080f5101601d46888415022a08441b6871b0f8d10d600b815711ca14ac00c434584c2003c0ae8344884300cc55388da883711ac57441b392e61d7c6434115822a06cc2798616880b00cc46d842107f9055e00c803311b6055c00b43df9a26084c09b8ce684e30f7c337417f84e21b22019c03310e1059627580e78bd20082019c03311be059445285f7083500ce0bf8421006a10142bf8165114a039c3fc8835195a00ca0bfc035106a05940e388a4806710bc2ae88570dda0e54017803302fd108618d8016880b101420dc0351069101600b80190bde07e40b288a501b61194094811703c72ae468d870682ff11c44728165114a01e406d801702fe259c387875b13dd05fe23880db112605740bf810509360f8c0d6843d00ea26f4550416582ca024400b81e311be0fe62d5888883c720e4438416782ce078a1f7c16709c105e60b384e4820f059c083407182ce01c2036c16700d904160bc810482fb05f4082417f82fe04120bdc17b02090fb623d810487c7130c08241c5838a0412032c065020901a6034810482e705cc08240f181e2041207fc0ff020903f607e810482ef05dc08241d583aa04120e8c1d102090f7e26d810481cb039408240ed81da0412075c0eb020901ae035810487bb136408243db89ba04120aec15d020905d60ba810482b30564082416f82de04120adc15b02090dfe33a837e87a319d432140218d1200821e6c4d100410f262fe802086f30de4010437786ee00821bac37500410dce1b9802087871a1401043b58bf600821d7c5f900410e8e3418020873f1a1c010438f871e13e20b8c34d02e108861a68220812b2e0c4094039807202520cbc1b3032d016e1a6805a8287037c0a142a187960a821b3c3590a850d6e1ab850681eb1fe407a434f86961a8a19ec46519ed010e1958042851b12b414642578cae095a19cc19d0ced0cd62bc84e8865f0d5c1fc425d825e097218ec0ab0dc904262388108862f007469b422d85f208b2181c01d0b9502262e6808885db00742e742e58ca2236a051c0a307d900d63208034802b007400a41298252238a171c81f003a206a142c28515990b66423801d10890b5e47f801d11f50b4626b876c854f03740668614854726cc38f82e9069626744be428d81aa06dc0b6403b807600f4568428b8c9e0ba45bd42858ce20f8c25e4053927e1904029428384ea19d401a893e84eb0d9c010426d880a008209bc0d301b604da131c0d91926259a0f6c2ef00b61ba40f6425d852a0a3a12ccbe3020906060c0810484af168c60b408396261fb45004009824a00240414255869e1ffa11cc4c902090826263810483eb0b4c14a81f5051d0546173834b0b8625f2043c331066609740a8808683a7035c5a340e38406038c55e4055803a10bc02a87070412031416a80df020a074c26182390a4a107447182550ffe05741884255981a20ca11cc4c3092e05ea104c707003a07cc4a5897d0ffe0b9c4b38cef010614dc4714055803a015447141d990de041202ac01d00aa211c0a5c88301870b7c10440558e3e25cc1ce8485003a07cc4a5881f11fe)) (q (ReplayFast.packedGroup 6 0x80c13882af81b21c4c16a8ab8849f19b4337823905d90036006801905f204944bd41e783ce1aac1c14145840612b41b6863d055d0036136801701b200340a28353002a344c3c487af0f1a1d043c787110f0a080c00187ff05ce110c3cd8135018a037c0668019002a15cc2988975137e16ac0d088ff0826093c160861908ce0b2a127c6050b0600542b985310342093c103848d0d7e178a127c92d08be350c6be824e82e70cd44a54145802e05cc136400d802a03641018017034203ec15880bf0aea0b7c17381d906a60db449682cd129616d461184b30f0a1e24006875f0fa6031433386350c9e1ffc1b9899114d202341da802109d6051422f8454859b005406c81a105ce005c16f81d906da0a36056892c83cf0ddc0f3846084fb00d444140f1821e03c2057c1db015d05ce0e8838502e6076213dc5311a1a0e743ae87590dc625a43d9854504fa09ec14642cb92ea2c5c3af871f0a621f04177848d06320c5422c845b0c6a10b428683310e760e8411442bd80ba102c1f241a7834e06740a042bb946a32fa078c22f0651039607880e50f410ae62418bea84d301a43d0411584d2045215bc66d0e5a19ba157c46d0a910876157821c849b1ffc06c892d020e0932112c0d9044a24b2141c2950551078600c894a839b078423b80ae8343005c15b81a1039a0082030c0d5097211c41ce8060839b0e141c181cd0f450876141821c834309b400b81a108c10ade1368017079a200c1e18382855f0f3440182a983e20e1a144c35d06e60c14556428793da1f4c3ab8789023109b600c8882845707c4115424d81b62d6c12642358b4e0d2c338887b078e1f620d5c0910782211a094c7690f521d82091c4c116e904561548b7481671b1c42440a9802a15e405f4015927e02cc1368015025222cc0548941003a00d41438115108502ce43f88df052a005409488b30152250449f8c9b006a210c08b832e80a70f34091401580a602a44a0826d0c9206ac43f893f003a005414387cd136602ca029c26d0356014c4218289037a08d409488b3065602a44a08355050e1f643888967018a24fc1fe8448851304a44598053108606ac136832b05ce02a44a08355125224244b087d3046a0a1e09488b3015225041aa893d15ea3192141c1f106e6293a130c1f106e60e1211ac01d127d06ae11a81aa804f01940c0810502ba056c26f85c1004e098417842438ba20e0a11dc1d104570e2c1c283770ba106ae49f828711be232400e893d015225040f88283006a0ff40de88430a4608ec27581ab070e17441e6868b111e26b411541ab91920a0c1fe81f1037a148c0d582428507075c49481f10152250409488b30696205c141824d10850a0e141841107160ce42e8428791be09ce0f88828815302a446f415782ba055c0be840305120d0a12ac1d5062108f62308388815302a411ac23d127d02a60548053108624fc09488b3046a071c4944241896e01741cb8b87081a1d5c1f2423587fa101a054c0a900a6210c09488b3042619bc24d822581b60902054c05310fe19b409488b3055209a467888d5015208d4337892904aa23241a48129044a22ca12ac4e7050e1f2a121c5d1071509064758bc8847b007418d893c847704a4459832b006a210a0f3c79d03cd08de1cf8524825304a449f421d80420adc19f41a5834a0082035c3dd00d606020acc31102b20232106c1d50119075e1c1838505961af20d0c1e1183504a6094887e82e70b742304129825208341854129803a237c1418843012204a44a08af5136e0c3449480eb06b205cc19e86490dce193c1b987fe82e700743e7893c825321fc4fa8129136e08341708780825305cc0948091003a05de337866d19a609cc1f740c1818204120b9c8df003a0244186830b01d63354106866f04720f6c0b9817719e20e141c58c6b03420abc0eb41298292237c1b28093006a210c232812901aa08741ae87550ec226a44b287e10cde007449e849b157e2d3400c421d81220d9401a86e7006104a633788df046e087404980351086119400e893d012223dc40b849b07da03543368019006217bc08b86e706ba0dc43aa8d1b11921da436f8753069a1c9c0944237803a103c49e421d803a24f42078364841b0874106878081170de404542358cda19bc66982a9047233c2016c291044600b4036421f83be013c230838905be200c1668243047a0f340108b5d0ab10856205821483ef18540a78659188507b61af85c518120e920e5c94500c715e449f402780c60fd41f48027043504ce01a894a8117097c19f407393ea2a1a02ac04f080500960ad817a800f0f340104001803a238c00380d9003a00041fa81f311060b7c07788771609001e0f9801d12960004181893f062e001c2cc849b06aa080c2ba8afc8003001c00e800111c6022c012893f00aa0362000c493000204cc0104001803a12fc496842507c6124c0f9894b000e187403983b501b20b9c0c1845f0002072c1a34133897e124c1d181ed031a20cc09941ed87aa07cc1fa82a501160632084c11d0c6d022e00e81f31296001c24d85cd0606124c25f83e3125a042406c8073004a022c099410986b2037c4b3870f0eb610da02ac01d097e01544964025804a022e0618404804b0be400e802510ee1fea012c073003a022c44182df0afa087c65180250829022e00e808b0aea) (ReplayFast.packedGroup 6 0x3302015c32b006a02ca011c02310ee02b402d8883006200343458015004618140e580170b560364015820306aa0b9c23b8a7319de03146a187b8815b016c01880230c0a072c40f88ff015a21dc06c40ad8062104c006868b0c9200542d5820306aa14b41738a5314e6315431c85330a6a1f343e98cef05860b144d987890bbe15341cc83a11362162c34b849f018d016e011894b085e00c430281cb103e23fc00680150b56220c43b80d901c6080c10982e7015a016c423871301a60c04094870d12d2151c31c846b022e116202dc475002e0b9c21782130c0a077c23b80030a3e148c3ff84eb00b60c1c062844e80b70d8c32a87070e1a1c7c4d986f900b6223c340860d050102b621780ac81c700c4209800d002a1d1406c40d58d1e26ec5154023802a00c44968023001a192434580d501b216ac07183590972294c2a087d303f21d5c3c48da10231038e0118015006224b400686490d162cf406ac20306aa1502011c00d002e252c00a80310b5624b436787890f5e315c3c2897514921e343ad871f0a6217bc1ce86050396207c47f88830462038c17c89b512f6008c37380d508e20d743588d19087a1ffc31e8635096e0d3412b80ef829e0cca071c031002a003449685ab0d9e1e144ba8a490462220c00b878f0e2226cc38f85310bde207c47f80d904060b9c15780030ffe041c32a879b06c6114c19982f301be03843408427031e1a62015c031001a1a2c00a80d90e2600aa050c015006215cc00685ef0d1616ac3c287ab0f9a331413c8c64806302fc05080110142007440e80150142038c018800d0c9205140c68125068e15d41b3801105be03ba0a2c18d003a211c050801101c6030a018c0e3014204340f98945005200d41b2803101c60522098c34d04520342071c0bf01420034071868d0c9200542da801d10ee24b419287d30f12007443b892d18ba0052075c38b0706075420140e381c60034050810d0976093c07d82df07160e0c358819d06fe01fc0b340e381c600d44a240e3803a049405082f912f502861588015014203ac07d89450cb612ec07180c301b2003432d835309661112075c2b1026203ac0864131821a0ac400a894503e603640a280a081d70a344a240a1897602840f880bf182203ea050c0d9014204341aa800d002a1a3421f8a0e8143093c05f40638412125c0bd400d802e003403180a10021018e03180d8814b045c098406380c603ac05281a1002a0d5c63480d306ae0ac4131870f0d4e06420b9c16f068503fe07f87a081d7003400b80eb070a071412140eb86ee1744075414d85b603aa031c17701b21bac00b81f504fa003400b81e1014a0d5c1748035014a193c00b800d052a068425980150b4e34c43eb877f0faa1d3c3e6871f0d22196c40f806302e6104c14e860f0bd205341c48021035a14520a6c35d08c20ccc047814d058d07d60f380be83c303dc3ff4177801a005c11d80eb052a20b2052c1e102ed028609782950da60e2c1b98461063a0284052825d0b2607d20f0c00d039f201c008417782ee078400680190bad05de0fb800d002e05dc0d08015039e09b40fe80190e2507f606c86d306e61ffc6ae8a0083ef005c13a826c83db0a540ec417984721efa0bbc017001a05e40bb888482f30adc0bbc29501d504364a5801d128d03f6005801481f3071410640c7816e1242056c65b067619ba002c00501f21f22006c0150342005c006810d015a03f405f801102ee05e4375834d0032031a09ac1350f2a2a92063c1b70ae616ac29888ff103e252c34884510966193c17787cd0fb21f5467289750dc61d3c0fe820512a6031c3c881ed0d2e158c0a6843a82f3004407582dd100611840e2838481fb005c086801101fa05de3ff83730aa903f6086801d002a068400b8531001a181416c80ad1296004416f80eb01fa24b413d8359096606dc2da864f0cce1f6437180c70f9a1f4c3c487d505c60b5c0bb857500460fec10a854503fa0e5413381f70bd22c9c14483d502f10a2600a860505ae0b8c00e894b06b212cc2da864f0cce1f340db87d90dc6031c2ba853100461f5410a87d30f120fec0fe81f70bd21f5c3bf82a50c5a1024165850083ef25d438f82ef0a62095c2b4831503ed09ee086801d002a0684302800d05b202b44a5801700220b7c07580fd125a09ec1e583d502f20ae213dc10d003a00540d08605001a0b64056894b002e004416f80eb0a620d6425985b50c9e199c3e6897301fa24b43e987890aea15141ca826704f617a4593811f09260a24010429985de1714190427b8aea25d454e42678906111a0bbc473034103f61ac85b50c9e0182075c3830716075423040ad821a068400880eb015a05dc00c8876815b005c08680eb001a1bac0d08015015a0b7c049838b0706118405282bb0ae209ea075ccd30cda093c14c89f5061a03ac07e83d2834b0b7c1b983870682075419f81a502b2099c189410d84da0054006810d0032038e06c894b0e26038a164c0d912961c4c55e410d801a068400a810d00320b2405f85ab01b2080c38988470e020f7a164c0d906a6080c2988605003a0b5c16c87130d9a15d40118137036e0b9c164862b0a5e1c1c024897312ea3144190410d802a068400b800d01b2080c08680bf00320b32086c0d9003a02b404b82af05aa24b450b810c859b0364689878f0e22)))) (q (q (q (ReplayFast.packedGroup 6 0x17e2ab8008808b1564004403b8abe0022019c5610011009e2e68008804715f400440158b920022007c49b02be06f2006c3730439002e29d80098012003c06c803b006a008c158800b11aa212c006804519f1003601182d0801700541588573001a009c34785310016008c02f806100e619240cc85a70065017e1588045801a009c347800b08d213c40c8811702fd00ee00780d9004600ec2eb894a8077003400580270d1a12cc0cc87cd0fb21f5c4d987110efe010c01d8847008a2d5c3ff4045802e008c07b403d88ce283201dc00d004e2da4158400f80460bda005c017007a008c00a800b11de23fc16b81391206169c00a8035106e0e441c68027001e11cc622400b808a002a007c01d0151002e03c8125004e008c006800905ee0364005894b021a221467f868f01222f1c093400b804e00343468015004601e400482f701b20cac00582b1017e0b8c02f8345012e003c0e281d5010a0234201831704be05741a1400f85b6003c035821704ca0a44032817501d1002e00a8531065615cc005803b17da26fa005c32b0016009a02fc7ff06c60d2c2c780b5093e138c15185d30f9a017a035c00f00d6082408f409180460a540754085838a07542e88403011a097c0b9829080f301e4013800d1a220b6203cc035004601e2022c271007a008c337884b008901e60f6888280e7207c01a87ea80c304cc424403d885e002600480278046009c01e8061125e19bc42581a880c300f40138023125a0244065800d002e0b9400e880f002a196c042868b10f6066c4628be90af20ba433887cd0faa1c7c4d9874f109d00f6011801500c20244039803d019602cc15880db11e900f6039802300c20244065800d002e00f400a86490562169c03c80df09720a1a03cc09103e200fc096882c80e700d4030c03d004601e4039872900c101ce03c807300f200f44da871280f3005c01180788107077c44185d9068a100c072806501821caa01ec03d006a008c01e801700f3077c041403d802e008c01e82730046009c00b803d03e2027401f80790ffe008c04880cb001a0054158882d020208d2007c18102f601a40ad815d001e1e82052c65d0171027600b803d03e2008c041c03f110501e60118017007a07c401f82b7110901ce011888300e6211c00a809d017e0d1c1ce8078807b008c00b803d0cfa075c0558828807b00f43ff406181b202444a5884b0bda19ba01ec015010612e403080d901be25f41a787070b4216cc38f828b007901861a8800d0caa005401181ab0022018400b80230b320292041c015004602cc0568349172a1c3c3ad812a807b0ba41a4800d0caa008c1b1808301a20a7c01e40ad839e0362052c12f052a1b4c18e838a807b07ac0434031823620ba013c03d10e200f413e803d105a008c0528885004e220c17b83fd019602740de81f10062147a052c47511aa0454339409d802a00341ab804312fe0c8a049c365129500f601e803511c600f40118120807b009c011803d002e0bdc06c836519fe008c0cd87ff001a00541b18b0302c100f60138023001a00542d3868b002e0a5417b80d901261c4c33e812705ce202c33885730bde216c21887cd0faa00f414d871f13661d3c2a8809c8127008c06c80930696066c3ff40a1868a025c0bd818102b609a204bc0ed01fd024e0118027001a1a2c00a83230f9a1f64388819b01b225cc01d89b30e3e003401187ff117e0542013c0fb0562238c05f80c3017e009c158887705c603644238c93004607fc00a85750a620b9c0068649004611ac08b8c8b19f608c402d828306ba0dec54087190e0e1e143a589ff0ace17d427a405b86ae163458383e0804f02fc15881f31295002600680091a2203ea004c05b0011002e2398413002a15e42d3800d0d1a192401185310bde315c01989b917b21edc3d6865f0d5a1e1c2858cc505fe0292004c027002a24b40058023002a14c40048073900e0362004c015125a0e74006802709560024423881f11fe1a34324802305f20b541738a7d179a1d4c3ae85a10b660bcc4c98711084e06141574027804e016e1588d11001901161ed8178804f24b4004884708de252c0138045017d00b6046825f0685009e0118810801300b432d8009020603ea004c02d002a002415885a7001a005c01182950d1a192432d83c101b214c42b980fd101e00cc0cc8c6503a22fa42ec840300ca009c2cb8814801300b449680230782036417384ab103e23fc006868d0c92005c00a853100b602fc004846d073a2a2c397899f0de216842d987d308521e240c287b280b70054298800d0d1a192401185a70ae600cc192402d80460f0406c800d002e0054233802d01f61fcc43d868f073a03dc3ff82e70caa0d8c21284f116ae035453387df093a2594377826f0dad00b6006802d014e24b2016c00d014e00b2022c0150a620e742ba800d0bde104c61b402d802a0e742ba8531002e008c14a83c101b2252c01680bf0b0607b406f84ad150a0eec3ac804512d22652016c023002e0a541e080d9002a025c2e383d7054207b4369803f03b61a840164031888e0f9c5f54023801a005c018805b0022008c324868b015a02844d987471699008e02d8011004602b404983fd1aca101c0394093802a00c4011805b015a00d405983f9012502b60068d110061016e06c80150406003401885ab0e16) (ReplayFast.packedGroup 6 0x1cf43a787c5189e081c03b801b01d216c43c8803c80a303fc2bb813508ce0494209860500a21ed403b805500d20d741bb84611006013c0ed800500d6019c2878a7707b2107c03880b080d7047408540698aee104c3da8077026a01a42f4802109d6143c28b84a1096206c42ce40698f6a1c943cc81350ace15b43078633062a16c40b84067894212c42ce406588ce013400a812901b2009c01987ff05d203fc0838013024a15dc1d8842f026a01943bb87830ef61d7c388873d0f8a259c1808207018a03740fc839501d229c405683d9023d019617484130aee23fc40f80510e361ed4387812100ee259c18080dd019a07ec34d83f100ab1e4450c841880a315dc09a84130e821d4462782070f8a006c07484b112a210640d8804b0d5e1acc20085c50586094c2f8807704660aac3db404d8026009c06c801512960134028805508a10146026894b0d2201443ff87bb00ab1f343e987d50fae25d439e87570e9e1dfc23384b30d2204942098577103e146428784190362268c627820709da2a9400d80e9009616b4357829d080101364a5802d0b5e0d5434884130aee220c02687ff0aa6193c3e687d700c22abc3af877f0be217ac1628467024a23fc40f818b093e12bc2ce8a77023a116a016c02d110501461b9838501162012026c1d106e605a41c082dd02b1004e06c8847002603fc094813706a606dc3898044809303641738713108e23fc40f81570a5e2b5438381110092011c4b9829906421a6c18f81fb03dd01161738c8880670dcc336866f161e0272009c02712961a4406c86cd108e104c38980330026220a019c35b0ef21402009c713004e1b34423857711fe207c0198211129603641aa8691108e23fc40f87d70e1e089c62f81570ba6074c00940338e261b3442380270aee23fc40f80330ffe08444a5864f01b20d2c17387130d22211c47f881f0e361c943eb870f0b52089c62f8c7502ae174c18084d310121b740f48138806700541b9803304b203f2020c20107d500f602586af0d66100408e81c280671c5c14a81030436019c0348393007500b614a810303a21764230804f00ca0914159828e804f00b44a2801503ce036442386cd1296009c1ab80d3036e153a013c8831296036400a8945029a0d54423822d00460b7c0d287ff0c9e009c019870712c21d7c3e98041007a0932020c8470b32199c28482fa807b0b7c3148115075e011407580ed00ea047c05583e9089900ce011894b01b200544a2814d06aa211c11683f3157a098c33581f9018a03cc03a802f820202ac01940278c9e008c06c8355128a211c11686b50cd6014401389610fa619843318599093618a422683af00ea02aa013c64f01b20d5447f881f157a098c2e9820103f620245a385b90f9a1f644b986ad0532045c0dd4025804e009200acd11002a00b60718944802b344400a894b01b200b4255868d06aa1cbc3ec871108da251401787d30eae2cec3eb877f0f9a26cc4ba871f0c9223fc40f888300460b7c01e80df028a17fc5588c6103f208040fd8639072e091c30a822f0bea15ba01ec2e7024a01ec09d803d0ffe0d8c17a833302861a641008306807b0744095838100aa32fa017c847045a319a016c015085e220c012c02905be00b200ac025110634440148023002a046416f863107d20ad2012c883004a24b2016c1030052008c017402581b2009401685ef0d1e252c3248199082615dc3e6806113660a5414b402d80520b7c01280d912961924346819909661f343eb89b30efe00f2012c02503da074412d81d9070a200c16e81a7034601340bd810507ba01ba012c0d90e260094020868f0bde1c4c4a58649082615dc01680618b5e0d545ec402d85ce15dc209864911fe207c34785ef005a1ffc1a580b506c633445ec8073095e1f9c38e8727014a1f1a016c103052a00b41a28387012e100c035806501a900b608180f9005a05bc40640258e260364012804192960ab44234025804600a438980d905ce009c4a586490d1a0d540288061008200943ff404186aa211c47f881f06c601cc271804102ad01ce3468da7144e31d2020c0c901ae0d8c1aa868d0c92138c0208b470f9a1f6436c871f032e2e92030c49b07ba08241e2811f03f203ca028c0c5012e055c03c8961115a0112012c44d00e6014408f80f304d603ac07c802480a3057412a8062804f0b7c01380c70206086c030822300ca0acc028824882af098c42341518fb625f20a2c3570fe904fe36a81be8273055417541338b2a2bda098c36308c610941a980df1b0a1fc4383870f02361c7c3ad8c8f026104be381809d0cd904b6659827e805f009c017412b86de05a2048c3e3012104a6336809d047219ba090c19306c2061c28b409182ba055c016c1d5038a100c016402f812200bc10d4023804600a203ac48300e903c638e80f080c705740318498810b02144144009843e002208ccb65001104565168008821b04fc00440f381e60022081c32700110406181800881ff14fc00440fd96d60022005c00b07710226044800881f7274c00440eb9a4a0022074c00b074d03965e5800881c72ffc00440d584ee0022063c5050011030e5f98008818328a400440b994260022056cbbb001102ae52f800881531c14004409d98e60022048c1c900110236549800880f3083c004407387520022030c3ab0011)) (q (ReplayFast.packedGroup 6 0x67c3b4871d01360a62005c945108e002c06c800503e6252c235805b05be220a005c0d9128a002c423822d0006007c1268003003e1ffc06c8005128a07cc4a5800b06aa211c116811708d6004c0ab87f10e1e0d841af80158d4e00e2009c8830046211c08b894503e6252c06c822d11fe207c06b80c9001e1c1c3e682c9168e07e40fd87e901862024349802f0ce212142d2400f92e61d7c0d985a908b2116c118842b09fa20243ba400b928a02244414003800a002c0ef80d900260054007801b129604b42f786051106000c3ff865506c600a449680df007a0114211885109d61a043ef851f12ca126c21b404585ba01143f2403d81be0d8c32a85770bde0b9c47f881f08be10943f1813509ee00f402387070ea601041f58b8703f61fdc30a814f0e46046c05d404792ea01ba022c07f00fa0dfa01ec42501be0d4c1738add096e04c2014c12d03be11dc23a81cd0846147a00dc0d906a615dc2f78125103e192434589c90b5e01843e689c5082e10344d982c3169a0dac0e08029103e1a2c32489c90f9a26cc5a685bb06d617bc33c87d90dc61f4c1a982e711fe11dc00d849b099612fc08f858715b6122c24786ff02d614e406e8a36801f004c07f894b0d160d5c32482e7001e00a610c892c801f220c081829501fe252c34586490bde23fc23b80290ffe0d8c10587e70fbe1c74393897901a2317c632800f1aa209442cc80b901820a4c0f280a9010e01b41198cb103b900a6081829503be17641ae8403169a013c0ee87e701e2091200ac0050016052c4a2401383be05244a58649002a17bc3458577002627241aa85af0f9a27144d982c11531004e0a4894b002a1a2c32481df11060a5408185d901060d743ff8b4d06961f9c3ef872712f203440098c64802b25140ca888280170014005812f1295002e44180d90e26211c002800b035a07c406983570089002e389884701b20014005868b0076005416a802700521ffc042809101f900ee2f7804317561c1a00ac68b0bde211c08b846b1a36253c3e689c90075002e06c8713108e23fc40f800b00860d5c383870f0d4e1d7c069811708d60f8420d81b308b206bc00a8369008e08c42168528801702fc16f864901b20b9c389884711fe207c002800b06aa00f449682d5068e0fcc383870f0e1a25cc38f875b0df2285402587ff06c628fc02485a906660bd40888155027e1a6436e8057013208042d2828080970fcc38786a70e0e25cc17382a906ba100c0408b3f0f86023c653811301e900f605f800b06aa23fc40f811708d600f43ff836306fa28fc3f880b70e2a1c6c06b87210ea20bd422c845b085613ec34c403d837a0b7c154835d08061fc420e80c5022a018c080403b91fe10bc0de80a10ffe0d2c62f8284805303644e483550fb21c44131402782a23342012c47704b606f4304400183be008c0148001149d007e002826080030b7c230841d022a18bc0008236803717bc32485af06aa018463284090f9a149c4d98b70802b06d45d340138b3204f2005c02303da0092002c04d002a04a406c802700661ffc17480ff020e004c441803d08ce00142178495134623f423e875309d602bc4ba846101ce01ba002c0330ffe03fc2bb813508ce220c094841311fe207c496801f00ca001404781b908c2002c288805f0eed002e1628577026a0ba420984eb09da00842f4800b0f321c943da870f0ace15b430986330a720c542d8804101dd002e0dc8059058a104c2bb86a90e82027c0b6820700360bf407485b105021bdc30940058aee104c09a806508ce01ac092860500ce002c3cc87b50df60f6402e85b1083e01a401d839b00960ddc2308803009e076c058800500e100ee2d882070e7a0af200fc92d00661ffc07f8577026a119c09482e9024a104c47f881f00a201cc01d87770f061dec3af87110dc61bf439e87c5189e081c1ca801f00aa03a4162805903720f642d8828102da07e406280ad14e2047a039c46700d60ba41ae8461011e019c38d870f077a03745a7406b86c201aa025c40107e21abc0258c4f0e721d7c03785e90c1a008414084eb03f6115c34d406f8aee0afc68d4069858617c4309400b80ce1c3c2bb81350082119c209857700d21ce4627800b0e66012a034c75f02c608cc1188319071d010606e804080cf15dc09a846708261d043a88c4f040e1f1400d804b01d21abc35985b10b8a01ac20082c304a617c411986c30f56184a032c467094212c428483ff0e6e002c39c805f8ebe25d422a845b0c720b3a01dc0330ffe03fc2bb813508ce04a4174841300a200ec38d87250f6a1c3c09a82e911fe207c4b3830101ba03340fd869b0d2e088402f81b90a2213ac2768021054e17a42d8861280bf171403583bc807724b401987ff01fe15dc09a8467110604a4092841311fe207c35487410ea2313c10387c500360e5407483d900ba01540dc851102da13ac062802114e2027408f803b00be0f2411f87dc80ab012c35985c500d60fc41de82c304a617c411986c10e31014623388ff103e128425883ff0e6e002c3a18711194a259c0fd82a6807b220c02680150252036401380330ffe0ba407f80130aee23fc40f806508ce00f421789a308fa1d643ab875b015e1d3c3bd846100aa01a201ec0330ffe03fc2bb813508ce220c0948125082623fc40f892d00a21ddc3bd877d0ebe) (ReplayFast.packedGroup 4 0xc2009c42501be0b9c6c28add0e0e129425b875f0da20052007c463084a16bc25c803704822acc60c87610c9619340848af68013000430281df08ee220c00481cd028e02f40298850801b000400382e701fe252c1ab800d125a037c25c842508c610dc0c187530eae25d403787d301ee1ffc32789970c0e2aca006c1df1106073414a823c800f0b9c0ef88ff103e05244a580010c0a15dc01683550b5e003c496842508c6220c004800d0ffe193c09a80131566128c25a859b0ee200543b487610eca1c4438e89650dde1d2c3a78aeb087207e41df811b0d6e054c003822f04661594122859d05821cc2003c32907660d742f480070e1100560998c388027118c2128125018a03840678141021e2bdc67d87610eca14e44bc873f0d2a199c3578433076d003e0ef802480030004441400b908e0364007800b125a004c4a580ff06a6071a009c847001624b400784b90449002e06c8847001e002c001800508d6045c0498043065e1c1c1ae875f1a36059422d400f81b2211c00280030292007c4a587ff0696003c0e3892c801f00140a4894b01b2000c00f87ff06960b9c389800b0aee211c47f881f085e045c2358c8b046608ac2d78135001e055c3f88ad30e1e062400a400f991608c4235864f0696035c064800f0d361b2439c87cd0cce))) (q (q (ReplayFast.packedGroup 3 0x32c01d800303e200fc416800303e200fc07f8885000e1a2c00080cb000607c401f832b001221ec06d802700090026000800307fa03ec4168001003a000c1fe800901f603fc00380cb00762212004c1f1037a148c28f80a3030205f4076845d068a092a003c2b10001001613981268007029c000c00b0006036447f881f000a0b9c00380010aee00341a98009125a037c2128463001e252c01987ff026a004c3838753060e010421b8b8703f612942cd814f0c2a1dc408d80150d6e1d82009c35308c615dc09a8013084a037c3af897500de2bdc25485e90be2047418c84eb004202542b584610eba14e404787110082) (ReplayFast.packedGroup 2 0x1c2f7800100060014004800b01f6117c065814906a604dc08681f906121c1c08b8d1a801700040658885021a03ec0fc8cff08be0ff4497811701b6078a004c005000e15dc00080cb0c921a2c1aa85af13920fdc19687cc800b00040018009105a0004001800901fe0014442400982060432002c0070002)) (q (ReplayFast.packedGroup 1 0x17bc0028009016627243e687d9105a1c4408680fb03f2117c0238abc801300040658003001200ac00380030bde0024005800d025a19bc0728122801b) (ReplayFast.packedGroup 0 0xb800100220234000c0010032000c01a8000800700040658003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h32 h36 h43 h51 h58 h60 h92 h94 h100 h122 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3909 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z881,(R u37 (R u7 Z1974 7) 37),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z322 71),(R Z3995 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1102,(R (R Z2273 u100 100) u107 107),(R Z3237 u59 59)⟩,⟨⟨Z485,(R Z4098 u60 60),Z485,Z485⟩,(R Z1310 u58 58),(R Z2430 u107 107),Z3540⟩,⟨(R Z704 u94 94),(R (R Z1653 u92 92) u94 94),Z2691,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3934 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R Z2059 u100 100),Z2897⟩,⟨⟨(R u71 Z362 71),Z4016,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),Z2333,Z3327⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4129,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R (R u27 Z1363 27) u59 59),Z2476,Z3591⟩,⟨(R u71 Z742 71),(R u36 Z1728 36),Z2758,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1012,Z2156,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u65 Z424 65),Z4052,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,Z2358,Z3397⟩,⟨⟨(R Z593 u92 92),Z4156,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2551,Z3658⟩,⟨(R Z783 u32 32),(R u37 Z1880 37),Z2783,Z3840⟩⟩,⟨⟨⟨Z284,Z3974,Z284,Z284⟩,Z1054,(R u43 Z2224 43),(R Z3180 u58 58)⟩,⟨⟨Z460,(R Z4075 u32 32),Z460,Z460⟩,Z1227,Z2377,Z3456⟩,⟨Z644,(R u27 Z1565 27),(R Z2593 u122 122),Z3718⟩,⟨Z804,(R u37 Z1912 37),Z2802,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u20 20),Z2011,Z2862⟩,⟨⟨(R u71 Z331 71),Z3999,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R u37 Z2285 37),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z489,Z4102,Z489,Z489⟩,(R Z1314 u58 58),Z2438,Z3564⟩,⟨(R u7 Z713 7),(R (R Z1657 u92 92) u128 128),(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,(R u57 Z2074 57),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z367 71),Z4021,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),Z2340,Z3337⟩,⟨⟨Z549,Z4134,Z549,Z549⟩,(R (R u27 Z1367 27) u59 59),(R Z2484 u128 128),Z3601⟩,⟨(R u71 Z749 71),Z1755,Z2765,Z3823⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3958,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1019,(R (R Z2166 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨Z443,Z4059,Z443,Z443⟩,Z1209,Z2365,Z3432⟩,⟨⟨(R Z598 u92 92),Z4164,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1506,(R Z2565 u58 58),Z3666⟩,⟨Z790,(R u101 Z1891 101),Z2790,Z3866⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,Z1062,(R u43 Z2230 43),(R Z3184 u58 58)⟩,⟨⟨Z470,Z4082,Z470,Z470⟩,(R u57 Z1242 57),Z2381,Z3469⟩,⟨Z659,(R u27 Z1571 27),(R (R u51 Z2616 51) u59 59),Z3724⟩,⟨(R u1 Z817 1),(R u101 Z1933 101),Z2806,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z2027,Z2881⟩,⟨⟨(R u7 Z335 7),Z4006,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1124 u94 94),Z2299,Z3278⟩,⟨⟨(R u27 Z496 27),Z4119,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2457,Z3570⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u51 (R u27 Z932 27) 51),Z2122,(R Z2911 u128 128)⟩,⟨⟨Z386,Z4027,Z386,Z386⟩,(R u71 Z1165 71),Z2344,Z3352⟩,⟨⟨Z569,Z4139,Z569,Z569⟩,Z1469,(R u57 (R u51 Z2490 51) 57),Z3613⟩,⟨Z762,(R Z1762 u100 100),Z2769,Z3829⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3962,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1023,(R u43 Z2174 43),(R u57 Z3116 57)⟩,⟨⟨Z451,Z4064,Z451,Z451⟩,Z1217,Z2369,Z3437⟩,⟨Z609,Z1510,Z2580,Z3675⟩,⟨Z796,(R u101 Z1898 101),Z2794,Z3875⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z3984 u20 20) u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1075 u69 69),(R u36 Z2238 36),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u57 (R u27 Z1250 27) 57),(R u43 Z2388 43),Z3488⟩,⟨Z682,Z1582,Z2647,Z3754⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R u51 Z2813 51),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z2031,Z2885⟩,⟨⟨(R u7 Z342 7),Z4011,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R u43 Z506 43),Z4125,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u27 Z1349 27),Z2461,Z3577⟩,⟨(R u71 Z733 71),(R u36 Z1724 36),Z2753,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4032,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2348,Z3384⟩,⟨⟨Z577,Z4151,Z577,Z577⟩,Z1473,(R u57 (R u51 Z2503 51) 57),Z3652⟩,⟨Z773,(R u36 (R Z1843 u35 35) 36),Z2773,Z3833⟩⟩,⟨⟨⟨Z261,Z3969,Z261,Z261⟩,Z1041,(R (R u43 (R Z2194 u35 35) 43) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z455,(R Z4069 u32 32),Z455,Z455⟩,Z1222,Z2373,Z3445⟩,⟨Z628,Z1520,(R (R Z2589 u113 113) u122 122),Z3712⟩,⟨Z800,Z1905,Z2798,Z3879⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3989 u20 20),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1087,Z2265,(R Z3232 u59 59)⟩,⟨⟨Z481,Z4092,Z481,Z481⟩,Z1288,(R u43 Z2395 43),Z3531⟩,⟨(R Z699 u94 94),Z1594,(R u36 Z2659 36),Z3759⟩,⟨Z864,(R u101 Z1941 101),Z2834,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3910 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,Z882,(R u101 (R u71 Z1988 71) 101),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z327 71),(R (R Z3996 u20 20) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,(R (R Z2274 u100 100) u107 107),(R u123 Z3255 123)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,(R Z1311 u58 58),(R Z2434 u107 107),Z3543⟩,⟨Z705,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2694 u100 100) u115 115),Z3764⟩⟩,⟨⟨⟨Z61,Z3935,Z61,Z61⟩,Z907,(R Z2060 u100 100),Z2898⟩,⟨⟨(R u71 Z364 71),Z4018,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1145 7),Z2335,Z3333⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4130,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R (R u27 Z1364 27) u59 59),Z2479,Z3593⟩,⟨(R u71 Z745 71),Z1729,Z2760,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1015,Z2158,(R u123 (R (R (R Z3050 u91 91) u107 107) u115 115) 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4055,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1186,Z2359,Z3403⟩,⟨⟨(R Z595 u92 92),Z4157,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1497 u94 94) u125 125),Z2560,Z3660⟩,⟨Z785,(R u37 (R Z1888 u5 5) 37),Z2784,Z3841⟩⟩,⟨⟨⟨Z285,Z3976,Z285,Z285⟩,Z1056,(R u43 (R u36 Z2225 36) 43),(R Z3181 u58 58)⟩,⟨⟨Z462,(R (R Z4076 u32 32) u60 60),Z462,Z462⟩,Z1228,Z2378,Z3458⟩,⟨(R Z647 u69 69),(R u27 Z1566 27),(R u51 Z2601 51),Z3719⟩,⟨Z806,(R u37 Z1913 37),Z2803,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,(R u36 Z2022 36),Z2867⟩,⟨⟨(R u71 Z332 71),Z4001,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1114,(R u37 Z2287 37),Z3266⟩,⟨⟨Z490,Z4114,Z490,Z490⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2439,Z3566⟩,⟨(R u7 Z714 7),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,(R u57 (R u43 Z2076 43) 57),Z2908⟩,⟨⟨(R u71 Z368 71),Z4023,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1151,Z2341,Z3338⟩,⟨⟨Z552,Z4136,Z552,Z552⟩,(R u27 Z1397 27),(R Z2485 u128 128),Z3602⟩,⟨(R u71 Z751 71),Z1758,Z2766,Z3826⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3959,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1020 u92 92),(R (R Z2167 u105 105) u122 122),(R u57 Z3110 57)⟩,⟨⟨Z444,Z4061,Z444,Z444⟩,Z1210,Z2366,Z3433⟩,⟨⟨Z599,(R Z4165 u60 60),Z599,Z599⟩,Z1507,(R Z2566 u58 58),Z3668⟩,⟨Z791,(R u101 Z1892 101),Z2791,Z3868⟩⟩,⟨⟨⟨Z293,(R Z3980 u20 20),Z293,Z293⟩,Z1064,(R u43 (R u36 Z2232 36) 43),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z472,Z4083,Z472,Z472⟩,(R u57 Z1244 57),Z2382,Z3472⟩,⟨Z675,(R u27 Z1572 27),(R (R u51 (R Z2618 u35 35) 51) u59 59),Z3733⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),(R u51 Z2807 51),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,(R u36 Z2028 36),Z2882⟩,⟨⟨(R u7 Z338 7),Z4007,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1125,(R u101 Z2304 101),(R (R Z3289 u32 32) u60 60)⟩,⟨⟨(R u27 Z499 27),Z4120,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2458,Z3572⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u51 (R u27 Z935 27) 51),Z2135,(R u57 Z2923 57)⟩,⟨⟨Z387,Z4028,Z387,Z387⟩,(R u71 Z1167 71),Z2345,Z3353⟩,⟨⟨Z570,Z4147,Z570,Z570⟩,Z1470,(R u57 Z2493 57),Z3620⟩,⟨Z765,(R u36 Z1831 36),Z2770,Z3830⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3964,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1025,(R u43 Z2183 43),(R u57 Z3117 57)⟩,⟨⟨Z452,(R Z4065 u32 32),Z452,Z452⟩,Z1219,Z2370,Z3439⟩,⟨Z611,Z1517,Z2583,Z3707⟩,⟨Z797,(R u101 Z1899 101),Z2795,Z3876⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3985 u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u36 Z2241 36),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,(R u57 (R u27 Z1251 27) 57),(R u43 Z2389 43),Z3521⟩,⟨Z685,Z1583,(R u51 Z2648 51),Z3756⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z2815,(R Z3899 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z2051,Z2886⟩,⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),Z2329,Z3322⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R Z4126 u60 60),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u27 Z1353 27),Z2465,Z3578⟩,⟨(R u71 Z736 71),(R u36 Z1725 36),Z2754,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z410,Z4033,Z410,Z410⟩,(R u71 Z1174 71),Z2349,Z3385⟩,⟨⟨Z583,Z4152,Z583,Z583⟩,Z1487,Z2541,Z3653⟩,⟨Z776,(R u36 Z1844 36),Z2776,Z3835⟩⟩,⟨⟨⟨Z264,Z3970,Z264,Z264⟩,(R Z1044 u5 5),(R (R u43 (R Z2195 u35 35) 43) u59 59),Z3158⟩,⟨⟨Z456,(R Z4070 u32 32),Z456,Z456⟩,Z1223,Z2374,Z3446⟩,⟨Z631,(R Z1524 u32 32),(R Z2590 u113 113),Z3713⟩,⟨Z801,(R u37 Z1907 37),Z2799,Z3880⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3990 u20 20),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1094,Z2268,(R Z3233 u59 59)⟩,⟨⟨Z482,Z4095,Z482,Z482⟩,Z1293,(R u43 Z2401 43),Z3533⟩,⟨(R Z701 u94 94),Z1595,Z2684,Z3760⟩,⟨Z869,Z1957,Z2841,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨(R u71 Z328 71),(R Z3997 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1106,Z2276,(R u123 Z3256 123)⟩,⟨⟨Z487,Z4100,Z487,Z487⟩,(R Z1312 u58 58),Z2435,Z3545⟩,⟨(R u7 Z707 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2696 u100 100) u115 115),Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u57 (R u43 Z2067 43) 57),Z2904⟩,⟨⟨(R u71 Z365 71),(R Z4019 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),Z2336,Z3334⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,(R (R u27 Z1365 27) u59 59),(R Z2482 u128 128),Z3595⟩,⟨(R u71 Z746 71),Z1732,Z2762,Z3816⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R Z1017 u92 92),Z2161,(R u123 Z3086 123)⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,Z1198,Z2361,Z3405⟩,⟨⟨(R Z596 u92 92),(R Z4162 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2562 u58 58),Z3663⟩,⟨Z787,(R u101 Z1889 101),Z2786,Z3854⟩⟩,⟨⟨⟨Z287,(R Z3977 u60 60),Z287,Z287⟩,Z1058,(R u43 Z2227 43),Z3182⟩,⟨⟨Z467,(R Z4077 u32 32),Z467,Z467⟩,Z1231,Z2379,Z3463⟩,⟨(R Z651 u69 69),Z1568,(R u51 Z2607 51),Z3721⟩,⟨Z811,Z1931,Z2804,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z892,(R u36 Z2023 36),Z2868⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4002 u32 32),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1121,(R u37 Z2290 37),Z3267⟩,⟨⟨Z492,Z4115,Z492,Z492⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2443,Z3568⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3940 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,(R u57 (R u43 Z2080 43) 57),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z369 71),Z4024,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2342,Z3339⟩,⟨⟨Z554,(R Z4137 u60 60),Z554,Z554⟩,Z1447,(R Z2486 u128 128),Z3604⟩,⟨Z758,(R Z1760 u100 100),Z2767,Z3827⟩⟩,⟨⟨⟨Z181,(R Z3960 u20 20),Z181,Z181⟩,(R Z1021 u92 92),(R (R Z2168 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z446,(R Z4062 u60 60),Z446,Z446⟩,Z1213,Z2367,Z3434⟩,⟨⟨Z602,(R Z4166 u60 60),Z602,Z602⟩,Z1508,(R Z2567 u58 58),Z3670⟩,⟨Z794,(R u101 Z1895 101),Z2792,Z3873⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3981 u20 20),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,(R u36 Z2234 36),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,(R u57 Z1245 57),(R u43 Z2383 43),Z3477⟩,⟨Z678,(R Z1577 u32 32),(R (R u51 (R Z2619 u35 35) 51) u59 59),Z3746⟩,⟨(R u1 Z827 1),(R u101 Z1935 101),Z2808,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,(R u36 Z2029 36),Z2883⟩,⟨⟨(R u7 Z339 7),Z4008,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1126 u94 94),(R u101 Z2311 101),Z3317⟩,⟨⟨(R u43 Z500 43),Z4121,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u27 Z1346 27),Z2459,Z3574⟩,⟨(R u7 Z725 7),Z1712,(R u101 Z2742 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3945 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R Z2138 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),Z4030,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2346,Z3376⟩,⟨⟨Z571,Z4149,Z571,Z571⟩,Z1471,(R u57 Z2497 57),Z3633⟩,⟨Z769,(R u36 (R Z1839 u35 35) 36),Z2771,Z3831⟩⟩,⟨⟨⟨Z247,(R Z3965 u32 32),Z247,Z247⟩,Z1028,(R (R u43 (R Z2191 u35 35) 43) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z453,(R Z4066 u32 32),Z453,Z453⟩,Z1220,Z2371,Z3441⟩,⟨(R Z621 u5 5),Z1518,Z2586,Z3708⟩,⟨Z798,(R u101 Z1901 101),Z2796,Z3877⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3986 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1077,Z2261,Z3211⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u57 Z1253 57),Z2392,Z3524⟩,⟨Z687,Z1588,(R u51 (R u36 Z2650 36) 51),Z3757⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),(R u51 Z2817 51),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z2057,Z2888⟩,⟨⟨(R u7 Z344 7),(R Z4014 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),Z2330,Z3324⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z4127 u60 60),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u27 Z1355 27),Z2472,Z3579⟩,⟨(R u71 Z739 71),(R u36 Z1726 36),Z2755,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),(R Z4050 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2351,Z3386⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,(R (R Z1494 u89 89) u94 94),Z2544,Z3654⟩,⟨(R Z779 u32 32),(R u37 Z1873 37),Z2780,Z3837⟩⟩,⟨⟨⟨Z267,Z3971,Z267,Z267⟩,(R Z1046 u5 5),(R (R u43 (R Z2196 u35 35) 43) u59 59),Z3178⟩,⟨⟨Z457,(R Z4072 u32 32),Z457,Z457⟩,Z1225,Z2375,Z3449⟩,⟨Z635,Z1553,(R (R Z2591 u113 113) u122 122),Z3715⟩,⟨Z802,(R u37 Z1909 37),Z2800,Z3881⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3992 u20 20),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1095,(R (R Z2270 u100 100) u107 107),(R Z3234 u59 59)⟩,⟨⟨Z483,Z4096,Z483,Z483⟩,Z1302,Z2406,Z3534⟩,⟨(R Z702 u94 94),(R Z1604 u91 91),Z2686,Z3761⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),Z2847,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,(R u101 (R u71 Z2000 71) 101),Z2861⟩,⟨⟨(R u71 Z330 71),(R Z3998 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,(R u37 Z2278 37),Z3257⟩,⟨⟨Z488,Z4101,Z488,Z488⟩,(R Z1313 u58 58),Z2437,Z3563⟩,⟨(R u7 Z710 7),(R (R Z1656 u94 94) u128 128),Z2700,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R u57 Z2070 57),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4020,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),Z2339,Z3335⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,(R (R u27 Z1366 27) u59 59),Z2483,Z3596⟩,⟨(R u71 Z748 71),Z1737,Z2764,Z3820⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3957 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1018 u92 92),(R (R Z2164 u105 105) u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z441,Z4058,Z441,Z441⟩,(R (R Z1203 u20 20) u32 32),Z2362,Z3412⟩,⟨⟨(R Z597 u92 92),Z4163,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1505,(R Z2563 u58 58),Z3665⟩,⟨Z788,(R u101 Z1890 101),Z2788,Z3861⟩⟩,⟨⟨⟨Z289,Z3978,Z289,Z289⟩,Z1060,(R u43 (R u36 Z2228 36) 43),(R Z3183 u58 58)⟩,⟨⟨Z469,(R Z4078 u32 32),Z469,Z469⟩,(R u57 (R u27 Z1239 27) 57),Z2380,Z3467⟩,⟨Z652,Z1569,(R (R u51 (R Z2615 u35 35) 51) u59 59),Z3722⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z2805,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z2025,Z2880⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R Z1123 u94 94),(R u37 Z2291 37),Z3272⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2456,Z3569⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),Z2722,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z2117,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4025,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2343,Z3351⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,Z1468,(R Z2487 u128 128),Z3610⟩,⟨Z759,(R Z1761 u100 100),Z2768,Z3828⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,(R Z1022 u92 92),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z450,Z4063,Z450,Z450⟩,Z1215,Z2368,Z3436⟩,⟨⟨Z605,Z4167,Z605,Z605⟩,Z1509,Z2579,Z3674⟩,⟨Z795,(R u101 Z1896 101),Z2793,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3983 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),Z2236,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R u57 (R u27 Z1248 27) 57),Z2385,Z3479⟩,⟨Z680,Z1581,(R (R u51 (R Z2620 u35 35) 51) u59 59),Z3752⟩,⟨Z833,(R u101 Z1936 101),(R u51 Z2811 51),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z901,(R u36 Z2030 36),Z2884⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R u101 Z2317 101),Z3319⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4124,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u27 Z1347 27),Z2460,Z3575⟩,⟨Z728,(R u36 Z1723 36),(R (R Z2748 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R (R Z969 u91 91) u115 115),(R Z2140 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z392 1),(R Z4031 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),Z2347,Z3382⟩,⟨⟨Z572,(R Z4150 u60 60),Z572,Z572⟩,Z1472,(R u57 (R u51 Z2499 51) 57),Z3635⟩,⟨Z771,(R u36 (R Z1842 u35 35) 36),Z2772,Z3832⟩⟩,⟨⟨⟨Z259,Z3967,Z259,Z259⟩,Z1032,(R (R u43 Z2193 43) u59 59),(R u57 Z3123 57)⟩,⟨⟨Z454,(R Z4068 u32 32),Z454,Z454⟩,Z1221,Z2372,Z3443⟩,⟨Z626,Z1519,(R (R Z2588 u113 113) u122 122),Z3710⟩,⟨Z799,(R u101 (R Z1904 u69 69) 101),Z2797,Z3878⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3988 u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1083,Z2262,Z3219⟩,⟨⟨Z480,Z4091,Z480,Z480⟩,(R u57 Z1254 57),(R u43 Z2394 43),Z3528⟩,⟨Z691,Z1589,(R u51 (R u36 Z2653 36) 51),Z3758⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1940 101),Z2830,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3933 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z905,(R Z2058 u100 100),Z2889⟩,⟨⟨Z360,Z4015,Z360,Z360⟩,(R u7 Z1141 7),Z2332,Z3325⟩,⟨⟨Z520,Z4128,Z520,Z520⟩,(R u27 Z1358 27),Z2474,Z3589⟩,⟨(R u71 Z740 71),(R u36 Z1727 36),Z2757,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1009,Z2154,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z4051,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,Z2356,Z3388⟩,⟨⟨Z590,(R Z4155 u60 60),Z590,Z590⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2548,Z3656⟩,⟨(R Z782 u32 32),(R u37 Z1879 37),Z2781,Z3839⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3973,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1051,Z2223,(R Z3179 u58 58)⟩,⟨⟨Z459,(R Z4073 u32 32),Z459,Z459⟩,Z1226,Z2376,Z3451⟩,⟨Z637,(R u27 Z1564 27),(R (R Z2592 u113 113) u122 122),Z3716⟩,⟨Z803,(R u37 Z1910 37),Z2801,Z3882⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3993 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1098,(R (R Z2271 u100 100) u107 107),(R Z3236 u59 59)⟩,⟨⟨Z484,(R Z4097 u60 60),Z484,Z484⟩,Z1305,Z2418,Z3536⟩,⟨(R Z703 u94 94),(R Z1605 u91 91),Z2688,Z3762⟩,⟨Z873,(R u37 (R u7 Z1973 7) 37),(R Z2853 u115 115),Z3908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
