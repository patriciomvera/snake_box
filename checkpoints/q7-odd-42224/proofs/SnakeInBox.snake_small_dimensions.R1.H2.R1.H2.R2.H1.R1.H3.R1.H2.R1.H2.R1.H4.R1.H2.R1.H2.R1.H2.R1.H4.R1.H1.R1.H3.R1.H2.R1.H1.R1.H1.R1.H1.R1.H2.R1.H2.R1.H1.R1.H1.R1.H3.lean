import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2245447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046683655) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 8855378520966094717072) (lf 1085498367919390896)) (node (node (lf 10805715085) (lf 131952938975276) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 6376087579) (lf 3326221)) (node (node (lf 120409073901723) (lf 14362001487) (lf 120409073901723) (lf 120409073901723)) (lf 532539) (lf 53332690051153) (lf 3227973)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 8389501035) (lf 3211631))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 11068532857727317475340) (lf 1531274456545656852) (lf 8389615707)) (node (node (lf 46730922074117) (lf 16912908412) (lf 46730922074117) (lf 46730922074117)) (lf 101167217803412) (lf 53332555767837) (lf 3195163)) (node (node (lf 121506572181645) (lf 126458065109076) (lf 121506572181645) (lf 121506572181645)) (lf 175926222913568) (lf 1013431976714764496) (lf 3178833)) (node (lf 11476983971) (lf 1679437) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 126454307012636) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040468655) (lf 122060287959238) (lf 16980345020)) (node (node (lf 5838675991) (lf 109964048269376) (lf 5838675991) (lf 5838675991)) (lf 136901614182553) (lf 123709890928797) (lf 3457321)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 5704884293) (lf 1892455) (lf 3490135)) (node (lf 1368103) (lf 15906611405) (lf 110621361578709332567638062) (lf 10469212167))) (node (node (node (lf 1695889) (lf 126455112319016) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 136904298930389) (lf 3252619)) (node (node (lf 119307280490633) (lf 16107044931) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 53332690001951) (lf 3473719)) (node (lf 35736342700049) (lf 1646665) (lf 136905372803241) (lf 3539297)) (node (lf 10920688686960707141640) (lf 62128917192777) (lf 1657386792662171728) (lf 1105999)))) (node (node (node (node (lf 1327238) (lf 94568200896536) (lf 1327238) (lf 1327238)) (lf 129204227498147) (lf 5704933395) (lf 1007667)) (node (node (lf 11879587985) (lf 12483723322) (lf 11879587985) (lf 11879587985)) (lf 8855234388183685070992) (lf 14832853147) (lf 3260687)) (node (node (lf 1286173) (lf 15435874383) (lf 1286173) (lf 1286173)) (lf 532511) (lf 1585320401457348640) (lf 3375433)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 7584194637) (lf 3408241))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 97318390243469) (lf 120960776315076) (lf 8523833403)) (node (node (lf 117108525703317) (lf 109963645616186) (lf 117108525703317) (lf 117108525703317)) (lf 3422871575) (lf 68725718556749) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115489988768) (lf 1013430876934635680) (lf 3342673)) (node (lf 2751766563) (lf 5436448781) (lf 1135039063399415980) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365801) (lf 122060220711062) (lf 8523735135)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 139103053717709) (lf 3195179)) (node (node (lf 14966579351) (lf 16644964464) (lf 14966579351) (lf 14966579351)) (lf 117111747322053) (lf 1612349146650951718) (lf 3162463)) (node (lf 56628003282983) (lf 663631) (lf 140203907735783) (lf 11543085063))) (node (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 91882494582086001678942224) (lf 136903762026649) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 13422420040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021021) (lf 105785658223678075989245982) (lf 3211583)) (node (lf 87046200935750735069642768) (lf 44535120437257) (lf 1117020816129196200) (lf 3457381)) (node (lf 97318121808009) (lf 101553310987325458780586000) (lf 1657386792661942320) (lf 14362001415)))) (node (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 1744981) (lf 16712007896)) (node (node (lf 1812127763) (lf 1474639) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 53332555817045) (lf 3522835)) (node (node (lf 10478164982626875818004) (lf 2031695) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1040443) (lf 123710025212121) (lf 3490121)) (node (lf 1335331) (lf 12175328519692063703106) (lf 8389501005) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 120960574849172) (lf 1711436586065690716)) (node (node (lf 116558702772373) (lf 117660227125306) (lf 116558702772373) (lf 116558702772373)) (lf 106115288703129) (lf 123709890978005) (lf 3424547)) (node (node (lf 270367) (lf 16644751446) (lf 270367) (lf 270367)) (lf 581699) (lf 15705358498) (lf 3424597)) (node (lf 2751766533) (lf 7315496973) (lf 1957999) (lf 3506557))) (node (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 119311441764505) (lf 2089182)) (node (node (lf 10330320810210796666888) (lf 16644571200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3391789)) (node (node (lf 35736342749209) (lf 17047683198) (lf 35736342749209) (lf 35736342749209)) (lf 56630687899719) (lf 16040911047) (lf 3318163)) (node (lf 127004935774371) (lf 1712335) (lf 140203773485231) (lf 12482723847))) (node (node (node (lf 1140957193) (lf 11543273516) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 136903761928345) (lf 3514795)) (node (node (lf 32437673631771) (lf 123158724870216) (lf 32437673631771) (lf 32437673631771)) (lf 106115557073053) (lf 140202833862815) (lf 3375425)) (node (lf 106113677910169) (lf 1477220814650114056) (lf 1941739) (lf 3408231)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 132507192074449) (lf 15435874311)))) (node (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (lf 59926403915789) (lf 1531274456545771588) (lf 136904768684216)) (node (node (lf 46730922074131) (lf 15033860192) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 51133398294557) (lf 3424537)) (node (node (lf 86322065875085) (lf 17046683727) (lf 86322065875085) (lf 86322065875085)) (lf 1040415) (lf 123710025179297) (lf 3260747)) (node (lf 10699336765825203077155) (lf 1794255) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 13892812828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 1540282755446358086) (lf 208915598770268)) (node (node (lf 1677910035) (lf 16644522042) (lf 1677910035) (lf 1677910035)) (lf 136901614280857) (lf 121510733455517) (lf 3178789)) (node (node (lf 253975) (lf 131956428636256) (lf 253975) (lf 253975)) (lf 5167980613) (lf 195720318058532) (lf 3359063)) (node (lf 99517413499043) (lf 15906513101) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 9961593105864873607174) (lf 13892911144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 136903762043081) (lf 3162371)) (node (node (lf 1261025489527685128) (lf 14227767363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557187757) (lf 53332690034775) (lf 3178801)) (node (lf 35736342732825) (lf 127008023060679) (lf 132506789404841) (lf 3440993)) (node (lf 22542605918217) (lf 1712209) (lf 9372022478413690945710) (lf 1105987))) (node (node (node (lf 3288473609) (lf 116559775957036) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 1794139) (lf 3211529)) (node (node (lf 10404369013426501148690) (lf 138551887888456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3506497)) (node (lf 123705863938201) (lf 114912455598217) (lf 1941613) (lf 3539303)) (node (lf 32438747504683) (lf 132506252353737) (lf 132507057856689) (lf 2031623))))) (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 8855446076609906966672) (lf 1085498367650955440)) (node (node (lf 10805715081) (lf 16644407340) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 6107586587) (lf 3162383)) (node (node (lf 102265185861787) (lf 14362992726) (lf 102265185861787) (lf 102265185861787)) (lf 4362559519) (lf 53332690051105) (lf 3211591)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 7315742765) (lf 3285391))) (node (node (node (lf 1237127) (lf 16644243480) (lf 1237127) (lf 1237127)) (lf 11068532859376786243596) (lf 121510599237829) (lf 8389615675)) (node (node (lf 46731190509573) (lf 17047126142) (lf 46731190509573) (lf 46731190509573)) (lf 103366241058964) (lf 68725987057741) (lf 3277083)) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288670369) (lf 1013431976714764448) (lf 3211601)) (node (lf 1400995) (lf 5436448837) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 900803498022609030) (lf 131951865233436) (lf 900803498022609030) (lf 900803498022609030)) (lf 11745452199) (lf 999917878962077846) (lf 139104060407996)) (node (node (lf 5838659603) (lf 12885549120) (lf 5838659603) (lf 5838659603)) (lf 864792845361676440) (lf 139103322218701) (lf 3506473)) (node (node (lf 14966595743) (lf 16644882534) (lf 14966595743) (lf 14966595743)) (lf 46734412128261) (lf 196819964190790) (lf 3539287)) (node (lf 2751782947) (lf 14832738445) (lf 110621361574202983892762670) (lf 10470088732))) (node (node (node (lf 1302663) (lf 131952670539816) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 123709622493337) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 2031683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 69825498701855) (lf 3506487)) (node (lf 53328528744465) (lf 44535120453701) (lf 132506789159081) (lf 3375461)) (node (lf 1333088032240467976) (lf 53331750363153) (lf 1657386792662171696) (lf 1695879)))) (node (node (node (node (lf 872488965) (lf 12080840728) (lf 872488965) (lf 872488965)) (lf 102816082649251) (lf 6107619411) (lf 679987)) (node (node (lf 14027071633) (lf 12886376512) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497287824) (lf 14967070875) (lf 3293455)) (node (node (lf 18143888236565) (lf 15436734566) (lf 18143888236565) (lf 18143888236565)) (lf 1040449) (lf 12986944728738600452128) (lf 3408201)) (node (lf 8264866511433774596240) (lf 630851) (lf 7584194605) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 6936768500368374268044) (lf 990910679573102740) (lf 8255266875)) (node (node (lf 117110136316053) (lf 12482895930) (lf 117110136316053) (lf 117110136316053)) (lf 319511) (lf 51132995575837) (lf 3178785)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115221553312) (lf 1925351) (lf 3277139)) (node (lf 3020202019) (lf 6241755205) (lf 1080994218401956012) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 94569274638376) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 123709622509781) (lf 1720444884832075870)) (node (node (lf 18143619768341) (lf 123158187999296) (lf 18143619768341) (lf 18143619768341)) (lf 11585104749883086422042) (lf 121510330736797) (lf 3309867)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 13691846853) (lf 16040927463) (lf 3211615)) (node (lf 6912548903) (lf 647239) (lf 132507192058031) (lf 11543830572))) (node (node (node (lf 1695919) (lf 12081004588) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 136904298930377) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 13893173320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557138605) (lf 123710025195735) (lf 3244351)) (node (lf 87046201075363972919820304) (lf 1477224663142154308) (lf 7449960491) (lf 3506533)) (node (lf 101716705222793) (lf 101553901283135817486237712) (lf 1657386792527724592) (lf 14362402902)))) (node (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 51132995624981) (lf 16712007864)) (node (node (lf 82814444134824463330082835) (lf 1695924) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 68725987057755) (lf 3195157)) (node (node (lf 10478164982626875817996) (lf 2031823) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 8523309103) (lf 123710025212113) (lf 3539273)) (node (lf 2617548835) (lf 1695949) (lf 8389500973) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 990910679573102740) (lf 208915598884972)) (node (node (lf 116560313385109) (lf 123157785346106) (lf 116560313385109) (lf 116560313385109)) (lf 136902151184565) (lf 139103322218715) (lf 3457315)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 7315431461) (lf 3473749)) (node (lf 3020201989) (lf 100344827939109294114897932) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 123709622509769) (lf 17114710238)) (node (node (lf 10330320810210796666888) (lf 138551351017536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3440941)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3342687)) (node (lf 783718705347707014) (lf 1695943) (lf 140203773452463) (lf 12483354682))) (node (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (lf 132504104607919) (lf 8265118743802991411352) (lf 3522821)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472877) (lf 140202699612375) (lf 3408193)) (node (lf 123705863954585) (lf 1477224663142154248) (lf 15906726059) (lf 3424615)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 132507192074417) (lf 15436144742)))) (node (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 11068262641749675245580) (lf 1531274456545771540) (lf 136904768684216)) (node (node (lf 46731190509587) (lf 15436513382) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163456660) (lf 68725718605853) (lf 3473689)) (node (node (lf 121506572230805) (lf 17047347326) (lf 121506572230805) (lf 121506572230805)) (lf 11732696719620588290078) (lf 123710025113761) (lf 3293515)) (node (lf 11208532131) (lf 1925327) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 385063) (lf 1540282755446358038) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 139103053766813) (lf 3375401)) (node (node (lf 6375596055) (lf 16644833376) (lf 6375596055) (lf 6375596055)) (lf 5704851525) (lf 23891312676) (lf 3408215)) (node (lf 99517413531813) (lf 14832738501) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 1187975) (lf 116559507521576) (lf 1187975) (lf 1187975)) (lf 35737416605713) (lf 119311441666201) (lf 3187075)) (node (node (lf 1261025489527668744) (lf 14362001475) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557187741) (lf 69825498701915) (lf 3359031)) (node (lf 53328528777241) (lf 963883583378350214) (lf 136904835915977) (lf 3473761)) (node (lf 26940786647049) (lf 53331750395977) (lf 1974385) (lf 13422362631))) (node (node (node (lf 5435957257) (lf 117659287601196) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 6376104027) (lf 3178765)) (node (node (lf 102815008792731) (lf 139651399532616) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 9371954918371161129118) (lf 3522881)) (node (lf 106113677893777) (lf 128106595131529) (lf 7584194667) (lf 3359083)) (node (lf 32438613270563) (lf 123709085524113) (lf 132507057660081) (lf 2031751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 5839167571) (lf 1085497268139327664)) (node (node (lf 11879456905) (lf 138550008840236) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 119857371906203) (lf 15033172047) (lf 119857371906203) (lf 119857371906203)) (lf 8523358267) (lf 53332555735073) (lf 3227975)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 68726792478765) (lf 3309935))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 121510599237781) (lf 8523833451)) (node (node (lf 10182981046450943836164) (lf 105565599039546) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 417831) (lf 53332555702301) (lf 3326235)) (node (node (lf 8117414157133615939732) (lf 16644735060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115490054320) (lf 1013431976714698912) (lf 3244369)) (node (lf 1351717) (lf 6241787981) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 1155085) (lf 16644276252) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 122060287959190) (lf 139104060407996)) (node (node (lf 86871620378758) (lf 13893107776) (lf 86871620378758) (lf 86871620378758)) (lf 1116994424494424216) (lf 123709890863261) (lf 3522857)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 5704818693) (lf 196819964190758) (lf 3440987)) (node (lf 56627600613411) (lf 15906480269) (lf 132507192090855) (lf 11274616839))) (node (node (node (lf 1433735) (lf 16644374568) (lf 1433735) (lf 1433735)) (lf 62125695639569) (lf 136903762026697) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 16912449603) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399599773) (lf 105785658228184424664121374) (lf 3522871)) (node (lf 53330676293657) (lf 40136939708425) (lf 136904835670185) (lf 3391845)) (node (lf 1333091880732508168) (lf 62127843385361) (lf 13577312605488510795824) (lf 14227767303)))) (node (node (node (node (lf 1409359877) (lf 102264782405656) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 5839151123) (lf 203417839091762)) (node (node (lf 14027202705) (lf 1474627) (lf 14027202705) (lf 14027202705)) (lf 483379) (lf 122060556427418) (lf 3326223)) (node (node (lf 51129505521685) (lf 16107044943) (lf 51129505521685) (lf 51129505521685)) (lf 483375) (lf 1585320401457250336) (lf 3424585)) (node (lf 8265006124671624773776) (lf 745549) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 40133852209157) (lf 12080873500) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488486564) (lf 120960776315028) (lf 8255135803)) (node (node (lf 117110136348821) (lf 13893058618) (lf 117110136348821) (lf 117110136348821)) (lf 170427658059798) (lf 68725718556701) (lf 3359011)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 869298094524989600) (lf 1892515) (lf 3375445)) (node (lf 24741763391493) (lf 7315497029) (lf 1135037413930401964) (lf 3441021))) (node (node (node (lf 42334217805837) (lf 12080971816) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688749) (lf 119311441764553) (lf 17114710238)) (node (node (lf 13745439023113) (lf 126456722931776) (lf 13745439023113) (lf 13745439023113)) (lf 12617998506) (lf 139103053717661) (lf 3326251)) (node (node (lf 18144022470681) (lf 139654083887216) (lf 18144022470681) (lf 18144022470681)) (lf 14228750533) (lf 15638257863) (lf 3244383)) (node (lf 6912532515) (lf 778319) (lf 140203907735727) (lf 1474567))) (node (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 123709622395033) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138589) (lf 140202833862875) (lf 3277119)) (node (lf 106113677910173) (lf 12101424440460528091144) (lf 13355992209000642732074) (lf 3539301)) (node (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 132507192107241) (lf 15033171975)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201194520) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941055082509) (lf 46734814781461) (lf 16711876792)) (node (node (lf 1220629) (lf 14228553812) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 53332555816989) (lf 3375385)) (node (node (lf 10478164982626875768844) (lf 16912449615) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 8523309087) (lf 123710025212065) (lf 3195211)) (node (lf 2885984291) (lf 1794253) (lf 7315497005) (lf 3359091))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 401455) (lf 1761367) (lf 208915598884956)) (node (node (lf 116560313417877) (lf 126456320278586) (lf 116560313417877) (lf 116560313417877)) (lf 101716973658265) (lf 123709890977949) (lf 3506467)) (node (node (lf 253979) (lf 139652339056726) (lf 253979) (lf 253979)) (lf 1613893) (lf 23891640388) (lf 3490133)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 136904298930391) (lf 17114710238)) (node (node (lf 1261025489527685140) (lf 139650862661696) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550750362) (lf 9298154428528259072156) (lf 3457325)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3375457)) (node (lf 1035923583015338118) (lf 1827023) (lf 8855513644349823500462) (lf 12885426183))) (node (node (node (lf 5435957261) (lf 11543371820) (lf 5435957261) (lf 5435957261)) (lf 106114751766697) (lf 9150562459341049888920) (lf 3547567)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472861) (lf 140202699612319) (lf 3440961)) (node (lf 123708011454623) (lf 1477224663142137864) (lf 16040943787) (lf 3457383)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 132507191877809) (lf 16107044871)))) (node (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 11068532859376786292772) (lf 1531270608053633044) (lf 8523849851)) (node (node (lf 15944596496389) (lf 16107602032) (lf 15944596496389) (lf 15944596496389)) (lf 103366442524836) (lf 53332555767885) (lf 3490073)) (node (node (lf 88521223348365) (lf 117661971955796) (lf 88521223348365) (lf 88521223348365)) (lf 1581121) (lf 123709890896033) (lf 3342667)) (node (lf 11476967587) (lf 1925339) (lf 139104127639725) (lf 3539315))) (node (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 1540278906820018198) (lf 16980476124)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (lf 136902151184553) (lf 123709890928845) (lf 3408169)) (node (node (lf 778271) (lf 138553498501216) (lf 778271) (lf 778271)) (lf 46734143692805) (lf 195720318058532) (lf 3424599)) (node (lf 94569275629730) (lf 15906480325) (lf 69826438324327) (lf 10200743943))) (node (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 136903762043033) (lf 3195139)) (node (node (lf 88520954912905) (lf 15033172035) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472891) (lf 53332690034719) (lf 3408183)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 136904835915945) (lf 3490145)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 62129856946257) (lf 13422878792))) (node (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 6241869851) (lf 3195149)) (node (node (lf 120407194837147) (lf 14227767375) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 9371950412022486253726) (lf 3547567)) (node (lf 123705863938193) (lf 119311039013001) (lf 68727060930667) (lf 3441003)) (node (lf 58827831877675) (lf 132505178546321) (lf 1085498367919587536) (lf 16912449543))))) (node (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 6107603027) (lf 1007699)) (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 14967087323) (lf 3244303)) (node (node (lf 119859250970779) (lf 15034081376) (lf 119859250970779) (lf 119859250970779)) (lf 532527) (lf 1585320401457348688) (lf 3342663)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 8389533805) (lf 3375473))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 97318390292621) (lf 121510330671253) (lf 8523833435)) (node (node (lf 99516339658901) (lf 12482797626) (lf 99516339658901) (lf 99516339658901)) (lf 417815) (lf 68725987057693) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 138552693194836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115490054304) (lf 1013431976446263456) (lf 3260753)) (node (lf 24741763391523) (lf 7315529805) (lf 1135039063399416012) (lf 3375485))) (node (node (node (lf 24740152582149) (lf 138548935098396) (lf 24740152582149) (lf 24740152582149)) (lf 1450033) (lf 118761685827734) (lf 2089087)) (node (node (lf 117658348609670) (lf 116561118134336) (lf 117658348609670) (lf 117658348609670)) (lf 1116998273120665752) (lf 139103322218653) (lf 3162411)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 97926090784102505085681668) (lf 196819494158374) (lf 3490139)) (node (lf 3154452519) (lf 1695823) (lf 140203907735787) (lf 11275395112))) (node (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 119311307448473) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 17046683715) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021037) (lf 105785658228184424395685918) (lf 3359035)) (node (lf 53330676293649) (lf 44535120453641) (lf 1080992019110232232) (lf 3424613)) (node (lf 1333091880732491784) (lf 62128917192721) (lf 13577312605488510795824) (lf 14228185172)))) (node (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 1543675923) (lf 13423247432) (lf 1543675923) (lf 1543675923)) (lf 417827) (lf 1810525) (lf 3358995)) (node (node (lf 51129237020685) (lf 16107823216) (lf 51129237020685) (lf 51129237020685)) (lf 483359) (lf 1585320401323032608) (lf 3457353)) (node (lf 8265006124671624741008) (lf 876635) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 102265050841116) (lf 40134925950981) (lf 40134925950981)) (lf 8707709974640019669132) (lf 118761551593620) (lf 2072701)) (node (node (lf 98966516727957) (lf 116560715481146) (lf 98966516727957) (lf 98966516727957)) (lf 106115288703145) (lf 68725718491165) (lf 3391779)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 1925283) (lf 3391829)) (node (lf 3020234789) (lf 5167947789) (lf 1135039063399170220) (lf 3473789))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416622121) (lf 136903762043093) (lf 2089198)) (node (node (lf 18143619751945) (lf 131954281152576) (lf 18143619751945) (lf 18143619751945)) (lf 12617998490) (lf 139103053652125) (lf 3375405)) (node (node (lf 35736342749213) (lf 16913465468) (lf 35736342749213) (lf 35736342749213)) (lf 1630279) (lf 131407277777095) (lf 3277151)) (node (lf 6912598055) (lf 909391) (lf 140203773485287) (lf 1474695))) (node (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 136904298930329) (lf 3482023)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 140202833862871) (lf 3350935)) (node (lf 123705863954589) (lf 12101424440460528091144) (lf 16040960235) (lf 3359079)) (node (lf 8560118009301034123428) (lf 123709085556937) (lf 132507192107217) (lf 15033491552)))) (node (node (node (node (lf 1105927) (lf 13892780056) (lf 1105927) (lf 1105927)) (lf 59926672416781) (lf 51132995510293) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 14362771542) (lf 15944596496403) (lf 15944596496403)) (lf 103916265447573) (lf 68725718605909) (lf 3408153)) (node (node (lf 88521223397525) (lf 16913129596) (lf 88521223397525) (lf 88521223397525)) (lf 1040431) (lf 123710025179345) (lf 3244363)) (node (lf 2886000675) (lf 1925325) (lf 68726792233005) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 10469629980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 52232641470535) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 139103053766869) (lf 3522851)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 46734412161093) (lf 23891640356) (lf 3539285)) (node (lf 99517145063587) (lf 14832771277) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 112161729937549) (lf 11274936360) (lf 112161729937549) (lf 112161729937549)) (lf 26941055115281) (lf 123709622509721) (lf 17114710238)) (node (node (lf 1261021641035644936) (lf 13422362691) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187765) (lf 1826911) (lf 3522861)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3408225)) (node (lf 1384489) (lf 1958095) (lf 9372026984762365821102) (lf 12886007872))) (node (node (node (lf 2214731785) (lf 13892943916) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 9150593986187843141784) (lf 3178761)) (node (node (lf 10404369013426501156891) (lf 16644636744) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996946589) (lf 140202699579551) (lf 3473729)) (node (lf 106113677893785) (lf 128106595147973) (lf 1925291) (lf 3506535)) (node (lf 1400875) (lf 132505178579089) (lf 132507057856721) (lf 16107233392)))) (node (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 11068532859376786292748) (lf 12544200348022960848916) (lf 8389615723)) (node (node (lf 46731190542357) (lf 2031796) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 68725987057749) (lf 3522841)) (node (node (lf 121506840682645) (lf 123159530176596) (lf 121506840682645) (lf 121506840682645)) (lf 4362477601) (lf 123709622460577) (lf 3457357)) (node (lf 1351843) (lf 128657491869900) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (lf 909359) (lf 1540282755446259734) (lf 16980476092)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184537) (lf 139103322218709) (lf 3424553)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 4899512325) (lf 195720318058532) (lf 3473751)) (node (lf 98967590576290) (lf 13758931085) (lf 69826438291503) (lf 10201653272))) (node (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 123709622493385) (lf 3227907)) (node (node (lf 119307817394325) (lf 15435874371) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665325) (lf 69825498701911) (lf 3424567)) (node (lf 53330676293661) (lf 1035945575865442438) (lf 136905372803273) (lf 3514795)) (node (lf 1333091880732508196) (lf 62128917192781) (lf 62129856716849) (lf 1695751))) (node (node (node (lf 5436088337) (lf 126455380754476) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 6376087635) (lf 3244301)) (node (node (lf 120409073885339) (lf 14228774996) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401632412) (lf 1843297) (lf 3178821)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 62129722712109) (lf 3457387)) (node (lf 10994736881380318609451) (lf 8265082710607389065360) (lf 1085498367919587504) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2245447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4626b8448969f18dc5a6cac708352d2e22a8614969318cc5a3c9cd0bd52d161a88546968709e4135806c96831da429a4b3f82b6143a533c6310ed3299c3b4469d94be1a7234fc5870c651a663d086988ceb19d434f46858d0a016259ec3510a852cee15f899296730b044c94b3781560a7a59ac0ad053d2cce0a381069663156c3084b2f80aa08ba596c46b0c292cae33586f28d8311c430a466f8cde1b023b2c0590e421e8c341466b8cd61d92594c2b30c25260e4c181e68d7f1e8435f4b27813e2c324c1c9830d7d2c961f0850e8e2f1c5c1c84a3994722c4a591c263006a079c06d89b98d821e3c34d472f93721cba590ca590d792c7e19d853e963b059406a4b1b89422c4a58cc58b0a6d2c5e1318320962b0cec5244b1386761082588c2bf161f117430a4b0d82b62c2e01a80da961311bc30a4b0785e6190a582c05502552c0e2b186048e3306b40f346658722199438c4b0180aa08c257fc1cb0a8d2bf63af869c95f7260c34c4af987c20dca57bc0c112692bd6178832495e7006c00e82ac8ecb1d9429b4af18396077a577c1cb03c52bb60b289d90c652bae25b84308e731edc39c4ae989120412573c2d70539196e03f81df03ce08ec02c86830cb61aac3908169006a0fa2376c6890f061bb2572c14315c702240364ae1941a20c256fc5c70b3217f256ec27100d92b6e296800895b30a14139806c95af166456ac59f073d2b4e044824100d92b461f385ea959f18743194acd8b6e257a565c40508752b261b8807b06d52b1e3d687318f421cc2562c20705992b0e3048634958307dc1664abf8b6e178255ec35908912aee15e8ab98aca184a38ac71507212ade16f82ce956b15e431e4ab385f60a7a558c4ef0ca12abe07d82d28ca7194c48d49ad935a0b32556c13f059d2aae2668aa985d21902553c2c114992a962c9863881cb02a40724aa38abe1842550c4c70c812a7e17d8640953b29fc1a649678aca259a54dc4cd15330bd4320419b83e6066c0fa4a97893e143a4f7c9ef0edd2a56103822c952713342164a9188e22a3e15f8614951b16845204a8b85e61902544c3bb06992a1e0dc82a2945706e451546a78f561a9a542c4710c212a0e2bc848f0c790626290852902860622540c27703e929fe1de83bb0c7929f60dd8a2a94f711ac3084a798b92193a53bc1430ca129d61ac844694e718742c9863294e326342a34a6f895a29b6311863494d7181c31a4385870a292a534c1bb14591b5611186d50c65299e3c787ae94cb119430b4385870e0e141a4840294c7061423780ea94c31da43c7873294bf1d7c3d84a5d87a20f4c1c346a98cea1aa236ac7af0f1e1b5252dc26f00d929663d5876494af06dc14e4a558a7e294e3b2866b0f1217aa369c5930da5294633587570a1d293e15a8a4d88e2288a525c387070a0ed41a6466d8cda1d62524c4050839291e2d0863e948b06740de4a4389de1112520c2f30c7d1a863d286a0947f1bcc368c7ab0da128f63fb800894771fec0044a398a1e273e4e7872e946f09d40dd82af03d928d63e78008946719bc3b4853a9463123c2144a2f8f960022364c7a50d9128b6175829c94570be414e499993321a9a514c4710c35289e15b8a2588ca288e2b2861a94430fe41c34a1f85820ad444f4a1d88e2119c4924a1b85820aec4684a198fce23fc0364a178fae00223b3c7a10ecd28563e9800894272094508c80f141f202c506c2ef0c8110ce0558432941719b4398842094130a040f94a078156119c07446d384461b4c502c66d0ece14f2501c2b9056a2192500c47108b624c24ffc4ef0c9927f6140860293f70ae430a49f9828e04124fbc3bb069527d6227861493e7109432049f1833e0a724f7c7b70f0d1b6e36d87b70d2927b62dc85b313d701641c886850f4a1c524f4c39d09a5279e37d832093cb0cd421749e388c22786260842c93b711844ed49df899a19024eec4d70ca1276e25f842c93b3265c19049d78df21d763af875c93ab11a430b49d38a1227463d489cf8f561d5a4e6c9950f11272e3da87868ee71e843b949c98156271e177829e8dcb19d437249c58942057c28447b58f6e1ed24e1c76f0a8927060a280c4937f137c28449bd82b20c8236fc7a10dbd26ee3d0873c93731eac34b47958c1a18d43ca87b70f4d26de2568634936b1e54306403980b200e434187a30ced26ce05682a293630b8415149af851a0ab24d6c207001126ae24786389353123c318468d8e0e19a602c86690d19269e2538508834306840ea49a590aa268e15e898493431b8433787750a89267e04a829e933b117447746718ce21cd24cdc561132126663d586f2932f1bcc4cac7ab0f51264e234861493230adc309498f835e072c29b8545131b1d8c4c5c7b70edd26263db86da930f067c29849858ac2184a4c1c7a10de9260608a8111009603cc0788661800a016432e87a50d09197e00286610cbd25fe3c787688df719d437d497d896e13241cf497b8f561cba4bcc095054525de00283910cbe1e7c38b4975897e18f24b9c2ef0c7d25c631186328ccf0014334866692df016413486830f461b624b6c5cd0c9d25ae0db800892d3218c44e8967856e185a4b2c8a9115e258e19d841892c30674004495f839615124aec0c10879256e25d84cf073d25660e785b90a89255e1ef84a50a1d255624a84d90a11) (ReplayFast.packedGroup 6 0x56c60e852907b2309c06b869b0e5618f42bc85f7184630a612c85ea984f0f6401a82ab0c7a15e42fb8c2304b20794612c5eb0d7e1e2a611c8cf0566227260fc615183600d4308809f01b61a5c4bd8c1f16363072608c30d182130860e181a703c5307e04f803501b61a6c387869513120a3429483d906e60dd419e8c1f003e18f42fb83b9080201bc187830d1832072c1564c1f8e1e00d41b983cb066219bc18682ab03ca078c12b81a716ad307644c82b31195306e46082b3111d30661e5868d06ad303660687c2963306bc58c4c1384ba17aa606cc0f181a2ed46098c17860221b260ac3011171304e04f815904aa0c8437a869901aa036c018802b0d7e0c0418382ab114e22ac5ab81a703bd304604f84a10a1e10841e4832f16ad303e180882e981b0c044274c0b813e0564180886d1152095401a832115f6036a5e9c1c3034e07ec3434bb586022032557c5550c211f9e2c585ea8f8722bc44a89270f8624923f1c1af03cd1f0e05887b70602231a3dbc2ef05660a7a3d5c4a702be04423d2c85710a619820a2c145018d1e8e46e89050fda19823d0c2530afa27aa3cfc3c1077a10c213cc2d904d609e4557806c8f3b18e4319849b095e187c38b479b89120b4a3ccc2070f05196e098865a8f2f1fbc004478f8ffe00223c6c7bf00111e0e3f380088eff1fac004477d8f8600223bdc80300111dd63e380088ebf1f7400447518fc60e7a3a4c7e100111d1e00b80088e8b1f6400441a1804a06821afc3d306bd0d6e1e9835a86bb0f4c1ae46ef8fc600221abc3cb06ad0d561e5835486a70f2c1a9435786620d5a1aac33106a90d4e19883528d9b1bbc36646a58dde1a92340c6ef0d010e463a8839080b31d4402c40058f060012393c7830e4d1c163cf87048e2b1e9438a465d8f4a1972349c7a50d2519f63d2867c8ce71e8c33946c78f461b1a37ec7a30e91066637e819881271bf404940158dfa0052362c6fd0d891b5e37e86d68d6f1e8435b468f8f421a3a386c7a10e191ad63d586b48d0f1eac34346af8ebe1aba3a0c75f0e811c463af87108d631e3c35843b38f1e0eca345c78f0d151cae3c7878c8e3f1e3c3ba470f8f1e1c3a359c7b70d651a463db86908d071edc341460d8f36183238dc79d0c191ade3cc860c8d6b1e5c306456d8efa15b2359c77b0ad91ac63bf856c890b1d1424246af8e8e1212207c72b081d0ece38f83b287231c6c1c841998d6e0662356c6b503311a4635681988d1f1ac40cc468b8d660662343c6af0331024e34880928d071a3c04940598d160162339c68300b1198e3438058802b19cc00a40058cc6001232dc3c90cb52e761318bd294bf297c5da4b5780362d5a01cc01900712b9622c8a7494c70afc531440f8666103a2e0c3cf0b810fae1e483ea8b870f3c2e144e9879a13a2272c3cd09c90d1e1978346806f006401b4357803e0d5a1aac01f06a90d4e00f835287d30f241f443ed87920fb2273c3cd09cd2b4e1eb8ad288070f54572404180420102200c3d108010ffe1e883fe84870f4420140c78046031a062c0230189068612181a08bab0f5c2ea41d3804a074a0eac02503a913ee1ea84fa8baf0f5c2eb44fd87aa13f227cc3d509f117661eb85d895d309145ce40438042010a08dc11b15d1270601189c098132d6431a4c0789de148a602c405018210ea344c68900b1300e178832898030304458465d8cba00125ffc33b06e12ff605b8446845b082411646e78f6e1b9a5fdc4ed0ca12fe627783f908a61482136c27d04da01b24dac7b713692fde3eb8bf5833e00225f9c4870ca12d365a686348edf1edc3b78542974322b45d04bf1807e03b25f7c5c70c9d2fb61db83c10c012fae03789ea97d315bc3274be7977e10625f2c4d717c716c432b46ab8d5601625f0c50706c610e2355c6830f461aaa5efc60712c52f762e7864e97b716c42f44bd987aa0f442934bd78b6e15125eac61d0c692f4e12882650ddb0c6c37680588d131e0c3444bd189120b3a5e7c8b3117a137c4584bcd8b4618025e5c2d906512f262ab85c90c05270e3db89c289ab042426a4bc785760cb25e2c06d04d60ca25e1c2470c012f063038630977f105429d4bbd880a106a5ddc5b10c052ee61eb83d30aa52ede3f98008976b180c30283c10ade0e7a5d9c2db155d2ec61dd83b706fd2ebe16d82cf065203ec56c4bad89de11025d5c487073d296e13f8a5a94bf0f5c1e886028e6b1cd452f8638975318d43038418974f101421e4ba587c217aa5d1c023004e11225d0c7d300d92e7e05b84d708892e762ba820c9737102c26c843897331eb431846598f46196400247018f3e1c025cbc0c101ad2e5605c80d6972711c42b2803f07112e461a88b8f86d610e439c8708971b03040ad843b0e7b1424336c66d0e7929462cf863c8f5329443d440dd84ea0c92021c08301ba010a5c5c98b0f4d2e262a38b8793161aea30dc5610c352e163118b83894e18d25c0c2af05351c7638e839096ff15bc3014b7d85be0a8a5bdc0d915f60c825bccaf116ef2c8429b4b75857a186a5b9c4b709192dc61f1837296df025406d4b6d96be2b1c31a4b6b8eb2143a5b4c2ed05352d9e30486370ed214da5b2c405067610745b1ca610a692d862d9897696bf127c20d4b5d8abe2d6e235861896b3181c20d4b57817a02e43304b55867614d25a9c2f70539)) (q (ReplayFast.packedGroup 6 0x198a698c62304c62bb2505ca0b0f5934be3d687310831345e4828d169a5b00ac06b412f825e035a695c5c70c9934a63e0883313d5349e15581e49a4b095467a4d2394b234861a281b10a75347e2c086329a3b101c20c4d1b9002239c4f54d198fea23844f54d178fda23744f54d1584c2344e0b083209a23054c05e80d89a1f0bb4175882a9a1b00d41b94d0b87920f342834d0986660cbc20c4d0787920f3c2f04d05992a32ec4f5487590ea1f2443889ea9a0709744254d01834608aa67fc5b30a8533f639c843c8e3300ac38c4cfb82c2198a642c3d907f223e401a8c8499f300ac0d881e699ef079c0c981e499eb05941904cf38f02170a678c5890af614cc38e8667081233be04c841c8ecb178c2f5823d0eca0fa2676c917073d33ae47f839e99d3095c0f34ce78062055c06d4ce58b421694671c90f073d3386123832899bf301444b4cdd89ae193266dc25904c621ba66cc319062e1a1266bc1a90a6d3356018816101b5334e08480b099a30a5420486b4999f0a344da4ccd89221422665c01b00320362664c1a50545331e17782fb106133161e483cf0bd1330e12885e90bd608f429981de99831c743338293136932fe1e483cd0a1932f61ef849d0a0d0eae20d83ab083932ee199832f083932e60a8813b01a911ee203847b083505ae355816a994f06a45df89b48f87329c29d83410e2917de2fb88670c82213417c82fb0f8532de42c839e996b162438b4cb386761072622c26302ca31141904cb187c228e2606c46b181932be4428cad83721e3a655ca59186532a62db864a994f15ec29b4ca5816e0352651c4070922106a650ca5918750a2e033805d0515327e2968a3a993b16c43274c97926e325c496467f8e0219fa64dc8c5073d326622a88c8992f101463d4c958036006406b4c9395fa1d7422c8b9f973e035263ccc790d79324652c870a946728cc3994c8f8eda14ea646cb27013e128434b897b1625322e530853699130bf44164c8791260e7a642c33b06e9320e2a085669903101458e843b18ff1ce434a4c7d8eba1e4263dc09f0942106a63cca590a75311637c875d0dea1c3434c8c449873193c3958c3894ab09642c583e114a931de402810f044530362ad861695c306e43c645f7981a17dc493882515c2253a63ac6630e0a0d52639c55f18a931c6386878a98df08dc5ab4c33867614ea570c8d311420acc30a8c3305d60bb457088849867234c45082b313e21e3a617c2ed053d17de6068c2f181a17dc61988d098db1a6c39585ea98d7136c27189ea98d300c40b180da98cf00d40f34a1181b603540188b568bef30342fb8a1098cb07ec3484c638056078a630c5b1131d1a0e20480b90d05317e3278c398b62178a615c2570092088a603c455180d2b5643b8ad511012be6204841a8bef2be46158a0d112a21ac32082f5105a2b8461c85f698bb2a644164c2b95f2231c437888b0c820bec5708c391855316e54f883095f32be4545888a98b311543084c0d981a305a62bc58b163d315622c861098a706e414e4c518e1e1a6a627ca2b14793136515879698971a6c387837098930f7c4f54c0d981a1f0c1808a9f1111311e2aa8612988b05946204c43834a0a72620c03507c22c2c1ba84170a1d30d6161861492f306944bc4c1d94561e3260bc30111753046499845911f1303e5158a14981b0c0445d8af911112e7e5cf850897a725142ad88f895f30be43204a13806a2be23e1c7c3109a213c4338301141a21423e1c7c3110a21ac60b8c488f87284c3e18825101a202c1808c468f871f0c5e98ae11869302e0e38c4095c32b84617828d108e1ff44728915013e303c2358459127a24cc250815b0182035434a869713121a9c1868c4305592b866178ae1181e11ac22c8c0b1822101460684a1171a135c26f864105de19444514c11880a232c2508b8d09ae137c32888d495c32b844164c0f851a027c60788f90ffa239448a88d3114200d41598613182224f422a893301820c4406b89530d2a262439c82ad180a072c26b86550656251429285f10ba602341444c11806a027c250815b1821303e04f8c0f188a3074060831101ae1a54320873905de30144ee88a2988b030446080350622035c46a86950e7230564ee8c04981f302c22a8c0d182a303c60ec0351839303e0ad84a1013e036c34b869b0d321a9c4bd866f0eb20454210850900920cbc1e68a0d0f9a303a60ac15b0942027c3ea88bf1186230401a8c11961a1a5c34d86a70cde04540248c0f98420c344c04c0d9196283444c4c0b9192283444b4bd3982a302c2358459181e095404f815906421bcc37a86f912f61a643ae80db01aa00ac01880c1116224ac1468bd31821302e6058c0e94271f0c6068a13189631144268851141a219a625c88510d63126506886e988f28344074c45985630e461a4c43822a070c02489809883070c5ab4c3f8b6e30f62c5898e987706bc29b4c398c2a18442ad855f184609642c58c39056630dc44d4c39919a30de0d78b78985730ac61ac8d1129e30ce506889e98630cf42104c2b985e30ac4168831141a211a617c8a5117630b65068888985717dc613c8d3183f228460dc2b30c2917de04f85f70182306c34a80d7006a230460eca0d111d306e39c8311180a135c30a865111460acc46a4b6b8d322daa2fbc09f0c22185460d8035183e) (ReplayFast.packedGroup 6 0x36c65308418965b156c30a846f101a36c4320463b93b63534457863b116a156c2ae86151152213c237833b101a22246dc82f9105e21b40d78db48c7736bc31d8d4d115e276c5a588b10af22cb44548dc986a2101419d8b650a6a1d8c3b587390e2210f421c836b06e2135c1ec80cd0a4211bc4064d4d9b5a276e6a689db16470be444449db9a9a276c4578daf0af222944368889056e0bec584884f105e20340d78255013e05645bc8b231169353632089db115e36bc2bc88a5115a130c26384b3105e0e7c2cc859d116e21b46e488a9067635343b685349a9b35346e5c84f1b8f0adc4444d4d8cea35346e34dc98aca156c4278d7b1169371e4068dc5857222226e1c53f066a10a26e0c59d073d276e25f864111120a5c4ed4dbf8eda1b146334daf9b5e25d44574daf8c7e22946d78dbf11120adc17c82fb1612213c436882f101a06bc12a809f02b22c8c45a8d7b15e222dc35e855f14b230cc4544b238ab615544548b23116d30466088bbc9b7f36bc30a846f08d6203431e8db191522d2c458848f098e36dc4178737013e19d46d88d4d116a213c3468561116d36be31f8daf14f622a26dec159083636ee39780d49b5f31644588bc31b5e20325e1c33b1b7220bc04f815914921cdc33a8bc29b730bec4444db5969622c42028db5013e10726dbc405082225926dac73312fe14ec19d8db3965a22a26d8c55b0aba1854454884f08de35344064daf88de18426d6c4610c2936ae22388b09b3312841f0815f1b3136a631f86410b3a25f26d3c63f0b3225f43204da5887631fc06a4da3839616dc4d0c9a1055925f6456897c9b43056c06a4d9f8e821dda584c2b91611367601a89b983ce26e406c4d9b83ce1b0c57e80c101b136662878c7d0bd5365e387875a9b2b098c6334d9399620c824fbc9f70859364653f834a9b1f0adc30d4d8d931635966b2864c9b17262c2a3498393060c826a3c2d5059a0b6c0824cf18d6e1eb2673c5eb19631cac37b4c85889e1102255c2b70955309e19d8b13183f298429f4add9a8e30122c4c28315b9126630885550abe0d720e2c09f038a16244a5849910ce15942ae88f9128a1a344998b4b161b0adc45047c388aa2eb2346c33b06a22d94524872d0e66262c38785430bba0daa255c1bb05be0a7224cc5891296071404f891511ca1ff425589450ab623e419d8b0d0ed6126439b86751a9a234c3468933006a2e5a24cc33b013e1084619849903621f0a586c09f15fa19c46a68a4911a61a3449944ab83ae16244a581c50a82159c23584ab184d1a3634688a0895711ac1b084ab06820d1427f809f122a23943fe815904c62c340d48533183e098c0e586950d3626244c5866f12b207940188b57055a35e41848684983f284467380d512b216e405c898b0cce1e1c39483e90bc92c3613181cb15e21aec361898b15fa151458689331787030406a4b9f8222045409a80510cfa1a12586c5b10b6e27fc4a944ab922a23943fe8c1f11a60564131809f039630442108a490956126458685450a8e16cc5b0c3530e0a1c5a586c7790ee21b1452c8d2303be1f0e29a81a919e116260e2809f0aaa15842af894510ce23e401a833b039622842c480d71a9a030446989330d1b0acc5a545898d2a1a5c34d898b14b219bc38785450a6a079464285b10af22f0a0e4c5450a86072434641c5927a12840ad809f038a32c443341c5927a2c3464688f90abe252c2ad894502b6128404f81c518f61cc43ac850909ae1cdc33a80d5016e143c06d873312fe1cb44c587ff07b200a42c48335070211141af45898a7614d40ec85dd0a89071648a88e50ffa101c204840512662e7c3bb876b038a14ec29a81b1035216242bd8976838b0d141a081c506a61c0c32e81a90f8507162a38543038a2d825cfcafd0eba2e7a608c1cb0e5a1cdc4c5867512b2151c06a8ce7018202f4346c68d06a52c3649e84a1013e2c346084cb18ac215944a58cb111f12c3639b867502b60354398875909420304499845911f22c344338561164a252a608cbbd162630426c4c3f90711361e38f86e09b0b0d2c2144d83896213b42914d818056027406d4d7f8b0630ea6bec40b081a25da6bdc1af04b2162c5bc4d79851e0a4432e4bcd84fa0fdc5e64d7781562df239ec73d180927664ec86389aeb0bb44174d7387c200d42c3833b0a6a32441ba49cb8c96272c2f04d718ba2193a6b7c97f0f5e18e26b6c1cb1ad732742a24d49856635224e6cacf139a178a6b4c635158e2ef25b5c3e116d62c2a6b3c6990eb135962d88542980709ec6014d63856635626b0cd570b26357e4bf87af0c65357626f864a9a6318cc4e685e09a5f161c6984ca7893e18d43d687670e621e9c19d8b1316aa34bc20c85910b02182c2048bbf0e3a329c0d886669417027c2568a0b14dd356e01a81cb15de308415681e5035a095c5ab4d5984f60bac1964d578b2630ea6aac41d1aa71cbc06b4d5183721e5a6a7c3f908d614a26a6c09f02b22c2a697c407092e34bc31a4d4b8b1e09645a44d4985d60c9a6a3c7410dc5351641682f110d5350e49b8b4b1259350643d8b4b10f934fe50586309a7b1c3c39949bd84c626f269dca6f13a234ea0a6c3e702c62a5a078c0f1029a044269dc3e102b62a5a4f6c5eb0bc60f9c1ef89ec9a7306e450b4d37911e156c44d4d35837228f2699c30f061a))) (q (q (ReplayFast.packedGroup 6 0x15744548db911692e2e31d88bb0aba2e2a70fcc2f105d38762be8e1c84a7094c3d089eb1c3b187c3194e1b8b7616d44f54b6d880a127c5b649d393a618d255fc3e1157d38660ad89a69c2f15742a94d3d9a7a0dd25c8cb910ead288e22c8a229c2718ec45d87d30aca22a41ae85871c2622bc22084d71bf61d5c52c89950a6a18e470ac3351461384e2c383e116aa2a5c3ae876a9c231da45aa4b8b916a161c59e8b8b159d383e1a883729c1b18c44e885069c1718ec2c388ba967b16dc59e4b1782ca2c5a704c2b914511ae62028587093e072c6bd80c110da222435c8c7b16be20bc04a82f7053d1ae6396873113121eb415686090c6106d64ec826304ce094c0da86b9061219ca703c0ab054138161a7802907b20d9c454846b0702380e19a85349c0316dc4e64dff8a5a28526fecd9f087d37ee1f0850c9bf302542174df7888e11040a480c49beb16dc2a14df386be11641ae4df18ce619ec0274def84ce0c824e7c9cf083131263128c489bdb101421c4deb86d6150c4c58708996b365c1b5457b8af632d24f3c9e70ec1366e0b383209893189c4f54b2389be31ac60c833906d52ad612381ec94fb12dc216497d87ce312231dc63b11662ad44068d9b115e25f44528a7d116e2c8c30989851b4e157c427882f115200d444482fb1bd618fc14e886d0af2069412a8dce9b4f184c4c28da69bd729f445b8de98b42379e17c863e9b4f213c2af8c8d1151366e4be88a514fa22dc55a880d164618ec6d3888905f221b445989f51162059430a899b08ca213c454803504aa06bc6cd4b239b8e2c8a6f2c48f1625090630285fd04821762591c84f12fa2ad4161897d114a29f445b8b230af216844368255035e2de445a830b14f222f26f1c34f087d2c8e53e88b712fa229431f82f910da09540d7830b117a193c2d885c9116a072c5788b870a892ad653e88b7156a22a4542c55f15092ad653e88b7156a22d42aa8dc50c252ad655a88af1b8a264a55acdc5067618ec1b08a7d116e184c30a898508ba213c4588351080a375c21c84d7179e19342d885ed0a8618f44c5848f0e5a36da53ecb23109e378c4be88a5156a09744368a7d1111378e5918dca9bbf15945538619101a119460288ae956b18ec4598ddf11520f84591884f156a20346f185e90f0e262c1608de1116a185422e8b3d1161378e591884f0582378445a85b10b6e193c45e4de18aba184a55ac63b1166377c45483e112fa22940b283210df21d74287848f156a18ec459897d114a377c45483e102ca17ac4be8d931149377e591884f0aca37364c888889b6736cc4574daf87c217a2591cb23115e36bc4be88a504c618ec459888905f20bec436882f0b1635ec6cc88b51152156c6e64ca18b16178a591cdaf12fa229431d88b3164621b42c5886d04c635ec45a8ddd11520f842f58ca10f1137762328b309b5f25f445288ad0c7e36bc320859d0b4a0e7c243830b0ca222f26e6cc5511621014542880d0182027c63d872f163936be31f85710bb616ac6d4c3c10c81303e2f58bab8f1229645aa4b9192f6106a4becdcd172220346d78c0f116e2eac6d4863f10da15e44be88b50aba156c42788a904b206bc6edc0351b9f2ddc0f3497d9b5e2eac6d4886d181e22dc4be8d7b109d25f66e788b11b5e2eac31f8579181e22dc6e6863b1166159445483e106a2376c45e864117d225f26edc5b7157e37264f785429757373c31d8b911b9a2eac4278565057a11cc30a4bab9112373431d8dcf1722303c6e488a90ab622d445888af116e36bc15981cb1af621b4545848f175615143b8897b133e2ef25d5ca8b115a16c42db88bd0c7e19342ce85a5175537261b084731b1b306c4444c0f9b5e373c4588b91101a37342b0855f0aaa213c45488b5006a0d446d388af080a0cec1b887090e7225725c8cb91109e0afc6e68d8d116a155445b8dc90e6625fc60785370af2162c520886c981f06bc4448c0f10d937265478469115e11c46e788b10c7622cc6db848f094237226c6ca8f08d222bc23888a906762e444278dcf116210141a88d8d1bb310e46ebc73b0e7e2964387871f0a760dc40ec85469b1b2e4454784711b9a15042b38dcf116222a41a88469115e101431d84d7179e19342d885ed0a8618f43b8848f12f625925c8cdcf11622a3c23488af080a11c44548dcd0c7622cc2b0855d116e22d419d83e106a20dac5c8870909ae36345e74dd58a861ddc3b987410f7610e46e9c6071ab937461f08a39813e056c2508a389b9f2224159861513ea116445788a91b9e0acc177829d141a0694247863f0af2309a6e7c2b305de267a6e6cb291111372654c882e9b6711943084d4d889e184236dc2ad0db6035a616c405083610e45e1c97b0e752a8615e86128c772f0c309863b185a21b45e18b4b11622a844578d4d08d622a46d98db9116a157442781af0a6e22243b58a0d0ce2123c6db4db38c7615e431f8daf85de22226a6cbc30c2930b64568a8b05e6130c2598dc10c7d2f0e31d82b311112a8631d84bf185918ee31d8aa1115e2cb62308610954318ec308846b115211bc4068c59116222940608bc30676222462c861108d622a4237880d0c2622c420282b7109e00d46aa809f154220ba4edc255186d18ee6d78579114a276c5a588b11a9a22bc31d8b2d116a36cc6dcc4051b920cec2478db58a6a) (ReplayFast.packedGroup 6 0x36e2561c25d10da140c40680c1048e03dc427831f01b21a5434b89890e72265444482b703762b0c6ff88a8958703dc42782b7101a030431d88bb0aca259c23581ef1166070424f8ac30559140e07b884f115e140c4598b8b88c2377a389c0f7109e15842b288b7171622a2281c7d3101a032407b884f1b963884512880d1162030407b884f0c7622ec45489850c26378445b8e4b116a0f841a88e0f0e121c4c38587390cea265421f80d90a0618e2730c67501b138862278e209cbf15843084e5d84ce1e862c687a09cb7143c1f08e57916e38e64cd88889c43289430b855d06ba2efa70fc8b11696372e07b8dca9bff170c6f088b49bbf222415b86149b670bb419649e393c622ba6c3c0bd1b0d36ae40680bd01ee213c39c8309027a229415e8ddf1152378445a8da786a210fa6c6c74b09c9361e09880d898db058c1328c6d01b11986395869a88fb071c0e1866081ef03dc23e4d4f9ace03624b2c1d901ad1ae604a809f1c3d03de07b88a50c7622ec4068d4f12ca11ac4598465115e116445888890566184c2af86b9116d353e07b8d8d1149349e35a877092cb03dc4528d8d1a4e22dc40681cb11522d8c458844f08aa22cc44488af01ee229440680350566369c4b2882f0d7a0bb462181e29a4f20340e588a916c622c431d88bb1a4e113c22a88af1ae622ca516c2b31459349e40688a903962d8c45885410fa60d740648df696c703041a88a7b087a182c1568d870a8d29ee71c873e81ef2d8c07b88a914f636ca67bc58713b1312e5e18bbc94f7203431d88bb16c603dc454830b117a29ec459849f02ca184422c88b113ba1cf25c4c5870a6929260b2824f893e1422041cd790d09010623583f9070e010404180851a9e149c2438a5e81ef03dc12788b1101a030413188b7006a0c2c18f88bd01b21a5453c89890e7222d40e58351055a182c21e424f81ee09841278b630c22113c5248b891169310662580d8977f113c6fb4a49901a22bc21a80350fa2150419d8c59116605944b286970e1603641b880bd1831259631d88bb115e127c40683610fa2229c455897b14b22c4c4b28b55014202642038bbf0b2215f62c081a912ed03de07b857d116d170e0608351174d15f618588bd171229e445a40f7901a18ec45d80f7115e170c230857c8b872d8c308457d9166161c72b447d9bfe22d219eca590a6903de40680350c7622ec3e888a711560c1c1858309117a33dc38987610f2603dc3c0868507ca05342f585e906e622cc2be85b10b860d4432a84ef116103de45588a70fa2203401a8cf70ec21cdc3898b6301ee079435d86c313122bf419e8d7914920ab440680c1019622c4620847c9493203401a80d7161603040b288b108fb3164459433d901a028419e80d706e2388452480b7069e36aa07bc6a11156229c3e8880d006a33dc39b83090c7622ec0e182ab054a38dc06b86950d3619bc6ca80f70362197207bc4090d06106c23e84ad01ed33de18483070cea1b1469381e519ee058415586851cab035c71bc099014219725b1c31d101a075c31d88bb0fa2229c4558b63116a156c2aa88a9116e00d42c38263060e0c2471b882f1cae22cc72a88af067639641f286851cb619d436281e519ee33e4155865d0132035a72dc76d16a939662f58c7106e9395e131803502ca0f842f587931a4f19d43628d2701b1395640680c913c3118430a89e1058538de131815913b226f424d84af0de61bdc4ca872b1c3a17ac1f289ea9c0b025c32f4d6b8b0e2d524f0c0ad13c12d8e5b188b70abe22a45c4c80d006a072c3e888a711560c2c45e8b890ef235aa5c4c309060e1b9436281e303ca06c40d4826116ae1a146bc82ac96c7203413181cb16c622a401a81e50d76262c56688bd0d7e1bd42a285470b620d44458880d064205944ff88b296c7098c0e5880d0c7622ec3e888a711560d842c38b79036206a41838b630dc21ebc5c482ad0c1218ca5c4c1cb017203045ab865d00621c0c0f2835317112d8e18483070c7622ec2c38263039620343e888a7115619bc4bf872b16c6079429a85eb0c3e188401883a313d52d8e31d88bb0b0e098c0e5880d0cde25fc38f872b03ca151c2f58e0515da22ca406c80d11120ae45b186c1115138ae249863896c720345b1884f1c562222648c53519220daa5cdc621173638dc31a4e538b0e0cec24f8e51968218e2715c2c106c2266c45b89931c1622bc7158e4f94c22d52726c2c10c25392e31d88bb0ac2161c45b4e49834a07ba715c2c11c55391e2ae8561116a16dc45b4e2b9c561852722c55d0c2d38ae31d88bb08ba11bc23488b1116638ac4574e438c4218d26e2c58d0c712d8e4068dc516c539062f58b4716921e4c24984a30c3e1bec6db4e3f8ee238f64bd841896c720345b18b0f116136de1908309060e059c4f54b639b6e22d430a863b117611bc23488b3115e10145b18c47116d366e1308d9a9c770cec5c74db78c2a11bc4598469115e18ec45d836103960d4424f8db69c731c7c2a34e37932a1cea71ac4e109b227aa6dbcdb70a8e38ce38f87329acb135c6b24e3194c23882717c3e1094e2d1a716c259168d38ae24f8db69c5311945514e2786421bdc39585870bd538963878e0e968f2d1c31c4e238b1e18e25b1c33b06c2161c208849f16c62592710c63b1176292421088b1093e11544594db98aca)) (q (ReplayFast.packedGroup 6 0x2e465c885089387161c30e89c30c61353617b829a94ef01b453b832a971b12845c649c38b6e270c3d34d1f89be16dc2a287770ee61d043dd8dd3087507d601f81f499fb1d9c29b4c5f895a2ef25e7c4a713a52e0e30e8b82907320e41cf49cf939e141a5c5c35109be3752571c13f15c52b5e4898ad696cf21ec5a9c1cb16c52b0e1eb83d50c9908b62cd822c92cb259415649ff96b218c2455c2f7136522a630f8d1e914f0f84283482f8936390a32cc6590dfe0d1a406c5d30c9d0506076814101d108ce11b82330a891f4e267859f0c891f462e489fe841f08c4115859b041d1b660bd86d88f530a0415781ee8db305b403646b9889a1102349c5990c7d18ee03d80770a19141652c8d5684ff26544bd8bc1083103de3d48638814b03dc4278dc7014906d62278616814b029407b884f111206d43d389910c7622ec30e80f7109e392c31941b581ee213c6f088b50c7622ec052861d04fe262c6e685611c96159472388b7115237d41b38d30814b22f407b884f014a229415e81b51112306c4cd89911bc222dc7258565116a22a428288af0d722b0c19d8e308a0b03dc42782bd101a18ec45d89f508c222c445980c106a20f845a485eb0c0e33f43c341b5917a029445280f7109e1f4c444850501ee213c4528991057a378445a85651152392c123827f005220345b181c103da069429b81b50ec5141645885030a0906d613f80790fa222ac6d582350dd9029607b884f17162f3c123827f005203dc427880d0c7622ec3e888ab02ca02941478889056e266c45b825d10da06ec5a981f5105e392c2b284a711522d9c01681b4814b22ac45387d10c7622ec07b8bcf04fe01e44068165048e00a442780a5060e0c2413486850f661ec433e86a90eba222415b899b116e097443681bb16a607d44178565094e22a408a802d12ae0142052c27f001a20340b28bcf00f203dc42787d111561b643d387b10eba0c2418386690d0a00e472d869304fe003404a863b1176229c455848f093e129c24984a3115e1c7430f87a1116226d420680a48f43113c21646d984fe18ec45d807901ee1f4445388ab04d30c1c18486690ce61b643d084930946094c38e82691803187c2c286328f4319cc36c86350c72187c31087a113d6165c1344bcf84fe03dc406863b117622ac60086f30df225ec4ca875d179e22cc0b28c5f115e127c53586350a1e0284303807b08320c1c18483690071317e31d88bb179e22cc4068c010df21d74379899504fe03dc42787d1114e22ac62f844f08ca22c445483090066395c0b28e1d07c237ec28784d909460c1c4f54c5f979e22cc30880f7109e18ec45d87d1114e22ac2b08e4b0aca22dc72083e111512f3e60086f70e561bcc52c827f01ee213c5e788af08c218442b08e4b0aca22dc45485eb06d214d2600c0f7109e203467a8b8b91662f3c5c588ae979f03dc42787d30a06317c45849e386ca00e213fcbcf04fe387a281c4550f8618442ae856506b909fe40680c1179e09fc452850316f605644178c0101ae02544f18c5f179d30065e7827f114a140c34d872b061622f460088af18bf372c4444c0181ee213c23086110ac2392c62f88b6979f09fc4528503101a22cc0b283210dea1a64600863b117609fc45288b3101a059407b884f0a06229c4558435179e22bc2278d4d0aba158470988b69a9b22ac453863b11762034281827f114a22cc21a8bcf1a9a22ba5e7c16506421be43ae86f50d321bcc4ca849f049e344428789d90c6a0e9c30e861f0c421994389c74f09d109fe07b884f057a1f4c13f88bd179e1c4c2ae8e4b0aca0d743e188b11b7236b44574bcf81ee213c15e850311661414458861301ee213c2ae85611c96159445a88b711520d441f0837318e217aa282c8b301ee213c15e880d01921f4c71088af111226445118d53115109fe13f85051c1622da389c0f7109e0af44068b7508aa118423588b1115e22a406088890d72378406b88b50d2a1ce42e1427f81ee213c15e827f11661c4c5a588b08e2709fc459863b1176187431987b30cea03dc42782bd101a0304389861908c2035c6ef88ae84ff18ec45d861d0c661ecc33a880d1a2209fc45b850581ee38e4427427f8c7622ec13f861d0c66191c07b884f057a20342828bcf02b620bc1768888979f13fc3d8875d01ee213c284850f179e0f8451188a88a0b18ec45d861d0c661ebc39587b30cea03dc42782bd0a06203406487d30fa2229c455849f0926128c45785051c42300660080d88a0b058c2828e1b0bcd09fe13f80f7109e0af41934ddf8d7222226e6c0f71b9a213a13fc63b117603dc4278ddf050222dc3e988ad1bfe22f430e827510da163c13f826f00da0af440680c9029605d40b688b3105e129c31889d30f662f3c33a8e2101b6027c4574dff84de0af419384030ca1377e07b884f057a0c926d9c17f06592b0e07b884f1c9615945aa88a88a07222456188b10a0603dc42782b7144636cc459863b117622a407b884f1ca6261445b4d5381ee213c31d88bb0ac2354a6d9c0f7109e0adc5a547698ed22b3a535c99512f6127c5358b5e9aa7394c45b4ac38a06091c40680c11586229444486b91aa61ae407b884f057a101431d88bb177a2d7c25688b3105e05fc6d946b981ee213c15e86b910192b0e4448ac3116e03dc4cd884e9b9703dc42789911c96) (q (ReplayFast.packedGroup 6 0x241c5a589030ac22d4c42c43d3921e244c1eb83d103a6194c46285fd0ac22164300827b10ee06bc2aa890b0abe23ac12383d307aa376440b80351e26240c64288ff067614ec3b686c503960782789cdd9121e244c1eb83d103a617f42af856110b223ac2aa890b16a6205a6ecc913121e0f5c1e881d30bfa15544858ac31236157c475856110b2264c30a845d11fe240c19d840509be0d446ec41e983d20a82788c3d307aa1102329c3d507ae0c2c3294f0f85c60a7a785c1a512f13c1e0d28e069e0302b44d84ced812a2df2062c3d300d20f54062844897b306bc0ef4bb985ba18fa377c1b90ddd074e0e98912860b06145ec41d39e0215e4487839b07260c142d681d30bf21554485889310ee2ee412a88c505de0acc1924bb9986e21da0e9c877035e075c2bc83d107ae180c12381d316f2242a0e9c06b177214b40e943059e02243c1cc8ce519da0c1478385791e1529c61a88a7116a93c2e77a8f0b06162312785c8931dea0e641cd83d107260f5c13d82b30c0618542af88eb1e16241c6d98b091696118441c8817120623fc04f8b649e17187478688ff16763c2c40b4f0d893e390a785c3d307aa3214784cb5312050c1677a889305be0bac456830511893c1e485852d0ddd3c0678088589e0b096c4f54f038e2a092c12d86849e03243c449899b12253bfe0db86ee9dfb0b8c7764efb85660a7277cc29101720ab277bc2af14ad312e6258c0494a70f845294ef587ae0f543294ef385b609ba778c46b08aa0d6a777c49f13b13bb615b8a569dd704e406a4ee989ae3012773c49f13853b960d883451db10cf619e86bc9dc70afc0594e1f8b6e387a770c9490b0e253a76fc3890702156c1af4edd913a098c4264dc18b4a3702455c1b911553b6e1728ac49db3161c29f4ed7856e37826d4cda90c7d27a61cb89e895f3026457c4a558676295276ac603077217fa769c49f08413b4611f864a9d9f058c01880d89d9b01643c24ec7857a3b1a765cb5d057e0102764c5931c8536f62278bbf1c5236f24ffc97b132a27fa763c28106593b1607f82ce9d8715cc1664ec18976190275fc591094618e26b4c4ad1ad13af60538e1294cb157c53246ab8aa614b440681d282d31aac0b44ebb835e1f8c2c58b21163d3ae60e2884692f30bdc151441d8e6e1db420e89790a7536f6557835c99db168c2cd8cec998311bc160861a8ecb00743b24c6d806231b2628c09f1b7929560d78a5497c300cc6284b6186622d82341c0990d0516be24f861d0c6a1e9c3da8d5d0e72101426f84390f5a1cc420c87b10eba2f8411f8acb02720f3c00d85090a0e01fc331870506aa0e8c33987210b6e0faa2d4c5a9072e16ba133c32f1981094e13382528ecb33143b24c6d87ce31b24f6ccc513d929de5618a769cfb331c44540838032020a71ac32f1cf929a61578a689c370f3c70d497d879225f2635c3cd1c6911f600e847c94bb0f34635438594ba0e125b0c3cd16c1196619786589afb0ccc6be4d1b9232346a68cc90d1a3134a641b8d288f4b1f143d240418abe010224cc02709313ade1498c648d070a443414c19803e306256acce515a935166878d449d6b029c3c64ce58b3a3392759c877073d3ac6489839e9be7009c6f9435f804e0d7a1aec02706b922e605288b88e0f101c20486670e0e1c741a98cfe9d5f098c0ef4083806200ac0414dbd895a36f2756c48f083127be4f785489c6710141a8833b0a8e38cc20e4eab86a2101419d853b0ec61dac39c87110ce210f41b8841d016e00a404a80e89d530dac28084189d4f1b140ef4e3d9c7a1c2a628c3e302c60dcc62880d89d4b0d443b1876b0e723a44388843d0b660dac1ee8d7c9d47167431f4da181823682750c3e106d53a7e0dc877a9d3b0bac0de4e9b8b1e3a0274cc6690ea6139274bc91b073d3a564478e87112d3a4e52b877a9d230d443b74e8f80fe01f42f34c9f993e250a746c48f0a0d2d8626f84db16c12c8e1f0861d0b0e18c470687ad0f5e1ec4271870d0e561d742f0850f0b6a16ec0b18b229d1718742c384a30926386c4e54e898046009c223435b804e0d6a69ecd3d0831190e267864281bb0bcc06e426f864a0c9c13786d89d0f16dc5c54e85813e2c6a741ca61163d3a064ca86388d6707f43594e7f87c6059c287466d8cda10fa73ec339067e25da73dc33b0b8639c429d4e798c3a192a721c33b1cd11a1e1708e4283f70a340e681fb0356151c34387709cef10f4306c7410c1915b62d981fd0ad939d620284ad013e2d3a739c33b07c234f45894e31872e38c2738c7410ed539be52b878e9cdb0d440608dfd0a8539ae1f08e649cd32d0431b4dc99b92178207bc4a702be03da5d4c97b132a2ea2721ce430c65399e217842d066a123c72849f793ee10ba732c15b094e03da731c33b0e621d9c589853b012a396e0d282a09caf181c21e4d5f8b0e357c6a94e4b93de178a723c15f09422e422eec49f09be18743d687590f7618c428385dd1ab9390e31180a49c73159471c4b8d880a2e3271cc46b16e938c61ce84d09c43331c3204e1f8b0e2732709c2e1053d382e04f84ad0e6a106a6efc1b70ef5375617182ce940b28143d64dd3836e28f26e6c1b70f2d372e25388049b8f0e0c1de834c9b73233412e887e8ed3161c3b48d529b5715944c84d538b0e14da20ac6310f5a1d9c29e84150f29) (ReplayFast.packedGroup 6 0x3eba7bbcf771f6f0b8c7dac30111793ece0d78f489eef0ae47bf884902be3ddc04a877b14560a7444381a504aa0c8437986f512f61afc58d8af111f63e0c4a34fb19e5a25427d7c2b51d253eb6562877a952b2a543bd4fab87420faa757c1cb1d5d0d565d3870306a93ea6256883e9f4f167c7c94fa59dda1e5a7afcf5f107903a615a80e89f4711744fd4fa19dda1d7a7cfca1f1e4e227a7cec09505353e6e18888a49827162c1f08c129f330ad47934f9794ae1e0a4ebc9d713893e56795829a94a7162c12e8a5318ad038607082a09f2716641cf4d519aa20a7258fc579163d3e4626f88a69f1f14b44664f8d93f621aa7bcc0ab1ef13e2e0cf87749e5b0c2c7b78f2d13f6222a7c4ca2b142d38f619d8e3d06d5313e62788809f0f06e43be4f859db628f27c1c55b1c113dc617d8f709f033b6c51a47d38fa6190431f84bb0b32321a7bfc0a71eef0ae414f4ab3814e0ae45594e13814e0ae47094a9583722a5203dc07b0a1d304625b8c109e5b3ddc7964f7583962d12796cf2d1ee93df651580089e5b0c2c46388d108ba23244458311114a3cb415c82e3053a3dee166819d142d3de615c8f0e9eef11a47b74f758616232a48dc91b10953dce3208da90c7e12ec2cc8cb69ee30bf44354f6f86162342322c64511a53db64378d399a720a8a7b5c33b10e525ae385837081d303a401f8f6481d302ac07482a1004625aa540c56115013d9e5658f66818b031421d4dc185d2190431f8ec31b813da601080e89ecf10fc1a888ec9ebb158c7ae4c4d989a21f27b2c0ab13ed3d8e1f088ec9bfb2d141a88dfc9ec30b9c4354f5f9082210c74388349ebb0ff41c34f5b90f621cc743888093cf12dc4f34f5985be22127abc87f1db62eda79ecf3d11353d56171829c89b7136c666408f881a023c21e4f538f0e178a7a8ce9511393d3e0db87829e9b10141a88f4508713d2e0d28f49867636c429d4f47912a137c2028351087222547a2c33b1bad05a603b81689e87133c74b4f418036007c21f4ef380423bca79fc59f190d3cf62968a349e77188c4da4f3989be37b263ac3cb18e93cde00d801f174e1fa204dc4a112f62c6c5f3809b014606a432f4f359db61e0a799c4fb08912f9e19d8a5912f62f9c5894f319e560a82797c63f129d21de30e84ad10ed3cb62d788d2979f18745e74f2b836e28ea794c4b90996321a793ca5714753c9652a88089e3b3c743284f239b520e7a790c3fd17913c7e27b86549e3b13dc0364839910620e44224181830205c40364f1b9106168c2cd8eb09e3313cc3264f178676324278ac30111713c4e173863e9deb3bd443e4b99893e2e62788cb2118653c261f08c909dff12f475845e797c6179a77ac59d073d1bf637e867a975b115424c8bac9de700ec0364daf84c636ba72dc55d0aca0d726f7c8cd0a5a285a321c5a50c8519fe33f83469bb302542154817902e24da6e0c4bb099e3ac26c8c4c911893046264839e981b0dfc5e2c349073d2ebe55889309757171c1cf4b8d8c8236a425b8eb0968717242ab85fc87af127c1eb4b3d8b9a01b2571c0fb09f12b6647d856510d12b1e48f84c710752b0e12e8cf494b72ff406b49e78992326a4efc42f012a035a4c6c4b71189256e17e89de92373b6c3ba406180c2256a48bc0611de5244e0308a5a921f01846e0490b80c22b8a137c06104dd1b6603086d88b1301842c4490780c22d0a13cc06104f10e7e030839e920701845e248ff80c22eba136c06104d923ae0308ad880db018403641239db60022083c1230256122408348c59b2210a2456c2e70c810f5e1eb8b5e811b021c04681f29127116442cc55f0c3120e676d8a3a902f14b43cb47df924a2114266894e874b14241d2850c8ddf250c2b089408d830f84329cbab0bc117762da86b08b1b059c6f7406180c2244a29fc0ab01da110e01f89f687ab161c59e898d16a9018644983d51dfe01821eac0610ca6231415e8ae7115a2b0c188891a82330464117406180c221621e9ce5b0a6d0f461a88438878f1174221419383260ab2030c06112250c16311830487370cd429f43998b1a12bc31c439388fa0ab2182c58f0c65074e17d89de818b181c654406b833e06f2030c0610ca62312034c3e113ce143a030c89303ae074c2ed839900d601841cd8393056601a4062883905da36cc14486ef1df50316182881711260acc0348b4b1206031447f80c1013e0f1c01a80d70d2e25ec58a43c7860a205c06288ff013e224c15980691696240c0e987df078e0f441ea88eb08d6303429385211216052c2478c10818b224c1598dad00d30c1440b88930566075c0e985db00d601a403089071dea031448183d3062223fc45c82d715ce2cd4377818b05120cb2062c30501890f4e0eb81d30bb60e64035806107360e4c26f8311171a301445c883913760b5c57385dd053e1bbc48b8289141a047c196430591260acc182890707a61b0447543d387a62cec47f43d39622240c44983d31de921de19d858708320f5e563863087a710140e983e107320e6c1c984df14aa0cec43b89cf094220e437780a716d1074e48983d303a6205c15c889283a7244c0e9890f07a20f5c2fe85610aaa157c42c890b11d63c2448983d30c1e3c421e9c9130ca623141e989071bb2205c182c46f06093766487891307ae0f440e985fd0abe23ac2aa890b07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3520ffcfdf082a246c16482ab054e07fc356c69704c325ec65d88a913d612a460441ff81823f7c02c86cb01b63ec458581db04c22d5c45481ff13d612a431a8b590ce21ab220bc38b04c60c8437986f512f6265434c8fdf1c3a37146824415a09a3f3441c438b99aa2bec68a419986120662130c8e311b6238463988d683330984185809520ce246c0508099082e1e9c3d987ad0df619d439883211996016434286cb082a0e2c254847d1af2066471b44158cea1e14684867519961a1471b80a11af2026423e80590d96066616481a9033207fc30f858108291e1666586890e9e1a141648b9d13161ce40508099093e125c20984e5180a1e144da87a3851e35e43d187d1a0d2239a3c2c0590f0a187c68d85c113d6345c68c895f11b61f4446f4417882e1d1e25485910c71105e7ef8261012a419c48d904d082e18d430f82cd10ea081c3a3874513d51fa640087ed15621fa220bc49f0616105c66588010fda1a5455887391e6d105e20b849f1fbe0c2c344874f09ca41b483083210de21ce4602906aa0c33f7c344874f09ca41ac60287430e7619d452c9060a0db0304835c8a913d6346c68b90699562236a130c09520ce246c68a86f50d7e0984018904d03ba2dea332c9951fbe25ec31a86391752342430f83ad0cc907761558cc903b9419e8268fbf10714196443906390fa2ac443d4dc5895237127efc6211fbd418606c81db0a7534760db82a28afb347429d857d0a69417e0a58b0aa0bb14bc1cf4d1d892e347282dc5630c05416645882e110792ede0cf8bb6947f33d451f821ca0af0e7c297800899fb1eb40d78cfc9ebb0974431418987f23d740c450558aca1842829c297085941465ae82b70081413e826882d05ca21aa826c2e105be20aa825c84520933cac780504788621e7c1a549f385c627cc787504585f63bb43c150439e9e3d522a6c54d0acd40f62278aaf2079410641e8b53108140fe25b8c86a07b0d745df503b9382123281cc6390b0b165c2c2871ca06f125c2038b4ca06b14b41ae5029835e40a24d6c2df135940ce1df8430a06319cc39083eca05f23c44958b53126d3d062308e5e98ff332c63f8f40a05b0f241e59024a05704ac1df842aa05309544c150278e720f42812c50d1b2e0dca811c311117140862308aae9dff12c477f501f8ac616240cd501d8aba184280dcbbf1cb6184280cce5b1bed405e32084c9096e1a4c1cf50158b1606bc37986f50dee296435f872b0a72079c1b485eaa02718746b05011803e00742a3500f8b2214d2681c159137a340c19045778aee068c298434386861082806c3450d6b35e435a46af880e1aba7e5c8651f3e208a5cdca570ef91c1e2028706802b027400a457f8b0e33f2038c01900e10bf62bf82fc802b0cfc00a456d89262e6a03dc16300f501c60388fca85fb18ac2b6420985fa0822737c2b71cdd190e17e864298eb007c63a4f5d807a3d72765ce391d953bde0538a349de30bbc77b44999de212621dfc3bf06953d861718f60a0170574190500982b2027c06a4cb9997211ec68241bb856a06ea0b4c01902d1401e4cc832096df2dbc1514f87853a3e1c41550058b423c4a801c2c10c2936ee04f8dbb162940062b8853096b715945ad4fff862202927fec2c1056e202a7fdc561132222824ccc15113313fe669b86109fef0b8c31f86411b5216647fac4b3073d31e612a81af18f22bc27f9c82d098e2aa2020c46b093201027f8cb53112d3d5e7ab88409fdf1a5c06b469d82b2027c34e89b699f7054467d4f859f0a210a7f6c03503c934d669a829c8d3b1a7406a4feb82c200cc5bd4c8f9a6a22022ecc6030c0a16642ec4015809606cc0168015191d3fa6261863c9fcf043c20c4ccf999e1e9a7f2c25d194135361a084189443158c51041bb837635327f1c4a90e293f8620283d09f3b06947ce4fdf892e18d27eec351174e367e6cf85489fb72b0410e484f909e0b844144fd9814e0a82241c483081203e27acc2e31eb13c161258f049faf3e9442f499982c21a12487c165013e12844cc4209824212ec030890f041208ba737c2e11cdd3f5622c86149fa73b6c3a24fb181423ec27e8cf811059281619d8a050c613f3e4cd89389ee7218c7b988289237246c414407b8dea1be434c875d00f6036a7e6ceed095628ba7e5c00b1be12666190899902213f26197853c9f8f3cac1514fc584aa1f8a7e1c2c7053d3f0617d8fbf05f63bb475a4ae195c220227dfc2b7053d31562b28c549f7b169464d4fbb867623027dcc4cf0976326a7dbc6a10d093c166008f048c7718ec06c4fb18056036a7d1c5450e3e1a6a7bbc701068d3cb63208da91c132f442684db786821082333c6670ea5258e796895112c611a44fd88a2952b0c246db49639e5a24fc46a8f7712a6254449488a3152a1eb439887b30df60ae424f8fb1110e0c0445e8e131092057c190825504ba21a44a68fa30ac224d4704840512c623ea7d8c301117a0b7c74fce9f05393c0e74f8d4d814e353254ac2b9093e18d431188bd1c2621240af849f0c6a188c45e86070c722a54379897b16be025414f82df0b26221a54ac49f0c6a188c45e86390af2188448c88e710023c0c1908887048e0b7c54a4f038612127c31c8c010b2e36de7818db69f5b3eb44434f779e5a235449f88a31f620ae47bb899312513dde7bb88691f6e) (ReplayFast.packedGroup 6 0x122c4fc40038616002c0ac8003209a3eb40058159000641340b28047158a1e5c185800b02b20594001904d0026011c41c82cf00360c1c20a816102a22fec328864f09ae051c60287430dca04148268ac5019e04d42c38f84826b032482885c91eae2d4c3af40cf9fbe18cc31c86090c3e12a45798fd313d5011e8268058802741347d6904d20c62b143bf8ac515621e5a001c0030422002c18f816502c205440ac82c906160c1c009801b008e1f0440082e100b3193c16681a315d1011e6008fdf0182032434480590ce619a43a786cb0cf61c842728c050e861cec39f86750dca1b5c4bd870f008e163c2cb858507da346468b8d0506620cbc4719051019e0db446b4047980218cc31c860909520ab400881c30401004e3f486890cc619a4342874f09ce1fa434e86ad059e0b3407781f7026a011c14781a70386087434886ce8023087c10e8011009d000e0058159063e05940b08151060e000c009858f00363f7c6008dc50c6634a410d860905c21d0c39d82cd0cea1b9436b897b03ee3414579821f014237c200dc0c1086a0c1c0b2816102a20c2c3d38739180a3cdc5d3868906621d3c272838d071e006a009c00b063e0c1c00180c1086a05641a182cf059a03bc0fb85930025006e2028435060e05940b087a70f661eb439c86750e62301479b821b19722664310849710a5004e009816102a2006c7ef8c010c7212a44f587851a31006e3d387b313121ce436b8f37043e087467d89990022006c6bc819280070c2c0ac816502c205443f48cfb13321fa433486890e9e139c09c858f0d3a1ab416782cd01de07dc02380031fbe30046e287148007000c2c787b30dae087c6f884a907522d1a09cc7e904220d0c00987d1059e0b340cc80ef03ee064402381358b0a3f7c0ed87b0808f006c7ef8c011fc618e200dc7a70f661a0c36b865f043e004410e40138e8e2382007c7270d45002e007800b0182105a005c00f095a027c00582c9008e29ac13084170de604f400d832104b608d40098752808f003c256809f0d1e002c11a825b001e12b4164830b0fd2004c3a98139082d004e11a84ad013e1ecc3548111022a04d410b86850d42120c705400f8016003c19086f10de61ce44ca8fdf18020e2c009858f1dde011c10dc30b0612301406084e5174e1d2c1988714808f0c2c19086f30da21a7437a8699060e0c2416681f7043e087403881a516dd004e005800f0442011c009800f06421bcc4ca8fdf04350e2e254859713b1086e19086f50d32332c378873906160c1c1848c05018213945bd874f00621a22023c00f06421bcc4ca8fdf0df21d7418580470616002c00783210de6265434e86ad0fd2004c6008fdf060e0c241c589d90b2e086a1c5c30b0016003c19086f3132a1fa40098c011fbe12a4184830706161a74356821b93d6077601883210dea1afc1c58b7b012a0772009c00b001e0c84379899518021bc439c8013043608862c98eee843726547ef830b0612301406084e5174e1d2c3a783310e2a12a43324047893e093c332813d0e25004e00783210de626547ef86f90eba0c2c1848013093e093c332871280270c24183830b0686002c00783210de626546008fdf12f61b4437a86f104221fa43e886ad059e0b3407781f70d0606640c8822113b218d43d185970c0e25dc0508047083e004c10d422186860b3410887d10332082c00382cf0d32123c110806f00da03ec09f883f107a301c422419986860664166400f8016095411a825b04ba0c2c18484130ea61e9c3d987ad0e7219d4398800f080a03045de843d0832036405089e2801f101c00747539fbe1f142cb8638880f1ecc3d687b10cea1cc43ae8ccb1a12093c33486850ea613a46518621080e214e0508d790f291e8e3f4800f0d5a19a47ef903886870b2442782e11086266c422400f8f621fa434e86ad0cd20b3c3a980ef09ce076c2c287d10d3a0b3435687e90f5a1cc43d9800f06861e8a3e8c869129a266c4a8434381420d0a3d1c7a70d3a0b3c0778683059a1fa434286ad042219740c8819995d2193a007c1f70dae19d40078095014237c40cc44138612002c11a825b0616127c24b84a90f8a1e9c3d987ad0e7219d436b8221180a332c74c4221893e1fa434e8221059e03bc34142218cd21a142548497093e1a7435682cd0e3a161430f8413001f07dc06a80db00e2088400781ab16ad104e05084130f461ada3e2c25504b609746008d190e8e3c143c2c7f913361f123a3c8e31336214a357c93113362172356c7d111b91a7616482e120b22124558883e83333324110400b83321a74379800b046a0c8234ec4ad013e0c2c4bd8a6b177a1a72005c00b03311a7625686a7022203bc55b9064801712b404f800b0d1f0c84379897b132a2d644db400b882e006c256809f0d1e1ecc3d686750d521cc406d8115084201e400583af173d1a3e20b801b095a027c4db863916b21cdc33a86a901b6045403c800b07622e7a20bc69d0c0e314220ac415123506661838309033109865358757049d07fe7ef88a90e8e27aa0edc621092e1aba0ccc1990616076c66588010d2a1a5c39c8a6b0ca23ba43f441db8332105448d838b209a07fc3d987ad0df619d4398832101aa036c7d88cbb05560a9c0ed8b5715821a3a0ffc199082a246c20b838b1fbe07fc19082610de507fe7ef81ff0d5a)) (q (ReplayFast.packedGroup 6 0x22c42c986f10dee097424989890e562bb418f86091bee0d64579889b111a27b21d2c0c1074a20e444e88b10de21bcc37b858f04ba1ce44ca872b0c66181c21d84d70a02179a1d2c0c106120c1c0b28e290ca2193c26b85c918fe14346008891111a223c44d83510ada10fc3a187390df61d541d28a948a1b05943d387b30f621ce437d86750eba10fc67a80d501b232fc286825b001a0d9c01c48b19072227474d86f290732b0c44e472780060c0445c872705c2216c1668a4513650c7e00490351bed085e001831d0192085c3828839063e3c52429cb0d1b590c7e00187271142000c393886b00061c9c18f8898832b087c111819504010c7e001831d01920c7c558864f0b6222542308b2d071a407444b889b0ac2164c44e8853111d21d60cb820090a73a447a947058e0a3c5210bc2171e2920de4918dad1271085e001831d01921c1410b88371073216c4f0885e906f000c39387c58f0a226418e80c9165a11841c6855d1cb637dc3e2886a8fd3194432787d189ae16c473647c584ba0c8437989950de21ce4450888f1136225c1a8869f0f47030472b478580062252393c2e1056e0a7459a8f4e842f1c14001831d01921c9c42d886710c6217c4258dad08c2408455182c310c2215478082170ca20d442c981a50182135c21f87619ce214da393c0030e4e1d4e0018747912a22647a0889c8e4f0b8415b899b166a248a382c70510c91c4e49280b7018224c42258a428e0b000c4929049113d1b3e25d8c868d5b131425a87508ccf199c27246a38a96159a350cce515aa1664440469d834a294a348c4f308891a3e5f1895e8d070cec6aa467b873a14c2332c5b112bd165e04f84a10269161672d84468aeb2d5456c457392da01b2281c9970c7113de31f81a5163d04d609a8da089cf1a5c4bd849d813e317a241c2e31dfa400431f448187fa2c0a20bc5711d61105654e8382876304541d8863688270b8c44f4407804e1f0a1fbc49d1b6d0fb61cf859912710eb62b8839e871f2d2c28182c2871b11ac30886150aca0b0a1c5c55f0c250db660988f88687141437942e989ae3d146f6426184aa033a10bc99b0d5e2eb442f40ff8f5a1d9c6ab401394ae28f2001c30b002610440018953060222f417488a31baa0b8c10b80ff1b52098431f42e98616004c18088bd0006254c45182e30c8236a431f84b304c33b0c74b407980f2095401c42458c5626d20edc301116505462f48be50a19048e2cf84cf0c79004e009812302a20c0444482451132030432884d71902027c41682e9155212ec0ed42458182194426b8c050e8619d48048ff2843718fc2b7839e842f0b8c79641dd8aea09142ea41518ca2193c78a8dd505c60b342458da902a1048e00188a10026000c18088bb01821ffc32884d7180a1d0c33a9009108e0b84091805880270c04009407b8b3e3fa2009c01300f6225c444800311422ac444c865109ae13cc0ed82e91ec220b44eb8ac283b736a431f8be9190d01ee45c800300f624cc0b0c2e3059a193c6d486410aea2f441cf407b802601ec171816080f7076c00187fd122a24f4183830902ca07747ac82e11586097442386f50df2027c250890f0d321d7458e807b0a1202442408fb701f10776001893d02ca0c2418389150ffa032416780ef1382253c10b8867188a098c0ee88f919ea198c57286f10e0a25144c5835315fd085e73784ab108e221412e890e83b7000c558893305c636a431f8641059a15cc7fa4199894204420b0c2cd0ca2193c6d484f302a315d41cf40138006004c20881511296227449788b705c60b343278da90ca219042ba84f303b505460018013042e06640528c730ca2193c27984f70b9a171c0a88161012a027c130864f0b8e173442382e1059a0a8c0d18cad0419054645087cf1132223c643806d1b52167c1fb82e902a220b4646884c82c3193c2e385c90b62194427981611336059410d826185c63c8a10dcc7311f225144338b0b03963e8a10bc933112e22c417186411b5218fc5e88f928333000c00988b9113e000c2088199129e0b8c3208dc11c1106660cc894e83b70184268419985c636a20b0c93d05c619443278da909e62eaa009cab11266225c4978ff71161000e18580130006228a023c3cd008d04e60988eea80372c545e18fe08027000c00d8309060e04e4310861f02c22274310861f11221f34446889902ca127c4be850f0ec21d5c37d89951b8a004a0b0c6510c9e173426b87cf11221f34446889902ca127c524873d0eae225c4ca8ba909ee18e403683ad17d504e6001801b1132059424f89dd13a5006e00d81610c42187c0018307061204e2009c6210c3e004a09cc8910f9a223455888970ca2030426b8acb02721d0c6e282530df61c5480341618036000c18383091562194426b81391c3a37147ef8633112e30143a186fb11221f3444687151cba401a0a8c5890ac2181200dc3070612058400181510f9e006c03788910f9a22340ff4161800622720a8cab10ca2135c09cc7a70e72337a09ac72f1779033e6ab81af1d4e1db2023c3cb1bda240200dc6510c9e13c459e401393d6094c68940039e2a000c1e68013120a059400d8837013e098200dc013120a0b8416681650fc20f34130809512c20a8a009c30b12320f341e58ab11202004c41b809f095a30b2009c2e100b20b8456287488017) (ReplayFast.packedGroup 6 0x36c462b491b8e72231c46689dd1fc1243e04f8da091b70c2c4948003104d22ee234844f101e22ce5a988c891630e541ce85aa90a71d9c58c4839889e10a20fcc15b094e164c31186370f661aa436b8c2b130207e4124821c906f0e541ce85ac8fbf298458a47c584b22f623d2c98b15991e8e325823518911e160118f688e8f21bc393c1af10a11c8612a8f5c8e27188c6b0467b8cf613e2377c3cf1d9a170203cc1a300160b52039c00300f201cc377885b0e260be442647139b5218fc320859d0e0b12dc65b46ef8dde01cc03c87051e2a0b9c2558f131b5219042ce903e8e0b000c44a82f91b5218fc320859d17e633aa348ce250e7d01ce039884d00e601e43e382168aa3362c384438f89e640ec348438d8c4622e2039c0731e2907a6227838e80e701cc377870500f212ac45085511f0220b404e88970dde0c741c68899094e225c0ac86ef0e26119444786cd113a194453c84d7113614241a881e90ea91c4e184830702b2030444886ef1cbe22743668587094e399431c83e70f6600e4730407380f201cc3ff8217114101ce0398f148aa30324281438f856e40640da40738dde1c1403c8211063a12ac3e68891111a0e3c44b8f81105a05641c688991b42129c34b86990d4e265437a87590612045431c832112aa01cc1838e5d12dd0e360648461071a1c821c7c31d0956113c72f80c90f9e0e3c38987a1085e0eec7c089e909a613cc78c8489190a0b542a882050ba91c4e25580c91f0202ba382c0790dde000c42d8003112a12ac78a46f9867e00b462046ef80f2227c3fd8217860226b445c407980f2085c4338f1502c22132209c3e117b6193a10bc21700f220a4425841304ba163c681850d98721bda209c15910ca000c42d80c910c638a442a8dbd10ba030453c886106a207a434a80d501b200cc04b800310b6218c714885516c6073c0e6801506121e920f4c0c10e72277421f407980f207a420986ef0e261434382886b02b2225c3a384650e4e2b0c37c888f0ea71d743a7c9dd1bf51d1e30885650e411c9e23088988e43407444787e9113514362868f148e27000c78a8895056e410a382c0030192140c43c88950006315447682b716960d9c48f46ef80f207a410b800310763c54416850d856e27cc30a441383d2085c28684130dde1e143a9889d0e0a18442328159112e030444787130d2a368406c809d012e00cc44688910f9a0c1c184865114f21a1426b889b0cba07346fe4713911e030439c865114f2135c6d3889a8e0b158444e46ef81921e14281c44f2035104e00182b713363b5c4c8861512461bbc2b2844f11ea1fa449741e980f2085c44188450826227c0f4893b15861bd434c825d0a0624c46d08301012a22e417182a3034a162c5608a3e8a0707a449d8ac30dee1cac3798a59000624942c58c1311ee113428180951c0610ba281c70515861bd434c85028e0b000c4928ac30dee1cac60988f7089a1bc44c580b7088e29d41a789430556151a281c15901a907a60018925097e07a43204413913e000c492836d92920db41d2c2e31e290db63498b8c83d30c0420988b8832702747024079842e01e40f48193074a140c44288a115861bdc3958003124e0adc512836c8a07129c281886b094e140c0018879056e289443986cd8b0e39aa281c58f0a062b0a1d2c003107620ac561882d0dee0adc3958a25182620d20c9c003074a064c49388531279064e0ac80030f8a0adc0c988791b5a21f20c9c1590f8a0adc366858f02b2097419086f3132a18e43788739144a36b447888dd120a1fb438281b512560304183830903251c1647880c91cb615745df89370d3e24ac1a887a28d9b1e14001891f056e3b5c5a58b5b124224743f488ec874b20ec41f8dad03d70adc41641e980f207a47fd894a83d301e40f48881133621aa0f4c07903d61b343828003074a248c470890d12d211940f443a593361e1472f844f07491c162b0856511c224340f4c1e911e91b3610b850d9086266c41641eb800607ac4c8874683d7158441b82b70e8d065648f844f125501e610b8883108a253c0ca8079113d06562c9815911c624443fc825d06020c844ec86f3095e126c368899511521c743668307061219a402481948313135c70c4079842e220c4a78189108a164c25386390f6605644ec824b04b61fe448883090ce61c843d8875d0cea238c0f481eb0182368406c809d00f107ae49889490ca2193c26b84f30b8e142c7d58eb083d3164c25386390f5a1d9c3d9867502b22764125825b0a6e005407b853503560da45ab80d8831325240c48a79128506264228705127625240018925063a03242a0850d11ee0fe422f871306be0624510837f0962109c52f81eb03d11c4e2778bf91a563bfa382c9490ab2158c4a188f70a1b0054001893b0e26191c0ac88e312221fe41838309175e0d445b182a5039a143401985e781b21a542b6c7390ede2f9421f450d8d12198c3a7865f012e103473b8da50c4213920c9c15906421bd434c86f30da21bc44c48b7b01aa3fac0168097021e1a146bc865d0326088a1b3cac31962304a18fc36707d5085e10b831f15563c5218fc003042e0c7c44a8a9f099a411442d431f842e227c00181090c5e1f7c54f42178e0a1c9c43582170e0a1c9c4508785063e0e961d28896863f213418480c9089e3a2472f8839113a))) (q (q (ReplayFast.packedGroup 6 0x25d403d8599073e117c25f83f90a4213b4451845f097e0fe429084ed0c820bbc1718fb511a90ebe2ca8223075e14e220ec003019201cc494893512a2140c43440c58e721ed4062423584ca07920a3c1cb0ae5010646788b310a2222c069880f046a230402088c7207a23244288b531bdd010644580d3101e22cc4288235118200d4467804111961c6c45d87470aaa26c446640418d4a222c459885101a6203c11a88c1006a01044678499083a23340a381cb16a6183c46489b1034a1d2c3a38979114a20c4146809f17fa1b6a20ec88b119e22cc42880d3101e08d4460833b006a010446188bf0aaa29e462c88d51192101406089f3013e028404c8831062222943a582e10a7610743b186750d8a1ce406c81e303ce2b2c099807d08f922ce35282b711151b8e019816301b11a9646789850dc6185446086a5119a214444580d3101e22cc4fa8455118e232c522871b0e8d22ce460888b01a6203c35288cd11662142371c6a5119a2144467855f028d16be2ce8fbc846b233c2af8611028e1164232846b119a232446388cb0dc61d0c33a890f111628cc46985af046928ce2958a328e371c6c52488bb1115292638d8041119e15544668c8d111620c47858a45806a26c67888aee8e37233c460855f0e3625ec30884591192101463d88310082222c17b8d3887270a3418783929177034c407871b03ae01046468831195606944bc87468e37051c4668611119e1cec34b871b11aa1b8c44588c908b22304593883100820c4445282e11ef60a8a38dc147119a29e446746e3980a137c11aca7911a9051e30880411116034c40781cb0e36051c460803511762d4c46388c908aa232c11a860b051a229437186970d7a2c9c0f18831034a26c2371c97b18f620c451982e111a60a8c24f8f4a846b184444580d3101e051c4608b531192115446588bb0dc6034c40788c1118e00d40e58041118622fc36e86970d7a2c9c7f681e3046a20c40d28d5b12f221ba371c6111116034c407814711822d4c4648455119622ec463871b0dc63234519c831198e3ee432046e3932a25ec46588c711a6127c371863493c7028461846e3893e2f7a0a3c71b1116072c069880f0c22233c232846b08b2231c46588c90182165c41889e311a616bc46a8a330dc61b943a08c0509ae19343bc814694670ab414688a50ca20b847628ae3059d278e7dc8a9e84830fc4120471b9116034c4078611119e1c6c2cc863f0c7a0bec4f188c111762d4c64c8e3093c711942358e308e37222c069880f0c22234c519871b0c22233c22a8c73089e232c46088c7093e278c41882f705c221bc4528a438c463b22519c0d3101e010446782a3034a1c6c22a8c73089e232c46088c7093e00d45778be70d791c6e46788c916a62304232846b118e232c2d78bef11a915ce38d86e50559051e2d885c912be2332059c5730ca2051c1674041919e0104460855f0c220104460846508e202cc02088c108b22324238880f119e030423288c708d6232c04a88c3117e28cc396873713121ce44c58675180a035c26f84e111aa36ac4288a3f14f2233251fc1cb12be0ab411f80829467101463d8b5f177a234c2478e20944328cc58a49ed8ce237943204041919e222c02088c913da266c42849ed942e034c4078b531f1d010644580d3101e01044658361012a233c4cd8851207a231c6468a2110620a5c17b82fb0c2627b44694a21919e222c4cd885101a6203c02088cb012a285c5108b13091e127c32088d29443064401a88c3117e3e3c0e5872d0e6e1ccc4c586750d8a25fc4af8c6901ae07946908c6e8adb03042b64a058ac23932020c04101a6222a020c8cf140a126402088c908aa37da020c041118e02544f94a0581660106467846109322efc4648f41008127e6235855f1b1127ce069880f067610140608b151aaa1cb401a873910a2170c76b88cc93db21bc24f85610abe1d1c4608593184d278e069880f119e266c4288c8d1182139c63988c889cf139c487473d800220c235ac49f0c3a137c202873d180a0c6418b81630e761a144bd8b5f01421ad24f0c2e1106125567768a169237056c5e7404190a2203c0208aaf11822d4c466474b834a2df43a347238b0e39a2069c0d3118e1a0615c899281a7034c0ffc47113f5034e58488c106760ae4465868111a6127c0ff88cd13f61174464840508321cc43d680d30b0e1a9662388ce83ff0ae40ff8b0f119107fe24f833b0faa230c45f840506a2106439687330e621ce44c5870f0f5a3f845a28ac909c2073c0ff468192c62304465833b0572185422e88c9080a3e24352841912aa1a0439646a5891e128462d46818822246a18fcbd5026f161c5a040d381a62c2446540d38c6618e431184a7114a384c41840918c3e1604318400182b612b404f88c3117e275c39d86970eae143c4d389e10e6e1cc435487ad033204545378b831fbe18e431a813700ea0ea4303861f0e3a1c5434086a50e461d2c07c84e90002024402880d3087a163c18f49e1813e12b421089d7093a278446847258e021c924f0c15b0eae269c26b8697013e3294464844508b23eea4ebc97b132a30224e9c2cd03ba193a4dbc4df087d09de0f881f304ee06fa4d9c2ef101526b67808804932f0bbc77d497d8b2628124b7c2e50db20814168496982be0c824aac86f188e378446787470676) (ReplayFast.packedGroup 6 0x91c13d87eb0f96165c067877d02461ffa356c7fb000e285c35687dd1c520fc44fc878308e2000c3c646ad8d5a09dc53c81610f8e001c50b87fb14d61e0c0018a490f7d29ae3fd8a0914930ae43e74a098ff6009c003878d177e2d4c3f546ad800e285c3fd827714f205843e383bb00ca018c02d86ad0abe1f74504878d16a6000c3f58dbd143128263fd839500c61f3c4fd845d12f313e432846ad8c261fea13bc7fb004a008400381d71336158430d8a1700e61efc16082768c371fec2b0802500420af450443bb8ff6101c3f586ad155e05844bc83f313f21f744f487c7000e285c1dd84d70c3601cc16087be93f31fec01380210abe0e1a4f4c7fb16a627563df89d196121f3a30dc7fb0d5a2abc0b084070fd6001c6d68b5d0c361e0c3ee8f4d0f8d25e63fd80270042001c0118a631d961e343ee8b530f8e258615e861a8d5b101c3f587fb004a0084003846108de11ac3c1878d0fba000c3eb8a7902c22d4c3e382bd050215840f943bb880e1fac1f987fb072e001c1dd846108de11ac3c1878d0fba000c06087d70d5a14940a5817f1b761df2356c0070ff611843c1846f0f1a000c3eb846b0fba1ab44a1877d0ffe127439687390f9e170c1598c470fe50eee20387eb07e61fec0108007155e14840b0848f097a0eec3c189f9080a1f741a8833b08321cb44c5856d1eea1efc66087c6880f101c3fd494785ae0b3a4a2c5990c79250e25984c30ea125062f6864c926f25cc3e748f3896e23ca086c10d01b124b60bb8021000e008c3e78ef70562038a490c4b909961d42375c00308362d7c3eb848f0dd51bb601a8aee8dd728343ff463b82c618ea006c7d90fc2005c376831b02c61bac06a80d9001a197a484c5870bc123ce2648750919b098c20988b5996233d2459cb8f17ca37aa211c423084e03b244dc2f31d4521fe70d8d5c90c3127c53648419c563874567863909461c54679481f84c625a23d1ce1b0f46178a3f8c621206d1eae2c78e2c8e972e144e88b248e8f0b74320416182c2226a228c2db064e292436c43ad857e1ada0fcc2f50c7d067e228842c82d30afc4ea4161928622d40fc88cd0fe605844908003103e0ae45848e13126e2104250815f02d225140cf829f05be21fc1d6894113361d2c43043ad916a07e446681611242000c40f82b9033e0a7c16f8b09126e1fcc0b489451c2621046dc88b2833f07e4466830b128e05844908003103e2c2449b88b51c26210404a819f080a2774723419f83f223340b089210006207c15c87f082d30ae41718f5512c20b320b0c1f9119a0c2c4a388b502c225140b488b50aee067c3a38841094e0eb23a3c8b50fe62fd4780419f916a15dc0cf83ad926e36b4230842d052e0b320cfc19f0b2607e446688b50aee18e43d987ad0df61aa43b382cd05aa0b8407788410f56057c0898969012a08541cd419f90fe22d416f8577059905a63f981690e8e24da0b4c945091e22d40fc88cd0616251c1d6892d0fe600240cf8f011082057c47980950156207c0b48da10d321bd4692821710fd23ce0fc88cd0616251c45a82a116fa0ae443f81690e97164c12a89d8875b0eb43a58944875b22d417186411b5218fc25b83ac8e9707e446688b50616251c479881f156224dc0b281691b7a2504131858712121d2c42084a713b1242645a88f31b7a25042c3844f1ccd23ce15c80ab1612384c7bc82a10f4227a44c348b583f2233418088b487370e6c21848df8b1e30a20fcc1f90566250a397c25103c907e60fc8a6b03f225e416b88b505de251431182eb10fe0bb44208937094e1cbc4a184711676237c479472f9836250a0fcc81f12f20bbc4a282d7116a188c0fc894105d621fc2c7890912860bb44208ac10e5e24da560c90912f20bac43f82ef128a07e44a0858f05ae22d431182ed108239ac4798e751242250c53ac465183524260fc894112f20bbc4a282ed10820b5c45a892d1286350c3f889f51faa207c4908d3b11e507e6484893703f2207c535cb09128528ce2568ec8921307e440f897905ae22d417789450c460bac43f82ed1082129c4a186b711e6185423488df9d9224823f8cb0f125907e64a1897905ae22d417789450c460bac43f82ed108207e449b8d430b261cbe73a8a6a83f32614430890911be1fc4397892113ea24b406084a702b6188c1468593035e18dc3d387b3131228a433a82ad061e07e47678d8114651cbe4c288610e5e323463988f28fbf1f7c62b4a6b9b5a2482533c4650c29295e7418e848acf27ec30984710acd1cbe27f892d192e1cbc4874a4984e60c92519c09708f928a60e18c6493e7128459f41f9835e07e24bccbb7053925d607f86da92df129c4adc6230ae522ee19d8587026e18e2459c4a702be33da3a5c0ad014e2484001881e8e8f12f4258905685cb0b944b7812682d301cc40f41318d8a077c0f38131047605a2299c62314b225ec2998cd10af918a602088d0834f069c0d689768bbb18a40fe85dc8e37122c59946db894e388a355c5550b921aaa35bc55f1451121635b84848d4b123c2b9cd570b26299a24cc37b085d0e66206840b1afa38d480742539c3a20bc1cc89eb04a6402a03dc45f097e10b403d84bf12ea117c214834907590b9e214834920b901ee25f845f073a0e5403d89750c8216ac17c82e712b6228c2768d8316e602bc0b9810280f7)) (q (ReplayFast.packedGroup 6 0x2a40038797014615e43fd80030fae00943fb81230b3e168c3e381bd0ffe1f2c0d7849f191a1f3c613877d056602545b440258146001c3cb80a9004a1ffc00187d707c228e43be82f51b5100962ed80030fae0094010862f1ae616a43e38a370f9d02a600387970ff61efc11487c701521e0c13a845d0fd609dc3ee8405078e1fdc05185790a661ffc2d28a550f9514ce19d849f1b690f1e05185790b3e168c3ff87cb093e0cec0d78c1f083109d63df80070f2e08a43e380a90f0609dc3ee853304e909de05183b9077a1fec013802108e20e0213ac007142e0c2c3bd87bf014615e43fd86ad0fee09dc1318d990efa1f3c15c8eb50f0902a611487c7000e1e5c05183b9077a0f042bc87fb004211a441c842b1dbe02a43ee877d04ea285c4b186ad0fee0f841318ce7103d09d659d87fa8453028c1dc83bd0ff62e4c3ee81230fee0e5c1ca8065004e009411483c70ff6048c160839700ca28543e14229800e1fec091839700ca285c4e8830b0aba1f0c3bd40a3872e1fec0328007014608a43e38275142e0c2c3bd87ef0f7e27442ae87c293a339343fd47ef800e0c2c039877a84eb08a43e387fb0fde1f742b281bf804a00843fd82bd03e609d40f88007132206fa3f7c7ef072a018c4e884f90fd608a43e387fb057a001c3cb80a3072e01942eb8a1514931754326456d8b0e28540b08025004215b43b187871aa6069455a85ea8baf1fdc3fd8065004e009440185d71d0e29221e3c5d7078e292670b87f293a308a43e387fb057a274450acde10ff527464e88065072e028c3e149d18fde0e54031802700463cca3f7c2290f8e1fec3f7840710060c2c3eb82bd16951fbe11487c701461fdc3fd80070fd61fbc4bc8a1706161dec59c80730f1925e63fd8461126f0af430a47ef8ff6001c3c1834908d611bc3c6854b8f9e0e1600187d701821f743fd802500421f643f080171dae28dc0b087cb1cf60cec2c581b303563a945aa4349800e1e0c3fd8021004602d43eb82bd14c638e45ba878d0fba15740b0868d1cf6025404f81a50f9e2da43be40b5800e1e0c3fd80210046000c3df82c1161203ac3c28179016908a605187fb000e08a450b854b06921efc4e887fb000e285c1a487bf08e20e5c032805b004e00841c2855b0baa24da1dbc64d0ef50d263fd806500c6016c0138021000628641a4846507020edc214454b800e08a450b80a30fee098c3ee8979006a152c02d806500c6000c50c87fb000e1184227879702a21faa2a5c7fb00b6019403180070452285c4bc800314321f7401a80a30fee098c0138023088e1fac5a987f302a21fbc596830b000e1dec2a5864e82a3030418580070ef60f840b280d90d361a64395875902a125e600382290ff6018c02d802100461efc13b87cf16120ae407587851d6a063249bc007142e0c2c327877a84ef1fec237839500c6117427c8007142e0c2c328877a84531fec13b82290f7e14cc22e8936928f008401180eb0f0a306c0bb80b4926f1fec011802114c60e54031897884530e5c051827704521f743fd80650f9e0acc309855b0f871754327422981921fec13b80a30fee009c00382290f862efc3cb87831ae624dc3ff4229875a00d41b080c903ae1fec00387eb0182251c3c18473067610146aa87cf012a027c159877d098a05fc1768b691b6604ac11481bc928f0eb413b83950ff6018c230897892430e5c00380d901ae052c0ad80950efa24841788b048c3703043fb81d700ca016c3e58289035e09646ce84fb82960caa1d6c4fb0ff509de05187f7072a1fec1d6827709f7090430a42778ff609dc3f9855b0fba001c30d878d006a075c30784fb169636b43f5878301820cec2028d550f9e02541508e9d053d13ee003861b0f1a200c032806300b61f643f080170f2e13ec1f08ba30fd6030426f831117420c645dc87ff0b0e2c8c6368e8a8c371fec40180630042001c0118a630f2e13ec1f08ba30fd6137c29984690f060cec52a8405139e28bc247849f160e1ffa299ca8f0ff509de13b8802878f200c3fd8063004e0084003802314c61e5c27d8e87078e1faa1d6c06501460e5c2eb8027004a154c0b088030fee09de0e58bd70ee229643bc86c50ff60194031805b000e1f141888a2f17422ee416c87ff1aa6069477d87ce8247001c30d8277020b285c185880281471fec032806300b6028c0828a19075a048c3ee880306161f5c3fd8b3b10060c2c3eb861b0f8e28240b043ad8ff6028c401830b075a1f5a082c0a310060c2c3eb87fb020a1fcc1d6cc4704830acc3e741058f9e028c3fd88030616150409187dd020a1f5c159861b0f8e072c1ca8063004e008c71987eb16963cca091c3970abe0902082c0950ff6200c18587d70566186c3e38007020a1e3404f877d16d20694522410590060c2c3eb861b0f8e072c3fd80070042008c53187850f2e11743f5835114f63ce2051c3a1072a1fec03187d90fc2005c00383bb0f2e09dc3e38a7902c2072c35681230fba0eb459d87830f9e24b460d89730efa041422e87ff095a251c3f58a15080a38cc7ba8a711e92028c2998770875b001c1dd87970d5a048c3ee82770f8e1fec53c81610f1a2d4c3f58dbd0f06001c6468a450efa1f3c0d281af05da28bc13d8b00824709dc3e387fb14f205840e580070abe0eb471483f113f21e343c1860508b2) (q (ReplayFast.packedGroup 6 0x101c2e440258d0228d200bc00d000e1dd41b080e50efe1fec03d8797004a0f8404d878f016a285c00b877b16761e3401a8b5301820d2c10685870ea22fcc32784310b6202542f0866101ad005e003807b0f2e026c3c780b5142e0f84006877501ca1dfc3fd87d90fc2005c30e84df1676161c3c68e0d1396030424984a30b6a16ec636831913d5026e003809b142e0d8400680e50efe1dd43fd802516762a6c3c68b53069608343a888f315d62834057409b800e01ec3cb800d0eea0c2c04d877b0c9e16c46d787530f2103963fd80270046113c22340b5800e01ec3cb83e10eea00341318e270137001c03d87970ff60084011814b02be05943be878d08d20392006c007001a1e343fd809b057228d204dc007001a1e3402d806500c628643fd81510ebe02d404d8b0f0efd026e003807b0f2e1dd42028a3501360d4419d8f751e8a083e3b887771fc225ec3888ea88137001c50b830b0ef61dd403d8797004a1f643f08017041a154c3a88a3d08f2098c107877d02be3664250857b164a026c3ab420f800e285c06fcebd1e2902d6003800d0f1a05443af8775016a001c02d806500c628640a8875f041e28d43fd800708ba1dfc202833b00f61e5c496877d0942106439687330e62262c4bf87591eea172451e8327000e01ec3cb83e10296037c54b829b09ee1e3a107c9470ff505463fd802508e20d340a840b5800e00343c6805b00ca018c50c800700f61e5c05a81770efa128451a800705ae0bbc17588b90f1e290c51740b5800e01ec3cb805b00ca018c50c87fb0042008c07180eb012a11743bf8a3505ae0bbc45c878f0c462db2006c0070eea00343bf8241000e016c03280631432000c50b807b0f2e1fec012834d016a1d7c6468a350efa0bb41218a3d0b9229140d281af15ce0a6c5178d6304f604741074243800e01ec3cb8c8d0efa000c50b8a3505da0cec01a83e106ea1c2c6218caa816b1fec22c8150801b001c02d806500c628640018a170ff6101c00380b50ebe016c032806314321dd43fd86130ff6001c03d8797146a10140608003142e157c1cb8a3d039635ec68f85971a8a0a7c04a86eb0e5a1cdc4c4898b0cea0ab44ac828f05220a3409c800c82a301ec3fd802500b6009c01086190702157c12140b5886a001c02d806500c628640018a17019201ec3fd836108e6100203dc7fb00ca018c02d800700f61154230846b08de1dfc50c875f0f1a030400184050482285c05a8775006a0cec6aa8a35012a027c617877c816b1fec003807b08de1e3402d806500c6118450c846b08aa1dfc0918385146901ee3fd800700f6075c0a88a170fde02d459c878c82a301ec09181510ff5101e1598a3480f7001c3fd807b0803306c51a407b800e1dd43fd8027004210043af8407147a01ec1cb85571495101e1fc89f880f7001c3fd8a1706161dd4200875f00ca018c02d84070f1e01ec50c80030f1a27ec51a440784c6176c0e5800706161dec0678301145e28d445c82df0f0910060038a170ace28f41318361004a016c200830b0ef6101c3bf89e9041a1d4427685210a4e123c4a1814b19ee1e3a2b3c007142e0c2c3bd84070efe1fec4f4854e8247048c3fb45418a82159a2bbc5410aed07762a081dc8cf7150433d41619f0605823c2c54113a51aae35581608907150424146ad8a8240ba30dc541208117662a085d88baf2cc40b045d58a8240022e9ce4502c1173e2a08f5e8b972b6c0b045c9988e05822e2cf2102c116965ee81608adb2d0c0b04569957a05822aeced702c1156e40681608ab315046f945579bba05822aacde102c1154e53c81608a9f2abc0b0454b979205820e8c1d102c10d661ac81608a67172c0b045318ba60582296c5cf02c114ae2e28160878f14b40b043bd8a9e05821ddc55902c10ede2ae8160875b15042b443978ab605821afc55702c106862a081a083ab15040ea435d8aa605821a4c5c902c109de2a0898684eb1504298420d8a560582082c54106bd02a62a0835c814715540b04025800e009405481230f8e028c1dd83ad020902a605480250ff6001c3fb820d08de118422a878d0f061fac051854b0f8d028e00380250ff611bc3c684610f06000c3eb84550fd6101406080a90fba028c1e283c1006a0cec3e78d55012a027c3be817f05da04aa120c0070f06000c3eb82410ff5083600383ad142e09d4106878284eb028c114c3bd078210a2106c0250ff6000c4ea4151857a05443f58979069105465a587fa8153009405183b9077a1fec013802108d60e02012c0a307720ef41cb83950ff6019403180270042001c3cb80a9004a1f741c0838308b215942af855b0fd613e43e387f702c2175406081cb1a3e0eda012c0a9000e1e5c05183bd07820e5c1ca87fb00ca018c02d8025143220e43f584f9041a1fdc0a882290b4a09d43e382bd1bc229242eb42758fee05443fd82410c3505460038a170fde098c01a81508453001c3cb820d0fee1ffc1f080a90ff6016c0328063004a286405183c1077a20e43f580c10af21f643f085a904521fcc13a87c7006a248434b869b132a19bc387872b06ea330c42085e084eb1fec15e8de084530f843fd800716a63a1c1a887c70ef60af42b6420d80b6019403180251432028c05480c9000e0e5c1ca81230b461f1c504820d0fe629e4401830b06221f5c6a38ba0804b) (ReplayFast.packedGroup 6 0x217c15c810f034a1e5c7bf829f18a620fc04a887d095a164c20f88f102c215043e3441f867614e43b587670ce21eb45e0841e8d0f0ae459b45e78f2e0f1c2f3885f1f9e009c40e82b90bce217c6e682a10156247c08780a7107e12b448f8027103a043c527858711e2194e6b78b548bcf009c40e82b90f8e194c48f80ab0bce0a82329c7c7021e161c32987ad0ece355c43e82df0d0e0292329c10f0ca618e23e3c027103a1a0448f8027103a0ae4587892b12721adc478810f0fda237448281cb06a23dd47a28a711c660cec3b88591011e25ec52c8d210af91ab62028d271ee91a1e43e82eb0602232a329c6871f51179e6e685418bb6009c40e8195857215020abc7790d8a3aba013c157123e000c46582b3032a043c013861d0bce194c6a8887c8ca706540879013004d179e2f3810e804f06540ab891f0006232c087893f07da009c2f3c2ed05d620fc43e826b895a15ca013c157123e000c465893f032a205c159810f064a0c9c0e58247019e21f413580270ca1085e159821687db0acc31188b905ae085e77d82cd064a193c0ce822515d1076e0d28efa832b217c0ab891f0006232c15986130aca23c4534887d1fae055c48f80031196043c16b82ed014a20fc3118a3282af104440b821708ca065447883ed10be076c7d288cb05ae0bb417580a5107e21f408780150c460d443f688dd120a030414681fb1cee103432f83111a6624fc01981570bcd0fb610b881708ca113c3564217902e085c49f830b11960acc1f68653187e1f1c43e46538616232c42f8fa505ae3ffa1f6c217127e0c2c46582b3102e24e44fa86190abe15841f64217902e032460d88cb0ea6217c10b865301522efc3564217902e306c4658753042e217a3cec2630b0e26f44ec86f30dea12bc52c89950d7e14d43ce8cf91eed085e6bd887d042e232a3e3c2eb1aa11efe28286bc8cf70a6c0d28dce87db1ab442f41db86161d4c49f410f927619ec465830b127a24fc44c810f133637a442f887d035e076c40e82b9161e264c35b86130b9224ac48f88f106a210147a48f451bda123c26b89410c79076e33d88cb127a226408785db0006247c0ed83ec821f24f444c810f03b70b8c33d81db1195043e33d88cb0616043c49e893f0c8218fc5f48c108ea7075c039410f92721d4c43e858b127619ec465830b127e226448f8003103a0ae458789fb125611c420288f1021e217c2ae865116aa135c8138762821f24ec33d88cb0006207444c89fb08e223c419d893d05722c3c495840512721d4c43e825d0b1606bc3e587df0eda1dac36b86710832123c54f8223021e20fa3a9c93b0cf6232c49e889904220be43208da90c7e3bd425b891f0006207415c82788cf724ec49e889905de0acc3a9848f0f8e3e94587885f12561efc2e4867b167624e4478891f0676101420c873312fe31343e5c1af18ad1efe49d893d11320acc3e38b0f12560bbc7d2885f0ea6123c30a8b3b0a8211c448f87bf11e210147d9887c8f8f226449d82b30c2a1f2c3e787c701611f3e44c893b0f6e24f23e5c753113224ec49e84250f6d1f1e44c893d153e24f426784bb073e226417785710c7d1f0e0b8805a8f7f0bbc52347539132283449e4751869219321f6c93d0c8218fc6d484b707d91bae1ac8df68db3036c06b815716ad1b061f28c188cf711c42eb4661857a1552329ce291271172e5a588988b532c946cb8a128b1327d42c2c1d7057a0b044678821061601cc4a6457b889e306a27bc351174e39c45aa41b5857a02dc49b81b508d213dc497456780662dc20dac44f0b0a06d227bc0c1104111466e98ae6880f0acc771440389be246a200c2110b510e16562800880470ac44e44017916e005c01182cc800f001c22842e5800e3c72148c00705c909e60038f7c8167001c0594217800e085a137c007203d09b600385ca8303001c0c04243800e245a120c007122506fe003890a82a3001c1374123800e29da072c0071bfd037600386d8816b001c2c440af800e241a04dc00704f101ee003890280db001c47f4065800e09b2031c00715a5016e00388ea804f001c2014025800e01b2011c1a3147900861e084bb19c5005e46788b705ba0b642d4400d91020bc41598c8f053900260048007801a1fec00381d700461e343f78a17057a01ec3cb8123002e15943af83e100420194031805b004e00942db8e870efe2efc50c86530b0e162c3c780dd145d009600b87fb000e0034011878d0aca1d7c010877b004a03943f4877e804b001c00681d700461e343f78a17024600942bc85870b161e3c5208a2e804b001c3bd8c9d001a1fec00b856500f6016c032806314321e5c3af86c10245008e003807b0f2e003409187fb002e15943af83e100420194031805b00461174234877f14323a1c1a8833b080a22cc3bd4023801a400c3fd4017801a06fc00681d7000e005a010c00d03ae001c3fd83b7037e005e50b89d10fde1e32006c7fb000e003400b875f0aae001c3ba81cb004a0c2c50b800d0ff6005c3af846501ca1dfc03d87970042008c51a82b3140e18643c6855f0182347c51e4025800e005c3af800d0ff61dec2ab80e500f6018c33d8650802f001c00687750ff6005c51e809b0ef6154c0128a088137001c00687fb0616285c04d8b3b0f19026e003830b142e005c51e800d01ca1dfc3fd877516a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbdc0b7817d004a080c11580630c9e0c4446a4089942e06e417b80a70792232408c811f022e0224275848c8113045c08e811f091a050c0c780891a01046602383c90242214450b8edb114a06e40c888bf014e203c3ea80950822046410488d30c46127c46880410a4f0f5c204863113fe1eb434b8767061e0c3463486851dca1972104cedb0412149a08cca171db6029c25a852702320e562ed86288233232427584b5073a0e5450b81b905ee0f1c2bb848d0b4e0462293c62f0bed0f2650b8edb114a0f244698623080a2144053880f051a03040a383c685170474118828b045d048650b81b905ee15e409086450b0e18a21e7ca1703720bdc1e5c3c70aee14bc597839e85170a2c04483ca879b029c0d1824d142e0bdc77688d087930bdc50b81b9041219020d1c0a707920932090c121034608ba1e5c20300490f2605380030f1a000c76d8bb4849b2024001886e83d316e412685e8808f011c488419f86b2114c1bf40478a4e23a41e6819f11fa1d2448a83cb079207a442b83cf093e342c3aa87590e721c340238373161e00d440a43cf8a4e23a41e6861508aa0f3c48045278a4e157c3e383968a4f0f3430943cf833e1fcc47e43cd9122067c47e82b30572207a0f4c891033e23f415b87dd0aa9067e0cf8901122207a440a88dd0c2607a440a87f711d224443a48915079e0f2c1e4852710ae00d43eb837301461c34486878b121107a63fb8911112202ac23489f6833f244422787f711d222443f083cb079207a4055819f085e123c19a8cb51a1507a64888891102a0f340f48856879b1fdc47480350fee23a448888910fc20f3481681650af6230a3fbc91111221fdc40a82b9116e05823fbc7f71202232c46ec7e1122222441e683cb0566230c0b280c10cda32fa465c91108ca089c48888b794ca1f1e3e3890c8fef03243fb89110f8e36f448647f79222119437547e18e9224541e783c91222118444887e1116e24342c385e10f0e1e2c4c5870d0c2a27ec15b881510ae257c2ab88e9006a1fda45bc8910a9e363c42b855f0d0223a440a903d16a6240243ec4bd0a51082e1fc845f09d60d641068c0c82070ad4703408b8962148c004842d011612340568297027e040c012820b05991fae258839e8f8f1d2448a83cf07960f243f5408b8a46022c29047498f8e1d2443e88c306162464459c4ef0ca122662778d2a903b130c40e487d8e921f1c448891110bf0acc3fdc4550c291fbe2f68f188e9322443f787fb11863bc43a447fb8fde1f1c448891106160adc48c8753161e20523f7c8570f8e09b41e5891110be243443e87ef11862c447ea881511d2284c386878b11220f3c1e487fb0bc11fbe136891110be243443e83cf0792098c2f48c710fdd21f644883cf07960f2415988c304c6072c4f785e890bf24443e3889110be0acc15c88c3102a000c6de88fc90bf22443e38c7311d20f2c1e48b0f13ea205447e833b0006324446187fb8af225ca3f7c7c707960f247ea8b0f11d2343440a47c78ff6240413687c70eee1d0442f88fd0fde244444883cd079e159415b88e9132639b440a47fb84da1f1c4c587870fde21f44868857190622643fd88c29133240413687c70eee1d0442f88fd122229d444847ef922209b448088911132205445982b70fdd22ce30989109133244444882b90c2521f6480826d0f8e1ddc3a0885f11fa244444883cd079610fc0608815057211a4055885913ed217e1e683cb1bd920fe23786148fdf215c0e587ee90730fe430247f3879a0f2c1e487f2903f230c0018814903b12cc1cf4817897e1902406c5210a52050c0c38803804a016c29986028fff11b40c285288f47341c3d14483890615723f6c1ab1451149e3f683b689ff12fc563418b89fe062a0c6c4ff0319063e27f818e89a713fc26944d189fe134223bc4ff08ed11ce27f847287ff13fc1ff44f989fe13e2013c527004d149629280268a47148c01345218a42009a294c529004d060e0c18026830f061c013416f82de009a0b9c173004d05d60ba802689d713ac01344b5896a009a259c4b3004d12c62588026830b061401345198a32009a225c44b004d115e22b802688a7114c013446d88da009a28bc517004d147628e80268a3f147c01343f587ea009a28dc51b004d0fee1fd802687f30fe401345158a2a009a289c513004d13c6278802689db13b401344ef89de009a1f9c3f3004d12f625e8026898b131401344c38986009a1f7c3ef004d1306260802682f305e4013417d82fa009a263c4c7004d1446288802688c7118c01344bf897e009a237c46f004d115622a802688c31184013417f82fe009a22fc45f004d01b6036896d01b91fee1318cc48fef0f2c1e4837288d711ac01347f3880a38ea3f7c3cd079e0f2c0608d9f087d1fb61e783cb0792158448687eb8b0e37223f4c0c1087d1f8630889108fbb0f3c1e583c9067637aa0abc15712bd1f5e1e583c9006a0dcc3eb87088fb302a45df47d793161f1a3e7c883110221e471488728f8f0f2c1e785428f530f6c251850e8f2f0d3c6fb472594c22e22013c93b004e22620fac56303e9179e0db81d107761ea22a0c2ed16690fa61d183470e4a0fa220fc28d1e750a4616b8324844f0e5c30b410f84aa1efc3f1409b813602bc11380fb0521009e013881d0572179c14e8027103a179c343891f1f4a) (ReplayFast.packedGroup 6 0x2d8c5f081cd039e00b43c88c13110e12ac7da41bb856e18540dd8953141a10946ef8716837706ec424899b129a0adc30a846103ae19a407086cd104d15d607088270006235415781d70aea0cec4a8866995b2184a2bac0e1104e000c46a87e512a60bbc334873312fe0abc0eb863f0af225442ba86128fcb1f944a880e1104e000c46a82af03ae268c309894d1ca62b623f2c7e50e760384413800311aa0abc4a884e510be157447d85c3126919a60708827000619a446a47e581c2209c00188d512f619a63348849013e108424784ad0fc920e652c8b888fcb28344a9466981c2209c00188d503770bb41578e9281c303844a8413b827608f433440e18fca24a415a8a4f11f63ebc6ef8839110e06ec17c884912a612b445d894d15021584070861690731f944948a4f11f60cec15a8b0f13f6266c2ae893508de25341a8858b1e11194e25685930ca51f966ef81028fbb12fc4624769897e18f23a7c4ef08aa11023a6c00b11291a462db8ca90bc2177626b83d90a410d8e27687508017002c492412d85560362035c59f00b3130c31e400b80b2002c43c8171118e266c42d81af04aa01ac15c8b0f0b920e2c48e88ed0396077c5c38b4480d701640b888c7001621e44cd885b103201ac47680351f8a1af452c8d57124e0c0445782e30fba18fa035c05902e2231c4cd885b103201ac005887904aa06bc46c8c730abe2474308846b15e203040b286bb137226244c583090d0901ae02c8171118e0c2c2a9892880b304b4493892500b2231c177800b06c601ac77d436380b2231c096892705de0d8c49244e58aca11ac30c436385663e5a096c925001621e4491858b025a24a430e84e5115e0c143d387ad0f5e262c3da87672026216c2ae85b70ed238046fa8ca90a6a177469881b304be0d8c1d18b6107d11396491812d1252249402c88c705662b9c0d28768825b01644638925025a22bc16b8216825b249402c88c70566184c1f68923001621e4096856510b606bc6af412d801621e44928059118e0acc1f689230b161f9446c88ed025a0f841828d311692352c3d387ad046e091c12f885b0e721d9c2ae8d530b6606cc0d58535067204fc48e8b0f10321b3441d839985da0c9209fc39918d60f42096c00b10f2249402c88c707da248c09f825910b6357c42f855d183611bc48e881905660fb43238923001604b443c413f80b2231c492885f123a306c237881905660fb43238923001621e409f885b0aba357c096c1a5036606ac47683510fca23641468b630182073c0e08e770816103432f874d025a0c3c0c784e507ca1a447b3412d805200cc0f6818f025a090209fc8ed124606bc63381af0b162dda02cc059027d1c560af874e80b3249400588791246162c02c82e305c2249c41d883910320ae44fd8715143a3d8c07b4839861624a43a9885b068626f202cc30b1252002c02c481f855e0c941938aad04812056120832a900703cc07a86728aff15fc3d647998b560e7426847838e3e1994300422582ea02bc192400b8016231c17589250566314c3c1400b801604fe18088ae8017002c46382df124a0acc77d8327064a0894057813f05a1002e005830b1251002e328800b05be1e64169418782ea061c01247f7860e0f22005cf3500150e1e1fc83868fe705c449247dd8af2168461d887885231154308417182e222bc3ee8311125105c644a82b305ae001c193829f0522016c0b880b08fbb1f7459488948fbb1f7415988948fbb25b43ee8181065617cc32747dd9032028c2b0885b0abe23b43ee8879006a06bc57786bb0fcf262c6b647dd8fba1f8613d83248fbb0bac44a47d782fe12d429247c78bde1932229c56310710d66235845506b50d3605582b101cd067e1fc835f08a60d643ce819f0a522ec41a6479d830e05d440146b985ce0022105c3590d720d7c105474981e6025c088471d84b20f8463386bf0f161f9a38dcd5710d10a160c3828506511c5e1778b8083470d1c38081a28e2b20fc492470788de27ea270c4610c2100b61a883e10e221d04707843d087e00b420684e10cbe063a03bc07702d5011e023879c8db3011c36c4131808e04c235ac04710811a2602386b48733011c1cc4685808e28fa1c9c0470725094e0238252834f011c0d3457d808e15f2339c04712ed19a602390308cc7011c4cc4645808e2a52038c04700e117de0238c488b4f011c3834083808e020a2d1c0471c6915ee0238b228a4f011c745447d808e39021ebc04708f909a602382688393011c0e443cf808e329a1e6c0471a6505ae023816a8797011c66c43c9808e27aa133c04704cd0e460238390878b011c38a43b9808e1c721cac0470cd10a2e02386888457011c3424209808e19ca101c0471815068e0238716831f011c3314127808e2842090c0471739047e0238b568073011c01c411d808e260208cc3f30a51045e15485468113029c12681a3079a011c4288a171db622940dc8191117e029c40787d5012a10440908089022e082446986230232233c08e849f0a4d047617b8a170372045c044811d07963b6c297839f078a0ee4093871b0a490476262852f193504661e785a30b36326a08bc0890242285c0dc80a7101e0bdc08b839502963b6c4528095119e0a2c2d788d30c46127c1eb8e5311a218c420288c10f62324c4644117823a285c76d88a50372)) (q (ReplayFast.packedGroup 6 0x1ede4158d451669083e18a8069061624f4443884b119a01a449e884b1106000c43c830b110e0c540b28135110a176c43888730aae21ac6978047117241343c2413590d618bc1078f5910da04d4180886e841f04d4437830b00d203241268879110e19046d4863f096e083a0edc2ef1d0a1ccc4bf81db18650996250809f1ce504d643588830f6e29d4441886b05de01a413287b70c82123c1598fd510f620ac18a8879013e04d23dbc26510d60bbc44182b3062a21cc3db85db183618fc3208da90b560e742688425053d1ede132882b10d60bbc18a80690c7e19042bc86a1096e21e47278e8484cb21ac177888305662024425826510e61edc04a80ad10f20a740d28c3313da1daa3dbc8830f6e21aa404cef1145d0996034888310d60acc7ea887b01820c5417786130abe0e5c44081cb1a3e09944434315910624fc230887908aa21ec4048579062a25dc4a0884b00d224ec43980351ed621ac1598980901320244428987062925de4048885062a25dc4c3c9c90c7d25de2bc8883127e118443c846b10e6115443d8069018213da404c809127f25dc30a88829013220c22a887b08c221e42358873101201a42c389871096030427b893e930f20242c3888308d621cc23088791ed6115443d8977062a01a401a898190d610140608d55012a027c4158d4502fe0cb4123867a92ef220c4a3831492c705fc26084291b0a0ed429448099012220c18a8d411106251e159886a9013220444183151012212c15e856109ca21cc4a3893f1106186423088790b8601a24a3c8830ac20c5415e861908c221e4034873b12f61274415817f1a8a3b1a404c88111060c5443582b30b92143444180690c322d4c23588728a1b01a444180a30abe2d4c439431580d20324441886f049a0c2c49e8879110e212c2308611062a22043e780a30abe02a43a78b66862b21ac18a88850b0e21bc034893d1096336c441830b110e0324126887908c20c0445c850d10563c0426080ad034a10ac5bc83350aae3b646df88728a1b14344de4315910601a4064824d10f2118430a84bf102e414c43540699012220c03482b910d509963208da90c7e12ec107cbe91d6501a6107886f062a099443c8963110620244a3884b0c2a11c4439897711020f8466d80690c7e15e46074069930e01a40af8980930f12844c049779012220c587887b0c2a11c41328879128e212c2e4898712ed083e4418809128e212c15f899d041e17224cec2651012220c18a82bf133a221c3098a9112c6251c64188d9135a1e644e4c2ef10d51e663208da90f3218fa4d6c2f5064d26764b18883062a09944048947061621bc43c899d162221ec15f884b135a27242e486b712ed27264e4831110d927263a38bb907821e624d6c2bf05ea05dc193499d891e128454c882a9333057c5924987862a099443c8963091e128432089819ee220aa4bccf451fc2135c32685b11bd6150c2808e3e92c720244b18882862b2024441831512c711bc4b146918396161c30e8acd1386262c3b9848f0f0e1eec34843159106202418a888504ca21e4729887308e2258e7c6888283b307645ff43159106202418a847108ba21ec442826510f211bc24f8881128e212c4b18977880a21cc7b58e3f1ee9258e40488830aa6221c185886f057e172218ac8831f1a2022132c809110611a47c641c98c3a1a7c3d7872b0f4e1ed44c585870b6e387c55f8d5d062a09940e4494791060b042aa8aa710e62ce443c8f6b058226145878615110221ec2378e5306a210141f088851c7a250e5418c909283220c49fc5550cc20b044378809127b0c2c3a98886927711ac2eb420f961e1adc43d887306a218544c9846f10f20cec57f8dd7080a083a49cc865055e3c9a496c1870655110622584409257164c73a492189ae009a1c3c563070d1c4e2c883c888f71c4c45c43ab875611ec1e28d8c870f00fc2368386923f0ce42ca8c908c5b18b42058e769237061423180ec8b9f173c42449199402267447b491791ea38cc49140eb807e11b40754915894e18e2489c4ad13ad060e10888b082e7060c0b9802492230fec01248ff91fe0492486c45f12170fe429449098f3a1492483cef10ef924162368bf092070fe42fe4901881a030c21d45f78bee357247fc0fb00b523f64d6881891e711dc21648f191e20b5c4f048f19aea2292305c1c10556378c1ae42a78c160a9c21d47058b321c12475c2e305de2292474c03f08ce03b246ecef1001101de06a807701ad23662ad81809197254c1b087dc918710141a88e3c917b098c6c947dd88c21f7245dc1af1aae2c8437648af8122335c29a8d21068219ca448c18101d9215e4a9885705de228a42bc95306c2224431f857910ae221c45786130abe0e5c4a688b7835e30ec12c876d0d8a2bc2457c2b3114522464348ad91541215e4a9889b11460acc3098a2b04ea0e5a420c1b118c51f96420882711b605643f2884890831c1c0b2815f104e212415c8f028fcb22ac004413991460c2446a830f117a0b5c159829f012a04e43e28e9f110d04e63618afd02711c5e0d281af114628b44434235806208d2334c66911451a4e23088da8cd32a7c17d869309763d0a2bac461085906ee52c89950a6a385431b40e192a215d449480e1104e075c4738801056e140c2ae86150cd2266c49a8461129a0d4406081bb11aa) (ReplayFast.packedGroup 6 0x1afc3b38cd7062e0a943868699006a0d843e68df7062a0d3c416843701a2025404b809d085e197419a83cb07ca0dba21bc14b139a0dce123825906520b6403442a5855608d4420811e8327335c01a80c101ae036401a83170632064c1f282351d1e0dcc4e582a50f0e10dc4da419382d6064c0c745dd8c3a1eb43c587bb0c621784325848f0bb91d0618589371115185e202833b0e4a10622f8c07b10f2153c44088a30c22397c30a884d057e222c4428617039622841308069111a1f3432786510b6217c42e685c712be1ddc3a0882f0e263f42417c4d7116605cc27688970a52321c7f084bd11291c4e3b889950ef21bec2538d9b061218e4454882f060e1c4a442c8a31cbe2134308807b0a9e193c2f685c70c7e18f45f98c870602132445c88951ec221ee19d8c7890f3220403d889d01920d8445186110c2a0afc7fe888b109a320c76e85a5110a22842c3887b0c9e19442d885e30f12265443c817309e213b40128c8707ea26ac29448799142161c1f08878910b228c2d280c90c2a3ff442682bf111601ec32785b10a62194426b888507c236bc3c987910df61d747468301064222e40af8aa9105922160b984f109da009464383f5098614a2440c30b151e222a43cc5db111a1f3476e847c80f701ec7fc450d8686349203dc07b1116143430bc30111111436447807b11160c2c4518aa3113a22144508617109a3b7428688810b6221e2440c64d186e01a47b08f13115a36a42ce88808a1b15e42c5850c910b223c03d888b0616228c30b85db1dba2212441c4a71105221603d888b111e0c2c4518617109a161c43c85b11109185e2b287531ffa185a442c07b11160c2c32788a29107057c4ec4881890e321a43dc64f0b6214c443cce4b12bd01ee4478aa300f521ce44687cd0182101434484e7114620b403688890c460a340a385528c43137c06081cb055a0a9c3a186750d8a3b3c42081279af20f2a041c1cb055a0a3c18b83190796020c72a407b8c2a0af4426889d1ff20afc405807b1142188452c8127114621c46bd806890e30bcc44d8da90c8221be5f98c86824f072c44685b7159a1de44c586750d8a1e1c18888410f8a22e40348f610e8e226c6d48809190e12ec25984b7105a22540ad809f0bc6335c128812680f7227430a82bd109a3fe46bd80690b0e01ec44a862114b214d419a886f11720b6444e81cb0f0a228c51889c290df2654436c623135210a2310c771159a21b203dc89d0c2a0af44268ff91af6072c15f880b111e01ec4e1862110db148c451407b905601ec45145238ee235b203dc069091e127c2568523105a351402f806702fe01ea310c58714b226544bd888d0f9a2be43188621115d21ae2c3884b0e763052425c49f12f629644ca8af91c5622ba415c1cb1dce1a423c0c42911290aa630e849f035e25f20f4c84d117632340348af51059039615e80e4827f211415e882d120e211c2c38623027e139442f855d106a20f4377883b14e22d54202876309ee0aa44da413f905a241c42386230b0e211415e88330f821e045cd8d0f0d3e1e9c3d687af0e72262c38687670e5629d459d855d13ea20d44028d5f107a14d41f08351036606ac19c81e919fe159c09f4781857a20ec7298780901315e42c5863f05e601a23e7c3510676250c4614781957220d22d3c33b0682169a377c4610c290f461a883d1087e102c05f83c88b830b8c40b416782aa059c11544918922106226ed0110a8e150c11e8a5d0b821bbc3c084dd0789097e12f8ad08f930d8447947b7984a319a35ac4a7167d18664c48739054e0ab201dc2b1015600ec4484523830e148c29484f1122114367b0863e881302ac15a88e8862b112c4b1424d8812403c2be422780b60ca210bc327064a05d402d420f889610a20a8cae7117105362328226826b31a46b3814c80d321ac03480c902a2093409a888111060acc107884b042e21ec2868618842f083c42581351102220c03480c902a2093415985c918e621cc03480350192093444182b3062a26c464681a51a8a0a72107c883026a266c4404151826a2204441886b02a2266c425415190f201a40a8887b026a2204107886f0616221c3e78b530aa5083e43581351102220c159820f14ca21ca107c151026a2204441886b056617245b3806882a3220c09a888100d203246de41359106083c43789470d6a21cc44187b710f6054410b8069026a22142c384051c151ede35a88731faa220a0a8c6b510e6220c0a8821794ce21e20a8c87b02a2212c35a8873041e21bc441886b1a8a18641cb8405026a221418a8069110621c43e480c10d12221c1f68217028e0a3443646198c26220a0a8c6b510e6083c43788830aca1864232845910f221ec3db882b1a8a05423dbc135110a0c5427380688d6b083c43785db026a221418a888306c21ad442582bd1ca621e44fa86611eb6221c3db80e581ca0c923dbc069062a04d4442820f10de1b346a246b590120d847b5820f10de220c43582b300d200d418a83e1026a221443888790f6e27d43ab87590eb621ec4ca870d0e56383c2c38ba50bc2094435a4809841e21bc441886b056601a401a831507c204d444283750e161c344bd87590f6e27cc7698d45133d1ede441886b041e21bc1598135110a0c5443c8809094e1eda404c20f10de220c43582b310f20c540348b2502b6))) (q (q (ReplayFast.packedGroup 6 0xc5652c8d6a85e301b404d8455112e11ac4478461112a014c44e8661109a0b4619d80c1080a22343e680351aaa028404c809f105a05fc39282658676101420c848f095215f43b1876b0e721c4421d837509ae03761ec85248137026c447846508b2225c06e8d37041a22540368053113a22343e6826511422a84404884d05e22224168874318290b4606086750dca3b3c16842f185ba1d1c6d4886e85a30a34060830f061a0ab460a822b03861d0c39d8e370cea29644b2853684cb34dc0368053113a22343e68613057a21ac42640dd8136223c22c846500da2aec06e40e58c46333a06ec897112a01b4029884d0c9e16c40ee80c10396165c41680dd11720b6c5d982d10ca2122c27c40dd851a268204dc09b048e01b4029889d07c20394330884d006a0964034864f0b6214c429681e9112a0374416826511420bcc3208da9207d09962c386b518fa178206ec2f101ba0ca20f4c0691ca60994450882d1a8a190c367864081cb026c12380e5112a113c44b835103d21ddc2a185b1062a3dd44264315912e01b4029889d057a13ec0608cdd046719b46fd41e9912e014c44e888d0f9a00b61a887110ace2d8c06081cd039e00b2083c35119fe08cc18a40e580da014c44e8e5303d222843b588710ce201a47428259105a213417a80e4813701b4029889d07c2026c426810700da1984029889d07c2032444687cd0f0e1e243c587391316296438681e9112a140c44b8e0f06a22d140198ea119fe150c11e8339062b31ac1e841e99ca62d5440488a08137014c44e83e1006a07a43c5809b0e1a383c1ba88970676113c44a41e980a6227403683e1020f076408388a083b3161c5d24107901232742f2409b806a014c44e806d07c21e4c3c586c50e1a0dd419d88950136228408384b70992193c2968c86820f00d432082f30fc601a204dc06d0f122654029889d07c2156c3c8875d0b0e1ad441680dd0d3e18e42828623091e01a445c809b179501b6029888b00061d4c44a806d08c2119418a888e80db222c3a980c91869014e03685f11016014c4b0836e80a701b430a806d0be22134161806d00f60d842a785f1020e177c40588bb16a601a444b903d00a5041e03685f11016397c209884c80db01b4203888f020e17744c2880b109a0cfc1ac410780da1724203888f03b2202c2dd81d91016101c447806d020e222c2e483dd112e1154309898503d2016c2f98f1e87bb10440ec8407020e222c036843508e60f74426828112da24b21eec1d9080e223c03683dd0b9107660368407111e1724234845d08de225444b849f067610141a88f49083226143968733109a262c38781d90a8d16ee44a8985089e3fc4426440780da0e2a083c06d0b9201b4083888f080e2614426410788ca1adc083440785ca225c2dd83dd96a6202a036c06d0bba202a036c06d01920f7416141e38352078a172c44f08ba041e44a8003101501b64d182bf109a202c1ac82bf1016104c036888f08ca116444a8873112d01b62a982bf1016104c5a988bb112e01a42278053912a32344168d4500da25b406e82e500ba014c20381068bbf202c2ef846b08aa0f7444788970aa61aae5a9884c8bbf202c2ef884d00e6258444545df8bbe202a325c27b00d1177e03d83610a9e02a43a78ff08827228420985df112a11847148769131a166479f45df9142104c001888b151a01a40d7835900f629142a7435983ae11ac22a8359111e225c5a986aa8827228419f888f00f6119422c8895112e000c4458597082517762dd8a05109916ee2f882a508e211a422e888f112a225c2a98485880a0cec1a88978867f22841ee884d067e2254001888b151a01a40d7843798661dac3388e85082720b417a87d287bb268c1b7c75311150cfe450836f067e0dce2648a5086df154c1b0898d089e3fc219fcbef190d0c564268165113a3b7445e8412832722841b0819311160a9440580030fba2252152c46f0be1064e450819308de1154230880b112e2254202833b054a123c26384b3098610644168c870e66027c404889b12fe1a3429c80690cc206bc42642a58326118444a8455112e1014237880b11420a94659868d0e6619844bf884d0f962a2c03442a5813e31720c9c8a10be2202c0c98315054a24dc426431585e6205a152c035097e01a42c58259035e1f8c35e8a591b85064e45088950326190445088950be2202c1798069126e213401a82591d75064e2f8880b0676228424784c7105a027c4048e4f084104de03482f30c8212cc261889b190d042e2f8807b0e8221340c985870c3a0c2c4058311117204dc085869714b22654318848f17120cd419d8780826f00d40d8833f1db21db43b586c50e2233e42ef8374821716ec2c3861d101600d44458361111a042c19a833b112a04dc44b8315041e10bc416848f012a18c43d6876719ae1b6209bc0c113bd042e32483190b6a16ec2c3861d101600d4445888d0f9a04dc44b80c101b2035c0a583731cb20f641f283dd0a520f2c1e4816b091e35e4205810b090904de09b88390e1504de21a83190b6a16ec2c386910c3a202c01a8361111a1f3415288951bee0c541a7882d06de0f941ee83c9093604dc31842a5806a2ffc36083748327161c30e830b1116202c44687cd0bba1a6435f870d0ece064c44b831111720a946b58894854b223440585870bba) (ReplayFast.packedGroup 6 0x9ec3e988a1093e07a4178898b07b202fe5dd895e817b026c44e805311460c2c445807b06c2137c5a980c11cda21346fe85b1057a0a040e086031daa02341ff409b80f6014c451830b1116026c05e8661109a22343e682a50326202c30e8587006a042c22a8461112e225430b8e7506760c5424784a9092e20b439d870b0f121ee40bf837507b20f9429284d7159602fc3d140bd813601ec02988a30326042c22a8461112e0f5444a409b8136014c451830b111602f440582bf00f6264c0b1409b80a6228c185888b017a202c15f807b07c22284588889709be264c44a833b080a026c4e740bd80a6228c1888127105a02f444a8053114601ec185888b1172090c426823311421d1c26784bb190e226c52a80688487014c451830b1116049c121882c846701ec05e81639ca62252093c0bd112a374403d40bd817a225c02988a301820c4411988b8817b049c2278053114601ec1f083610616222c44687cd016e111422384d7069e02a4330884d017a00d450990250e1a056c0b183110eb220b445c88a71556149c4504127889e014c451807b0616222c44687cd13ea0af4426803505ba036406b815b012a20b43d08a93091e228409387090f4a15ea16ec44f01921a6c3878797142508ce02988a300f60f841b0830b111622343e688971d2a137c3308319109a00d411986950d361a6439c87b50e1e1d6421d83751bf6181c205833902c621fa119c07b00a6228c185888b0cc2213401a83e1111a1f3437180d902b620b455588a10a4e15ea093c0531146187403d80c90616222c44687cd024e284c42682bd05ba174c227889709be26dc18c82330e7226ec0b187550f763e446ae84a30926386a16ec5db00f60d8402988a30fb23d42093c5db019201ec1b0805311460d3c79e8bbf1ea1020e04188b900f6014c451830b1116049c42682bd048626144168dd11139049e041807b1172014c451888d0f9a00d409386970d361c3c19d8cab06ea06bc1f08069113a4014450849f00d9093624f8630824f00d437180d71a22028404c83d7024e0ab2041c8b905ba225c03d805311460c2c44585cb057a213401a8083105a027c06b81378d2e29644bd805311460c2c445807b111a1f3419d8d23186632cc0d7824d026e2282041c07b00a6228c185888b05ba225c2e582bd109a11541e288a105ca01fe03d803500a6228c44687cd00da0bc418f8697113a03642a7807f01050b7603d805311460c2c445840505ba0bcc21d85c309ae198442680350676355404f882d06de22841e2c4c70e8d0dbe02988a30616222c03d8661109a00d4202833b1aaa027c416817f0132028444687cd04ca1ccc387820d06ea0f6429287d7098a321a179c05311460c2c44582dd00f622343e687430e7619d44bd82f311421274416817f0486213401a80d7014202641324243857a090a179c05311460c2c445807b0e8e131c416809f16290b7603d805311460c2c445888d0f9a137c3448c0511421d0c39c82dd0e8e19d43aa848f121e3e4441687d3113901ee02988a30616222c1b788a107a201ec4478465112a11ac04d86250c4e116444b840509be0bcc405888d0f9a030460287430e761ce433a897b0eaa10641a083c50c760f2a1e8c36f114201ec4478465112a116444b840508d6014c45184df05e6202c185888b111a1f340608c050e861cec39c89bb0cea25ec3aa87bb18f620b417a87d3113a32f46ae863b1da20c641e585b507924034248436f80f6223c22c889708ca2254179880b08d6014c451888d0f9a1a2218fc33b063d01b619d897b14b2348c03642f1806a0cec69e83750e1625ec52c8d2304990b9601a833b111a1f3424784a9095a20b40bf852907b20dd4385897b14b2348c1268cef0af907a619d872d0ec6278c036c24d0831014e036880b05e607a44458053113a0bc42f882e508d211bc44b8895080a394c19d88a106b2213452a806907c20dbc20c89cf0e66135c395864d0b6236ba1b7c48f094232243204359943e1552178c06d101617c4029889d00da202c17981e911160b94234846f112e0f8417887cf11290bce447847100f50bc6036880b05e2225423485f085e3014c44e8e5311410b461a88739131635947f041e980da202c59d8895057e014c44e85f1054a11c422e888f112e394c19d83e1080a22843e788d90cc2213404d84190e6625fc3e5806905e60c9a04dc48f09423172036c053113a0324036809b00f60b4444b82f107c2185415e884d006a0d645df889506760dd43858a5903d10d6604d807b0c220d8405483bd0c9d07a601a8e530f962284034889b03d10bc616888b3112d0b4604d807b00da014c44e82d1112a185415e80c1109a2d4c178835916a6156c2d2865106de13c4276802507ea321a1b7c5a50ab619440c384ed0a5212f46434359806a0f841ac836f105a056c6a786b486df161c1b083d106de169479443d187c21a6c3958c9d0bc10dbe06b80d9012a052c815435987c2161c7358d4511be0cfe282878885e3026c036807b05a2185415e884d16a622541b088a1131a193c2968d91190d0b4604d807b00da014c44e840501820cec17882bd109a00d46aa809f105a0b44450819305ea0f84320848f1a790b4672982d085e3185404dc09b08d6223c029889d0326026c22a889708d6223c230889500a6227417885c30e76)) (q (ReplayFast.packedGroup 6 0xb2a267c8c71192112c277844485f30be46f38641096616ba25bc185056212a66ac8068830306041954493872a1ca2245c96d030d018624588130566184c2548821141a101c40c849300c23f0444d8f25100d124e159861309520bbc20384930921122e159861309522084245839689270bbc31f8493116112a615982ef0c7e17e4192448b85de101c2ed84a9100e3f0424544a985de18fc2bc8997034a14dc3b1898b159a257c64e882689270acc60e4491941a36a4268448b94d21e62239c7910eba1c52226c3db123d10e63068438888f0be4034443784b23282209c05f00ce062a1c2c38500d1102e6f48068880f0a4441143dd987e09b2148c80b05220ba60348de705f219042ce881c85230a4440c8461097e0ba449d88c485d30a4440c86ef1ffa0f74407829110321da42bc82e91042097461b880685230ba44108291102611ac49d86110aca35ec40343ff8e9e206a148c80b06c20ba441083dd101e097418588270676162c148881b080a0f8c2ae8807035e1f2c3ef876d0ed61b5c3388419091e2a7c63b429187ba203c185882705d2115427782910c2a19347fe86a287bb283c1ee8461103211ac409833b08aa206c20282e91042123c20c88091c9d0f7660d880a85d30ba4413830b101e0f7450743f587f20d7c3ce43dd903a166417488270616203c4d9863e85d30ba41ee881d15be144c69543dd8c7a167c2cc839f09da1d442bc82e907ba1484411846b05221184409881b10320f8e5aa82d10ec50f762cf8599073e13b43e342e985d218f42cf85990bda0e7c276864c85d312fc40e88191132206c1ee8813104615840518d2b100e0d4417443dd8abe208a035c06b073d0f565e6806887a312f482e43cb8b0e27641318ffd100d0f165fb829c846f17ac11b85e081070fe404143c388ae3d921aac0c11c6e0d521b7c44d0dd50bce478829e85cb05c449142dd929a0c2c02042d986220c9416c88b885530fe43ff42a78a563ac2152c4b309863ac213dc81b0006247209cc1cb108208d42c38cd7023e09442dc85e28243000c005407b9af601a42c381cb1316151c198895917ae40444c487e7126a04e40608b530d0a0ab403d828d117204845bc81e5034a06c438b86c316fa35e446a8afd012a198c0684265835e1c72121c2b300fd031618b83190182137c2db8c05018a26ec34a87550f7632f431d85f6846723b424f88f8845f01a4629875e83d316c4046c6031daa021e1ff808d00be021c0eac19b03a906a612a830b104e10442a98dbd0396206c1a88d8b0d761bc40ef8969034a23f20c9c2df0012081c3cd84d307820f0c117416980e6201a09bc2b91c0d049e36688c08217034c40740bd85d60acc6298008813701fc44f408382e6009a03fc05311460c4402988a30616222c04d889d00fe198442680bd0b9201ec15f880b0a9e020c44b8455191a20b444687cd11720b6c3e988a10c3a0f3a041c05311460c4404d889d00fe153c02988a30616222c2e482bf00f60d8405e8411086a11cc4058661109a00d4060833b080a355404f882d02fe0264050888d0f9a22e404183c50dba22844bd8264817b01ec02988a30616222c04d889d00fe198442685c9057e202c01a854f0f9a2254230844f041a225c26f80c1017a042c06b80d9012a052c0ad882d1e520c4445c82db11fe0ca2085c1af0d2a1a5c34d873914b219bc480843b1842102c6bf85a30a7502f604d889d00a6228c185888b00fe028c2e482bf1016153c22788970182118426f807b0cc2213401a8069017a036434a89890e721ed418888b9054e401415688a10c1616c473c40bd80d2026c44e807f0a9e118402988a30616222c2e482bf1016052c0ad8c03105901fe04d889d00f60d8405e8561109a042c405807f112a40f47f8407f8136227405e8561109a049c0d7807e824f01ec085880b0136227405e8561148a213203fc09b113a042c405807b00fe02f42b0884d024e04dc2e58ff0826f042c405809f00f6026c44e80bd0ac2213401a83610152183c5a9889714b601fc04d889d017a158409b884c824f026c44e805311460c2c445806904f601fc4168d4502fe0ca203fc07b0136227405e8561109a042c405803500a6228c1b0830b111622343e68127112e05a4307903d112a08cc64689b1105a35140d481b10fa6228424f81e905e226244c583e300fe257c2df811e82d3049c44b810b1016026c44e80bd0ac2213403d805311460c2c44589f5112a05a43b8823300d219940c942338216202c04d889d017a1584426807b00a6228c185888b055206bc21b88a0832701ec0938897013622744fa8895067602f42b0884d0216202c01a805311460c2c44581690e160dd41ec827b0c0215e42d08b5511421d9c30e8b9882d325ec6558e85035e01a46a287e082c715445ff41278216202c03d809b113a02f42b086aa8217026c44e80bd0ac2213402988a300f60c2c44582a5162217c42348f47112d02f603d80531146026c44e830b111602f440582a5162205a444b889509be0d4419d84051e722e3c39f8f4507b21c7c426854305022eea05ec09b113a014c451830b111601ec05e8291112e2d4c42682bd12c20a042308b63112a07047248e7a817b032404d889d00a6228c185888b00f60d8444687cd017a225c81e89a3112a21346468035105a26c40d780691a8a) (q (ReplayFast.packedGroup 6 0x154c0068617060212b445c880501120e9a017c33b03963dd41a88a711c661dc40b18f450b22023c4bd8a59005e15f208dc047044a079415c8825056e201c208811b001a2a8c2a780a91026072c11788b9051a188c35683fe845f0e9c04a8e331166206a08dc04703ca0ae415b880701e6203c2c38263060222e41d38089100a12b41e58b4702960f64294802709e2046c167422583ca0ae457041e581e61bbc30a8547001611bc3c68003142d03ce15980df044a13e2023c0470c2a1184235804703ca037c2a3885f05d208bc079877e845f011c0f2846b01be08ba174c0df053d0b76235885883cb011c06e88d505d2234c0f288c10dde185400584550b12232425680f306220bca0f2c04109ca11ac49d869110a103ce00580f3008e037420281e500820ba404488d310ee20c20f2c09501be3bec0d2800b06762882079c04701ba038446a886911f61bbc30a885f01be24a42378935104e0a7c04a8035080a030434140dd8dde185423788da808f0adc15c82b301ba0c2c2b288db10d2209c23080f30c22212402388fb04060b740f288ca8407209c0518dbd16a624d20f2c0350616239c1318587137a0c044c186f50dee22e40d281b10d321afc395855b03ca17ac06883e50405011e06e830b0572236c07988490822209c15b886911ce159415983611c520b74023858512a5037615982e911a60adc428810b00820be44638597063e115423588c91182030401a831506761cec34b870b180a03641ba84d70296037218fc2b305d2234c17c831f118e0acc2568831051e166e0448f6c863f0acc46382b710a20c7c46a459785660be446388d505d2234c15b8851091e0c7c2c4c04108aa11ac464861711810c7e020882b0bae0c7c46042f985660be44698585888e205a17cc2b311aa010415b82f910a115d625e8c9a85f31184348826c83f306e400440f3898202b42ba4021882225244a581b510c60be44a685851042000c4678c2305de18fc506857901e615ec1928021048e06bc5bc820c81e7104400188cf01e607e22c2c94912960ae42c48585189d1626559894a8b0b06d4431894905722c3c497840513f611c447a884309423eca2bdc6411b5218fc0c184d085f3252c51e89490616308c32382dd05de27c2034c2f900d10b6616c80688327064c03440bd817a01a2112c22500d1159e6f380688acb1f94034455b99da01a22a8d00500d1151e62980688a77226c034427984f201a2108c211106d14ae54380688a4f22ac034450b958a01a2116c22d00d113ee55b806889f3352403444dd9aee01a2269c21119b502be057806889570844574406580ca01a21d3cb7d00d109f613e806886b316740344353842216b217fc2110b55081e1038068837b08440de40578422015a143c211050d0a26108828880ab01540344231846201a217bc21105fd0bae2cd806885bf0b7c03441b9837201a2147c2f700d1037e1758068801b2524491894b0636037c4a682dd12920d4c15981b510c623843fa8069001a0a3c42188210d1224bc6468fd511e90d4e30e849f06a5037e491894b0636127c4a480df07da0d641a9806886b3252415982eb1a690d4e0da857310c5037e4a588cf1292248c001882105720c6c0da80df1a6a0d4c03488430e4208862c9888281bf06d4491831b01be210c0af830111720b7c03487210441037e4a489230006037c41043539292037e15c80de86372524491831b119e000c3838820863706d44318c1b0566217c237846b125e208447a8405018200d419d8d55012a027c421817f05da0c946a4824700d2164c33d428f85d60ac469a423f806233a209ec1cb1df20ab4147813d1c6e34b432e413d847e1ba43818003051a151c1a98c050c9204f418d41ad839600d43768fed184206b412b82490cbe361c0c742d181322e5214ac2d7103d07e650682ef17e612420dac013129103ce17a8ec10d4207e2009c013119e0b743a9882101e62ce4491413b86a2101424f833b08321cb439987310e72262c387897f0f5a3f84564836b16aa02441d384dc81e703cc00988cf05ba1d4c41085850aaa2a9c587861511ea24bc23784050676127c08bc41905a21cb2079c013119e0b743a988210b0a252c4c98555154e2c3c49188f5125e10141f1833b0af20b4431e872d1d59004e44e801309a6252a009c0f3002612ac42184ad104222742c28359154e2c4447a892f080a0d4419d8f49083206943968ae70e72262c45c843d022e3cea009c89d01e6004c421855d013e10442c287f5036a252c256829510be139449788f5080a2ef448b801b06a20cec396873316ca1ce44c5870f0b2210f42a18ac902760daa14ac1b512962274079801310860a5447a8e850e6625fc5aa859308a329a403442959b5622720dac89d01e6004c4218585036a1cb439b87390cea0a540ed88f51faa243c4974295913a03cc2ae858510be139449785c311e906d644e80f30026210c04f8585036a217c272892f162a23d20dac09f0942076c5de88f51faa24ba079c0f311721614228889c81270a5404940f385ca162449781b50b0a23843fa828d0956210c3778a251672198447a882106a22d8c0ad8be1039a1be41e6865f012703cc04b840d01261d0c4ae44d39de228f2255c89d00271614176801287cf12ac0344205840a01a203ec3e70bd201f428542cb9006) (ReplayFast.packedGroup 6 0x30477c88410726014c19282d7014904860d781b880c3014c159861300c217b432740618c9e014c4b982b30c26266c2d885f3030202fc02982b3073225cc02386130b92266c1b081f90dde122c0b8832700c2049c75c81210c3507e60298047056617244cd836103f21abc433882906a20fb42c984a70ede1e9c31b418180a60acc1cc85c913360d8459d870716220c940b88181024e121449941f9808e026411783ed03e7129c2b941d58be6184a0dccc330ed61c443b1873906760d4475584051fc211bc1b585011e91064e0ea81f2817f2c4405f813b8566014a05fc0531b7a05c4639885f0b92184c0c08399017e04ec75c80608303011c1f6849f0ae63b2442a413b92e61fbc2484061808e20144098061027502fe02382ef024e02fc402881302770484412412785de011c4338855105204861f68a32817f0bbc02381af148a23e411983ed0ae502f632f8153031d02ce4b682bf030102260da8862808f02f4090800b008e049c04480d30161011e090800b024e022400181930276208420581210016000c0938089032604ec410899b100e011c402815f094220443de88db012a20940dc829706021c4c45c80b300de09f405f8813079e244c3f8861f0eae0c240fc41b99336201c40887bd0242002c023838b10260f3c30386231e9222e40d282e882770c2c090800b024e025402382b9161e27ec23882790c260034051833d06ee244c3ab89c509ae04ec32888fa82770484005804703721d1409d877e837304840058047093e06e417488b914de398c3d6433d861604840058047108e254c49988f90942023a0c9c19306b20ae419e8279857209e21acc1930242002c00188db104a159c2238da90c820d645f9839e8327048400581270112064c1bbc1210016011c24f8003024e025440282b9161e1df441e81b9080a0ba41c68b4c8327011c090800b024e022404a815f093e000c2c38e5301e618e43d6873106ee064c4098ab9100d0dde24f82b9161e27ec2388b59093e275c5b6875711de266441e433d846a1e3a174c2df0539049e09382b305d107265958b16824f0724093431f868a169a0fcc7a90fed02fe2af83fd017e17120e4c1170521064e0af83ca824f0484023810b118e3db4223828f0e7a234a090c0470266048416f844701be0a3c45c88d30082042c418815b094e049c3a588c0824f04cc09080df088e234c02082df1172188c34f87af0e561eb43b387b30d8a1e9c4c4846512ce214445f810b051a155c0e581388243049c09980470242123c0e48095015a109460d804102162fdc0fc8a171062064c4698eed02b622e44288b6b1182155c0f28522839302f429581c883f304cc2b3835913cd048614881270c821a1c0998047012a02b40fc8c1b0012010408588d310623bb40ad84a710a22dac460831f1b42232409086ea863f1a5c4ca8b85062b142c45c41f9815a0254099804708ca07e4020810b11a6285c41888c107c23bb40ad86b510a2359c58541f988ca113c0568687008e0acc22883150a8e3e1c3ba8caf0f1a1dfc3af8b530d9a172451e4127824e111c32081f9024e04cc4f3852f039207e6093853b18222834093c1f9024d07260998a16824f04cc023812707ce3c0426e83a703260c544288831012a285c46a80410216234c0ad84a7063e0cf44648611085237dc1a7837703910cf60ad89bf1ace368218fc04111aa113c23288c911823a1c1e341279172049c00441c98b522302093c133008e149c18a88d30082042c41881c910a20adc5128126839301043ea810b11aa1b3446081c90aad0c5606f8efa8267045c09942f98a8e0022173cdcb10490a46295800880f7159c03d8640846b045c2a3409981322092117c83502d7186c4024121889e2efc054838f05cd03ce1318cf680f70d646084069897a0e7a023c04700f61bbc0798069088e0b7c45c82970602118437782b70822010408588d310a20a34090816b03960ab4112c6dd03cb265452c85871c0621b20b5c6ef08c2022c10685750859048605b80c1099d01ee03482df11720a3c22380f3008e002c09080410216234c4188623095a05ac30a82b710a201ec49d88c106761c8a03dc0410b0e18dc03d87a682d703cc090810b001601a41478831013e0b7c45c844711a6188c22a8d6911910486034811785be3c52047c4050676045a034c0f303ca0ae40478817052204840344133870a3c5204cc93316a623e2047c08f070a22e2045c4ed0115023e180808f001603cc469826d01e6079415b88510216010402380990ec601ee4c5807b0266232204cc0f30082161c2308535066a285c21484b107a101ee21a807a811f079415b80f3011e000c02088d310a202640b588c9044a12744188089054606946a9807b0ec5089603d872c82d7079415b80f30006214404c88bf008205ac023413982720ab20b5c1cb0bb604cc3bc877113161b9436287871df2296411a884102720e4c3c288b8826713bc347409981e6000c02081e5056e21443ea88bf008e24ec4608099119213bc22a8133106212b404f82f100da0f6434b905f004d04ce079859a82370cec19e4099867600d4001840501820c546aa873b0d2e1af4385809f0132028460280d906ea04cc1f2816b07ae1cba047c41103ca0ae415b80f3008e203c3de8811100e2094112811b08aa11ac40d8813005e))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0208311014a001c17385730c960b62017c08d003600bc3778818805f023400d8985100e206c043800f0b9220443de802e811b01fc2ed808f008202c40b88541010e028c05984a70bb6023c02080b102e227d400785c901320d8400d883d171616c407c816b1052158404640f9810e028c05984a70bb6023c02080b102e227d42e4800f06c2006c140822f105102ce04380470b26176c04780410132187431887ad0ece14dc0d28ae7204502c6043809901461874007849f00fe3b2402340a38bb6023c02080b10c26003c0518561010e176c047804100fe011c42f859316aa1d8c39c88bb0b86217204cc613010e00f400d8827001e1584051886900fe22ec023407592de22e2007c38b00fe021c2ed808f0082006c409803d11f602640078835008e0bb453987ad0ece355c7d08854801f02cc253815b0c3a100c31a88ef0f661eb43d889f50d521cc43ae82e5013e0fdc57c824f13e6136c0cc811509c601d41f5800f01f102ce253815b0fb62e1420187b30f5a1ec447786a90e621d744fa82e5013e0fdc4f980f1022a01d41f58313092502663fd809881631bbc0b8409980fe176c047804101320bb410b4099906a23bc01e808711f6187400d88130bb6023c020809908c20b94043892b003902662ed808f0082021c01e88fb12c22154809801c810f176c0478041010e0b7404c88f9016620d430a8099010e0b7400d810911f200f447d8461016102ce17a82168133185404385db011e010400d846108aa0b940598099017e101c2e4809f130a217458a8bc30b8502fe412893310ce027c58a872d00fe1ce42e1855c8133176c0478041010e1184172801b017e021c22a82dd00360262059c5db011e0104043846105ca115416e801b0166048404cc0990b910486043801b017f101c2e4807f008e06bc52240b38bb6023c02080870166261441484c7030102ce423886702fe01fc1768ec6810f04840b180b30bb6023c0208171010e02fc2648181941a01fa05fc07f05de2834382863e810f176c04780410b92006c01e856112c20a042328a9b06e6021c19584130bb102ce2ed808f0082058c0b885c913ea02fc09080b310ce24cc2b082811576137c47c81e91cd9058e0908163130a219a0b1c9850bb6023c0208121017e01fc17780b3141a123c7b981db013e2154449885d09be312a05fc121003602fa058c07f0162408a090c07f0166176c0478041008e0484811413b8f8220cc41e862109be2b72090c1d705ae2b9c0de819d059902ce2ed808f008200f44a989850c26215c03f803d11f619a442488690036209c0ed82030fe5023e01e830b011e2614434408f807a0c2c00d88db14ca23ec101861280c30b5c037401b940a2a1400d401d808e01fa00dc01d1172006c0478073007a01fc02380610622254a030c6230b260c4401e88fb1e1a018200ec08f057e01bc16b807e8037023c59d808f00e601fc15f85c90bb60b94588803d05de007442e886910aa137c00d8f9d0371007617780470bb60b9415f85c9162200f400e81cb035e02cc47d88d711de137c2028a0d0c7e36a424785790b320e7c29b898f1b6a11e43b1876b0b7a0d141a087390ce2240420d8673012a3adc78780a48167011c58882bf0b9200f40908935035e30cc3b58671141a123c58980951e1e408a047c03d0bb6010418588fb10d202cc494833b011d02ce340807e811f01fc02382b918f21722039c70700fd01be19387c30649018659d8170807b014c03982b900de172402380b3082200f42ed80610082023c09d8163046623e46ab85931add058e5f782771eaa3c5209dc87b008d023e0298073057217244fd845d133602cc01e806f0d5e215404783e3091e127c2bc863d10cd007600f8019003a058c3ed40b380e61d34340805280e706043a680610bb6010403780b30302049c24f813b154a01842ed80410166060409380730006201c07f813a83530bac1cf41818352060445c41a9835236f4059803d00de176c03080410ea6154c0b4809900a6143402341a9807a01bc2ed80610082204c029899b008e06a440340b38302029405982e300a502ce80b855300c2176c020803d02460604052855100a6266c005887b02d102c60588f0e807b00f41f883fd016506062ed806106020102059cbef0c9e19441cf85cd09ea009201ec03d027501ce4cd8052807b00f42af896d0c2211c4309806100e6181414382b700a501ce2a985db00c201042bc89db00e63ff40b4403d954602cc2af8e29007a154c2ac8dc68167157c059803d154638a42b68559082902ce059813b808e014a059c0b300a5049e4128003124d02ce7148aa308e201842ed80411336002c00188250166201a045c8251032127c2028735083100f6551855f010a152c302857908e2176c0308041071600f404582c313b6011a045c05d00be3bcc01e816880df01bc04541239026000c476408b8116014a05fc985100d022e0458707008e266c2ed8061008205a4059c2550aa606bc2c98b788117022c383899b0bb601840208867104a000c005855308c202a46fb809881171c1c2ed80610082101c001800b0dde11843b4808b1f4d01be2358aa280c304ec32781d500c201bc05989a480df01bc059c13b071501be0eb864f069216c44b6806111ae04ec091806f017e23bc0e5895f0ef202cc37286c51026) (ReplayFast.packedGroup 6 0x253c3208bb917a22b5a121c5830d6508f606f8546846712ec029422f8972014a101c2d7042d01a6258806883f3049c46941eb857a20520f4c2b105ae0c9a0edc0071ede04ea035c4b10859016603584b300b2283404d41d5800e181430083ad0a65074e49888f706a23c5a035c06b00b3016402f81c9800e3dba0dec185178d06b6140845280d701ac2cc8973013502162c1853680b306b402c808483732144001885a835b167c042c085073e13b432840858b8e19342cc87690b8e226400384f1035a2b7c3008d71016a009404289450a22083408283ad15120e020d6c5990a2618f20bfc8c102fe234a0c0c25509a6233a0bfc0dd119d05e64328007011102b6056805282d7219409bc137057205a209bc17910b601e40238137000e02240bf885102d60604433849f0c721eb43b38c431aa506060bc885b02fe2144001880702d6001c044804700f215ec30a80a708e20a6c34e885482ff01e44f8817f037a011a0bfc0791df505e603c868702d23e2c14e4169856605a20b0c57105fd04de00380890af2163c31f886680f301e442d8865000e011c044816110a20c2c0bc813710ce0bec30a80530dde119442a8c1308e6017a09bc17910ca001c044807910b605fc09b88b90c463c1c6af413790ca01e442d817f02f220fc023800701120b2442781370db606942bf417f82c205a6428830b02d2017a0bcc16110a20c2c02f8865057205a20b0c86500f2216c0b08a7510a905864328047000e022417788670b1e0bb402982b300f2216c003808916761bbc735880680f32194003804701120584433858f00f205ac42882b305da0b5c42f80531172217425686230c6e1eb4398849d107e201a0b5c86500061c1c403407990ca011c003808902c2219c2c7849f0c721eb43d787670e5605ac42880030e42201c50185e30b62354c0d280791fb2014a03cc86510a20c2c02f804702120bdc32b8079001105ae0b5885510ca001c0b08867008e02242c7849f0c721eb439882b305da014c0b88807093a3f5442e417188e2306a0b5c865000e05844338e530111058643280070112011c20882ef05f60584428830b00a62154001872100be201c383815f09420f84592875b0c9e1cac5ed4163893e18e20b0c85b05de214400181ff100d04fe04a80a71636014a09dc55300bd04861b1805e821f05e402940f98dea1eb4183830904a50386260805281bb09642c78ba480bf017c45140a388be0fd4485408f82fe014a02fc0e110d225440038047129a023c413805f01a6162c05189db02c1028e070886912a2011c0d7808f104e017c06982b9000e253447d80dd0d02294c494408f811e254402380e110d2001c4a68259035e028c46a82b30c2a1bbc235892911f636fc3e540a392a2001c4a680e110d2011c0d7808f01920964400800311b6028c4a985050de61af43c48d15064226f46ca871911be196c1f483a90da5028e2e083010149023e0648951000e253402380e110d2028c46a88db01f2014c04781d312a503e605188d501c221a44a88007129a011c4738801016309644b486f70e561bd435f86f314b21b443538003035e162c6098cf9075e14e43e28437043a30ac1a3823d032e15ac37f865903461b1c1048097092a03c410040a392a2011c0708869000e253412c82b30146056c0d7858b0c2a02c442b88fb14ae002c6ce844f15ed02c600389751299028e4a882b300a60bb44f8877a80bf1c1c02f805305da3dfa02fc109008e001c02f895305de1a1c31f81830921017e0238007129a1b6c3d68767008e038438d405380a6211201dc05f0075026629b8535036606ac32c408d8bce0022043c4d91999014e00380871052023404c805310920c2c41880a3016220ec3098c831faa2a4409d8804816700d416881ac8163001c02980a3013202344fa8a670b9d028e0468099010e001c30980a30c29014e0298098814711ac6414099811a026441d8613072e20d40438829000e210c03f804704b206bc2c58a550e0e376c402409980fe1a044028047011a1bbc0a68835010e20a400382651085023604682b900fd023e2c381af039102360438829000e210c0478805011a20ec2ab883500fe011c15982590b1606bc4188c670d7a1afc52c878b0a72304c19a8461013214144234099902e13fc14b842a811b2014001808c811f023c029c053008e021c41480071af6210a047c849061602361218830810f07ac2aa808710620c2c04688490ea6264c402408d810e20c4046830b10921d4c402883b011e293441a408f800e210c1f08e53108e2c3c3e7883c811b021c418830b10921d4c41f8804810f0c740038843027e01fc4788b9a807b0b1c17c401b8176025c06a4007807a176c04680410616001c047801b011a075c00382c3007a176c04680410616021c00d882702ca236c02382551c5236f447d8935035e03046ce408f90d20adc03f4087803a006c01e85db010e0234020830b11b6232c71488fa811b090c0034087810e01fc003801b007a176c159854f0d260102043c087000e00f42ed807f05660104185886903960982043c007003600f42ed8561057a010427088da805f00d4087400f84860102003c0070ff6023400d85db011e010400389f505ca20443de80870132187400789a3079e201a003c09900360234043802f130a201c30e862f0bb6)) (q (ReplayFast.packedGroup 6 0x76432541cf839e0ac410b817f0016030c2478059000e099430183d9129e054e00385db02a508d602c823484cb016432583c1046b15c41a941cf82fe030c1e08059046a180c0e7864a846b05fc1e080590bf6147410384a90422135210bc17f01860f0402c82af0502081c30184d50a3a0e741a984a882ff15c413240c38ade0f040038eb10186121c0bf805e834f001c4a740c38ade0f0402c80070fd6253c10b82350bde15bc2d883c10af2123c003800b11c61fe45018eb1022e3dbc468825508f2121c175829702e6020c0e5802711ee115c4988fdd06a2030c2a487790ee21b144ca827f03be18dc19b861f034d08d62b783c1046909961e087ea842f0f042b7805906a6085a11ac39f0962002c114c0070bb60b0c00188d0842f001c11a4207811e0bb419641fd8ac60fe44fe41d9841a0d4a0a4c185004e121c0a4834d09a9073e0c084d500b208420c0c2ed042d05fe81182d71d8605fa0b0c579000e176c0b0417f87820b5c02c839f09120b4c0048353040d05864a789310586187473a415391c61fe447b886505e20b0a09eccd3138d04be2ca84a5009a0ce41d9410b81360bbc7e54107919e016446940d3889609e422240cd88b60412020c35f120500b6070842c8003222c016800101a605a430a402d808e01046bd826c800300043a6844f08d2232440780c1005a0104000874d08c2119446083e1019a234c234880f089e0d6c2c3810b10a20edc445804702d2041c3d387af0f622624395875d0bc21ad42d880ad06ba0bcc0e089ae820f0c1436d81068217033446980010e9a118423280070136011c19f817e820f02b4179402d80021d34230844f1192010423288c106a203344698469101e22fc3ea80c116c600b45f081cf0eee1ec43c8876b19fe161c0ec8b891c560ce40838c6b07921ce40a987551bf50336066888a81af08a46c240cd808e034c06680010e9a010400380d71182155c08588c913ea31540b4872703022b345c38af0821700043a685570216034c0668041018204bc1888d1f11d6072c0b483c4825f00043a6855701a6033402085c1114a0a346d1885102d2139206bc0d3019a00043a6804106c204bc0548bbf11923a1c06b412f821615744288047019a00043a6804104ca035e2e08f9a819b033442880010e9a0104003809b008e06042c580d7118230dc2ab40d78082026c023858b019a214439380070302042c06980010e9a0d8463386bd0d86296457e8539066a04bc30880d7119215346fb40d7806a03044dc80d7012a10ac25f815b06e504be04d8047019a1c9c42880410b16001c0c0810b18ce1afc3c580010e9a11841f080c50bc903360668991111503361db80010e9a03344078503119204bc460805f0fa20d62097c46520a9033650d899281970dcc32040c58b620d62050c035025e2c2a000c88b000237ba043cda902c218fa000c001010e25544284087821603341b08047000e22fc3ea81d70302021c46481cb0182028439381de8143072c35d86c313121ce44c58afd027a1512000c001010f033422c837080032324202810b0726011c02087d5018a234c2c7849f02c600043d387ad0f5e1ec447887390e621d743118b5f15f21064050826703fa021c26c80cb1595099e46484050b1e058c3d68731093e35320fec26703fa16cc35840c5818a0bec163810b013e0e4c0ad84a1080a2e42062c393008216dc08580cd008e22fc3ea80c5119211644b38c3d10a10e4e066846b06e3011c02089671af62142066c10b1182011c06980410b160cec5aa80cd0ed62324338839302d20dc43fd84211636394c24788d31cfa19021c9c8c10082011c2c58b550eda1b1433a810b117e1f5405943718216027c04a80d3008205a43fd8e5311a6331c14f40cd8b162d543b5871106760d443468393019a0dc21c9c58b09ed0e3e2d88348871b02d482d438b85d60d620c5c3f9121a158c290814305a202d45bf8bc4821304240c5418d82120632094c10909a1014e0948052824b0494029428f851e014a0b7c16f00a505f60be8052870b131c0294381898a014a1bbc4b500a505b60b6805282f705ec029417782ee014a1b9c4cd00a50b6e16d805285f70bec02942ed85da014a053c0a700a5015602a805286d7132c02940fd81fa014a07dc0fb00a50d8e32384fc80bf194402f43598c9e017a1a4c65500bd0cf6278805e865f14b402f431389ea017a17cc5d100bd0bde279805e85eb14c402f42eb8b9a017a174c5c700bd0a5e1a4805e832b32ec1d54077992a01da01ec047007902ee0038194812702ec049400180060002105c4a1052d067e105819e849f001c12742438c56090a0d1c32f0345020e236808285270a4c3f642e786161072141c28309010ade0038f1a82d30adc0b44117808e045a009c00700250b06160883e85cb118c21942e191ee001c47a42dd895e0ec216cc7f9000e1fd2168c4ed00bd0b2621d82c793ba017a161c823000e208215fc8e3000e238214ec111022a012c401429b8af2164c7974297813e056c08a428785c2014a102c205059909f6678863284f313bc02f41bd850206f213bc255202a25a2130c46300d508f602f894906c63c6a08bc2350562234408b823d04a7142c51d423d846a0ac478a88d0846b28ec11a823d11a108d611a8a3a825704ac029406185620182127c09b05ae) (q (ReplayFast.packedGroup 6 0x75c04d80831046006c21a82e6803700b4000806700f201a404d81d70106208c4a78931019e06d4075801b08be158c1fc813b020a0dfc18088b9006617f422982e9016a01ac5e2833d084e0404246403388be01b40c5401b83ae020c49887f911c6208c47b81590182076c183830906a22d8c00a81cd01f21d0c33a801b01b21974019822a81f310f421f847f081a199a075c02d0002019c034809b03ae020c073d04b1e29033e06085930ff2238c180825d1172412c07c81590dbe27641908307061212bc24d86f30da22654454863307920e4430480490d960ab443a821e810705a43774079800204cc04d406980ce00b4231809b143e02ac216842f088601a4211808302e5019e016806700021d3400184070582075c04d83a51f95019e000874d005a033c033800300ca164c40581d7104605a42ae8dab0c2a048c22a827b14e20aac27b40678e9a033c022802d00ce0b044a74067805a03ac0da80130136287c07384ad00f20b841fc8067070e0e34082829680f301e449840e7926210142c9810f014e241447b80e7029e01e4247852507b2074c132414f89ae0cf428b80b5029e22e4146862302ae0d4421c4157852e0eec30140e781ce02dc27b8c9e81d700042c9802d04ba026c50f87071262055c256861711ee03ac55287af0e560e3c7f240eb867a03ac0a589d881d7031c0754157880a1c1c2c980a7029e22e414682b6829f0a1c7ca40cf80020b6c196874c8107145417c8348805f00bc432402d805a2194016802f826e01fa016c0010106026c01780cf000e00b4062894a819f253c062c5c11e2900b6000802d0106033c04d802f00ca00f40ac8f1504aa06bc2e0835900be16c413c89330182367447c81570aad00f6023803d088e253a035c45f00d60e7c5e284bd085500be00080cf018a0b0c0a781af04aa164c5bc802f03b62522017c59304aa06bc5bc893b005e0b820a7c001019e026c098c1311e29031604d8301117204c42828789018a10da098c2df0079033e04180cf01361c1c055894f04c212fc3b482e514fe0e7c2b78358819f000404d811704aa045c2c981af16f209b2041c001005a1d3400180830586000c0328331095a2a9442987ac8107020c04d87070e9a0004016894f0e0e045c12a80591292033c47b846d1af60d6417a832f02e60a9431e852907de0bfa067c58b035e1f2c3b6876b0dae19c411180cf024f011449840cf867610147f387de8107026c3a68001005a045c28286bd0e0e020c4a48255035e2bc40ed4079880a01e2041c59304aa06bc25680f31c4614140ae814f0f661eb435e87890dae1d9c0ef83af0f961d9203cc593019d019e0338082808b09e402f402d805a0b4c403884d026e06e405680791f8500b601681af05a6000412a8339008a049c4a7806501c2001c23086111296026c2c580ad08560cd429c876d0d8a319c7578bd2808b000404d802d02621d3405680e10b2609540d7830111720a1c022814b06421bcc3688fda808b164c12a81af02560a8c02286d50012188c0ce82cd117104c6001813080cb101c412402d85a60ce419883370e9a038404d80ad051e10b4016845f0a3e05bc0be904700c90ce61c282f101350cde04d83310e9a038400080ad051e011c21682a30862208c4a48ee108be069419a82630a7236fc47b433180020cb6001801d10450b4e169809b0e0e253c1c282f185f6190216dc1170135000600088d085a7026c08b870711a22194064813184aa06bc6ab876d0df604c419041c783ce077c0e3807084d31bd43d6896904b609a2167c2bd09c90b1e1fc835f008201b44064083867a020a15bc62304f90a7e15e86ee85170b6c1664125812a0492142c05f06520cf4057427f870a283201dc467007509ce053829e82ef0ac41768177064d089e30086050b620eb473c83bd16a1070e194851b0c0103ee07d808f044d05fe0478285065209cc13f402d815a00b4070843108be05fa0bdc2ed040a070c057802502f60ca2144c17b02da009417a835880ab0dac02a812a84ff0b3c07d802484eb05ec0124183830604a2133c3e10f6d04f61778817056620fc09e41e386b20ba413a4065804a01940ea41c3a09e03ec16740b985163b3c01880b9000a070c0f14265852e0d22097c3db025d047618683cd1c0a047211ac06d0801085e09d835906560bd414441a38746068a106c0ad053d07660568d1d001100b6056802c839f32bc15141a9815a0384218817f877e04aa0a4c349067a016a067c33b1b69030e13c844080db0f040038417000e030c7b7801f00da026a061c4870692030c04d401f81360164003894f0782030c00f812103fa21940e58149056e1354067808f05da33820a4c487091208441a484fb2045048625883c1046a06a2013c3f900b20ac40c2846d0302009c0a4848700b6135452f80ab0932246a036c48f00b2001c036874d096204840b0c93905ae408a090c007129e18742b982b680db15e42478059000e253c47b861d1c85007e10683c1000e3ac40bf800b03b2073c02c83c106a612dc24780070776176c24383770242253c0b0801f06620d3c161886511ee112404f806d006a02dc7f74161800e176c4a788e30ff20b0c43288f700da0cec01a896a824301641e08353096e04840bf8161001504861e0820d02420e7a0ecc0c3078201641fc835f0c06) (ReplayFast.packedGroup 6 0x59c45c83410cfa010c0fb8010804b026c000802500570a1c78a4025813600640eb8a0304e50066017802d004a0004001809b0e9a00641b68007013600ac18088b905c600c602e83588057111c03d4019805a000400d816504c600c40d7858b005625a481486f3003229647e480b0805700042c58263035e099c0b28003005500c601680250c5e026c064803c805b009401682c30002026c018868106d901c61d290168063009401680010066006c04d862f0e9a0084003813b035e09541808b7911720b8c14d402d800200cc0168031003500de6d4863f03061902018c58b02be06bc12a832104ee260c37986f50dee006436886bf0e5630ac10e82230f8a178c11c856b0096065c01b86790cee1b241048303040100b6012809b003600b417d862f05e218fc11983731f4e00843a6402d804a026c01985db05f6021a012c02f004a006c01688d30ffa23940188071016201ce0d3894a80e300b4450804f808e253a018c02d004a234c00d80c903f201c4039894e80572c5c4c186f3006200ac3688a59044614e41d7867f009d01ce00381af1296162c12a88a1015a01cc29c876d0df62b0a039c1af000e252c2c5826711f211944f24071819207e445080ad051e073a016c02500360004016807104aa0882038c09b019204c2036c189069100b6012802d0001015e715850f0122068c29a402d80361434001874d013602b41478290804b00940b5884d004b015c41280250002228400d802d129e001c4a582b90d0e06bc12a8c17050e25a413b86f511f21afc757814c80c7129c67e8aa480af026c000801b00c61ef4408802d058609540d7859300ae11f444187b307be1b5c3628309038e088a031c09b0002009400d802d08f609542c98883035e0a1c34388e30ff2015c3d986d7043a07dc02140578b2630047158ebf06861912021c2870599009600d809b0002010c0128865129e00340168255035e164c5bc813a804b006c04d80010086219400080430e9a253c13180250059010e3a68007026e011c006872114aa00940fc81ff11f100960d7858b093e141455280f311061eac35e87b302aa0f7c3e281e70dae08ec03882228037006c012804305de026a021c01b0086018c1ac40438036015c021405d80ba18fa021c04300bd01766d4805c80870b44012801b00860d6403682ef058a006c01282ef00fd01b632084c3043501762b782fe8087006c158809a804b006c0128043129e0af43fd82cf11f20a7c49381d700ba01cc05f405d929e0af4047805d064d019e04f84ad067634fa031c327064a05d403140438086017a02bc2af0135010e02b833d04f2009400d824100da24c40608067010a188c14680a912562494021845f01360abc1958f2b0296061c28a8083036a079436e8697055a07040f681ef00520dec6ec80d08087006c012805700da09e419e824100ce02143118931015224ac49288f701360abc1958f2b0a3209b45b181c103da010c4fb40a98036009419e8241011e0174194408591720a5404d40678036019c012408385d607f2036c33d057a07ac28c861480cf075c00ec01d0136037c49c4057867a009400d8057030a146449b882280bb0bb404d4057848207ac19582bb104501161978358807712f408c4025808a015c4a780670076219403680251aae072c3b18989055a18246b040258036017422f835900be0bd4197833d05a2061c0128eb107f621f2035c2d70599017647b80350f7e1f8c12c813b129100ee0338057129e011441184630036061443281af01360ac405580ed0052141435e806b03c200ec0e5821680770614231834d00ba00ec1e180c680d70614123832a80cf00cc02b894f10ca011400d809b01be019c45c828d00da020c2bc85871dc2021432581cb00d60ab41fc87830dc1020e036801b00ce22e4311828d01be21940418085039601ac156845f03761b72042c01b1292192c14b823d03860d22041c06d0036019c45c828d10ca327c0e5806b055a117c112406d816e0304069893080d723dc0548b53018624c2032c0c1021a2e5a02bc045003601a404d4045808a015c432894f124a026c032806b0b2606bc492805f09ae09e433589310e763012035c04500ae21944a789250136019406484ad0036037c03388b900d615e4770864b01060fe430082eb00d9020e00d864b02a60f640ea806d830e0ca2035c623124a39d4093406781be08140c3828480cb12b400d802d104606140f4895b1171015e022801b000e026c023800b056604dc383885f001a06bc30a86130b1611ac02b81c500c9015e329881311de322c24e40458036023c033804501c2026c17680ad025640cc22f852907f60fbc02b406985661bba022c0670036023c04d82ed001601a4432894f00d6208c0368361008a24c406084050106252404288b9051a188c0a3829702920ca2042c2ed02fd020e0058931080a03044a78593035e1fe4471831d1af6020c45c8623061a0c3c06280850a72335c1a080cf169e01dc24b869b079219bc11f40cf8ec20d52062c28d080a1d8c3b58739052609143388355032a3012041c28b06b20f1c255406d929e164c0d7801b11ee00d408d8ce103cd01ae176808f05620c9a034c2ed011e0acc19340678036351404782848067026c016c047022e208a00dc00100ce006c062809a803701a40338001005a)))) (q (q (ReplayFast.packedGroup 6 0xac0498015089a004a015c2fd0ee633fa008c4a1002207143ed802a8063056c2c588e30ff2253c36d84a70c461ecc3d78d5f0d521cac0d581b304be0472017c58b104620443de88250db6129c6d587af0f62204c395875d07c2394c097825f0bc208dc283800b0b6631ac281881a805300a40b5402b8b160c14311828d1ca21e9c6af89b5131606ac18f402985da0abc015824102da0c9a002c023000e253c2c9800518c20d62002c003013605ac0028009852a22e2002c00505d20d62002c09b000e006c2ed82bf00320b0c011894f000605ac15782810056129c2c986230c6e1e9c20f830f005e24940ad87b30d521d243d687670cea0b6400488f7002a14dc29a81ab066a001401480310b622fb47588487069100c64c585450a860d940964029885210c423b8095086a044407a840e8013026c00d8003055e0a04015815b0046158c014835307423b54004879f0b62064404a8243053900a62b185ff0c0a0bac0c9802906fa0de46fc80da805f129c2c986230c6e1eb439887b30d5219d40ad809f00ce3b4c10580db068a0124186803880570bb419240238006026c17789730af2006c01881d7004600ac01b88b7001f000c18e8949001e184c30a8465190500ae001809b005600c2011c2ef141a18bc1b98023005d00c6001809b11ba05aa012c38b0652017c0a18274804718fc32082331f4d0066001801b0032026c011802503ae02ec47b894f1aae1d9c3c580dd129205dc0308074804b026c0b5801b0006006404d8023004a022401883e10b160a5445c828d02ee00f472986230db6129c0058d5f169234c43ca87a70f5e1a040d581b3042616cc19986e7025e1fe4165403d87c2253c59d8b11001624cc25088c2806323dc47c8b3b13f60a540058919014a218420280e4804b0ac42ed800702ee0184170894f094e22e42c986230c6e1eb43b3853716aa0694703800a8047000c04d82b1003618bc177806f004a008c017c00b1af60082011c0230005009604d8003004a0324085402580060bbc0038030803300942c58003013605c41588019063a006c43281af005e253c6a987670f5a1b6c4b880a705e500be001809b004a176c1778030805b164c03140258032026c012800302e2006c432894900c222e44b7894f0006006404d817110ca00ae4b98a0d0af23e9c4c78487071d00960bb80028033075c01280890b16006c0018019154e0aec06488e30ff2026c085894f0db61e9c3d6898b0ece14dc29a81a50356040c492831f083e0542012c003007e0aec14085630326066c17585d50bfd0066553809b05da0092009c62d0ce50046742833b0e6e1ccc354897f186614d410c820a8007000404d800300f2006c00c802d0022004c2c5825d005600bc441825d104a23e445a8c12805f00bc3a6846901d100be12e858b1b32220c47c402b91ee38bc4a7401382be004c15f82e1129e164c48a84a70f661eb43d886750ece1d7401582c301ee39fc18385370a6a00540d58369023e0362015c013129e164c48a87ad0ece0b8415a802b0e9a02ac1e9402b8b26384448a4011805a026c001801b02be01e400c8011005e162c12e803d0e9a289c015403d88223bbc0fc402f86c2057c0eb81b500260afc16c82c30452253c2c98915094e220c18082690f661ebc3d8824b04b622e43b386a90eba0c240c7822b005e0a5c036402f8e0200bc089811501de027404b82d51af2197c0fb81ab039a1a2a017c04b009a08541a3853c802301e4008825d0036162c016809b00060064527802b9106253a008c019007e026c15a81b500221d3450e80ab028209bc0044011803206d409d809b00f2000c00d8019002600b44a78593122a1ecc3548301117200fc0da8563005e0ad40158271016a00440a081a108b60b540a281bf01c500ae009802b036900be15a815f012a28ec0cc81b701de07c40e881a106020b5445c402d813601e400d8019005a00bc01e805d10460d9c47b403d8032026c6d5830111720b8c7e3809b003600640eb8079000600b40178dab10462b0c37a8699012a3684173402f836a08a4038874c805b026c00c82b5007a00bc03c802d04ba162c04d80190006006c021805d89063c52021cd9911ed00be04d802f003100f63a680ab1e1e3c52017ca4f074a3e62016c09b0032004c016874d0156006415a8f30805b00b4170801b0032026c0da80131f320b8c09d88b905b20afc15a800300f2057c01782a1036e078a017c4a1012a28ec09f81910e6e1ccc354897f025e2d542c1829c805b00640da809b056a000c00d803f005a1d3450e80ab081229f40a08fa705060632016c019036a158c01f801b0136004c09d8003082200ac05a8a9d005a0fc42fa85fb069218f41898128805b0e24066838280570ad479581f48023006415a803f0ac63cac0f8400380220064000809b05f600ac00181d90e9900ae17d81d71f963bb400440118032000400881b50026026c015822901ce1d32015c0190022000404d802b00263e7a012c1d71406029c7ca40118136000403c825d0b16006c00c81d700220094016894f10460b9c67a8aed01821bc43038739059100b6056802b1f7d009604d80110002006401586871f31004604d800100f209742c5801b00321d340018025104a208c3de81631ca63ff43d9812314461bec36b827b060e163419083010116) (ReplayFast.packedGroup 5 0xc003830b0c52058404d40058006002c30e8593000e002416182d9057e0c2c314809b001e06bc0028925015a004407f89710c620bcc24780130ec60e6a009c007124a02b400181af03ae187439c87b51aae1db43628319047e004c21a84df0fd23b443e48c748027001c49280ad05da000c498836f0862411c1df834b00a604ac1da89c10646089a008c1af000618742c98d57131e2de43b385bf0b7a095c18c87ad072a18c471584a3077100160078003000a002a007c09b00060c2c314800705da24e2005c003061618a40018311049e22e2004c003061618a404d800912922cec006874d0c5e0082004c003061618a404d80612045001630e849f0ae5000e00d800f0012002c00c80050136011c009800301be004400a829102b6129c2c380c9012a2dac47b801d1b421a5c34c8a59132a19ac3ac81b100ad0076492836f1261005604d8005008e006c001800b001e004c00c800911c6005445c857700d50056146801d170900460ad85870bb6011c3fc88e3013e394c2738135109623dc49886970eae03544d38957016e135c00888b900d60d240ee856880130064002809b008e1fe44718013001e000c06f800b003605ec45c8009124a02b400a804500460ca402a80af1d6203f411783130919008e00d80050016026c001800f00260064023817b1172238c3fc8009051200560238925015a0a3431185870ff2238c186801d0c6238ac2478431066a005200ec1cb0f4e1ecc3d687af13121b143b3872b027100263118587093e093474087ad0eae1e2439887671dca335c1ac805f0b62135c2f1825100110066002809b008e252409d8003000a026c023894901be192c00d800b001e004c00c8329064a007429581e2803b011c51d8299062a011c51d822d032202540e5815b094e1fe447180c90c46008c4af85b10692135c0a1810901020f54118839f0af2007431b89310f4e030430c40238c461de43b886a90d8a265408882dd108218dc2c08802803b0bdc02f4019800a026c02389490006192c06f8024802b0a340e585350ec61db44c489b50cea1b1418782ad1df2210405c80c1081d004e00180050039004624f89ff0eae38643118b8514161fc473a87b3068a1aa4078820b09d21bf4028400f800a00ca005c0050136013c001800501be36a4506853b008e3ac4243805e80132be403e80bd0a110016136801b0006006404d8023000a00240eb8d7b001e0032004c08902d600240b582af005200bc01886131b56002c47286cd11ad002e1468dab0b160044005850300261b6c36686231cca09f43d687db11de0f7c20687670131004e14687fd11f224cc060835103f6)) (q (ReplayFast.packedGroup 4 0x5e1ab8c190e0638dc050401385b20afc2c98b5514661db400886750d8a02cc0b5400b800a00340038013124a117c00583f501460b1c01d84b1054d002e0048005001a001c00989250136002c0b5845f07f2000c30e85930c5e15cc247890d0a4205d402d801706c608446308600802f0fe422f852109d61ae2009c005001a000c004861d0136004c256857302f2005615782032045004e00283f9001a003c003809b0006023c176801102d6004c1af819f1262030400a890909ae30143a18675062222e4047831d062e0c6407d812500ed00560028007001218bc11a838106ee0a9c0204013835e0034004859319c22de2008c2af0502081a007c005001a001c04d8823030a003c492846300763d9401382a8801f001404d82b1001e0604004816b00061874135400f81360ac40028185000e003c49284630a7d003e002800f05c2026c0de82ed0ca60022007c2a9003e06b2006c1c90005002e002805900060fe40fe81ad0242117c108856f121a14845e28175041e0d8a004c00500060c2c083809b00e601644a4813d000a09fc04d4005800600140448009001618740f9400b800a000c1858629013601cc4b98311002d002604d80051292000c185862905660bb4004862f041a0032004c62905da01cc01080cb0e9900160058005005a) (q (ReplayFast.packedGroup 3 0xc185800100d22522003c00d002a0024007800b05c2004c04d8007011a05ac00889310006187401a8d570ae61db433a80648023002c04d8005001a001c0088925002a02340b5800900061874352844b01ae361408c83f302ea061c02d81d4802b002404d800b05c2003c00a88bb02d50056001809b001a001400a40138136001c008892500160014006808f05da06a2008c00b05c2003c00180090c3a164c033809b000a0024001861d001e003400582e101921044009833b05b20afc0038593011e00440b581af006a14e408d87e318421d8c3b6876b047e092439c86750e220dd45ff83d9002e10d460284751241) (ReplayFast.packedGroup 1 0xc00080050136037c0019023000a011c129400186160002002c003000e0f74002400780060c2c000809b02d60a548114005800e026c00480050636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2245447 : (runProg 6 (evenMask 217) (s2245447,get4 s2245447 0) p2245447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2245447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),Z2060,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z362 71),Z4013,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,(R u37 Z2291 37),Z3380⟩,⟨⟨Z641,Z4116,Z641,Z641⟩,(R u31 (R u27 Z1554 27) 31),Z2437,Z3635⟩,⟨Z801,Z1866,(R u50 Z2758 50),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1101 u30 30),(R (R Z2143 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z455,(R Z4032 u26 26),Z455,Z455⟩,(R (R Z1338 u89 89) u122 122),Z2342,Z3443⟩,⟨⟨Z696,Z4135,Z696,Z696⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2482 u128 128),Z3689⟩,⟨(R u65 Z849 65),Z1905,Z2794,Z3861⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3975,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z503 27),Z4067,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1440,Z2368,Z3512⟩,⟨⟨(R u71 Z736 71),Z4158,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u50 Z1729 50),Z2594,Z3722⟩,⟨Z917,(R u101 Z1939 101),Z2830,Z3897⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3994,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,Z2261,Z3322⟩,⟨⟨Z587,Z4095,Z587,Z587⟩,Z1532,Z2389,Z3577⟩,⟨Z775,Z1818,Z2691,Z3764⟩,⟨(R Z993 u52 52),Z2028,(R (R Z2880 u52 52) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3941,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1056,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z368 71),(R Z4018 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1231,(R u101 Z2311 101),Z3386⟩,⟨⟨Z652,Z4122,Z652,Z652⟩,(R u31 (R u27 Z1559 27) 31),(R (R Z2458 u44 44) u64 64),Z3652⟩,⟨Z805,Z1870,(R u50 Z2765 50),Z3827⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z1114,(R (R Z2164 u105 105) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,(R u27 Z1355 27),Z2346,Z3458⟩,⟨⟨Z703,Z4139,Z703,Z703⟩,(R (R Z1656 u95 95) u128 128),(R Z2487 u128 128),Z3696⟩,⟨(R u50 Z868 50),(R u37 Z1909 37),(R Z2801 u114 114),Z3874⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,Z1183,(R (R Z2222 u105 105) u123 123),(R u31 Z3231 31)⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,Z1447,Z2372,Z3519⟩,⟨⟨(R u71 Z749 71),(R Z4162 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1749,(R (R Z2619 u52 52) u59 59),Z3750⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z2837,Z3901⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1205,Z2265,Z3328⟩,⟨⟨Z596,Z4103,Z596,Z596⟩,Z1536,Z2408,Z3608⟩,⟨Z780,Z1831,(R Z2697 u114 114),Z3780⟩,⟨Z1008,Z2033,(R (R Z2884 u52 52) u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,Z2117,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4023 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2330,Z3410⟩,⟨⟨(R Z675 u30 30),(R Z4126 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u31 (R u27 Z1566 27) 31),Z2462,Z3658⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R u50 Z2770 50),Z3831⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,Z1128,(R (R Z2168 u105 105) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4057,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1432,Z2356,Z3481⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4144 u60 60),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u37 (R u1 Z1672 1) 37),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3710⟩,⟨(R u50 Z880 50),(R u37 Z1915 37),Z2806,Z3878⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3984,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,Z2253,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z567 u28 28),(R Z4076 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1497 u95 95) u125 125),Z2377,Z3528⟩,⟨⟨Z764,(R Z4166 u60 60),Z764,Z764⟩,Z1773,(R u113 Z2632 113),Z3756⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2847,Z3907⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4003,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1215,Z2269,Z3337⟩,⟨⟨Z602,Z4107,Z602,Z602⟩,Z1540,Z2418,Z3614⟩,⟨Z790,(R (R Z1842 u44 44) u52 52),(R u113 (R u101 Z2732 101) 113),Z3786⟩,⟨Z1020,Z2049,Z2891,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1095,(R (R Z2138 u44 44) u58 58),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z444,(R Z4027 u26 26),Z444,Z444⟩,Z1328,Z2336,Z3434⟩,⟨⟨Z683,Z4130,Z683,Z683⟩,(R u31 (R u27 Z1572 27) 31),Z2468,Z3666⟩,⟨(R Z833 u49 49),(R u101 Z1895 101),Z2781,Z3837⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,(R u7 Z1145 7),(R (R Z2191 u44 44) u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u27 Z496 27),(R Z4062 u60 60),(R u27 Z496 27),(R u27 Z496 27)⟩,Z1436,Z2362,Z3488⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4149,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u50 Z1724 50),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3716⟩,⟨Z895,(R u101 Z1934 101),Z2813,Z3882⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3989,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1195,Z2257,Z3317⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4085,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1528,Z2383,Z3545⟩,⟨Z770,Z1799,Z2680,Z3760⟩,⟨Z973,Z2011,Z2858,Z3913⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4008,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2276,Z3352⟩,⟨⟨(R Z625 u5 5),Z4112,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1544,Z2430,Z3618⟩,⟨Z797,Z1857,Z2753,Z3792⟩,⟨Z1025,Z2054,Z2898,(R Z3933 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,Z2061,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4014 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,(R u37 Z2294 37),Z3382⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4117,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u31 Z1556 31),Z2439,Z3644⟩,⟨Z802,Z1867,(R u50 Z2760 50),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1102 u30 30),Z2154,(R u57 Z3112 57)⟩,⟨⟨Z458,(R Z4033 u26 26),Z458,Z458⟩,(R (R Z1339 u89 89) u122 122),Z2343,Z3446⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,Z1649,(R Z2484 u128 128),Z3690⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1906 37),Z2795,Z3866⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3976,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1167 71),(R Z2218 u105 105),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u27 Z509 27),Z4068,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1441 u91 91),Z2369,Z3514⟩,⟨⟨(R u71 Z740 71),(R Z4159 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1730,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3724⟩,⟨(R u27 Z919 27),(R u101 Z1940 101),Z2832,Z3898⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3995,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1200,Z2262,Z3323⟩,⟨⟨Z593,(R Z4097 u60 60),Z593,Z593⟩,Z1533,Z2392,Z3578⟩,⟨Z776,Z1819,Z2692,Z3775⟩,⟨(R (R Z994 u28 28) u52 52),Z2029,(R (R Z2881 u52 52) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3942 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1060,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),(R Z4019 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1233,(R u101 Z2317 101),Z3388⟩,⟨⟨Z653,Z4123,Z653,Z653⟩,(R u31 (R u27 Z1560 27) 31),(R Z2459 u64 64),Z3653⟩,⟨Z806,(R u37 Z1874 37),(R u50 Z2766 50),Z3828⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z1123,(R Z2165 u105 105),(R u57 Z3123 57)⟩,⟨⟨Z482,Z4054,Z482,Z482⟩,(R u31 (R u27 Z1358 27) 31),Z2347,Z3469⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,(R (R Z1657 u95 95) u128 128),(R u121 (R u113 Z2525 113) 121),Z3703⟩,⟨(R u50 Z871 50),(R u37 Z1910 37),(R Z2802 u114 114),Z3875⟩⟩,⟨⟨⟨Z264,Z3980,Z264,Z264⟩,Z1184,Z2250,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,Z4072,Z547,Z547⟩,(R Z1472 u30 30),Z2373,Z3524⟩,⟨⟨Z758,Z4163,Z758,Z758⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 Z2621 113),Z3752⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1971 7) 37),Z2839,Z3902⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3999 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2266,Z3331⟩,⟨⟨Z597,Z4104,Z597,Z597⟩,Z1537,Z2409,Z3609⟩,⟨Z782,(R (R Z1839 u44 44) u52 52),(R u37 Z2716 37),Z3782⟩,⟨Z1013,Z2034,(R (R Z2885 u52 52) u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2124,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z410,(R Z4024 u26 26),Z410,Z410⟩,(R u57 Z1253 57),Z2332,Z3413⟩,⟨⟨(R Z676 u30 30),(R Z4127 u60 60),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u31 Z1568 31),Z2463,Z3660⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u50 Z2771 50),Z3832⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,(R u7 Z1135 7),(R Z2169 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4058,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1433,Z2358,Z3483⟩,⟨⟨(R u7 Z714 7),Z4145,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u50 Z2560 50),Z3712⟩,⟨(R u50 Z883 50),Z1931,Z2807,Z3879⟩⟩,⟨⟨⟨Z287,Z3985,Z287,Z287⟩,Z1191,Z2254,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R Z568 u44 44),Z4077,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1498 u89 89) u125 125),Z2379,Z3530⟩,⟨⟨Z765,Z4167,Z765,Z765⟩,Z1787,(R Z2645 u123 123),Z3757⟩,⟨(R Z964 u91 91),(R u101 (R u71 Z1997 71) 101),Z2850,Z3908⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4005,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1217,Z2271,Z3338⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,Z1541,Z2420,Z3615⟩,⟨Z791,(R (R Z1843 u44 44) u52 52),(R u101 Z2736 101),Z3787⟩,⟨Z1021,Z2051,Z2892,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1097 u30 30),(R (R Z2140 u44 44) u58 58),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z447,(R Z4029 u26 26),Z447,Z447⟩,(R Z1335 u89 89),Z2339,Z3436⟩,⟨⟨Z685,Z4131,Z685,Z685⟩,(R u31 Z1577 31),Z2470,Z3668⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),Z2783,Z3840⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u31 (R u7 Z1146 7) 31),(R (R Z2193 u44 44) u59 59),Z3204⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,Z1437,Z2365,Z3508⟩,⟨⟨(R u7 Z723 7),(R Z4150 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u50 Z1726 50),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨Z901,(R u101 Z1936 101),Z2815,Z3883⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3990,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1196,Z2258,Z3318⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4087,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1529,Z2385,Z3572⟩,⟨Z771,(R Z1813 u97 97),Z2681,Z3761⟩,⟨Z982,Z2022,Z2859,Z3915⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4009,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,(R u37 Z2278 37),Z3372⟩,⟨⟨Z628,Z4113,Z628,Z628⟩,Z1545,Z2432,Z3619⟩,⟨Z798,Z1860,(R u50 Z2754 50),Z3801⟩,⟨Z1028,Z2055,Z2901,(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,(R u57 Z2067 57),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4015,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,Z2299,Z3384⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4118,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u31 Z1557 31),Z2450,Z3645⟩,⟨Z803,Z1868,Z2762,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,Z2156,(R u57 Z3116 57)⟩,⟨⟨(R Z465 u26 26),Z4050,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u31 (R u27 Z1352 27) 31),Z2344,Z3449⟩,⟨⟨Z701,(R Z4137 u60 60),Z701,Z701⟩,(R (R Z1654 u95 95) u128 128),(R Z2485 u128 128),Z3691⟩,⟨Z864,(R u37 Z1907 37),Z2799,Z3868⟩⟩,⟨⟨⟨Z247,(R Z3977 u60 60),Z247,Z247⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4069,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R Z1444 u91 91),Z2370,Z3515⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u50 Z1732 50),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3737⟩,⟨Z921,(R u101 Z1941 101),Z2833,Z3899⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3996 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1201,Z2263,Z3324⟩,⟨⟨Z594,Z4099,Z594,Z594⟩,Z1534,Z2406,Z3579⟩,⟨Z777,Z1822,Z2693,Z3776⟩,⟨(R (R Z995 u28 28) u52 52),Z2030,(R Z2882 u52 52),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z370 71),(R Z4020 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨Z665,Z4124,Z665,Z665⟩,(R u31 (R u27 Z1564 27) 31),(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨Z808,(R u37 Z1875 37),Z2767,Z3829⟩⟩,⟨⟨⟨Z156,(R Z3962 u26 26),Z156,Z156⟩,Z1124,(R (R Z2166 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z485,Z4055,Z485,Z485⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2348,Z3477⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,(R Z1658 u128 128),(R u121 (R u113 Z2529 113) 121),Z3707⟩,⟨Z876,(R u37 Z1911 37),(R Z2804 u114 114),Z3876⟩⟩,⟨⟨⟨Z267,(R Z3981 u26 26),Z267,Z267⟩,Z1186,Z2251,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2374,Z3525⟩,⟨⟨Z759,Z4164,Z759,Z759⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 Z2623 113),Z3753⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),Z2841,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2267,Z3333⟩,⟨⟨Z598,Z4105,Z598,Z598⟩,Z1538,Z2411,Z3610⟩,⟨Z787,(R Z1840 u44 44),(R Z2722 u49 49),Z3783⟩,⟨Z1017,Z2035,Z2886,Z3925⟩⟩⟩,⟨⟨⟨⟨Z61,Z3949,Z61,Z61⟩,Z1088,Z2126,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z440,(R Z4025 u26 26),Z440,Z440⟩,(R u57 Z1254 57),Z2333,Z3432⟩,⟨⟨(R Z678 u30 30),Z4128,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u31 Z1569 31),Z2465,Z3663⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),(R u50 Z2772 50),Z3833⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,(R u31 (R u7 Z1137 7) 31),Z2170,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4060,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1434,Z2359,Z3485⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4146,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1712,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3713⟩,⟨(R Z885 u26 26),(R u101 Z1932 101),Z2808,Z3880⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,Z1193,Z2255,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4078,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2380,Z3531⟩,⟨Z768,Z1788,Z2678,Z3758⟩,⟨(R Z969 u91 91),(R u101 (R u71 Z1999 71) 101),Z2855,Z3909⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4006,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1219,Z2273,Z3339⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,Z1542,Z2424,Z3616⟩,⟨Z794,(R (R Z1844 u44 44) u52 52),(R u101 Z2742 101),Z3789⟩,⟨Z1022,Z2052,Z2895,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1098 u30 30),(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z451,(R Z4030 u26 26),Z451,Z451⟩,(R (R Z1336 u89 89) u122 122),Z2340,Z3437⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,Z1606,Z2476,Z3670⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2788,Z3841⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,(R u7 Z1148 7),(R (R Z2194 u44 44) u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z499 27),Z4064,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1438,Z2366,Z3509⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4151,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1727,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3719⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1937 101),Z2817,Z3895⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,Z2259,Z3319⟩,⟨⟨Z583,Z4089,Z583,Z583⟩,Z1530,Z2386,Z3574⟩,⟨Z772,(R Z1814 u97 97),Z2682,Z3762⟩,⟨(R Z991 u28 28),Z2023,Z2862,Z3916⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4010,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,(R u37 Z2285 37),Z3373⟩,⟨⟨Z629,Z4114,Z629,Z629⟩,Z1546,Z2434,Z3620⟩,⟨Z799,Z1862,Z2755,Z3805⟩,⟨Z1032,Z2056,(R Z2906 u128 128),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3940,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1229,(R u101 Z2304 101),Z3385⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4119,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u31 (R u27 Z1558 27) 31),(R (R Z2456 u44 44) u64 64),Z3651⟩,⟨Z804,Z1869,(R u50 Z2764 50),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2161,(R u57 Z3117 57)⟩,⟨⟨Z478,Z4051,Z478,Z478⟩,(R u31 (R u27 Z1353 27) 31),Z2345,Z3452⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,(R (R Z1655 u95 95) u128 128),(R Z2486 u128 128),Z3692⟩,⟨Z865,(R u37 Z1908 37),(R Z2800 u114 114),Z3873⟩⟩,⟨⟨⟨Z259,Z3978,Z259,Z259⟩,Z1182,(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4070,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R Z1445 u91 91),Z2371,Z3517⟩,⟨⟨(R u71 Z746 71),Z4161,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1734,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3739⟩,⟨(R u27 Z922 27),Z1958,Z2834,Z3900⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2264,Z3327⟩,⟨⟨Z595,Z4101,Z595,Z595⟩,Z1535,Z2407,Z3589⟩,⟨Z778,Z1825,(R Z2696 u114 114),Z3778⟩,⟨(R (R Z996 u28 28) u52 52),Z2031,(R Z2883 u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u69 69),Z2086,Z3098⟩,⟨⟨(R u1 Z389 1),(R Z4022 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2329,Z3401⟩,⟨⟨Z670,Z4125,Z670,Z670⟩,(R u31 (R u27 Z1565 27) 31),(R (R Z2461 u44 44) u64 64),Z3656⟩,⟨Z809,(R u37 Z1885 37),Z2768,Z3830⟩⟩,⟨⟨⟨Z157,Z3964,Z157,Z157⟩,Z1127,(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4056,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1431,Z2349,Z3479⟩,⟨⟨(R u7 Z710 7),Z4143,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2532 113) 121),Z3708⟩,⟨(R u50 Z877 50),(R u37 Z1912 37),(R Z2805 u114 114),Z3877⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3983,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1187,Z2252,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2375,Z3527⟩,⟨⟨Z761,(R Z4165 u60 60),Z761,Z761⟩,Z1765,Z2626,Z3754⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),Z2843,(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z334,Z4002,Z334,Z334⟩,Z1213,Z2268,Z3335⟩,⟨⟨Z599,Z4106,Z599,Z599⟩,Z1539,Z2414,Z3613⟩,⟨Z788,(R Z1841 u52 52),(R u101 Z2729 101),Z3784⟩,⟨Z1018,Z2048,Z2888,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1092,Z2135,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z441,(R Z4026 u26 26),Z441,Z441⟩,Z1326,Z2335,Z3433⟩,⟨⟨Z679,Z4129,Z679,Z679⟩,(R u31 (R u27 Z1571 27) 31),Z2466,Z3665⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z2773,Z3835⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,(R u7 Z1139 7),Z2181,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,Z1435,Z2361,Z3486⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1723,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3715⟩,⟨Z892,(R u101 Z1933 101),Z2811,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3988,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1194,Z2256,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4079,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1527,Z2382,Z3534⟩,⟨Z769,Z1791,Z2679,Z3759⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),Z2856,Z3910⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4007,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2274,Z3351⟩,⟨⟨(R Z623 u5 5),(R Z4111 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1543,Z2427,Z3617⟩,⟨Z796,Z1847,(R u113 (R u101 Z2745 101) 113),Z3791⟩,⟨Z1023,Z2053,Z2897,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1100 u30 30),(R Z2142 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z453,(R (R Z4031 u26 26) u60 60),Z453,Z453⟩,(R (R Z1337 u89 89) u122 122),Z2341,Z3439⟩,⟨⟨Z691,Z4133,Z691,Z691⟩,(R u31 Z1614 31),Z2479,Z3675⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2793,Z3854⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,(R u31 (R u7 Z1149 7) 31),(R (R Z2195 u44 44) u59 59),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,Z1439,Z2367,Z3510⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u50 Z1728 50),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3721⟩,⟨(R (R Z915 u66 66) u114 114),(R u101 Z1938 101),Z2824,Z3896⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,Z2260,Z3321⟩,⟨⟨Z585,Z4093,Z585,Z585⟩,Z1531,Z2388,Z3575⟩,⟨Z774,(R Z1817 u97 97),Z2690,Z3763⟩,⟨(R (R Z992 u28 28) u52 52),Z2025,Z2869,Z3918⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4012,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,(R u37 Z2287 37),Z3375⟩,⟨⟨Z635,Z4115,Z635,Z635⟩,Z1550,Z2435,Z3632⟩,⟨Z800,Z1865,Z2757,Z3806⟩,⟨(R Z1047 u5 5),Z2059,(R Z2907 u128 128),Z3936⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2245447 ok2245447)
