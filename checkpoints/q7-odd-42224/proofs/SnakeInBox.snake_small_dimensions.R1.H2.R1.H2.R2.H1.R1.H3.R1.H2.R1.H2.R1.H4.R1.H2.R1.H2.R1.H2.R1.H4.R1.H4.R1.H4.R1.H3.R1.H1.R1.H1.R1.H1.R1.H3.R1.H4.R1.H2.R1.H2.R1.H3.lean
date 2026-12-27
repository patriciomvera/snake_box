import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s1797673 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1107989974220161190) (lf 495453140528414790) (lf 136351925076026)) (node (lf 10537345173) (lf 46734412161093) (lf 16175194349) (lf 136354877866086)) (node (lf 14966579351) (lf 53331750395977) (lf 3211529) (lf 14966579351)) (node (lf 1417261) (lf 14832853147) (lf 1966087) (lf 1417261))) (node (node (lf 40133852274697) (lf 104466155454634) (lf 132506789404901) (lf 15033172035)) (node (lf 100615985504407) (lf 98531217785703672605851654) (lf 1728691) (lf 100615985504407)) (node (lf 88521223381137) (lf 14698602707) (lf 3309861) (lf 88521223381137)) (node (lf 11745452199) (lf 123709890928797) (lf 100066027552796) (lf 11745452199))) (node (node (lf 13758603405) (lf 69823350956087) (lf 7449960491) (lf 15033172047)) (node (lf 119307280507017) (lf 128107668906181) (lf 1933532) (lf 119307280507017)) (node (lf 1315106069726666786) (lf 990910679573102740) (lf 3260743) (lf 1315106069726666786)) (node (lf 106114751766673) (lf 9371954918371161129118) (lf 102266124582956) (lf 106114751766673))) (node (node (lf 9731940489) (lf 105015911309471) (lf 16175177933) (lf 123159664394326)) (node (lf 121506840682645) (lf 6241755205) (lf 2040033) (lf 121506840682645)) (node (lf 11879620745) (lf 136903762043081) (lf 3211631) (lf 11879620745)) (node (lf 303125) (lf 128658297356515) (lf 13893025846) (lf 303125)))) (node (node (node (lf 1220749) (lf 4362543159) (lf 131407143526599) (lf 12885549120)) (node (lf 1237015) (lf 11953940561512800755778) (lf 1007715) (lf 139654620758136)) (node (lf 53330676293663) (lf 132505178579145) (lf 3244303) (lf 53330676293663)) (node (lf 130303739125901) (lf 999920078253867162) (lf 94568200896536) (lf 130303739125901))) (node (node (lf 1187977) (lf 532539) (lf 16712016103) (lf 17046683715)) (node (lf 100066162573463) (lf 126457663258823) (lf 16712130743) (lf 100066162573463)) (node (lf 123705863938193) (lf 51132995510293) (lf 3326247) (lf 123705863938193)) (node (lf 16040583343) (lf 14832803997) (lf 109961632350236) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 69823216705591) (lf 15906726059) (lf 1966287)) (node (lf 972861642219094152) (lf 8560262138234951729288) (lf 69826438225983) (lf 972861642219094152)) (node (lf 15369347237) (lf 47834259308566) (lf 3244363) (lf 15369347237)) (node (lf 16174686353) (lf 53332622934096) (lf 11543371820) (lf 16174686353))) (node (node (lf 14027071633) (lf 4362592313) (lf 15906676909) (lf 136353804124246)) (node (lf 990879889489035404) (lf 15906480325) (lf 1843393) (lf 990879889489035404)) (node (lf 127554490237064) (lf 123709622493337) (lf 3342703) (lf 127554490237064)) (node (lf 34638307581975) (lf 486445941139456068) (lf 125356540198966) (lf 34638307581975)))) (node (node (node (lf 1613973) (lf 66524279136281) (lf 9076843046387410583718) (lf 123158187999296)) (node (lf 47830836387863) (lf 15369576645) (lf 811059) (lf 47830836387863)) (node (lf 53330676293661) (lf 8855446076609906966728) (lf 3211543) (lf 53330676293661)) (node (lf 1062944631225090188) (lf 53332555767885) (lf 10201096216) (lf 1062944631225090188))) (node (node (lf 10268844169) (lf 532509) (lf 15638241481) (lf 125357748158536)) (node (lf 252219172996694036) (lf 44535120437257) (lf 16577650871) (lf 252219172996694036)) (node (lf 8265006124671624741008) (lf 414377900465750036) (lf 3326257) (lf 8265006124671624741008)) (node (lf 11879702701) (lf 69825498701915) (lf 117658213859356) (lf 11879702701))) (node (node (lf 1695903) (lf 69823216672799) (lf 1941613) (lf 17047347326)) (node (lf 10404369013426501156891) (lf 1794253) (lf 69826371108926) (lf 10404369013426501156891)) (node (lf 56628540203047) (lf 8191327264458147414166) (lf 3178833) (lf 56628540203047)) (node (lf 417827) (lf 15101206689) (lf 123156845821996) (lf 417827))) (node (node (lf 3025491222364862709779) (lf 12953575585) (lf 69826438324327) (lf 16107962464)) (node (lf 10805829787) (lf 663631) (lf 3227907) (lf 10805829787)) (node (lf 10994520702001000833058) (lf 136904298930377) (lf 10200743943) (lf 10994520702001000833058)) (node (lf 279253966913847318) (lf 486445941139210276) (lf 105565599039546) (lf 279253966913847318)))) (node (node (node (lf 188423) (lf 66524816023577) (lf 66527500755045) (lf 136352327729216)) (node (lf 47832447049751) (lf 1026937276964864197) (lf 2023635) (lf 47832447049751)) (node (lf 87045020344130017658339344) (lf 6107603027) (lf 3195163) (lf 87045020344130017658339344)) (node (lf 7449468967) (lf 14832853205) (lf 16107372568) (lf 7449468967))) (node (node (lf 11611021453) (lf 35738356244535) (lf 9150666052579048063176) (lf 139651399532616)) (node (lf 84122774184073) (lf 468418346611163144) (lf 8523833451) (lf 84122774184073)) (node (lf 1351717) (lf 990910679573217476) (lf 3350935) (lf 1351717)) (node (lf 16174686383) (lf 105784551419033653416149022) (lf 16107405340) (lf 16174686383))) (node (node (lf 3288473609) (lf 106115691372719) (lf 132507057873069) (lf 126458065109076)) (node (lf 119857371906203) (lf 1925339) (lf 2089185) (lf 119857371906203)) (node (lf 126456052433063) (lf 9076798001593970114710) (lf 3342685) (lf 126456052433063)) (node (lf 3691405331) (lf 7181492323) (lf 136350985551916) (lf 3691405331))) (node (node (lf 5704425491) (lf 581699) (lf 132507192090855) (lf 16107995236)) (node (lf 10671579287) (lf 1712335) (lf 3293443) (lf 10671579287)) (node (lf 129205167055019) (lf 9150593986187708924056) (lf 12885426183) (lf 129205167055019)) (node (lf 135802505322663) (lf 1062975421309026468) (lf 123157785346106) (lf 135802505322663))))) (node (node (node (node (lf 1220745) (lf 1107989974220161174) (lf 495453140528414758) (lf 139650460008506)) (node (lf 117108525703317) (lf 55530505183301) (lf 16175194289) (lf 139653412798566)) (node (lf 14966841503) (lf 53331750395921) (lf 3326217) (lf 14966841503)) (node (lf 97318390292645) (lf 14967070931) (lf 16643981319) (lf 97318390292645))) (node (node (lf 1188963496839159814) (lf 104466155454618) (lf 128108608659657) (lf 15301640259)) (node (lf 118208171548823) (lf 98531217821735768159698950) (lf 135255098540210) (lf 118208171548823)) (node (lf 106113677893785) (lf 119861130461395) (lf 3211559) (lf 106113677893785)) (node (lf 12819226795) (lf 15101304989) (lf 102265050841116) (lf 12819226795))) (node (node (lf 112711552966797) (lf 69823350956079) (lf 4501501009324950700074) (lf 15301640271)) (node (lf 720660063086346376) (lf 128107668971721) (lf 2089087) (lf 720660063086346376)) (node (lf 1417381) (lf 1761367) (lf 3342663) (lf 1417381)) (node (lf 132503030833297) (lf 1843297) (lf 105564659515436) (lf 132503030833297))) (node (node (lf 10805715085) (lf 140200551866551) (lf 16175177901) (lf 125358687682646)) (node (lf 990879889489084564) (lf 7315628109) (lf 2040001) (lf 990879889489084564)) (node (lf 96768164659336) (lf 119311441666201) (lf 3244399) (lf 96768164659336)) (node (lf 30789681315860) (lf 1876069) (lf 116560447045686) (lf 30789681315860)))) (node (node (node (lf 1351821) (lf 3825655833) (lf 9076870068535266394310) (lf 13893107776)) (node (lf 30238247673875) (lf 13758963909) (lf 1007699) (lf 30238247673875)) (node (lf 35736342732825) (lf 132505178579089) (lf 3260687) (lf 35736342732825)) (node (lf 792728653582860428) (lf 1810525) (lf 100065759117336) (lf 792728653582860428))) (node (node (lf 1253513) (lf 483373) (lf 15638257865) (lf 116561655005256)) (node (lf 117658348617879) (lf 126458200178887) (lf 17114783927) (lf 117658348617879)) (node (lf 106113677861009) (lf 50583239802948) (lf 3244331) (lf 106113677861009)) (node (lf 8781505959783715651750) (lf 14832738461) (lf 10469629980) (lf 8781505959783715651750))) (node (node (lf 1302673) (lf 69823216705583) (lf 16040943787) (lf 16643981391)) (node (lf 972865490711134344) (lf 8560262142083443769480) (lf 69827176546398) (lf 972865490711134344)) (node (lf 1368103) (lf 51682885550102) (lf 3260747) (lf 1368103)) (node (lf 1466419) (lf 53332622934048) (lf 13892943916) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 4362592289) (lf 15906480301) (lf 139652339056726)) (node (lf 2214846491) (lf 15906611405) (lf 1144050660901912768) (lf 2214846491)) (node (lf 127555161342088) (lf 136903762026697) (lf 3252619) (lf 127555161342088)) (node (lf 279253966913945638) (lf 486445941139456036) (lf 16107618358) (lf 279253966913945638)))) (node (node (node (lf 1613989) (lf 4362543129) (lf 9076870068535266164902) (lf 125357211287616)) (node (lf 47832447000599) (lf 125908377247941) (lf 679987) (lf 47832447000599)) (node (lf 53328528744465) (lf 8855446076609906966672) (lf 3227927) (lf 53328528744465)) (node (lf 1062946280693858444) (lf 53332555767837) (lf 116558433779736) (lf 1062946280693858444))) (node (node (lf 110511187435657) (lf 368669) (lf 16712081641) (lf 126457259802696)) (node (lf 252215324504653832) (lf 468418346611163204) (lf 2039929) (lf 252215324504653832)) (node (lf 2617548835) (lf 50583239688212) (lf 3244349) (lf 2617548835)) (node (lf 106114751783085) (lf 69825498701911) (lf 123155772080156) (lf 106114751783085))) (node (node (lf 113261375897744) (lf 106115691405495) (lf 59930565189677) (lf 117661971955796)) (node (lf 102815008792731) (lf 1925325) (lf 17114718399) (lf 102815008792731)) (node (lf 10847144907794593103878) (lf 9076798002144061571222) (lf 3342673) (lf 10847144907794593103878)) (node (lf 417811) (lf 6913040483) (lf 125355869110316) (lf 417811))) (node (node (lf 1220629) (lf 12953460897) (lf 69826438324271) (lf 136354475212896)) (node (lf 10805829783) (lf 647239) (lf 3252619) (lf 10805829783)) (node (lf 10994736874783114616866) (lf 136903761928345) (lf 10469212167) (lf 10994736874783114616866)) (node (lf 105015642841255) (lf 1062977070778040516) (lf 109963645616186) (lf 105015642841255)))) (node (node (node (lf 319495) (lf 1531963) (lf 57731273498697) (lf 139650862661696)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 2023603) (lf 84022336846697872777953286)) (node (lf 88521357631641) (lf 5704933395) (lf 3244315) (lf 88521357631641)) (node (lf 11879702699) (lf 121510733455517) (lf 136349643374616) (lf 11879702699))) (node (node (lf 95118293082253) (lf 69823350956091) (lf 1925227) (lf 14227767375)) (node (lf 119307280507029) (lf 468418346611146760) (lf 8523833435) (lf 119307280507029)) (node (lf 3020202019) (lf 990910679573217428) (lf 3195205) (lf 3020202019)) (node (lf 12953460909) (lf 123710025195735) (lf 136349911810076) (lf 12953460909))) (node (node (lf 5435957257) (lf 106115691372703) (lf 15906726117) (lf 16107864148)) (node (lf 1286173) (lf 128657491869900) (lf 2089153) (lf 1286173)) (node (lf 11879637157) (lf 119311441764553) (lf 3211615) (lf 11879637157)) (node (lf 3959840787) (lf 15504023779) (lf 139649520484396) (lf 3959840787))) (node (node (lf 1946361877) (lf 680003) (lf 9372026984762366017742) (lf 136354743648356)) (node (lf 12819095707) (lf 1695943) (lf 3326211) (lf 12819095707)) (node (lf 128654538801323) (lf 1794139) (lf 14227767303) (lf 128654538801323)) (node (lf 135802505322647) (lf 1062977070777794724) (lf 125356808634426) (lf 135802505322647))))) (node (node (node (node (lf 1351817) (lf 1107986125593821334) (lf 468430992672604198) (lf 12885450816)) (node (lf 14295441557) (lf 55531042054213) (lf 16175145137) (lf 16644964472)) (node (lf 1318945) (lf 53331750363153) (lf 3162383) (lf 1318945)) (node (lf 130304007577771) (lf 14967070875) (lf 17046683655) (lf 130304007577771))) (node (node (lf 1188989885118226438) (lf 104466155389082) (lf 15638257893) (lf 1966147)) (node (lf 118209782161559) (lf 127008023060679) (lf 16712130791) (lf 118209782161559)) (node (lf 123705863938201) (lf 1744981) (lf 3227943) (lf 123705863938201)) (node (lf 16040452267) (lf 14832804045) (lf 105563585773596) (lf 16040452267))) (node (node (lf 253969) (lf 69823350956063) (lf 16040960235) (lf 15302516836)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 69827243663455) (lf 7969714099905612644488)) (node (lf 15369347237) (lf 51682885648454) (lf 3162443) (lf 15369347237)) (node (lf 12953460881) (lf 53332690051153) (lf 11543273516) (lf 12953460881))) (node (node (lf 10805715081) (lf 9371810785588751483038) (lf 132507057627309) (lf 126458199326806)) (node (lf 990879889489084556) (lf 14832771277) (lf 1974497) (lf 990879889489084556)) (node (lf 127555161342116) (lf 136903762043033) (lf 3285391) (lf 127555161342116)) (node (lf 1499191) (lf 55531981545509) (lf 117659958689846) (lf 1499191)))) (node (node (node (lf 1613965) (lf 8120639543) (lf 9076870068535266394278) (lf 116561118134336)) (node (lf 47830433718291) (lf 125908377215173) (lf 1007667) (lf 47830433718291)) (node (lf 53328528777241) (lf 132505178546321) (lf 3293455) (lf 53328528777241)) (node (lf 1062946280693907620) (lf 53332555817045) (lf 102264782405656) (lf 1062946280693907620))) (node (node (lf 13490135177) (lf 483357) (lf 16175145189) (lf 117661166649416)) (node (lf 117659959279767) (lf 1646665) (lf 16577781975) (lf 117659959279767)) (node (lf 123708011454617) (lf 50583239802900) (lf 3309867) (lf 123708011454617)) (node (lf 1450033) (lf 1826911) (lf 13892812828) (lf 1450033))) (node (node (lf 1433745) (lf 69823216705567) (lf 15772442795) (lf 16644694136)) (node (lf 972865490711117960) (lf 12175328519692063703106) (lf 69827176546366) (lf 972865490711117960)) (node (lf 30239724199971) (lf 122610110881991) (lf 3293515) (lf 30239724199971)) (node (lf 450611) (lf 53332622835744) (lf 116559775957036) (lf 450611))) (node (node (lf 1543675923) (lf 292768064398032928) (lf 8855504637150434525356) (lf 125359358771296)) (node (lf 2214846487) (lf 15906480269) (lf 3187075) (lf 2214846487)) (node (lf 127555161325704) (lf 119311307448473) (lf 3187075) (lf 127555161325704)) (node (lf 279253966913945622) (lf 468429893160960036) (lf 136351656640566) (lf 279253966913945622)))) (node (node (node (lf 882795696851353736) (lf 8120705081) (lf 9076870067985174806694) (lf 126456722931776)) (node (lf 30238650327059) (lf 14295867589) (lf 67076786634802) (lf 30238650327059)) (node (lf 53330676293657) (lf 1728595) (lf 3277079) (lf 53330676293657)) (node (lf 1433647) (lf 12839366271999406604316) (lf 123155503644696) (lf 1433647))) (node (node (lf 13490135177) (lf 1423172670513840156) (lf 16175145161) (lf 16107765832)) (node (lf 252219172996694024) (lf 360328107062231048) (lf 16712016089) (lf 252219172996694024)) (node (lf 2886000675) (lf 121510599237843) (lf 3309885) (lf 2886000675)) (node (lf 132503030849709) (lf 53332690001951) (lf 125354795368476) (lf 132503030849709))) (node (node (lf 1187857) (lf 106115691405487) (lf 59930162339885) (lf 123159530176596)) (node (lf 120409073885339) (lf 1794255) (lf 2089209) (lf 120409073885339)) (node (lf 12282355879) (lf 9076770979996205891734) (lf 3244381) (lf 12282355879)) (node (lf 3959873587) (lf 7181475939) (lf 126455380754476) (lf 3959873587))) (node (node (lf 1677893651) (lf 106115624206496) (lf 69826438291503) (lf 139653010145376)) (node (lf 12819112095) (lf 778319) (lf 3260675) (lf 12819112095)) (node (lf 102816082665643) (lf 9150593986187843240136) (lf 11543085063) (lf 102816082665643)) (node (lf 100617327796375) (lf 1062977070778040484) (lf 116560715481146) (lf 100617327796375)))) (node (node (node (lf 581639) (lf 8254873627) (lf 66527500755017) (lf 14227767363)) (node (lf 84023517438318590189256710) (lf 56630687899719) (lf 1859795) (lf 84023517438318590189256710)) (node (lf 106113677910173) (lf 14430150867) (lf 3326235) (lf 106113677910173)) (node (lf 12819243183) (lf 14832853149) (lf 139648178307096) (lf 12819243183))) (node (node (lf 112710479126669) (lf 35738356211759) (lf 7449976939) (lf 14228774996)) (node (lf 88520954929289) (lf 128107668906183) (lf 8523833403) (lf 88520954929289)) (node (lf 6778298403) (lf 972894631594852500) (lf 3211591) (lf 6778298403)) (node (lf 11879686289) (lf 140202699612375) (lf 139648446742556) (lf 11879686289))) (node (node (lf 5436088337) (lf 140200686117047) (lf 15906726061) (lf 136353669906516)) (node (lf 6241394717) (lf 5436448837) (lf 17114734785) (lf 6241394717)) (node (lf 11208532105) (lf 136903762043093) (lf 3244383) (lf 11208532105)) (node (lf 12550856883) (lf 15772459235) (lf 102266795671606) (lf 12550856883))) (node (node (lf 5704458261) (lf 811075) (lf 9372026984762365821102) (lf 139653278580836)) (node (lf 14966579355) (lf 1827023) (lf 3350935) (lf 14966579355)) (node (lf 128655344107691) (lf 6376104027) (lf 15033171975) (lf 128655344107691)) (node (lf 135801968320663) (lf 1892455) (lf 126456320278586) (lf 135801968320663))))) (node (node (node (node (lf 1613961) (lf 1107989974220062870) (lf 495453140528185382) (lf 109964048269376)) (node (lf 14295474325) (lf 55531042086981) (lf 8892402629997261095088) (lf 17047617662)) (node (lf 35736342749209) (lf 12396576851988690042896) (lf 3211535) (lf 35736342749209)) (node (lf 130303739125925) (lf 14698569883) (lf 85772107743256) (lf 130303739125925))) (node (node (lf 10268844169) (lf 102816283967642) (lf 16175145191) (lf 16643981379)) (node (lf 118209782210711) (lf 117661570236615) (lf 16712130775) (lf 118209782210711)) (node (lf 106113677893777) (lf 46734814781461) (lf 3309863) (lf 106113677893777)) (node (lf 12819226791) (lf 121510330736797) (lf 10469531676) (lf 12819226791))) (node (node (lf 385055) (lf 34638576148511) (lf 15906726115) (lf 1966159)) (node (lf 972865490711134356) (lf 8560226109437932765320) (lf 69827243532351) (lf 972865490711134356)) (node (lf 1876133) (lf 51682885648406) (lf 3195211) (lf 1876133)) (node (lf 16174817457) (lf 53332690051105) (lf 109962706092076) (lf 16174817457))) (node (node (lf 11879587985) (lf 1581121) (lf 15906676941) (lf 16107880534)) (node (lf 990878240020267148) (lf 15906513101) (lf 1974465) (lf 990878240020267148)) (node (lf 1044931881714614408) (lf 123709622493385) (lf 3309935) (lf 1044931881714614408)) (node (lf 34638307680279) (lf 59930162274341) (lf 123157516910646) (lf 34638307680279)))) (node (node (node (lf 1351829) (lf 66524816023607) (lf 8781695141208057757862) (lf 117660629778496)) (node (lf 30238650343447) (lf 14295834821) (lf 811091) (lf 30238650343447)) (node (lf 53328528777233) (lf 132506252353681) (lf 3326223) (lf 53328528777233)) (node (lf 1062946280693907596) (lf 53332555816989) (lf 105563317338136) (lf 1062946280693907596))) (node (node (lf 1646729) (lf 532525) (lf 16712016101) (lf 123158724870216)) (node (lf 1253401) (lf 44535120453701) (lf 16577781943) (lf 1253401)) (node (lf 8265006124671624773776) (lf 46734747664404) (lf 3178801) (lf 8265006124671624773776)) (node (lf 1369121227842879504) (lf 53332690034775) (lf 116558702215196) (lf 1369121227842879504))) (node (node (lf 1433759) (lf 69823216672815) (lf 1071986469458690218) (lf 17046683727)) (node (lf 10404368998033204142098) (lf 1695949) (lf 69827176415294) (lf 10404368998033204142098)) (node (lf 56628540137507) (lf 9076798002144061571270) (lf 3342667) (lf 56628540137507)) (node (lf 483379) (lf 53332488618016) (lf 117659287601196) (lf 483379))) (node (node (lf 1812127763) (lf 12953575601) (lf 1957999) (lf 126458870415456)) (node (lf 6375596055) (lf 8707854109071898083468) (lf 3195139) (lf 6375596055)) (node (lf 1400875) (lf 136903762026649) (lf 3219847) (lf 1400875)) (node (lf 252231819058266134) (lf 486444291670442020) (lf 139650191573046) (lf 252231819058266134)))) (node (node (node (lf 73735) (lf 8120639513) (lf 1908841) (lf 16107700288)) (node (lf 47832446984211) (lf 15369674949) (lf 2023651) (lf 47832446984211)) (node (lf 53330676293649) (lf 5839167571) (lf 3326231) (lf 53330676293649)) (node (lf 3288719399) (lf 12839352759550854397980) (lf 126454038577176) (lf 3288719399))) (node (node (lf 10537279629) (lf 1564735) (lf 16712016073) (lf 136352864600136)) (node (lf 252219172996677640) (lf 468414498119122952) (lf 136905708339416) (lf 252219172996677640)) (node (lf 6644097059) (lf 121510599237829) (lf 3326269) (lf 6644097059)) (node (lf 12953460911) (lf 69825498701855) (lf 126454307012636) (lf 12953460911))) (node (node (lf 2214731785) (lf 106115691405471) (lf 16175177963) (lf 125358553464916)) (node (lf 120409073901723) (lf 1925327) (lf 2089201) (lf 120409073901723)) (node (lf 15503646887) (lf 9076798002144061472918) (lf 3277149) (lf 15503646887)) (node (lf 3691405347) (lf 6778806307) (lf 16107536428) (lf 3691405347))) (node (node (lf 46730922074131) (lf 565315) (lf 13503516619794991923246) (lf 126459138850916)) (node (lf 14966595743) (lf 909391) (lf 3285391) (lf 14966595743)) (node (lf 129205167038635) (lf 9150593986187843141784) (lf 12214255623) (lf 129205167038635)) (node (lf 105015642742935) (lf 1044961022799544484) (lf 117660227125306) (lf 105015642742935)))) (node (node (node (lf 1122313) (lf 4501284809600976371738) (lf 66527500738633) (lf 14362001475)) (node (lf 84023517546408279781031942) (lf 98530627489893313900199942) (lf 1859763) (lf 84023517546408279781031942)) (node (lf 106113677910169) (lf 14698586323) (lf 3178785) (lf 106113677910169)) (node (lf 16040468655) (lf 15101305045) (lf 94568469331996) (lf 16040468655))) (node (node (lf 11611119757) (lf 35738356211743) (lf 7449960547) (lf 14362001487)) (node (lf 119307817394327) (lf 128106595147913) (lf 1941725) (lf 119307817394327)) (node (lf 6778363941) (lf 990909030104334484) (lf 3227975) (lf 6778363941)) (node (lf 16174686381) (lf 122610245099679) (lf 100067101294636) (lf 16174686381))) (node (node (lf 5436219409) (lf 105015911309487) (lf 16175177957) (lf 139652204838996)) (node (lf 121506840682651) (lf 6241787981) (lf 2040049) (lf 121506840682651)) (node (lf 11879637129) (lf 119311441764505) (lf 3318163) (lf 11879637129)) (node (lf 417829) (lf 15772475619) (lf 105565330604086) (lf 417829))) (node (node (lf 5704491029) (lf 1613893) (lf 9372026984762097385646) (lf 16108011622)) (node (lf 12819095703) (lf 1958095) (lf 3178761) (lf 12819095703)) (node (lf 128655344124075) (lf 6376087579) (lf 15301640199) (lf 128655344124075)) (node (lf 855784546461073558) (lf 61029808136231) (lf 16107651130) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p1797673 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5c05947b58486091427c47b3897a08ec376410b822a042c2d945e18bc20b6a3d8c4bd0dd91ebe27d87ad871a0e442a747a7860a0c043d347ab89f21ea629d82a08f4f0ec41db86a880e30c6c04580708f4b172c2eb87a388c20b6a3d0c31b06591e7e024856708ed1e76000852d02e51ade03780cf0d6e0272287c2f30a1e0a8a3cdc2530e9f06ec13a472380660c34035471781aa1c6a386c1d103a613ca37ec0d70e350bae17582e9067d1b3e014806a8d9b126c111456f89420cfa2b6c1cd03d915ae0e681ea881f103c24b84128abf18f42af45658c16157e0bb82da85f70bec367454d85f61c3229fc1a90e2d14e617d86cc85570bec15542a785f60a9a154c2fb05510a8e17982a285430bcc150429f85e60a7a151c27905450a8613c82a0853f09e414f45378a7214da298c5390a6114a629c85288a3b14e428e45178a72145a281c5390a050b362af82cc8093157c02440018abe000227ac56509e914962b585248a2715ac289453b8ad614fa286c56f0df913be2b784ee8a1315bc29d45058ada1412166c54d0599012628680488a0b141402444f98a120122000c4f9000113d627a80008e2f134c222848108f91c0600c874e8a8f077438041a385ee151a028c05103451a7600b869c8e1712b4385454586da1512389c45d0e451c1620c87128df7077437d43d183ba1ba2034c06907a11b6e0ea870488ff10b436d409b8032026a0a9c01b02a50c1e1788306851309dc144447785ee11da1dcc2f50771009600b80248047005c01142a3803a0a8a150c01d05410a7e00e829e813f006404f409d8032027217ec2fd0e2d0c4e17c831286230be41884159834205621e0c2fd078111ee17f847a88fb0bfc23e444b85fe11fa0d2c1a5089503f617e80fc8f3317f420e85f28ea70a943a947978a2a142e28580488e1f000438785108f2b0f6c1fa44ef89de0002361c02902c5158603386c2836b070c0da805289e3033c00084f10a35151e16684770a8e15bc2b047938056032a053c4b1014e080a3c8c1dd02ee08823c7c13903191e3603e874a8f1700ac06147898062030a193c3270655147e1e482af0689046602481190a0a15b428f4357828a0fea1a8c35109320d5a3c3c4ad054a0d5a285c5650a151e1609c845103250e061c082228f0717e430183b30bed1e060a1816c832300fc0a18190864f123c19383ec8eff0bfc17d84128dbf080c10080a10dbd1df60aa82008ef7096c12c80528d77071435d4779814a032a3bbc03100d51dd603f873a8ee707741114771862e0d22225c44b02f51dbe0a383f48edb00ec09080e88ed700d40b5476986aa0d5c19083c08ecf0ea419f8341063a0dda2a7c54f05991d961c5876388a213023b0c36b096d1d7e1b587488ebb08bc2ed46f386b61bca1d0c3a906750d9e1d0836706811d6e18282b88d83081410181a70d811d6610b807d016d1d5e142832e8eab0dcc21b8753806a0b223a8c48b06591d3e047808b0d311d360e681e28e6b0a1439a474b83c6124c196436186c21d2621b84b68e8f024c0f641b3838206cc02947458426186a283c50700911d0e1e984008e8304fc363473f88d6010a39ec15704011cee18b832c8e7310841fa45498a920b3239bc31706551cd61e983e88e670454058473180fe1cb2397c2850d711cb61c9872b850a0cca394c2290c051c9e03e832e8e4b0294101454b817a058a27bc2cd09ee152a021c04303251c8e0bb81908e43051c0b4800707ed108e1ed84ad054a108c208471f884a059238ec019003607ba38ac3990e291c6e0ee825304451c661c080d88e2f03dc03380528e2b0c7c19f41b98372014a2a2c02d051e0b22276c4ed0a8a0b32389c3d307d51c460f681eb012e05440a786988e1f15bc277470d855610ac153470b854a1b4424e841080b3016402b826c870b10f421f83e881fb03f41c283c08e130c5c1a34707891a133a1e8c0f307a11c1612481ec8e0706c40b147018df61bbc02946fb82ea1bea37fc2a506b11bf62a382cc8df7097c11046f98856185237bc23704451bd604186f387520c7419d46f183ba1bbe06982610445095e12a82568ddb0ecc26741a381e2088c11380f503451bae13182028dd3055412f81fe8dcf127419d46e5845e08a42e046e384a6080a370c4370db91b7e0aa80528dbb12a425b46db837e05140b641a38346014a1f9c3db07e51b6623483f48daf117c1fa46d5837e05b2369c15702d115062b285408da30a9425683548d9f12dc366c4a5094e0aaa365c49707e90f461e8812e8d93073410681e28d8f0f4c20c83ec84af095c02946bf82aa1afc12c86c58936081a361c19d0d8303d402946bf84b207fa35ec1b702aa05aa35dc1b700a51ae618b832e8d6f144428cc56f0a311ad635a81bb037e185a35ac5c3038e175a359c39306651ac61b9836d0cb91abe31e80528d5b0dcc1b186688d57092426746a980920b34283856f0a8d1a9e1b784b68d4b0c741aa46a3872604441e546a18752130234fc31d069d1a7602480250a0a15b427f469b8076064a287c54309fb012427e850e8d33000402484ef0ade141a279c00109e313cc2784697850e1a5600082cd09e215ac2a444fb800213f427d4693809206bc282856d0a5d1a46213815702d51a3e04c83b5047e1a361a3849303d90ebe1c783af07951a2e33c84190cfd) (q (ReplayFast.packedGroup 6 0x137c33f445987be1162458c271040522be1908388915b077430048ab846216c2454c2310b6d229e26f85b8914b178c1d485a0914719741d485ba85bf0f2c16f83cc8b5b0ea41cc83a50b5922862ec868508c6130244ec089112b077410248918852109c275472583ba0882324c4b103ba1c92305c07f0659172e091874e8a5f0a741a24485807e039a17fc00d067d03e610080f903fd0be6091827485af00fc04080e885ab02241a542cf859e225432482f905fe121c27381bf1122182a167c2cf05aa0b5c44e8649046216b42e58895090a226a276c4ed0a5e06ba44fc11709f9227632484e70c15226e0a18880910f07544434899850a0fc244ac2d50fde172e32485cb09ce225244bc209039a09040f54895845e182a449c39d0711224611785ca907306a4225476190721d84153488f81fe21dc029488d836a11940c7447d892207aa0cfc19f08f9222e321807909dd1d1e0e68746867b0a3c043833c91130d941b982a6910f09240f5407780ee1e8212ac2550449200618a832c88032004200488581aa0392441c1c704e9220601f819290cb05d40c5483f81aa088a405c4490441049e093803701d111e606a80e688b305dc22c8479089d0e2606a83888f8f1f443e3480784f6202a400c279100d1f0e13d87c280e301dc0384331866220023e3c2f50f8d202e247880a8843109c210428384ee0a0a3d3c2f50f4d082e105856c811b0064046402f828e00ba403c2f5100d1f0e00c87c283b3119441f407183b201c2361c1bd0d851cd620d873490c310c4432473987b61ce2209c4a50825143e00e850e8f4b1fbc3d2405180960142269c4a909a50fce22f83f28fdf11743f747ed88b61fb23f5c7dd0fd51f2e2e582da8c9b193416d47998f32180641186008ca300fc07443838ca20b6a177c22f0f950b2e1e9841b050a0fb2034c035019a0b2c03480c8830f024c407418389be1a1a06fc3d308360faa01cc039002600140c18187044601ac17780df01b1040e0818383078100be2188291005e21841fd487f88d2064a3abc07d0ead21f612981dd04011b0e0a186c290f708b42dd40f9896203e2403c3b30762201a406c425101921e63bd80a700a521de0ee815504be080243ac38b098120e625388388907055c207848302c921ce1828117079d21c618283cc85070a0c34a486f87661bb4245834481ff081407f82008f0302243b84029837a00a43c0486d861a0b1a017c02f05220b1a435c86704262152434c24308ea1332433c4df0b3121960178863828e05b2430c2e70625217e26a868690bb11bc207485b89be196a42cc4d50bb5215e044870890ab138c429c4df0c2d21463f48507109f0edc267484d8426185a412c20b0bd51dfe01a816c866309ec13b833089a712ac2588689076619a207cc0f901550af620682bd082910260ab84290812134c3bf848302d5134e24f83df0402134c23e477f82ae10a43bf84130822127c102820101fe06a401480528b5b16b416d46c5894a20920ffc6c503fd212e12084ce90930c5424587f307110e3e1c783b107951fee1ea87fa840f07140db877b00a60284103484789ca17fa422c0cd01e60322210c15702d6033406480f303710fce21083f290870eac23084c0823b049c08e484188f20f7c206483f837e010a41ec5f109ce17fa08ec11d00a5015e02d8057079920ee3fe834490730d7425b483782d600140b24835853a0d2a419c4a706c120c608280c2905f1c3424a40038006003c0b4417f831611240bf44138852104a416c06d013520ae21784b69053022408280ca904f08bc2e0476986a20d543b484a10206029a412c429096d208e26f85fe903b12e440e4821862e0d1240fc70703d50ce618e8338903b12ec354481b803e06b40b1481987be128a40bc085067a001c064481587320cea409c0930e8e124c1a348118462168a29ac5350469203e08680b0901b0f6c20846d7885a1b5a34fc4a706ba1a7a405c31706361014277853d053d07260d0817a837307240dc4809839a09040f646e383ba1b8a403c29f100b14ec2a4469986720246008833a811b0244046869883af075c0ec84ee87ef0a341fb849d0679200e1d984ca90030ccc3de82810d511ffe03e832c8383070434d40ef86360cba076c0ed01de0f2a0edc1db06361252123c1d5011e091a3fec48f08091fee2a483d709e51fe612484cc8fef092410f447388e61332178c2f105ea0f22321c27b04ee0caa2bbc71d0aed15fe32186230afe1aa237fc4ad0dfd1fd601f8014848f091c0f647f3875a133a31ec63d05b519163f686448fe31edc23086168fdf118c23587a28fdb117c23387a38c920b6a322c6790c8a1e8a3eec4630fb91fae2eb845f0ba51fa6128824f0a0d1f1e3e3832d0faf1f643eb47e7871a0f2a3f2c019002e02d23f0c7e10fc71a1c27286748fc3136426b86708fbf0b7c16e83328fbb11a433c4535800214d23edc2f105ea0f323ecc32d05c20cba3ebc4f70aae0e523eac4ef0a451f4e27484e70ce11f4613d8277065d1f3e32084e50c8d1f3626d84e70d0d1f2e2ed867d0f9311a4260455b89de156c1dc4107820e03bc05847c786320df419647c58766027a3e1c31706361c3e387809e8f7712f41db87ba8f8308ec26747bf811202c23dec319071a0cb23ddc24d099d1ee622d84c08f6f182c16d40b38032) (ReplayFast.packedGroup 6 0xc0f280af033a22ac454811104d613b645583b307961dd41ecc38b0e41044618b83b307b2042408b81110b4e15cc2d58347099e134423a873887b30ecc1e583cd0726101c10a820580be09b20cec063006a0d8c0ce8237047608142fb8783062e08bc2e0872107160cb41e580731061081637888d9074d06760318035033a235a0fcc22f0b9d06760d38063006a0d8c090811b074e07e41ec820503390f661e88052834f018c01a8325034e1ab41d988f30b7622b41ec41a786c6000c0d381dd09da08c42d144ed806a235c0ee803506c6048408d83a704c208dc102c435040a0ecc33343a7874e07fa130c1dd03e60676132819d02d5081621a84cf097a17fa0d3c363055600d41018205034e0f6445588a9076613b406180730d46168c13080530d7216e413f843510d913b610182370766041436083cb00aa0e4c203c3b30b4e16ac10a84cf09a209b416f822f097212ec23a84ec87b323d446b4063864a0dd405284b1000623f40318073080e07741ec823b1021101e192800311fa018c0398375014a12c4101823707b30aa41ec82af065a0cbc1c58393050a117c2da42af862a122c3f9835880c7000c47e806303ba231a031c00311fa24041928375014a12c410182050296000c15488fd0056030c08286c10ac2015403188a9055e0f6611885a8855f1074157838b0726117c2da822f050a1b1c39a87850b3d0abe1e583cf075a0ec41db830106b20c54195827f055e0a1400a8405080e051c1ec84750afd23f6040832506ea0aa447e49078bfa1f0625e87c091fb0294258878b094207741ac86e501fa00ac01f80c301ce046c47e478b814a12c447a878a920b0a7441049038b760dbc2d749018462229c2dd48ff8cd20dbc329411980ba046213cc27904f6187c1d9834491fb0e741e0445f8982117c27548d18b6e0a742d4489d803200741a54775846208bc2cf4739903a142c3ec8515105906d623481b503251b4e1ce80e2836b06d4275469187661c220cfc3930ee9026e30783b302ae12bc1ef848b097a0d1c44e85f08007026c308861b0006183c0cf85f1097a0f7a0cfc19f02ae12cc3484003814a000c213861681370b3c0cf809b096608a411787390bf223442e883750a8e10ac014409b81360b3e0ab84af046208bc462859f03ba1b0c16743df8766055c25786ed099608dc2378201093e103204dc157045208bc04d86030bb61b0c2a3409b91a208bc0cf84b301360f7c3694691895e077444a80ff01821a4427546d386ea173401a842b0da5026e25983fd03ca02bc1928375055a00d4215809b0da7050c36948d182ae12bc05288e3112a1b940a18081005623440b14871821e21c247dc3a901c6130406a87f08e7312bc114822f0bf217440ee873890430ecc41047ab85e61eaa47cc1dd044603543c8854d05b5206623584c08a2f09e4437861e887f0ecc376886f0e6e0f2425c84bb05420b74402409b845e173c2e285c907660c5c3848345054214f42a1853b0a2e20641e582df071a143425c88030dda10fc122849503a6026a40cc317021209ac41686ed0f7a1f6425c85488b4716c43d985a28e731c84395c399074a0cd440c47218982104623184ea80830eac02080e8864f0a14193872a881304241e543f387e6117c0098738833f102430c819f06be0f7e1b682a709d6055c25784270822127c10280ff01821a420cfc4090d1219cc0cf85bb07be1ab41d988f287bf1024339865d02ae12bc31b8375014a081439087310cf5067e204819f014a000c2138684833f102432e867302ae0dd401a842b02d6067c34880a10236235a0cfc4090cd20c5c34483b302ae12bc0cf829b0689067e208840f07be067a204c157095e2224214840891ef198c2da83b30d4523d605f82c686470774257854701021db41ce83ab0646206640c82da91e71a8c32e48f181d200541d58298858f04843604005800a004c16348ef845217f2476c13d09dd205e052835f102d1c8624f81570e4123ae11485f691d311ac0c948e78102009c09080c491cb055c10348e382ae07fa470c12b023e014a46fc28b0c991fd601580810fe91b660a286d891bb031c06680a30062014a46dc12100a5236609088d78102030a348c1b90d2100de0a3803700290136026812e91ab009c06640338066234e09080cc800700ac0ab81ff106e000c468c56101851c8621287208f2700ac3c980c90ac2003c0b148cf814a1da436e88cd885210dc15448cb8452208a204c411081e127c10081a9081121760a5829b10b9232630d8231045e08a42de85db0c06020c1d4876d0a8d1536235841587561302206c4150a9a1032462c8c5118f08c411485a28bc30e741d585e0918b17c411685a491870e741d5864c9183116c1fc483782ae20da45fc10d0b4922f633c841f0c690e9e0aa8052852b0e9c14a46eb83ba1baa1a0c28f06811fc630b84570fe122ee32a87570cd922e60a5823703fd223e1d287b6859f0b3c447488d859e223235dc2cf0d75081e167820690f30b3c43c4769859e1da2210c2cf08410476167811c83730b3c0dc42db859e0b6a0d9c2cf03651dee167877a8ac30b3c2b046df859e1b7a0dac2cf03691b0616786c08a8f0b3c2a34257859e095a029c2cf00a50a560438295068122de1d485ad02ee167a399c07d04261cca45ac2290c0122b611488ac9167))) (q (ReplayFast.packedGroup 6 0x101c39c476988360a741d982d48e8319943a085ce8e731ce447583b30f66241c2f987990d511ce60ee88770dde014c018872382420204066402f800600bc3918739055616d4148c03508620a44164473980060bf42dac2310b69192618e881685fb00d405280cb05fa192402642fd806a0294065820303fe12840aa835305fa2182324c035014a032c324856110c11c8e00182a9080e168e45588c703ba168a356c2310b75168e1d987390112080c11b86ad10dd15fe118857e805f000c2d18035005e18c411485fb03ba21dc37780530066048404180cb0cae15ce0448572805f00d43188081055621140174631810200b22d1c0030552101c2d186630cf619dc31886df87661ac620e86a9853a0b522d1c5a309d611fe015847e8b47000c27582a9080e168c475862b8f66209a305c42d09d5168e21681dd10ee1bbc02981b90062218a2bfc5af11a2208216ac2d50c1510462548407814a1da21d7c399111d0c3620886a0840b0c5c28f87368207040c11140278a8e009c469411185be0ebc354402d896202943b480c9005a0aa2031c1dd0192031c374806500a5009e0138546806f08141e6402987621f9a001c0030052186c34180370cd6018c30d82310b7a02041b98639053a0dbc32f8781005612a408881f588661a1a031c0290c36000c01b866b00c607d434486830cbe0db431c829d083a022405080c10692123c202814b080e0c340b1440782861d720fac1f5074f08c42de41f58cbe101c39440638052186c001803705560c9411883750b7a020401a861b00c602840fa81fd074d15460de8052874f0e9c0b5830d83721a1a0fac61b006a018c1d38687000b028401a81b902d605b40fb81f5000a0c3436f43a7886a1a1a031c0c3055e0f443944037846216f404080a5006d00a603186110afe00a403180030cde18442a883a700cd15461b2866106e618bc14e836f0f0219521d3c0290952018c015811106b310cc338406380520dbc1b2806306b2183c3068081033e16921acc4b301022402132c4330cb6090e1d986a30b71018e031808900520dbc1b280030486169c32c424380c60224014836f06e6090c1d98265058f20d431542658766215a130c22f0bad090e1b284df0ccd018e014806310a9044606185a3058e046c13083a6809b03d4026826480c700dc0318028817723dc32b40638966240201bc2430dca00ac0d381b1028605540b1402980c6184408880a5017602fc060835900ce184419880290c2100be1488037005e06e44304029845e17442a3803b037a01ac161802886b318441ba8229046217e42a885b2822304441ac857f8102019a265c22f0ba10d661ac8035018608a42fc83d100ce0abe2d182ae86b30dd40338407066308a42fc4111845217e40ee811100cf08c42d940638006018c03383ad0766183c25880a506be0d8c30682a906b2128418a81110afd019e03180030c2a019c04480a50c1e0cc4306836d106a181a198c7090c1d019e03186190006185419885a500ce183c265860d06da181c20e829d0c170d14245848f099e22e420244cb833e183a033c35f00ce1832198c0630c32000c30a83310c1a0d7c1b684070c1e181c2f8841d053a1ec411b81ff029620ea198c06300ce183c198823703fe05540d343318f6217c41e881a680cf000c30a85790c120d8c3038067046e19240ff85f102aa12f43dd824b099611c40d385a5072601fc4388330834f00ac04081a6855f046c029406780060d8c15484b1099e0abc25e85f100ce15fe2d283930c15019e0ee811080c7000c03180670d021974358835f0c6e23fc14e83b305aa19742bf8231120515fe20388b480cf018c00180670112029405080bb017e03042bf836d0ca60ecc1a387b3091617d426781dd046e196c21a81b902da05ac0fe86df00161c8a2bfc3750afe154439c83b311551ce6455834b0d5b08c4468457f8afe241c35684cf047617cc41a85f68d5b122c25e83470bed15461d484c101c613ac230845701aa0b6a033c06300ce0d8c1b686530f6617d43c283d10de21abc04085a280cf018c033855107661e2c455455180ce0eb400182a90aa20dd4203857f84521e0a2a8c4b106b21284088406780c6000c0338659120e22a4203c0830487168c356406780c615fc3c58375118e0214033412f8462101c2d8406783ba02bc10a87c1046e09141218203093200ac06181050fb60f2c1e682df07160cfc13f8013115622740338051025d019e02a80670a0a05b427f8551082e008c39c83068f8309e426784d1097212ec17b84750056030c082826d079a0b7c02f854f045e14c40d7478b86be1e1611885ae8aff018c2bf83750106168c35680830b4600ac061811b04520e9c2f985f7046e0a744374739853a0ada356c3d10de2014a2d1c0310242030a2bfc35f01021e2c0ee87c10be9069e061811b11b50446040878a80c70444044806306c6069c34888aa834f018c08880a106c6022405f857303f6126c05d857f076623ac0208053034e13aa2bfc57f0e12014c2d180418446088406a817900820b6a2d3c6910cc915ce2d383b311d60ecc43b857300a5169e2bf80530e1221dc2d1c7c10bed15fe38485738cce069e01a843503721c8c005816c8223018c01a8325034e044435684d311e616ec46b81210236014c1e8819d8f661802088c06306c6) (q (ReplayFast.packedGroup 6 0x20cc0d888e905310ae6415842f08d2051436542a98006177c11882a90b4216fc11485dd0286020401f87130bc203a43b6811b00a60ade0d88864855308bc2ef422787521fc426040fb844203ec1134205840a0a46350831f0fdd0a361d9820f0482212c246848b097212ec0f5868f068a13441e6819907fe068e23b81a30ad20c0c27e42658296225a12fc0790f4108060e68495112e054440e40fb81f603620fec4df0cf107ee26f81490bad07d60a485d483e315ac410885d09a107b626f85d682931f241ce83ab007e052438982da83af017c34941958482006c26882f7032906a625c84c50801065612084cf0e0e134424584b9097607ac22f819907160f241e5832b05ba06542a741038f0e1b4407ec0fd0942040a0cec08109090656084889e8037006400d81f0825f0f5c1ea87ae82331b1c04d40ff879604641e440bb90e603b4031850681730354369409b850a0fc419383ed05c60e3424483d507ae11f42a484cd033214940a940838686145c41086ed05e60a8425c84bb087e14f41c8850c80db00fc478406990961c1c26884b90aee0bdc3cf40638c8613bc0eb831b03da01b419640278ba60a142e3400587fe1342001c0051192001432f8003004e12a40fa84b680670afc154402f859619f2013c0050d1219d432786290b0a000c01384af02ae00bc3358033006a18e4153880d0cfa107c142872f0e6e01e41c8838d0ff61a1c1f684270272120a019c005004e186c11885bd0102000c21084ea804f001430d86750d1208c42de864f0b0a000c0f280af0d0618c43358317004e007c01a8639083a0a741a2877105720ed404483c5060a0cb4039882d018e145415781950a15009e00280030c3608c42de8081019a04843ae85470e5100160018005095220ac36280270c2a184c034860d0066007c01a82a90c0e1044031860e80d312a435384330c2d00ce25487490d8a1834254882b0c26185430b8607059604e409f80330b85018e14e841b050a0ada013c003000a1b1401384a906b212da019c4330da9009e0138005006612a43538433008101360a586c2808308c42dc4033804e001400180330556010421b8755002201a2020c0050952000c4158027006602ec25b82650b62194c398862c806712a446740278056000c00286310f060284013872300a5009e254815510ee208c01387b30ccd009e2198062800b000c00280270056184416784af0102211406681210452014c43b85f8804f001401385b304621842013c0050c22009c18684ca804f000c31880050cc219bc3088027045208bc2fc85d10e72151a013c003000a19cc32a83170c5e107414e834901121e0c00f82b7050a19b4308822f09d611fc2e840058006001430c8027005e026a013c0030c2a009c155860f006616941d986b10c0e067c30680b90c2d00ce1d986b10c0e00d43c180890e120d1c30683150409009e30a80030962101c31882a9096202940018035019601340a5840705360bf42028612800b009c1678004804f000c002802f02ae12bc01380830752081437384a1081a03fc10081a900a600c4469402782ae00cc1d983df09160d1c0448026806723ac19181f8805f055c05280278f26238a002c0270d5a00cc0138005096200bc02082ab11520ecc20c82d5053a08c42d485b9017310d42a24041804e0104002402f804e1e1400284b1004e00bc01a88ab0766000c27688290e1100ce01386ad004e001425882ab000600cc05c80350b6a0a3421882c8817322a402083b3046216a4468841d05a9010625888aa8067009c00284b10556000c05d8291005f15fc4554027800a12c424c8003040a00bc01380410cd2067401a849b0dde00cc0fe80b909d501060138035000601041d987b3025e17d431587090e4202241c580c900e61cea097c3b3006a126c16386ef011207f4384865b017310d4031c1b902d501062588027006a0aac00188eb058e07ec47c874104fe0b2421a8666804f12c401386810c6e19a4269841b0d51009e2588003004e1964332863304520a142d385fd0d720224378807300c5009e20c8027076604bc3d982d501120a742f98041058d009e25880030c5a23ac32982850e820204013402f800a02e40018499040a12c424b802f0f66125c12f85fb086208bc36c85c084bf0ecc01a8497058e02240fd87090d9a195c06a84310fda1dba05cc003000a126405c820581060e8205cc005096202e432c86770cca18cc1d9820501c30e2c22f40b98962038402088eb0f6617d448285f2808300c424d86ef00a60f4412f80b9017a0102070c4b1092e000c01783b30f6604bc04480c901960384163845f0bf50b1e0018032825f1c24163403389361bbc06586e911b500be331845f073a0eac16d802d88b613ac216876e800b000c2d18033005a1ab415588a9006a08c446381dd005e16e421a8004805f032c3608203020a015411b812e805b00cc05280030b4600d4065804d029600bc203829b005a15cc2dd80a50c9219741c980730d460eb440083528ae722a4202c3d308321012026c895009a07fa019c5a3006a000c318857301060c34019884500a621dc3724573806a15cc1d987b30f0217d438480890f070204064478183ba21dc37780530e7302040194573806a194c47581dd10ee1bbc02981210ae6032a2d1c0030552101c2d180030552) (ReplayFast.packedGroup 6 0x4fc04a860701da13ec27785430a460a7c04d815281db053c09b8615092a12b41528315069d02ee1a887870536185404dc4190e85025620f83268107186410685790c0a1824057856b0ada020c1d9819f10421bb404c84d1057204841ff84b90332181c20b861501fe10943d686130a52026c099815281071864106856d011215ac2bc86050c1202bc30780bb0b8602540768393010503b62e18619039a15e430286090b4a0504309804700f20c6c12f80ef0d920f9424a84bd097208d429b87ac812b052c30c820d039a04cc0a7812f0c2a025430340bb8c1e1864106856d011215ac2bc86050c1202bc05d802d0c0e184c09f86c900f208ac02385f1029e040c30a409d84da03b41e7400584820ecc002881e804f0aa41048241004e08c42dd809d0cd215b404c822f0bb20ecc2c186270c960aa412088971042133c26887b107fe12e425d81990c02068c0b3838b0791027601382a9046216ec000822f0bb202741c588b502cf059c13e802b0286020401f801510320a620a6c3b708110426015814300d9027644b8209101202bc12f809c81db065c0eb409d81da052c04483430b06189c325804700be053c43986810c6e0256215870a80bf011c04e814d0f2d009e15482090482000400180af1012225c04480270a2e08bc00288eb0b9e22ac040805f0056050c01f838b018a1c4c073810501aa09b416d81ad0e7d001612082bf00360ecc14680050d1e20842688117053a01a60cc8068804f0d0c1548209015e009c1ec805f84820afc44b88090036190c12f80ed013a011c28a814d0a1600de08b826d00be0f3a013c34305520824404808904820afc44b801b039a00040578027055a042411785d30b8a08a42e081030baa10641e9814f008e01e418d80950fb2080424a8117035200da084c343112e052c12082bf0412202400d8423045e17142ea814f08be0e2c041c25f008d009e1208209057e225c4048083045e174c01385c50b8e107c0778108810708bc0ca400584820ecc041882109a21c1c1ff81ea80030aa400280010c1a15ec30e863b0cba082411485f51012225c1188089029616bc040802b028600fc0a480150e26018c1b1816905160a3431e81050171018e0a1802b007e00540d8806c8003001415480af00c618242bc8619041a00041ba860f006a0ecc0cf88210e12169415c80990492093c07f85f10716050c040803f033a005438980d505161eda000c619041a15e4302860903020734057834306c6181c0978139035e184c1428731027a16940778001008e149c2b681ef049e054c39a8451007e1ad40c940ef80f203ba023c4fb09ea13bc28a809d008e0114076885109721eb20d7c4690282169403f86b304fe182c1fd412f8c3215e4302860903c601fc03c85a50282184c20f8285064e04bc1f6414188d20514260839d075605043db4063800a018c1ba81af046216ec45a827d806a050c01f87131186067406a808111be00520b3c14502cd06be0318375055a0aa412081cd04121c740028517112e0afc0a581af02d322ac0408168835f0a34041868f022e1c420b4c0351156050c01f8015058205a20b3c46902cd018e1b180630552001413e82af112e02240a582310b7600ac0a18081035d0abe104880883630abc14c81b10e7d09f60a28469046216ec0b3c4c1118605061ee86d709d5018e1b183430552082400280af0462202444b80890296018c0b381410b52020413e41418272082444b8809030202bc163814100f20c6c197827f050a1fd42da42c783c21f420a0c13304820afc00d81090002107c290814082cf090410482bf112e052c404808904620d8c1a181cd03c601cc03c816704f90afe17b82f509a109f62d4802b028606be0368703055d059e0a58181015e06bc20b88bd037e00ac0a18166835f042413b827d07da188a084c24100360afc0238045076e0424076884b04da12e40d785310f590afe04e85110a2a144c2778541029a053c15184f900b21d6a031c209112e2024120818108d20afc099801b09820e2c12f80ed013a018c28842bf912e08244048241003607340f1807909820e2c17880ed013a144428a888b029a142c08b81f184da075c1e74005800a183408cc22f0b99001615481cd015e001411786090c0a15e430c820d02320dd430782ad0766067c41087090132025c0f88613027e078c15c824f01fe0e441c683290ff61b1c1f782a108a6201215cc3b30ad6134409083ff0df107c630c820d07661c2404c819f104215e430484310242093c07080fe82430ecc2b584d103e20ffc30a41198c3215e4302860906c6181c0168613027e107c14286c911320fb4193807908aa0e343fd40bb8c3208343028609005a184c09f8285023100b611985a508be0e741d587b707ba00b2002c2a9015e170c1208897000a0d8c2e385c3048208242ec8897000a0d0c0a582310b3e17242ba85c50452170440481950ba6009c08c813d017604842ea82d105b20c841ce838909820d3423688910902103a0cac5c70b8608242e485750b8a225c404819508be0edc1c5825f10e6027428a850b09d605441f985d4800b0dd42e782ad0766208400280828243052c2e485750b8602ec2ea84ad09d6210c21388410f9502ee0a887350eca02ea08cc41f023102b615c802b010200fc42280cd0192005409080ad00a6)))) (q (q (ReplayFast.packedGroup 6 0x206c13640298b6608a42fc807d0afa1884320874d03c6179c24684930a8e1f6402a870d0aaa1ed41ca837d099d00160008595042a08a42fc807d0afa188403b878d0ffe1cec2458319000a179c44b8809011e212c099855a800b04e411785d1046216cc2be86210c8200042ca81dd0dde151c02a803b036a19b409e84f30aba1ed426781070771000e00082150032000c118822f000a161c2d785ab0b3e04543ac873300fa00a401b838b07221f242da80450482026c44b40378b5e1ccc044807d022a1d642d5814d0ffe0f3c1e5873b06660c54245805b05620eb445585a90d3a1bfc43488a8800b08bc0008019000600141c580370e42173201bc22f042a017c120889710120afc01b81150eb201f404dc26d00b21b240cb81330e0100de000838b006d017e1c5845f071a0e44117805f008a1c842e9406983ba080a022c215022a1f6c03e87330eb201140f1813d013609143e1872700d20f9402b84c70929026e10a807d03c604f408a87db0e661d6402c80690916213c3e140698eae1c9c01283e50a02125425c850c808b124c0e881d30eae13bc2808511004a0114033c7c500ad017e1c5822f000200de3908588800b08bc00082150032000c0a6806703ca090444b8809006e01a408a859304be001402f4069829a0bc404e405f85e2017a033c001042a053411480670b1a17d408a87590e6601f403b809e80cf000410a814d00d2162c2f187330f1a1ffc03387c3027a17a2034c22f03ba1bbc03485cd0df61abc0de803b0e420eac1ce863d0abe11740c74069829a08bc0008067013601a204fc78d0ffe0f3c39d83330f861f7c04f82b1027a1444284828881371c84048c3ab073a0b6c041c45d00db05dc0c84069842a16242e987330f1a1ffc09e87c280cf117c1d5839d029208bc10a85890f961e3427583dd02721b5a023c4bb0762133a00cc27b04ee18743938590802b08a40a48600800700642bd87330ae10006000801500060dbc30d8231045e16f410285da8007000400a80030c3608c411782290b7a176c301814900da0dcc02340158002186c11885bd0c3608bc11485db0c06050c01f8713004e0e0c0ec84ea8003000400a84df0ce1005600080150c2208c411785b3061a174200ac0010c220cc400080690c22019c0008611099600d40408143007e1c4c00a828b05b603541ce80e680d300043088231045e08a42d985d10bf202040158143029200fc00a829905d21052031c3dd11810006031885300c60004042809100d20c7c40a406980d2089c0414091815a026c000836d00c6181c30c80030bbe083430783b30af218143048091020a0f2c16f83cd07160c1419f827f0182094412780bb09fa20742b4880308ee031414b8612818b107c1c240c1876615ac2b686ed09a202640cc881c8123018c001809b0c1e024400040bb883a0a741a5834503d21ff2048c5df017609242f888fb0b4a08cc2e180910e4102ee30c820d076615e430286090ad615b43d886ed09a202642f8848b097212ec0cc88fb068a169414e88710222068c06e83c8815b0004031831f066a01a6260822709d61184034409b80020d7c0168001010a018c000835f0dea0c7419d80918732020e1d280698f6e169411988c50b86159404d40638002018c26f836f046208bc2eb82050b7100b6016831d094e1a7c352810107820e64048833880c7020c0318001000608c411780ad0dea01a2056c59f118a1c8445b85ad0137117427581bf02860632041c00100c60d7c0018069864a08c4117808300d2228c04ac7210bb101a61d98241039a082438e8517112e0afc146868f10de134408b83ff00d1020e455830d0b9d018e0018001064a08c411788a50e4216fa016c8cd05f50006016885b000100b601688530001011e0408109017e018a016c23105520004016800109be011c04182430b61020e154820910120224040802b0191011e00088cb00020aa425384b7119a0824120804700f302242b6406d828602b2023c35501fa0d42016c8cb005a08bc02384df0485011e4448373008e0904104856d01120ecc4448373112e2084268814b08de0ffc20981f500c7020403140478482171c13283b31042134414e846f08261752016c36506e616c40fc802d010202fc0608143029201b2016c0810292018a013c0d5073a0672000c2a90002009c306865d041e090411485f5101208c404485af023202040158143007e239c0628105023609b402981ad10c9009e0138619055207342bc86050c12000405780830492094412785f1005a0ecc18b819f0e12208404b80ff00f20e441c680e10b86184c09f87fb0d92125419484b90d8e0fb42a4841f0f5100b601382a90002020c12485f1049e094430c820d039a15e43028609015e00b42e18079072601fc12f86c90d661ef419681390916123c0d78613027a0a1c1f3804709f613cc27781ef0a9e14ac291817102a611c422140798b4a05041ec814300561694040803f002a09fc38985790c1202bc07f832b075a0c5403c828b11261eda03cc1430056020401f80150532076430b402d8466020c30c85790c0a1824057802d0c2604fc364809500f20ca41c58391071a1fec3b183ee812b04fc307824f04a208340e685790c1203fc1d684c9098e026c04a81ef0c0e022405d40ed87ba116c1fa409b84be183c0e685790c0a) (q (ReplayFast.packedGroup 6 0x179a021c3bd000900f632081150fb500e601e830b038622342328039008501be0cc84cc803308c406480190452211a00cc075005a086406483c3064a02bc03e822f003202cc27286790c8e16e42eb8077074601bc3f780d5015a08dc120822303ba17aa037c06f0b7102b61bd80af064a006403e84cf10921ffc3ec87c7072a0f5441785548137077441f407587c603242728231045e16e43f5806f8746130202fc12507460b5a022c04509ca1662022c4c304ce026a016c05f00de0c94056805f0986099c022805f00de00b411880750b7501be02f806e80eb021c147836680bf017c25383610059017e03a824100be02bc4358747005a03841b588ab045e173c148833c80eb01d405c40e180ea038402f80af10d6178c329824109c204dc1d9881280eb00b4254875f01ea130c133800280df130c13380ef0005016e03a806f016100b6016805b019208bc45080ad8462228a02dc0ef005b130c097802d025e02b402f814109be053c02d85eb01db024c105405b83f2016c0a287c9052603b41cc82da829f10bc36e84df04c2016c19b87c8828304bc056805f09c222d426f8213054e05040a784a503ba055c36280dd0e56104c29f84c08283084c0a0814f8bd61d1c33341418cf218d433386710ed219fa09bc0e10ca902b611d80ad0c0100b6270802c815b090411b80ac825f130c13384e1000504860ee8791107e193208dc431010a0fda048c0850681017e02f86850986099c2cd84e50001017e02f826709861384000405f84ce03842c984e1045208bc118858d0b12161c048808700bd046622683e082130eec00240fd82661b22025c42501f900e61688038802f10ac0844015802e005201cc04b0071045e17b81a2805b0d740164111895e2392084c3630ea5007600e87aa820f04ac3c4410389561baa080c3e30fd503fe29c876081fb0f6c36c40f7884a1e5203bc4b90976122c03b40f586e21b82077c4e50d09039e18b852e81c3138406440dd895e1cf2064c4c304ce0c940014029875600a203bc7d70ea1019e15a82bb083a0a8a02dc42f08d20d5a002c39d115d000e001885500b6001400080030c22039c306858f00fa15e4302860900ee17c446284bd0492092c126822b0b860504309813d01de13bc2888507022602dc03380b080ef000c308860d0002039c30b805b0272163c03b83930b4a0384309813f0b861ad4231888080ef184403e87bd066601dc07b8025117e086c2bc860501b603d407e405b800a08dc001860d10aa185c000861101ce163c03e85790c0a18243c6839307220e342d281e30e9a072c24684910926073c2ef87270be20374070822104461bbc309816f01aa06e414287f10e1a181c2a484350876114c3db8443061211bc243402988ce1302002c00310aa000c308860d0002039c06480290726163c03e87bd0c2e04e42bc860503be00142f884bd04561eec2e186b508c606bc0c6861302de04f407784f1043d001630883930b4a04e42bc86050002163c10d80e10c2604f409f85c3046a118c00285330bbe13cc045856c805300042c7861100fa039c3de8617027215e4302832d066601dc0ef848b099e0edc012810d0b4a03fc2f8822b0b861ad423181af031a184c0b7813d043e13cc28d8028804b0ccc1e780b700b61f7c1588307004a140c2a940ff843615e430280db01fe03f622f80fc81ff03dc07a40ef83b60f9407740ed885e03b207ec613027a04fc29a40f784fe04e42bc86050c1210ec0318613027a1a5a07ac3ab073a1eda073c58f042e213426f86188193000c000858f0c22032430640dd839e15e430282350e1a14ca064c07d0af218143c681e30e9a12340e881d30e0e1bb41db83c70e1e02c2060c057016900162a381c30d35000e001800510b500a618c831b019d00160028003005208dc120823b0bce208c118822f0b6623e42e840bb85b600fc389409588ba05dc0c640298006001411785d1046208a441180010b2a00a42f38213041601f43a685b30a9a15f4310808b012a0e2c26087c908ba19b416d813d06f6035442487d9072a13ec2ac4095807e02ea014c003000a0004014859480cb0e744424029845e174411885b30452208c2a3803b11f2153403e821301760e2c26087c908ba0b6c01480d50272212407288bb0ac2019404a862e81771d2c1968139062a122c38984cf05b60eb44494005800a090411b80030452208c056c231045e229c05680b989be17aa056c8f903d9027e07b8388800b000c11888a70006026c002807d0426045402c80b6813b065c34940058452208c117809d03f607f426f86470c4a160403e8213015a1ef409c813d013e17ac105808b0e0213cc27d80050a921eb41438332813f07ec0fe84df0a8e00ec0de8193013e11443f788b3073a035439a80e50c6a019404a40ad8e96078c1c5848d0e0e130437683ad0fde22bc333409f8852055c0b2409d845e07b204dc0030002219a04ac43702d9017e260846b08ba0b6c06a80b901ce00ec0c4813101ea0892002c4b9048211ca001c003000a0e2c022c22f0129005624981d103a61d5c277850100490016001865d046208bc2dd85d9002a19ec002813d0002166c339807d0b06189c32587bd00ee0ccc27982870a9210ec4618720800b000c000859b0cba01f4109874a8007000c32a822f0ba20f640024037816e) (ReplayFast.packedGroup 6 0x49c02c813f093618d41f880df082e107c08980ff0d0901362b7812700b1001e00386170d0e05bc271868501e617ac02a823704ae09bc03781270b720834119856b009a175a037c0870012003c2dc818b00d708cc2eb405581e605bc27187d304420894250869902d216e402a808502021664086838e80ab0884250822502de0cfc1758297002600343d1846d01ae06cc0c540078d0e185c224816f09c61a143e984e900de0774129871b01da1e8c37e831f0e2e1a642dc8055013a0cfc236800d000e0a3c0ba818502060c441bb80530b3201ac258810d042e01ec3df88b080ab094c0ee844909c61a1422886470c4a01cc0428599021a085c0588089023211a43ee817500a6015406e80f90dc6042438283d3029612c409e84030cce11d404641198d7e05ea076c44905a211ac0e4817b009e066c06c80b785f203e2037c44902de114403782d105da0ba4235806d015a07240d2815909d2138c3428087052a03a419f8123093a12643b3814f027e1c12037c44902de1e8c18f806f0b72021c17f801880df11240b787a3063e1a641bd85eb09d21f4c271868508a2191c2c086250202027419f867908da09fc006828f02ea061431a88bd06220fa424483d7016e166403d806e816f23843bb82570e9d01be106810d016202dc045802101da1c04037856a820317ac34284510c8e16043128073010a1664412810d046604043f586c9030e046405b813d0cce022c1ad8635117a008407687010ad60664266848909720a0c1f4416f874a0e643d1405184ae014c028827482d3035404382eb0f45059e26d861682b308cc2dc411980f6203a07ac3fd01e903de1fe811880bf03dc02f409b8136017a06ec0dd00bd012e025805e80670ff401941118222017a00bc01700bd055e22c805e829f0af402f41498e3e017a0a0c15700bd04de213805e8263109402f412f895e017a094c3fd02b10486207805e8227102c02f410b87fa11ea084c3fd0d1503861fe82aa81830ff421c40678502019a05cc1130181017e05c866f021608bc45485d501c202e402f866e81c3042430a88ef0242042430a80e10baa22a405c866f073e1304092c46b08ba0b6c047c087011d038608480e08243165c05c866f0cb20054085c4e90c29042605c84e90cdd02ee01a80a501761afc47041038f361bec47040f585b203ec24f844f1072112c112804f0e3103ce129872481df048c01a8363019902fe47080bf0d7d03b636488ed0fd10386117861481770d8c3bc40b98cfe02e4273861481730f0c118822f0b6e175423186a10cb2032426b868280c709fc03140ab897a1aaa04fc1b300a600ec0bf81c0813b1ee414b871505b5026e2138836811f03542424083897a1fe203ac0030c3501a60c086b51135011601684b3008a130c118858704ce08bc186858880b3095c4054043823a05d412a4041805a197c00a859c807b01f403d860d0752169200ec347068a026400e40398b9a0ea406d81150b92171411485c1098202b41bd831f01aa0e241d683cb05be0e5c2ab84f70972212c26785bf046e1dca01bc0f3015500661cd8478802b099c00c803d0e8a006401e82290c0608bc2ed82310b7a00dc2a38039022a006401e8231045e176c11486030b7a00dc2a380410d1206f402a8759002a1a6c2318686802b01f43148139028a078c00a867c807306f42de803b0cea04a4032814311361c4c04f4037807a006401b81150fc500de00c803d0bde01f401c8036808300f400c8182807b084c1148075008601040218115007a0774131883f09b208bc2e8879105b611ac04d4043807a040c044807d0161010626c810a807b00f426b8040807b00e401e811509b2179c03e822f0e8e1d342e886610272010c05d81d90ce100f605c818101061f9401c826d09b201a401e820b0eb215ac0478059013902e626b8260816708bc05640378ad61d340a58139006d02b63f787a508ae175a041c4d50105026e110822302ea034c2a8889a810708a4300822f0bb208c42dd80390a9a020c021866901da17b413181208107020c326406d8fda191422b8678807308c401c801900da09a413582370b7a01f41178229015a02c42ed860308ba11ac0498383013617ba056c4c107161cea036c039003219ac3278585046e099c057806d097e1d1403e80ad09c208c4117822905de16f42ed860308ba11ac47c83830bde00fc1bd800500ca08f411f83bf0262015427c85070a320344059813d0e9902ce00c86290b0a01c427940ad80720064133806d097e19ac1148603046208bc2de85db0e4211742358109070501b601c8019046208bc11484c10b7a176c30183ab073a01b41c1409f88d60e0a01cc4d504d601f41098039045202c4044809300d2040c03ac4d70bfd01a626b85ea807309ac03e8213046e00e4334822f045222ac2e785f70162022403a85e5095601a203ac1490cc600fc30f863f047a1b2403a8139027a12843898701056e153402a82db00a60e7404f8064807300e41098229045e08c403e84d70b7217fc02185d7004a1fbc43a407785b6050c3894075839a08f410982370dee0884069817500a60154380813d03c500e611b84d90ce601d4118822f045216cc2e885f90de2151c3c881dd107e0b6c01c867080eb136403e85e700ea08c411785b30ba21b2409c854d008602ea03ac5f90472))) (q (ReplayFast.packedGroup 6 0x892011c20d00f2030a010c199083e03143d382bb056600841ff850e803b084444381990db6022c12386c90266033c23880ac802303cc0ee8273023a068405b400f8002175a005c4a109320c7401b820280070044001816100ba02f402440038022000c0528074800700440078011028e002c066812300d600e401e808d0112008c00e8011027200fc00184dd028600bc2d882330b9d00fe00580d7019a048c01f8011002601ac01e801d01c2008c03786bb02d612cc06082c500aa0b4416980d90286136c12c810b035605f40ee809c805f010436f802e80831a4431c403d8022002c0208060801702fc011806f0d7605ac0358039064a00742598011008a051c00582c3019200f40604023802205540ad88e10046015a005c00b0d9d01d60078076807300e435e88e10022003c03b80a10d76008c0b5406f84b601ba01cc01d002201d405d84350071023e2ff822d0b7100e60708013001e196c1b680910072035c16282e500a900e60208039019901d60088147003a01ac2598074811b1afc04640778d7e2384061407589ce0302035c4e309ce1a12030c00f01990176008815d00621dec0ff40578d7e2384061800f0021008e0fb82748023008c02b815511c20044065803102be0112008c05702aa238405081f7002100fe47080d7007e031a02bc07701da058c024c031008b1dec13a4023808a008c3bd825304de00c4300816302da07dc25a88d910f5008e05f802301420042011c023008a02fc10184a911061a12022c7d3096602fc0118049008a1aec0e280770142046c0af80c3010a0322022c4e7009202fc13a877b0062058c0fb80c300121b3c02282e705ca1302024c049038e037a024c0bb06da015c35d81b70cce02840d3804880af0db405d8035017e099c13a8163046e1dec12e825303ee041c33380570f6220f202bc65f0102067c2de404d8cce012632d819f0b71008e011804902c603b40f982748093071c0ee82670bfe08ac35a40278e5a18d2011c49b0046057c103402380621dec0768274803b044404d805f0bfe04440a0802b02c6050c0264015845e08a42ff85d7046216e400e865b002a009c2cc401d8d420ea404780b2801b0034084401b8986006c25980748037006c11b82410492015c0308023049e094441e83b3113a0d0c13c84e700d60f2402e80490ace025c32d8007098205bc21d84771006122c08c83010039025e02e83170656147c00e406b89ce0e2c03585b90726196c049c007098101ae09182750d76034c071800901c9008e011858e80bb01741e540618766024c1a5829b0422006c03081ef0296015c1a3848b100611bc090824f04a2227405c80490ace149c24781530266105c23b843d07d604c409b867880af006c1d980570422024c0308347069607bc24583ff1005018624981e7068d015e02b84c309660ecc38480e70112067c03a84e70b3218d42dc80350246235a02bc01b0492090441e84b3098601d426184e70cb6001c26086a102de16e407a817700d5008e2738598803708343a383b30686006c13c868d0dda13443838099091612ec25c846f03d60d140a5819905360ffc0908117082e0f2402b8101003a046427f82e100460aea02bc3b30dda12ec00d834304f2134425c868d01321c1c0f5819909160d141ff811707920f340a5846f0536048420b809700c2015c08782bb05c2044c07f8557072e0ca407e84f280bb01741e4406187661bb4268848b09720d14150853b0ac611da02fc14101b901461fc805f093e04a4030805080eb000403a40b784a602dc38d411b89621dec3be8878819f12f40ea879d09e61fdc28d837f045a033a030c06102c5006600c86948233006440e411580320b32089c01909ed040e00c854e8093006402441018032141207fc0190a9103ee1c384a281f30ea43e44003886a000a000c4e7000103261e18374810f0f0c1bc4075878613aa02ac3c3062501161e18310808304b402a403d861e015201cc36900a9000626b84e5000100663e783c30032130c00084e70c8d006632384d70c9d00361b680c88007071c3b54001800600040068041005a1a2411782290462216430085bd0d420ea42a6845d011e0e0a006c00310aa1862001c001096603e4001858f00ea00341d283a907320ebc01e85a5118a08cc2e1856509d603ec2ef874d027206fc04a400d8072000c25980750e4213042e1822b046617c42d287f10e2a003400c4039800612cc03a87210b8608cc04385a4800700e41d3803900aa011408a800101f21f6c3f280150966000c3ba822f04622314390838b073216b445b814d09d6055c07d88a5112e09040a881f081f7077407d4039808a005425980390cbe0ea411787210bb500e600183a9096608bc3908055008a005401c4045800201142ce40f9842e08542c740ed91c205542a586be81bf10d43bf40dd825e21f206bc12b11a903260a3811a81230db4048408d91c2032a02ac055011902b644386db02a6022c3ea405580aa08c42d9833109961a841d48124813b095c111405580aa02363e9861080ef09bc35d806f814207fa02cc2750446034c35d40558caa03243f0403f8142014a013c54d007e009c03b404d8456175a008c6bb04e9001e2ff81670c2e001c16c80ad002205641d480870099004616c80ad00da1114223845104fe004414781590752) (q (ReplayFast.packedGroup 5 0x16642c082ad006a00fc0b18679029604f44034009805a1a1400a8617001a16643e980050b72105c20e80090c6a196c03f83930e9608cc09c86b50efd0036006865b0016005430b80110bd600142dc802d0d0a00943e9400d805a1a1400580150c2e00442f58211043600142dc8007098205bc0e6807b0466003c35a81e302ee1e3a004c02d0d0a0034004400b800a023a004c41d0c69001602687d3004616640168685042e099c00585ff002217ac0e6803d0cb601f40f18139005a1a140188687001617fc00885eb0036199c0118599042e099c06d86250b0200240078037027e04ec19287bd003219e4014801d008a004c00283bf0d7500761c5839d0666018c3d140138f72011406a8005064200bc1d683bf02c605940a484cf015210c40198237010e1b341aa4009827217fc13381bb0e7e02543d180d5073a010c004400b80461664016868500621a1c31285810f76002c2f580830156004c11581e10039004e00d8667042e221c31285810e9a08ac039807d001e196c07c83a9063a1bcc33c833f004218d2005c1cf004616640168685042e099c11586b5008e078c039807d0cb60ea401d8105023a09c435f81550016022419f80b5003e004c0b1404784ce008c2cc802d0d0a085c11586b5001e086c09c81e1008e09d412d8259013d011e082811d0162022435f403b84ce003c35a827501d200ec3bd403189b60132004c0690ca21fbc0048064803301f424584b90fb20062011c081004500ae00a87d30c2d008e00a86170fa6005430b84db0d0e00b434280030bd6048c00d86670056008c13a86bb036e028c0d34023805a1a1400185eb046e008c115803104ae17fa015c02d0d0a005430b80030bd600ac10684db0d0e006c33380ef0c6a0d7c32d81cd024602bc06d86250b02003c2e58237004615b42b58047003e00c412b85ff097a020c3dd80ab03321adc10f813508821e9c0b9852b0a5a14ec03381148057005430b812300560332026c0150c2d00b62718617096600b442f404987520e641d2835f010a035c12b8049009e047c46e404980a6013c38c822502f20b6a022c06d098100fe21881450efd00e63e6801b0fa500462738011007e00e4022403f8022139c01f804582b2003a01fc4e704a6017c3e980f301ee00fc008821b04ce1e44026804182de024a01fc25303ba1c6c00884b1014e03ec06c40398f9206ec0ee82530e3600441c0827501e2036201bc0370072003c273822b007b001c35040398002196a008c01104a6077402c40378002185a012c10d072601f410880248033006408180710a3a087402d80eb01a1008613f8020805f052c0e4856b046e) (ReplayFast.packedGroup 3 0x80050b72002c00480150c2e017c0168685000616642f5802b00f608cc00786b50d9204e404a821b004a010432d4003805a1a1400a8617000617ac00480050b72001c32d87d3007201fc33382330d66003c13f804b002e009c33c4009805a1a140068599001200541068617000617aa004c00d0b3200142dc8015000e196c1198008800f185c00580110bd600b434280390cce086c0038049098100260168685002a1ad4007800b0c2e00243e980110bd600142dc807f07261b24359832d027209fc00986350e6219e43f5887f031a05d402840138272005435a800f001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1797673 : (runProg 6 (evenMask 217) (s1797673,get4 s1797673 0) p1797673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h56 h58 h59 h64 h66 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1797673 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1389 u92 92),(R (R Z2615 u59 59) u179 179),Z4062⟩,⟨(R u66 Z477 66),Z1723,(R u128 Z2887 128),Z4159⟩,⟨(R u71 Z749 71),Z2022,Z3352,(R u71 Z749 71)⟩,⟨Z1076,(R u101 Z2311 101),(R Z3931 u56 56),Z1076⟩⟩,⟨⟨Z159,(R (R Z1495 u94 94) u125 125),Z2674,Z4089⟩,⟨Z525,Z1788,(R u121 Z2944 121),Z525⟩,⟨Z795,(R u121 Z2102 121),Z3495,Z795⟩,⟨(R u71 Z1167 71),Z2368,Z3963,(R u71 Z1167 71)⟩⟩,⟨⟨(R u66 Z291 66),Z1560,(R u37 Z2716 37),Z4118⟩,⟨Z581,Z1858,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z581⟩,⟨(R (R Z887 u2 2) u20 20),(R Z2169 u122 122),Z3647,(R (R Z887 u2 2) u20 20)⟩,⟨Z1222,Z2432,Z4001,Z1222⟩⟩,⟨⟨(R u71 Z361 71),Z1591,(R u126 Z2793 126),Z4140⟩,⟨Z691,(R u37 Z1910 37),(R u128 (R u126 Z3302 126) 128),Z691⟩,⟨(R u84 Z1008 84),Z2257,Z3820,(R u84 Z1008 84)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z2537 u81 81) u97 97),Z4040,(R u30 (R u26 Z1305 26) 30)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u26 Z1395 26),Z2632,Z4068⟩,⟨Z493,(R Z1735 u2 2),(R u57 Z2923 57),Z4166⟩,⟨Z768,Z2049,Z3385,Z768⟩,⟨Z1112,(R Z2325 u125 125),Z3941,Z1112⟩⟩,⟨⟨(R u84 (R u66 Z179 66) 84),(R u30 (R u26 Z1501 26) 30),(R u84 Z2682 84),Z4101⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1814 u67 67) u97 97),(R u121 Z3029 121),(R (R Z540 u67 67) u73 73)⟩,⟨Z799,Z2135,Z3506,Z799⟩,⟨(R u71 Z1175 71),(R u126 Z2374 126),Z3968,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1566,(R u101 Z2736 101),(R Z4125 u56 56)⟩,⟨(R Z596 u92 92),Z1868,Z3231,(R Z596 u92 92)⟩,⟨(R u66 Z909 66),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665,(R u66 Z909 66)⟩,⟨(R u84 Z1227 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4006,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z369 71),(R u30 Z1607 30),(R u126 Z2797 126),Z4144⟩,⟨(R Z704 u94 94),(R u101 Z1937 101),(R u128 (R u126 Z3306 126) 128),(R Z704 u94 94)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2262,Z3825,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1358,(R (R Z2562 u58 58) u178 178),Z4044,Z1358⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1404,Z2644,Z4072⟩,⟨Z500,(R u66 Z1754 66),(R u57 Z2927 57),Z500⟩,⟨Z774,Z2058,Z3424,Z774⟩,⟨(R Z1127 u94 94),Z2340,Z3946,(R Z1127 u94 94)⟩⟩,⟨⟨(R u84 Z184 84),(R u30 (R u26 Z1512 26) 30),(R u84 Z2689 84),Z4108⟩,⟨(R (R Z569 u44 44) u140 140),Z1831,(R u121 Z3041 121),(R (R Z569 u44 44) u140 140)⟩,⟨Z809,(R (R Z2142 u58 58) u170 170),Z3551,Z809⟩,⟨(R u84 Z1209 84),Z2385,Z3972,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1572,Z2753,Z4131⟩,⟨(R Z623 u5 5),(R u101 Z1891 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z623 u5 5)⟩,⟨Z935,Z2218,Z3689,Z935⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u128 Z2481 128),Z4010,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R Z410 u137 137),(R u128 Z1642 128),Z2817,(R Z4149 u56 56)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z3321,(R u71 Z733 71)⟩,⟨(R Z1044 u5 5),Z2266,Z3895,(R Z1044 u5 5)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z4050,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1413,Z2649,Z4076⟩,⟨Z512,(R Z1759 u97 97),(R u121 Z2937 121),Z512⟩,⟨Z779,(R u57 Z2070 57),Z3443,Z779⟩,⟨(R u7 Z1148 7),(R u126 Z2361 126),(R Z3956 u56 56),(R u7 Z1148 7)⟩⟩,⟨⟨(R u66 Z285 66),Z1554,Z2694,Z4113⟩,⟨Z574,(R (R Z1843 u44 44) u164 164),(R u57 Z3116 57),Z574⟩,⟨Z864,(R Z2164 u122 122),Z3613,Z864⟩,⟨(R u84 Z1215 84),Z2404,(R Z3976 u56 56),(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1584,Z2783,Z4135⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1901 101),(R u128 (R u126 Z3293 126) 128),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z969 u67 67) u81 81),Z2222,Z3749,(R (R Z969 u67 67) u81 81)⟩,⟨(R u57 Z1251 57),(R u57 Z2499 57),Z4014,(R u57 Z1251 57)⟩⟩,⟨⟨(R u26 Z450 26),(R u37 (R u1 Z1672 1) 37),Z2833,(R Z4154 u56 56)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3325,(R u71 Z742 71)⟩,⟨Z1064,Z2275,Z3909,Z1064⟩,⟨Z1385,(R Z2592 u122 122),Z4058,Z1385⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1390 u92 92),(R (R Z2616 u59 59) u179 179),Z4064⟩,⟨Z479,Z1724,(R u128 Z2894 128),Z4161⟩,⟨(R u71 Z751 71),Z2026,Z3359,(R u71 Z751 71)⟩,⟨Z1103,(R u101 Z2313 101),Z3933,Z1103⟩⟩,⟨⟨(R (R Z162 u2 2) u20 20),(R (R Z1496 u94 94) u125 125),Z2676,Z4091⟩,⟨Z526,Z1791,(R (R (R u121 Z2945 121) u122 122) u125 125),Z526⟩,⟨Z796,(R (R Z2112 u73 73) u97 97),Z3500,Z796⟩,⟨(R u71 Z1169 71),(R u126 Z2371 126),Z3964,(R u71 Z1169 71)⟩⟩,⟨⟨Z293,Z1562,(R Z2722 u181 181),Z4120⟩,⟨(R Z593 u92 92),Z1861,Z3211,(R Z593 u92 92)⟩,⟨(R u84 (R u66 Z902 66) 84),Z2170,Z3651,(R u84 (R u66 Z902 66) 84)⟩,⟨Z1224,Z2435,Z4002,Z1224⟩⟩,⟨⟨(R u71 Z362 71),Z1592,(R u126 Z2794 126),Z4141⟩,⟨(R Z701 u94 94),(R u37 Z1913 37),(R u128 (R u126 Z3303 126) 128),(R Z701 u94 94)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2258,Z3821,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R u26 Z1312 26) u58 58) u154 154),Z2541,Z4041,(R (R (R u26 Z1312 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u26 Z1397 26),Z2641,Z4069⟩,⟨Z496,(R u66 Z1751 66),(R u57 Z2924 57),Z496⟩,⟨Z770,Z2053,Z3386,Z770⟩,⟨(R Z1123 u94 94),Z2329,Z3943,(R Z1123 u94 94)⟩⟩,⟨⟨(R u84 (R u66 Z181 66) 84),(R u30 (R u26 Z1505 26) 30),(R u84 Z2683 84),Z4105⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1817 u67 67) u97 97),(R u121 Z3038 121),(R (R Z541 u67 67) u73 73)⟩,⟨Z801,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,Z801⟩,⟨Z1177,(R u126 Z2375 126),Z3969,Z1177⟩⟩,⟨⟨(R u71 Z320 71),Z1568,(R u101 Z2742 101),Z4126⟩,⟨(R Z597 u92 92),Z1869,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z597 u92 92)⟩,⟨Z917,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666,Z917⟩,⟨Z1235,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4007,Z1235⟩⟩,⟨⟨Z386,(R u30 Z1609 30),(R u126 Z2799 126),Z4146⟩,⟨(R u7 Z707 7),(R u101 Z1939 101),(R u128 Z3315 128),(R u7 Z707 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2263,Z3854,(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2563 u58 58) u178 178),(R Z4046 u56 56),(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u26 Z1406 26),Z2645,Z4073⟩,⟨Z503,Z1755,(R u57 Z2928 57),Z503⟩,⟨Z776,Z2061,Z3425,Z776⟩,⟨(R Z1128 u94 94),Z2342,Z3951,(R Z1128 u94 94)⟩⟩,⟨⟨Z185,(R u30 (R u26 Z1517 26) 30),(R u84 Z2691 84),Z4109⟩,⟨(R (R Z570 u44 44) u140 140),(R (R Z1839 u44 44) u164 164),Z3052,(R (R Z570 u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3601,(R u1 Z814 1)⟩,⟨Z1210,Z2388,Z3973,Z1210⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1580,Z2760,Z4132⟩,⟨Z628,(R u101 Z1892 101),(R u128 Z3246 128),Z628⟩,⟨(R Z940 u20 20),Z2219,Z3696,(R Z940 u20 20)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u57 Z2490 57),Z4011,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z440,(R u128 Z1652 128),Z2821,Z4150⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3322,(R u71 Z736 71)⟩,⟨(R Z1046 u5 5),Z2269,Z3897,(R Z1046 u5 5)⟩,⟨Z1378,(R Z2588 u122 122),Z4053,Z1378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1447,Z2650,Z4078⟩,⟨Z514,Z1765,(R u121 Z2938 121),Z514⟩,⟨Z785,(R u57 Z2074 57),Z3445,Z785⟩,⟨(R u71 Z1158 71),Z2362,Z3957,(R u71 Z1158 71)⟩⟩,⟨⟨Z287,Z1557,Z2700,Z4114⟩,⟨Z576,(R (R Z1844 u44 44) u164 164),(R u57 Z3117 57),Z576⟩,⟨(R u26 Z869 26),(R Z2166 u122 122),Z3633,(R u26 Z869 26)⟩,⟨(R u84 Z1219 84),Z2409,Z3977,(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1585,(R u126 Z2784 126),(R Z4136 u56 56)⟩,⟨Z652,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R u126 Z3294 126) 128),Z652⟩,⟨(R u84 Z997 84),Z2251,Z3752,(R u84 Z997 84)⟩,⟨(R u57 Z1254 57),(R u121 Z2516 121),Z4016,(R u57 Z1254 57)⟩⟩,⟨⟨(R u26 Z452 26),(R u37 (R u1 Z1677 1) 37),Z2853,Z4155⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z3327,(R u71 Z745 71)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2276,Z3921,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1386,(R Z2593 u122 122),Z4059,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1391 u92 92),(R (R Z2618 u59 59) u179 179),Z4065⟩,⟨(R u66 Z481 66),Z1726,(R u128 Z2903 128),(R Z4162 u56 56)⟩,⟨Z758,Z2029,Z3382,Z758⟩,⟨Z1106,(R u101 Z2317 101),Z3937,Z1106⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R (R Z1497 u94 94) u125 125),(R u84 Z2677 84),(R Z4095 u56 56)⟩,⟨Z529,Z1799,(R u121 Z3027 121),Z529⟩,⟨Z797,Z2117,Z3501,Z797⟩,⟨(R u71 Z1171 71),(R u126 Z2372 126),Z3965,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1563,(R u101 Z2729 101),Z4121⟩,⟨Z594,Z1866,Z3225,Z594⟩,⟨(R u84 Z903 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661,(R u84 Z903 84)⟩,⟨(R u84 Z1225 84),Z2437,Z4003,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1603,Z2795,Z4142⟩,⟨(R Z702 u94 94),(R u101 Z1933 101),(R u128 (R u126 Z3304 126) 128),(R Z702 u94 94)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2259,Z3823,(R (R u84 Z1018 84) u92 92)⟩,⟨Z1341,Z2551,Z4042,Z1341⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u26 Z1398 26),Z2642,Z4070⟩,⟨Z497,Z1752,(R u57 Z2925 57),Z497⟩,⟨Z771,Z2056,Z3388,Z771⟩,⟨(R Z1124 u94 94),Z2330,Z3944,(R Z1124 u94 94)⟩⟩,⟨⟨(R u66 Z182 66),(R u30 (R u26 Z1506 26) 30),(R u84 Z2686 84),Z4106⟩,⟨(R (R Z545 u67 67) u73 73),Z1818,(R u121 Z3039 121),(R (R Z545 u67 67) u73 73)⟩,⟨Z803,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,Z803⟩,⟨Z1182,Z2382,Z3970,Z1182⟩⟩,⟨⟨(R u71 Z321 71),Z1569,(R u101 Z2745 101),Z4127⟩,⟨(R Z598 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z598 u92 92)⟩,⟨Z928,Z2201,Z3668,Z928⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4008,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1631 u64 64) u160 160),Z2802,Z4147⟩,⟨(R u7 Z710 7),(R u101 Z1941 101),Z3318,(R u7 Z710 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2264,Z3866,(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2565 u58 58) u178 178),Z4047,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u26 Z1407 26),Z2646,Z4074⟩,⟨Z505,(R u66 Z1756 66),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z505⟩,⟨Z777,Z2064,Z3427,Z777⟩,⟨Z1129,(R Z2353 u62 62),Z3953,Z1129⟩⟩,⟨⟨(R u84 Z187 84),(R (R u30 Z1524 30) u62 62),(R u84 Z2692 84),(R Z4110 u56 56)⟩,⟨(R (R Z571 u44 44) u140 140),(R (R Z1840 u44 44) u164 164),(R u128 Z3095 128),(R (R Z571 u44 44) u140 140)⟩,⟨(R u1 Z823 1),Z2144,Z3603,(R u1 Z823 1)⟩,⟨Z1212,Z2389,Z3974,Z1212⟩⟩,⟨⟨Z334,Z1581,Z2772,Z4133⟩,⟨Z635,(R u101 Z1895 101),(R u128 (R u126 Z3291 126) 128),Z635⟩,⟨(R u84 Z948 84),Z2220,Z3745,(R u84 Z948 84)⟩,⟨(R u57 Z1248 57),(R u57 Z2493 57),Z4012,(R u57 Z1248 57)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z1653 u92 92) u94 94),Z2824,Z4152⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z3323,(R u71 Z739 71)⟩,⟨Z1051,Z2270,Z3901,Z1051⟩,⟨Z1381,(R Z2589 u122 122),Z4056,Z1381⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1457 30),Z2655,Z4085⟩,⟨Z515,Z1773,(R u121 Z2942 121),Z515⟩,⟨Z787,(R u121 Z2093 121),Z3449,Z787⟩,⟨(R u71 Z1163 71),(R u126 Z2365 126),Z3959,(R u71 Z1163 71)⟩⟩,⟨⟨Z288,Z1558,(R u37 Z2703 37),Z4115⟩,⟨Z577,Z1852,(R u57 Z3118 57),Z577⟩,⟨(R u26 Z873 26),(R Z2167 u122 122),Z3644,(R u26 Z873 26)⟩,⟨(R u84 Z1220 84),Z2420,Z3979,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1586,(R u126 Z2788 126),Z4137⟩,⟨(R u30 Z668 30),(R u37 Z1906 37),(R u128 Z3299 128),(R u30 Z668 30)⟩,⟨(R u84 Z999 84),Z2252,Z3753,(R u84 Z999 84)⟩,⟨(R u121 Z1274 121),(R u121 Z2519 121),Z4034,(R u121 Z1274 121)⟩⟩,⟨⟨(R u26 Z456 26),(R u37 (R u1 Z1678 1) 37),Z2856,Z4157⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z3328,(R u71 Z746 71)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u37 Z2278 37),Z3925,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1387,Z2594,Z4060,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z1392 u92 92),(R (R Z2619 u59 59) u179 179),Z4067⟩,⟨(R u66 Z484 66),Z1729,Z2908,(R Z4164 u56 56)⟩,⟨Z764,(R Z2034 u56 56),Z3384,Z764⟩,⟨Z1109,(R u101 Z2320 101),Z3939,Z1109⟩⟩,⟨⟨(R u66 Z178 66),(R (R Z1498 u94 94) u125 125),(R u84 Z2680 84),Z4097⟩,⟨Z538,(R (R Z1813 u67 67) u97 97),(R u121 Z3028 121),Z538⟩,⟨Z798,Z2126,Z3505,Z798⟩,⟨(R u71 Z1172 71),Z2373,Z3966,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1565,(R u101 Z2732 101),(R Z4124 u56 56)⟩,⟨(R Z595 u92 92),Z1867,Z3227,(R Z595 u92 92)⟩,⟨(R u84 (R u66 Z906 66) 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663,(R u84 (R u66 Z906 66) 84)⟩,⟨(R u84 Z1226 84),Z2439,Z4005,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1606,(R u126 Z2796 126),(R Z4143 u56 56)⟩,⟨(R Z703 u94 94),(R u101 Z1934 101),(R u128 (R u126 Z3305 126) 128),(R Z703 u94 94)⟩,⟨(R u84 Z1019 84),Z2260,Z3824,(R u84 Z1019 84)⟩,⟨Z1353,Z2560,Z4043,Z1353⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1401,Z2643,Z4071⟩,⟨Z499,(R u66 Z1753 66),(R u57 Z2926 57),Z499⟩,⟨Z773,Z2057,Z3390,Z773⟩,⟨(R Z1126 u94 94),Z2333,Z3945,(R Z1126 u94 94)⟩⟩,⟨⟨(R u84 (R u66 Z183 66) 84),(R u30 (R u26 Z1511 26) 30),(R u84 Z2688 84),Z4107⟩,⟨Z546,Z1819,(R u121 Z3040 121),Z546⟩,⟨Z808,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545,Z808⟩,⟨(R (R Z1205 u20 20) u56 56),Z2383,Z3971,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z1571,(R Z2748 u125 125),Z4130⟩,⟨(R Z621 u5 5),(R u101 Z1889 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z621 u5 5)⟩,⟨Z932,Z2217,Z3670,Z932⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4009,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R u128 Z1641 128),Z2806,Z4148⟩,⟨(R u7 Z723 7),Z1957,Z3319,(R u7 Z723 7)⟩,⟨Z1023,Z2265,Z3868,Z1023⟩,⟨(R (R Z1365 u59 59) u155 155),(R (R Z2566 u58 58) u178 178),Z4049,(R (R Z1365 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u26 Z1410 26),Z2647,(R Z4075 u56 56)⟩,⟨Z509,(R u66 Z1758 66),(R u121 Z2936 121),Z509⟩,⟨Z778,(R u57 Z2067 57),Z3430,Z778⟩,⟨(R u7 Z1135 7),(R Z2354 u62 62),Z3955,(R u7 Z1135 7)⟩⟩,⟨⟨(R u66 Z284 66),Z1553,(R u84 Z2693 84),Z4111⟩,⟨(R (R Z572 u44 44) u140 140),(R (R Z1842 u44 44) u164 164),(R (R Z3102 u92 92) u122 122),(R (R Z572 u44 44) u140 140)⟩,⟨(R u1 Z827 1),Z2154,Z3604,(R u1 Z827 1)⟩,⟨(R u84 Z1213 84),Z2392,Z3975,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1582,(R u126 Z2781 126),Z4134⟩,⟨Z641,(R u101 Z1896 101),(R u128 (R u126 Z3292 126) 128),Z641⟩,⟨(R u84 Z952 84),Z2221,Z3746,(R u84 Z952 84)⟩,⟨(R u57 Z1250 57),(R u57 Z2497 57),(R Z4013 u56 56),(R u57 Z1250 57)⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),Z4153⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z3324,(R u71 Z740 71)⟩,⟨Z1058,Z2274,Z3905,Z1058⟩,⟨Z1384,(R Z2591 u122 122),Z4057,Z1384⟩⟩⟩,⟨⟨⟨Z141,(R Z1473 u157 157),Z2661,Z4087⟩,⟨Z519,Z1787,(R u121 Z2943 121),Z519⟩,⟨Z790,(R u121 Z2096 121),Z3469,Z790⟩,⟨(R u71 Z1165 71),(R u126 Z2367 126),Z3961,(R u71 Z1165 71)⟩⟩,⟨⟨(R u66 Z290 66),Z1559,(R u37 Z2712 37),Z4116⟩,⟨Z579,Z1854,(R u128 (R u126 Z3198 126) 128),Z579⟩,⟨(R u26 Z882 26),(R Z2168 u122 122),Z3645,(R u26 Z882 26)⟩,⟨(R u84 Z1221 84),Z2421,Z4000,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z344 7),Z1590,(R u126 Z2790 126),Z4139⟩,⟨Z682,(R u37 Z1907 37),(R u128 (R u126 Z3301 126) 128),Z682⟩,⟨(R u84 Z1002 84),Z2253,Z3756,(R u84 Z1002 84)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R u121 Z2525 121),Z4035,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u26 Z459 26),Z1712,Z2857,(R Z4158 u56 56)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),Z3351,(R u71 Z748 71)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u37 Z2291 37),Z3927,(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1388 u92 92),Z2613,(R Z4061 u56 56),(R Z1388 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1797673 ok1797673)
