import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2479892 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691405347) (lf 486445941139456068) (lf 139649520484396)) (node (lf 10805715081) (lf 69823216672815) (lf 1957999) (lf 125357748158536)) (node (lf 14966841503) (lf 1794253) (lf 16577781943) (lf 14966841503)) (node (lf 468400752277372964) (lf 794697) (lf 14362402902) (lf 468400752277372964))) (node (node (lf 13221568645) (lf 531458844581576726) (lf 135805726941383) (lf 12214362166)) (node (lf 10537345157) (lf 141300197630113) (lf 16040730801) (lf 139652204838996)) (node (lf 123708011454609) (lf 15906611405) (lf 140204310257855) (lf 123708011454609)) (node (lf 8560118009301034107016) (lf 6510321693) (lf 10201194520) (lf 8560118009301034107016))) (node (node (lf 40134926016521) (lf 106115288703145) (lf 7047028777) (lf 14362001466)) (node (lf 47832447000599) (lf 55531042054213) (lf 811059) (lf 47832447000599)) (node (lf 95119098552483) (lf 123709085524113) (lf 3211535) (lf 95119098552483)) (node (lf 4228259887) (lf 140202833862875) (lf 13892812828) (lf 4228259887))) (node (node (lf 647185) (lf 4362510381) (lf 16846266603) (lf 1597519)) (node (lf 86871888846994) (lf 7896134315035445444742) (lf 16443547861) (lf 86871888846994)) (node (lf 8412526037914533249156) (lf 999917328870719638) (lf 10201653272) (lf 8412526037914533249156)) (node (lf 106114751783085) (lf 1153045214564941984) (lf 116559507521576) (lf 106114751783085)))) (node (node (node (lf 1597573) (lf 12148170899) (lf 9003074085041039229092) (lf 13087703092)) (node (lf 14027071633) (lf 140200686117047) (lf 17114718443) (lf 14362001487)) (node (lf 123705863954589) (lf 1794243) (lf 1007675) (lf 123705863954589)) (node (lf 97318121824421) (lf 14967087323) (lf 15436144742) (lf 97318121824421))) (node (node (lf 1351813) (lf 105015642742935) (lf 8781695141208057757862) (lf 13893025846)) (node (lf 14295441541) (lf 1153027620231053472) (lf 15906513073) (lf 139652339056726)) (node (lf 11476983971) (lf 778319) (lf 9445881521099733975230) (lf 11476983971)) (node (lf 128654538801323) (lf 123709890977949) (lf 123155503644696) (lf 128654538801323))) (node (node (lf 110512261111941) (lf 833265998702641304) (lf 15638257865) (lf 17046683706)) (node (lf 118208171548823) (lf 125907840344261) (lf 2007251) (lf 118208171548823)) (node (lf 125905692565667) (lf 14698586323) (lf 3309873) (lf 125905692565667)) (node (lf 16040468655) (lf 140202833862815) (lf 125354795368476) (lf 16040468655))) (node (node (lf 1187975) (lf 434221) (lf 1941613) (lf 14362001475)) (node (lf 10805813389) (lf 1044949476249747652) (lf 1040503) (lf 10805813389)) (node (lf 56628540153895) (lf 9076798001593970114710) (lf 12080701492) (lf 56628540153895)) (node (lf 12953460911) (lf 1859683) (lf 98967589650476) (lf 12953460911)))) (node (node (node (lf 1597587) (lf 1482805) (lf 9003074085041038983332) (lf 116560312827956)) (node (lf 1269907) (lf 140200551833759) (lf 140203773485287) (lf 15302516836)) (node (lf 106113677893785) (lf 1679437) (lf 139654822969562) (lf 106113677893785)) (node (lf 97318121824393) (lf 16846151899) (lf 94568200896536) (lf 97318121824393))) (node (node (lf 319495) (lf 9076626847213796245654) (lf 1908841) (lf 126456051843126)) (node (lf 14295670941) (lf 581699) (lf 1071986469257216176) (lf 139653412798566)) (node (lf 8338730055520019054755) (lf 1827023) (lf 17249067201) (lf 8338730055520019054755)) (node (lf 7315267629) (lf 1008927827197329612) (lf 92369446043676) (lf 7315267629))) (node (node (lf 110512261243017) (lf 4362559533) (lf 15638241449) (lf 13893107776)) (node (lf 6715326495144419672198) (lf 125908377182341) (lf 2023635) (lf 6715326495144419672198)) (node (lf 99517145063557) (lf 1744981) (lf 3244363) (lf 99517145063557)) (node (lf 12819226791) (lf 1843297) (lf 98967321215016) (lf 12819226791))) (node (node (lf 1302663) (lf 35738356244535) (lf 15906726117) (lf 15436636262)) (node (lf 10805829787) (lf 1044949476249747592) (lf 8523800663) (lf 10805829787)) (node (lf 127004935774371) (lf 5839167513) (lf 1597575) (lf 127004935774371)) (node (lf 12953460909) (lf 7181492323) (lf 13087637548) (lf 12953460909)))) (node (node (node (lf 2483101701) (lf 1098979476296319140) (lf 4353927054535982596134) (lf 126455917625396)) (node (lf 14295441555) (lf 4362592305) (lf 16040960233) (lf 117661971955796)) (node (lf 123708011454621) (lf 14027432077) (lf 572024230805094462) (lf 123708011454621)) (node (lf 8560118009301034123428) (lf 6510321755) (lf 105563317338136) (lf 8560118009301034123428))) (node (node (lf 1368199) (lf 101717107974297) (lf 7047274537) (lf 13422362682)) (node (lf 954862087519223940) (lf 1630403) (lf 974947) (lf 954862087519223940)) (node (lf 24741763391493) (lf 15101206733) (lf 3227907) (lf 24741763391493)) (node (lf 1062946280693907620) (lf 1826911) (lf 10469457948) (lf 1062946280693907620))) (node (node (lf 112711552966797) (lf 483381) (lf 7449976939) (lf 125357211287616)) (node (lf 88520954929289) (lf 1630279) (lf 2056371) (lf 88520954929289)) (node (lf 125906229502117) (lf 1761367) (lf 3211631) (lf 125906229502117)) (node (lf 26941189365801) (lf 123710025113761) (lf 11274838056) (lf 26941189365801))) (node (node (lf 927837191354318982) (lf 34638576148527) (lf 15906676909) (lf 13893173320)) (node (lf 10671579287) (lf 876623) (lf 17114783975) (lf 10671579287)) (node (lf 127005875364007) (lf 6510256201) (lf 1695879) (lf 127005875364007)) (node (lf 11879653521) (lf 15369789603) (lf 116559775957036) (lf 11879653521))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 486445941139456036) (lf 100067638165556)) (node (lf 11879456905) (lf 69823216672799) (lf 69826438324327) (lf 139651399532616)) (node (lf 53330676293663) (lf 1925325) (lf 16577650871) (lf 53330676293663)) (node (lf 468396903785332744) (lf 794649) (lf 15033491552) (lf 468396903785332744))) (node (node (lf 1155205) (lf 531454995955236886) (lf 131407143297191) (lf 13087719478)) (node (lf 12147990681) (lf 869299194036617376) (lf 17248919785) (lf 123159664394326)) (node (lf 7084274890716363292816) (lf 15906480269) (lf 140203773386943) (lf 7084274890716363292816)) (node (lf 96218878664867) (lf 6241820749) (lf 13892780056) (lf 96218878664867))) (node (node (lf 40134926082057) (lf 106115288703129) (lf 15638257893) (lf 15033172026)) (node (lf 100615582834835) (lf 55530236715013) (lf 549504032302579762) (lf 100615582834835)) (node (lf 99517145063587) (lf 14027399313) (lf 3293455) (lf 99517145063587)) (node (lf 7449600047) (lf 123710025195679) (lf 116558702215196) (lf 7449600047))) (node (node (lf 647199) (lf 532533) (lf 15906726059) (lf 1695939)) (node (lf 119857371898002) (lf 8486430125394151096454) (lf 16443547829) (lf 119857371898002)) (node (lf 1368103) (lf 1108007568553951382) (lf 10470088732) (lf 1368103)) (node (lf 11879702701) (lf 9445746397716005126304) (lf 117659019165736) (lf 11879702701)))) (node (node (node (lf 1204359) (lf 12282388643) (lf 8707908163813707907236) (lf 109963242962996)) (node (lf 7674638256168252833928) (lf 140200686117039) (lf 17114718439) (lf 14362992726)) (node (lf 106113677910169) (lf 1925315) (lf 8523833403) (lf 106113677910169)) (node (lf 92919941079177) (lf 14832853203) (lf 17046757502) (lf 92919941079177))) (node (node (lf 1613957) (lf 7010591510958326464662) (lf 9076843046387410583718) (lf 116560447045686)) (node (lf 14295670937) (lf 9445602264933327044768) (lf 17248886993) (lf 125359358771296)) (node (lf 12013854883) (lf 909391) (lf 9445881521099197104318) (lf 12013854883)) (node (lf 128654538793122) (lf 123709890928845) (lf 125354526933016) (lf 128654538793122))) (node (node (lf 92919001391241) (lf 864792845495894168) (lf 15638257833) (lf 13087801408)) (node (lf 118209782161559) (lf 125908377215173) (lf 2007219) (lf 118209782161559)) (node (lf 125906229436579) (lf 14295916691) (lf 3211591) (lf 125906229436579)) (node (lf 11745452199) (lf 140202699612375) (lf 126454307012636) (lf 11745452199))) (node (node (lf 1302673) (lf 434205) (lf 59930565189677) (lf 14362894422)) (node (lf 14832345229) (lf 936859236700815496) (lf 974951) (lf 14832345229)) (node (lf 56628540137507) (lf 6510272597) (lf 12214919222) (lf 56628540137507)) (node (lf 106114751766697) (lf 6913040483) (lf 100067101294636) (lf 106114751766697)))) (node (node (node (lf 1597603) (lf 3557179428) (lf 1892455) (lf 117659824472116)) (node (lf 12013723795) (lf 1144019871287591070) (lf 131407411994799) (lf 15436734566)) (node (lf 123705863938201) (lf 14027432133) (lf 8188166236) (lf 123705863938201)) (node (lf 128105521160359) (lf 14967070875) (lf 98966247473176) (lf 128105521160359))) (node (node (lf 581639) (lf 9076653869361651826838) (lf 7047274597) (lf 139650191573046)) (node (lf 14295670917) (lf 680003) (lf 1153052362329948336) (lf 14295670917)) (node (lf 1351717) (lf 1958095) (lf 141304358772929) (lf 1351717)) (node (lf 7315234853) (lf 1008927827197329564) (lf 94568469331996) (lf 7315234853))) (node (node (lf 6198790635083801870468) (lf 4362559517) (lf 128108474212521) (lf 116561118134336)) (node (lf 1253401) (lf 7822338331541218279556) (lf 2023603) (lf 1253401)) (node (lf 125906229469349) (lf 14832804051) (lf 3260747) (lf 125906229469349)) (node (lf 16040452263) (lf 436900847076114464) (lf 100066832859176) (lf 16040452263))) (node (node (lf 1433735) (lf 35738356211759) (lf 15906726061) (lf 17046683715)) (node (lf 10805829783) (lf 1044949476249731208) (lf 8523800631) (lf 10805829783)) (node (lf 100617059377319) (lf 794711) (lf 13422878792) (lf 100617059377319)) (node (lf 11879686289) (lf 6913024035) (lf 109962706092076) (lf 11879686289)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 4353900032388126785574) (lf 139650057355316)) (node (lf 12147990675) (lf 106115691389105) (lf 17248936173) (lf 123159530176596)) (node (lf 106113677861009) (lf 14832738501) (lf 572024230804963390) (lf 106113677861009)) (node (lf 8560081976655523119240) (lf 6241869909) (lf 10201096216) (lf 8560081976655523119240))) (node (node (lf 1630343) (lf 106115288719529) (lf 57731273269289) (lf 647226)) (node (lf 1237015) (lf 1728707) (lf 974899) (lf 1237015)) (node (lf 55528357437477) (lf 123709085556881) (lf 3252619) (lf 55528357437477)) (node (lf 8707655931444491223180) (lf 69825498701911) (lf 105563585773596) (lf 8707655931444491223180))) (node (node (lf 918820095555379332) (lf 3959791645) (lf 7449960547) (lf 126456722931776)) (node (lf 10805780617) (lf 56630687899719) (lf 1859795) (lf 10805780617)) (node (lf 125905692565637) (lf 52232641470487) (lf 3252619) (lf 125905692565637)) (node (lf 26941055115281) (lf 141302345474257) (lf 13087604776) (lf 26941055115281))) (node (node (lf 1187857) (lf 34638576148511) (lf 15906480301) (lf 116561655005256)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 17114783959) (lf 12819095707)) (node (lf 6715398561535624495238) (lf 794709) (lf 14227767303) (lf 6715398561535624495238)) (node (lf 12953460881) (lf 15772475619) (lf 117659287601196) (lf 12953460881))))) (node (node (node (node (lf 1204357) (lf 12282405043) (lf 486445941139210276) (lf 12080070708)) (node (lf 14026940553) (lf 106115691372719) (lf 13503516619794991923246) (lf 14227767375)) (node (lf 53330676293649) (lf 1794255) (lf 1040507) (lf 53330676293649)) (node (lf 468400752277372936) (lf 598041) (lf 15301640199) (lf 468400752277372936))) (node (node (lf 11074117765) (lf 531458844581478422) (lf 9076870068535266394310) (lf 109963377180726)) (node (lf 14295474329) (lf 1153027620231119024) (lf 15906709681) (lf 125358687682646)) (node (lf 11208532131) (lf 1695823) (lf 9445881521099734106334) (lf 11208532131)) (node (lf 129204361732267) (lf 6241820701) (lf 116558433779736) (lf 129204361732267))) (node (node (lf 92918464454789) (lf 101716973658265) (lf 128108608659657) (lf 15301640250)) (node (lf 118207768879251) (lf 55531042021381) (lf 2056437) (lf 118207768879251)) (node (lf 125905424130211) (lf 15101206673) (lf 3326223) (lf 125905424130211)) (node (lf 11879702695) (lf 140202833862871) (lf 117658213859356) (lf 11879702695))) (node (node (lf 647215) (lf 532525) (lf 16040943787) (lf 14227767363)) (node (lf 1286173) (lf 8486466157489704943750) (lf 16443416757) (lf 1286173)) (node (lf 30239321546787) (lf 1108003719927611542) (lf 11275395112) (lf 30239321546787)) (node (lf 106114751783081) (lf 1153045214564843680) (lf 125355600674856) (lf 106114751783081)))) (node (node (node (lf 1335431) (lf 12282388627) (lf 9003056068993060733092) (lf 12080242740)) (node (lf 1204243) (lf 140200686117023) (lf 16040911023) (lf 15034081376)) (node (lf 123705863954585) (lf 1925339) (lf 17114816747) (lf 123705863954585)) (node (lf 128104447402149) (lf 16846135515) (lf 85772107743256) (lf 128104447402149))) (node (node (lf 13221798021) (lf 9076653869361651925158) (lf 9076870068535266164902) (lf 117659958689846)) (node (lf 12147990661) (lf 1153027619828400288) (lf 1153052362330144976) (lf 139653010145376)) (node (lf 12013887651) (lf 1712335) (lf 9445881518900173848766) (lf 12013887651)) (node (lf 1417261) (lf 123709890928797) (lf 126454038577176) (lf 1417261))) (node (node (lf 110511187435657) (lf 4501284809600976371738) (lf 128108608430249) (lf 109964048269376)) (node (lf 118208171532435) (lf 117111478853765) (lf 2056439) (lf 118208171532435)) (node (lf 99517413531813) (lf 14698602707) (lf 3342663) (lf 99517413531813)) (node (lf 12819226795) (lf 140202699579551) (lf 139648446742556) (lf 12819226795))) (node (node (lf 1433745) (lf 368669) (lf 7315693613) (lf 15301640259)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 974935) (lf 990879889489084556)) (node (lf 56628540203047) (lf 5839167561) (lf 1105978) (lf 56628540203047)) (node (lf 11879686313) (lf 7181475939) (lf 11543199788) (lf 11879686313)))) (node (node (node (lf 873787397950718084) (lf 12416622771) (lf 61029808365607) (lf 123157382692916)) (node (lf 10537345171) (lf 1144019320927797406) (lf 140203773452463) (lf 17046683727)) (node (lf 106113677893777) (lf 14832771277) (lf 2089087) (lf 106113677893777)) (node (lf 97318121808009) (lf 9224371956933029675162) (lf 100065759117336) (lf 97318121808009))) (node (node (lf 1122439) (lf 9076653868811560468630) (lf 57731273498697) (lf 12885426234)) (node (lf 954848893111255172) (lf 811075) (lf 1153052362061512880) (lf 954848893111255172)) (node (lf 24741763391523) (lf 123709085556937) (lf 17248821441) (lf 24741763391523)) (node (lf 130304007577771) (lf 995415378645057692) (lf 98966515908636) (lf 130304007577771))) (node (node (lf 7379382255801213173892) (lf 532539) (lf 15638012073) (lf 117660629778496)) (node (lf 1677910025) (lf 8412634141899923931268) (lf 2056419) (lf 1677910025)) (node (lf 125905424130181) (lf 14295916741) (lf 3277151) (lf 125905424130181)) (node (lf 16040583343) (lf 123710025212113) (lf 11274764328) (lf 16040583343))) (node (node (lf 1695903) (lf 35738356211743) (lf 130307900350637) (lf 17047249022)) (node (lf 12819112095) (lf 647245) (lf 7986798647) (lf 12819112095)) (node (lf 127005875314855) (lf 712777) (lf 1695751) (lf 127005875314855)) (node (lf 106114751733905) (lf 15504023779) (lf 11543371820) (lf 106114751733905)))) (node (node (node (lf 1122437) (lf 279253416822489110) (lf 4353927054535982366758) (lf 12214288438)) (node (lf 14295474323) (lf 106115691389089) (lf 16040960209) (lf 125358553464916)) (node (lf 123705863905425) (lf 15906480325) (lf 140204578824415) (lf 123705863905425)) (node (lf 8560118005452542083208) (lf 6510321749) (lf 13087473688) (lf 8560118005452542083208))) (node (node (lf 1122313) (lf 106115288719513) (lf 7047258185) (lf 1695802)) (node (lf 30238247673875) (lf 1859779) (lf 1007715) (lf 30238247673875)) (node (lf 55528894308389) (lf 14027432081) (lf 3285391) (lf 55528894308389)) (node (lf 1062946280693907596) (lf 105784551419033653416149022) (lf 13087506460) (lf 1062946280693907596))) (node (node (lf 918828891648401540) (lf 483373) (lf 7449960491) (lf 139650862661696)) (node (lf 828750302635278472) (lf 98530627489893313900199942) (lf 1859763) (lf 828750302635278472)) (node (lf 125906229436549) (lf 52232641372183) (lf 3219847) (lf 125906229436549)) (node (lf 35737416572945) (lf 123709890896033) (lf 11274936360) (lf 35737416572945))) (node (node (lf 5435957257) (lf 69823216705591) (lf 130307497500845) (lf 117661166649416)) (node (lf 14966579355) (lf 1695949) (lf 17114783927) (lf 14966579355)) (node (lf 8486322024707295297670) (lf 696393) (lf 14228185172) (lf 8486322024707295297670)) (node (lf 3691421747) (lf 15504007331) (lf 125355869110316) (lf 3691421747))))) (node (node (node (node (lf 1335429) (lf 12148170915) (lf 9003074085041039229124) (lf 105565196386356)) (node (lf 11879587985) (lf 106115691372703) (lf 16040943847) (lf 14228774996)) (node (lf 106113677910173) (lf 1925327) (lf 1007707) (lf 106113677910173)) (node (lf 468400752277356552) (lf 1794139) (lf 15301927012) (lf 468400752277356552))) (node (node (lf 13221601413) (lf 105015777091751) (lf 9076870068535266394278) (lf 12214460470)) (node (lf 12147957893) (lf 1153027620231119008) (lf 17248919729) (lf 126458199326806)) (node (lf 11476967587) (lf 647239) (lf 9445881521099734106302) (lf 11476967587)) (node (lf 129204227498147) (lf 123709890978005) (lf 117657945423896) (lf 129204227498147))) (node (node (lf 110511187370117) (lf 106115288604825) (lf 128108608659625) (lf 15435874362)) (node (lf 100615985504407) (lf 117111747322053) (lf 2007267) (lf 100615985504407)) (node (lf 99517413499043) (lf 14430150867) (lf 3244315) (lf 99517413499043)) (node (lf 12819243183) (lf 123710025162911) (lf 123155772080156) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 532509) (lf 9224444023324234498218) (lf 14228676692)) (node (lf 10537361549) (lf 110514274869385) (lf 2023543) (lf 10537361549)) (node (lf 30239724216359) (lf 1108007568553853078) (lf 11543830572) (lf 30239724216359)) (node (lf 11879702697) (lf 1153045214430625952) (lf 139649252048936) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 819754100241744018) (lf 9003074083391570215076) (lf 13893009460)) (node (lf 5570224147) (lf 140200551833775) (lf 17114718383) (lf 15301640271)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 17114816731) (lf 123708011454623)) (node (lf 101716705222823) (lf 14967070931) (lf 92369177608216) (lf 101716705222823))) (node (node (lf 188423) (lf 9076653869361651925142) (lf 9076870067985174806694) (lf 125356540198966)) (node (lf 14295474309) (lf 565315) (lf 1153052362330144944) (lf 139653278580836)) (node (lf 15235113123) (lf 1695943) (lf 17249067233) (lf 15235113123)) (node (lf 3288703013) (lf 123709890863261) (lf 139648178307096) (lf 3288703013))) (node (node (lf 110512261177481) (lf 4362559541) (lf 15638241481) (lf 12885549120)) (node (lf 118209782145171) (lf 125908377247941) (lf 2023651) (lf 118209782145171)) (node (lf 125905692598437) (lf 14430134419) (lf 3195211) (lf 125905692598437)) (node (lf 16040452267) (lf 9371950412022486253726) (lf 94569274638376) (lf 16040452267))) (node (node (lf 1695889) (lf 1564735) (lf 7315497005) (lf 15302418532)) (node (lf 6375596055) (lf 1044945627757707400) (lf 974903) (lf 6375596055)) (node (lf 100616656707747) (lf 712789) (lf 12886007872) (lf 100616656707747)) (node (lf 106114751766673) (lf 6778806307) (lf 105564659515436) (lf 106114751766673)))) (node (node (node (lf 1089541) (lf 12416622757) (lf 4353927054535982596166) (lf 125356405981236)) (node (lf 12147957907) (lf 1581121) (lf 9372022478413690945710) (lf 17047347326)) (node (lf 123705863938193) (lf 15906513101) (lf 572024230805094494) (lf 123705863938193)) (node (lf 6789194545579406164104) (lf 1810525) (lf 10201022488) (lf 6789194545579406164104))) (node (node (lf 1237127) (lf 106115288719541) (lf 57731273498665) (lf 1597498)) (node (lf 954862087250788484) (lf 1614019) (lf 1153051262549885104) (lf 954862087250788484)) (node (lf 55528088969251) (lf 14027432137) (lf 3195139) (lf 55528088969251)) (node (lf 792728653582860428) (lf 1008927826794610844) (lf 100066027552796) (lf 792728653582860428))) (node (node (lf 95118293082253) (lf 3959857181) (lf 1049465172316979368) (lf 123158187999296)) (node (lf 10268893321) (lf 8412670172895966150788) (lf 2056403) (lf 10268893321)) (node (lf 99517413499013) (lf 1098999269653364932) (lf 3318163) (lf 99517413499013)) (node (lf 1450033) (lf 123710025212065) (lf 105564391079976) (lf 1450033))) (node (node (lf 1695919) (lf 69823350956087) (lf 15906676941) (lf 13422420040)) (node (lf 14966595743) (lf 745551) (lf 7986667575) (lf 14966595743)) (node (lf 127005875298467) (lf 712729) (lf 1105999) (lf 127005875298467)) (node (lf 12953460905) (lf 15772459235) (lf 13892943916) (lf 12953460905)))) (node (node (node (lf 11074084997) (lf 531458844581576742) (lf 131407143526599) (lf 105565330604086)) (node (lf 14295670931) (lf 141300197744817) (lf 16040960177) (lf 126458065109076)) (node (lf 123708011454617) (lf 13758931085) (lf 140204578693311) (lf 123708011454617)) (node (lf 8560118009301034123400) (lf 6510321741) (lf 109961363914776) (lf 8560118009301034123400))) (node (node (lf 22541666164741) (lf 101717107875993) (lf 7047258153) (lf 14227767354)) (node (lf 30238650343447) (lf 55530505183301) (lf 1007667) (lf 30238650343447)) (node (lf 55528088969221) (lf 15101206729) (lf 3350935) (lf 55528088969221)) (node (lf 1062946280693858444) (lf 123710025195735) (lf 109961632350236) (lf 1062946280693858444))) (node (node (lf 918828892453707908) (lf 483357) (lf 16040960235) (lf 13423370312)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 9224480056518695862450) (lf 10404368998033204142098)) (node (lf 6641602578041397330052) (lf 1108007568553951430) (lf 10200743943) (lf 6641602578041397330052)) (node (lf 11215908654132681342992) (lf 1153045214564942032) (lf 13892911144) (lf 11215908654132681342992))) (node (node (lf 10805715085) (lf 69823216705567) (lf 1067481769849749676) (lf 123158724870216)) (node (lf 14966579351) (lf 1679555) (lf 16577781975) (lf 14966579351)) (node (lf 1384489) (lf 696345) (lf 14362001415) (lf 1384489)) (node (lf 3959873587) (lf 1876069) (lf 126455380754476) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x169a359c2cb06ad 0x87a35ac3730706 0x1ade0b484190982 0x67a185c30b0029) (w 0xaa235cc44b02ea 0x156c2a846bb8232 0x156e00082fb0a72 0x429cc53b0a71)) (q (w 0x14dc2ae85408a77 0x100a35ec00100ce 0x1b061f586bf8276 0xf8a361c2410549) (w 0x95431c46c5868a 0x6f409381aa8d8f 0x13d435b46c9837e 0x11e40ac84088d6f))) (q (q (w 0x1b361a383688d97 0x1e2367c169043d 0xaa2368c10f0242 0x4a40be46d383e2) (w 0x1b5e13485f28dab 0x151236cc2590c71 0x144a29fc0670a7e 0x13041114545872e)) (q (w 0xd7a36dc4f50832 0xddc33e46dd868e 0xebc1d4830e8dbf 0x1b8e0b484188dc3) (w 0x52372c34706c5 0xee428b46e7841a 0x1bae1a383648dd3 0xbec2a0855d0a9d)))) (q (q (q (w 0x9f428d46ed80ce 0x1bc626e840c8ddf 0x175a379c1f70969 0x185a37ac243048a) (w 0x7dc25746f7889e 0x1bee08f80dc8df3 0x1aae32c811f0d55 0x1bf631b856d0029)) (q (w 0x1e237fc33f07cd 0xd5a380c57d0d0e 0x199c00a470389b6 0x53412081968ccf) (w 0x13ec1b1470583d6 0x1c2610382188e0f 0x1e2385c1430431 0x5cc0cf470d83ca))) (q (q (w 0xa14115470f83ca 0x71c07a80788e23 0x1c4e2698232838f 0x1c460b98711050a) (w 0x6dc0dc832300b5 0x1c5e0fe821e8e2b 0x5415b82b905dd 0xa2427e85268e33)) (q (w 0x1c760fe82128e37 0x1c7e0b7820b0461 0x1c8627082cb0819 0x1c8e0a681ed0341) (w 0x1c961a384fb06c9 0x682393c17300f1 0x1e2394c19f024a 0x17b2395c28b051a))))) (q (q (q (q (w 0xf9a127c261049e 0xeec28d4261866a 0x1b9e10586e68e5b 0x14a2397c27d0cb9) (w 0x17ba398c3c509f6 0x153c17d473384d2 0x1cde16f83688e6b 0x1e239cc2cb080d)) (q (w 0x9f4110473b878e 0x44c32b473d89e6 0x12fc28d46578222 0x116c20044bf8976) (w 0xfac201445988b2 0x32c16f836488b7 0x21c0e480788e7f 0x7ec0f480788393))) (q (q (w 0x11c16682ee83d3 0x11c41fb8406808f 0x1d0e0f380788e83 0xd7a3a2c0c700f1) (w 0x1e23a3c3bf069a 0xf2429647498202 0x13e425a81e9051a 0xb44206474b8916)) (q (w 0x10323a6c4e102aa 0x1d3e1fa82cb088a 0x6723a8c2cf06ad 0x91c155475382aa) (w 0x6023aac11b03ea 0x1b3a3abc43702d2 0x111421546cf89ea 0x1d661fa84ff05be)))) (q (q (q (w 0x8c406e801d0dcd 0x8416946e78196 0x674204840d063a 0x87a3a6c74d02aa) (w 0x154a13cc16704f2 0x65a29ec2fb0a7a 0x111c204455381b2 0x1ac627586b08eb7)) (q (w 0xbea3aec3eb0801 0x13bc31945518aa2 0x1d8606782308ebf 0x8623b1c4430811) (w 0x8b23b2c1530482 0x3f4071476782ea 0xf9c18983568ed3 0x105a3b5c4d7098a))) (q (q (w 0x1504033476d87d6 0x1dbe24084b28a83 0x7be0f781e100f1 0x1dc606084f70441) (w 0x1c723aec2c10eb9 0x2f435e4773827a 0x138c3b246bd817e 0x10941fd830e8ecb)) (q (w 0x10ba3bac2df0e8e 0x98c32e477789b6 0x1dee12c86488ef3 0x20400e80db00a9) (w 0x1c4611d871081b7 0x1df627c848b0849 0x146a3bfc26f043d 0x13c0cf47818a0a)))))) (q (q (q (q (q (w 0x1e1612c86348f07 0xaaa3c3c56d00f1 0x1243a9478983ee 0xedc18083b28093) (w 0xede22784068767 0x104620884c70815 0x1d4e199832d0969 0x14aa3c5c2590ba9)) (q (w 0x1e2295c52d099a 0xa4403c452d8192 0x7d43864291851e 0x1cac1e4852a8e1b) (w 0x1cac295478d83d2 0xadc15c82e88f1f 0x1e4e26b85248f23 0x1d2c1a283d50f1d))) (q (q (w 0x10b23a5c48b0a66 0x12b23c7c0390076 0xbf4196830708fe 0x13e4299878f0e96) (w 0xcbc3be47958916 0x1e3c3ca874b07ea 0x1d2e27c848b0892 0x14ac3bec26f0d9d)) (q (w 0xcc431485df0d26 0xa1403c478f8666 0xc541744795850e 0x14b41b347978636) (w 0xc3c1ea83410926 0x1d1c3cb82f10eea 0x1ac2249c4ff05be 0xe241af452d89d2)))) (q (q (q (w 0xb7c3cb83b10716 0x120428c46b189fe 0x47c1d9474784de 0x117c18743b38222) (w 0x1dd625a84b70642 0xd9c02681790e75 0x32c249823d0dce 0x11241d986b105be)) (q (w 0x162c2d786a90c66 0x13bc29686970cea 0x124e27384e909da 0x8bc11680c70e4d) (w 0x1ac606583628a5b 0x102e0a783f50815 0x12ca373c1630efd 0xf92393c48908e6))) (q (q (w 0xcfc19885c10232 0xed607283b48e77 0x1cee17e83050e76 0x173c2fe813d08b5) (w 0x10c422a844f08d2 0x17dc2f887750966 0x1dfc0fd878c8eff 0x17c41d486e10912)) (q (w 0x1dfe19f85f70ace 0x1e36224848b0969 0x18de31b86e10b71 0x1c9c370c25904d6) (w 0x1cec29a833f03e2 0x16ca3ccc53506a2 0x1d2c2ff877f04d6 0xaa23a5c5350f32))))) (q (q (q (q (w 0x1dcc2fe477f84de 0x1dd422a844f0b9e 0xf941c483c703d2 0xdfc2fd85910766) (w 0x159c2fb85eb06de 0xcfc29a83510be2 0xb5e15b82d68b9f 0x115425b84730dc1)) (q (w 0x14d419f81f10e76 0x1e443ba45fd86a2 0x9bc3c086488dc3 0xf941dc82590552) (w 0x14d406983b30926 0x12ca1d9c1f1067e 0x14d4156449388f6 0x16e23bac1f10e77))) (q (q (w 0x1e66135879184b2 0x84412487750232 0x1d2c2e785fd0766 0x13bc31643b386a2) (w 0xc141d845cf89da 0xdbc35145fd85fa 0x7f4367462d86f6 0x9641bd86428d47)) (q (w 0x17b21d9c3b30e97 0xdfc2d4477584b2 0x13a43af479b86f6 0x1e7623485128ebf) (w 0xd9a3cfc35d0835 0xd9a3d0c4ff05be 0x1bea1b0c36109a2 0xa521b3c037006a)))) (q (q (q (w 0x1e1237dc06d00d6 0x10421d9c2690766 0x19fa3d1c479029e 0x12ba33fc37d06f6) (w 0x18723d2c5310916 0xdf436c47a784b2 0x92415643b38766 0x4ae09584de8db3)) (q (w 0x12ca208c4790821 0x1e523d4c3150642 0x8f415180dd009a 0x1e6c33f80cb0cae) (w 0xd442fe837b0c5a 0x15b2316c3b30f0a 0x7c4316465784b2 0x6f2316c7850cae))) (q (q (w 0x15c1a284b308ca 0x18dc3ca853508e6 0x964072863d0ada 0x15b429a86ba8adb) (w 0x18de31e87868adb 0x15b233fc0cb06c1 0xecc316878503e2 0x162c27e82348767)) (q (w 0x169a11ac0370072 0x1e622b6c36f06fe 0x8f415343b38766 0x9a41d987748c5b) (w 0x153c2ae85588767 0x151a17dc2fb090a 0x37e06f80010a72 0x78e0f981e300f1))))))) (q (q (q (q (q (q (w 0x100a242c5050a25 0x21c0e345398982 0x151e12c8642838f 0x18e2160c2c10809) (w 0x96429a86ff06fa 0x153e3c283b30e96 0x6e22acc39d0a25 0x5a40c141a7834e)) (q (w 0x1d2e12c863c8d77 0x6da3c2c4690ab1 0x14dc00047878356 0x14de06082228003) (w 0x1c014830d0f0d 0x3b404880b701c6 0xa14143879500ae 0x38e29a86fe816f))) (q (q (w 0x1e1e27f82df0849 0x14cc3d5c3c507c1 0x10661f584188f5b 0x1ebe14485310555) (w 0xb8a06dc03501b5 0xccc24b42e38572 0xb8615c82e0892f 0xf3a172c2b905c9)) (q (w 0xadc16a43cf8662 0x5f601c817c85ab 0x1b520bdc03902f5 0xdc06846d58396) (w 0x15601a805481a3 0xb4a029c03500a5 0x13843a742d3856e 0x72619981c88e9f)))) (q (q (q (w 0xb72365c4e30d95 0xca41de42dd8066 0x1c3e11d870e877b 0x116a39ec1ff0e79) (w 0x47c071445b8866 0x102e223840a81c7 0x1b023b5c3ab0ed5 0xcac17d46c1886e)) (q (w 0x1d36004874c85f7 0x1b8235ec02f0d79 0x8fc29646e18ea6 0x19e2a180668a5b) (w 0x1cd2000c55d0001 0x155c03345438aba 0xaf615e801480cf 0x5215bc2b70029))) (q (q (w 0xaec00a42ff85fe 0xae615c80148577 0x52184c3090029 0x198c00a45578cc2) (w 0x197e32f80148abb 0x522f8c5f10029 0x19d400a45db8bb6 0x198e33780148cc3)) (q (w 0x522dec5bd0029 0x19ac00a466f8ce2 0x182630480148cd7 0x52325c64b0029) (w 0x167400a46238c46 0x46008830e802b 0xc3a004c009061d 0x15c418740138026))))) (q (q (q (q (w 0xc9c15882dc861f 0x15762bc855c85bb 0xb82171c32f05c5 0xcbc17242e1865e) (w 0x15c601c86d485cb 0x155a15cc03b0571 0x15e418745578aee 0x15de2b9865e861f)) (q (w 0x176a2bcc5670be1 0x162c33045658aca 0x161e2c386628b3b 0x19ba2b1c5630b79) (w 0x160433545898b12 0x15f62be86668b7b 0x192a2edc5690c11 0x15ac31145f18ade))) (q (q (w 0x562b080148c13 0x11e4009800902c1 0x5860de81b708e6 0x10b2311c0110af9) (w 0x882214c429099e 0x114045442d83fa 0x133e27086b2808b 0x22e02683430115)) (q (w 0x192e27083f709bd 0xd841b184ff05c5 0xdd41c285a68cbf 0x198436f859e8cc3) (w 0x16bc1c286828cc3 0x199e1b9868a8cc7 0x19ae00a83770b79 0x87a333c6670d19)))) (q (q (q (w 0xc74169466f89e6 0x60a338c40d0812 0x1af209ac165026a 0x15541de467582ca) (w 0x15560b38674877b 0x158a311c0130c45 0x1bf233ac0130022 0x862359c0130022)) (q (w 0x17c236ac207028e 0x1b7e00980110012 0x4c00880090bb5 0x1ec601f81828e6b) (w 0x1aca3bbc77706d1 0xfac20d46b38012 0x106e27a8169086e 0x862396c4f10e59))) (q (q (w 0x4ec2fd47b3840a 0x142c39647b58d4a 0x2400886088f6f 0x1cd23dcc6290026) (w 0x10dc20147358c1e 0x2433a47bb87d6 0x1ef621786928ceb 0x188a36fc6510dbd)) (q (w 0x58c21346238012 0x1efe201818107d2 0x146a164c2c9076d 0xa1c0f4427f84fe) (w 0x4c0088564876f 0x120421347c18012 0x1f062ef87c08f87 0xace15982b50985)))))) (q (q (q (q (q (w 0xca619583290a2d 0x9fe28580ef04fd 0x1f1615d82bd09bd 0xace15981ff0c41) (w 0x612310c0430305 0x1bf200cc1810032 0x8dc10c47c7815a 0x4dc20147c9840a)) (q (w 0xa0c14085408f97 0xa0e27786028503 0x15063cd87ab0ad9 0x1a6a311c6870c45) (w 0x1eae1c1867b0dfe 0x61a13dc27b0441 0x103a01fc03f027e 0x1554110418787f2))) (q (q (w 0xedc1534555843e 0x1cda1dbc237055a 0x1614376473789fe 0x1f2a3e6c68f0cda) (w 0x82430447cb87de 0x15e404d85b28f9f 0x8640ae81590296 0x19ea2bcc237040a)) (q (w 0x138c2bc47d1870a 0x77e2a481de8af3 0x1462126c27d0499 0x954329454984fa) (w 0x1f560ff86ce8fa7 0x1f4c29a83830d35 0x96430347d786fe 0x96430847d984aa)))) (q (q (q (w 0x1f7612a85988fb7 0x8623efc5350f35 0x1f8e27187e182b2 0x164a3efc7df0fb9) (w 0x1f7c2d247e584b2 0x81c3e347d78fae 0x109a3e3c2190412 0x1f7e28083fd02ee)) (q (w 0xdfc2cb47e78892 0x1f5c3f5c63f0fd3 0x1fb61bf863e8faf 0xfbe2a883ef0a75) (w 0x14ee244850d0a49 0x9ee0ff80bf04f5 0x15f213cc1ff04f1 0x1eaa2a8c0ad0136))) (q (q (w 0x1eae3eb837f070a 0xaaa3f7c4e90ddd 0x140c3ca822d038a 0x1fbc2ca8237040a) (w 0xee41e3834100f2 0xf9c1f0859f0b5e 0xdf43cd856d0a82 0x15842d285a30fba)) (q (w 0x150628487d70f56 0xaa415680b70491 0x15a430785b503e2 0x1f6412e82590bd2) (w 0x2de12f87d70a82 0x1faa2a0c3ed0d7d 0xfd436540b7816e 0x1ab437f86828f57))))) (q (q (q (q (w 0x16dc05686088d5b 0x56437887e08dff 0x1afe23686be8de3 0x6123ebc1f10559) (w 0xcf424947dd82d2 0x30411241f383e6 0x8041018000867b 0x81411c82308403)) (q (w 0x11ae23585408927 0x8b411781790e89 0xf822a0c23d0f2a 0xb523a2c3a70782) (w 0x7e43a142d58056 0x42a582dc83f3 0x98c12a86048e87 0x1fae284861c8fc3))) (q (q (w 0x1fbe05d83b90cbd 0x18e23f8c3f50855 0x7d4156436d86da 0x1fd601682d28fe7) (w 0xd823ddc13d0f75 0xd1c1ab47f78176 0x1fd63fa84068ff3 0x144a3fdc1ef0549)) (q (w 0x118c0d547fd897a 0x672231c1bf036e 0x1fea3ffc01d0052 0x1fee08a81070f2a) (w 0x1c5e13b84f30e2d 0x200610382090df9 0x1f1a39cc4e10e71 0x18142dc824102a6)))) (q (q (q (w 0xb4a3e3c26904da 0x6fc01384e1063e 0x11e40a7840b0812 0x138c302440b87ea) (w 0x1e23e3c2690f8e 0xfec2134803820e 0x9040cc4805890e 0xfec3c3480783ee)) (q (w 0x4544014809890e 0x1eae22187aa9007 0x202e11f80c701b9 0x125624a828b0a4d) (w 0x1502406c4890e35 0x13e424a45418a02 0x32c28186ea892b 0x1e40638232901f))) (q (q (w 0x91c0fa81e50f2a 0x8ce1f683ee83eb 0x1f120d3c473034d 0x44004830f041e) (w 0x52c384420f8026 0x1e4c1b443ef89c6 0xcbc198833309f6 0x1d403b82948e13)) (q (w 0x7340e881308f27 0x74612f85cc8263 0x1c4c11546498c92 0x17062e086748457) (w 0x5540a282b90855 0x8343b0414587ea 0x664041819c8ceb 0x1c4e10582b88107)))))))) (q (q (q (q (q (q (q (w 0x8c2010c02105ad 0x14a23b0c20b02ee 0x682408c3c10a1e 0xcc4292481380a2) (w 0x123c29348158666 0x27c15b48178516 0x81c385481986ae 0x96412e85e88e17)) (q (w 0x66400f819e9037 0x5cc147822c803f 0xdc01c8230851f 0xa9414588028463) (w 0xb0c2ad481d855a 0xfd40be42bf857e 0xac0d0840d038a 0x156e003801d0ffe))) (q (q (w 0x20e04180550339 0x1fc20cec03b05c1 0x2742ed42e1888e 0x114c02447f1815e) (w 0x5d428082e08093 0x4c008859c8fff 0xeac009481f8d2e 0x9c43ea4821874e)) (q (w 0x209604280529047 0x207e34b8009103d 0xb92171c03b05c5 0x18f435942e58076) (w 0x154605885508d67 0x19d2404c4491011 0x11dc16446758a06 0x1d8e1fa87628593)))) (q (q (q (w 0x205a147c4fd051d 0x10d43ae48178a62 0x1bc627186f0886b 0x5123aec25d0f8d) (w 0x1243a64145888e 0x102e221840a8093 0xcf23a6c4e51031 0xabc15f433d89ee)) (q (w 0xcbc1998428855f 0x143428786b2857f 0x1cfe281873e89ef 0x1f0a205c1ed0815) (w 0x5a411147c382c6 0x1b3a3e3c1fd09ea 0x8f411744bf897e 0x209e21b86be9033))) (q (q (w 0x187412c86ff0c05 0x16003800501ca 0x2bc30183b30c55 0xeca414c297015a) (w 0x2743158603052e 0x6fc09386090136 0x20a40f880eb037a 0x20a6234854481d7)) (q (w 0x20ae04d81470c11 0x3ae07587eb1051 0x18723f5c4710811 0x20b62f5882984ba) (w 0x7ec39540eb81d6 0x17aa417c2ad054e 0x70c28b483184ba 0x81c3e741c38a36))))) (q (q (q (q (w 0x20bc08381e88f9f 0x2da419c531103a 0x20d607580b10146 0x156241bc2590c05) (w 0x1d241ca483988da 0x131c26284c90262 0x20d2098c2a30432 0x1ee409887498482)) (q (w 0x1f3c4158609034e 0x8c02c80570136 0x7c42b5862901da 0x6da075c82d01d6) (w 0x1e4073882b039a 0x20cc15186fb01f6 0x18a407580050e92 0x20dc41681f10ad6))) (q (q (w 0xc5c25740e78c3a 0x3a40db40eb896a 0x97400285eb1056 0x7a430e82590c06) (w 0x39c2b58629020e 0x1bfc0d18830800b 0x96430180050136 0x18a42b5880301ca)) (q (w 0x205a002c61d01ce 0x9f433740e789b2 0x4c623e801281f7 0x5860de847b02c1) (w 0x1cb2098c4750261 0x12e410f43178a0a 0xecc32944758982 0x89425d821c88fb)))) (q (q (q (w 0x89612a863c843b 0x115425180db0fad 0x12e640382410e0a 0xab408c811f0169) (w 0x1a1c2ac868d0a6a 0x3ea05ac21909ca 0xcf434540fb83fe 0xccc295870904de)) (q (w 0x177c31481690662 0x5a407d86970a62 0x8dc2d180d10c52 0x142403a80b50486) (w 0x96430784b90bbe 0x47c346407588d2 0xaa43b887b70b46 0x1a5c3c981ff04fa))) (q (q (w 0x13fc27c86290d16 0xafc21784a30a02 0x89432880750d26 0x49c094812f036a) (w 0x6a40078007025a 0xc1c199863d0356 0x1dda03ac32f00ee 0x13e440a40b589fe)) (q (w 0x4b605885c0824f 0xbf413182670c1e 0x4be3438305060e 0x1b320d4c0af0ab9) (w 0x4ba0d5c68b09fe 0x4be22a8679086a 0x2f610180bd0445 0x14a0dac0b30ab9)))))) (q (q (q (q (q (w 0x2c4343401d803a 0x4641f142038b82 0x9b41cb855d8b82 0xcb419882fd0a26) (w 0x17ae2828305060e 0x201a337c44b057d 0x1d4a366c45102a6 0x17da0c7c193031e)) (q (w 0x1d7423f419384ca 0x1bee2fb830705fa 0x177c37d81930ca1 0x1bfe12c86b28df7) (w 0x1a34058839d0d0d 0x9542e086510a6a 0x18f4284851304be 0x11a4182830705fa))) (q (q (w 0x1b72384c74b0c1e 0x1d2634586870a06 0x13943d9870b02f9 0x63c03b84350d0e) (w 0x19e42258693031a 0xccc19684b508aa 0x1d2c307418f83da 0x177c2348709031e)) (q (w 0x63e37d84790d22 0xc1c17e85090d65 0x9543594435860a 0x201c3a9c6510e13) (w 0xbf4251874b0c1e 0x4cc0c78305060e 0x4bc25a474b8bbe 0x4be0f68333065a)))) (q (q (q (w 0x12e437fc6ff0c1d 0x4cc3a5812f0ca2 0x11a418382fd08b6 0x11e4348866f0d26) (w 0x177c37d8305031e 0x63e33f8666825f 0x12e62fb825d0c79 0xbf4384466788f2)) (q (w 0x19be1828651060e 0x19fe25a81f108fd 0x19fa37dc45b0d21 0xc1c19682fd0666) (w 0x1d2e0b480fa8cff 0x183c28983a10259 0xc1c17e86fb027a 0x14142ac8687060a))) (q (q (w 0x1c52096c6910d1a 0x1f240bd80070162 0x4cc09e860f09ca 0x1be0bf807700de) (w 0x18a403bc0fb0d65 0x58c182830705fa 0xfa420146fb857e 0x1bc37d8501084a)) (q (w 0x1a1c0968693057e 0x1a3423f85050ab2 0x129c29885350d2e 0x1a4421f866f0cfe) (w 0xc1c17e83330cce 0x4bc03a8469065e 0x170404681a8825b 0xfb41d08399055e))))) (q (q (q (q (w 0x1f2c20184050a26 0x1a342ac868700de 0xc94182830705fa 0xf7a037c6790aea) (w 0xcc40d4c513072e 0x10d40378435065a 0x1f24307406f82ee 0x131c2018133027a)) (q (w 0x1404037842f07d2 0x10c419783330892 0x4cc27287c880df 0xabe3dd845b0c1e) (w 0x10d434685590d0e 0x1f5c08c85c0857f 0x1a1c30783a5046e 0xafc15787bb0a26))) (q (q (w 0xbf421a806f0d26 0x6a2037c305060e 0x6a619683310a0a 0x18a43c781ff0c79) (w 0xe841ce8202855f 0xbf40d485130d1a 0x1a5c2828305060e 0x1a4c3dd860f055e)) (q (w 0x1a320d4c69102fe 0xbf42ac83a50aba 0xc14183832d0662 0xcc41ef4203872e) (w 0x2ec0d542bf865a 0x18f413e873d062e 0x80c34382bf0d1a 0xcc42828513072e)))) (q (q (q (w 0x128c0378629065e 0x11a403a812f094a 0x58c21741ab825a 0x7fc101c21f09aa) (w 0x13e431e826f102a 0x6a40d586970a56 0x13bc19783310666 0xbf423f806f0c52)) (q (w 0x12942518691060e 0x11a403a812f025a 0x1d60d6847e80df 0x1aca037c06f0cdd) (w 0x199c037412d84ba 0xcbc198818e80df 0x12cc0f884b8825f 0xcb4199812f0a6a))) (q (q (w 0xdfc3a4412f80de 0x168c197833106ee 0x1a4a097c651025e 0x58c05d868b016a) (w 0x3ec39e87b70d9e 0xcbc198833304fa 0x9bc10140b583fe 0x14ac15784f9102a)) (q (w 0x7fc05a86970a62 0x5fc19783310666 0x170205ac62909de 0x2d4359418f8146) (w 0x1944182830705fa 0xbf403b40b5825e 0x1a5a03bc305060e 0x1a4c0b48077055e))))))) (q (q (q (q (q (q (w 0x14d4314817f0886 0x49c2f586968353 0x11b409d87570d26 0x14d431481a90d22) (w 0x49e0f885f703ae 0xccc0b181690f79 0x6a626684d5065e 0x13dc13781ff043d)) (q (w 0x6a403b86970a56 0xcc417e8333024e 0x12cc29a862909de 0x4bc05a868d0a6a) (w 0x1944037832d0666 0x27c38581b480ef 0x1a1c37f824109ca 0xc1418382fd06f2))) (q (q (w 0x14d434685df0ca2 0x11540fb86790966 0xccc32880770bbe 0x87203bc06f065a) (w 0x41429f40b582d2 0x1de1128076820b 0xc1c17e8267031d 0x183c0f88651060a)) (q (w 0x12c40f8865104c6 0x1dc037832d0666 0x183c136818e824f 0xc1418382fd04d2) (w 0xda2093c1270bee 0x14d4337412f89ae 0xcb41998077095a 0x17f405b418f80de)))) (q (q (q (w 0x183c13685c10162 0x19440fb82a104d2 0xc1c17e85f70326 0x7c43a94193860a) (w 0x64c182830705fa 0x1dc25684b1031e 0x49c199832d00de 0x1de094817a80df)) (q (w 0x84a040c08100a5 0xba2093c13d0976 0x1240414129859a 0xd5a041c3f5028a) (w 0x111c04141458056 0x9ac13185ba8107 0x64e1318732831f 0x6a61fa84790e71))) (q (q (w 0x1b4203cc06f00f1 0x1bc0f441ab80de 0x78e03781e2836b 0x1caa0f4c06f0a59) (w 0x1bc148420380de 0x71e03781c6844b 0x4a148c06f0f29 0x1bc0f7401380de)) (q (w 0x46037801083df 0xeda004c06f0011 0x1bc0fc42a180de 0xabe037854083f3) (w 0x1fea15fc06f1005 0x1bc10742fd80de 0x7d603781f4841f 0x20ba182c06f1041))))) (q (q (q (q (w 0x1bc40e430780de 0x5860378160862f 0x1c32098c06f0261 0x122c213406f80de) (w 0xcb6092817a864b 0xcbe01b80390455 0xcc601b803b06c9 0x18d2199c0130aed)) (q (w 0x84413183698fb2 0x122c22484ac873b 0x7ec1a186e08743 0x10d61fc84de876f) (w 0x1dea251c1270d5d 0x122c38d44a789d2 0x96432044b98a62 0x4400982b68977))) (q (q (w 0xb44167830f098f 0xc3e25c85ce859f 0x151a266c2590c8d 0x96432244f78706) (w 0x150612c863e8a5b 0x2400880130b79 0x1c6c40884910abb 0x139c2e786a70512)) (q (w 0x15d629984ed09d6 0x83a2d1c17900f1 0x1eb43a2864b0756 0xa2c06881ab0126) (w 0x14cc3988289051a 0xf14383833109c2 0x6742d1842e8127 0x9841e4851d0676)))) (q (q (q (w 0x83e26a83e107ce 0x14cc398830f0d4d 0x24a130c4ed09d6 0x129a049c62b068e) (w 0x9861ce84f704c2 0xf140d586c500f1 0xa3414585cf0ad6 0x129c29982610512)) (q (w 0x986277839d09ee 0x15d4187c3ab0d31 0xa24049433189da 0x9841d983310e62) (w 0xa5c069821109ce 0xe7427b84a70a66 0x464107409389de 0x14cc273826b0b8a))) (q (q (w 0x1a9c2e7839d09ee 0x143c286855d09d6 0x83e27684a70126 0x8d410783b3061d) (w 0xa5c27485cf0aba 0x136427684f7073a 0x129c049850f0a1a 0x13ac24584cc841f)) (q (w 0x14cc10783c50a56 0x83e1ce84f7094e 0x8d61e2848b0a55 0xcec31583b307c5) (w 0x1ee403c81ab0ed6 0xa24146828b0ad6 0x1434287820f0a3e 0x129c29984ef0126)))))) (q (q (q (q (q (w 0x24e27b839d052e 0x83e04984e90945 0x49e27681270d49 0x83c2998093046a) (w 0x13ac26684f7073a 0x6ac3628202846b 0x13bc2e7856b078a 0x14cc11a82890516)) (q (w 0x6ae1ce84f7041e 0x2400882b90db9 0x1a7a11ac3ab060a 0x14ac28682350916) (w 0x204409383c50e62 0xecc275853309ce 0x12442924127852e 0xf141d382350a1a))) (q (q (w 0xa242e786310c56 0x13ac27783b3024e 0x24c10785330356 0xe7414b84e709ee) (w 0x83438940938f16 0x6ae167840c824f 0x8360ba812705c1 0x5d4215801f024d)) (q (w 0x136425c401f89ba 0x5d4144823b045a 0x16da049c09309ce 0x9ac0498127800a) (w 0x24e277839d094e 0x24c107c4eb0999 0x8d61bf87d08127 0x122130c0950be1)))) (q (q (q (w 0x13403c4049888e 0x8c411281e8809b 0x8960bb842a83d3 0x2400880130b0d) (w 0xc16008801485c3 0xc3e28783cb0a49 0xcc608d810b00f1 0xc120fac17503e9)) (q (w 0x1032182c0090026 0x9642cb402b8056 0x129a049c0930677 0x206426c839d0972) (w 0x13b427384bb0196 0x129c1ce82890126 0x13bc13581268127 0x832049c093073a))) (q (q (w 0x132c26e81750092 0x83605482b88093 0x24c1074447901e 0x83e1fe82248127) (w 0x89604a80a10af9 0x70e0e182fb0a2d 0x93c30282510bd1 0x9462808760849f)) (q (w 0x1462112c0a50449 0x99c2e644a38a0a 0x12e61338562894f 0x12ee04b80a70be1) (w 0x132265c25f0c69 0xb6c2df4035806a 0x2860508260809b 0x9860a181510b79))))) (q (q (q (q (w 0x13de0a181510af9 0x18fa28fc0a70b39 0x113c174457584aa 0xfac41345878596) (w 0x16fe1bd86528b47 0x177e22a834305e1 0x1822106c0990419 0x52c2b245eb82ba)) (q (w 0x9942f645f782ba 0x97431a45fd84aa 0x11d43cf46098bde 0x5a421c84bf016a) (w 0x18a605186068c1f 0x8722f5c14b0bd5 0x412018c02f0062 0xe7431441038206))) (q (q (w 0x5a420c41058b76 0x1b6c16c87f6843b 0x18a60b48439083a 0x1db2318c7ef0a35) (w 0xb543fc463d8866 0x192e05285b485ab 0x130c38b84150a31 0x1e0220ac1fd04ee)) (q (w 0x9dc20a842d06b6 0x25c28f435b8a0a 0x10b6122870b082b 0x169228fc0a30b99) (w 0x1b22328c3830f36 0x9542cb41cf839e 0xd3c06783628ccf 0x19be23c84b6819f)))) (q (q (q (w 0x1462169c02705a5 0x1d9a33cc0fb0f86 0x54c2fb467f8a02 0xac415a84168bef) (w 0x1a2e05185ca8d0f 0xcca346c0430309 0x16e2199c0110012 0x1a4612a87e10146)) (q (w 0x1da349c2050f9d 0x140410740778396 0x83e27d830e8397 0x33a187c3d10ca1) (w 0x110c0d440cf8a06 0x12626980488353 0xc1a2efc04f0bbd 0x134c00f43078a62))) (q (q (w 0x7d628081f4803f 0x8720f4c23f03d1 0x5fc05b421d886e 0x5560aa855a816f) (w 0xd6a119c2b50465 0x99c34842b589e2 0x10de278860e86b7 0x8720f4c4fd03d1)) (q (w 0x13d4314421d89ea 0x13c601a82ea89a7 0x199a015c02b0ce1 0x9542dc455b86b6) (w 0x2cc04f80148c1f 0xb601682b68c53 0x110c3b184070396 0x7e439441cb87ea))))))))) (q (q (q (q (q (q (q (q (w 0xfdc3f5465188aa 0x1a9e05985628d2f 0x1cf20a2c1450e99 0x19e2318c50b0c62) (w 0x11dc203467989e6 0x1b460ff87708d8b 0xbbc17480850039 0x5ac35e401d8596)) (q (w 0x21610f822102da 0x520b5c0510e45 0x5aa0b6c00b0006 0x10220b5c24508aa) (w 0xc7c16944098fea 0xca6282832885a7 0x1a24334857f0dd9 0x11dc22784ac8aff))) (q (q (w 0xbb602782ec8cd3 0x100a162c2c50801 0x30405a44018ffa 0x4c6098840e8ddb) (w 0x1b12307c2670c1d 0x8dc11642cf859e 0x97432246c5840a 0x17f62fe86088df7)) (q (w 0x1d3c0a5815d0571 0x19be228866e8c13 0x11fe180830d08fd 0x1632192c4f90649) (w 0xd0c25a46ff8162 0x1c362a885c28e0f 0x1522346c43b0d19 0x9f431845498a16)))) (q (q (q (w 0x196c36086588c63 0x97c2da47138bae 0xb3416384c68e2b 0x131e08d82ac859b) (w 0x3161a780c506c9 0x7e225801f0cfd 0xb5e013831f05ad 0x83218fc3930ed1)) (q (w 0x140c065880f0e3e 0xfd43ad420d847e 0xe740588606869f 0x4c415d43658b7e) (w 0x4c627084db0696 0xe4e23884770011 0x16fe34582670cb5 0x1a7c13380b10b95))) (q (q (w 0x196c2df85ad06fe 0xd241aa81308b7f 0xd5612f86468263 0x162212dc25b0c8d) (w 0xa1c03745898166 0x1622323c2ad054e 0x96c2e54589813e 0x162436a80b10bfe)) (q (w 0xd542e5425b89ca 0xd5405185ac86ab 0x172e08c873a8b13 0x1a7a2c4c37f0b11) (w 0xd5212dc58904b6 0x16b41bf869f0162 0x121212dc25b0486 0x16261cb835588d2))))) (q (q (q (q (w 0x10fc236813b0801 0x16b628586ee8803 0x141e28383990a25 0x7a212dc25b0b7d) (w 0x13f43aa833101ce 0x8ec0fb85310f5e 0x16fe28186b083d3 0x96e12d84cd0c31)) (q (w 0x1c02048c091063d 0x158a266c3b3075a 0x1a431b45ff84d6 0x12e230cc07300e2) (w 0x17c41bf87010162 0x124c118816d046e 0xc01b800b0d26 0x1c40348039001a))) (q (q (w 0x15a2118c56b00e6 0x1864118849384b2 0x196e12f85628463 0x186400680030016) (w 0x186411b84928d17 0x9742b344938ad6 0x1cb42c185cb03e2 0x9bc34585030b02)) (q (w 0xdc01c84930456 0x186427e858b0a16 0x158a01cc56b0462 0xdfc12987010162) (w 0x195c2b4823902da 0x2c00185f100d2 0xe4149832f001a 0x186411884fd00e2)))) (q (q (q (w 0x38a01cc56b00e6 0x90c2b480b9099a 0x1e0413b856f06ce 0xd841dc83c50b16) (w 0x16042c185730ac2 0xdbc1bd837d06fe 0xc01b800b0afa 0x1c4034803b001a)) (q (w 0x2e601c84ef00e6 0xc00582250bfd 0x15a405c8351001a 0x18da071c0b90156) (w 0x13ec1dc858b0b5a 0x38c33586eb06c2 0x3400180370016 0x1cc03880690076))) (q (q (w 0xe05c803909de 0x1aea005c65b0df9 0x7ac124400d8086 0x12da01bc2a9054e) (w 0x12b201cc1f708a2 0x110c12d403b88e2 0x1c635c825a80d3 0x125a039c41305c5)) (q (w 0x104c17240b98826 0x5b61fa825a81c7 0x96a112c3fb04b5 0x122c12d42318842) (w 0xa4e212825a84a7 0x96a171c42b04b5 0x10a412d42e5884e 0xd46217825a865f)))))) (q (q (q (q (q (w 0x15c20bec41302f9 0x112412d43618826 0xfd6222825a86cf 0x115a1fdc50104b5) (w 0x113412d44218826 0x109e225825a884b 0x96a214c4ff04b5 0x5d412d442b89f2)) (q (w 0xff61fe825a82eb 0x96a20fc41f04b5 0x124412d442f890e 0x1116246825a8887) (w 0x96a16fc2df04b5 0x5c412d417782ee 0x108e211825a82e3 0x96a0bcc17904b5))) (q (q (w 0x1d3c12d44498eb2 0x11363c6825a8897 0x96a22bc7bf04b5 0x1f9c12d44878fbe) (w 0x12363d2825a8917 0x96a157c2af04b5 0x201412d44918ec6 0x125e404825a8927)) (q (w 0x96a266c78704b5 0x1eac12d440b8816 0x125624a825a89f3 0x96a27fc73f04b5) (w 0x20c12d45018e6e 0x6a60d4825a8107 0x96a2b0c7a104b5 0x12412d43a18742)))) (q (q (q (w 0x7d60fa825a8093 0x96a128c25104b5 0x19fc12d45678ffe 0x72e0e5825a8ad3) (w 0x96a2b5c67904b5 0x182412d4325864a 0x7e00f825a8adf 0x96a209c4130e25)) (q (w 0xa2c295425b869e 0xd0c176434f891e 0x154425c42ed88aa 0xd0e13185db06fe) (w 0x5ea25cc1270c3d 0xc03c4551838a 0x6d600181b480f3 0x78a0e4c0030391))) (q (q (w 0xc10141e38006 0x71e00181c68407 0x197a148c0030521 0xc17f45718006) (w 0xaee00182ba85ff 0x1c62185c0030615 0xc18445738006 0xaf600182bc8613)) (q (w 0x7ba15bc003056d 0xc15041ef8006 0x160600187c48543 0xaba0fcc00303f1) (w 0xc15f42af8006 0xbf600182fc857f 0xc1a2c1c0030e99 0xc18b43078006))))) (q (q (q (q (w 0x1be001806e862f 0x7d2198c0030661 0xc0a241f58006 0x72e00181ca828b) (w 0xb22c5c0030ca1 0xc318402d8006 0xb3600182cc8b97 0x7a2098c0030261)) (q (w 0xc32341e98006 0x60c0d781848007 0x3cc0438078835f 0x8b2043c2a7038a) (w 0x3ce0bb84870e8e 0x8aa116c0c10e79 0xa7c0378487818e 0x7ec148429f848e))) (q (q (w 0x17fe11e82a7055a 0xa420f4c28903d1 0xcc200fc01f0096 0xa162ff82a5050a) (w 0x372304c33101b9 0x94c29246198096 0x31616f80c48c3f 0xa14085c10b0369)) (q (w 0x15be04f856e850b 0x18c621582530a4d 0xcb231bc3f90579 0x46c10141c5838a) (w 0xd4208dc307054a 0x113c39046478902 0x195e22a88128ca3 0x151e05185470c29)))) (q (q (q (w 0x1854058837f0d35 0x190c2a385a904b2 0x171c12f86428a8f 0x7ac36145478a8e) (w 0x7e00f80708b53 0xcc40b985530e21 0x90c298811a80e3 0x9f42b5411b83e2)) (q (w 0xc9c19584168aa7 0x15ae1bd8684882f 0x1a522e3c2590c75 0x53c12d46158652) (w 0xb7c171463b89c2 0x242ab42e38852 0x151a321c0130022 0x14cc2a341198232))) (q (q (w 0x14d629a85468a67 0x151a08bc1170a8d 0xeb42a341138226 0x14be2978546875b) (w 0x151a19ac3350a8d 0xeac2a343af875e 0xce619c85468757 0x151a1e2c3c50a8d)) (q (w 0xf0c2a343c18782 0xf261e485468787 0x151a1e3c3c70a8d 0xf5c2a343d587aa) (w 0xcfe19f854687af 0x151a1a0c3410a8d 0xd142a343d987b2 0xf761ee8546868b))))))) (q (q (q (q (q (q (w 0x151a1edc3db0a8d 0xe9c2a3411f823e 0xea61d48546874f 0x151a1dfc3bf0a8d) (w 0x4342a3410f821e 0x4260848546821b 0x151a090c1210a8d 0xf9c2a3411d823a)) (q (w 0xf7e1ef854687cf 0x151a1f0c3e10a8d 0xf942a343e387c6 0xec61e883b087cb) (w 0xd3a1e8c4510f45 0xcdc334434f8a62 0xe11d80028a8f 0x15222d6c4f30b59))) (q (q (w 0x8f414244f389e6 0x7e123801e850b 0xb3a038c24700e1 0x10ec00642cf8602) (w 0xc0614b854e801b 0xf9a042c4f50109 0x111425a44f5823e 0x4842a4c079036a)) (q (w 0x153e1ef83e701ee 0x86411c837f0b41 0xf142bf465b840a 0xf8404483de8cbf) (w 0x57405588248113 0x112c17782e902a6 0xbbe1fa856f0596 0x15be19c83ab07bd)))) (q (q (q (w 0xe9c321853b0c29 0xdd42bf842905aa 0xbd4032806300c2 0x13942b782f905ee) (w 0xb5633b85c70c1a 0x14ec129820f0c85 0x13a427686950afe 0x18c03082d509ce)) (q (w 0xbe417b82f500ca 0x13b430a420f8ade 0x10bc0e386890a56 0xe9c32186e1092e) (w 0xd9c19f83df07ca 0x105a107c56f041e 0xb5621983eb09d6 0xca2107c68f041e))) (q (q (w 0xe9c321466989d2 0xb2c22783df0e82 0x83c270856f067e 0x2c407880e08cd7) (w 0xf840a28395001e 0x3e2878349074e 0x13ec070c3750d11 0x1a5400786430a76)) (q (w 0x83c270856f0cd2 0x155a007c66b0cee 0x3c30640f18296 0x197c34a400f8b8e) (w 0x18c03084e909da 0xbe417b82f500ca 0x1a541e280e0841f 0x386007820f0652))))) (q (q (q (q (w 0x13b61c4838f06ad 0x190c1d587030591 0xb2c227874109da 0x38433b455789c2) (w 0x105a070c00f0aae 0x4ec22b441787d6 0x78c23485dd0bea 0x10ac12981d703f2)) (q (w 0x105c1b3844d0742 0xcfc19486950792 0x3c10780e10d1e 0xe841ba86768743) (w 0xf1430a43a18d12 0x3c10783a1089b 0x125c16682e88743 0x115e19f83bf05be))) (q (q (w 0xcbe25a8191065d 0x10bc03c83c30c85 0xbc4163832f088a 0xcfc00785df05d2) (w 0x190c1d583e6858f 0xb9c03c84ed01ee 0x162a027c00f009e 0xf0c26f8145042a)) (q (w 0xb341c88389071e 0x111420f804f05e6 0xcfc272800f0462 0xb3417940f7858e) (w 0x7e40f383c3009e 0x139400780f7096a 0x1852027c2c7067e 0x10bc25a81f90792)))) (q (q (q (w 0x177433b833f009e 0x10c421f843d0866 0x83c070868f0742 0x171c306400f801e) (w 0x1a52007c00f009f 0x3c070c6690a5e 0xe0c05585a0801f 0x105a007c04f001e)) (q (w 0x3c2b5404f8866 0x1a141bd80e081ef 0xdec1a040e1801e 0x32403c803505e2) (w 0xb7c00786850ac2 0xd41a082f0828b 0x51407b83c700f2 0x11240b684cd03a6))) (q (q (w 0x1a2201ac3f505be 0x1a1401a814586de 0xdfc3424035801e 0xd601a85a1001e) (w 0x3c20f3c4ef0651 0xdf434240f182ba 0xd601a8677001e 0xb7c0fcc33f05d1)) (q (w 0x85616f82e8841f 0xdbc1bd820f0afd 0xbd4032806300c2 0x3c34282f905ee) (w 0xf1c0e4420f86ce 0xf7c1f384ad096e 0xbc4010831b063a 0xb7c1b3833f041e)))))) (q (q (q (q (q (w 0xdec1be857f0cee 0x194031806106de 0x1a1417c82f705ea 0xd601a80e1001e) (w 0x1a3a0e4c33f07c9 0x183427580f1009e 0xd2027c0350b8e 0x138c32d40f185aa)) (q (w 0x18402780f10f9a 0xbdc17a806500c6 0x1834007868505f2 0xf92027c0cf0b8e) (w 0xf92030c3410242 0x190c0688335021e 0x135c286850f06c6 0x3840f386950a52))) (q (q (w 0x1ba031c04f0c4e 0x47c06e82ab0192 0x123c03c406580a2 0x18c26b8363019a) (w 0x1a5427d85290a56 0x1834120806503ce 0x18402786270b8e 0x5a420e406381c2)) (q (w 0x13ac19583270872 0x80c30a4065806a 0x18403285dd00c6 0x189c01a84eb01c2) (w 0xdfc2ad404f809e 0x193c007868500c7 0xdf433b404f809e 0x11340078685009e)))) (q (q (q (w 0x1a140a2803509d6 0x43c03c400f801e 0x3e07b800e806b 0x16dc027c25f0c39) (w 0xdfc3334005800a 0x1662064c0a300cb 0x28c06480cd86fe 0xab414381ee819f)) (q (w 0x38617e80d1854e 0xa42078c2850bfd 0x19d40ce40f78242 0xf9a0a2c56702ea) (w 0x3c35e41e78672 0x19e0078066841f 0x150a118c00f0a7d 0x3c29e4285801e))) (q (q (w 0xa060078280858f 0x40a16ac00f0aa9 0x3c1194103801e 0x3e00780848467) (w 0x2161d583a70f71 0x173c1e2852f0a75 0x1752173c4e70ebe 0x10ac30f42f384ba)) (q (w 0x4840fd82a885eb 0xee217803a85ef 0xb7c1af836708ad 0x1aa417cc3470852) (w 0xe9c40f42fd8cc6 0xe9c267431b8756 0x1a5c0d543278692 0x43c2a441ab89c2))))) (q (q (q (q (w 0x1b12194c5350242 0x1e5c010432b82f2 0xca410a83e705e2 0x8619f836705be) (w 0x1a6210ac2550c81 0x15d4329432f86ee 0x13ec1e28528866b 0x7360e68078871f)) (q (w 0x1c9c259847b0c45 0x123c1a783c107b2 0x7c429a810f00f2 0x11ec23986228723) (w 0x105e08c82a88743 0x44420fc25f0b85 0x111613485f8887b 0x25c05383ef0af9))) (q (q (w 0x76c10744498486 0x1a3409a813903b2 0x360b48043001a 0x4d6121843d0555) (w 0xbc209cc34507c9 0x107c31f41d9867e 0x43c0908078841f 0x115e0f184b2889b)) (q (w 0x5a421c80c10db5 0x115406d82ac892f 0xcd440387050482 0x53431f80fb02c6) (w 0x90418b40db83da 0x18fc12f85c3066a 0x36e06d86a103da 0x13ec0b485370d31)))) (q (q (q (w 0x2dc15f8817092a 0x97c2e18513072e 0x1424287811b0b4a 0x194c27781ff0742) (w 0x37a15fc63f04aa 0x100c126801b011e 0xfb422e84590986 0x28c05b401b83fe)) (q (w 0x6c17d839f0232 0x13cc289827f072e 0x59c0b285c30e7a 0x1a843a580fb04be) (w 0x10fc12a8653057e 0x199406d85e109de 0x1a7431f85090af6 0x38200dc3a1070e))) (q (q (w 0x18fc2e187d3046e 0x18ac31f808f84be 0x1f4a00dc4790036 0x73c0de40db83e2) (w 0x12bc25b831901bf 0xc0c00d863f01b6 0x37c02c841e81c3 0x166181863f0036)) (q (w 0x101428382c30465 0x1a742be808d0806 0x4cc0ab8159028e 0xc6419c867b037e) (w 0x36c02c84b3066e 0x18fc2bd80e10862 0x73202cc3110036 0x90c05b408d81ea)))))))) (q (q (q (q (q (q (q (w 0x3a402d40db855a 0x6fc3eb802300fe 0x37e0f8814d0482 0x6fc0dc807f0119) (w 0x464088830e80ff 0x151406d408d841e 0x7c431f8509011a 0x6c02c80df0bc2)) (q (w 0xd1412984b280b3 0x23613782030d9e 0x7c415482f70721 0x18fc02c87d281b7) (w 0x37e1e2835e80b3 0x123424085190d41 0x10f43eb40e1895e 0xd9c11a85a50486))) (q (q (w 0x16423481f101c2 0x954329863f0a12 0x36a070c63f09de 0x1a8408d80db861e) (w 0x194c070826f04fa 0x36a070c63f04aa 0x194c350811b0efa 0x5342f082550e96)) (q (w 0x3a6070863f03fe 0x1f5c12086cf0bc1 0x7fc02c846900fe 0x7c407480e10c7e) (w 0x36c3a586a080b3 0x18fc2d481350bc2 0x16206dc1f101c2 0x18fc3e980db04de)))) (q (q (q (w 0x16631f808f0c56 0x18fa047c1210559 0xa4415240db84ba 0x16406d85f881c3) (w 0xd3c01a83e480b3 0xd619f83c500c2 0x3a608783c707c9 0x12b207ac3c105e9)) (q (w 0x10b209ac4070626 0xdf4350415789ca 0x9b4300415782ae 0x55c341851f02d6) (w 0x59629a87d682af 0x55e0ab837f0b5d 0x55c35080b1094d 0x2cc2ce41678cba))) (q (q (w 0x904272809f0e16 0x55e0b381570d42 0xf9a0b3c4230961 0x1ec2089c33f0226) (w 0x14d437c413f827e 0x73604f86a682d7 0x3be07782c70779 0x7320e7c1dd0fb9)) (q (w 0xaaa0e6c4e50daa 0x163a107c535023e 0x8ce37a85990482 0x16920f2c1e50661) (w 0xd942dd424d8dfe 0xafe19f84ac84ff 0x1f5c2dc825d0b65 0xdcc121811f0a6a))))) (q (q (q (q (w 0x16ea161c7990b6a 0xb0e16182c78c1e 0xbee060873d0b71 0x72188c32907c5) (w 0xbec2c6401d889e 0xcfc1f342c38586 0xff40b882e285f7 0x4741a083e482e3)) (q (w 0xc5e1a582ba8627 0x43608e810d00f1 0x37e1a384fb01bd 0x2a00fc1f5003d) (w 0xa44151400b8146 0x65c18cc04b03eb 0x65e11f829f00e2 0x68401184ab0089))) (q (q (w 0x35c03780790b7a 0x8fc06180c70196 0x65c0b9833102de 0x12c0c881f4808b) (w 0x8fc02280d781ba 0x1160cb81730662 0x5cc198823f01ad 0x195c33d40d7832e)) (q (w 0x31c037804506de 0x15da0c8c0d7047e 0xd6407182b705da 0x68405481908343) (w 0x30c022816f003e 0x5cc06b80c700f2 0x1160228375032e 0x11400181e500e1)))) (q (q (q (w 0x12c148822a8007 0x116001823f0316 0x1b5a038c7110c11 0xa404c85770282) (w 0x50c061c60b0006 0x54406140c78006 0x19ec04c80c70aee 0x9a42fd40c38006)) (q (w 0x35e0148002818f 0x83c29a81390521 0x5040634143823e 0xdd42de82610c26) (w 0x1cc40780c30006 0x31e06b8099003e 0x8fc33a83750d31 0x15f40a0844482a3))) (q (q (w 0xa400184f70c22 0x63406180c702a2 0x8fc03840c38006 0x30e22a80c280e3) (w 0x202c2b9806f0e51 0x1c3c198823f008e 0x7c10680e30132 0x15dc1ba85bc803f)) (q (w 0x8fc405806f0e52 0x264106870f0662 0xa1c243401f803e 0x494394806f008f) (w 0x7a063c003047e 0xa8a00fc0030052 0x95c31f4029847e 0x25c30880950b86)))))) (q (q (q (q (q (w 0x31c00f80d70afa 0x8fc06e401f8186 0xa2061c1730662 0x30c11481730662) (w 0xf9a014c0030312 0xf3c1c48291068a 0x7a40a1820f0a6a 0x8fc023806f023e)) (q (w 0x7e00f837b0052 0x7e00f80cb00e1 0x8fc02280d90631 0xe001801f032a) (w 0x7e001835b0ca9 0x1c7c00180a1031d 0xd6c11f85030196 0x12ec1ad80030c0e))) (q (q (w 0x32c38f800306b6 0x7e00f823f0a06 0x176a014c7f10b69 0x1062022c0a90132) (w 0x1440ec40478866 0x2860ce835080e3 0x30e192825306ce 0x1e0a038c45500e1)) (q (w 0x8ec143829100de 0x35e07c8394818f 0x14d406cc44d0555 0x36629980d881bb) (w 0x161a07cc52f0c61 0x49619f82ef01c6 0x17e40a0c0b10bd1 0x54621281708287)))) (q (q (q (w 0x5dc1fe836705c5 0x14c4286880c82df 0xf240da84b282e3 0xf8a0b9c5310a3a) (w 0x62e298834f089a 0xbea0c6c20b0869 0x63e29a8119075a 0x31e0ba8425018d)) (q (w 0x6462d9825f0bd9 0xa92087c10f0369 0x43c1524087810e 0x1882087c535054e) (w 0x6d415441958882 0x47c1218306832f 0x13bc21c86e28343 0x7960eb818483b3))) (q (q (w 0x12120f4c1b50efd 0x14d42f741f5874a 0xdfc0518590841b 0x8a62f4818f0bf2) (w 0x16cc05880c90bf1 0xd5a115c267049e 0xe0c2c8423f8756 0xecc08942578156)) (q (w 0x836115820c84c3 0x17e413582570bd1 0x1dd40a0425786f6 0x17e412b85b30283) (w 0x642106c20d06f6 0x98411441418282 0x17bc1bd837f0b22 0x5042fc81910456))))) (q (q (q (q (w 0xdf40a14141841a 0x1dd40c881410be6 0x50e28585528283 0x1a620c8c3730c25) (w 0x1b042e8420d86e6 0xfec24580a08453 0x172a050c3fd02ee 0x78c0b04177868e)) (q (w 0x78e0f8814082c3 0x20a0f8c37f0b25 0x502041c14502ea 0x63c38a41458822) (w 0xe1430583830c0a 0x1f84303837f0c22 0x63e132860682eb 0x8ae08f85330555))) (q (q (w 0x8aa024c0490ad1 0xc241d84257848e 0x1ca40be426185fe 0x53e0a7814082fb) (w 0x16aa14fc6cb0281 0x4415c42a386fe 0x50215cc0130012 0xcfc27a41498292)) (q (w 0xb8c1c483e485c7 0x186a176c33f0652 0xb3411f42ef8ef6 0x13ac31e423f85c2) (w 0xc6623c814085ff 0x165a0acc1590281 0xf1417a432584be 0xf1429543418a5e)))) (q (q (q (w 0x7cc0a0434b8a5e 0x21e043822e83e7 0x169209ac4770269 0xd9c194422f81be) (w 0x31c0244329867e 0x31e33385988093 0x3ec28c81630c8d 0x1cc1be822e86cb)) (q (w 0x8be29a80350b3e 0x15b433081250b49 0xe4637484d2870f 0x8bc2d783958a0a) (w 0x8742d584ef070e 0x12f43ce8186845f 0xe5c31481d90296 0x167c1a384cf0596))) (q (q (w 0x8bc1c086b5061e 0x61e10e85ab09c6 0x6c60d981b10301 0x31a0d9c5350551) (w 0x1f942cb4187830e 0x1d0a0c3c187045f 0x4ba00cc68d0032 0x1a941c784fb078a)) (q (w 0x9bc05d80c105b2 0x1abc23a8223083a 0x10e427784c107d6 0x3540c1412f82d2) (w 0x8040008223026e 0x2f401982dd0a96 0xe4409740d5827e 0x30435284bd0a6a))))))) (q (q (q (q (q (q (w 0x10e40b481d90db6 0xa641c1865909de 0x10741f980c10032 0x2f40ec86b70db6) (w 0x13bc10e866d0b0a 0x4be0c381690872 0xbc2033c06703bd 0x4de11a833f089e)) (q (w 0x1c941dc85170cc5 0x7433083470ae2 0x5c03d8053026e 0x152c2a680010462) (w 0x640e0838505ba 0x2fc25e83f305b2 0x107435b802f0176 0x2f436d868703b2))) (q (q (w 0x5a421c817f09de 0x125c1c18187025e 0x9543224001830e 0x662968616802f) (w 0x184200ec03d03c9 0xe7c142402f8c96 0xb742a582b10732 0x1a64328867c807b)) (q (w 0xf4c1dc84d30d4a 0x8741f483f1007a 0x604099837b03b2 0xe041b981690872) (w 0x73c03e81dd0206 0xcc13982310872 0xdcc16e854d04ea 0x10e4277841d0702)))) (q (q (q (w 0xce21c86b702d2 0x194201ec4390d6d 0x2ac309871d0266 0xdec35286990cfa) (w 0x41c083e9043a 0xbba03ec37303b2 0x184205ec6eb09f6 0xdec05e80bf8a82)) (q (w 0x1b6c20e80bb05b2 0xee428b81690872 0x12f4277807d09a6 0x1c9432e40bd83b2) (w 0x2ac22441038ca6 0x145c0818001017a 0x76425e84d30772 0xb6436d80bb00fa))) (q (q (w 0x13bc21c8169083a 0x1aba019c37b0066 0x145c019869d0e4a 0x2ec03e84d30772) (w 0x107436d84bd05b2 0x10e427781d9043a 0x1842019c37b02d2 0xb6c20e407d80b2)) (q (w 0x40e309860b017b 0xecc2dd81130c99 0x44c08f86d28227 0xcc000826b04c6) (w 0x1a8c1378169017a 0x9a40a084ef0872 0xbc400e84b68227 0x44c33d833f089e))))) (q (q (q (q (w 0xcc134814108f2 0x13bc21c8169017a 0xd7428b8778803b 0x1f1c0ec841d097a) (w 0x10e427785350a5e 0x1a72097c03302d2 0xfac097801d0226 0x1aac369401d83b2)) (q (w 0x14d401980010cb2 0x87413782630cb2 0xcc19f85870d46 0x193415a86828227) (w 0x1b4a097c5350a5e 0x47c09786a304de 0x5a405e82630c9a 0x401984ef0872))) (q (q (w 0x50200ec01d0226 0x1b4a00ec01d04d2 0x195408f81138a6a 0x4351826f04c6) (w 0x7413481410066 0x90c087401d81c6 0x401986b704de 0x85432a412f8872)) (q (w 0x5940a04133825e 0x47c09fc243026f 0x74099861282cb 0xf3c080810e8267) (w 0x14d419f83e5060e 0xcfc17183e50712 0x2f4121821d0d02 0x13bc21c81690266)))) (q (q (q (w 0xcc29a8001023e 0x40410e86168203 0xdbc3084101803a 0x4bc081833f0b0e) (w 0x5a421c84ef0202 0x4cc00e80e30066 0x40e3f086068203 0x1a8200ec101003a)) (q (w 0x194c297803d04ee 0xcc092836f00b2 0x7600e81010266 0x5a405e86c70c99) (w 0x4cc00e84ef0872 0x5c32c401d8202 0x5e080801d043a 0x197408f8535032d))) (q (q (w 0xf141e3851704c6 0x76426984bd0772 0x5c277803d04de 0x181200ec0010066) (w 0x14d205ec01d1046 0x13bc1ca41018066 0xc5439a4125802e 0xf841f2850d0a1e)) (q (w 0x49430d83c5071e 0x7400b803d04de 0x4040008033023e 0x7600e80bd0c0e) (w 0x134a05ec2710e5d 0xce0198017078a 0x194a080c4d3002d 0x1a8434e82770892)))))) (q (q (q (q (q (w 0x99c06485cc824b 0x12f428b8033003a 0x32627783b903b2 0x197412183ef0829) (w 0x1abc05581250192 0x13bc0ec84bd0a2e 0x87401e801d0002 0x608083b90066)) (q (w 0x173405182590c35 0x97c0b480fb003b 0x206c0f782a88067 0x47c299852b0792) (w 0xdbc32a403d8fb2 0xcc064c4810696 0x7fc41186cf04de 0xf240da41018002))) (q (q (w 0x14cc121852b0456 0x1204019803d0202 0x7fc367826f0002 0x163406085c48067) (w 0xf240f78417007b 0x406299852b078a 0x44a064c4810192 0x32405e85cd0232)) (q (w 0x97c137825d0282 0x3ec41180010066 0x7fc36781690446 0xf141b1403389de) (w 0x1954064c34709f6 0x105c2c641138ca6 0x14cc29583c9036a 0x9740a041258b32)))) (q (q (q (w 0x49406081130202 0x9bc411848104be 0x7fc11180bb0d9e 0x340a040c182d2) (w 0x46429a86ad0da6 0x1a840e88439075a 0x406085af017a 0x9bc0b4822301f6)) (q (w 0x142415981ff0d9e 0x2f601984ef0436 0x7607d825f0039 0x294060c0ab0b69) (w 0x16ea07dc53300fa 0x96407d8653014a 0x2f400e825f01f7 0x760b488230066))) (q (q (w 0x2c42c940338706 0xcc2c6830f04b2 0x1f6a019c25f003a 0x30205ec0a3014a) (w 0xdec05e85c304b2 0x30608d8140817b 0x74019825f0179 0x2f60ba85928067)) (q (w 0xee41e381e90a35 0x6dc0a041138a6a 0x10e02181ae8237 0x502092c14d0281) (w 0x56c0a0412f83da 0x51e0a381408267 0x5020a6c47b0281 0x6fc0a0415b88e6))))) (q (q (q (q (w 0x60e0dc814082eb 0x5020c3c1bd0281 0x1b240a041978376 0x1760d6805c835f) (w 0x5020afc1ad02bd 0x6b402f41b783d6 0x6e60f0814080bf 0x5020d1c1a30281)) (q (w 0x15c0a041a5834a 0x6ee0f7814080af 0x5020dec1ad0f69 0x1bc40a041bf8fc6) (w 0x73e3eb81408383 0x5020e8c6d30281 0x69c0a041d988c6 0x64e0d68192834f))) (q (q (w 0x5020eec1ad049d 0x6b42fe41df87a2 0x796337814083c3 0x5020d6c1ad08fd) (w 0xdc0a041e98816 0x6a60d48140806f 0x5020f5c4f90281 0x4c40a041ed8daa)) (q (w 0x7be31d81408263 0x502100c5a90281 0x1fc0a040d181a2 0x6e00d814080ff) (w 0x5020e6c1cd0281 0x5840a0421588ae 0x406080814082c3 0x50618e832106ad)))) (q (q (q (w 0x33e12f80cf0b75 0x52115c0ab0c51 0x5600880090686 0x1a72098c131099d) (w 0xdfc2ca42318546 0x97c359424f8c56 0x9c63c2840e84ab 0x52139c4510d2d)) (q (w 0x5f40cf40158026 0x67e0a687c082fb 0x7f614b81fd0971 0x2c413ac37f0d41) (w 0x129c13bc77b0c36 0x27c2ce42998cba 0x35420d42a38166 0x4c421c81690d5e))) (q (q (w 0xddc1c2866305fa 0x1c0a381a70636 0x78c13a867301a6 0x186c0ab85e70532) (w 0x9d415184ef0ef6 0x1672003c77b0c36 0x1f24059809f028e 0x139414c80070c66)) (q (w 0x1e3bd861b04ea 0x1c13b826d0b99 0x9742dc40078706 0x1e440d085b481ab) (w 0x55e1e085c08263 0x4c40d0c37f0b19 0x69e1c1858c8263 0xdec09842758486)))))))))) (q (q (q (q (q (w 0x29c2b141318b9a 0x4da13bc3ef012e 0x60c0d1833106f6 0x78c04b8563028e) (w 0x9dc2e4846d014e 0x68423487910b6a 0x156408f813684ef 0x68413b81310a0a)) (q (w 0x14d4171413181aa 0x16d412181a084ef 0x4c616387910262 0x10a42e682c30b89) (w 0x1e642da41a18856 0x55e0ab82f48533 0x12420d0c1a10b6d 0xfec0d042a38632))) (q (q (w 0x16d412081cc8343 0x4c42e185b10f32 0x7aa158c0d5058e 0x16d42bc85b70066) (w 0x35416382b10f32 0xd403940d58b72 0x168c129403581be 0x6d42d883c90a56)) (q (w 0x3542e481e303ee 0x37e16382890a62 0xd3c06c82370531 0x36606f82c70512) (w 0x14c414cc44d0551 0xac616380df0512 0x53436081790185 0x205c26a817308d2)))) (q (q (q (w 0x13f406a85c90562 0xf042e08339078a 0x366163817101b2 0x8ec06e80e7051d) (w 0x16c2073c4fd0512 0xb1c06f80e701b2 0xd0437380c281b3 0x168c1f481a101f2)) (q (w 0x3642db84ef0d7e 0x30e06a85c9087e 0x1b3c0a6815b02ad 0xb1c298826f011a) (w 0x23606180d90b6e 0x120407d81010445 0xe3c07c801702d2 0x4c40ff80c3011a))) (q (q (w 0x13bc1638531052e 0x5ca00bc0d90b6e 0xce41d5818b0282 0x135c287850d0b82) (w 0x170c2dc8017098a 0x14aa00bc2c70262 0x168c10183c904a6 0x5c0f181fb036a)) (q (w 0xb1c29880d50b92 0x17140e4804c802f 0x120412982ff006a 0x170c1a7852b089a) (w 0x14c406a85c90262 0xddc2e24035858e 0x95c2c68035078a 0xb1c00b85b103ee))))) (q (w 0x1361238618806b 0x2ec02680c90079 0x16e422681ff0442 0xd4137828b0406) (w 0x16dc27780170b62 0xb1c09885c301b2 0x2f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,60480052191273),(1,106115154387097),(2,12953501750),(3,17046683673),(4,128657491853445),(5,815240603264761988),(6,2109625636493197938334576721207319),(7,255035597656455968619560566788),(8,128657491853459),(9,128657491853475),(10,1053962173263577153),(11,140198202310684),(12,15302295652),(13,77379997166889839561965612),(14,463923542137167913),(15,100616656592982),(16,633894216818887559941291032672),(20,959365687548477468),(21,73753035317191154599526564),(22,108312969625746),(23,810732051203784732),(24,4161200135),(25,56628808704041),(27,633883637795493608714627383340),(28,9445795941159391469737),(29,9445791439210440949862),(31,3837377657284981891077),(33,3837251554846148182041),(34,959365687549304884),(35,531485236082286630),(36,69218419633351046926245990),(39,12214255645),(41,756688309946753156),(42,900803498022609028),(43,86321394720812),(44,140751716917332),(46,918813498284212269),(47,918820095353978925),(48,9445732875370438467680),(49,696385),(50,10201243713),(51,19344621101943064459608070),(52,15638241382),(55,106114751733918),(56,905332388095271008),(57,13423403111),(58,1067481769849749549),(59,100067035119783),(60,11678236816),(62,140751716122676),(63,8707723487087766544428),(64,756693258285949060),(65,4990076946455864889195126754312294),(66,8634071639123921993782),(67,633899656173319997991035486375),(68,1153043565162668128),(69,7416383839136856023180),(71,9445602261634255036512),(72,1826971),(73,974901),(80,1071974371340607590),(90,463904850170945558),(91,990908476992716841),(92,1144045712696524903),(94,12080840756),(95,14228553812),(96,1148524019999514668),(98,9076766468696171503718),(99,12886147096),(102,105563317510208),(103,864790639962226747),(104,9445602261634724921388),(107,75566055071195379098968215),(109,14227767341),(110,7121298997547969658976),(112,9445602261634725052560),(113,14362927207),(116,9445701354021337686112),(117,1153052362061488304),(119,262472306053458114634186244119),(120,140750441865369),(121,40878466845031459660372780120577851494),(122,9445881521097921052768),(123,869299743725199456),(129,12886376500),(130,105563384447004),(132,88521357631584),(133,106114751668377),(134,95668317397088),(135,106115624271968),(137,552186244405247747142592675936),(139,88521223315552),(140,106113677893728),(141,792727003912568876),(142,88520954880096),(143,106113677860960),(144,106113677795424),(146,99517145063468),(147,106115086336028),(148,8560248631284561657989),(149,75566940623001156505100451),(150,128657491853357),(151,11879653420),(152,10469679132),(153,125905155432492),(154,77380255538428507475165389),(155,869295893890465836),(156,1153043561136136288),(159,7121258451955639648300),(161,74357498213433237096063031),(162,1044961020786016300),(163,99516876611628),(164,125905155678252),(166,15906480172),(167,125905424130092),(168,968384432145981542),(170,73753035317168062841823365),(172,125906229436460),(173,15906725932),(175,6641584561993418833965),(176,65893098762568131694133292),(178,869294244153262124),(179,71335183583371458252169318),(181,8781713156154108223584),(182,15369789542),(183,968384433085505638),(186,1062946280089681964),(187,64987622018051470791237687),(188,100617059360870),(189,819750800968704162),(190,574459795531526292528778248295),(193,1062946280492531756),(195,1062946280492335148),(198,75566940623002805772673187),(199,105565196288045),(200,117659824562228),(201,12885336109),(202,328785315336847385),(203,8707655929794820931628),(206,14362935495),(207,8744810653109174239272),(209,96218744381484),(210,129204361715756),(211,85772108308508),(212,1031441426145919020),(213,8560320698775345209508),(214,130307430506541),(215,8707917141872414392364),(216,490949537008263206),(217,869299193499615328),(218,12953460894),(219,106114751733804),(220,106114751782956),(221,106114751643692),(222,8412679115213833052197),(223,1031425481885761580),(224,8560320682280388829228),(225,2576168112700570624422408457125954),(226,819752450236145829),(227,12819243169),(229,73753182891128349166551142),(230,7859141737247976816668),(231,1153027619828269100),(232,1153027620230922284),(236,6494037630451750895660),(238,12080128045),(239,125907236102188),(240,1572909),(241,12953460780),(242,9445764404414980104236),(243,1153042464644530272),(244,1031434277172854828),(245,125906228920364),(246,1098979476296196140),(247,8707894644214906798124),(248,98966247743540),(249,1153052360249057324),(250,69826236817437),(252,1044945627757707360),(254,869294787197820956),(256,9445602264933125660716),(262,117661972045908),(263,7121298997547969486944),(266,9445804952206936621100),(270,495452590638030889),(274,15772442726),(276,54407860475112470654386221),(277,117110136389656),(278,572004985391734809),(279,12080840728),(280,125358553890916),(281,833265441161150488),(282,14228717593),(287,4949487368146208599243965267214432),(294,815235101075144728),(295,116560447602742),(296,828762947690086502),(297,17114718310),(298,128657491853341),(301,9003074083387744747622),(304,8154415732770865184865),(312,604183958513249628682848051285),(313,1099007517063979172),(314,7121276477899222556700),(315,990902431893364832),(316,531457195314110505),(317,531457195313979417),(319,105559626350620),(320,14462819345579271913478),(321,100067638698036),(322,1769972933713297474),(328,106115691372688),(329,9076870068534930620518),(332,9445602264932790157408),(335,1044961022799421484),(336,1153027619761332384),(337,1099004214166470700),(343,7121267469050499432550),(345,819722210310119483),(347,108312768168068),(348,128657491853511),(349,116009349562500),(350,124805442584708),(351,9445804952208547586144),(352,3984965149813551734820),(353,702631366697082908),(354,3984965149814424248325),(355,12886179868),(356,1099004218328064201),(358,1053962173867958469),(359,73753109117679898526916813),(361,116561655931021),(362,2393487760056462351299445629517828),(363,125358554259597),(367,118210990497894),(368,1053967671761666148),(370,9076870068534930358374),(371,129204831051872),(374,633895425892231583163510210656),(375,17047126142),(377,11274657832),(379,1153027620230799456),(380,968391031362732128),(381,1153042464376094816),(384,106113610194997),(386,1053962173263577112),(388,120407396073604),(389,129203489095812),(391,14228324449),(392,633895426002997624247709122656),(393,9445732875367754113120),(395,117112149655684),(396,15906676780),(399,14966546578),(402,10200784920),(403,1031444725486919776),(404,905329638778912864),(405,74356059205296692793827430),(406,819750800968704165),(407,117661971939353),(409,1053962173263970376),(410,14228652116),(412,14027432032),(413,10200981528),(414,391847256132993049),(415,14027399264),(418,14026940512),(424,9076870065234516426854),(426,15905841244),(429,1253441),(432,100067035111527),(434,40878345185219231822628267339175911479),(435,15638012006),(436,12886376512),(438,109957001945146),(457,130307497607301),(462,1572917),(467,121510733455456),(468,121510732996704),(469,121510330736736),(470,121510330343520),(471,121509793472608),(472,995415378645057633),(473,121501739647029),(474,995415378645057565),(475,77379812740001846319915153),(479,122610245099616),(480,140202699612256),(481,122610244640864),(482,140202699579488),(484,140202699120736),(487,1144036915530088606),(490,122610379268192),(491,122610378874976),(492,122609573568608),(493,141302076940384),(494,121510061940832),(495,1153043565163184224),(496,1153043565162791008),(497,9445732885816805687392),(498,1153043564357484640),(499,1153042464845856864),(503,125906430894243),(506,128108474212454),(509,16577388646),(510,15235047526),(512,55531511586857),(516,604186074354943536047022768328),(521,68915856024422285364953133),(528,1049464070926041191),(531,15637749862),(532,16577650790),(533,17114783846),(535,16040943718),(539,4685936913316762279977),(545,140203773485158),(547,7933059319031923941522),(549,1031441426146426982),(550,106114550341728),(557,59380540940324),(565,481942341511651369),(570,54429986775078),(574,995412078766850101),(578,8523710556),(585,1108014716520022118),(593,69826908110910),(604,100059853537308),(607,4685936917165052977193),(611,9445602261634255102097),(613,12885426205),(615,1031445275242807497),(632,62871559102898838361587865),(633,69826370822199),(639,7933045818130055766118),(640,8191322758109136601190),(661,1153061708313116862),(663,17249067104),(665,141304358510688),(666,17248559200),(667,4353823444802960932889),(668,486445941139071012),(672,14227767349),(675,1153052361860161737),(679,77379812735492748596789344),(680,819752450236145826),(684,67077457846357),(686,1053962173935091798),(690,756693807639068712),(691,1031433178601300070),(694,14362542165),(695,1153043564693397600),(698,14227767361),(700,8449478081104518152220),(704,75566940622974765004636292),(705,8117526774613701574788),(707,1031441426616492230),(708,15906611327),(721,56631627194409),(726,69825297080375),(735,999917328870596761),(749,810737003167514676),(757,8449428540408032542774),(760,864780198695960640),(763,1031423831544315944),(775,1278017),(785,1053962173800874068),(788,959366237305110552),(790,9445602264933259804825),(795,125909316288644),(804,17046929534),(808,1031448573777617060),(816,14362935448),(819,10201079832),(824,604184865318429938479321612420),(840,10268188700),(841,99517815881782),(849,463904850171043881),(857,128657491853370),(863,468429893160771625),(864,486445391383207977),(866,9076667383459068944550),(870,1031430429688012966),(871,463904850171019305),(872,391847256401567769),(876,633883637500336694137533497496),(878,1108007568553976006),(879,1053962173263904832),(880,77379812740001846789742768),(882,1108007568553975958),(884,1004372544080232558),(886,3800421126440300650521),(889,9445804950007913652393),(890,833265447134036008),(891,1049449226176331828),(893,15301640237),(894,89070240825402),(895,959366236633006104),(899,9445804950007443751057),(900,128657491853377),(902,954862637677183004),(912,8560320698775009566884),(922,1053962173263806516),(926,69822948237334),(928,1099007517265797316),(931,1076465322825826422),(936,9003042553245503996109),(942,125907034775597),(946,1031430429688086697),(951,1153051260939010159),(953,55529028624425),(958,860244157367992361),(960,69826907979838),(964,9445602264933326987424),(965,11274723368),(979,12214255669),(980,1153052361323290800),(988,1053962173263822902),(992,1053962173263708200),(996,1098984424232886436),(1002,463904850439495721),(1008,1474625),(1012,10201243706),(1014,14227554329),(1017,9445602261633785397393),(1024,99517815881786),(1044,12214255661),(1052,549494686386659373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479892,get4 s2479892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c2da80c1034d 0x16e412c801704ba 0x97413a81cc802f 0x16d416381310b86) (w 0xbe40bb403584b2 0x16c4161801d0b8a 0x73411b82410b6e 0x9642da803504ba)) (q (w 0x13a416381310b86 0x74200bc0170b9a 0x5c2dc401d889a 0x91c37a85d0802f) (w 0x9043024035852e 0x16ba01ec26b0baa 0x46400b4007800e 0x1c0518648809b))) (q (q (w 0xeb400b400785de 0x2960528016811b 0x1752060c0f5000d 0x2c400b40c384be) (w 0x2c41bd85e08193 0x3562ea825f002e 0x181a06cc6d10ba9 0xa0a06fc1dd04d2)) (q (w 0x11f430340938126 0x3d613485d081cf 0x180a07cc035041d 0x10e42f240fb84d6) (w 0x18c34e41018866 0x8a430b41198cb2 0x5061bf832e8263 0x18e20abc1a508cd)))) (q (q (q (w 0x5ce1c2817184be 0x5c05882590179 0xe14069863902e6 0xeac3a84173846a) (w 0x2c4307418b89c2 0x5de27781768163 0xc020d0c3ad0c1d 0x167c0d2c37b023e)) (q (w 0x9ac05241a782e6 0x5cc2cf81a70cf6 0x142c1b241a78c16 0x72a0e4c4d109b6) (w 0xaec264834d0726 0xb7c0b780c509fe 0x2bc00b40c587f6 0xa5c0588118815f))) (q (q (w 0x46612e85968163 0x5a051c0a3002d 0x974302409b8136 0x72e135827e82df) (w 0x73639a80ab0609 0xe340af83fb0319 0x2ac26780a90c06 0x57e1a4844b09c2)) (q (w 0x57c2c9814b0c51 0x6a41648741039a 0x112c16584e102da 0x63603b846682bf) (w 0x14d415080f7021d 0xefc1f240f7846e 0x8629a80208353 0x144a0e6c53505ed))))) (q (q (q (q (w 0x1a0eec3a308de 0x136c0c54203878a 0x161c3a082b9059e 0xc9c165833f089e) (w 0x14bc003418b89c2 0x8a613586108443 0xb3a0cbc361032d 0x1b1212bc4e10606)) (q (w 0x21e11b8205010e 0x67213ac3c1000d 0x7e00f856706b2 0x15d20c4c1890389) (w 0xc5c2c1406380c6 0x79609781e4838b 0x6a03fc1c700fd 0x1a401d401b88d2))) (q (q (w 0x12611d80488077 0x20a010c2f90041 0x14d4176401f803e 0x71e29a83108107) (w 0x145a015c4e30055 0x10ec006428389d2 0x3ce10580f2801b 0x1a105c4fd000d)) (q (w 0x1434003428f89f6 0xac628780068543 0x1a15ac42b000d 0x148c00342bb8a62) (w 0x94e12980068587 0x1a163c489000d 0x148400342c9891e 0xa2614480068597)))) (q (q (q (w 0x1a167c3cd000d 0xa2c00342d98796 0xa3614680068517 0x1a16dc443000d) (w 0xf2400342dd8a66 0xbb6295800685c7 0x1a177c527000d 0x149400342f58a52)) (q (w 0xbde28a83ce800f 0x144205cc5150171 0x145414a42f98a2a 0x27604e8016852b) (w 0x5a04ac095002d 0x45400b41118222 0x2b60568016822b 0x5a02bc057002d))) (q (q (w 0xea400b4107820e 0xbfe1d7801685fb 0x5a08bc117002d 0x3b400b41098212) (w 0x16e072805a802f 0x48a02fc0e500bd 0x56c10a40e581ca 0x45c17e83e281db)) (q (w 0x2240848078822f 0x26c2f8410987c2 0x80c0ce4123815a 0x89416d800706a2) (w 0xc1e136808c8607 0x140215fc367057d 0x5a05dc3b90176 0x80c372431180ae)))))) (q (q (q (q (q (w 0xd9c3834315851e 0x91c08882ac862f 0x4ae1fe812a8637 0x4aa06bc0ff01ad) (w 0x190207fc4e506a6 0xb9c10f81ff06da 0xed41d882030972 0x5ec00980ff00b2)) (q (w 0x1c137828b0712 0xad40b1829705de 0x4ae1b382530576 0x90c02683830609) (w 0xaec12f82a50552 0x4c0bd85510516 0x4ac15882a10d66 0x6f41bb85aa8257))) (q (q (w 0x90c06a81810276 0x131417182cf0432 0xa3410382ef05da 0x78c0da81890aa2) (w 0x1a409587a903ae 0xaec15a81630862 0xc84256412b84a6 0xb3c15c819d066e)) (q (w 0xbb414982b10542 0x154414683fd05de 0x94c15d82b5036a 0x62615c82928303) (w 0xad426a82b10542 0x5ec07f83b0837b 0x1c145838907aa 0x1ea425a81bd05de)))) (q (q (q (w 0xaec129812b0302 0xa540e640ff856a 0xbd2035c06d00d6 0x1952095c20b0512) (w 0xa320bdc36f0b7e 0x43c15681b506aa 0x73608f8535072e 0x1b7a0ebc20b000d)) (q (w 0xb241764015802a 0xaac06e83d7040f 0x75a06ec5350512 0xad40c441d78442) (w 0x62611081bd0182 0x115419f85350de5 0xa341458078843f 0xb3e02682ac852b))) (q (q (w 0xb9e0a980750249 0x2e40be804b0529 0x113409b404b83aa 0x4de24282528173) (w 0xf941c487090dbd 0x127422f849b0642 0xb9c0cc417d82ca 0x436086817c83ab)) (q (w 0x4340bec4850591 0x4da086c469072e 0x18c2eb82e78002 0x2e400a83a7049e) (w 0xc84234839702fa 0x5f6086845f0902 0x1204242804704a5 0xe9c127823109de))))) (q (q (q (q (w 0x58c0e980b9002a 0xe5c086817d03aa 0x117c24c832108d2 0x132a023c319093e) (w 0x5417e80b984ce 0x162086c45f0642 0xe241c583a702f6 0x117c24d83210dbe)) (q (w 0x2ac0318047021a 0x11e02380f7021a 0x99436f410d84da 0x117c023810d05fa) (w 0x17aa0bdc1cd0642 0x37412985f70002 0x5431b84850356 0xe5c1d380090022))) (q (q (w 0x127c24c848108d2 0x117c190804700ea 0xed4167404782f6 0x43417e40dd802a) (w 0xc8422f849f01ba 0x11e0bd849b008e 0xbf402c82670199 0x126c1908015074e)) (q (w 0xe5c09b40dd88be 0x43e0410d88d2 0x43405c82fd0f72 0x8e422f84810642) (w 0x37602380dd048a 0xdfc11980010b29 0x8dc14b8481021a 0x16402380dd0486)))) (q (q (q (w 0xb9c3e0410d8936 0x90408683a7010a 0x117c02380dd046e 0xc8423483970902) (w 0xd4421380fe808f 0xe5c24282b50312 0xaf415c804708d2 0xe9c00980090022)) (q (w 0x56a06ec0f70642 0x14a06ec0dd060e 0xcfc1db82f10156 0xa52029c3a70a6a) (w 0xf741a282ab06aa 0x43629a83970952 0x5b423885890311 0x5ee1908047026f))) (q (q (w 0x7ec08784850529 0x11a41cb810d096a 0xbba086c535008e 0x1d42308589056a) (w 0x11c19081e30536 0x167a086c10d0a6a 0xa520bec23506fa 0xd1415481cd8b12)) (q (w 0x11c08684b507ba 0x11c19081370a6a 0x4de1b3817a821b 0x162415a81810925) (w 0x78c09b807501ee 0xcfc10f8367096a 0x4de29a80470642 0xbbc07f8227059d))))))) (q (q (q (q (q (q (w 0xc342308303076a 0x37429a80470642 0x4dc0868427094a 0xaf41a840dd856a) (w 0x2415c80130022 0x4dc1c680c0826f 0xad406e80f701fe 0x109c29a80470642)) (q (w 0xbaa060c589021a 0xb3400482b90102 0xc8408f826d02b6 0xe9c023821f067e) (w 0xcf43204081811a 0x3760b487d50b2e 0x37606e85a30c5d 0x14d425280810559))) (q (q (w 0x38c09480528103 0x14d425a81b501d2 0x1572029c21f067e 0x56c18280850dda) (w 0x2161d3832101ba 0x163c2e980d90bc5 0x14d4154826f010a 0x8dc252818b043e)) (q (w 0x30402980810486 0x12141764085808e 0x2141eb829d01b3 0x20429a8469072e) (w 0x21602380c100a6 0xf9414e846901b1 0x80a06cc33f0a6a 0x20404280d9090a)))) (q (q (q (w 0x304234839700a6 0x1f543f44053808e 0xc840d683b50972 0x15c10b81d88103) (w 0x15b2042c3b50026 0x2040ad80850352 0x16406082970642 0xcfc121823700a6)) (q (w 0xb1400740818a6a 0x17542f281ff07d6 0x2042c785d90ba6 0x162414a828b00f6) (w 0x8dc121829b053a 0x11c10f80c108d2 0x14c137853500b2 0xa540da808e801f))) (q (q (w 0x3c29a8485051a 0x304080839708d2 0x732007c047043e 0x3c22784b503f6) (w 0x3e29a833f008e 0x14d41eb82070899 0x80c14786dc80a7 0xc1c0ad82548103)) (q (w 0x21604683a70642 0x23e101828f000d 0xbb2060c26b05f9 0xf9424e8345052a) (w 0xcd408f820301b3 0xdd41be85a50d32 0x376042822102e6 0x366110811f01b1))))) (q (q (q (q (w 0x40615882a10665 0x11c19980c10c15 0x30606e832108be 0x23c33e836f0cf5) (w 0x88419081010182 0xd7a042c08501ba 0x30615c8203051e 0x4c00882b705d1)) (q (w 0x11c422783930572 0x376042833f0642 0x2415b82b903f1 0x6a004c0130022) (w 0x4f439a81a106de 0xc8423486df08b6 0x3c02982a88023 0x116c09e87350037))) (q (q (w 0xd9c22a87c10022 0x1d41708009094a 0x214110832108d2 0x88400d400981ba) (w 0x82c1244011810a 0x1b6200dc2ab05de 0x14a00dc01b0512 0x232029c44d0516)) (q (w 0x13c416b802700be 0xcfc14a828b0116 0x36417182a900a6 0xc8400880530036) (w 0x56c23080dd0442 0x38c22a84a50012 0x104a00dc08506ce 0xd9c22a801b04ca)))) (q (q (q (w 0x56c06e808508d2 0x7840ad401b8012 0xa5417182ec804f 0x12d401381fb036a) (w 0xcfc11080090036 0xb8c0da4009810a 0x3c008801b85da 0x21411082690c26)) (q (w 0xc84004855d02b6 0x4413286548023 0xc84004855d02b6 0xecc00786128013) (w 0x4634c82670caa 0xa540da83130db1 0x87c029800f051a 0x8841c482ed03ae))) (q (q (w 0x3e0428009071a 0x44007836f0669 0xe241d382fd05da 0x2604282210012) (w 0x135c15882a10181 0x8841908009011e 0xcfc11086e08013 0x2424f8499010a)) (q (w 0xecc1b78612801f 0x44135807c8023 0xcfc07380530352 0x3c17e83a7008e) (w 0x99c1108009010a 0x15d2004c00f05fa 0x22007c66706fe 0xf6c25840098b12)))))) (q (q (q (q (q (w 0xb0a008c009095e 0xf94259838905ee 0xdcc32040278012 0x94c15d82ee808f) (w 0x7ec15d82aa80a7 0xa4c047819c80bf 0xa540de805280eb 0xf82060c2b504a6)) (q (w 0x13a413787810772 0xaa40b781e281b3 0x37602680d9009a 0x80c071c3750c25) (w 0x53439a40e785da 0x12cc234813102b6 0x62c22a833f06ce 0x6d413a80e70c16))) (q (q (w 0x182a086c2ed05c6 0x43425a833f01ce 0x39e17682e3036a 0x61c0c1802500b5) (w 0xa5427484a2804b 0x12041a281b304de 0x43629a83e50942 0x1ba4086811f0179)) (q (w 0x436240850509d2 0x1132094c1210fe5 0x4c615282a70372 0x2c432c825f0099) (w 0x606191805a82f7 0x1bec0e7817b0c89 0x5ee1c180b10cb2 0x41c08a81bb01c1)))) (q (q (q (w 0x82c04340d181a2 0xd1406040878512 0x38612984b501d6 0x1dba0c3c4ef0a6d) (w 0x840748001036a 0x14d432c4021867e 0x3a61c1817b0162 0x5ee240800104a5)) (q (w 0x68615483d90965 0x8fa0d4c20305d9 0x240ad83df077e 0x1a942728021068e) (w 0xdfc1bb833f0d3a 0x179411b862f02e6 0x196429a80e90482 0x861c186fb0162))) (q (q (w 0x2c61f180090965 0xf8a074c17b068a 0xa340da41ad8586 0x4440d9c2a7055a) (w 0x28a0dcc2bb0486 0x28c2d541cd84da 0x86322825f0042 0x131a013c02707cd)) (q (w 0xb8c0dd41cf836a 0x756045842083a7 0xa9c0ebc28d0375 0x620fcc2ad03b3) (w 0xb7407040198042 0xafc004854e8043 0x83a070c33f06ce 0x3ac0604207847a))))) (q (q (q (q (w 0xaec1b3831701d7 0x4163488104842f 0x87e15a82a10605 0x181c06680c90669) (w 0x1f82066c105073a 0x89e19a81058192 0x23a118c3770ca9 0x392047c2a1058e)) (q (w 0xe9c06b83e10112 0x15bc04780150562 0x561018315068e 0xcd4044c0cf0c69) (w 0x60408d40d786d2 0x5411840e58306 0x35c05585990442 0xcd200ac0cd06d2))) (q (q (w 0x4e206bc35b00ca 0x35c00a411b823a 0x54133810481af 0x8f4068401581ae) (w 0xdc0eb82ac81a3 0x32416e80a50492 0xa9a01bc015009a 0xb7408f823d0512)) (q (w 0x25418f810881af 0x3b409b41058622 0x5840bd834500ee 0x92408282fd05fe) (w 0xa2c0dd8057055a 0x86c16e828d052a 0xb740e882b5009a 0xa2c0824077809a)))) (q (q (q (w 0x42602682dd052a 0x17442c783b303a2 0xa5c03b811d8bc2 0x4203bc04d05ba) (w 0xab4124810903aa 0xa3414a81bb00ae 0x4600a804d05ba 0x4415481d305d9)) (q (w 0x13416e80010902 0x1dc08e80150436 0xdc02682dd052e 0xc12008c0150436) (w 0x7cc07680b104ea 0x90c0bd8037868a 0xa3414a81bb059e 0x1340e882dd009a))) (q (q (w 0x764167407785ba 0x13400880770466 0x4600a82dd052e 0x3b405882750e69) (w 0x1de0bd834503e6 0xd1408d8203004d 0x48413580768213 0xb7414682950376)) (q (w 0xb741544077802a 0x47610185a68237 0x4de08f826b0b25 0x1dc09b81e30235) (w 0x174203bc011002a 0x46008807704d6 0x39a03bc26b0c09 0xa52073c2dd02f6)))))))) (q (q (q (q (q (q (q (w 0x47c16e828d0212 0x46e1d581e68213 0xb7408f824303f1 0xa3401b8294826f) (w 0xde0f182dd0552 0x9d40ad814d0609 0x113414582ed0342 0xb740bd81e3006e)) (q (w 0x5400881370b1e 0xa340da81088023 0x42608c8015006f 0xb74154817b0035) (w 0x4400a8109009a 0x6c13680108037 0x3d412181b28037 0xb7400d858f023e))) (q (q (w 0x12e2008c011002a 0x12e200dc2970512 0xa5c00d8131047a 0x3ea00dc01505ba) (w 0x78c10340f58512 0x6c07a826b0c06 0xaa200dc015026e 0x3ee13580f5809a)) (q (w 0x21c2c9828903c6 0x6c2ca801505ba 0xa24414401b8022 0x42600d8011002a) (w 0x9a431680a30c05 0x5408f801105ba 0x6c13681090036 0xbb42d182528213)))) (q (q (q (w 0xb7415581b505c6 0x11342d181788233 0x164c11b86c50232 0x1654105828904d2) (w 0x5400c81090b1e 0x1902008c01b0022 0x5ca00dc20306ee 0xacc16a406180c2)) (q (w 0x9ec13c8067007e 0xc400d81ff0a12 0x3a4277826f087e 0xa340dd82dd052e) (w 0x6e14a812100f6 0xb0c0f980ed0f71 0x6c030834504ea 0x5416e828d052a))) (q (q (w 0xdc403e401b8032 0xb74101861301ce 0x3b40a680128063 0x2cc0bd81a1038a) (w 0x9d410182dd0282 0x1dcc01882e30376 0x6ec15483d907ae 0x1ee2009c2dd05c6)) (q (w 0xb2410a80ed029a 0xaa422683d90026 0xb7417182750376 0xbb4164801c8027) (w 0x5416e801b0026 0x6ec07d40138032 0x4c16e828905c6 0x181200dc0150022))))) (q (q (q (q (w 0x3d400d801d84be 0x21c14482e30376 0x5416e80110026 0xce422683e48037) (w 0x3d413587350592 0xac414482ed010e 0xb74009812b0542 0x5400d81e3002a)) (q (w 0x3b43e040138022 0xa54161834503e6 0x6e13a82e305ba 0xb2410a80ed033d) (w 0xb8c16e844d07b2 0xb7400d82a904ea 0x4e200dc01503c6 0x5416e82950242))) (q (q (w 0xbb416482988063 0x4c0f1801b0062 0x1892009c01505ba 0xd440b1819508ea) (w 0x1afc1f48217033a 0x4ec21f846d0d82 0x80c16182cb04de 0x6e14681b50512)) (q (w 0xd1412981b50161 0xa54090801b0d82 0x6e23682dd051a 0x58c0ca81870cf9) (w 0xbbc0ce84d506a2 0x1b0429c82b5042e 0x10fc23682dd02f6 0x652018c01b0276)))) (q (q (q (w 0x189426a835102c6 0x94c10b82ef033a 0x6d401886c1056a 0x11b416e82e30406) (w 0x6400a801b0276 0xbb436082528063 0x11b416e8031007f 0xc600c80150036)) (q (w 0x6741a881790531 0x94c029836709aa 0x80c0da86c10042 0x6c23682dd05c6) (w 0xc41058019002a 0x6c01f80110026 0x11b4008801505ba 0x4c17980190026))) (q (q (w 0x4e04883108023 0xb7400dc345004d 0xa54090828d00de 0x8600a80110406) (w 0x6a013c25f0079 0x6ba00dc06f0242 0xd1404783e30012 0xa2c16e80570036)) (q (w 0x484008828d00de 0x6e0108015052a 0x45c16382ff0259 0x6c1a280b107c6) (w 0x44146806f05ba 0x8400a82950242 0x860bf80268037 0xa5400882dd0252)))))) (q (q (q (q (q (w 0x3d200dc01b002a 0x5416e81f70042 0x5408780110036 0x6dc07a40118036) (w 0x443f081ca802b 0x132c13f401b8206 0x28c33340218022 0x6e00d802104ce)) (q (w 0x6c010837f044d 0xcd200dc02104ce 0x1bfc2c9402186f6 0xa340e78294804f) (w 0xa9408582a68063 0x9b40dc40318062 0xfe134816e807b 0x18604d80ad0615))) (q (q (w 0xa9415681150529 0xc615d803080cf 0x3aa037c4d9055d 0xaec0838115036a) (w 0xf401f407b84a6 0xe0c2cb408f8036 0x44047825d0123 0x39e0db831a811f)) (q (w 0xad411282db05c9 0x19c08881d881d3 0x19c0db858e81d7 0xd2075c2bb01d6) (w 0x8bc00d82470f16 0x3ae047801b01d6 0x3ac03bc25f00ed 0x4f40fe821281d7)))) (q (q (q (w 0x64075801b047a 0x441bc802e81d7 0xa5402b808b0c16 0x23c0f182bb0552) (w 0x1dc075801b0222 0x78c033402f845e 0x6c01780770576 0xbe0088383011e)) (q (w 0x162033c0a30499 0x6c1bd82bb0192 0xc2045c02f0022 0xbc04583250486) (w 0x90406a401b8036 0x6c1c18010805f 0x1cf40e480ba8023 0x6200dc27d0b5a))) (q (q (w 0xc600885051072 0xfc01880c901b5 0x6e16f801a8063 0xfa018c26d0061) (w 0x23e063808b839a 0x14d40fb826d059d 0x23c018803f0482 0x22c2d1858e8177)) (q (w 0x70a06ac0190176 0xe8c0e383b908d6 0x141420083970736 0x10fc2cd801109d2) (w 0x6405d808b0b1e 0x23c06a8367067e 0x10bc18240eb8062 0xbec070811b074e))))) (q (q (q (q (w 0x84419480eb00fa 0xc40478535007e 0x19a047c0d50116 0x10fc047859f0582) (w 0x2ec045858f0276 0x9b401f801908da 0x9040fb82ce8117 0x23417d408f8a6a)) (q (w 0x16205dc535009a 0xfc05d80d586fe 0xc40f085350116 0xc6045817304da) (w 0x40a01fc25f0c7d 0x68c072408b873a 0x7142268121028e 0x2ec29a81e305f6))) (q (q (w 0x32408140bb8166 0x5cc19240e18172 0x14d406c82a881cb 0x44046804d03c6) (w 0x3ae03b80d98062 0x9412f84650d65 0xe9c1d580090966 0x14d405d833f00d6)) (q (w 0x4401880f703c6 0x9606c80e501d6 0x9405dc0ab00ed 0x32405c802581b2) (w 0x38205cc02506d2 0x9601280b904c6 0x2e601280630995 0x1da06cc4810429)))) (q (q (q (w 0x38605c803102ca 0x904100807f0559 0x163a03fc125036e 0x14d403f80e586fe) (w 0x44018848508d2 0x3841d280770172 0x120410e836680ff 0x5f419f84b3096e)) (q (w 0x1214234837f0b2a 0xe940f1853501ee 0x44070807700fe 0x2e400c80250062) (w 0x2e429a80588033 0x941148019004a 0x23c07240198032 0x22400c803102ca))) (q (q (w 0x2f203fc02500c6 0x14d418082ad006a 0x134018807f03c6 0x9403183690032) (w 0xcfc0be407f80fe 0x9bc25184810966 0x240f1853501ea 0xc42748025016e)) (q (w 0x4403f8019009a 0x22609f860480ff 0x2c419f837d0c15 0x13cc2d684810772) (w 0x78c29a80d10972 0x4fc00880630112 0x9400c804d00fe 0x6402683010062))))))) (q (q (q (q (q (q (w 0x96406786068023 0x4401280630c6a 0x6629a807c8023 0x4419a863f04b2) (w 0x961bd8011804a 0x1842018c383018d 0xcec013406380ce 0x18fc12c8062804f)) (q (w 0x2940134063804a 0x324302402780c6 0x461c1801080c7 0x3240144027804e) (w 0xa4419580788053 0x19e1fd8107022a 0x9c12f80110b2d 0x9c012803e8023))) (q (q (w 0x4405d8026804b 0x26412884468023 0x92013c23d0196 0x961ff80118022) (w 0xc640f781eb0ba1 0x974031403f8022 0x23406e4063807e 0x9b401f407d8a6a)) (q (w 0x50c302403f80c6 0x1a41b986130852 0x6aa031c01102da 0xc5c196819d05b2) (w 0xa4c003806d03f6 0xaec06081bd05ca 0x1a412b82b504a6 0x1f2003c01102da)))) (q (q (q (w 0x5fc301800700c6 0x7ac0084007803a 0x324036c26d00c7 0x1e01f800700fb) (w 0x1e003807d0205 0x1cd201fc1490089 0x49a022c2b10542 0x8ec00f407f84da)) (q (w 0x7e00883fb0092 0xa0c24080690525 0xeec282816d033a 0x57a024c0110c26) (w 0xfec10d804907ea 0x138401380d3003e 0x434050401f8022 0x7c04c80a90bb6))) (q (q (w 0x114029401f804e 0x440b6806904ae 0xfec05e801f0512 0xfc1514007800e) (w 0x63c05e801109c2 0x13840084007800e 0x9e2298010803f 0x4201fc4e30021)) (q (w 0x1144008404582a6 0x22618c80108093 0x4204cc29f0021 0xfe400840a187ee) (w 0x2a62078010814b 0x42058c4070021 0x113c00840b985a2 0x32e0a580108177))))) (q (q (q (q (w 0x42067c15d0021 0x9437b40d3881a 0x3763b28010804b 0x42070c1450021) (w 0x70400840e58af2 0x3b63ae801081d7 0x42083c1550021 0x1c84008410987de)) (q (w 0x43636680108217 0x42087c6710021 0xac00841158bee 0x45e20480108057) (w 0x4208cc1df0021 0x794008411b8a8e 0x4961c980108243 0x42094c1e90021))) (q (q (w 0x5b4008406980d2 0x4b612d80108257 0x42098c6510021 0x4d4008403b8076) (w 0x4de0df8010826b 0x4209cc1490021 0x53c008413b82b2 0x4ce0998010827b)) (q (w 0x4209fc2710021 0x9cc00841418546 0xe601c8010828b 0x42062c0c50021) (w 0x18dc00841478316 0x1e03e80068023 0x2c4016826b0139 0x4e4034812b0112)))) (q (q (q (w 0xb6003801f0282 0x1e0168269000d 0x1bf2016c381034d 0x3a203ec259013a) (w 0x5d204ec21f06ce 0x38607080b185a6 0x10a409580690285 0x1502074c6050c06)) (q (w 0x1c13581110602 0x96402340e981d2 0x1c18740478322 0x11e02380e90283) (w 0x4ec05382b70151 0x25c08481cd007e 0x11c09581410486 0xfc022812c81d3))) (q (q (w 0x1a406d8098825b 0x1c09585050ab2 0x11e0748469008e 0x42404b80a70ac9) (w 0x8600380208133 0x78c2574047808e 0x94c03482bb0112 0x3a20a1c16f01d3)) (q (w 0x11c074c14304d2 0x46c0fd80c08287 0xd9c12982bb042e 0x82408382b68183) (w 0x90401f80dd0212 0x4ac02280d301bb 0x41e0a18427007e 0xb9407f80b705e5)))))) (q (q (q (q (q (w 0x94c03481b900f6 0x18c15a80070256 0x11e0838143008e 0x1ee09b80a70d25) (w 0x840a1806d008d 0xdbc00d86128043 0x181404980070c22 0xcfc13481208037)) (q (w 0x6c30140478a6a 0x66a00dc021008e 0xcfc038812f02ce 0x199c09e808900a2) (w 0x109c303818f06fe 0x6c1ce8007066a 0x6e04580c10042 0x11e00d80ed0251))) (q (q (w 0x6c02380df0251 0x94c11080748037 0x6f2023c2b50256 0x4ac1298221026a) (w 0x12da023c047098a 0x14d419f81e30112 0xec17f873480a3 0x14d413b833f0106)) (q (w 0x1d1c257407186ce 0x14d40f180890552 0x1414026807580d2 0x20e049802102de) (w 0x134049850500e9 0x22c04182690042 0x24e0c6809c8107 0x4c0dd829501e9)))) (q (q (q (w 0x4e02682dd05c6 0x8403480c1008d 0x88404482be813b 0x1a402340c184a6) (w 0x25604a85da81bf 0x276041809d0205 0x13416e801307c1 0xa840ad80928027)) (q (w 0x188a049c12b05b6 0x3fe17e82ff0766 0xa5c00380930026 0x6c134802105ba) (w 0x37a009c09d0106 0x27400981930182 0x74009c0210106 0x6c13580128037))) (q (q (w 0x6e04480e08027 0x76003806903c6 0xcfc08d803b0311 0x94c0348221008e) (w 0x54432a40478256 0xcd4132812306de 0x1c095802b000e 0x3740318045084e)) (q (w 0x114095842701a6 0xcd2015c013007e 0x11a40fa82110032 0x840158007025a) (w 0xbcc03140198026 0x1acc21782be8057 0xbfc004825d022e 0x1c09580b705fa))))) (q (q (q (q (w 0x28c29a804d007e 0xae03480630056 0x3c12581090245 0x6401580070146) (w 0x4c03680210026 0x1d2009c021008e 0x13a4302850504ba 0x1c2a04019809a)) (q (w 0x13400c80218602 0x1c00783690282 0x66074800f80ee 0x11c00c87e104fd) (w 0xcd40f8826b001e 0x184a007c0070032 0x1c30880c506d6 0x3c038800f0026))) (q (q (w 0x314003820c8033 0x6400781a50026 0xcfc01d80fe8057 0xa5c003853505f6) (w 0x3c00c802b0222 0x7409980948033 0x1a4079860504ba 0x4c282823d07f6)) (q (w 0x662748019001e 0x6400781110041 0x14c02f806e8033 0x64144823d07f6) (w 0x1dc009800f0222 0xbe42c0400f8116 0x26c05680610612 0xfc1fd82370212)))) (q (q (q (w 0xdfc0634019840a 0x1c00c801d866a 0x3c051800f0026 0x45413080b68033) (w 0x424067809b05ba 0x8dc03387c9010e 0x9fa010c03f000e 0x84003833500ca)) (q (w 0x11c009800f0032 0x1e00780a30032 0x1a009c26d00f5 0xa2003c00f00da) (w 0x1812007c0af00fa 0x1c30185d10066 0x29409c81308033 0x4e4012810a8043))) (q (q (w 0x82012c16f014a 0x324007802504d2 0x3aa010c0bf001f 0x1784017802701ba) (w 0x18fc072862b0066 0x3c01080db000e 0x2b415e400f86f6 0x1212010c09b014a)) (q (w 0x9600384390362 0x5bc013c0bb00a1 0x3c0138269001e 0x9c04782f28053) (w 0x5c092805c8057 0x7ec1f180fd0786 0x12b425a8009036a 0x12e400084810236))))))))) (q (q (q (q (q (q (w 0xa5c19f85350176 0xac0138007009a 0x26007802901ee 0x32c098400f80ee) (w 0x27c00883830456 0x1fb200bc00f0166 0x5c004832504be 0x424053800a802f)) (q (w 0x4da005c243012e 0xa612180a71002 0x2e00b800b001d 0x2c004826d004d) (w 0xd8402a819a8013 0x5d405c818300ae 0x240448119027a 0xb2005c00703ee))) (q (q (w 0x12400d400f8012 0x5e00481b7027a 0x2240cc82d3032d 0x1240fb813d0232) (w 0x6e0038009048e 0x1a8a005c00b002d 0xaec0f182a904de 0xa440054017800e)) (q (w 0xd1402480e7002a 0x512005c5350242 0x83c00d804b003e 0x5ac05e80350006) (w 0x7dc0248089027a 0x3c0b780070ba2 0x3c005878a8007 0xa005c00304d6)))) (q (q (q (w 0x1692001c00b04d2 0x3ea005c17302fa 0x1a8c3d3401584de 0x14d40f18015000e) (w 0x5605e8003001e 0x36200dc1730b35 0xa1c1488519068a 0x7e044853504de)) (q (w 0x13ac29a81e301f6 0x2f400780070a0a 0x5605e8269002a 0x14d40f1801f01e9) (w 0x14d40688018804f 0x1df425c402b82fe 0x78c01380f503fa 0xac00382970a6a))) (q (q (w 0x9e003850509d6 0x81a00cc17f0031 0x13ac0f18019003e 0x9c13580070a0a) (w 0xf841cb80248033 0x141408f84eb0226 0x1c30181690a6a 0x3c4004860b01c6)) (q (w 0x1040c2401f8a6a 0x1c0b4828103b6 0x9a400f8018804f 0x54001800f0032) (w 0x12d404281ac8007 0x2414a83450072 0x2a00ac1f705ba 0x1c03986610102))))) (q (q (q (q (w 0xc00780090017 0x7e0f180f48033 0x1240fb801501f1 0xbb2015c11f02fe) (w 0xdd43098203006e 0xb7401585d102f6 0xae30180090c16 0x12412380150f11)) (q (w 0x7a00ac11f05ba 0x5c2f0401f85ba 0xa2c08283b3011a 0xa5c25c801f052a) (w 0x5600a811f05ba 0x40419980a102ad 0x2841508156802f 0x1e400b83750aba))) (q (q (w 0x22410a83450672 0xbb413a820305c6 0x5e00380010902 0xac134826b0029) (w 0x35c00780190006 0xe00780030032 0x19ea007c0b10151 0x2400180c906f6)) (q (w 0x540048170802b 0x1c3415b813e802b 0x86406480ad09ba 0xfc04d8109022a) (w 0x4342b240198006 0x5d410483610046 0x78c0f681370306 0xc01f813b0112)))) (q (q (q (w 0x2ac087401f800e 0x2402480a70022 0x26404b8045007e 0x3a008c0030486) (w 0x24064808903c6 0xc010813b007e 0x561c08014801f 0x8b416981770bc5)) (q (w 0x78c2ea81750152 0xfc09d80210112 0xbcc001808f0012 0xc093808f0b1e) (w 0x8600180a3002a 0xc00f82410185 0x86010826d0042 0x3ba015c37f0b3d))) (q (q (w 0x9c05a84bf086e 0xa1401580430abe 0x9402c839b03ba 0x10e428280030a6a) (w 0x120c0b480090036 0x3c06480070002 0x5400182970972 0x8c02d400f8042)) (q (w 0x78c25981750672 0x4ec29a806b0112 0x424080150006 0x3c13680070042) (w 0x8c027800e8047 0x8e0518002801f 0xc019826d0051 0x1c010800f0046)))))) (q (q (q (w 0x8c00182430026 0x97c00c400f801e 0x7c07685d50a12 0x240058003005e) (w 0xcc048400b801e 0x19f2009c0070016 0x1b3c0c3826f0352 0x5a42cf863903fe)) (q (w 0x2416e80010902 0x20406a4019800e 0xc00480730c82 0x3c2cb800705ba) (w 0xbb4006811c803f 0x1b3c111826f002e 0x641ba801f03fe 0x120400d801305ba))) (q (q (w 0x24005800102d2 0x1400384eb001e 0xa2002c0110003 0x3c0018033007a) (w 0x1600380050002 0x90c002807f00f5 0xa000c0030002 0x600a800101ee)) (q (w 0x51c0b940038062 0x7400080c70006 0x406640038002 0x1f84000c0010996) (w 0x140518002800b 0x104ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479892 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1250 57),(R (R Z2562 u58 58) u178 178),Z4016⟩,⟨(R u71 Z365 71),Z1571,Z2806,Z4108⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),(R u121 Z3040 121),(R u71 Z751 71)⟩,⟨(R (R Z992 u28 28) u148 148),(R u60 (R u44 Z2240 44) 60),Z3924,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1364 u28 28) u155 155),Z2637,Z4036⟩,⟨(R u74 Z477 74),Z1652,(R u120 Z2895 120),Z4139⟩,⟨Z804,(R u101 Z1939 101),Z3256,Z804⟩,⟨Z1022,(R u62 Z2345 62),Z3949,Z1022⟩⟩,⟨⟨Z160,Z1431,(R u60 Z2667 60),(R Z4057 u93 93)⟩,⟨Z503,Z1726,(R u57 Z2927 57),Z503⟩,⟨Z891,Z2055,Z3384,Z891⟩,⟨(R u7 Z1137 7),Z2411,Z3970,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1511 30),(R u101 Z2734 101),Z4083⟩,⟨(R (R Z646 u69 69) u93 93),Z1813,(R u121 Z2980 121),(R (R Z646 u69 69) u93 93)⟩,⟨Z914,(R Z2218 u108 108),Z3896,Z914⟩,⟨Z1210,(R Z2484 u108 108),Z3990,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),Z2589,Z4021⟩,⟨(R u71 Z369 71),Z1586,(R u120 Z2834 120),Z4116⟩,⟨Z788,(R u101 Z1898 101),(R u62 (R u57 Z3112 57) 62),Z788⟩,⟨Z997,(R u101 Z2304 101),Z3930,Z997⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1384,Z2643,Z4040⟩,⟨(R u74 Z481 74),(R Z1656 u94 94),(R u120 Z2901 120),Z4146⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),Z3260,(R u65 Z849 65)⟩,⟨(R (R Z1073 u69 69) u93 93),Z2359,Z3953,(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨Z183,(R Z1444 u124 124),(R u120 Z2679 120),(R Z4064 u93 93)⟩,⟨Z526,Z1750,(R u121 Z2933 121),Z526⟩,⟨Z897,(R u121 Z2096 121),Z3550,Z897⟩,⟨(R u71 Z1165 71),Z2418,Z3974,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u62 (R u30 Z1518 30) 62),Z2753,Z4087⟩,⟨(R u74 Z689 74),(R Z1865 u108 108),(R u60 (R u57 Z3000 57) 60),(R u74 Z689 74)⟩,⟨Z926,Z2222,Z3904,Z926⟩,⟨(R u120 Z1217 120),Z2488,Z3999,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,Z2593,Z4025⟩,⟨(R u74 (R u65 Z418 65) 74),Z1598,Z2843,Z4121⟩,⟨Z796,Z1905,(R (R Z3155 u93 93) u126 126),Z796⟩,⟨Z1002,(R u101 Z2316 101),Z3941,Z1002⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1391,Z2647,Z4045⟩,⟨(R u74 Z485 74),(R u37 (R u1 Z1672 1) 37),(R u120 Z2908 120),Z4161⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),(R u120 Z3299 120),Z859⟩,⟨(R u30 Z1091 30),(R Z2376 u126 126),Z3960,(R u30 Z1091 30)⟩⟩,⟨⟨Z187,(R u30 Z1502 30),(R u120 Z2686 120),Z4069⟩,⟨Z540,Z1758,(R u121 Z2937 121),Z540⟩,⟨Z904,Z2117,Z3665,Z904⟩,⟨(R u71 Z1172 71),Z2435,Z3981,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1554,(R u120 Z2780 120),Z4094⟩,⟨(R u71 Z733 71),(R Z1869 u108 108),(R u57 Z3011 57),(R u71 Z733 71)⟩,⟨Z947,(R u44 Z2227 44),Z3914,Z947⟩,⟨(R u120 Z1223 120),(R u57 Z2499 57),Z4004,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1336 u94 94),(R Z2616 u179 179),Z4029⟩,⟨(R u74 Z470 74),(R u30 Z1608 30),(R u120 Z2886 120),Z4132⟩,⟨Z800,(R u101 Z1935 101),(R (R Z3233 u64 64) u191 191),Z800⟩,⟨Z1018,(R u62 Z2332 62),Z3945,Z1018⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1423,(R u60 Z2656 60),(R Z4053 u93 93)⟩,⟨(R u74 Z491 74),(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57),(R u74 Z491 74)⟩,⟨Z876,(R u120 Z2051 120),Z3321,Z876⟩,⟨(R Z1124 u94 94),Z2382,(R Z3964 u93 93),(R Z1124 u94 94)⟩⟩,⟨⟨Z293,(R u62 (R u30 Z1507 30) 62),(R u37 Z2703 37),Z4073⟩,⟨Z577,Z1765,(R u121 Z2941 121),Z577⟩,⟨Z908,Z2170,Z3820,Z908⟩,⟨Z1183,Z2470,Z3985,Z1183⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1564,(R u120 Z2792 120),Z4104⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),(R u121 Z3036 121),(R u71 Z742 71)⟩,⟨Z961,(R u44 Z2234 44),Z3920,Z961⟩,⟨(R u120 Z1227 120),(R u121 Z2523 121),Z4008,(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),(R (R Z2563 u58 58) u178 178),Z4017⟩,⟨(R u71 Z366 71),Z1572,Z2817,Z4113⟩,⟨Z768,(R u101 Z1892 101),(R u121 Z3041 121),Z768⟩,⟨(R (R Z994 u28 28) u148 148),(R u60 (R u44 Z2242 44) 60),Z3926,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z1365 u28 28) u155 155),Z2639,Z4037⟩,⟨(R u74 Z478 74),(R Z1653 u94 94),(R u120 Z2896 120),Z4140⟩,⟨Z805,(R u101 Z1941 101),Z3257,Z805⟩,⟨Z1050,(R u62 Z2346 62),Z3950,Z1050⟩⟩,⟨⟨Z161,Z1432,(R u120 Z2674 120),(R Z4058 u93 93)⟩,⟨Z522,Z1728,(R (R (R u57 Z2929 57) u58 58) u185 185),Z522⟩,⟨Z892,(R u120 Z2056 120),Z3388,Z892⟩,⟨(R u7 Z1149 7),Z2412,Z3971,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u62 (R u30 Z1513 30) 62),(R u101 Z2736 101),Z4084⟩,⟨(R (R Z651 u69 69) u93 93),Z1814,(R u121 Z2981 121),(R (R Z651 u69 69) u93 93)⟩,⟨Z917,(R Z2219 u108 108),Z3898,Z917⟩,⟨(R u120 Z1212 120),Z2485,Z3991,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1276 121),Z2590,Z4022⟩,⟨Z386,Z1588,(R u120 Z2837 120),Z4117⟩,⟨Z790,(R u101 Z1899 101),(R u57 Z3118 57),Z790⟩,⟨Z999,(R u101 Z2307 101),Z3938,Z999⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1388,Z2644,Z4041⟩,⟨(R u74 Z482 74),Z1657,(R u120 Z2902 120),Z4147⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1974 7) 37),Z3261,(R u65 Z851 65)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2366,Z3954,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨Z184,(R Z1445 u124 124),(R u120 Z2680 120),Z4066⟩,⟨Z529,Z1752,(R u121 Z2934 121),Z529⟩,⟨Z899,(R u121 Z2100 121),Z3644,Z899⟩,⟨(R u71 Z1167 71),Z2420,Z3975,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 (R u30 Z1519 30) 62),Z2760,Z4088⟩,⟨(R u74 Z696 74),(R Z1866 u108 108),(R u60 (R u57 Z3001 57) 60),(R u74 Z696 74)⟩,⟨Z932,(R u44 Z2224 44),Z3906,Z932⟩,⟨Z1219,(R u57 Z2490 57),Z4000,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2594,Z4026⟩,⟨(R u65 Z427 65),(R Z1603 u93 93),Z2845,Z4123⟩,⟨Z797,(R u101 Z1932 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z797⟩,⟨Z1005,(R u101 Z2317 101),Z3942,Z1005⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1392,(R u60 Z2649 60),Z4049⟩,⟨(R u74 Z486 74),(R u37 (R u1 Z1677 1) 37),(R u120 Z2909 120),(R u74 Z486 74)⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3300,Z864⟩,⟨(R u30 Z1094 30),(R Z2378 u126 126),Z3961,(R u30 Z1094 30)⟩⟩,⟨⟨Z188,(R u30 Z1503 30),Z2689,Z4070⟩,⟨Z546,Z1760,(R u121 Z2938 121),Z546⟩,⟨Z905,(R u74 Z2150 74),Z3666,Z905⟩,⟨(R u71 Z1174 71),(R (R Z2459 u64 64) u176 176),Z3982,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1558,(R u120 Z2783 120),Z4101⟩,⟨(R u71 Z736 71),(R Z1870 u108 108),(R u57 Z3012 57),(R u71 Z736 71)⟩,⟨Z948,(R u60 (R u44 Z2229 44) 60),Z3916,Z948⟩,⟨(R u120 Z1224 120),(R u57 Z2503 57),Z4005,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,(R Z2618 u179 179),Z4033⟩,⟨(R u74 Z472 74),Z1637,(R u120 Z2887 120),Z4133⟩,⟨Z801,(R u101 Z1936 101),(R (R Z3234 u64 64) u191 191),Z801⟩,⟨Z1019,(R u62 Z2335 62),Z3946,Z1019⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1425,Z2657,(R Z4054 u93 93)⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),Z493⟩,⟨Z877,Z2052,Z3322,Z877⟩,⟨Z1125,Z2388,Z3965,Z1125⟩⟩,⟨⟨(R Z295 u69 69),(R u30 Z1508 30),(R u37 Z2712 37),Z4074⟩,⟨(R u74 Z583 74),Z1773,(R u121 Z2942 121),(R u74 Z583 74)⟩,⟨Z909,Z2183,Z3854,Z909⟩,⟨Z1194,Z2475,Z3986,Z1194⟩⟩,⟨⟨Z334,Z1565,(R u120 Z2795 120),Z4105⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),(R u121 Z3037 121),(R u71 Z745 71)⟩,⟨Z964,(R u60 (R u44 Z2235 44) 60),Z3921,Z964⟩,⟨(R u120 Z1228 120),(R u121 Z2525 121),Z4009,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R (R Z2567 u58 58) u178 178),(R Z4018 u93 93)⟩,⟨(R u71 Z367 71),Z1584,(R Z2829 u56 56),Z4114⟩,⟨Z778,(R u101 Z1895 101),(R u62 (R u57 Z3106 57) 62),Z778⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 (R u44 Z2243 44) 60),Z3927,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1366 u28 28) u155 155),Z2641,Z4038⟩,⟨(R u74 Z479 74),(R Z1654 u94 94),(R u120 Z2898 120),Z4141⟩,⟨(R u65 Z840 65),Z1958,Z3258,(R u65 Z840 65)⟩,⟨Z1053,(R u62 Z2348 62),Z3951,Z1053⟩⟩,⟨⟨Z179,Z1434,Z2676,(R Z4059 u93 93)⟩,⟨Z523,Z1732,(R u121 Z2931 121),Z523⟩,⟨Z894,(R u120 Z2057 120),Z3390,Z894⟩,⟨(R u71 Z1161 71),Z2414,Z3972,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z316 7),(R u62 (R u30 Z1515 30) 62),(R u101 Z2742 101),Z4085⟩,⟨Z652,Z1817,(R u121 Z2982 121),Z652⟩,⟨Z919,(R Z2220 u108 108),Z3900,Z919⟩,⟨Z1213,(R Z2486 u108 108),Z3993,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1277 121),Z2591,Z4023⟩,⟨Z387,Z1589,(R u120 Z2839 120),Z4119⟩,⟨Z791,(R u101 Z1901 101),(R u121 Z3142 121),Z791⟩,⟨Z1000,(R u101 Z2310 101),Z3939,Z1000⟩⟩,⟨⟨(R u65 Z71 65),Z1389,Z2645,Z4042⟩,⟨(R u74 Z483 74),(R Z1658 u94 94),(R u120 Z2906 120),Z4152⟩,⟨(R u65 Z854 65),(R u101 (R u71 Z1988 71) 101),Z3262,(R u65 Z854 65)⟩,⟨Z1076,Z2368,Z3955,Z1076⟩⟩,⟨⟨Z185,(R Z1473 u157 157),Z2683,Z4067⟩,⟨Z532,Z1753,(R u121 Z2935 121),Z532⟩,⟨Z901,(R u121 Z2102 121),Z3651,Z901⟩,⟨(R u71 Z1169 71),Z2427,Z3979,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 (R u30 Z1520 30) 62),(R u62 Z2771 62),Z4091⟩,⟨(R Z702 u94 94),Z1867,(R u60 (R u57 Z3002 57) 60),(R Z702 u94 94)⟩,⟨Z935,(R u44 Z2225 44),(R Z3908 u93 93),Z935⟩,⟨(R u120 Z1221 120),(R u57 Z2493 57),(R Z4001 u93 93),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u74 Z1317 74),Z2607,Z4027⟩,⟨(R u74 Z467 74),(R Z1605 u93 93),Z2850,Z4130⟩,⟨Z798,(R u101 Z1933 101),Z3211,Z798⟩,⟨Z1008,Z2325,Z3943,Z1008⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1393,Z2650,(R Z4050 u93 93)⟩,⟨(R u74 Z488 74),(R u37 (R u1 Z1678 1) 37),(R u120 Z2910 120),(R u74 Z488 74)⟩,⟨Z865,Z2048,(R u120 Z3310 120),Z865⟩,⟨Z1106,(R Z2380 u126 126),Z3962,Z1106⟩⟩,⟨⟨Z189,(R u62 (R u30 Z1504 30) 62),(R u120 Z2692 120),Z4071⟩,⟨(R u44 Z555 44),Z1761,(R u121 Z2939 121),(R u44 Z555 44)⟩,⟨Z906,(R u74 Z2152 74),Z3754,Z906⟩,⟨(R u71 Z1175 71),Z2463,(R Z3983 u93 93),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1559,Z2786,Z4102⟩,⟨(R u71 Z739 71),(R u37 Z1873 37),(R u57 Z3014 57),(R u71 Z739 71)⟩,⟨Z952,(R u60 (R u44 Z2231 44) 60),Z3918,Z952⟩,⟨Z1225,(R u121 Z2516 121),Z4006,Z1225⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z1362 u28 28) u155 155),(R Z2619 u179 179),(R Z4034 u93 93)⟩,⟨(R u74 Z473 74),Z1638,(R u120 Z2888 120),Z4134⟩,⟨Z802,(R u101 Z1937 101),Z3251,Z802⟩,⟨Z1020,(R u62 Z2341 62),Z3947,Z1020⟩⟩,⟨⟨Z141,Z1426,(R u60 Z2661 60),(R Z4055 u93 93)⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z496⟩,⟨Z879,(R u120 Z2053 120),Z3324,Z879⟩,⟨(R Z1126 u94 94),Z2404,Z3967,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z296 u69 69),(R u62 (R u30 Z1509 30) 62),(R u37 Z2716 37),Z4078⟩,⟨(R Z597 u108 108),Z1787,(R u121 Z2943 121),(R Z597 u108 108)⟩,⟨Z910,Z2188,Z3868,Z910⟩,⟨Z1199,Z2476,Z3988,Z1199⟩⟩,⟨⟨(R u7 Z341 7),Z1566,Z2798,Z4106⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),(R u121 Z3038 121),(R u71 Z746 71)⟩,⟨Z969,(R u60 (R u44 Z2237 44) 60),Z3922,Z969⟩,⟨(R u57 Z1239 57),(R u121 Z2529 121),Z4011,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1270 121),Z2588,Z4019⟩,⟨(R u71 Z368 71),Z1585,(R u120 Z2833 120),Z4115⟩,⟨Z787,(R u101 Z1896 101),(R u62 (R u57 Z3111 57) 62),Z787⟩,⟨(R (R Z996 u28 28) u148 148),Z2276,Z3928,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1372,Z2642,Z4039⟩,⟨(R u74 Z480 74),(R Z1655 u94 94),(R u120 Z2900 120),Z4142⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z3259,(R u65 Z843 65)⟩,⟨Z1056,Z2356,Z3952,Z1056⟩⟩,⟨⟨Z182,Z1437,Z2677,(R Z4060 u93 93)⟩,⟨Z525,Z1749,(R u121 Z2932 121),Z525⟩,⟨Z895,(R u121 Z2093 121),Z3445,Z895⟩,⟨(R u71 Z1163 71),Z2415,Z3973,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u62 (R u30 Z1516 30) 62),Z2748,Z4086⟩,⟨(R u74 Z683 74),Z1848,Z2999,(R u74 Z683 74)⟩,⟨Z922,(R Z2221 u108 108),Z3902,Z922⟩,⟨(R u120 Z1215 120),(R Z2487 u108 108),Z3998,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1282 u93 93),Z2592,Z4024⟩,⟨(R u1 Z402 1),Z1597,(R u120 Z2841 120),Z4120⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z794⟩,⟨Z1001,(R u101 Z2313 101),Z3940,Z1001⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1390,Z2646,Z4044⟩,⟨(R u74 Z484 74),(R u37 (R u1 Z1666 1) 37),(R u120 Z2907 120),Z4157⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1997 71) 101),(R u120 Z3298 120),(R u65 Z856 65)⟩,⟨(R u30 Z1087 30),Z2370,Z3959,(R u30 Z1087 30)⟩⟩,⟨⟨Z186,(R u30 Z1501 30),(R u120 Z2685 120),Z4068⟩,⟨Z535,Z1755,(R u121 Z2936 121),Z535⟩,⟨Z903,(R u121 Z2106 121),Z3663,Z903⟩,⟨(R u71 Z1171 71),Z2434,Z3980,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1553,(R u62 Z2773 62),Z4092⟩,⟨(R u7 Z723 7),(R Z1868 u108 108),(R u60 (R u57 Z3003 57) 60),(R u7 Z723 7)⟩,⟨Z945,(R u60 (R u44 Z2226 44) 60),Z3910,Z945⟩,⟨Z1222,(R u57 Z2497 57),Z4002,Z1222⟩⟩⟩,⟨⟨⟨Z35,(R u74 Z1328 74),(R Z2615 u179 179),Z4028⟩,⟨(R u74 Z469 74),Z1606,Z2858,Z4131⟩,⟨Z799,(R u101 Z1934 101),(R (R Z3232 u64 64) u191 191),Z799⟩,⟨Z1017,Z2329,(R Z3944 u93 93),Z1017⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1421,Z2651,(R Z4052 u93 93)⟩,⟨(R u74 Z490 74),(R u101 (R u65 Z1692 65) 101),(R u120 Z2911 120),(R u74 Z490 74)⟩,⟨Z868,(R u120 Z2049 120),Z3319,Z868⟩,⟨(R Z1123 u94 94),(R Z2381 u126 126),Z3963,(R Z1123 u94 94)⟩⟩,⟨⟨Z287,(R u30 Z1506 30),(R Z2697 u124 124),Z4072⟩,⟨(R u74 Z574 74),Z1763,(R u121 Z2940 121),(R u74 Z574 74)⟩,⟨Z907,(R Z2164 u108 108),Z3756,Z907⟩,⟨Z1182,Z2465,Z3984,Z1182⟩⟩,⟨⟨(R u71 Z332 71),Z1560,(R u120 Z2791 120),Z4103⟩,⟨(R u71 Z740 71),(R u37 Z1879 37),(R u57 Z3015 57),(R u71 Z740 71)⟩,⟨Z958,(R u60 (R u44 Z2233 44) 60),Z3919,Z958⟩,⟨(R u120 Z1226 120),(R u121 Z2519 121),Z4007,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1363 u28 28) u155 155),Z2632,Z4035⟩,⟨(R u74 Z476 74),Z1641,(R u120 Z2889 120),Z4135⟩,⟨Z803,(R u101 Z1938 101),Z3253,Z803⟩,⟨Z1021,(R u62 Z2343 62),Z3948,Z1021⟩⟩,⟨⟨Z155,Z1428,(R u60 Z2662 60),(R Z4056 u93 93)⟩,⟨Z499,Z1724,(R u57 Z2925 57),Z499⟩,⟨Z880,(R u120 Z2054 120),Z3328,Z880⟩,⟨(R Z1128 u94 94),Z2409,Z3968,(R Z1128 u94 94)⟩⟩,⟨⟨(R Z298 u69 69),(R u62 (R u30 Z1510 30) 62),(R u101 Z2729 101),Z4080⟩,⟨(R Z621 u5 5),Z1799,(R u121 Z2945 121),(R Z621 u5 5)⟩,⟨Z911,(R Z2217 u108 108),Z3895,Z911⟩,⟨(R Z1206 u56 56),(R Z2482 u108 108),Z3989,(R Z1206 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z1569,(R Z2804 u126 126),Z4107⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),(R u121 Z3039 121),(R u71 Z749 71)⟩,⟨Z970,(R u60 (R u44 Z2239 44) 60),Z3923,Z970⟩,⟨(R u57 Z1248 57),Z2541,Z4012,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
