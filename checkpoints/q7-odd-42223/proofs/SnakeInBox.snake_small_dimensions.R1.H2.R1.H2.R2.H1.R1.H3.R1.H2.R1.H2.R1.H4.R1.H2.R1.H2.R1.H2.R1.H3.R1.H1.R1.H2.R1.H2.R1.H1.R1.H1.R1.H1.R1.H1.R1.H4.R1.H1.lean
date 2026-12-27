import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543085063) (lf 155653) (lf 155653)) (lf 216195324652584968) (lf 1925327) (lf 62129722662957)) (node (node (lf 1695919) (lf 15302099044) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 50583239802948) (lf 1153054011731837104)) (node (node (lf 118209782210711) (lf 131953878499386) (lf 118209782210711) (lf 118209782210711)) (lf 549473243359494170) (lf 123709890977949) (lf 69826371108926)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 4362584096) (lf 468429893160960036) (lf 3227941))) (node (node (node (lf 2483134469) (lf 1695879) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318601250) (lf 14832738501) (lf 139104396091621)) (node (node (lf 14027071633) (lf 123156577386536) (lf 14027071633) (lf 14027071633)) (lf 132503030800529) (lf 52232641372183) (lf 2056371)) (node (node (lf 119307280507029) (lf 589891) (lf 119307280507029) (lf 119307280507029)) (lf 1581213) (lf 53332690034775) (lf 141304358772929)) (node (node (lf 8265006124671490523280) (lf 139653010145376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1614019) (lf 135805726941351) (lf 3277119))) (node (node (node (lf 40134925950981) (lf 10470227992) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 1243006692703223812) (lf 123156845821996) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12282388643) (lf 123159866687700) (lf 8523833435)) (node (node (lf 981871590655615122) (lf 16107724912) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 140202833862815) (lf 3326211)) (node (lf 55528088969221) (lf 125358017388738) (lf 7584161893) (lf 3178833))) (node (node (node (lf 253969) (lf 131951596797976) (lf 253969) (lf 253969)) (lf 12819226791) (lf 6107619411) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 125356540198966) (lf 47830433718291) (lf 47830433718291)) (lf 7010591510958326464662) (lf 14698569883) (lf 8389607532)) (node (node (lf 10805829783) (lf 14228774996) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 9445746397716005191888) (lf 3227925)) (node (lf 88859811120685952352403462) (lf 468418346611163144) (lf 7449960491) (lf 3309933)))) (node (node (node (node (lf 548883) (lf 12482723847) (lf 548883) (lf 548883)) (lf 468400752277356552) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 5435957261) (lf 17046929534) (lf 5435957261) (lf 5435957261)) (lf 91882494582086001678942224) (lf 119311307530437) (lf 1153054011597390000)) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (lf 12819325099) (lf 139103322218709) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 138552693194836) (lf 88521357631641) (lf 88521357631641)) (lf 12953575609) (lf 15839568068) (lf 3309863))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 15906480269) (lf 139104396091565)) (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 51682885550102) (lf 17114783959)) (node (node (lf 6789122479188201341064) (lf 1695939) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980123805) (lf 53332690001951) (lf 141303419248833)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 135255433986214) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 10268876947) (lf 138550008840236) (lf 10268876947) (lf 10268876947)) (lf 1515699) (lf 6376104027) (lf 17114833147)) (node (node (lf 14832345243) (lf 17047249022) (lf 14832345243) (lf 14832345243)) (lf 34638576148527) (lf 1843297) (lf 3227913)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 7047258153) (lf 3227987))) (node (node (node (lf 385055) (lf 11544002604) (lf 385055) (lf 385055)) (lf 26941189365801) (lf 14430150867) (lf 62129722499121)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651826838) (lf 53332555817045) (lf 16980599021)) (node (node (lf 12819095707) (lf 15034081376) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 9445746397715736690848) (lf 3277079)) (node (lf 127005338443943) (lf 745549) (lf 15906726059) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 548871) (lf 1335431) (lf 1335431)) (lf 101166412513416) (lf 7315529805) (lf 110016824881924623630630988)) (node (node (lf 3288604689) (lf 105564391079976) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 121510330671253) (lf 811091)) (node (node (lf 18143619751945) (lf 116561118134336) (lf 18143619751945) (lf 18143619751945)) (lf 12953542813) (lf 139103322218653) (lf 9445881521099197104318)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 12953526433) (lf 61029808365639) (lf 3309867))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 778319) (lf 130307497500845)) (node (node (lf 5570224147) (lf 105564659515436) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 7969822190145161576584) (lf 14362894422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16979959965) (lf 69825364418591) (lf 3162371)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 55530236715013) (lf 57731273498697) (lf 3260743))) (node (node (node (lf 92919001391241) (lf 10201137176) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 101553901350691461298487312) (lf 140203907735787)) (node (node (lf 14295408787) (lf 12214362166) (lf 14295408787) (lf 14295408787)) (lf 1499191) (lf 6376087635) (lf 17114816747)) (node (node (lf 2214846487) (lf 14362001480) (lf 2214846487) (lf 2214846487)) (lf 69823216705567) (lf 53332622934096) (lf 3326221)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 62129453998121) (lf 3244381))) (node (node (node (lf 1187975) (lf 1278019) (lf 1187975) (lf 1187975)) (lf 62125695688745) (lf 14430134419) (lf 508967238012370992)) (node (node (lf 84023517546408279781031942) (lf 12482838586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12416639129) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 14966841503) (lf 15436734566) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 6778806307) (lf 3277083)) (node (lf 6715398561535624495238) (lf 745539) (lf 62129722712165) (lf 3187075)))) (node (node (node (node (lf 106663500726406) (lf 589831) (lf 106663500726406) (lf 106663500726406)) (lf 32438613270563) (lf 6241755149) (lf 132507057873069)) (node (node (lf 10805715081) (lf 11274936360) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 990909030104334484) (lf 2056439)) (node (node (lf 17593863929864) (lf 126456722931776) (lf 17593863929864) (lf 17593863929864)) (lf 2072763) (lf 9298167940976811344028) (lf 141304359002337)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 495453140528414758) (lf 3309873))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 486415151055323148) (lf 1827023) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 11543371820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532083) (lf 123709622509781) (lf 8389615723)) (node (node (lf 1270064574955216914) (lf 15302418532) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738356244527) (lf 123710025195735) (lf 3252619)) (node (lf 55528088969251) (lf 97926681079912863791333380) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 1207006482650996740) (lf 117657945423896) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040468655) (lf 1728595) (lf 140203773485287)) (node (node (lf 14295474325) (lf 13893025846) (lf 14295474325) (lf 14295474325)) (lf 34088551858214) (lf 16846135515) (lf 16846119099)) (node (node (lf 4228112411) (lf 16107044936) (lf 4228112411) (lf 4228112411)) (lf 96114251527134608856825886) (lf 123710025212121) (lf 3260687)) (node (lf 56628540203047) (lf 44535120437257) (lf 7315742819) (lf 3244383))) (node (node (node (lf 1302663) (lf 1695900) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 51132995625029) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 12416524441) (lf 12839492374438441861196) (lf 69826438225983)) (node (node (lf 53328528793625) (lf 16913129596) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 55531981545509) (lf 3277089)) (node (lf 1384489) (lf 1679555) (lf 59930565189677) (lf 1277959))))) (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 286725) (lf 286725)) (lf 468400752277372964) (lf 1794243) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 15436316774) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 50583239802900) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 549473243359428634) (lf 139103053766869) (lf 140204578824415)) (node (node (lf 53330676293649) (lf 125358553464916) (lf 53330676293649) (lf 53330676293649)) (lf 35738289045536) (lf 486445941139210276) (lf 3309861))) (node (node (node (lf 2483200005) (lf 14227767303) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 15906480325) (lf 132507057823949)) (node (node (lf 14027202705) (lf 125355600674856) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 51682885648454) (lf 1728691)) (node (node (lf 119307817394327) (lf 1597512) (lf 119307817394327) (lf 119307817394327)) (lf 2072769) (lf 69825498701915) (lf 141304224686305)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 1630403) (lf 135255904018630) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 53331750395921) (lf 69826572574767)) (node (node (lf 1243039678052057092) (lf 125355869110316) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12282388627) (lf 119311374647448) (lf 8523833403)) (node (node (lf 981886983952629915) (lf 16912449603) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 140202699612375) (lf 3350935)) (node (lf 55528357404677) (lf 1630279) (lf 62129454227529) (lf 3211601))) (node (node (node (lf 385041) (lf 138548666662936) (lf 385041) (lf 385041)) (lf 16040452263) (lf 5839151123) (lf 62129856946225)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651925158) (lf 16846119067) (lf 8389607516)) (node (node (lf 12819112095) (lf 14362001487) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 8302034753247350751392) (lf 3277077)) (node (lf 100616656707747) (lf 468418346611146760) (lf 4501501009324950700074) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (lf 101716168335497) (lf 1679437) (lf 68726792429613)) (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (lf 91882494649641645491191824) (lf 121510330785989) (lf 1007715)) (node (node (lf 18143619768341) (lf 12885491776) (lf 18143619768341) (lf 18143619768341)) (lf 16845889723) (lf 123709890928797) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 139652204838996) (lf 123705863954589) (lf 123705863954589)) (lf 12953575601) (lf 1876164) (lf 3326247))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 1417261) (lf 1695823) (lf 132507057627309)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 122610110881991) (lf 17114783927)) (node (node (lf 7969714099905612644488) (lf 14227767363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1417373) (lf 69825498701855) (lf 1157564759124345024)) (node (node (lf 3422871587) (lf 131956831289446) (lf 3422871587) (lf 3422871587)) (lf 55530505183301) (lf 1108016365720617126) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 105563317338136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154468903) (lf 62128917192721) (lf 110621361578709332567638062)) (node (node (lf 117108257235091) (lf 139649520484396) (lf 117108257235091) (lf 117108257235091)) (lf 1466517) (lf 6241869907) (lf 16980599019)) (node (node (lf 14832378013) (lf 647240) (lf 14832378013) (lf 14832378013)) (lf 34638576148511) (lf 53332690051153) (lf 3326217)) (node (lf 25841275035683) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3293523))) (node (node (node (lf 647199) (lf 12215091254) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 14698586323) (lf 508967238281003088)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 9076653868811560468630) (lf 68725987057755) (lf 17249050861)) (node (node (lf 14966579355) (lf 15301640271) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 9445746396616225063072) (lf 3326231)) (node (lf 127005875314855) (lf 876621) (lf 16040943787) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 1597447) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 5436088337) (lf 11274838056) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 990910679573217476) (lf 811059)) (node (node (lf 17593863946260) (lf 117660629778496) (lf 17593863946260) (lf 17593863946260)) (lf 16980123835) (lf 139103053717709) (lf 9445881518900173848766)) (node (node (lf 123705863938201) (lf 131955757547606) (lf 123705863938201) (lf 123705863938201)) (lf 17248559281) (lf 61029808365607) (lf 3326251))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 59926672416805) (lf 909391) (lf 139104127393965)) (node (node (lf 3025491222364862709779) (lf 11543273516) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959840787) (lf 9076770979996205891734) (lf 1144050110474928310)) (node (node (lf 7969822190145161560200) (lf 15033172035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135012671697289372) (lf 105784551419033653416149022) (lf 3187075)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 55531042086981) (lf 57731273498665) (lf 3342663))) (node (node (node (lf 83572548509830) (lf 10201194520) (lf 83572548509830) (lf 83572548509830)) (lf 7449600047) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 10537345173) (lf 13087719478) (lf 10537345173) (lf 10537345173)) (lf 34638307680279) (lf 8255168603) (lf 17114816731)) (node (node (lf 4228128799) (lf 15033172040) (lf 4228128799) (lf 4228128799)) (lf 69823216672815) (lf 53332622934048) (lf 3162383)) (node (lf 56628003282983) (lf 44535120453701) (lf 7047028777) (lf 3277149))) (node (node (node (lf 1302673) (lf 1597596) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 14698569875) (lf 508966138500743216)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 68725987057741) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 16107044943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588751548590) (lf 7181492323) (lf 3326235)) (node (lf 8486285992611741450374) (lf 876635) (lf 68727060930667) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 1105992) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 7315496973) (lf 139104127639781)) (node (node (lf 11879456905) (lf 13892911144) (lf 11879456905) (lf 11879456905)) (lf 132503030833297) (lf 990910679573102740) (lf 2023635)) (node (node (lf 88520954929301) (lf 131954281152576) (lf 88520954929301) (lf 88520954929301)) (lf 12550774941) (lf 9298167940976811278492) (lf 141304359002305)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 468430992672604198) (lf 3326257))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 486415151055273996) (lf 1958095) (lf 62129856929895)) (node (node (lf 1220629) (lf 13892943916) (lf 1220629) (lf 1220629)) (lf 1466531) (lf 119311441764505) (lf 8389615707)) (node (node (lf 1270064576834289691) (lf 15435874371) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 35738356244511) (lf 140202833862875) (lf 3260675)) (node (lf 55528357404707) (lf 97926681115943859833552900) (lf 7047274569) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 5839167571) (lf 140203773452463)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 34088551858198) (lf 14967070931) (lf 2072701)) (node (node (lf 4228112407) (lf 16912449608) (lf 4228112407) (lf 4228112407)) (lf 96114251522628260181950494) (lf 123710025212113) (lf 3293455)) (node (lf 88858040197222780681601030) (lf 57729259970569) (lf 7315742763) (lf 3277151))) (node (node (node (lf 1433735) (lf 14228357204) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 51132995624981) (lf 141303419363505)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 864792845495894168) (lf 12839492372788973043788) (lf 69827176546398)) (node (node (lf 53330676293663) (lf 17046683727) (lf 53330676293663) (lf 53330676293663)) (lf 35738356162593) (lf 59930162274341) (lf 3326241)) (node (lf 26940786663433) (lf 1794253) (lf 68726792478765) (lf 1278087))))) (node (node (node (node (node (lf 548869) (lf 12214255623) (lf 548869) (lf 548869)) (lf 468396903785332744) (lf 1925315) (lf 68727060930605)) (node (node (lf 1187857) (lf 16107405424) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 46734747664404) (lf 9445818464107209818288)) (node (node (lf 7895918115861830975622) (lf 139650460008506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 549471593488007194) (lf 121510733455517) (lf 140204578824383)) (node (node (lf 10625756950164884619280) (lf 126458065109076) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 35738289045536) (lf 15839568068) (lf 3211559))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 13758931085) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 51682885648406) (lf 137455463973042)) (node (node (lf 119307280507017) (lf 1695811) (lf 119307280507017) (lf 119307280507017)) (lf 12953428125) (lf 53332690034719) (lf 141304224686273)) (node (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (lf 1728707) (lf 135255904018598) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 94568200896536) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 1243039678253408260) (lf 126455380754476) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 12550824099) (lf 123159866687640) (lf 8255266875)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3178761)) (node (lf 10773096719422698307588) (lf 56630687899719) (lf 62129454227497) (lf 3244369))) (node (node (node (lf 647185) (lf 139648178307096) (lf 647185) (lf 647185)) (lf 16040583343) (lf 6107586579) (lf 62129856716849)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 9076653869361651925142) (lf 9224371956933029675162) (lf 68727664902236)) (node (node (lf 14966595743) (lf 14362992726) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 9445746397716005191840) (lf 3211543)) (node (lf 127004935774371) (lf 647245) (lf 16040960235) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 5436448837) (lf 59930162339885)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 117112149942421) (lf 1007699)) (node (node (lf 13745439023113) (lf 12885549120) (lf 13745439023113) (lf 13745439023113)) (lf 9224227823600260169882) (lf 139103322218701) (lf 9445881521099734106302)) (node (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (lf 17248559295) (lf 15839568068) (lf 3195179))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 663631) (lf 139104127590605)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 9076798002144061571270) (lf 16577781975)) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 2072749) (lf 69825364451415) (lf 1157564759124213952)) (node (node (lf 6644129827) (lf 138553901154406) (lf 6644129827) (lf 6644129827)) (lf 55531042054213) (lf 62129454243941) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 10201096216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243499) (lf 101553310987325458780586000) (lf 110621361574202983892762670)) (node (node (lf 10537312403) (lf 102266795671606) (lf 10537312403) (lf 10537312403)) (lf 1515669) (lf 8255152219) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 1695816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705591) (lf 53332690051105) (lf 3178765)) (node (lf 30239321546787) (lf 963883583311200390) (lf 7584161865) (lf 3178845))) (node (node (node (lf 647215) (lf 12483526714) (lf 647215) (lf 647215)) (lf 62125695688749) (lf 14295916691) (lf 508967238281003056)) (node (node (lf 84023517438318590189256710) (lf 12482797626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953526455) (lf 68725718605909) (lf 17249050845)) (node (node (lf 12819095703) (lf 15302516836) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 6913040483) (lf 3195163)) (node (lf 127005875298467) (lf 745551) (lf 1126030764565946538) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 101166882300040) (lf 7315497029) (lf 132507057873125)) (node (node (lf 5436219409) (lf 13087604776) (lf 5436219409) (lf 5436219409)) (lf 97318390276241) (lf 990910679573217428) (lf 679987)) (node (node (lf 13745371906056) (lf 123158187999296) (lf 13745371906056) (lf 13745371906056)) (lf 1532077) (lf 121510330736797) (lf 9408965512754617893054)) (node (node (lf 123705863938193) (lf 138552827412566) (lf 123705863938193) (lf 123705863938193)) (lf 9445602264933327044768) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 1237127) (lf 16107044871) (lf 1237127) (lf 1237127)) (lf 216197523944275980) (lf 1712335) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (lf 11289668611578869858322) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 105785658228184424664121374) (lf 3195139)) (node (node (lf 97867944738979) (lf 139654889193596) (lf 97867944738979) (lf 97867944738979)) (lf 55531042021381) (lf 7584161895) (lf 3162443))) (node (node (node (lf 92368641532038) (lf 13892780056) (lf 92368641532038) (lf 92368641532038)) (lf 11879702695) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 12214403126) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 6376087579) (lf 17114816699)) (node (node (lf 6375612447) (lf 15301640264) (lf 6375612447) (lf 6375612447)) (lf 69823216672799) (lf 53332622835744) (lf 3211535)) (node (lf 56628540153895) (lf 40136939708425) (lf 1925227) (lf 3342685))) (node (node (node (lf 1433745) (lf 1278024) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 8043744303020015894674) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 13893058618) (lf 118207768879251) (lf 118207768879251)) (lf 12953526441) (lf 68725718556749) (lf 69827243663455)) (node (node (lf 1318945) (lf 16107823216) (lf 1318945) (lf 1318945)) (lf 9371810785588751548574) (lf 6913024035) (lf 3178785)) (node (lf 8486322024707362447494) (lf 12175328519692063703106) (lf 62129722712109) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 1695751) (lf 2483101701) (lf 2483101701)) (lf 58827831861283) (lf 14832771277) (lf 130307900350637)) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 1761367) (lf 2023603)) (node (node (lf 84122774184073) (lf 138551351017536) (lf 84122774184073) (lf 84122774184073)) (lf 16980074653) (lf 9298167940976408625308) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 131956428636256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 680003) (lf 495453140528185382) (lf 3277107))) (node (node (node (lf 22541666164741) (lf 17046683655) (lf 22541666164741) (lf 22541666164741)) (lf 11879686315) (lf 1712209) (lf 69826572574827)) (node (node (lf 46730922074131) (lf 116559775957036) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 123709622509721) (lf 8389615675)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956091) (lf 123710025195679) (lf 3285391)) (node (lf 24741763391493) (lf 125908377247941) (lf 7047274537) (lf 3293515))) (node (node (node (lf 112161730035853) (lf 125354526933016) (lf 112161730035853) (lf 112161730035853)) (lf 12819226795) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 17044108140563) (lf 117659958689846) (lf 17044108140563) (lf 17044108140563)) (lf 30239925518358) (lf 16846151899) (lf 68727732019293)) (node (node (lf 6375596055) (lf 17046683720) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 141302345490653) (lf 3326223)) (node (lf 88859811084653856798556166) (lf 468418346611163204) (lf 7449960547) (lf 3318163))) (node (node (node (lf 1433759) (lf 14362574934) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 46734814781461) (lf 141303419347121)) (node (node (lf 100615985488019) (lf 125356808634426) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 123709890978005) (lf 69827176546366)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 35738289045536) (lf 486445941139456068) (lf 3178789)) (node (lf 57727649128487) (lf 1925325) (lf 68727060930661) (lf 11274616839))))) (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 1925339) (lf 62129722466349)) (node (node (lf 2214731789) (lf 16912711804) (lf 2214731789) (lf 2214731789)) (lf 62126769446929) (lf 50583239688212) (lf 1153054011731607728)) (node (node (lf 7896026205551489900678) (lf 12885450816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4501284809600976371738) (lf 123709890928845) (lf 140204310388927)) (node (node (lf 10625756967207516225552) (lf 131955623329876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4362469408) (lf 1933541) (lf 3227943))) (node (node (node (lf 4630814725) (lf 14362001415) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 15906611405) (lf 139104396091597)) (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 47834259308566) (lf 17114783975)) (node (node (lf 88520954912905) (lf 1597519) (lf 88520954912905) (lf 88520954912905)) (lf 16980123821) (lf 69825498701911) (lf 141304224555201)) (node (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 1613893) (lf 130857387475110) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 131952938975276) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 1794139) (lf 8255135803)) (node (node (lf 10805813403) (lf 17046683715) (lf 10805813403) (lf 10805813403)) (lf 69823350956063) (lf 9371954918371161129118) (lf 3211529)) (node (lf 10773348923200854310916) (lf 98530627489893313900199942) (lf 7047258185) (lf 3342673))) (node (node (node (lf 253959) (lf 11275567144) (lf 253959) (lf 253959)) (lf 1450033) (lf 102157552558725185994768402) (lf 62129722695729)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 9076626847213796245654) (lf 1810525) (lf 8389492828)) (node (node (lf 10671579287) (lf 15033172047) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 9445746397716005126304) (lf 3227927)) (node (lf 100617059377319) (lf 630851) (lf 16846266603) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 12886007872) (lf 1204359) (lf 1204359)) (lf 101166882300070) (lf 6241787981) (lf 68726792233005)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (lf 132503030849709) (lf 119311307415701) (lf 1007667)) (node (node (lf 18143619768329) (lf 13893107776) (lf 18143619768329) (lf 18143619768329)) (lf 1581243) (lf 123709890863261) (lf 9445881521099733975230)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 12953526449) (lf 1892455) (lf 3260715))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 647239) (lf 139104127590573)) (node (node (lf 3422740499) (lf 102266124582956) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 8191327264458147414166) (lf 16577781943)) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2072733) (lf 52232909938719) (lf 1157563658807279808)) (node (node (lf 3615787041520735256611) (lf 139653412798566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 46734143692805) (lf 7047274597) (lf 3227975))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 101553901283135817486237712) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 105565330604086) (lf 117108525670547) (lf 117108525670547)) (lf 12349489300) (lf 6241869851) (lf 16980598971)) (node (node (lf 2214846491) (lf 14227767368) (lf 2214846491) (lf 2214846491)) (lf 69823216705583) (lf 53332555735073) (lf 3195149)) (node (lf 56627600613411) (lf 1035941177349128326) (lf 7584161833) (lf 3195229))) (node (node (node (lf 9961593105864873607174) (lf 12886179904) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 14698602707) (lf 508967238280806448)) (node (node (lf 84023517546408279848181766) (lf 13087752250) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12416639145) (lf 53332555767885) (lf 16980484317)) (node (node (lf 14966579351) (lf 15435874383) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 7181475939) (lf 3244315)) (node (lf 127005875364007) (lf 876623) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 7315628109) (lf 139104396091627)) (node (node (lf 2951695242168969035784) (lf 11274879016) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132503030833321) (lf 972894631594852500) (lf 67076786634802)) (node (node (lf 17593863946248) (lf 125357211287616) (lf 17593863946248) (lf 17593863946248)) (lf 1532061) (lf 139103053717661) (lf 141304359002353)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 495453140528414790) (lf 3260721))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (lf 486415151055323172) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 11543314476) (lf 10403111059) (lf 10403111059)) (lf 1499315) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 50031738707987) (lf 15301640259) (lf 50031738707987) (lf 50031738707987)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 24741763391523) (lf 97926090784102505085681668) (lf 62129454243913) (lf 3195211))) (node (node (node (lf 92369178402950) (lf 116558433779736) (lf 92369178402950) (lf 92369178402950)) (lf 12819243183) (lf 1008921229322190992) (lf 140203907735727)) (node (node (lf 14295441557) (lf 12214460470) (lf 14295441557) (lf 14295441557)) (lf 34638307581975) (lf 14967087323) (lf 16846250171)) (node (node (lf 2080595991) (lf 15435874376) (lf 2080595991) (lf 2080595991)) (lf 96111964126363120197550110) (lf 53332488618016) (lf 3244303)) (node (lf 56628540137507) (lf 44535120453641) (lf 7449976939) (lf 3211615))) (node (node (node (lf 1695889) (lf 1278031) (lf 1695889) (lf 1695889)) (lf 26941055115281) (lf 1744981) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 12953526425) (lf 12839366271999406669900) (lf 69827243663423)) (node (node (lf 35736342749209) (lf 16912449615) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 1876069) (lf 3211553)) (node (lf 8486322024707295297670) (lf 1695949) (lf 68726792478821) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 10994736874783114616866) (lf 15906513101) (lf 139104127639725)) (node (node (lf 11879587985) (lf 117659019165736) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 52232641470487) (lf 2056403)) (node (node (lf 101715094462613) (lf 139650862661696) (lf 101715094462613) (lf 101715094462613)) (lf 1581229) (lf 1826911) (lf 141304358904001)) (node (node (lf 8265006124671624773784) (lf 138553498501216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 811075) (lf 495452590436827174) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 17046757502) (lf 40133852209157) (lf 40133852209157)) (lf 15906250925) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 46730922074117) (lf 117659287601196) (lf 46730922074117) (lf 46730922074117)) (lf 12550856883) (lf 123709622493337) (lf 8523833451)) (node (node (lf 120407060603027) (lf 16107044931) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211759) (lf 140202833862871) (lf 3293443)) (node (lf 55528357437477) (lf 116561924366530) (lf 57731273269289) (lf 3342667))) (node (node (node (lf 139271) (lf 126454038577176) (lf 139271) (lf 139271)) (lf 16040452267) (lf 5704933395) (lf 1974385)) (node (node (lf 30238247673875) (lf 123157516910646) (lf 30238247673875) (lf 30238247673875)) (lf 34088551759894) (lf 14967070875) (lf 68727664902236)) (node (node (lf 6375858207) (lf 14227767375) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 123710025113761) (lf 3195157)) (node (lf 88859811120685952419553286) (lf 468414498119122952) (lf 8255299691) (lf 3342687))) (node (node (node (lf 1695903) (lf 15033663584) (lf 1695903) (lf 1695903)) (lf 62125695672337) (lf 51132995510293) (lf 1153054011731837136)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 549473243359494186) (lf 139103322218715) (lf 69827176415294)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 4362584112) (lf 486445941139456036) (lf 3195173)) (node (lf 26940786647049) (lf 1794255) (lf 62129722662989) (lf 11275395112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcdc4dbc27d06fd 0x129434a82da9373 0x26ee07585290682 0x19060ec86410b31) (w 0xb624dec0e7094d 0x7542cc89bf8d26 0x270e1d684809383 0x20a4e2c1eb0425)) (q (w 0x1e524e3c1950316 0x1bc14487530fe2 0x1b824e5c0911393 0x1d0c3a049cd8d7a) (w 0xa843434741801a 0x17bc2c349cf88aa 0x274e2f786e093a3 0x1ee24eac2f9059d))) (q (q (w 0x341fa87370fde 0x1cc03a837093af 0x276e310858693b3 0x1cda4eec46f096d) (w 0x1ce600687378e72 0x1bc39a87f30ea9 0xbc416749df801a 0x85404e868893c3)) (q (w 0x6fc2bf49e38542 0x1a924f3c56d13cb 0x14410a49e9856e 0x27b606b82ce93d7) (w 0x159a4f7c2b705e2 0x34c16749f188aa 0x27d60c0838093e7 0x84a4fbc2670d11)))) (q (q (q (w 0x27ee15089f980a2 0xdfa4fec6250b0d 0x27fe17f86e1045e 0x1d0e03787430eb9) (w 0x139c373475d8f66 0xb72501c5ef1403 0x21d2502c5990d26 0x1d12503c8f1062e)) (q (w 0x1bc02787530fe2 0x282e33c85869413 0x1252506c5bd12ad 0x12b2065c0cb08da) (w 0x14042044a0f88d2 0x7542cc4a118a1e 0x28560f585a89427 0x285e0b380b70205))) (q (q (w 0x12ca50cc6a3059d 0x142c24a4a1b88d2 0x287e30e8586943b 0xb8c173816d0209) (w 0x288e3f987b69443 0x289603783f50eaa 0x502513c34d0dfd 0x1b2c3524a2982d6)) (q (w 0x28b614f86869457 0x1e3e3b887e90f1d 0x62517c7191229 0x2e2518c8ef1016) (w 0x25840414a3388da 0x24b400c4a35904a 0x1e363f9878c925b 0x12c23b6c7f30ed9))))) (q (q (q (q (w 0x116c2424a378d52 0x28ee23584949473 0x95c0b1c1630105 0xba634e82e8947b) (w 0x28fe1af86ab0e19 0x29062b685af0b01 0x290e0f182c105cd 0x1b8a522c68d0dc5)) (q (w 0x182c3704a478d7a 0xc32525c6b71493 0xbe44f64a4d8daa 0x1ec63f487b0949f) (w 0x1a9c528c6530e19 0x295636486f094a7 0x84252bc6570105 0x10843784a5983d6))) (q (q (w 0xa5c10a4a5b8846 0x17bc27386f094bb 0x29860f3808294bf 0xd8e1b083630105) (w 0x8d411d85db0441 0x29961b382e494c7 0x1252533c5270dfd 0x29a606a851708d2)) (q (w 0x1c3a535c34d123d 0x1c64536c53f0d52 0x245c310891a94df 0xda41b5808294e3) (w 0xdae35582e486d3 0x29ce15583370601 0xb9253ac7b707e9 0x18fc3354a778d62)))) (q (q (q (w 0x29ee34786e294f3 0x1bfa53ec34d05b5 0x1b0c17f4a7f8d1e 0xf7c04783dc9503) (w 0x2a1622d84a49507 0x2a1e0b584df0a8d 0x2a262eb85dd0af9 0x67e0cf80730341)) (q (w 0x19ca0d0c6b70dc1 0x15fa545c2870896 0x1ed41fa4a8d8ada 0x1fc43d247338e66) (w 0x20a3dac3b90f6a 0x2942149c2a30526 0x171c43a42a38d92 0x2a3e0f585a494a3))) (q (q (w 0x20a548c5cd10e9 0xd0c1bf42918522 0x2a560ba83809527 0x126254bc64f0b45) (w 0x17f43704a9988d6 0x1d643f487a09537 0x2a7e037835b153b 0x81254cc5031531)) (q (w 0x80a550c1d50b7e 0x1b82551c5b303aa 0xb72552c57f0d16 0x2732553c02d005e) (w 0x75416c4aa98c0a 0x2ab607d82e69557 0x2abe2e8844507c1 0x15fa558c2b705cd)))))) (q (q (q (q (q (w 0x452559c6e50d16 0x59c0a24ab58092 0xfd439e87ba828b 0x8223ddc7d30e7b) (w 0x78c1714ab7837a 0x2aee31685869573 0x2af607d82f305c9 0xb8a55fc0490231)) (q (w 0x3ec1724ac1866a 0x2b1613e83869587 0x28e2563c3ad090d 0x1a442424ac9875a) (w 0x2dc0a24acb8b02 0x2b360c08112828b 0x12ca567c1c90405 0x15b42be4ad181f6))) (q (q (w 0x2b5622d848095a7 0x22223dcc7b907e9 0x2b663648ad7865e 0x2aaa56dc0ff05cd) (w 0x163256ec2ab066e 0x116c2414adf884a 0x2b8e0f582e295c3 0x2b96155833705b1)) (q (w 0x1bc3e087f10ea5 0x2ba61d383de95cf 0x165a575c275070d 0x2bbe1e28aed8ada) (w 0x162a3aac75500dd 0xf142cd4af1891e 0x2bd607382da95e7 0x1632510c1e31441)))) (q (q (q (w 0x11141f14af78bde 0x2b4e1d68ad295f3 0x2bee07180df13bd 0x120a57ec68d0905) (w 0x15d44eb4aff89e2 0x1a8c24b4b018ae6 0x9840b14b03859e 0xf820b1c2e705ca)) (q (w 0x140c2724b05888e 0x1efe3df83f4960f 0x49e04c812700a5 0x12cc25a846f0a8d) (w 0x2c2e35386a49613 0x2c3635386530b45 0xb623a4c7ef0e91 0x1fbc3d44b0f848a))) (q (q (w 0x2c4634884a28f53 0x1cc63f887310019 0x128a589c6b70dfd 0x89a58ac4610a42) (w 0x202c0414b178bd6 0x2c6e06d84b09633 0x146258ec6b70dc5 0x169228cc51d07f6)) (q (w 0x2c7e353851d8ca6 0x7a60f4865b0b49 0x2692590c4450ce5 0x129a591c60b0c0a) (w 0x1a342404b2588b6 0x1a1a594c6e3164f 0x1c42595c43b086a 0x20a388c7130d32))))) (q (q (q (q (w 0x225a389c36d06de 0x16ec4524a0d941a 0x219a506ca0d0ba6 0x1292596c8951422) (w 0x3cc0944b2f81b6 0xb8c07b8a609663 0x11f42c04a6185ca 0xe9c2c4447d8d22)) (q (w 0x23bc508886c9667 0x2846250859a91df 0x1d6259ac2d7094d 0x2a7403747598fd2) (w 0xfd21acc359153b 0x1fcc3bf47b58f6a 0x12bc34d84b48eff 0x12d632c870c895f))) (q (q (w 0x162259bc6390d01 0x1fc43ba4b398c4a 0x171c44b4b3b8ea6 0x15441e984a2967b) (w 0x2cee59d806e967f 0x2d0638f86530d01 0x28925a1c47d0901 0x1c425a2c5310a5a)) (q (w 0x109c3424b4786ba 0x1adc372441d883a 0x2d2e328870c9693 0x12ba58cc8f51631) (w 0x1aac1754b4d81f6 0x2d3e01a8037107e 0x2d46358810105c9 0x1e5e3cb87e90ef1)))) (q (q (q (w 0x19243db87f30fc9 0x1f41b947b787ea 0x1cdc3b7407d86ea 0x6d21b9c139001a) (w 0x4e418242238446 0xa6c147808286eb 0xa6e07f82e4851f 0x1b7a04fc09f1479)) (q (w 0x147c38a473789e2 0x28f60ea82048edf 0x1f5a39ac7350019 0x288e29983f51446) (w 0x1c521abca9d06ad 0x1ba54ec6ab0daa 0x1ca443f47598eb2 0x116c07384a496a7))) (q (q (w 0x2d5e29f856496ab 0x18fc5acc56d0b31 0x285e01a8a1696b7 0x49a543c439150d) (w 0x97c58b41278066 0x15e0198056962f 0x19721e7c3a3079d 0xe8c1e6465d8876)) (q (w 0xf461d183d0879b 0xf022a2c4390a89 0xe9423a43c18742 0x151e21c854688eb) (w 0x7c20fbc03703ed 0xdc0f941f1806e 0x7d601b81f483e7 0x40a083c035020d))))))) (q (q (q (q (q (q (w 0xd40824103806a 0x115e21a8456820b 0x152029c03300a5 0xe841df40558066) (w 0x2a761b38a9c877f 0x3ba076c02d01d9 0xb407840ef805a 0x1146216845081e3)) (q (w 0xf1a226c42d0899 0xc41e443c78062 0xf2e01883ca8793 0x132025c02b0095) (w 0xac027404d8056 0xede1cc83b6809f 0x14d21ddc3990775 0x10c429945358862))) (q (q (w 0x14de21885368a67 0x1922326c4330c99 0xe641dc46498866 0x113e216844e8773) (w 0x119a325c4330c95 0xbc0ef4467873a 0x77601781dc83bf 0x7820edc02f03b5)) (q (w 0xaac53e41e1805e 0x2d762d78a8c94fb 0x23ba583c46b160d 0x226c59648ef91ea) (w 0x28260158a08965b 0x2c025afc5b313cd 0x10cc3db4b01873e 0x2bee0168afa8f6f)))) (q (q (q (w 0x32530c2f314c1 0x1cfc006473b8e76 0x1cfe3ab806e801b 0x1ba3a9c75300dd) (w 0x1e7415a406f8eb6 0xfd63de83f4856b 0x119a3abc7c908cd 0x1fc43f144678f96)) (q (w 0x1d4e3f887528eb7 0x1d7a3a7c7f30e9d 0x1fcc3d3475f8fe6 0x1e9e3f987ce8f3b) (w 0x29d239ac7f30e69 0x1fbc3d747bd8fe6 0x1d863f787608f5f 0x1e023b3c7ef0ecd))) (q (q (w 0x1fbc3c347818fde 0x1d5e3f787568f0f 0x1eaa39dc7e90e75 0x1f7400647ab8fba) (w 0x1be3ee806e801b 0x119a1fac7dd07e9 0x1e8c3a544678fba 0x1d463d187508e97)) (q (w 0x1dca3b5c7a30ed5 0x1e8c3bd47738f46 0x1e2e3d1878a8ef7 0x1e6a3c9c7a30f25) (w 0xe8400c479b8f46 0xfe61fc80188743 0x621d2c3a50031 0xe5c00c4405880a))))) (q (q (q (q (w 0xe8e1d18018872f 0x62201c4030031 0x249c00c47a39026 0x1f2e49480188f93) (w 0x623e7c9230031 0x225400c47dd916a 0x1fa64a480188fc7 0x623f7c9390031)) (q (w 0x24f400c47f190e6 0x204e49880188fe7 0x62439c9090031 0x213c00c489591a6) (w 0x22d64a28018909f 0x62469c9350031 0x5420440199282 0x5e00b8408802b))) (q (q (w 0xf1a204c8170811 0xe6c1e443c78736 0xf2e1cd83ca8793 0xf221e3c42f078d) (w 0x10bc1e543c9885e 0x1f2e41087ca8797 0xf321e7c437079d 0x10dc1e843cd886e)) (q (w 0xe5e40a839687a3 0x1e8a1d1c0390745 0x207c3e440298052 0x102641084088f47) (w 0x1f3a3e4c6cd160d 0x200c3ee47cf9036 0x1f8e3ff87e28fbb 0x1fba3f4c83f0fd1)))) (q (q (q (w 0x1fec3f847ef9062 0x1fce41987f28fe3 0x24b23fdc8291025 0x203c4394803904a) (w 0x205e40388949027 0x22d240dc7f7109d 0x20b446948219076 0x6641b8018904b)) (q (w 0x204a414c6af1429 0xe8424c482d802a 0x20ce2938b129063 0x1262427c0151005) (w 0x1a7c24b48738d46 0x15c62b88696912b 0xb1e16382c50805 0x22d615f83671499))) (q (q (w 0x12bc25886ad079d 0x24263a187de91a7 0x55426485330122 0x2c4c1c0837f0dc6) (w 0x82c09649238d6e 0x17cc512420b8256 0x1c742b5492784e6 0x1a7c24a492988aa)) (q (w 0x1a9c32c85a2925b 0xaac0e882d89263 0x24e60df8208926b 0x162c2c38423077d) (w 0x250613e8672927b 0x2516217875d0795 0x25260e681b70409 0x24d250ac1cd15f5)))))) (q (q (q (q (q (w 0x147c38749358692 0x28560e88a14949b 0x2aba427c017109d 0x285416c4a758092) (w 0x5c00a87f0955f 0x5c00a8a30960f 0x5c00a881a96c3 0x2d9655f895a96c7)) (q (w 0xd341558aaf14f9 0x2da613a837e96cf 0x1a925b5c2290369 0x18e42d24b6d8576) (w 0x2dc62208a2496df 0x19225b9c2bb1041 0x87a5bac06f0fd6 0x4e23c7c1390f1e))) (q (q (w 0x5c4164b7789aa 0x18cc30f882d921e 0x2dee197886e96f3 0x1fba5bec45f0905) (w 0x15d40d74b7f802a 0x11bc3524b818432 0x1242e882089707 0x10c0bf8118970b)) (q (w 0x148c2958a24970f 0x87c09c83069713 0x1bc3ac87910ee2 0x2e2e1908886860f) (w 0x2e362e583ad1595 0xf225c7c56d0b35 0x1bf25c8c73f0f5e 0x18f43de4b938c7e)))) (q (q (q (w 0x2e5e19e837e972b 0x2e6627484ef0f7d 0x23025cdca6711b9 0x1b0c5c94b9d865a) (w 0x2e863618a66973f 0x236400b8015102d 0x2e960c0887e9747 0x22025d3c3ad07c5)) (q (w 0x279e434888313ce 0x2ea6361833d14cd 0x2eae22787330f81 0x2eb61a283470e7d) (w 0x2ebe016802b0229 0x2ec600a80170031 0x2ece0e480db05d5 0x4d609a851f09c9))) (q (q (w 0x19b21a8c3510dfd 0x120a5dac63d0be2 0x15fa5dbc45d09d2 0x1bea5dcc5f10ade) (w 0x17445904bbb8c7e 0x2efe05d82ce977b 0x1f8a5cfc33d173d 0x1bfa5e0c017002a)) (q (w 0xcbc4334bc3867a 0x2f0644d8bc0978b 0x117c34b85790909 0x2f1e0dc81c10e6a) (w 0x19cc33684411729 0x2f260db8208972b 0x2f2e1ce839f0d2d 0x2f3621984310df5))))) (q (q (q (q (w 0x1bfa5e7cb3b030d 0xee25e8c15302aa 0x117c24184850826 0x1d4c3aa87a50e6a) (w 0x1b0c0ae835097a7 0x1174264848286a3 0x2f441a8811297ab 0x1c944d943518d86)) (q (w 0x1c5c48d4bd78e36 0xdfa5ebcbd7123e 0xe025ecc26f0672 0x12125edc1770676) (w 0x14ca5eec39d0732 0xd3457a86ff17aa 0x1e143eb81e10d86 0x2d9e01e8b6697bf))) (q (q (w 0x28e4241841309f1 0x1f343ed853308b6 0x2f865ea87530eb2 0x2f8e39e87d309f1) (w 0x2f9624184130909 0x2f9e22084ef0aa1 0x2fa601e80270411 0x6045f5c283070d)) (q (w 0x384158873897db 0x15542b785370d2e 0x2f943de844f0772 0x2fbe5db8bdd090a) (w 0x117c0788337155d 0x1ef2557c69508b6 0x2abc5f28bef0d8a 0x1e943e087db0ed2)))) (q (q (q (w 0x1d4c3aa87590e7e 0x2fbe0c08bb717ba 0x2fc621684310aa9 0xee25f9c3390709) (w 0x1d043d282b10ae2 0x1a925fac7bf0e66 0xa0c1c24bf7874a 0x2fee3f5864c97f3)) (q (w 0x13e43e98bd90eb1 0xcb4197886897fb 0x1134339860117ff 0x30063e087a50772) (w 0xc142c982310cd9 0x7840e382b30d2e 0x2e1410381a50e6a 0x1e246008049075a))) (q (q (w 0x1d4c03787550efa 0xa0c5f483370672 0x2ff436384cf06fe 0xa0c5ee8483090a) (w 0x1da45578ab49807 0x2ebc3a987591802 0x2f6414185cf17d2 0x300c22e8bfd090e)) (q (w 0x2abe2e78baf17ba 0x1cd40d381a90405 0x3c41828115007a 0x1d643b687690272) (w 0x2ebc19b83390eaa 0x103c206848697fb 0x2ff41bf4c018ce6 0x1a54346845b08be)))))))) (q (q (q (q (q (q (q (w 0x2f7455783e917ca 0x2fe2557c5cf0506 0x19c2601c33b02ee 0x2abc602c42d0866) (w 0x2abe2e782831806 0x2682517ca2f123d 0x462393c71b0e4e 0x113c2ab4c0782fa)) (q (w 0x302e13a8bfe9813 0x2dea606c181070e 0x30366068c0f8646 0x3046016802b022d) (w 0x2342609c5750b35 0x81260acbcb0556 0x1c644444c178092 0x2da260cc32f10fe))) (q (q (w 0x2ffc6078c1b867a 0x8240888384983b 0x303460e8c18983f 0x30661978840981b) (w 0x81a610c0cd1035 0x2f8a00ec203003a 0x2f542418be397ca 0x3096141837e9847)) (q (w 0xe14140826f0ea9 0x2f942ee854d0f7a 0xacc22f86970906 0x2e542258754984f) (w 0x1b345b14b958ce6 0x30625b1c8550d96 0x10c6034c0d981a 0x30a6197886c980f)))) (q (q (q (w 0x1d52615c32311d5 0x30a2616c35506a6 0x2e941c34c0d981a 0x9e414188b0985f) (w 0x15246178c0e9863 0x301c5574c2f865e 0xcb46188c2f181e 0x6041c34aaf8646)) (q (w 0x8240db8734985f 0xe1c0be81110eaa 0x21c443b8c0317b2 0x303c5ff8c310ff2) (w 0x173c191832d065e 0x2abe55780bd017e 0x188419a8a5313cd 0x22245ff888516d2))) (q (q (w 0x17bc197832d15b2 0x2214310888093cf 0x1bc44f38c0e94a7 0xcbc52949e795b2) (w 0x2b644f385c90de2 0x5c5bf49e7955e 0x2abe4d2896d0c4e 0x18b45bfc9751761)) (q (w 0x18cc5bf4bb18c42 0x114c2b346338c52 0x30ce2c3891696ff 0x30d641686271235) (w 0x279a557cbb1155d 0x188437849e7983a 0x30344f38c28983b 0x258442749e79832))))) (q (q (q (q (w 0x303628f86fe909f 0x279c61bc32f10f5 0x5c00a882093cf 0x2b9c2264c3992f2) (w 0x30ee159873895cf 0x19342c981cf0d2e 0x944037873f0fd6 0xacc09b80b28b27)) (q (w 0xe1460f8739021e 0x1f043a983390396 0x164c338844d0f8a 0x80c104803d0086) (w 0xfcc1f48283170a 0x2f424241378d8e 0x15ec3df874108be 0x44a0e5c5ff0be2))) (q (q (w 0xc1206ec0bd01ba 0xd2c16d4593815a 0x17fe15e8b728be3 0x19b45ae8bb90c99) (w 0x2ee613c8601037e 0x8dc11c81bd00b1 0x9e41f585f50436 0x181e3038c00983f)) (q (w 0x2ad45d9cbb3040d 0x6f41dc8c018092 0x1efc22e8137090a 0x2da419a8bed0c0e) (w 0x1fac5dc87a50e86 0x1d3460f8c1b00de 0x5f45ec8c030ea6 0x2f1a09bc279070e)))) (q (q (q (w 0x256a303c1b91876 0x9441038bb98092 0x2fb60f08206978f 0x30225f9c18117e5) (w 0x11fe1d983ad08fe 0x302610481a5040d 0x2fc0888c1f8e72 0x1aac15b8137017a)) (q (w 0xcac39f88e71192 0xdfc443817d066e 0xa0c5ec872b070e 0x25dc4a1883906f2) (w 0x2e2c48e472b8cbe 0x26d2395c72b1877 0x60419e899f0e3a 0x221a61ec38706fe))) (q (q (w 0x9d461fc8c90656 0x1cac4d88c3d1883 0x5dc1c0472b9876 0x2e2c5ed891c987b) (w 0x218c4c489030e56 0x174c4ad472b93ce 0x1cae4f3872b1717 0x1b143638be50f7d)) (q (w 0x7041044c438d1a 0xadc09b4c45807a 0x2da419b88e70d56 0x4de4bb89431072) (w 0x2fc0888bc90e71 0x26d439f8137017a 0xe1c464833d02fa 0x221c1958bd906fe)))))) (q (q (q (q (q (w 0x20e44d88c030506 0x218c48189771286 0x27c43898710826f 0x9bc5f94bc98a7e) (w 0x2afc08c803d17de 0x2fbe6038181159a 0x310c3038b8d12b5 0x20e43a1873f0eaa)) (q (w 0x2e9a303c9771286 0x2e3621e895b0092 0x28e41da8bd90c0d 0x2e342b3853f132a) (w 0x2fbc4cf89b5180e 0x20e44bb89030cbe 0x8d420d80588c0f 0x106e0db8219046e))) (q (q (w 0xadc20d8c0117a5 0xfac1834b8d8d56 0x1a5422e84f917fa 0x121451c8487037a) (w 0x1d4c3e68be90412 0xc60387431886 0x2322001c03d0002 0xcdc19588e7171a)) (q (w 0x250c1bf8887066a 0x25dc41c87530e9a 0xa183cc41180e 0x250c41c83071882) (w 0x2f644c4886312ee 0x20e44da8bef0c0e 0x1cac09b865f12ee 0x279c4c488631206)))) (q (q (q (w 0x4645b380f08007 0x6045668ba9184e 0x301c3ac8be10ed2 0xcf437f8bd50dfa) (w 0x9bc5e341378d86 0x1b0c19e86fd026e 0x25dc4a188390006 0x279c4c488631206)) (q (w 0xc0bb8b648007 0x2322001c9e710c6 0xc1e13a81378656 0xe1c1f5c17d0e7d) (w 0x81c0d2873917b2 0x20e44ad80490412 0x2fc05e89771286 0x2f6c443830710c6))) (q (q (w 0x218c4c489030006 0x1df40e3400393ce 0xb6450a82da8c0f 0x6dc0e682028e57) (w 0x1f3601e8ab68efb 0x30ea50ac77d0e72 0x279c5c589e70006 0x279e14383868007)) (q (w 0xe0255bcbc51151 0x173444b4acd867a 0xe0018ab696cb 0x25ac49b882f1449) (w 0x20044598a2496cf 0x2f745124b8b9172 0x1e040e34b8d975e 0x82401781a50e7e))))) (q (q (q (q (w 0x2e3405f8111040e 0x180c2f984ed180a 0x2f6437086e30c0a 0x2a6c601838702fa) (w 0x22f25d3c2830d7a 0x1b843028bc78656 0x2e9e5d386bd10f6 0x2f5621684330cd5)) (q (w 0x20125f7c34d05b1 0x2fa41dc4bf3954e 0xe741cc848097fb 0x300e04986729803) (w 0x13d4602c6030dbd 0x309e5998480980f 0x21ba620c1111811 0x31264588c478656))) (q (q (w 0x1cac1a583491449 0xc02395c043007a 0x3c40ad815782ae 0x28e434a845f0e56) (w 0x1dac3d283b9090a 0xf45ee87bf0e66 0xc8418f88688e57 0x1b843028c490ed7)) (q (w 0xd7c1b54c4b8d7a 0x1eee3dd84f686d7 0x31360bc80e3022d 0x2e9e0018ba71895) (w 0x26a2625c33d0df9 0x161c4d289990e3a 0x21fc19588c0989f 0x314e19588c698a3)))) (q (q (q (w 0xcac4444c55910a 0x312c6274c579196 0x17bc35e85d70bee 0x312c38e897a989f) (w 0x3166219896712e6 0xa0462dc17d070d 0x20ac4998a2498bb 0x20d449f8a2498bf)) (q (w 0x20f44a38a2498c3 0x248c1cd84a698c7 0x129c5114c65944a 0x42c63280311022) (w 0x318c19e83810dfe 0x11ec62f8c610e3a 0x2f6c62c8c5d171a 0x13c420b84ed189e))) (q (q (w 0x1af45ec86e10dc6 0x28e40708bf49447 0x1bfc01e853308b6 0xd3c55f81130232) (w 0x1dec1a88b8d030e 0xd3e3de87d70f7e 0x117c34b856d17bd 0x2f7e62287390566)) (q (w 0x155c2a881790a6d 0x1ef43e187d7089e 0x2edc5708b87158e 0x2fd6048811882f3) (w 0x30ce2f785f71865 0x1d042c9c2b30b25 0x2f7c3098231037a 0x24460482070412))))))) (q (q (q (q (q (q (w 0x18c0218119022a 0x1ef43df8351069e 0xd3e1fa87e10f72 0xc1417f81590271) (w 0x1d041588697035a 0xd3c05e80bf08f6 0x247c61987bf0ee6 0x105c27689150e3a)) (q (w 0x203437086e309e2 0x288c48d890d120e 0xaec00c434f8d7a 0x11ee15d87e886a3) (w 0x184e30983f50fc1 0x1bf2511c7990515 0x2d4c4424bdf869a 0xd3c37184f10642))) (q (q (w 0xcac43d434f8d7a 0x17ec619c8bd16a7 0x2c4a622c6bd0dc2 0x260438e898b067a) (w 0x31143df84eb0992 0x1b843718743082e 0x24445ec8bdb18ba 0x257c49588230d7a)) (q (w 0x313e190887a988b 0x2e9c1a78987188a 0xcac422434f8006 0x21043708ba78c0a) (w 0xa045124c458d7a 0xe041bf85d717a2 0x1c74432833d1896 0x13b442d8c4510c2)))) (q (q (q (w 0x1b8437184f1082e 0x1fd442686bd17b2 0x1daa622c84b10a6 0x312e35e86e10c0a) (w 0x219462cc4f11639 0x2184394871f10b6 0x7045654c4b9896 0x312c6224acb876a)) (q (w 0xd3e001834f10ae 0x311615e82bb1461 0x13d40bb82531449 0xe1c1bf86b90d76) (w 0x19b462e86e10dce 0x23cc47688090506 0x1d52625c8eb1092 0x1c7447d4c658f1a))) (q (q (w 0x684373890509e2 0x23dc0018c4b1202 0xd141bf4c4b869e 0xd1c1c04c6784de) (w 0x319c634ca2502ee 0x13b447d871d120a 0x23cc476880909e2 0x11fc0bc4c6b98ba)) (q (w 0x1ef447d87c30302 0x2ca448286bb0e3a 0x24046358b1d0dc6 0x23b42fe85f70c12) (w 0x22ba0bccc5d11e6 0x9d4617447f8bf6 0x1c7430988fb18db 0x241435c86bb082a))))) (q (q (q (q (w 0x31be58e86e31652 0x31c6457832b10d9 0xcac23f4c738c0a 0x240420b886d18d6) (w 0x31cc4808c6f18e6 0xc4758c4b02f2 0x212447b88f311da 0x1c8447d4179869e)) (q (w 0x684373890509e2 0xb5e16b820688ff 0x11fc302831f115d 0x23ec62c890488ff) (w 0x11fc48087290e3e 0xd3c47b800302f2 0xd3e4e6800282f3 0x11fe34a845f06e9))) (q (q (w 0x2fa4181837b0231 0xacc39c8139007a 0x11fc24286970562 0x2ebc39f87590ee2) (w 0x2fa6158830488ff 0x312e3fc88711449 0x2fc39c813917d1 0x176c3b8847f017a)) (q (w 0x11fe39f87590bb2 0x22e440088b31716 0x31ae27a84ed0d7a 0x1fe4438847f1895) (w 0x2f6c635832b10ee 0x13b435e8c5d17b2 0xcac458447f89ea 0xd3c23f8c4898d7)))) (q (q (q (w 0x161c5b3447f8006 0x31745ec8bdb1893 0x44c55f872a98df 0x106c39c472b8232) (w 0x9a439580bd017e 0x1d443dc8743030e 0x1d023bdc7bf0ef6 0xc0401e82190566)) (q (w 0x54c0a781150606 0x31ce3df872b02a2 0x864182815905fd 0x2f405f87390562) (w 0x4520acc7b918e6 0xacc05e8305015a 0x82411881bd0e82 0x1dec02182771812))) (q (q (w 0x241c40687bf02b2 0x182c2fd8c6f121a 0x13c427684f508fe 0xc1a785ef0d7a) (w 0x1944368870a869f 0x1af41a786e288ff 0x1cc4303434f8006 0x1cc6348859a8c0f)) (q (w 0x2ad655a8151157d 0x17c615580e30be1 0x252a637c56f0af9 0x9243db4c7387ba) (w 0x61c55a83b898eb 0x1ccc39587770f4a 0x2ad65ee8baf0f7a 0xf40c381510229)))))) (q (q (q (q (q (w 0x1ddc5d7872b156a 0xc0255acbdd0f7a 0x1a540a98c77829e 0x2ad43bb8485030e) (w 0x2f745d787bd0e56 0x31e62c3896a956b 0x304263dc1c70409 0x80a0c3c067030e)) (q (w 0x1daa63ec2510492 0x1a5a63fc9cd0c16 0x1ce2640c2b308be 0x45411881bd0b26) (w 0x2440218c090412 0x2ebc3dc872b156a 0x1dac2fd8c7917ba 0x1af427884ed09ea))) (q (q (w 0x31fc4e685ef06f2 0x1dea2c9c6bd0dc6 0x1ef43bb818702b2 0x10c13b8c1e82b3) (w 0x17e3dc815900be 0x17a0acc32110e1 0x1dac2fd815918f2 0x1af427884ed09ea)) (q (w 0x2fc05e85ef06f2 0x273463f8593148e 0x15c202fc003069e 0x33440141598562) (w 0xd3e1188208830f 0xacc0598305021e 0x106e20d87348ae3 0x15c41828111069d)))) (q (q (q (w 0x133c3e6841b0566 0x9d451283870996 0x1d544958c330bf6 0x1af437086e3082e) (w 0x31745ec87530e9a 0x24445ed882312be 0x17c627805f0006 0xd3e5d3884080bf)) (q (w 0x17bc2fb858710b9 0xcec63b83808837 0x2f240808a568ae3 0xbac06d8a8510b2) (w 0x21543fb82b70d56 0x164c19b88468b27 0x81c43285350392 0xdfc0458335067a))) (q (q (w 0x28940428281070e 0x1f5c42d8bd90fea 0x164e429884d0f7a 0xac410f814f0605) (w 0xcec2b88b690702 0x21343df87930b26 0x218420d8bd910a6 0x13b427886e1069e)) (q (w 0x212c35e86e309ea 0x5742a9414f90ae 0x2cdc37e434f82a2 0x164e19088408837) (w 0xc0bc805f029e 0x53e157869680bf 0x12120bcc56f13c9 0x6dc5fe874108be))))) (q (q (q (q (w 0x81c10180490222 0x5dc3d28a25049e 0xdfc3e687330f7e 0x9d42fd860b070e) (w 0x13d4436832b115e 0xc37186e109da 0x317447988ed1012 0x17c42488f711d6)) (q (w 0x1cae12682388223 0x1f340bb8059144a 0x22bc13a838706fe 0x9d462083868eef) (w 0x1d343bb477b915e 0x13d443687330656 0x23cc47688090dce 0xcac3bd477798ba))) (q (q (w 0x2f43df886d0e82 0x2ca42418415004a 0x1ae435d87770dba 0xc47581110d1a) (w 0x23dc47988ed1012 0x21b2088c05f1092 0x17c08887778642 0x44627886e280bf)) (q (w 0x259c62f477b8d7a 0x1e9619a87108f27 0x17244aa89d10dc1 0xc02f86bd0ba6) (w 0x17242e989548fef 0x11cc15e86a494af 0x174c3fb88f088e7 0xd2439f405f80be)))) (q (q (q (w 0x177434b43498696 0x2ad615b82ce8fef 0x176c09c87730f7d 0x2b45d3c2ff0602) (w 0x1a442404baf8602 0x182c4f24bc98afa 0x307e31c859697fb 0x16fc1e28b3307bd)) (q (w 0x31061a186fe9867 0x7541034c4f8d6e 0x31de29f8a0e98bf 0x2aaa63cc1d50b35) (w 0x31e62df8c790d26 0x1cd263fc0e705bd 0x2a8a641c2ad055e 0x277a551c1bf04f2))) (q (q (w 0x1cfa642c0e501c2 0x6d2643c7b90a5e 0x118c4eb4c89844a 0xbc41734c8b88c2) (w 0x17e40bc4c8d856e 0x323e34786fc82f3 0x225644a84211259 0xf1a081c1610205)) (q (w 0x16642cb81d30eba 0x32463d787b88ebb 0x19c2560c1c91581 0x1b0c4814c9387ae) (w 0xa461508290992b 0x89e12d81b1044d 0x325e39a87ad078d 0x326613082630e19))))))))) (q (q (q (q (q (q (q (q (w 0xd0464dc17b0701 0x233435e88e6993b 0x32861d0858c993f 0x1252651c5cd11e1) (w 0x147c4694ca58d46 0xaec1d04ca781b6 0xb3c58182bd1953 0x307e60f870a9957)) (q (w 0xf0252dca5b0781 0x31e2656c4950842 0xbbc5104c79878a 0xa0c5494caf8576) (w 0x32ce23b893c9963 0xe1265ac3c511e1 0xcb44574cb78302 0x32ee22585569973))) (q (q (w 0x19b265ec0d70929 0x17443384cbf8c02 0xf142cb4cc1888a 0x19fc12c865c9987) (w 0x112c5b84cc58d12 0x331e2b688fc96e3 0x12ba664c6910b2d 0x1b045124ccb81b6)) (q (w 0x333e2348492999b 0xb62668c267041d 0x116c2514cd394fe 0x333635f8ccc99ab) (w 0x335e3a9874d00b1 0x2d42558c1eb1561 0x12cc58486a302e2 0x105c2a84cd9895e)))) (q (q (q (w 0x1b045128b9516e2 0x5ec0c186430c7a 0x2e561c2870114ce 0x16aa66dc4450aa9) (w 0xbaa66ec6a70ca6 0x337e16086af03da 0x2a7a581c0d71605 0x1b8a670c5270a52)) (q (w 0x18fc5774ce389ce 0x2d6e2d68b5a95df 0x29e2672c32b115d 0x289253cc4450b6e) (w 0x1b8231ec6430c7a 0x249c5128ce78d72 0x17cc6734ce984e6 0x33ae1d3849899cf))) (q (q (w 0x33b61a283471449 0x129a677c52d1775 0x1a2c2be4cf1878a 0x307e28f8c1e99e7) (w 0x289267ac0db05cd 0xe1a67bc5290a42 0x289267cc2810306 0x327419f8cfb8306)) (q (w 0x1ee267ec37f070e 0x1b8c370841709d6 0x340635d86e299ff 0x340467e4d0389d6) (w 0x34162068a249a03 0x289216bc2d7022d 0x2fc39a4d0789da 0x36450e4d09817a))))) (q (q (q (q (w 0x39c1e28b24943b 0x343634a84a69a17 0x154a687cc830ea9 0x1a5416e4d1189e2) (w 0x344e07383c5094e 0x277e0e881cd13bd 0x345627584f30f79 0x23aa68bc7d70a69)) (q (w 0x180c49347778eee 0x14a68cc287124f 0x291457f4d1b80ea 0x182c47e4a4589e2) (w 0x183c1444d1d915e 0x1ae435d8927144a 0x1d4c3ca86e30dce 0x1ae42fd86e0924f))) (q (q (w 0x33a43df82891a3f 0x1e5449384eb09e6 0xcfc1a087430ea6 0x249e34686e48f2b) (w 0x1c4422a85410105 0x1cc42514d218d0a 0x23c04585549a47 0x1c2c0b8870c9a4b)) (q (w 0x33f2693c6530d4e 0x3402694c4eb09e6 0x1b8c37386b90c1e 0x1c2a680cd1f1a52) (w 0x1b82694c53f0e3a 0x23c3394cf399e6 0x193c2d24d2b811a 0xa7c17a820e9a5b)))) (q (q (q (w 0x1c5c35382a29a5f 0x34c63c3873e8547 0x4cc09781610521 0x84e17981eb0426) (w 0x34ce17980f70261 0x28fa52cc2f314b1 0x148459f4a3f8ca2 0x1ac425d8a1a9a6b)) (q (w 0x1a442be4d3781f6 0x17dc3704d39890a 0x1aa44ee4d3b8d72 0x100c3fd83a3006a) (w 0x10a62148ade93bb 0x2b7e36986a91705 0x2e0e36786d91871 0x1bea69ec7251459))) (q (q (w 0xf1429385970d16 0xb8617482e09a7f 0x2b6a174c879160d 0x26c1084adb8586) (w 0xb041d1409b841e 0xb040f682e6960f 0x350e32785aa9a83 0x351629d86d30e1d)) (q (w 0x2afa0b3c1670209 0x9f44224d478302 0x10ec21c870a9a93 0x6cc15e88129a97) (w 0x1d5429586fe8367 0x195c3864c2d985a 0xe826a7c3611a9b 0x354624a849301a2)))))) (q (q (q (q (q (w 0x22f23cdc79b0f7d 0x113a6a9c91104fa 0x2c5c45a4d558f82 0x3566197886a9aaf) (w 0x6826adc2bb102d 0x1adc5c94d5d8bfa 0x35862c4885c9abf 0x358e1a286470df9)) (q (w 0x1e1c2cf81a903b5 0x1cfc2fb86450bc6 0x167e2b686b7144a 0x68205bc0b702cd) (w 0x7ac17341678c0a 0x1cc639884a69acb 0x288255cc2c11571 0xdb41714a218582))) (q (q (w 0x26c1534d6783ce 0x33416742a7841e 0xaf46ad4d69857a 0x35ae15d88129ab7) (w 0xdc1734d6d857a 0x32b424b4d6f806a 0x35c628084e4995b 0x86e31d821b0bc5)) (q (w 0x12da6b9c6b70df5 0x5b41714d7582e2 0x14c1084d7785ce 0x299c34684a29af3) (w 0xec44eb4d7b8a4e 0x292c4314d7d8756 0x36064e881a09aff 0x2bca6c1cd3b19fd)))) (q (q (q (w 0x155a579c5b10ada 0x12da6c2c4470306 0x35e26c3c47101fe 0x36260f18d798136) (w 0x2e3a510c0131441 0x7942d24b8f8b62 0x16dc31f8d3e9b17 0x363635184ac9a7f)) (q (w 0xafc0f3836505c5 0xf3601c83cc86cb 0x19ba664ccc9094d 0x33226c7c0930122) (w 0x16c42bf4d91878a 0x543f44d938ada 0x35e26cac97d002e 0x141c00b4d978392))) (q (q (w 0x7546894d9989fa 0x367634686e09b37 0x36546cfc6150b0d 0x368e05d812e9b43) (w 0x343e021803d1a1d 0x36962dc82830405 0xf3a6d3c3211111 0xe41e843cf8072)) (q (w 0x311615c8c4487a3 0x2d825c1c6d71705 0x1c9c5174b6191ea 0x28be30d8bb08e4f) (w 0x308230fc61f0c65 0x3640c3463381a6 0x2ec63108584830f 0x2b6a610c6b11b0d))))) (q (q (q (q (w 0xc44a24adb8d62 0xb161628c88928b 0x34a2568c6b115a1 0x1aac6b34c898d52) (w 0x353e38f8d4e9a53 0x2e022d8c5b115a5 0x16b45774ad38562 0x28860088a2095df)) (q (w 0x312a0b1cd6f02c5 0x25cc6304b8190ee 0x31864bd8c629897 0x32ba631c39d1915) (w 0x1b046774c8b8026 0x2e262188b88995f 0x321a5a2c4311689 0xb46424c878862))) (q (q (w 0x277e01789de990b 0x2dc2677c43119ed 0x10cc31e4b71885a 0x33862188ce08c7b) (w 0x343a67bc3991af9 0x1c746904d0f8056 0x34d62308d349a43 0x2f82611c4311845)) (q (w 0x2f745e94be18862 0x33a61438ce897a7 0x169a5cac5271729 0x2d826b3c4370876) (w 0x35f636a86d10da6 0x308a645c0111915 0xadc6ad4c2397ba 0x1b5c2f4830c9ab7)))) (q (q (q (w 0x18ac30c8c389b0f 0x2dbe0e48b6e9b53 0x2e0a64ccc9905d5 0x172c49c4895912a) (w 0x24e653f8aaa8b97 0x30e259dcb3b0309 0xdda6d5c6230c2a 0x35dc17181b504ba)) (q (w 0x36b6024811684bb 0x1b8c30484eb1449 0x36be35b8d3b0342 0x18246d8c4f30dcd) (w 0x26a41a188e09b67 0x1d643b480f09b6b 0x2d2e3688b4a81e3 0x1faa20dc5ef0835))) (q (q (w 0x94c37d4db780de 0xeb469c4db98dfe 0x1a641e784b69a73 0x107c3404dbb8d3e) (w 0x11642414dbd8d0e 0x2df605e8b7c9b7f 0x2c126e0c0bf1595 0x16b44524b05808e)) (q (w 0x26aa2d6c8a3114e 0x2692452c5b30b8a 0x16b445289a30b72 0x22965cd88de8b5b) (w 0x26ae30e8631002d 0xb8a5cdc2831361 0x1abc0f68cdf023e 0x337e0878206823f))))))) (q (q (q (q (q (q (w 0x20a6e1c1750709 0x2fba1b2cd7706ca 0x37c16e4bef8556 0x10ec5a34dc5855e) (w 0x6844be4b478872 0x37262f7871f1b8f 0x34f26e5c29f1655 0x2d7269ec4350876)) (q (w 0x1b0c17f837f045a 0xcdc1b8871112fa 0x10e421d82d10556 0x23d4487808100fe) (w 0x118c0d28cf69b9b 0x19145ae857d08c2 0xf1466484a7171e 0xb8435880db12ca))) (q (q (w 0x1fc379837705c6 0x15b440e842b0102 0x1aac6a5407f8b5e 0x25f403f894c9a97) (w 0x236417782b71a96 0x17bc37586e91b9a 0xc6469e8d6712e2 0x25d41ff8401155e)) (q (w 0xcd4388897c80ff 0x10e421d837f0342 0x2cac4878d3d84ce 0x1d526a5c5ef1b96) (w 0x372e3de826b04f6 0x23644dd84f31a02 0x1aa4355896912ca 0x347c4be86bb0e3a)))) (q (q (q (w 0x10ac37381a10dc2 0x352c2f78925103a 0x37346e4890e9b9b 0x27d442a4d4b9a96) (w 0x35f438a4dc992d2 0x1c746e48335066e 0xbe446c81a112fa 0x10ec33e820f05de)) (q (w 0x19f62f7843907ee 0x19f469ecd3d1655 0x34bc4878d4b0bde 0x25d403f89791176) (w 0xcdc1bf407f9176 0xfdc19782e88cfb 0x23d2697c3ff0802 0x18da6a5c319172e))) (q (q (w 0x10041fb85771a5e 0x2abc69e8daa9b93 0xffc2008dc912da 0x243a69ec9750bde) (w 0x10d421d8d3d145a 0x371c4bc4a2d92ea 0x34f62f787250e3e 0xcfc6e4c27b1449)) (q (w 0x236416c8c9d19fa 0x2d844b48a9d09e6 0x1a3c35e86bb0e3a 0x1b8468f86e712fa) (w 0x10e41fb843b0342 0x207421583ff0802 0x243c45d85ef124a 0x373437589789b9b))))) (q (q (q (q (w 0x1fc5168d3d0392 0x23d203fc89b12ea 0x34f618a8a2d939a 0xffc30f8da90bde) (w 0x283a03fc97500fe 0x2a744be4dcd8d62 0x10ec35e86b716c2 0xffc200843907ee)) (q (w 0x37460da87ca9b9f 0x25f438f8b471459 0x340446c4a2d8342 0x1c744b486e11b9e) (w 0x9d4492881d0856 0x243c1528b2b1b8e 0x28bc45d8979145a 0xffc04080770c4a))) (q (q (w 0x1fc0fc85ef12ea 0x2cae5678d66945b 0x6fc13a8b5d12e2 0x25b42e485ef1176) (w 0x17bc0d04b47921e 0x374e18a8b609b8f 0x2d1c30f8d3d1b51 0x28b42f7897507fe)) (q (w 0x1724546461f80fe 0x17245954a8d92da 0x2cae4b688bb037e 0x6fc5958a8d12e1) (w 0x1a1c13382991176 0x25b42f784350876 0x2a360ea8bee8533 0xa64392831f0c6d)))) (q (q (q (w 0x10041fb8a2d0c3e 0x160a03fc07f12ea 0x75416f4299875a 0x28b61d68b288c3f) (w 0x60c3a14b2b89e2 0x10e425c8dcc968f 0x1ac45614d3d886e 0x2d8418e82e89587)) (q (w 0x243c1338d4a863b 0x74c1034d4b92fa 0x1c9438b8d4a9b9b 0x10d421d86830cfe) (w 0xba2392c07f12ea 0xffc20083f70656 0x352c4f983329a97 0x2a741c982b705e2))) (q (q (w 0x10e421d83930e5a 0x20742158d009bab 0x22ec4b48267124a 0xe4e1c9890e9a03) (w 0x375446c8d4b1a02 0x1fc4ba867f0d06 0x1c944bc843b086a 0x352e15b89e09a03)) (q (w 0xe1c27381750ac5 0x158e21a8439163a 0x27ca6eac90f04ce 0x37544be4dd7856e) (w 0x7ac6b34dd592f2 0xf142dd83e09acf 0x22c0498d6712e2 0x347c1a288d9144a)))))) (q (q (q (q (q (w 0x13b45e8837f1526 0x10ac58e838709ea 0x22ec35b8925103a 0x25d43418267052e) (w 0x258421d843500fe 0xcf46e94d67929a 0xffc20083f706fe 0xa9438e897d04ce)) (q (w 0x243c03b86830102 0x1fc4ba867f0e52 0x25946b3843b086a 0x25f46ea84bf097a) (w 0x3404394871d121e 0x1fc4ba867f0d06 0x1c944bc843b086a 0x340634f84b6854b))) (q (q (w 0x19226b3cd090ea9 0x253437d84a3078a 0xfcc26584c912ca 0x15244b084f71a7a) (w 0x14cc24e84c2929b 0x13b43de85d70df6 0x1f543f6894d08ee 0x23643a187550fbe)) (q (w 0x68462e841717a2 0x2c741c38a9318ce 0x249440e842b0ac6 0x1524152885504ce) (w 0x25f435b8729121e 0x1c944bc867f0e3a 0x10ec34182971136 0x158e03f8975086a)))) (q (q (q (w 0x13b43ea87ed1299 0x23643078a250e86 0x2a4c0d08d1f068a 0xe1c0be817706fe) (w 0x1adc2b188bb163a 0x1ca438e890f12fa 0x99c492881d0856 0x1fc4ba867f0d06)) (q (w 0x1c944bc843b086a 0x30ba2b1c2a510aa 0x25a442a839304ce 0x25d433f86830ac6) (w 0xa9421d843500fe 0xa9606d84a880ff 0x1b8a1c9c3c50945 0x6c40f844358992))) (q (q (w 0xfdc155831c8363 0x158e4bc840107fe 0x25c40e486a70b55 0x10dc21d8aab05b2) (w 0xcdc18e44378ac6 0xffc20083f7086e 0x32c403f443792f2 0x1c5221bc43712fa)) (q (w 0x10e421d86c90d56 0x1a0e69881e08ac7 0xc72392cc2500fd 0x10041ff83f7067a) (w 0x1c9419a856312fa 0xc764bc843711b2 0xc74487832312f1 0x181419588ba863b))))) (q (q (q (q (w 0x1cd221bc6bd0dc2 0x18d42c3456381d2 0x17f42c3896c8e4b 0x1fc6e786e10bde) (w 0x2aa445d47d5863a 0x1fc187831f11ea 0x1aec5124855863a 0xd042078093129b)) (q (w 0xe1c67386e1067e 0x18141bf86e70ce6 0x173c492881d0856 0xa0c18e87d511b2) (w 0xc7603f8855121e 0xfdc1bf83371ba5 0x1f5446c83ff0802 0x1fc42a890f0506))) (q (q (w 0x1b9a18ec31d1176 0x133c68c47d58c06 0x83242ac30106fe 0x6d4173823d023a) (w 0x32419987cb03c6 0x226c17782cf01a6 0x8324b0c2b7063a 0x1f2c0da823d00a6)) (q (w 0xc7444d82ef00ee 0x14e1bc8333056e 0x14c19582291ba1 0x20420082e7016a) (w 0xc7444d82ef059e 0x14e1bc8961056e 0x78c1748d690f95 0xffc20083f700a6)))) (q (q (q (w 0xbf418e889b05de 0x2e7c4be40538db6 0x14c35786ab12e2 0x59c45d405380fe) (w 0x2a744be807f062a 0xffc1fb805316c2 0x14e21d84390802 0xa1c13984131449)) (q (w 0xe0467986e702a2 0x10ac2e082db06fe 0x14c46c8925103a 0x1b8a03bc07f0bfa) (w 0xcdc2b886e110aa 0x207421586bd0556 0x14c46c807f124a 0xfdc392831511ea))) (q (q (w 0x1fc36d865f0802 0x289460183868103 0x104c19f834119d2 0x1aec2be80770dce) (w 0x1b84347868b0d72 0x249440e842b0b82 0x2044b6807f0bfa 0x712029c05311b2)) (q (w 0x165a006c00d0f06 0x10dc03f407787aa 0x243c18888f480ff 0x21e403f887900a6) (w 0x1fe0c189e680a7 0xf1a040c08f0ce1 0xafc55e41c58f5e 0x34bc4bc420d8d62)))))))) (q (q (q (q (q (q (q (w 0x39c664405380a6 0xc7615f82e6847b 0x145c281851305d1 0x14542828c3887ef) (w 0x15521ffc989110e 0x1a92200c553081e 0x296c249442b89ba 0x10e627587bc886f)) (q (w 0x20a21dc053138d 0x14c149408380a6 0x13760298b088527 0xa3a0b1c05302c5) (w 0x14c530428f80a6 0xd8e02983628e4b 0x1c4a1b4c05306d1 0x14c04f471380a6))) (q (q (w 0x5e0298016813f 0xa4200ac0530029 0x14c690429180a6 0x84e02982128f97) (w 0x366240ec05319b1 0x14c4d5485580a6 0x14e029836490f3 0xd962ab84c90a6d)) (q (w 0x45a44dc7df0a6d 0x1b4461c48bb8302 0x23d613e8c2e91b3 0x243e0e4833505c1) (w 0x45a492c0bb0225 0x144443d496182b6 0xdc17045119302 0x10ec2b24965806a)))) (q (q (q (w 0x25b632b808292d3 0x25c601a80390965 0x25d62e985cf12b1 0x25e648d86171869) (w 0x1f3a4bec2bf0d49 0x1b544be49ab802e 0xf0c21e83e092fb 0x271e3298b0d0cfe)) (q (w 0x296e38c871d1361 0x3222530c2bf14c9 0x18c42c44a658ca6 0x18b452a4a9d877a) (w 0xe82584c513157b 0xef42048015002e 0x5400b88249807 0x5400b87fa986b))) (q (q (w 0x2af62868abc99b3 0x6268cc46f09c9 0xe8c5074d21802a 0x141c25c8855002a) (w 0x2c1e1618b0690ab 0x162a697c4710d49 0x34f63698d319806 0x366623b83f707fd)) (q (w 0x373e0f58b070b51 0x30d26e8c41307b9 0x373c35245138a26 0x374e36886a4986b) (w 0x16aa6eac36714d9 0x13f442a4dd98cb2 0x376e0f58d7890ab 0x330263ac5d718e9))))) (q (q (q (q (w 0x151438a4ddd8506 0x7bc07b80829bbf 0x35bc38982e305ca 0x18e428f871083df) (w 0x78c1084de1866a 0x35bc38987249bc7 0x20c3898b509bcb 0x379e0f685a896a3)) (q (w 0x2c326f4c6d31805 0x28c3404deb879a 0xa444e24ded8cfe 0x5400b87ee938b) (w 0xcfc139837e9bdf 0x3e4028808284e7 0x29a207cc12d0266 0x150c3854df18976))) (q (q (w 0x10f41f14df38da6 0x12d636884b49beb 0x2ac24a2c94507c1 0xbc3414ab185e6) (w 0x1b4436980168d07 0x37e60688bf69bef 0xbbc0f582b704b9 0x55e0ab8bae9bf7)) (q (w 0x3fc05c8a871841 0x6440b14a8788e2 0x7b464641238246 0x1abc0648121104a) (w 0x37f662c8886975f 0x24726ffc3151195 0xbc46eb4e0198b2 0x380e1df8bb09baf)))) (q (q (q (w 0x1202702c17b0aa5 0x2d0c5634e07875e 0x1abc6a04b43875a 0x109621283c09a83) (w 0x382645f8ba9115d 0x382e4ca8ba91205 0x380a706c2750405 0x2ea44364e038842)) (q (w 0x10346484e0f90fa 0x154435f86c10792 0x149c5338d7b15aa 0xc459288269923) (w 0x35ec4974e11805a 0x10bc5c84e138736 0x38562938cd49723 0x87a70bc3471935))) (q (q (w 0xc142b7833918ca 0x2322632c6970602 0x2c7445489031836 0x386e06d8a849c33) (w 0xadc16780c90fe1 0x9d44344e1d85e2 0x21ea70fc31506fe 0x2ebc6a54e219bfa)) (q (w 0x35046eb8e1c975f 0x383a70ec0fb05e2 0x35c7104e238632 0xbc415b82cf1c4b) (w 0x22246eb8e1d1c46 0x23aa5d7cbaf1bae 0xb9419a83191742 0x387617882b70d5e)))))) (q (q (q (q (q (w 0x2ebc6ebcdd710dd 0x389e13285a4975f 0x2e5614185cf1729 0x10042aa82811755) (w 0xf143db4e29870a 0x1004714826f1c57 0x12a2714c42f070a 0x21d2716c02d0062)) (q (w 0x38c64418e2f878a 0x2baa719c08b1675 0x128a67dcd1f19f6 0xe6c1ce892f0a4e) (w 0x38de69282089c6b 0xdfc1c082811675 0x302e605837e9c73 0x3ec1728e3b866a))) (q (q (w 0xcbc43e82f1056e 0x38f435884c09c7b 0x12747114e3d88ee 0xdfa71ec32f1c7a) (w 0xcd47108e3f860e 0x265435880fb05ca 0x11dc17882b718b2 0xc5c4434e419c7a)) (q (w 0x3164722ce0b1c87 0x38f671e8e41093a 0x21f419784bb10f5 0xcbc7114e41865e) (w 0x3906720849d1c8f 0x2c4c724c54d0701 0xb944c48335163a 0xadc35880fb0976)))) (q (q (q (w 0xcac45f4e4b85e2 0x33ec727c87d1c9b 0x2c7470b84f309d6 0x24bc4c886b71ac6) (w 0x392c4ca882712c6 0x392e5d78e3d1c82 0x39462758b051449 0x1b841e28d1f0c1e)) (q (w 0x23c470486b7163a 0xcac48188f311fe 0x38265d4849d062e 0xf1432284f31ca1) (w 0x21dc43a8d73163a 0x382429388871106 0x38b46338e17141a 0x392c293849d1c6a))) (q (q (w 0x38265d78e3d1c82 0x31644544bc5978a 0x219a5e2ce09178a 0x38f64478e35862e) (w 0x227425d889f1752 0x267a5e2ce09178a 0xdfc4918275173a 0x3ec172833518ce)) (q (w 0xbc415b898d0d62 0x2f14450882b12ce 0x127423b84c0973b 0x38244f689809c13) (w 0x2f1417882b7173a 0x24545bd8e00973b 0x27b44884bc5973a 0xbc415b8bc51c13))))) (q (q (q (q (w 0x9d462b4b9d973a 0x3ec172833506fe 0x247c17882b70d62 0x11dc2608b9d1156) (w 0x2f144f6898a978b 0x2e765ce82f1056e 0x1441d28d750105 0x2a1c0f182610252)) (q (w 0x35bc17282e70246 0x48e07d86b105e6 0x4a2130c6c31785 0x20c2094c0510322) (w 0xf141ef4191874a 0x1bfc487859a85cf 0x20c6251868d0d22 0x48e15b80d30245))) (q (q (w 0x21b2487cb13110d 0x1b0c4878a878632 0xc6447f490f8dfe 0xc6447b4bc5935a) (w 0x243e19a890e98af 0x147c25b8c210749 0xb941e78123121e 0x2ebc3588a431ade)) (q (w 0x243e15b8b9d05e6 0x268c5d48a4b1789 0x13024c8c991118a 0x2e74260c2f313da) (w 0xb3a487c90f056e 0x35c5e2c2b705e6 0x243c0908bc49aeb 0xadc260490f973a)))) (q (q (q (w 0x1cd43c281da8983 0x2441358b3a9c83 0x62725c38106fe 0x48c4444d3f9a7e) (w 0x29c2534123879e 0x1f943254e5188c6 0x2e7409184c09ca7 0x4aa091c90f175e)) (q (w 0x1374039818900aa 0x62607d86b1079e 0x13063518b0715a1 0x155226ec3f710f5) (w 0x60c1c3890f812a 0x35cc70b8645144a 0x2c7427984eb1ac6 0x58a583c6b70a4e))) (q (q (w 0x3ec097812d0132 0xcbc7078b9d8d62 0xbc418c8123056e 0x395662c8994975f) (w 0x316472bc3c512b5 0xafc5ce8e551c2a 0x25fc58389889cab 0x2c1e4af88231256)) (q (w 0x395615f8b9d1caa 0x23da705cc591c15 0x382e705897f1752 0x395409182b7173a) (w 0x2ebe1788123175e 0x1ac407d83cf1039 0x37f272cc58f1cab 0x48c72c8b0701a6))))))) (q (q (q (q (q (q (w 0x2c1e18c8baf05e2 0x2ebe2c781231ca9 0x2ebc72cc32f1c1d 0x382a72dcb0705e2) (w 0xbc45838e5b175e 0x15b42d98bfc960f 0x2c1c06b8ab4975f 0x9dc71b4b0785e2)) (q (w 0x2c1e5838dd69c17 0x375e2c782f11ca9 0x38e24f0c2bf13c1 0x1b0c6b186ff0a62) (w 0x4244b3882b067a 0x375c4c689e111f6 0x34c43f49e19142 0x2c1c48a89e11baf))) (q (q (w 0x137424a49e18246 0x137623b84691456 0x2b52515c3151191 0xe8a583c45b167e) (w 0x1abc07d881d1a82 0x389417888831c46 0x278409180c901a6 0x56c2524b3f9a96)) (q (w 0x85e10b81b49c4b 0x350471bc0c90745 0x1abc07d8b9d103a 0x38726a0c2f1056e) (w 0x116c29384a501b6 0x35044898e091c02 0x2cfc48c82b705e2 0x23ea4f0c9e10246)))) (q (q (q (w 0x382660d8b3f862e 0x228448a887f18a2 0x3ec40e49e193c2 0x30363618c0c903b) (w 0x2ff2152c2a51061 0x220c43488318ada 0xc741bb4e1d90ce 0xdc03c807b12ca)) (q (w 0x149c152431d806a 0xf144a74e5b878a 0x16ec72d4e5d8952 0x38c42dd82a49cb7) (w 0xf141524e5f90ea 0x3972731c5bb1cc3 0x34fc3f94e5d950a 0x25523e7c7fb0f9e))) (q (q (w 0x27ca69fc98f1cb6 0x21f472dc2b705e6 0x28e406d8da29ccb 0x34ca6d1c3ad150a) (w 0xa4415080f702c6 0x3cc0974d3385e6 0x34cc10a4e678192 0x6d2699c2f3056e)) (q (w 0x78c55c825d0612 0xadc17987cf04bb 0x220c19789ac8613 0x399c69983088f9f) (w 0xbcc1e7881d063a 0x2092184c12313c2 0xf1459280db1486 0x266c4c08953131a))))) (q (q (q (q (w 0xbcc733881d0612 0xc261e7812313c2 0x3982699c6b11cc9 0x397a730c52705e6) (w 0x149c5d488f1062e 0x16bc1798e611cbf 0x255a69fc2f31a7e 0x34fc4d189851b46)) (q (w 0xbcc6998527127a 0x34c43a49578d62 0x255c6eb82ce9a67 0x278417982b70612) (w 0xbcc72a43098246 0x34fe1e6882892af 0x2ec5644da39a82 0x27b46d183089593))) (q (q (w 0xadc4f082f30246 0x290c08e82ce8613 0x47615b82f30ff6 0x398c5e2cd331789) (w 0x23fa699c52705e6 0x1fcc0f180531742 0x1c9419a82f31a66 0x144019811d056e)) (q (w 0xf141d683de823b 0x254c4c689990b5e 0x4743f9c99b1302 0xf3c40e803b127a) (w 0x48c4f082f30612 0x3cc0b1812c823b 0xbcc091811d0192 0x27841848051056e)))) (q (q (q (w 0xb3c069887c823b 0x149c7318e5e82c7 0x34c1968dfc903b 0x20744c282cf1322) (w 0x1fcc17982b702c6 0x474358803b127a 0x20a08ec9e10612 0x7ac3928d771c4e)) (q (w 0x1444f6811d0d5e 0x278417983090066 0x398c485411d856e 0x24544ab89130a4e) (w 0x2784179811d1232 0x27840918da30246 0x129c1e2895c823b 0x25320b1c12f01b6))) (q (q (w 0x1b8c68f817b0c1e 0x93c5758cf90dce 0x232c13a837f040e 0x116c0b1803b0656) (w 0x6244da899709e2 0x251c41e80d3065e 0x16f417889a112f6 0x58e44488ab135e)) (q (w 0x129c2ab83d312b9 0x4bc09980db02ea 0x81c1278cfa825f 0x14a4465827506fe) (w 0x2c1c1d48d350656 0x25ec4a3883d0ba6 0x2b5c4da84f115aa 0x183c35d87b48313)))))) (q (q (q (q (q (w 0x1b9c3718d1f0c16 0x251c0c4832b1196 0x13c456a802512f6 0x116c56b89b515fe) (w 0x2ec097803b1112 0x26d42788aff15aa 0x35044cb845b15ae 0x48c45582f102c6)) (q (w 0x48e08e89a1123e 0x4740918e5b1111 0x1d5208ec11d1316 0x48e68f86e31a2a) (w 0x383208ec9ef0239 0xa0400e412f83aa 0x1da464181638eb2 0xe6c29580ed0eca))) (q (q (w 0x29fc01684330c8e 0x27044df859b055e 0x6260ea8aab0c3e 0x22b2184c3ad1481) (w 0xc5c46647b58656 0x20761a1833d0fe7 0x25361a1833d1199 0x227462c832f1151)) (q (w 0x236c62c88e692a7 0x3164197891c92af 0xd0c0c449919222 0x1b0c62041898b7a) (w 0xb6c05384829337 0x300439a8c8308be 0x2b2e00d8aca93c3 0x1afc5f9843316e9)))) (q (q (q (w 0x2bfe6208a7f0e02 0x32443d684ef0f79 0x10bc1e486bf0d82 0x12747098e1514ce) (w 0x18e40e485a68793 0x243e048890e960f 0x1d943b481630e69 0xabc0ae864701da)) (q (w 0x24e430f89c1055a 0x58e1a181d51556 0x28425bacb6918a1 0x16f449c861f137e) (w 0x24c59d461f83aa 0x284620b85829273 0x27843b3800101d9 0x36141a787550e7e))) (q (q (w 0x324635a86fc93c3 0x117c39d87630181 0x2b1c24081b90382 0x18f20dcc3ad1686) (w 0x2bfa31ec6b7180e 0x316471f4ac78306 0x2da45e34cfb865e 0x264408e881d19f6)) (q (w 0xd0c5ba495392a6 0x237c450891516eb 0x38a24a9c11d12a6 0x33ee0e88aff0306) (w 0x2ea43f94d15972a 0x19f23f9c4bb11ba 0x27f447c89930506 0x33e46d74d33862a))))) (q (q (q (q (w 0x1adc620852b126a 0x34d418a88f89a6b 0x2da445f8d33131e 0x258c413892f132a) (w 0xb62699c3430976 0x25dc35f86c11a2a 0x299c6bd8a7f0e02 0x187c71689bb1066)) (q (w 0x34cc29383431c26 0x313a3f9c4bb0fe6 0x223444f88a90a4e 0x47419787f31a2b) (w 0x23aa3f9c9530976 0x20cc1a68d33862e 0x244c197891d1a6b 0x12ec08e87f3119e))) (q (q (w 0x24d471c47f392a6 0x14c4460831511f6 0xcbc4cf8b1316d2 0x228448a898d0686) (w 0x1fcc4b3882b11be 0x47408489530976 0x254e08e886a8fe7 0x254e4a983431815)) (q (w 0x302e016802f05bd 0x254a6a0cb270df9 0x27f444249538fe6 0x36140dc863d1102) (w 0x14ac43488750ba6 0x2c4c5b486fd0a46 0x38820dcc6b709e2 0x2d1a31ec7f312a6)))) (q (q (q (w 0xc644a6495382f6 0x1fcc31e8866968f 0x21fa31ec7f310de 0xb6231ec63d0fe6) (w 0x1c0435f86c119f6 0x26ec6bd8a6714fe 0xd0c2938c79172a 0x21dc438887d10ea)) (q (w 0x31e643588670ff2 0x31e267dc31911cd 0x47431e84bb0fe6 0x31e60ea8af28c7b) (w 0x18f63f9863d10dd 0x21fa289c5030a25 0x363231ec7f30c7a 0x4746ac47f38d3a))) (q (q (w 0x255e08e89571b1b 0xb6c64186951c0d 0x302c6c289e10eaa 0xa040fd894493c3) (w 0x7ee2a6854b070a 0x10c40e881cd13c2 0x2c4c64a8c40839b 0x30040e649458686)) (q (w 0x25120e6c1d103f6 0xcac70c83810a9a 0x1320fdc343062e 0x2c6c16d49e1803a) (w 0x7ea58dc2a90d46 0xe120fdc957065e 0x21b264ac18304f6 0x31043618da39c3e)))))))))) (q (q (q (q (w 0x2fbc6d14daf8686 0x174c6d7852b039a 0x12740c4834310ea 0x4244ab886710f6) (w 0x1b0c54341cd83f6 0x7ec0e68e229b5f 0x7340dc8886839b 0x219c3fc887110f6)) (q (w 0x4244ab834303f6 0x73664782d88373 0x234a0fdc2450492 0x21ba4abc47101ea) (w 0x2d620dcc1b91322 0xf0c665499183aa 0x7542de859d140a 0x116c22f80ec9997))) (q (q (w 0x190c5f38ccc9c0f 0x2c725f3c7010dfe 0x383624a8ccd89ce 0xd0c58e8e491881) (w 0x187c0c44e1f8d6e 0x29a443541898686 0x2c6c606886c9c43 0x35c35684dd0572)) (q (w 0x300a26eca691106 0x62426e4b1b8a06 0x18f471083430212 0x1fba26ec11d0372) (w 0x219a3f7c2bd0576 0x6e431e84dd14d2 0x29a606b8e0c89bb 0x2e6a606c46911ce)))) (q (q (q (w 0x2c7470c837f13fa 0x12542738343062e 0x32b25cdc0d708d2 0x2e6c06b8e1988d2) (w 0x2e6c70f88869737 0x6e431e811d181a 0x29a44544b9b89ba 0x18f423484dd1736)) (q (w 0x29a672384dd8372 0x1edc3f684430e85 0x9442ca8b710c92 0x26ec25187010aaa) (w 0x1a3435f86c105b2 0x149c1a18c410d1e 0x21ac40e88328887 0x2652324c8e711ba))) (q (q (w 0x2e5456347ed9c3e 0x25dc4dd81d10886 0x1adc70982d9154e 0xd0c2938c410d1e) (w 0x192408481890fda 0x47426e8a691a2a 0x250c35b8bca8313 0x192615c82ce89bb)) (q (w 0x247406a84691c19 0x1fb469a89128fdb 0x6e431e8c0f123a 0x6e608e8189119e) (w 0x1b0c53e8ca70dfd 0xc7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336053757865033852),(6,163421384845592134983488684036),(10,128657491853459),(11,128657491853475),(12,131952268165232),(14,468400752277372933),(20,10872832007),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(41,4989935807690343668851409366941830),(42,11275468937),(43,11275534473),(47,66498742336053757865033769),(55,14942214005766452543494),(59,33249297426094276479590409),(62,1144019871287689398),(63,62128917061649),(64,4169459613795195428873),(65,95668115996806),(77,101166412513425),(79,105015240040582),(91,117658147291287),(101,990910679572750483),(110,382823562593116179),(118,10256777031044749778962),(119,10256777044239291973655),(120,1744480360882367976155257424183302),(124,4381532844222661455497714086346886),(129,819743653069250706),(130,963857191877664914),(131,963870386419859607),(136,68727664812117),(142,1144037463540818073),(143,69822476669749443752566933),(145,20771662128294900127937373534419025926),(147,10805747849),(148,55616823408919120069165201),(151,31435871632023758079074340),(154,9224362949183414198299),(155,138549002207276),(162,119859250946199),(167,549493036112338963),(171,20272937941219549022912573538493153303),(172,549494685379813411),(177,172880724449083081785109934608185095815174),(179,69827377897517),(188,481942341511651369),(195,89070979162196),(196,628941246887178012045567860801),(200,8117526748223207784582),(207,1008911880453062808),(208,8523849836),(216,819750801170038951),(217,105565130121280),(220,628941246887178014246336192609),(226,218258830065735),(229,1260140483612286810789112826616193675690033156),(230,572017629976780838),(237,10846928735012546469922),(238,10847144907794660253730),(239,10847144912193109426215),(240,10847144912193109418018),(244,1148553160413274281),(247,631423777496674764895307374736),(248,819750800968704162),(249,1035923583082487970),(250,1035927981531660455),(251,1035927981531652258),(253,571991241227903023),(261,65288230010875998232559764),(262,7932955738440927092889),(265,4888632708066948946571703683711110),(267,97867676278827),(269,302091525725015562062389534765),(273,1058443780578132131),(275,128654404575399),(286,33249297426088228964196377),(302,628947895979257966596164231331),(304,69825297129531),(313,62126769496111),(327,1085464828586475654),(328,1085464828318040198),(329,1085473624947933318),(332,3984965149813551734820),(333,74356870862036485904154771),(337,1148557009375518910),(338,455617247499208736162250940486),(339,72542633555360055442088102),(346,14757656497436265562130),(354,129205166981283),(355,120409074065542),(363,257510570782376071020819980296),(368,855785096552431766),(371,3837386685926861209608),(372,128657491853468),(387,9297866146465194582057),(388,463926292661215268),(398,9372053980518251159687),(420,119686534117683002794442758),(423,53332488216599),(424,131953409015920),(427,1582186424452580546205703156662278),(428,2555776748051376657561661292544006),(433,1148524020670529670),(434,866596112242180292797012377630),(436,1148522920890466438),(437,9408708773487305965718),(441,222849155601905810708910620676),(442,698235057715132394369278263314),(457,463922444504809545),(459,10872832067),(464,108312768168070),(465,13355991186),(466,116009349562502),(475,11953868503918762827780),(476,11953940561512800755716),(477,11953940565911115702276),(479,14228750533),(480,15302492357),(483,179226167279687),(484,38387158345452511361040446),(485,179227241136199),(486,1753287),(487,1884359),(488,15436792007),(501,980472087565787576298069237766),(506,14942340130748496445506),(507,139103926198485),(508,112710814679174),(511,1135035763789889620),(512,53332622811168),(513,120407396073606),(514,129203489095814),(516,128657491853447),(525,77380144578683156778819646),(526,9445818464106203160752),(530,15302434957),(532,15369609357),(533,1108008118578200754),(538,68727664795739),(539,633901773896604304574244364498),(540,973058653721318497155226894402),(541,1013405584475791494),(545,2576106206328398073581627808940038),(550,12396644407632368042000),(551,12396716465226405969936),(552,12396716473473078755344),(555,123159329734800),(563,14942268070955837972498),(569,137455464046739),(570,981902380739747986),(573,139649990410366),(574,3837377677628765667349),(575,9445881518900375281886),(599,999917878962077846),(602,9445881518899972595902),(608,972895729294401689),(622,138546988474418),(648,1139532215987470420),(649,9335106466769972928608),(652,1135030266232471708),(654,1148553161084821670),(665,12913153249393756520478),(666,12913288357932669026334),(667,12913288357382577635358),(674,1008928926708973726),(675,1144037465621479582),(689,973047167450103448657668915204),(696,549474892626935839),(713,12953255960),(719,778601280274203818297632264159730780646473576711521959942),(726,1080990369708310633),(728,486445391383535689),(741,3726571092053426774024),(760,32439284260889),(767,16912900220),(771,247607956756579826726766428164),(777,2271899778577775274351287710793772),(783,4685936913316762279977),(793,89070979162136),(798,534855084482324628205791043639),(800,4169432591651031146543),(804,12550865044),(805,13503584177088541573166),(806,13503584176538450182190),(814,1144045712696983726),(830,35738087776304),(833,252563344060155608334577418256),(904,1153061708313116862),(905,1148522920622030982),(914,609123930057148854766536884358),(915,1157564200911634496),(917,3984780473089221042188),(920,3837386685926659637270),(921,14352044320389790793794),(922,14499438098204019703812),(923,563017030879158357),(924,14647012050793696116740),(925,14794586003383372529668),(926,14794766178158820032578),(927,14610172612439680614406),(928,15089733908562725355524),(929,15089787958356128956422),(932,3252489),(933,3350793),(935,3219725),(936,3350797),(937,14351918195407746891782),(938,14462598659850004201478),(939,14647120165776485146642),(940,14794640053176776130566),(941,3187055),(942,149741523498488979248837703033949887004678),(943,3219733),(944,3252501),(947,3252503),(949,1581100),(950,3219739),(951,9408965512754617630815),(953,3350811),(955,12482773050),(957,68725986992187),(958,3837170491702391414819),(959,3219749),(960,3252517),(963,3252519),(965,3350823),(966,3219755),(967,2150158261098418866108090116431890),(969,554629177676250378731163729936),(970,170157301932109500654031331856594006835206),(971,2498849),(973,11252991316006586122306),(974,3219781),(977,10872832079),(978,1153061708313116735),(979,3219805),(980,3252549),(981,3318085),(983,3252551),(984,3285319),(986,100066094661676),(987,277332120402588647808542720046),(988,14610298737421724516418),(989,262472305979671137239970709570),(990,14499618272979467206722),(991,15053020595190753755202),(996,1139532766214004890),(997,5172611207969905655086658834776198),(998,3837138964855463813125),(999,15436054630),(1002,68727060791373),(1006,94568872820780),(1009,92369849565224),(1012,139648849559678),(1015,15302287460),(1016,10872914066),(1017,999917878962077875),(1019,549500184615862322),(1021,117658617004118),(1025,116559105376340),(1033,105563989098560),(1035,100066430959670),(1037,89070643593240),(1040,138549337931900),(1042,123156175143008),(1044,127006882062505),(1046,1053962173263904832),(1048,4612154449420261629993),(1049,572025878663061566),(1063,1053962173800874068),(1066,74357571995958167096451285),(1081,990909029164671124),(1084,1067479020399337635),(1098,9261238419632245866620),(1101,15053110669932885622814),(1106,67707741924607740829220918),(1114,1148520721598988442),(1117,436884899660742664),(1129,8191327264458147020934),(1132,9408974522701309378684),(1143,1053966022695403578),(1146,508960088569258009),(1156,12949965645805820968966),(1159,53332622581777),(1169,2576175533690976350958313154134022),(1170,81915763957782),(1171,68726725247059),(1172,77077913344507014825640081),(1174,1130524467246309524),(1176,140203505017030),(1178,32439284391977),(1180,237708971168539468246924066822),(1182,1876180),(1184,4169450606598088564781),(1186,9297996752505602056247),(1188,3837170490052855488520),(1190,837769594772398143),(1193,123616244075262640916799494),(1195,8191327264454321791110),(1200,283744370790965256),(1202,104465954168967),(1204,633893310382813303043425280134),(1206,9408924976504311513222),(1208,1108004270019068039),(1210,16106987561),(1212,9335119974268373172288),(1214,1148553159004086455),(1224,4058752127208975163433),(1229,572008834085118007),(1237,1053962173263528008),(1243,62126769553453),(1244,508942495980642349),(1245,436896996973273119),(1246,391858252256043033),(1247,54429986775078),(1248,4058752127206357917737),(1249,454914145604223049),(1250,596756921190862108112477814918),(1251,633902378027508753398875365384),(1252,2271823009066154195719340926566406),(1253,2271823009066154195719341128007686),(1254,8389492795),(1255,9445818464106471301265),(1256,1876077),(1257,15905824890),(1258,97867877523604),(1259,2150158270771006118228631549427716),(1260,864796144299327633),(1261,16980517093),(1262,9408839397116543647830),(1263,1582191373794258791636246970105860),(1264,5354813648654648176182131672875017),(1265,9445818463004208210065),(1266,3984965149814423920681),(1267,62126769307665),(1268,137455463973047),(1269,828759099802067089),(1270,117110337847449),(1271,14295687321),(1272,77380144799411771899379857),(1273,101167016419481),(1274,53330676531225),(1275,1153054011597389873),(1276,6789194545579406074001),(1277,8892159398779313922193),(1278,16175112365),(1279,37783433161279211439538221),(1280,14832083052),(1281,15906611325),(1282,4058752127205888016406),(1283,589882),(1284,193140408490553001469529890820),(1285,132507192041649),(1286,15436415081),(1287,9076798002144061595846),(1288,3837377682026409787428),(1289,4058752127208773836841),(1290,65965048824849939653355528919397318662),(1291,100065961246871),(1292,14161477780),(1293,9076770979996407218326),(1294,1013428677710069917),(1295,15772459181),(1296,74356833941526190025367704),(1297,122105640140007374858846224),(1298,2150158270771006118235229424582662),(1299,572024229194063927),(1300,1004422574141300882),(1301,138551015473196),(1302,563005484933226569),(1303,1139541013222342768),(1304,102265454215226),(1305,7859114700806403817619),(1306,954858789118541908),(1307,9408839395470833500310),(1308,47834460618772),(1309,990912329042010260),(1310,3837386668332527419400),(1311,77380661420846272818454711),(1312,56631627382820),(1313,9076626847213192241302),(1314,68725986992148),(1315,8389361723),(1316,68727664844845),(1317,69827377799213),(1318,9445881521099733712991),(1319,117109935120537),(1320,10469843045),(1321,1139541008322527332),(1322,1153061709319864540),(1323,15301681193),(1324,1040432130579177608),(1325,1157565307067269232),(1326,1085468676877262984),(1327,1153060609605869661),(1328,9408947465916891193494),(1329,737829794609565677363315097612),(1330,9408965510005369086167),(1331,572024229395619902),(1333,9371810715761507786807),(1334,9445881521098324631742),(1335,9408979025751650787518),(1336,9335119959969353203776),(1337,549474892626976794),(1338,4169401049959085973529),(1339,7932955736791659724950),(1340,4685981960860659884105),(1341,8389361715),(1342,69822948237334),(1343,69825297104947),(1344,571991241496346666),(1345,468414498119122961),(1346,51682885672982),(1347,16979820602),(1348,499958389490360388),(1349,4169450606599229415441),(1350,572013781484757033),(1351,1108016365720494249),(1352,10469908585),(1353,69823350890544),(1354,10805059646),(1355,1108018015256764614),(1356,1139531116543770772),(1357,68727664943205),(1358,125908377247917),(1359,2555776747748960717202868393869318),(1360,3800358072196287201288),(1361,4169428086949006385193),(1362,563009334029361188),(1363,3691397127),(1364,68727060521005),(1365,463904850171019305),(1366,74356870835014338048475289),(1367,9335119983066211024996),(1368,9076838516395678572694),(1369,4612172464368527310884),(1370,12349530260),(1371,11275305000),(1372,9076653869361651851427),(1373,16980418765),(1374,9445881522747860590797),(1375,328785314934104084),(1376,9076626847213795401767),(1377,7932955736791659724953),(1378,62126769414176),(1380,671091875654574153),(1381,3837377677625946873861),(1382,69823350923296),(1383,752158315597078564),(1384,7969961829224420925593),(1385,3800295016303744548899),(1386,50583374045252),(1387,17047724158),(1388,16980598910),(1389,968375087236694163),(1390,463906499706937385),(1391,140202431144114),(1392,50583374045204),(1393,74357461157846844609806505),(1394,35738087776294),(1395,1947311891813782304172406491709446),(1396,887266306096152584),(1397,35737148137504),(1398,495453140528439366),(1399,4685981958111746515017),(1400,125908645748885),(1401,463926292795432998),(1402,391847256133091353),(1403,15369535597),(1404,4169432588350818648072),(1405,1582191373794443236556237485244420),(1406,67626139820052),(1407,247746666884758730729975484132365175078928),(1408,255045572327589054522597621764),(1409,972894630655230105),(1410,3837359656632314044433),(1411,127006881472551),(1412,9445881522747860492493),(1413,1148555359436816562),(1414,140203907670214),(1415,279253416822579247),(1416,54432134520902),(1417,69827377741886),(1418,53332421566534),(1419,131403183644834),(1420,837765198806908986),(1421,9335106469518751998149),(1422,8523849820),(1423,140203907670182),(1424,4169450606599229481008),(1425,1080989263283986477),(1426,47834460635158),(1427,67626139820100),(1428,68725651447876),(1429,563005485268770889),(1430,1053966022695256104),(1431,83019436843090),(1432,55617339931263982684496008),(1433,15839567941),(1434,3210102802482041643047),(1435,1153054011597127791),(1436,132506520682669),(1437,237708063293524588112805756934),(1438,92366023991336),(1439,123155839189050),(1440,9408924974859943420080),(1441,3837377681477190885412),(1442,2576128491667288936085706539925510),(1443,1139510769806221375),(1444,69827377856604),(1445,9445881518900375281854),(1446,8191327264457341984921),(1447,855784546460819582),(1448,631414406587574302241830600838),(1449,14228496468),(1450,423386199433338905),(1451,77380661308244735987212448),(1452,495453140528439334),(1453,572019281996062758),(1454,59380540940324),(1455,486445391383207977),(1456,1053962173263855674),(1457,1139548708125474840),(1458,92366560895016),(1459,564532698138107373520033136656),(1460,35738289020969),(1461,70729023437987629401161891),(1462,137455463973027),(1463,135255433273383),(1465,138550478782588),(1466,8264713354955475836969),(1467,1270067323734286354),(1468,9335119974268373672000),(1469,16980115520),(1470,50583239335955),(1471,77380144799411771899748512),(1472,47152018080079915230937104),(1473,138002401026172),(1474,4169292949822187536409),(1475,436871705521192977),(1476,2576128492272046993798200480104454),(1477,425883413369146834369548369936),(1478,17614096571487847502423012084151386128),(1479,463926291855884326),(1480,30830265051100522454581254),(1481,572024230469492798),(1483,69823350923312),(1484,123314344747336099095494722),(1486,65289927187904619238072468),(1487,572019281995767867),(1488,572010484828979259),(1489,1053962173263822902),(1490,1008892082800304153),(1491,166075907614470545595699802427335911915538),(1492,572010484829003835),(1493,2271892346101135253292025345753104),(1494,119688341966159519812812806),(1495,563006585048506409),(1496,139104396026052),(1497,4989943235028163125455763103997960),(1498,4685981960310971211824),(1499,53332421550100),(1500,1134975278569955337),(1501,572024230469492830),(1502,4169450602749327966249),(1503,12349489173),(1504,1053962173263708200),(1505,572024229194113083),(1506,100616656592968),(1507,116558769324076),(1508,3984965149814021595204),(1510,8523825231),(1511,237708063957665923211175526406),(1512,69827175915551),(1513,136127071398036826470888273034426607255556),(1514,62129655578703),(1515,1157564200911765568),(1516,35738087710761),(1517,35738087579673),(1518,5704802324),(1519,572024230267805751),(1520,2515256504055474295104290190131206),(1521,20605184107796781495969785073182982164),(1522,46734747738132),(1523,172882219708903691350248405622660054253574),(1524,549471592951078938),(1525,62126769381408),(1526,5963285945831363328468749115473928),(1527,69822948237350),(1528,6510207008),(1529,12214222855),(1530,220690126978818056),(1531,9224480020230516654214),(1532,508942496181854240),(1533,14905536726140376105006),(1534,4612154448320548675625),(1535,2072620),(1536,6174711875),(1537,1053968221517553861),(1538,563017031214661709),(1539,563017031214604365),(1540,468400752277348360),(1541,4161200135),(1543,2072640),(1544,2147688455),(1545,468430990793293859),(1546,100063745957947),(1547,3837251552646923583513),(1548,16979787800),(1549,571992890763747369),(1550,9445872513900143747292),(1551,5192928283521803164900276073914438),(1552,999917328065290387),(1553,37480611550194927575646228),(1554,62126769553449),(1555,1062975412315529298),(1556,16980066362),(1557,139100703686714),(1558,7951019038277249810684646955024390),(1559,53330676416537),(1560,864785694038827049),(1561,71335072429967475556556808),(1562,9224480049370796318889),(1563,16980279380),(1564,1135035763589218428),(1565,16912449600),(1566,35738288906265),(1567,16912449580),(1568,572024229194113079),(1569,123314971882583162079371284),(1570,1466426),(1571,12886319168),(1572,584339738766673457918419124240),(1573,594245072691046850945888796688),(1574,436879402505281544),(1575,572025878461554743),(1576,15033172012),(1577,131951932342316),(1578,16107044908),(1579,139102448681018),(1580,69827377766485),(1581,35737349333009),(1582,35736879570961),(1583,3837386668332997222408),(1584,628911625031406149845175746576),(1585,262469585527588075253608267780),(1586,11145076283906238189301179624172574352832548962310),(1587,69823350825001),(1588,172881056492390895521514969151974049710086),(1589,105563652882476),(1590,436884901003075609),(1591,486447590608248900),(1592,12482723884),(1593,468418347013816388),(1594,277332120513269112250800029745),(1595,77078097811945552831226054),(1596,3800484190580187258921),(1597,5922721126019228111402469926436868),(1598,499956736397221924),(1599,391847256132993049),(1600,549493036313698323),(1601,14499438109751106387972),(1602,1764762774112797123438590556241924),(1603,8032096675049588280127517135863814),(1604,9408965510005838848215),(1605,9076761955202013356184),(1606,1107986124788408470),(1607,69826370846771),(1608,137997233012798),(1609,34156213156223988472872969),(1610,436884902143959057),(1611,212947450041573385342862540804),(1612,5192928283521803552253829862252694),(1613,53330676531231),(1614,53330676473887),(1615,1135009372893569078),(1616,1062975417013649542),(1617,102262165545018),(1618,990910679572963476),(1620,108313909018758),(1621,972894629849628806),(1622,1026939476592181396),(1623,572019281995980887),(1624,572019279445549097),(1625,1876053),(1626,837726161378795578),(1627,436884902143983641),(1628,139100703637548),(1629,508960090381090833),(1630,990910679573217433),(1631,4169459613798752452653),(1632,4169459609948582707241),(1633,4058752127208774099017),(1634,77380624486822979907141840),(1635,1026922976534880314),(1636,4058752127208035762198),(1637,67103352950386161659338793),(1638,14832099453),(1639,990910679707459780),(1640,101166412513329),(1641,572008833883758630),(1642,51682885673030),(1643,193141617416327572405648146436),(1644,1053962173935091798),(1645,508960090515644448),(1646,1148550411634393254),(1647,31433842382079912317231127),(1648,1967628966458137380985054450286598),(1649,14832083066),(1650,102265117949996),(1651,8389533803),(1652,20771479569277307081933198623699615750),(1653,990909030103941189),(1654,21103644591356310488466182758950109190),(1655,2150175607069896720337866078683142),(1656,463918595878494230),(1657,563009334029361220),(1658,9076626847213796245527),(1659,2150185509078721673959301611405318),(1660,53330676359185),(1661,102816552026166),(1662,17614238560734473457059873699916021766),(1663,119688268377364150849486914),(1664,9261373532570748764310),(1665,8389402715),(1666,17614096561584326929975633642000613382),(1667,170158797617887948390144828080598986915846),(1668,118780098020886115820675078),(1669,3800421139085892444185),(1670,47833453846550),(1671,1582191373794627758048966672064521),(1672,563003286044188704),(1673,3800421132487614578713),(1675,14462814860124271362078),(1676,9224371956933029716122),(1677,11745296521),(1678,8412553061708635938874),(1679,8389484589),(1680,8855491117553848434800),(1681,3837386689776091447334),(1682,53332622319625),(1683,9445881521099398504607),(1684,9408668240540568248489),(1685,508966138500227081),(1686,1108018015256764582),(1687,1126035161202704531),(1688,128658230165717),(1689,105563652882490),(1691,968391031162069145),(1692,3984965149813551734804),(1693,8389484645),(1694,1148555909394112725),(1695,127007955804329),(1696,4685968441264476553278),(1697,9076883580983415718054),(1698,9445881518899301408958),(1699,3578997148809330630676),(1700,6346364570626215518232),(1701,12282175636),(1702,77380661420849022000152751),(1703,9408965512754818982063),(1704,8117540287063797284998),(1705,7822284272946888998961),(1706,14315177848892199338000),(1707,77077839386373590229467290),(1708,16980033590),(1709,1466422),(1710,69827377897573),(1711,572025879736934462),(1712,1062957274400325656),(1713,572024229798092847),(1714,74357461130824696754151574),(1715,14124629646585805067005501169647878150),(1716,12349317267),(1717,105565129949248),(1718,12886368320),(1719,1107986675685277831),(1720,75566165760667020611002522),(1721,69827377872990),(1722,117110270664857),(1723,9076626847213796245663),(1724,101166412513432),(1725,572010484829044798),(1726,140204578537530),(1727,9297843630118741057560),(1728,15368970365),(1729,119688268377361402070417474),(1730,436899746289295377),(1731,8744815141316914987162),(1732,828762948092846232),(1733,1108016365720379555),(1734,9372085523308365422646),(1735,508967238280421393),(1736,4058752127208035786774),(1737,486445391383437348),(1738,1144042962843959422),(1739,101166412398631),(1740,128657693253756),(1741,3800421132487614603289),(1742,8389492819),(1743,16175161573),(1744,9372031482863361294462),(1745,702597280158924841),(1746,4169428067156857503780),(1747,17047232638),(1748,9298244510966569345148),(1749,9298244510967307911292),(1750,328785314934104086),(1751,139098690936955),(1752,68726725288013),(1753,68726255525965),(1754,9371972910221762240575),(1755,13540261456164526620678),(1756,69827176415279),(1757,1130529965207117974),(1758,1153054011731583152),(1759,116004651442196),(1760,3837377677625947004933),(1761,88515048620080),(1762,30239120105491),(1763,15905841277),(1764,144294678971646624732516993322805295824902),(1765,17614096554156082120668578286408024070),(1766,3837386664484639416328),(1767,1108012514208538793),(1768,3837341646082565283910),(1769,1148553160681996466),(1770,77380661420837475383206071),(1771,123155571187808),(1772,9408947492308324499622),(1773,1040432681274646680),(1774,4169459609948582846505),(1775,5172633493308538213648956292317342),(1776,1153061699789250623),(1777,828762948092846216),(1778,631423775762676315617599103120),(1779,1108012515215204515),(1780,9408970009756571443397),(1781,140203907670230),(1782,1153054011731837073),(1783,1053967671761666148),(1784,1139528917520195737),(1785,9445881518900173824215),(1786,941309501624582152),(1787,140204578537635),(1788,75566940483363176556175494),(1789,628947897418140034792131207331),(1790,1134992876527951957),(1791,139650527117356),(1792,9298023774103567769664),(1793,9335137994716143583429),(1794,436900847075991583),(1795,10256772556582583205911),(1796,67705638748068312179384361),(1797,31435650401693764931584017),(1799,7896044218848809590849),(1800,14361993223),(1802,572010484829167686),(1803,69825498456095),(1804,1026939476726423700),(1805,83019436843093),(1806,69519581064493041326030949),(1807,572025878662881335),(1810,423386199232077855),(1813,18611443550925319925588086957944619054),(1814,6308945927),(1815,85768819892295),(1816,126454306889799),(1817,237708063293524588112805699590),(1818,12550733864),(1819,109412279853205),(1820,1947304460244021052212809321086982),(1821,139101039239209),(1822,11274764328),(1824,1338772745269375909803418336673796),(1825,16912965756),(1826,9298122853297181958209),(1827,1139528361992527937),(1829,237708063994631475549702389766),(1830,117658280968236),(1831,14362001452),(1832,47833453600787),(1833,14462814868921438257198),(1835,1134975282731212871),(1836,9335016373880395407425),(1838,954819752160321558),(1841,55617339782617703566205001),(1842,963870936913879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6260c481b910dd 0x6e62df83c51a45 0xd0c2de861f02c5 0x187e1a18b6882c7) (w 0x228408e8b7511bd 0x1c020c4c189122a 0x2e623f6c4330862 0x1841a78c2d0d7e)) (q (w 0x1cd43b480ed00d2 0x3502030c7410e76 0x1d640608251004a 0x3b43b287690ebe) (w 0x1d62034c7ed014e 0x381c37e876904a2 0x1fb403484830d1a 0xe1413d88b680d3))) (q (q (w 0x1823a0c1831b0a 0xabc2408483004a 0x1a416c8695055a 0x302c600834f0e82) (w 0x266a030c3430fda 0xe0443680610a9a 0x29f454340618632 0x4241978061055f)) (q (w 0xb62030c49d0686 0x38543808a7f0b2a 0xd3e1a185270792 0x60c1c280950aad) (w 0x9445f38afe8793 0x38543808183078a 0x149c221834f1376 0xd3e1a187ed1816)))) (q (q (q (w 0xb6a221c52b1c09 0x334a034c2d900d2 0xd3e1a18527069e 0xd3e1a7839915a9) (w 0xd3c22183c900d1 0x383a034c3431816 0xcb418c832f00c2 0x16bc57640619b1a)) (q (w 0x30dc0308c0e869f 0x1804222894080c3 0xe8c3f943c98b86 0xaac2a680688a57) (w 0x221c18b8903128a 0x316447383430702 0x18408e8e010212 0x18470f898880d3))) (q (q (w 0x1a4488811d11b6 0x1a61e08cce80c3 0x170e03084bb1c8d 0xcc4f680f51951) (w 0xbe406b8133025a 0x3d60b285468067 0xe82099c00f12ad 0x293c34e82bb12e2)) (q (w 0x140c01980f50266 0x35c2348497092a 0xc642e18e5901eb 0x14aa0b2c0610312) (w 0x135c0998a4f0576 0xcc210814b0a36 0x12ec2348497092a 0x2534452403381ae))))) (q (q (q (q (w 0x239c35b886b062e 0x724668867c8267 0x4cc70f8e448297 0x62408e81650066) (w 0x171c544413380c2 0x10865d0891282cb 0x3d4210451b8976 0xc64475834d0a36)) (q (w 0x184099811d119e 0x192447540f58312 0xbe406b8833069a 0x3d448e80331226) (w 0x4740308133119e 0xcbc43f40338312 0xaf406482ce80c3 0x4ce019806081eb))) (q (q (w 0x108615e82bb1049 0x2441248bd11675 0x42437e8a930702 0x1adc1a1882b12ce) (w 0x161c4cc451b933e 0x47428d88de8a57 0xce0198133122a 0xe1a099c421059d)) (q (w 0x11c4ef442184f6 0x170e0198ad68a37 0x327468f8dc919f9 0x33f43afc26b0e83) (w 0x241418a88cb0c1e 0x1b9c35e86b90d76 0x25ec4a3883d0dc6 0x26d408e88e91342)))) (q (q (q (w 0x1d96019891f0b86 0x2414465875f0cf9 0x251c41e83170656 0x13cc275888912f6) (w 0x26d408e88e90eca 0xcc4d0891f0b86 0x32746e58cfc8067 0x170e2098a10823b)) (q (w 0x36fa3afc6af151d 0x4e23b2c6a509ce 0x2ec23f9c45d08be 0x372240ecc1d1c06) (w 0x1d2c3e348339a3e 0x25161278598914b 0x255e1968d4906fd 0xcf44cdc3191091))) (q (q (w 0x1eda4abc9571423 0xcc60c47b78bae 0x2a3e13a85ca94d3 0xc640c08acd10d9) (w 0x21d2534ca69065e 0x2f8c57e4ac78092 0x29a65348060959b 0x2bb64fa8c5910c5)) (q (w 0x2bf64458315111d 0x2bfe02485d30411 0x2dc642283151091 0x2082066c0cd1041) (w 0xb945bacab901fe 0x240c18b8dfc972b 0x29a4576833d18b2 0x9743194a698066)))))) (q (q (q (q (q (w 0x3c212ec841156a 0xde453440f1805a 0xcac43546338de6 0xc647214a69915a) (w 0x239c17788a895db 0x2f2e61489029737 0x21fa5f1cc1910c5 0x2f9e19e88fb062e)) (q (w 0x2dbe5f78b6f0df9 0x1d52606c32b10fd 0x2e941c04c1982fa 0x32a61358832994f) (w 0x13d4276837f17b6 0x21fc18b88fb163a 0x2304499882b12ce 0xcc42d8be7181a))) (q (q (w 0x334631983790de6 0x216c1978be7194d 0xde4668899f0066 0x2532319c6330de6) (w 0xc645154be799f6 0x28ac65c89029457 0x2b8e3578ae29973 0x104422485731449)) (q (w 0x32bc338866d0b2e 0x16de1e2863f0b6e 0x3582657c4ed0dc5 0x2d1454183a7075a) (w 0x1b8432284f50bde 0xf1437e8d630dc6 0x21343fa8e630b76 0x334642888590d6e)))) (q (q (q (w 0x1ac415b86f304b9 0xdda12ec37919a2 0xc744e283191a36 0xadc0f58d7705c6) (w 0x116c1c949c58d5e 0xe6c1cf859699a3 0x220419588c299a7 0x1824541859e99f7)) (q (w 0x16c41e2852d0a62 0x2204438887d075a 0x263c5258e4c8b3f 0x346e2d789549a2b) (w 0x21d4525832b116d 0x2ccc51c4d2392aa 0x21f251cc2cf0176 0x35064ca8d35865e))) (q (q (w 0xb3c611c0bb1845 0x152437e864508b6 0x1bd42cb4d498c66 0xf146a4868b0deb) (w 0x16ec15b8d411cc6 0x290c06483a49a93 0x3ec5ce8ad1063a 0x2b4615b84bd0d62)) (q (w 0x2e745688a431c6d 0xadc25e86b101f6 0x1a2c37a82a495a3 0x1bd613e8cbe854b) (w 0x29a265fc16714d1 0x12f469f4a699496 0x3f409e80b89a7f 0x4f618b886881fb))))) (q (q (q (q (w 0x20c44d24d61862a 0x55471c48318b5a 0x222a6c6cc670702 0x37264338dbf8656) (w 0x81a6e5ccb111cd 0x2b9a6fec02b005e 0x74c573c0430092 0x16e41418da50412)) (q (w 0x14ce3ef85329b4b 0x2202700c049040d 0xe7c2be4e03862e 0x6a40ee4e058732) (w 0x198c1bf4e0d85fe 0x384e0a88b3a9c1f 0x2fb2066c0cd110d 0x5dc1f54bed9812))) (q (q (w 0x38560aa8b3a87d7 0xba270fc3151189 0xcbc4424e2189fe 0x26ae00a89aa9c47) (w 0x19fa60cc1771831 0x2b24167467f8bde 0x389e1558af49593 0x3152714c32b1109)) (q (w 0x20c62c788a71062 0x59c37085fd19f5 0x256a418c6b71062 0x1ac45564aef95de) (w 0x7245778995155b 0x218c15b82f116b6 0x20c641889a71362 0x24dc4b5816311c1)))) (q (q (q (w 0x2392577c8a3105e 0x20d44b9893f02c6 0x58e5778d5d114e 0x58c4548dcb1361) (w 0x5f45b341639062 0x180c1a2834709da 0x309458e8beb0be6 0x1adc6ae88a30dc2)) (q (w 0x18242768c689063 0x1b8458e8c5d1a76 0x182436f4aef8d6e 0x358c5774b6789ea) (w 0x20d44b9893f134a 0x20c635b8831114e 0x72c22e84c90901 0x2eec1a38da50af6))) (q (q (w 0x3692577c4111726 0x72c39c8c1901ba 0x2bbc36087b90f7a 0x19b40e981cf0822) (w 0x37045ad8bb50ce2 0x269c4d882830c7e 0x22a441c894312ee 0x163c2d686330a92)) (q (w 0xe1a06ec1631062 0x358c33883471272 0xa0c6fe8bcd1726 0x1adc31985490b72) (w 0x2e7c44741638c7e 0x58c0b3888b062a 0x240460d88c682c7 0x229c44283170656))))))) (q (q (q (q (q (q (w 0x390c481416382c6 0x58c4d88b9f0397 0x31746838b1c82c7 0x334c603866d0be6) (w 0x2f345c98345068e 0x1adc2dc82831bfa 0xcf457e45ad8c7e 0x1adc2d68b9302ce)) (q (w 0x33b45b486128b5b 0x317458e841709da 0x314a418c6b70dc2 0x1b844188aef8bf6) (w 0x20d44b9893f110a 0x15dc35b85ad114e 0x31746b38be08b5b 0x358c1a38ae71812))) (q (q (w 0x19c42088b931776 0x18fc2dc82830cda 0x74c60c83869063 0x1afc36085990f7a) (w 0x19b420888310d16 0x16e4141863f0ce2 0x20e44a189771362 0x3740b185ad1152)) (q (w 0x23f206ec6330a92 0xcf444088c30636 0x1adc370837f0bfa 0x38ca0b1c28302ce) (w 0x140e345ad8056 0x7843c2877f0f7a 0x16b410382091812 0xe1c58e8ce709da)))) (q (q (q (w 0x1adc60381670506 0x15241a383450686 0x173c5e6837f0aee 0x374319828302c6) (w 0x59c6df41638d6e 0x58e0b185b990ce 0x17c418c3151715 0x31740ba84e709da)) (q (w 0x11dc5f58b1d19ce 0x1adc60381670212 0xa0c1bf8347068a 0x13c08b416382c6) (w 0x58e0b185b8809f 0x16e648083171109 0x363437f4ae7867a 0x1adc319854915fb))) (q (q (w 0x229c5738973106a 0x20d45778cec96b7 0x1bf2577c93f12e6 0x13d42768aef0f6e) (w 0x317458e8c670342 0x229c49f8b5b110a 0x58e06e86b702c6 0x22c37c8c931721)) (q (w 0x26541038a85164a 0xe1c06d80fb0392 0xbc435782e505c6 0xd1c48188e70572) (w 0xcd419e8343068a 0x173c14189ad1072 0xa0c06e886306fe 0x1ede0b188a91362))))) (q (q (q (q (w 0x2eb43c38bb917d9 0xa0c4bb883918ba 0xdfc1a183450b9e 0x22a44d882830f6e) (w 0x19c206ec0dd02c6 0x18fc2da83871272 0x2b320b1c6330a92 0x1ede35f86c10d1a)) (q (w 0x259439286af1c3d 0x2cec0428b7105e6 0x18cc2a48163070e 0xafc0b386b7179a) (w 0x58c143883082c7 0x339c35b8c0702ce 0x59c58e84ed18e2 0x3844106880882c7))) (q (q (w 0xd1c65f81630fea 0xcd419e8343068a 0x383c370416381ba 0x2b3618a88688e4b) (w 0x1c9635b87250df9 0x33a462d416382c6 0x339c40088b31716 0xd1458e84ed062a)) (q (w 0x301c0b38bcd068e 0x5f46764aef8d6e 0x2bbc0b14b5b870e 0x1c9419e816718e2) (w 0x272a392cae702c7 0xe0429882491066 0x1adc58986fd06fe 0x20ce58e84ed09ea)))) (q (q (q (w 0x20cc1bf82491245 0x1adc37e86330a92 0x3740fc87251067 0x58c49f8973106a) (w 0x9f42db895a82c7 0x25dc4a188391456 0x2b8c4d6820d132a 0x240c47382bf05e6)) (q (w 0xcf41a18345068e 0x30fa106c863066a 0x8342dbc37f04fa 0x37606e81631362) (w 0x4da106c33d0395 0x8342db472584fa 0xb6a0b1c1631362 0x40404145b79906))) (q (q (w 0xc640b14101806a 0x19c4208844c9247 0x173c5b249cb8cda 0x2b9e2e782069457) (w 0xac01787fd0506 0x2d9619e8c2895df 0x36aa0d8c25b0361 0x18a46d4425b8c42)) (q (w 0x2ed63578de69723 0x12d25dcc6a71bb1 0x1aac53044b58d4e 0x30fe3548df294c3) (w 0x144a55ec7191579 0xb0408f45138a12 0x25f6355897c823f 0x3f234ec69d1b9d)))))) (q (q (q (q (q (w 0x1aa428e40fd8586 0x7be35781ee8a3b 0x2642629c2f31bc9 0x7e402f45b38b66) (w 0x86e362821a80bf 0x30d2029cd6f00a5 0x1abc6fd49918d5e 0x2b461788ad0986b)) (q (w 0x1eda49cc42d1271 0x1aac62947b78d6e 0x86e2fa821a98a7 0x2ac2029c2bf00a5) (w 0x171c14c45f58d5e 0x248e32f89228533 0xe041bf80911c29 0x21b436186ff1563))) (q (q (w 0x732634c7ed0ff2 0x2fba0e6c64303a2 0x190e15586c31c1a 0x5445e8868f05b5) (w 0x32fe49c86729927 0x58a683c09b00a5 0x5c5fb4d5d8cbe 0x323e6478af49acf)) (q (w 0x359253bc2ef14ed 0x2b8a6b2c2ef0d5e 0x26dc5ff4d8d85de 0x23b43618c149b4b) (w 0x248c5b28da49b53 0xc5c42449239aba 0x18cc2a48afd067a 0x1adc42088530fea)))) (q (q (q (w 0x36ae18b88409abb 0x370619e8dbf9092 0x218c6ae884304ba 0xc5418b8e1c84bb) (w 0xc4017859a9abb 0xc5c6ae88869b97 0x380c2de81f90b1e 0x21b45fe8ce49abb)) (q (w 0x372c57e833d1206 0x2bf25fecbcd0ada 0x20bc47e8dcf867a 0x2f346ae8bfd1bb3) (w 0x2ff62de86330a92 0x72a6aec3171205 0x2ff46f2c6c30d6e 0x2b0c51c887c97fb))) (q (q (w 0x2da437083350bde 0xc5418b8869110e 0x27cc4364a39856e 0x20026f3c2b7067a) (w 0x2bf4634832b16d2 0x15245e68a391bce 0x2ff46f28c670c66 0x16ec1e282a49473)) (q (w 0x22a4568899512b6 0x3342152c6f30d6e 0xc5c2cfc87d0b3e 0x2b447088d230b76) (w 0x18cc6b18bcd1c6a 0xa946c083790de6 0x97451c83790c66 0x223c19e883297fb))))) (q (q (q (q (w 0x248c44c87fd1126 0xcf4663859698d3 0x33441e28ab10df2 0x348c708859f1a2a) (w 0x18cc2a48bcd1ac6 0x331e2dd8d1a8b3f 0x1bcc6348ad10b3e 0x28e41bc8633054a)) (q (w 0x97423b8bfd127a 0xa944f98886854b 0x2b3212ec2b704ba 0xa9670183171496) (w 0x2f3445788011b9d 0x1fe46e7886c8b3f 0x167c19586b7179a 0x37622cfc6b71496))) (q (q (w 0x1524152859f12d6 0xa966c086b70c66 0x9d45b48ac10405 0x4da51cc1bf0b3f) (w 0x221c72189031836 0x220a152c2a5026f 0x30d2560c2b713e6 0x219c3f881eb1a0e)) (q (w 0x2b3635780d30192 0x7ac109805100a5 0xc7471a86af1a7e 0xde43798acd0d5e) (w 0x84e5668ab480a7 0x2ad218ec3790de6 0x105c5d34ab581b2 0x2ff6068881a959b)))) (q (q (q (w 0x1a8c6564c35859e 0x13245124c69949e 0x34564ed88609a0f 0xb142f6826303e9) (w 0x10428d42c5844a 0x1b6460184928a37 0x307268dc69f0dae 0x2c1c16f4d238e46)) (q (w 0x128a583c0e7191e 0x6269fc4c908c2 0xc5c435401981a2 0x37660e485aa9b9f) (w 0x32b2686cd0d15e9 0x39c6864de588da 0x379e36c8c029a1b 0x1612412c0d11049))) (q (q (w 0x2bc416745858c46 0x1d4c3e0845095e3 0x37ee1778ab49be7 0x1a925d9cbb30229) (w 0x17ec3df4e038dae 0x105c3dd4e0d8c1e 0x68458e8d1f1c1f 0x38762758e0c9c2b)) (q (w 0x31d270fc4b91439 0x68458e84170992 0x12dc50b84e498eb 0x38d60248a8e9c67) (w 0x1bd271bc27d114d 0x35542aa4e3f8c7e 0x13d43094d558802 0x9741788d7e9c8f)))))))) (q (q (q (q (q (q (q (w 0xadc1788ac29aff 0x23e418b887c9587 0x393652589889c93 0x39564248ac311f1) (w 0x292c4d68d8d1151 0xcd415b8d7f054a 0x292c4734d7f8686 0x35fe1a18e4d1afe)) (q (w 0x223a5b8c33d16e1 0xa946b088ff1b1a 0xcd45b882f104ba 0x2dc615b8343067a) (w 0x2dc447b83151179 0x21aa5b8cd7f067a 0x2dc44a688ad0636 0x268a5b8c3431afe))) (q (q (w 0xbc412e82a500a6 0x23f406e88e110ba 0xd0c19e8b711306 0xcc319885680a7) (w 0x14c06ec6f306f2 0x23c2508ca1100a7 0x23f417882b71592 0xcd450883191caa)) (q (w 0x14c5a38053067a 0x14e19e805318ae 0x20ca508c00f1035 0x20ce35b892315fa) (w 0x1fd402980dd0a92 0x2b264318853109a 0x1e5e14487970309 0x974178831d1581)))) (q (q (q (w 0x97616882f1054a 0x2b22152c2491561 0xbbc4e2425d84ba 0x16c41198308863b) (w 0xc7442f8851138b 0x21141bf8c1b1086 0xde418c832d1092 0x217449188610de6)) (q (w 0x2a1a18ec25d00a6 0xcbc19688691836 0x84e17882129593 0x84c4418d4910e9) (w 0xbc4197886715a2 0x2b2436d86f306f2 0xc7412e805301ba 0x234441988e68427))) (q (q (w 0x9763f68549100a 0x319c1c08c931c71 0x152418ecc0b0fda 0x2da4456425d84ba) (w 0x97418e886b0662 0x239a12ec0dd0a92 0xc761098d5914d2 0x2c4c37e82a506fd)) (q (w 0xa9635b8c0b0fda 0x1bf45e882490f2d 0x152415247978122 0x29a62e3895a854b) (w 0x1fb41c08c931c95 0x3742a48ac99816 0x2cea568c31d00a6 0x1e5c649868f161e))))) (q (q (q (q (w 0x1fb41bf83810122 0x152456889231816 0x14c109825d01ba 0x2b24461425d863a) (w 0x220415289a70662 0x1524109825d11c2 0x260a029c05301ba 0x364a109c9891496)) (q (w 0x84a12ec22d045e 0x14c43d8bc700a6 0x14e029887b065e 0x15244318dc11065) (w 0x214c42687f501ba 0x14c4918d1481bb 0x13fc69140dd81ba 0x24f402942138d9a))) (q (q (w 0xc7640887bc854b 0x2f743db8be10dfd 0x86454047978fda 0x8666848c290562) (w 0xf9c1f884f91801 0x30643d387970432 0x2ffc13587ed0db6 0xe0404881770a92)) (q (w 0xc645b2837f0c66 0x86419787f88433 0xf9e57f895a8433 0x25da1f8c3171701) (w 0xfc227ccbcd0d6e 0x1ede68f838704f6 0x13d43db817d07e1 0xd1c58e8d1f09da)))) (q (q (q (w 0x8647218d61068a 0x9242eb83f08f6f 0x68437e84ed09ea 0xdfc04886b7163a) (w 0x390c3db838102ee 0xcf463847b78432 0x32a45ad47ed8f6e 0x13d43f683471a3e)) (q (w 0x23b44818b1d09da 0x86427c833d1012 0x20443cd47ed8f6e 0x3122144c9c90512) (w 0x175c02f82891496 0x13b427a85ef0492 0x2c740d086fd09ce 0x248c23b81090d6e))) (q (q (w 0x2443db821909f2 0xe040bb817506fe 0x2ddc18042898fda 0x2fc39c876d0562) (w 0x1e5c1f58c19017a 0x1b0c37e86ff0492 0x152441c89031286 0x1edc10c84f90c66)) (q (w 0xe040bb837f0122 0x21f210cc2890fda 0x21fc442888314ca 0x1aec65742899112) (w 0x1e5e27a87d48c67 0x1cf23cdc71d14d9 0x2ca460086b9082a 0x1ede31986e30dce)))))) (q (q (q (q (q (w 0x18cc53d81af13ad 0x13d430486e6835f 0x18cc69d8a250fab 0xd6c3db87a08fdb) (w 0x204612383868f6f 0x2d5436a879b125d 0x14d46308ca91896 0x86427884f50f26)) (q (w 0x9ec3a187df04fa 0x1b9c20a8ca88f27 0x347c3c98b291802 0xcd41a08c110c66) (w 0x2a7c18e879e8f27 0x1e6c43f431d86b6 0xc5c7248889110a 0xc5c444479b85fa))) (q (q (w 0x20ce278879a8f3f 0x20ca491c6d50f3d 0xc740ad815f150a 0x18cc17e833509ea) (w 0x1da419c9231a3e 0xee40ef864b07b6 0x6bc3c487eb0f52 0x2df41fa87b90036)) (q (w 0x56c1cc81170226 0x8bc18e8b2900ce 0x1a2c307860b0466 0x347c41986e30dce) (w 0x9d43c982fd0c66 0x358410c827d04f6 0x1b9a033c811070e 0xe6c3de40778c1e)))) (q (q (q (w 0x39c29a8b250fae 0x6be10c834116aa 0x1c320efc5eb044d 0x8402c431d962e) (w 0x1da010c239046e 0x209c512405989ea 0x1641f84237925e 0x5dc19f86331a3e)) (q (w 0x821dcc06702fa 0x347c02c87bf0ea2 0x181454f824d0c66 0xc5c3cd88710ff2) (w 0xbf419a82190772 0xdec0c0817d02ee 0x2ccc24243b980ce 0x182c085888107b7))) (q (q (w 0x14d40108a850bde 0x1ef43df87d70ea2 0x2a7c126831710e2 0x18cc68f8059035e) (w 0xee424e845b1c22 0x5f40bb82fd0432 0x248c033837b0302 0x1aac5fb40678432)) (q (w 0x19e0338d60835f 0x19ba126c4df1451 0x20c41dcc27d0c0a 0x10b4536871d12e6) (w 0x1b403580650866 0x1b541f783ed07ca 0x10bc2188cd512c6 0x2fc21f8c21912f6))))) (q (q (q (q (w 0xcd41f889670302 0x316c512406780ce 0x339c2f5cce907e3 0xd04337c7970c66) (w 0x23cc47688cd067e 0x19c40489010ea3 0x201433788e48f27 0xcec19b88d711a2)) (q (w 0x29b438e87930672 0x342c478479b866a 0x1c7438786a711fe 0x23e43c98b550a3e) (w 0x1e6c0338335119a 0x347c65483f08f27 0x21ac27a87b507e3 0x18cc3718c1511ae))) (q (q (w 0x1af419c833b066e 0x1e4e3cd8e110f26 0x2ca404a86b91a09 0x155c61786330dc6) (w 0xcfc1a0818109e2 0x23cc47688cd11f6 0x2563c980671012 0x1e6e19b877b11bd)) (q (w 0x25b204ac793012a 0x1c74387870d0a82 0x23cc404866e8f27 0x36c64c47b591da) (w 0x147c2a08a850106 0x2402408c6ab0e1e 0x2a7c04287930f6a 0xcd410c8b4f05a2)))) (q (q (q (w 0x202404a86ab056e 0x28c23dac06711e6 0xbbc55c8a7701fe 0x1aac15b8beb111e) (w 0x23e4536871d1202 0x54c0ad815f150a 0x20c604a8067066a 0x194c66a8cb511fd)) (q (w 0x1c3c38688f90a3e 0x3392419c71d14da 0x21b4336896d8c0a 0x1aac41989011946) (w 0x20c43da8253048e 0x1ed604a833500ce 0x1ede27882190f6d 0x91c3db815f1a21))) (q (q (w 0x1ede47d8181185e 0xb4403388f30f6a 0x1c744fb47b5812a 0x33544b1483188aa) (w 0x130c4944833885e 0x20c41c381751253 0x1b8c37084e70bde 0x42438e879314da)) (q (w 0xadc10c8b4f08ee 0x229a418c6bd0d56 0x32a462a49f792ea 0x29963198a29927e) (w 0x1d1407883dd009d 0xe6c00280090732 0x2fac33386690ea6 0xb4453282870cde))))))) (q (q (q (q (q (q (w 0xcac5c54005893a 0x25cc43b83b9009f 0x14216806507de 0x1b8c37084f51822) (w 0x14fc38a86390c66 0x1641886bd0d56 0xee631989731451 0x17cc027c04f1701)) (q (w 0x13d41dc828704fa 0x384431986e30dc2 0xe1c41886bd000a 0x1b847068c54800b) (w 0x20d449f87430c66 0x181402743b992e6 0x18cc3708ce70f2e 0x5f441886bd0772))) (q (q (w 0xfc46284005800a 0x13d44b389331056 0x1af431986e309e2 0xce419d8005009f) (w 0x1619a80950f6a 0xfc404ac32b1195 0x18cc371888909ea 0x1af44a3897b107a)) (q (w 0xce419d8219120a 0x86400283b9920a 0x14fc6dd400580ce 0x10ec28789f08be7) (w 0x159c32b843a8ccf 0x8745f446698e22 0x36f210ecd090272 0x130c2b5843b04aa)))) (q (q (q (w 0x19a212ac50f08a6 0x17ca3dac4530a1e 0x1c443da8653006a 0x1ed2418c71d0a7e) (w 0x23e45aa851f1016 0x23346be886d1062 0x20c4435480b8e3a 0x259e36886d31746)) (q (w 0x22b4514c28f0d09 0xfc42f785410e06 0x21ac31986e10f6a 0x2344402840b08a6) (w 0xcdc5d188d7100e 0x1c7440583390676 0x1b4c35a8067066a 0x2392405c0050da2))) (q (q (w 0x19c4058901066e 0x35f4418886c9017 0x17c0ba8aea94cb 0xbbc195888f115e) (w 0x147c54280db05ca 0x23e443688ef0f6a 0x11dc0848d7d14ca 0x8645a786d10d32)) (q (w 0x19a2564c71d0d42 0xfe4334c2e919c6 0x1ad434c82ef1572 0x115407f86d10da6) (w 0x195c32985f30202 0x2b4638e853f0e22 0x159c3ae81751b59 0x1b8c5c084e70bb2))))) (q (q (q (q (w 0x220c2de86e10c66 0x20c43fc887710ce 0x18e424e86b50816 0x1c4432985f301b6) (w 0x2b44334871d0a7e 0x17cc080808508aa 0x14fc38886570ca6 0x2d3c36886d30d6a)) (q (w 0x176638e86a10432 0x150438182910f95 0x19a626185608be7 0x130c4b4475d8e3a) (w 0x17cc3ae845305d2 0x1b8c37084e70bde 0x11dc08482ef1a52 0x2d3c36886d30d6a))) (q (q (w 0x17ce38e86a10432 0x1d764458a491145 0x1ed4381867f0dc1 0x1a8410c8b4f0d6a) (w 0x28a233fc4530e3a 0x19a438e85410e06 0xfc427385ef10d2 0x1b8443887f910ee)) (q (w 0x114c33f86330dc6 0x1ad423b81090816 0x1c743508219169e 0x16346f746698bb2) (w 0x317437087ed0bde 0xe8401487a3072e 0x19a45e08df7002a 0xce419d85d90be6)))) (q (q (q (w 0x1b4c35a80671592 0xcd410c8b4f0da2 0xfe2014c0050d42 0x37dc690466981fe) (w 0x315233fc6d10da6 0x19fc205863307e2 0x24fc4b983390676 0x202c0148901106a)) (q (w 0x23ea014c00500ce 0x19c3cd86b50222 0x23cc3db43f1800a 0xa41f882d100ce) (w 0xce419d804e87e3 0x1d42014c02907e2 0x13e01480671012 0x2aa445686310b0d))) (q (q (w 0xcdc54d8ba311c2 0x1b4436986b5009e 0x1b82027c029000a 0x1ad4014886d12da) (w 0x19ba1f8c067000a 0x2c9470884310736 0x37ba33fce4f150a 0x19fc07f86691942)) (q (w 0x36c37085ef0c0a 0x2d3c1778ab905ca 0x19ba334ca9b0432 0x19be57788991126) (w 0x19bc02f817517d5 0x11dc08486e309ce 0xfc419c833b0cd2 0x1a840338335009e)))))) (q (q (q (q (q (w 0x1b4436986b50d32 0x19c1dc8029000a 0x258c11b40058432 0x1aec35c85ea8053) (w 0x56c0af8a84809f 0x8de218883280cf 0x15121dcc6530e29 0x240a0b5c16b09be)) (q (w 0x23e21f8c6c90daa 0x2bb22f5c9950632 0x19a60028bcb000a 0x2e52337c3191201) (w 0x2dd233fc8a91736 0xadc3548a7705de 0x1aa45f5867e8ea3 0xb3a33fc8e7056e))) (q (q (w 0xbbc55c80cd819a 0x124604479b856e 0x1f345be89cb0e6a 0x22a400185cf09ce) (w 0xcac3e088c90f36 0xdec60c88870ea6 0x18e433f817502fa 0x29b429f8a5b0e2a)) (q (w 0xcd423b8109133e 0x239c4a189771072 0x19fe00289950d52 0xcac0cf85190005) (w 0xe1c13a88c90a33 0xde408487511152 0x239c4ca833508ee 0x19fc0c08549000a)))) (q (q (q (w 0xbf419c833b066e 0x296c344467f8cd2 0x1b4c3688c3908a6 0x23245c885191362) (w 0x4241c3826704ea 0x26c4369847706f2 0x267a28cc0051152 0x60400188870a1e)) (q (w 0x1d4428c87b782ea 0x30e419a84770212 0xcdc47386d30da2 0x2faa28cc00505fa) (w 0x14643cd88a90f6e 0x19fc36986d11872 0x4244ca88e70d52 0xbf4002833508ee))) (q (q (w 0x2b4a28cc669066e 0x80a33fc1b7039e 0x2fda3a8c5c5037e 0x29dc1778ab901fe) (w 0x8645a78ad90d52 0x546b3479b856e 0x228457588c08f6f 0x1bb4387851f0aa6)) (q (w 0x67c00184e7065a 0x11dc1bc8109065e 0x29bc35482fd000a 0x35643cd821915b2) (w 0x2e92001c335066e 0x2b645378003065e 0x120a001c3350432 0xc334419f88ba))))) (q (q (q (q (w 0xe28c8d350a32 0x72a28cc3371ab9 0x1bb64738669866e 0x143c494479b800a) (w 0x1c346a286511872 0x11dc3c98a5b032a 0x26c4355883b093a 0xb941838b9a8f27)) (q (w 0xb44002833501b6 0x395c4d64307856e 0x2c9428f87150ca6 0x6041c38307150a) (w 0xcd40848793133e 0x144d8879b0d56 0xbaa3c9c005110e 0x386c15b883b04aa))) (q (q (w 0x296c3da851f0e06 0x1aac41d849d08ee 0x1b443698c391362 0x1d543b6821c84ab) (w 0x148405e808d144a 0xc1c5428113022e 0x9544cf8181070e 0x25dc41c83350212)) (q (w 0x1ad43cd86ab1286 0x102c1f8833b0672 0x1b4400286d31872 0x87600288870f26) (w 0xa0c5f585cf19bd 0xb941758b9b0392 0x95615b82d101b6 0x332183c725070d)))) (q (q (q (w 0x22a45cd80cd9916 0xc121f8c2b705a2 0x1b1c26a8697035a 0x34243ef82b10a6a) (w 0x6b63aa874317c2 0x6b2205c17d13cd 0x357400282190672 0x221c4a189771072)) (q (w 0xc1a0d6c40b000a 0x2a1444381ad0302 0x1aac10e806704aa 0x116c00283350f36) (w 0x136c23a40678006 0x4e0f980130d4a 0x2a1a0d6c4090f6d 0xcbc43581f3866e))) (q (q (w 0x43c0858bb2843b 0xc1e38b888484ab 0xb9417582ef0025 0x195c70d8013856e) (w 0x1c3428f88850546 0xcd423b83070e1e 0x1aac10c8ad9093a 0x9f43a88880860f)) (q (w 0x6b45ff8867157a 0x4c17781c9096a 0x2a1406d82e505d6 0x1c3c408851f00ea) (w 0x127423b87191a8a 0x8645a786ab15b2 0xcb44344013856e 0x4c5d2838704fa))))))))) (q (q (q (q (q (q (q (q (w 0xcd410e832f060e 0x239a001c00300ce 0x18e43b74013866e 0x23ec19b88de80cf) (w 0xc162678304843b 0x2822183c62705d1 0x26d223ac08d04ea 0x86400284d595ae)) (q (w 0x18cc65440038006 0x14861bf800580b2 0x1b1e3cb863319d1 0x6b4392c50f16fd) (w 0x27d23a8c70b0ca2 0x34645b0476f8006 0x21b4328872511de 0x1e4e354853f0e16))) (q (q (w 0x9940b489d91631 0x1c74644879314da 0x5d40bb86c71202 0x1dbc47d838106fe) (w 0x23e4476880911e6 0x1e4e00183791206 0x1e3a3cdc9f5133d 0x11bc6b8478f845e)) (q (w 0x114c04f86848f6f 0x133c241409f8e4a 0x310c18081390fe6 0x5f460c87430eda) (w 0xdfc06f810b048a 0xb6c16c85f10702 0x1b1a3e5c2ab0006 0x1e3a3f6c37f17b6)))) (q (q (q (w 0x37c12581a907de 0x1f2c1bf86330dc2 0xb642f8830105fe 0xaac60a8c0b05b6) (w 0x1fb206fc6bd0006 0x914484424b8006 0x2d5416f842f0a6a 0x127470880e71a1a)) (q (w 0x1c144e78b2c8f1f 0x27c428087510da2 0xdb435587130876 0x35bc17787fe8fdb) (w 0xadc35587ed0fe7 0x1d4435a86e28fdb 0x10ec4f884e70a02 0x202e1b686ab0e26))) (q (q (w 0x12dc34f8a950ea1 0xd4008803913ba 0xe6355880b001e 0x28923f9c2b70fe5) (w 0x105435c86bd11e6 0x2b5437186e71802 0x384423b805f09ce 0x27c220ac633093a)) (q (w 0x29923a8c7510a02 0x202e536896701be 0x24bc46e87cb1c91 0x2e8a408c82712c6) (w 0x10ec0b487250f6e 0x194432b880706e2 0xde43c98c8901be 0x1c923c9c80b0a7e))))) (q (q (q (q (w 0xc06f8d7d152a 0x2e8c4e9809e8f6f 0x1b4438287b7100e 0x202c3c986b50da6) (w 0x26dc480409f8a7e 0x26dc4724793915e 0xc3c980df115a 0x27e38e809e8f6f)) (q (w 0x1dbc46f80df11f5 0x1edc04f88109017 0x27e18b880b0656 0x234446b80051159) (w 0x18cc0bb817d0f1e 0x1274708838106fe 0xc10c832b013e 0x14846b0409f8ede))) (q (q (w 0xe0406f817710da 0x21ac43887f910ee 0x240a04fc003013e 0x20e447389430f96) (w 0x27c443831712ee 0x1fb4532870e813f 0x23ec724871d0a7e 0x37e18b876f0d56)) (q (w 0x1ed43688ad11781 0x35143f9853f14da 0x412290c71d0d56 0x1c3c17285411ad2) (w 0x148444f85f305de 0x1c7415b86ab0212 0x1c244e7889e820b 0x4143f687130a7e)))) (q (q (q (w 0x41635587f30e3a 0xa8410a809d0d0d 0x17bc305852a8a43 0x1dbc35e86e10be7) (w 0x1dbc06f810518a2 0x17bc2c38b2281bf 0xc3c986bd0dc2 0x22e4400824a820b)) (q (w 0x1e4c0828c551166 0xcac18b800301be 0x23cc00288ae81bf 0x42c592410591da) (w 0x9ac6548b8d0736 0x5dc3198e111a3e 0x8de24e823702fa 0xbbc6458d690fb9))) (q (q (w 0x1b8c27a82371b92 0xdfc0bb81050d7a 0x37c24e8e110702 0xc5c35580030212) (w 0xc5b440df8656 0x2f6c2ec870e820b 0x1c7429f803917b2 0x41462888af18aa)) (q (w 0xc5c3b782b70d56 0xe60018c250656 0xcac01c8b69117d 0x9bc20a40398006) (w 0xe041bf817502ee 0xc5c06f803918ba 0x21d201cc0030212 0xac42428373075e)))))) (q (q (q (q (q (w 0xc0c05d86950566 0xbbc12182cf05fe 0x139c02f88671392 0x358443686bd0dc6) (w 0x5dc0be86c7000a 0xe041bf863302ea 0xe443887f910ee 0xadc00184770212)) (q (w 0x1d4428088d88073 0x14fc38e89f10e4a 0x1aac3cd883b0876 0x20ec694899516a2) (w 0x37e2e6895a80bf 0x17e02f89b71361 0x232402f849d0199 0x42400188870656))) (q (q (w 0xadc1688b9b0d56 0x2da404f80391152 0xe4443832b1192 0xb8a01cc003013e) (w 0x1f6c29a405f86ce 0x1b8c72386e0813f 0x18cc345856d0ae6 0x41628f8cd0819b)) (q (w 0xeb469c8a5f090d 0xaac43642378b8e 0xc57a824b8632 0x8dc43a4303865e) (w 0xba21b9c719046f 0x32109cabd0426 0x21d41be8309138a 0x7640eb8d091832)))) (q (q (q (w 0xdcc2cc80bd017e 0x22042d9856d0b5e 0x322423f86390426 0x21f414486a90a7e) (w 0x2b64001865f0606 0x21dc3fc88710a92 0xe438c832f10d6 0x3694442400d8432)) (q (w 0xcbc001800d017b 0x1d94378400d8072 0x143471040bf94a6 0x2b6411b80be8607) (w 0x1aac10c8719065e 0x1bc205fc65f056e 0x22042d885ef0606 0xa2429f847f0426))) (q (q (w 0x1c642a48ad910fa 0xbbc16742378cbe 0x41423f4289856e 0x22044e382131106) (w 0x41632f871914a6 0x1240828a8f17fd 0x8dc14488670ba6 0x21d43558219065e)) (q (w 0xe419780bf0176 0xcbc001800d017a 0x185c4d2400d8072 0xe205eca2f155e) (w 0xc0068ca7065e 0x11bc2a18e32801b 0x2fe1b785448073 0x256a082c0030701))))) (q (q (q (q (w 0x3532109c9a70b62 0x50211bc08306d2 0x2520a0c8b5062e 0x4140bb837f000a) (w 0x251c4bd883d0006 0xe00682191112 0x1610c800d09aa 0x31da006c8790b19)) (q (w 0x69c11040958972 0x13c20c82390476 0x347c30286e70dc2 0x30bc03f8794809f) (w 0x69e20787ba820b 0x8663dc86bb19fd 0x8ee4c4860b1305 0xc0e36a82b90d49))) (q (q (w 0x6721b9ce310951 0x1aac4f440a18142 0xdf605b8d56833b 0x16121d7c1eb19b9) (w 0x37e416744159806 0x2d5a21dcab9056e 0xb0c14d446f8972 0x1516280884e8537)) (q (w 0x21f22c2c0e71329 0x1e544fa437386e6 0x17660c0838704f6 0x14363c31710f5) (w 0x1b4c28080388ea3 0x5d4392884f079e 0x147423f838110f6 0x25fc0e486a90a7e)))) (q (q (q (w 0xaac19b8af505b2 0x4244c3875111ee 0xe6002898111b6 0xcfc60c878d009d) (w 0x2aa45628177136e 0xe4392cd530a3b 0x257c1bc88db0bb2 0x262445e892b1046)) (q (w 0x1b546ea4039800a 0x199c2a289f08ea3 0x11fc3a88333032a 0x34a4355853f16a2) (w 0xb3a2a2c2b705de 0x1514645887b030e 0x1aac00283790212 0x5022a2c2b705de))) (q (q (w 0xa6c171854303be 0x1b541b3870f0e1a 0x278a0a0c2b70d56 0x1b8430289870bde) (w 0x1cc0a088f70d7a 0xbbc3f98d2916a2 0x144c488bd056e 0x1a22039c0390d56)) (q (w 0xc7445a41418c46 0x48a18ec6ab0daa 0x23dc35e812397b6 0x9ec17280b7063a) (w 0x27d46178335048e 0x24ac411895f0212 0xc763558005117a 0xb94386837d11ed))))))) (q (q (q (q (q (q (w 0x1b8419a86b50d7a 0x15144c38605136e 0x1fcc645831d1302 0x22f408482b705de) (w 0x262403980390d56 0x1c944c34039800a 0xde42ec89810e3a 0x22f4495882312be)) (q (w 0x10643954073800a 0x1aec35e87bb153e 0x5dc68f86e10dce 0x1814562840b136e) (w 0x152438e89871aa6 0x208c4af86f306f2 0x1403988bd1256 0xa6c55c8802863b))) (q (q (w 0xa6e17786ab06ce 0x1b842f785870475 0x262414d88f70d7a 0x338472e423b800a) (w 0x1d5430784388537 0x1af45ed86e10dc6 0xb944c280db0536 0x9ac4fa83351b1a)) (q (w 0x347c4bf838704f6 0x60415b82ef0476 0x236c355831d1302 0x22f44c4803900e6) (w 0x144af88231256 0x1ce35483028073 0x11bc2b081610141 0x12e429f8469146e)))) (q (q (q (w 0x5b413280828143 0x1b44536870b13b2 0x287403980a110aa 0x11a451b86a912e2) (w 0x424039c4b90a7e 0x27c25240a186f2 0x21f443b80e70eb2 0x1a3435d8bf3013f)) (q (w 0x129211dc6e10d1e 0x39c35d8461086a 0x183c14dc87d1702 0x347c2a486f30476) (w 0x10841c0833f0682 0x33c40ee423b862e 0xb74061800708c6 0x282464187610f0e))) (q (q (w 0xd0400d873f0eaa 0x9ac1c08113022e 0x23cc073838704f6 0x8ec47c88ed1012) (w 0x373c4664007800a 0x27a003c0070477 0xa6c1f4860f1b3a 0xdfa04fc7f91a3e)) (q (w 0xc7619f829b84d6 0x14d4252437d813e 0x129221ac68d0d76 0x383421cc4610992) (w 0x1f6c21a86e30dc2 0x39c237c7590e86 0x23b440488f30a6b 0xdf418e831711f2))))) (q (q (q (q (w 0x5f411d85490de6 0x27fa003c00702ee 0x8ee35e82ab066e 0x2c3469f83c511c5) (w 0x1b8c370860f0f76 0x23741e688d51a3e 0x1af411d88d111ae 0x1e2a48005000e)) (q (w 0x23419f83411391 0xdf608b83870702 0x1516155833715e9 0x22fc4348317115e) (w 0x1e0038667915a 0x2024479827d0a39 0x264a28ec90111da 0x20d449f89730a6a))) (q (q (w 0xe0413e827b0682 0x239229ac31d070e 0x27a29ac535158a 0x8ec28e831d062e) (w 0x5f40bb85490de6 0xc5c64f86e0813f 0x27c472886b0c0a 0x27e2a486f30a6a)) (q (w 0xe405080070cce 0xe6c1ce84a6800f 0x10bc21884a88143 0x118c39c446f88de) (w 0x26b41e281d7094e 0xb741e681c919ba 0x1cfc3aa84751906 0x9ec135801b0682)))) (q (q (q (w 0x45c08983811362 0x250c4bb8ac5070e 0x11d64ca80e71072 0xfac3c38e5703b9) (w 0x2bd416f826b055a 0x221c28c837f1a1a 0x39c41c897708ea 0xde40848073132a)) (q (w 0x1c47388c90072 0x23b447985d8800f 0xcdc039c30311f6 0x11a43548c110702) (w 0xab611d8b3e83bb 0x7760ee8181174a 0x22bc48786d51499 0x30bc19a83370f2a))) (q (q (w 0x22e4459880113ea 0xe435481dd1182 0x5f421041dd800e 0x2634073846e8607) (w 0x24ba210c9331056 0x17641cd839d137a 0x11d60c08bf11822 0x108228ec3411879)) (q (w 0x147418e830308ea 0x39c0c0837c8843 0x200445c88bf1182 0x4144fa44758842) (w 0x200445988b91182 0x774082c42108ea 0x48a0eec0070de6 0x23446e788cd193e)))))) (q (q (q (q (q (w 0x9ac13d88d7100a 0x22b4091c8df185e 0xe020eec00703ba 0x267c0c084758cd2) (w 0x1c0ee88e70a6b 0x8ec13e804e800f 0x21c43fc87550f1a 0xc0c50e888510ee)) (q (w 0x12e4234851d063a 0x36dc325404f8e3a 0xee41e741dd8866 0x1ca11dc6a90956) (w 0x13c23486a91822 0xc5c10e4073866e 0x1cc0c08ba50607 0xab46534073809e))) (q (q (w 0x1c027807313ea 0x2874434404f8072 0x12da039c4690972 0x1b5428f8a370476) (w 0x1e5406d88af121e 0x27d41be8335066e 0x230432f8181070e 0x22cc45c80730e5e)) (q (w 0x1c1bc804f1002 0x13e01c84690d52 0x1bcc210871d013d 0x2e2a039c04f000e) (w 0x1b8437186030872 0x339c3ac87db086a 0x1c74463840b04e6 0x1bcc082851d0a92)))) (q (q (q (w 0x22fc07388b91002 0x13e003804f00e6 0x11a425c8a1d10d5 0x22b4091871d013e) (w 0x27e20c823880e7 0x1c01c804f00e5 0x11a435486a4809f 0x2e6c355843a80e7)) (q (w 0xe0423a833511ce 0x26c46cf8d3d1076 0x296c4cf81810072 0x48e2348e1e820b) (w 0x18d449883cd110e 0x197c2c3858b0846 0x1aa41e780948477 0x239c35583f0812b))) (q (q (w 0x254443837f0a32 0x197c13e872f0476 0x23241bc8109020a 0x2e6c16740958072) (w 0x36428c8873020b 0x15f41d388870a16 0x363211dc56d06fe 0x19f419a88e7056e)) (q (w 0x221c18b890306fe 0x1804397823b135a 0xde432f827d0b82 0xab606d89248477) (w 0x2e6c15b82e5059e 0x14d447386ab11ce 0x267c0c08381066a 0xe4464823b14b6))))) (q (q (q (q (w 0x258204ac095134e 0xbb4171423b82a6 0x16ec2cd437d856e 0x8bc4e443b9878a) (w 0xbfc2b8837f0486 0x383a117c6bd0dc2 0xc0437185db099e 0x90e35e86e105fe)) (q (w 0xadc16782f10989 0x102e36984e487e3 0xe8220cc4c50929 0x2732210c07901fa) (w 0x23ac48b84358c16 0x41221cc91d1162 0x41615b82d1037e 0x2e6c21dcc6d10c5))) (q (q (w 0x347223ac2d105e2 0x146637186e70d7a 0xc5c1958dd31b32 0x147615b86ab09ce) (w 0x14746e98d3d0359 0x145428286ab056e 0x232421d88a88a3b 0x10e421dc519133e)) (q (w 0x1c3405f870a8a6b 0x163430a85e50e5e 0xbbc17885350d56 0x11a424581ad156a) (w 0xc5c195851d0d3e 0x145c28585050a2a 0x1aac19082b709ce 0x22fc6368858817f)))) (q (q (q (w 0x10bc683448b931a 0x36c25380a1094a 0x54c0e4824f05d6 0x170c101802b066a) (w 0x6fc104837f0116 0x14762e4827515d6 0x13cc2758bd91715 0x23244578bdb18ba)) (q (w 0x266229ac8451182 0x14742e1c85d18da 0x1d72245c48b0a6a 0x147644788a90d7a) (w 0x176e69d8d1f1185 0x176c4cf84751191 0x10e428e843b0916 0xc8415b83170656))) (q (q (w 0x1aac22c82f105de 0xbc405f80d90832 0x211461788c08833 0x11d40df85c288eb) (w 0x22a223aca570406 0x11d428e448b886a 0x242c0df8afe88eb 0x22c448b88911096)) (q (w 0x9d471b447588ea 0x21144fa88c08a3b 0x210c4fa88a08b87 0x223a2e1c5c316d2) (w 0x14d2245c8a30916 0x2324445843b0bb6 0xbac0a2814c8877 0x11d41c381c902ea)))))))) (q (q (q (q (q (q (w 0x10ec2e1833504ea 0x10e421d848b0872 0xc5c19583c107f6 0x10642348499084a) (w 0x1aac19082b701b2 0x106617882ef017e 0x194c1e68dd90409 0x2d7c54d89191236)) (q (w 0x1724305890b0092 0x224442586bd037e 0x10ee48e88eb122e 0x263c0be825508dd) (w 0x182c42e882f126e 0xdfc37083350676 0x295c13a838717b2 0xadc37986bd0eba))) (q (q (w 0x152417882ef0d56 0x182c55242558246 0x11d62e4846f837e 0xbbc12a88fd111e) (w 0x41413a83e684ab 0x9544d388a910c6 0xbbc35580d90876 0xc8420c812305e2)) (q (w 0x16041d888b6820b 0x319464286930382 0x13242678159094a 0x2f645ed8c5d08c2) (w 0x1b842fb86090f76 0x22bc2e486bd0a32 0x22cc45c88c31116 0x211445888c91002)))) (q (q (q (w 0xc8423b8105117e 0x48c2a482f105de 0x41618b832b0832 0xadc34f846d17ed) (w 0x14ec1f841238d56 0x4fc519840b01fe 0x12546e983a11806 0xadc06c81230932)) (q (w 0x2da2091c0bf0d56 0x2d3c40787dd066a 0x1bcc091800f0fe6 0x41419586ab056e) (w 0x12417341238642 0x22a4431899512b6 0x374c6f486a482b3 0x97c11441c18932))) (q (q (w 0xf340da8bb90b56 0x34c212ac6ab03da 0x1aac05f81c108d6 0x23fa12fc0d9056e) (w 0x1af447c88f10772 0x26b21f3c6e10d16 0x6d40e483e702b2 0xe9c2c385ef0bd2)) (q (w 0x95412f8a0d0b16 0xc5c09181c108d2 0xadc06c81050656 0xbc417780bf0d56) (w 0xadc167832f017f 0xcdc5b4410581b2 0x22c40df88908247 0x2540034159922e))))) (q (q (q (q (w 0x28204ac1f9009e 0x1af4512835b01ce 0x1b9c37184110d72 0x155c29b87590f42) (w 0x2fc460887590fb6 0x2860c0855302be 0x30c05580a90d2d 0x2a608981170036)) (q (w 0x18da055cd1f19fd 0x2c5a061c3fb080e 0x13cc3dc41c1844a 0x72410b42258dce) (w 0x85e15582d905fe 0x17a12ac1530b59 0x37442b405f8d56 0x6843318c7481bb))) (q (q (w 0x1adc58986fd06fe 0x1f1217fc33d04bf 0x17dc36f435b8f52 0xc5c43743e78d72) (w 0x247a205c8eb07e3 0x35b46e941898312 0x10ee35e88ea8833 0x12a2245c6d71bcd)) (q (w 0x39c6868cc91bc2 0x170e2df8e008a6b 0x1a5a255c4ab0799 0x1b0c5ef45e98d7a) (w 0x18f61a6863c8ccf 0x124a36bc285040d 0x5c00a83a1074a 0x2de445844098812)))) (q (q (q (w 0x224455189188e4b 0x25e448b8725119e 0x46c05a81028e4b 0xb640ad80ec8207) (w 0x1041f040ed85ba 0x28943aa843f0e6a 0xa143ac411b960a 0x6f44eb443f84e2)) (q (w 0x18cc3dc472b836e 0x7723a8cd1f00b2 0x24c222825302a6 0x154c2a88a0505be) (w 0x12cc0ea851f01b6 0x1bcc35488cf141e 0x24641e781891a6e 0x12ec2a481f9101a))) (q (q (w 0xca0c4c90b0ba6 0x62435685490832 0x1454282882d0baa 0x36425d849509ce) (w 0x10663538dd28313 0xb7412980e90235 0x1a4c2ba8573137e 0xee458a859d0a52)) (q (w 0x174c0ea83c50372 0x1a9c36986a48237 0xcac18b84388373 0x36428a8499077a) (w 0x1d76498882c8967 0x12cc3ae8d6d0371 0x242c1e6811b1232 0x244c0198105119e)))))) (q (q (q (q (w 0x203448689070312 0x1af44e941898a92 0xc5c21c88eb0b1a 0x6e648e84890656) (w 0x564458860b0b05 0xe9c1de832b122e 0x1d7428a81b90936 0xf342e9811b1232)) (q (w 0x203448689071216 0x414467846b03f2 0x244c06c85490066 0x62648e818908d2) (w 0x13ac3028e2b0945 0x149c6b98db909e6 0x1af448f86e30dc2 0x347c47582fb017e))) (q (q (w 0x3644838317059e 0x11a448984590d46 0x7e40c4890b123a 0x2c4c082891e8373) (w 0x8ee626823b119e 0x41448f86b71b71 0x3c648688cf01e2 0x247418b843b0dc1)) (q (w 0x3c43958aa085f7 0x46408b823b014e 0xf2c2a7854b088e 0xe9c24e83df07c6) (w 0x1ebc24a8499098a 0x1b8c05584e709d6 0x183c18b88eb0d7a 0x174c02482fb0bf6)))) (q (q (q (w 0x203448689071216 0x212c06c891d0a92 0x2ae63581b90312 0x13c437186bd1a65) (w 0x2ae48e80ab1222 0x3c62dd83c50a69 0x8240a9824f0b59 0x1b820c4c37f0406)) (q (w 0x69a0dcc6e31c3a 0x1b9c33986bb0a9e 0x69e3028ce70dc2 0xe23b80030549) (w 0x1b8c05684cf1599 0xb6c18085710dc2 0x2b635e83370556 0x314a11dc96f1276))) (q (w 0xbcc16081e313f2 0xf2e082888285f7 0xbfc441831711fd 0x10ee18b88828873) (w 0x24644d7893b0871 0x4398f9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69827377668161),(2,5704785945),(3,5192928284123905197747212168527897),(6,1031444174590025891),(9,9297978736455878959163),(10,128657491853459),(11,128657491853475),(12,1080981019430133872),(14,468400752277372933),(16,81002014753200038947930128),(20,529870376669163829950157144080),(25,139653010686105),(28,631425590184373861138412404761),(37,9740061028098951421956),(38,9740205143287027277828),(39,5172638425723447023369142636183577),(41,1026937271796375576),(42,11275468937),(43,11275534473),(44,68725181620269),(47,9408681751889541742758),(48,16980377696),(51,9408965512751395758175),(52,8412706208291262996684),(55,14942214005766452543494),(57,1148555358363099314),(59,68725651382317),(62,1144019871287689398),(63,62128917061649),(64,4169459613795195428873),(65,95668115996806),(74,77078318979195461024882713),(77,101166412513425),(79,3984915597021027868714),(80,20937876475001057692959566288476381200),(84,83420383000362343303684118),(85,9298023790596242014249),(86,4612037335486569078839),(91,117658147291287),(94,1139541012483276900),(95,9408974501808373686429),(97,1135037413527871660),(101,990910679572750483),(102,309518863544769460623429353516),(110,954846692409614360),(111,138546787524713),(118,84023517550922875531362322),(119,10256777044239291973655),(120,77380660758732454326886425),(122,12349284499),(124,4381532844222661455497714086346886),(126,7748456757111532191891),(128,968374536876777616),(129,100066363891861),(130,140202028228765),(131,963870386419859607),(136,68727664812117),(141,2089328375840758014932640925556742),(142,17614238560734473457059873699915997190),(143,8523251546599267180693),(145,292766415063457833),(147,10805747849),(148,55616823408919120069165201),(151,31435871632023758079074340),(153,123157651554400),(154,9224362949183414198299),(155,1134976933407760425),(158,12550766636),(160,9445818459157528420528),(162,119859250946199),(165,6789162963200228384807),(167,549493036112338963),(171,20272937941219549022912573538493153303),(172,8412580083309285474341),(177,1135039056016220225),(178,499958389288804420),(179,69827377897517),(181,123160269340827),(188,481942341511651369),(195,89070979162196),(196,2109608306843768292513470432419864),(200,8117526748223207784582),(206,140204511477943),(207,50583642480660),(208,8523849836),(211,2535581006340508013237333400068129),(214,9224480051020600803506),(215,77078245196726063879831686),(216,100067035119783),(217,105565130121280),(220,123315045836203089296113709),(224,1076489516108578987),(226,218258830065735),(229,16912449594),(230,4685981935568670810153),(237,10846928735012546469922),(238,311994743918519630106273644550),(239,131403183644839),(240,10847144912193109418018),(244,1148553160413274281),(247,77077544224957612397109392),(248,819750800968704162),(249,1139496471994294327),(250,1035927981531660455),(251,1035927981531652258),(253,571991241227903023),(261,65288230010875998232559764),(262,1134976933407760447),(265,9298185902041624010837),(267,6567775044054232293431),(268,119688268305301607734149186),(269,4169446102449913290797),(270,8264979114614571147327),(273,1058443780578132131),(274,980486294030858289695934758978),(275,128654404575399),(279,20771459257153212961959533025851211782),(283,5192928283521803781939608538972294),(285,8486065279939270631479),(286,33249297426088228964196377),(289,309514027140420141267158523954),(293,139098690347059),(294,122606016749714),(298,29017097646578666389569545),(301,1085497817693896828),(302,3800484182881995169835),(303,4686036000755170156606),(304,69825297129531),(313,62126769496111),(324,12282306708),(327,1085464828586475654),(328,1085464828318040198),(329,1085473624947933318),(332,486444290798067748),(333,35738289037357),(337,1148557009375518910),(338,116556755902488),(339,72542633555360055442088102),(342,83023127379993),(343,1139496476154978326),(346,14757656497436265562130),(354,619041354937053045945206636707),(355,120409074065542),(363,257510570782376071020819980296),(368,855785096552431766),(371,3837386685926861209608),(372,128657491853468),(381,9408663733092046102681),(383,4686036000755170156603),(385,8264961086472166318143),(386,4501424438782214946858),(387,9335137999115062558876),(388,463926292661215268),(398,35737819275309),(420,119686534117683002794442758),(423,60480052568134),(424,131953409015920),(427,1582186424452580546205703156662278),(428,2555776748051376657561661292544006),(429,2761029),(433,1148524020670529670),(434,866596112242180292797012377630),(436,1148522920890466438),(437,9408708773487305965718),(441,1035945572509138966),(442,698235057715132394369278263314),(446,1107991623957405862),(457,463922444504809545),(459,10872832067),(464,108312768168070),(465,13355991186),(466,116009349562502),(471,9408924972108949676201),(475,11953868503918762827780),(476,463924643527991334),(477,11953940565911115702276),(479,14228750533),(480,15302492357),(483,179226167279687),(484,4169419077551936512045),(485,1148544363112357990),(486,1753287),(487,1884359),(488,15436792007),(493,1062975411845742612),(499,68726658211932),(501,119686534126683053747281926),(504,12886433856),(506,14942340130748496445506),(507,139103926198485),(508,112710814679174),(511,1135035763789889620),(512,53332622811168),(513,120407396073606),(514,129203489095814),(516,8634067138275356352716),(517,12885426234),(522,8892384611749521432781),(524,1148547113099608242),(525,77380144578683156778819646),(526,9445818464106203160752),(528,63475874371180876157657236),(530,15302434957),(532,15369609357),(533,1108008118578200754),(538,68726255214637),(539,633901773896604304574244364498),(540,139653413339238),(541,15436570726),(543,121198982731834944844447750),(545,572010485164548127),(550,12396644407632368042000),(551,12396716465226405969936),(552,12396716473473078755344),(555,123159329734800),(563,14942268070955837972498),(567,563007134804320297),(569,137455464046739),(570,68726255099945),(573,139649990410366),(574,3837377677628765667349),(575,9445881518900375281886),(581,1130529414847176891),(597,14967054535),(599,999917878962077846),(602,1153061708111863998),(608,972895729294401689),(618,17046683772),(622,138546988474418),(636,16912474191),(648,1139532215987470420),(649,1139539363417989216),(652,1026922981165604956),(653,1582208708279871308746537518120969),(654,1080956273908129837),(656,9445818464103719837841),(661,129757405282400),(665,15052975561944064507934),(667,12913288357382577635358),(674,391848905669009433),(675,1144037465621479582),(689,973047167450103448657668915204),(696,549474892626935839),(706,9298122851643283415063),(713,12953255960),(719,4989928379747691700901810431926308),(726,29017097570010325697363977),(728,486445391383535689),(729,495452590638030889),(731,118779397026608461018873860),(732,16107044922),(737,3800358068347996520473),(741,3726571092053426774024),(748,20771155021009460529020524769344430086),(749,125355869315179),(756,563003834994483250),(757,117656066375738),(760,32439284260889),(761,1008875043323379757),(762,1040432130579177622),(767,16912900220),(771,247607956756579826726766428164),(777,2271899778577775274351287710793772),(783,571992890495311913),(793,8389353557),(798,65289927304971268091502647),(800,4169432591651031146543),(801,727947130257991412769911849000),(804,12550865044),(805,13503584177088541573166),(806,13503584176538450182190),(814,1144045712696983726),(819,69826370822199),(820,1134975280180879415),(823,139104327958586),(830,35738087776304),(831,463903200232415267),(833,252563344060155608334577418256),(846,127005875396777),(867,14228611156),(875,4169432557562143842312),(886,1135007169977524287),(890,4169459613798752591917),(904,1153061708313116862),(905,1148522920622030982),(914,5132036482824141212538029959610432),(915,1157564200911634496),(920,3837386685926659637270),(921,14352044320389790793794),(922,14499438098204019703812),(923,563017030879158357),(924,14647012050793696116740),(925,14794586003383372529668),(926,14794766178158820032578),(927,14610172612439680614406),(928,170157302175528129783450955514526300479494),(929,15089787958356128956422),(932,3252489),(933,3350793),(935,3219725),(936,14610384303065865404461),(937,14351918195407746891782),(938,14462598659850004201478),(939,14647120165776485146642),(940,14794640053176776130566),(941,3187055),(943,130857387352233),(944,3252501),(947,3252503),(949,1581100),(950,3219739),(953,3350811),(955,12482773050),(957,68725986992187),(958,3837170491702391414819),(959,3219749),(960,3252517),(963,3252519),(965,3350823),(966,3219755),(971,68727060734029),(974,3219781),(975,17047183486),(977,10872832079),(978,1153061708313116735),(979,3219805),(980,3252549),(981,3318085),(983,3252551),(984,3285319),(988,14610298737421724516418),(989,262472305979671137239970709570),(990,14499618272979467206722),(991,15053020595190753755202),(996,1139532766214004890),(998,3837138964855463813125),(999,15436054630),(1002,68726255427661),(1006,94568872820780),(1009,92369849565224),(1012,139648849559678),(1015,15302287460),(1016,10872914066),(1019,549500184615862322),(1021,117658617004118),(1025,116559105376340),(1033,105563989098560),(1035,100066430959670),(1037,89070643593240),(1038,9445872513900143747284),(1040,138549337931900),(1042,1008923425392205920),(1044,127006882062505),(1046,1053962173263904832),(1084,1067479020399337635),(1098,9261238419632245866620),(1101,15053110669932885622814),(1106,2760969),(1114,1148520721598988442),(1117,436884899660742664),(1129,8191327264458147020934),(1146,508960088569258009),(1159,53332622581777),(1169,16845856894),(1170,81915763957782),(1171,68726725247059),(1174,1130524467246309524),(1178,32439284391977),(1180,29017208250474767954673670),(1182,1876180),(1184,4169450606598088564781),(1186,4058752127208773902383),(1188,3837170490052855488520),(1190,837769594772398143),(1193,123616244075262640916799494),(1195,9334737118266965631000),(1202,104465954168967),(1210,16106987561),(1214,140201826934967),(1224,1126026914529992873),(1229,139098421936152),(1237,128657491853384),(1243,62126769553453),(1244,508942495980642349),(1245,436896996973273119),(1246,391858252256043033),(1247,54429986775078),(1248,4058752127206357917737),(1249,454914145604223049),(1250,3800484189480675581997),(1252,2271823009066154195719340926566406),(1253,831929862612931781365135179792),(1254,8389492795),(1256,1876077),(1258,97867877523604),(1259,2150158270771006118228631549427716),(1261,16980517093),(1263,1582191373794258791636246970105860),(1264,5354813648654648176182131672875017),(1266,3984965149814423920681),(1269,828759099802067089),(1270,117110337847449),(1271,14295687321),(1273,101167016419481),(1274,53330676531225),(1275,131952670539881),(1277,8892159398779313922193),(1278,16175112365),(1280,14832083052),(1281,15906611325),(1282,4058752127205888016406),(1283,589882),(1285,132507192041649),(1286,15436415081),(1287,9076798002144061595846),(1288,89070643503128),(1289,4058752127208773836841),(1290,65965048824849939653355528919397318662),(1291,100065961246871),(1292,14161477780),(1293,9076770979996407218326),(1295,15772459181),(1296,74356833941526190025367704),(1297,122105640140007374858846224),(1298,2150158270771006118235229424582662),(1299,572024229194063927),(1301,11275214953),(1302,563005484933226569),(1303,1139541013222342768),(1304,102265454215226),(1306,954858789118541908),(1308,4989928379747691700921602983436329),(1309,990912329042010260),(1310,3837386668332527419400),(1311,77380661420846272818454711),(1312,56631627382820),(1313,9076626847213192241302),(1314,68725986992148),(1315,8389361723),(1317,69827377799213),(1319,117109935120537),(1320,10469843045),(1321,1139541008322527332),(1322,1153061709319864540),(1323,15301681193),(1324,1040432130579177608),(1326,1085468676877262984),(1328,1148520721666203798),(1329,737829794609565677363315097612),(1331,572024229395619902),(1332,138546787459173),(1333,9371810715761507786807),(1336,9335119959969353203776),(1337,549474892626976794),(1338,4169401049959085973529),(1340,4685981960860659884105),(1341,8389361715),(1342,69822948237334),(1343,69825297104947),(1344,571991241496346666),(1345,468414498119122961),(1346,51682885672982),(1347,16979820602),(1348,499958389490360388),(1349,4169450606599229415441),(1350,572013781484757033),(1351,3726571101399275610120),(1352,10469908585),(1353,69823350890544),(1354,10805059646),(1355,1108018015256764614),(1356,1139531116543770772),(1357,68727664943205),(1358,125908377247917),(1359,2555776747748960717202868393869318),(1361,4169428086949006385193),(1362,563009334029361188),(1363,3691397127),(1364,68727060521005),(1365,463904850171019305),(1366,7932928714643804045465),(1368,237713202408993703785947922438),(1369,4612172464368527310884),(1371,11275305000),(1372,9076653869361651851427),(1373,16980418765),(1375,328785314934104084),(1376,1035929081647145062),(1377,118210252169369),(1378,62126769414176),(1379,85764658634761),(1381,3837377677625946873861),(1383,752158315597078564),(1386,50583374045252),(1387,17047724158),(1388,16980598910),(1389,968375087236694163),(1390,463906499706937385),(1391,140202431144114),(1392,50583374045204),(1393,8523251547150365376681),(1394,35738087776294),(1395,508933148923707400),(1396,887266306096152584),(1397,35737148137504),(1399,92366560567303),(1400,1031443625975152818),(1401,463926292795432998),(1402,391847256133091353),(1403,15369535597),(1404,4169432588350818648072),(1405,1582191373794443236556237485244420),(1407,328789163828871193),(1408,255045572327589054522597621764),(1409,972894630655230105),(1411,69822771565403009414783001),(1412,9445881522747860492493),(1413,1148555359436816562),(1414,140203907670214),(1416,54432134520902),(1417,69827377741886),(1418,53332421566534),(1420,837765198806908986),(1421,9335106469518751998149),(1422,8523849820),(1423,140203907670182),(1424,4169450606599229481008),(1426,47834460635158),(1427,67626139820100),(1428,68725651447876),(1429,563005485268770889),(1431,83019436843090),(1432,55617339931263982684496008),(1433,15839567941),(1434,3210102802482041643047),(1435,1153054011597127791),(1436,132506520682669),(1437,237708063293524588112805756934),(1438,92366023991336),(1440,9408924974859943420080),(1441,3837377681477190885412),(1442,2576128491667288936085706539925510),(1444,69827377856604),(1445,9445881518900375281854),(1446,8191327264457341984921),(1449,14228496468),(1450,423386199433338905),(1452,495453140528439334),(1454,59380540940324),(1455,486445391383207977),(1456,1053962173263855674),(1457,1139548708125474840),(1459,563017030409297997),(1460,35738289020969),(1461,70729023437987629401161891),(1462,137455463973027),(1463,74357460874085975103856695),(1465,138550478782588),(1469,16980115520),(1472,47152018080079915230937104),(1473,138002401026172),(1474,4169292949822187536409),(1475,436871705521192977),(1476,2576128492272046993798200480104454),(1479,463926291855884326),(1480,1085497816955330684),(1481,572024230469492798),(1483,69823350923312),(1484,123314344747336099095494722),(1485,1135008819244875816),(1486,65289927187904619238072468),(1487,572019281995767867),(1488,572010484828979259),(1489,1053962173263822902),(1490,1008892082800304153),(1491,166075907614470545595699802427335911915538),(1492,572010484829003835),(1493,2271892346101135253292025345753104),(1494,119688341966159519812812806),(1495,563006585048506409),(1496,139104396026052),(1498,127006882062499),(1499,53332421550100),(1500,1148547113099509926),(1501,572024230469492830),(1502,4169450602749327966249),(1503,12349489173),(1504,1053962173263708200),(1505,572024229194113083),(1506,100616656592968),(1508,3984965149814021595204),(1511,237708063957665923211175526406),(1513,136127071398036826470888273034426607255556),(1514,62129655578703),(1515,1157564200911765568),(1516,35738087710761),(1521,10201563160),(1522,46734747738132),(1523,6715186868157036355638),(1525,62126769381408),(1526,727940178934492593807220350984),(1527,69822948237350),(1529,12214222855),(1530,220690126978818056),(1531,9224480020230516654214),(1532,508942496181854240),(1533,14905536726140376105006),(1534,959355791273533464),(1535,2072620),(1536,6174711875),(1537,1053968221517553861),(1538,563017031214661709),(1539,563017031214604365),(1540,468400752277348360),(1541,4161200135),(1542,15033802848),(1543,2072640),(1544,2147688455),(1545,468430990793293859),(1546,100063745957947),(1547,3837251552646923583513),(1548,118477608307068424572575750),(1549,571992890763747369),(1550,9445872513900143747292),(1551,5192928283521803164900276073914438),(1552,999917328065290387),(1553,45037062050609560162050130),(1554,62126769553449),(1555,1062975412315529298),(1557,139100703686714),(1558,7951019038277249810684646955024390),(1559,53330676416537),(1560,864785694038827049),(1561,71335072429967475556556808),(1562,7859141735599112912920),(1563,16980279380),(1564,1135035763589218428),(1565,16912449600),(1567,1153061708313092311),(1568,572024229194113079),(1570,1466426),(1571,12886319168),(1575,572025878461554743),(1577,9408663734191557648528),(1578,16107044908),(1580,69827377766485),(1582,35736879570961),(1583,3837386668332997222408),(1584,628911625031406149845175746576),(1585,262469585527588075253608267780),(1587,69823350825001),(1588,8412688192240398573716),(1590,436884901003075609),(1591,486447590608248900),(1593,468418347013816388),(1596,3800484190580187258921),(1597,5922721126019228111402469926436868),(1598,499956736397221924),(1599,391847256132993049),(1600,549493036313698323),(1601,14499438109751106387972),(1602,1764762774112797123438590556241924),(1603,8032096675049588280127517135863814),(1605,9076761955202013356184),(1606,1107986124788408470),(1607,4685968438514153873433),(1608,137997233012798),(1609,571991241227771935),(1610,436884902143959057),(1611,212947450041573385342862540804),(1613,53330676531231),(1614,53330676473887),(1615,1135009372893569078),(1618,990910679572963476),(1620,20771013044145257318815120054573842438),(1621,972894629849628806),(1622,1026939476592181396),(1624,572019279445549097),(1625,1876053),(1627,436884902143983641),(1628,8321974316),(1629,508960090381090833),(1630,990910679573217433),(1631,18777536198219675247296524111740862470),(1632,4169459609948582707241),(1633,4058752127208774099017),(1634,77380624486822979907141840),(1635,15301681255),(1636,4058752127208035762198),(1637,67103352950386161659338793),(1638,14832099453),(1639,990910679707459780),(1640,463922444504834121),(1641,60480119693379),(1642,51682885673030),(1643,193141617416327572405648146436),(1644,1053962173935091798),(1645,508960090515644448),(1647,31433842382079912317231127),(1649,14832083066),(1651,8389533803),(1653,990909030103941189),(1654,21103644591356310488466182758950109190),(1655,2150175607069896720337866078683142),(1657,563009334029361220),(1658,9076626847213796245527),(1659,2150185509078721673959301611405318),(1660,53330676359185),(1661,15301640236),(1662,17614238560734473457059873699916021766),(1664,9261373532570748764310),(1665,8389402715),(1669,3800421139085892444185),(1670,391851654649405465),(1671,1582191373794627758048966672064521),(1673,3800421132487614578713),(1675,14462814860124271362078),(1677,9261296970277639069883),(1679,8389484589),(1682,53332622319625),(1683,9445881521099398504607),(1684,9408668240540568248489),(1685,508966138500227081),(1686,1108018015256764582),(1687,1126035161202704531),(1688,128658230165717),(1691,968391031162069145),(1693,8389484645),(1695,51133398310982),(1696,14362312790),(1697,9076883580983415718054),(1699,3578997148809330630676),(1701,12282175636),(1703,9408965512754818982063),(1704,8117540287063797284998),(1706,117269937010192386619605008),(1709,1466422),(1711,572025879736934462),(1712,1531948),(1713,572024229798092847),(1714,1040432131183288470),(1715,619044377214654560520776073350),(1717,105565129949248),(1719,1107986675685277831),(1721,69827377872990),(1722,117110270664857),(1723,9076626847213796245663),(1724,101166412513432),(1725,572010484829044798),(1726,140204578537530),(1728,15368970365),(1729,119688268377361402070417474),(1730,436899746289295377),(1731,8744815141316914987162),(1732,828762948092846232),(1733,1108016365720379555),(1734,1040435979809603753),(1735,508967238280421393),(1736,4058752127208035786774),(1738,1144042962843959422),(1739,101166412398631),(1740,128657693253756),(1741,3800421132487614603289),(1743,16175161573),(1744,9372031482863361294462),(1745,702597280158924841),(1747,17047232638),(1748,102266796236867),(1749,12550602776),(1751,139098690936955),(1752,68726725288013),(1753,68726255525965),(1754,9371972910221762240575),(1758,1153054011731583152),(1759,10201022488),(1761,88515048620080),(1762,30239120105491),(1763,15905841277),(1764,11274649640),(1765,57181517660167),(1766,3837386664484639416328),(1768,3837341646082565283910),(1771,123155571187808),(1773,1040432681274646680),(1774,4169459609948582846505),(1775,5172633493308538213648956292317342),(1777,828762948092846216),(1778,1026939476591673491),(1781,140203907670230),(1782,1153054011731837073),(1783,1053967671761666148),(1784,1139528917520195737),(1785,2271867584580155762065474714730502),(1786,941309501624582152),(1787,140204578537635),(1788,75566940483363176556175494),(1789,117110270664861),(1790,57177826205703),(1791,139650527117356),(1793,1108014715043799218),(1794,59380608049219),(1795,10256772556582583205911),(1796,67705638748068312179384361),(1797,31435650401693764931584017),(1798,123315045777652445849600045),(1800,14361993223),(1801,237708063293524584814203764742),(1802,314474552452529779289507774509),(1803,69825498456095),(1804,1026939476726423700),(1809,16980508784),(1810,423386199232077855),(1811,391847256401567769),(1812,16107544688),(1814,6308945927),(1815,85768819892295),(1818,3726571101399275610137),(1821,139101039239209),(1822,11274764328),(1823,38387564205356127529476141),(1824,1338772745269375909803418336673796),(1826,9298122853297181958209),(1829,237708063994631475549702389766),(1832,47833453600787),(1833,14462814868921438257198),(1838,954819752160321558),(1841,55617339782617703566205001),(1842,963870936913879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa92244c2ef1b11 0xf2c21c42a5800a 0x217c1788ac08797 0x24641e58985000a) (w 0x10e60648b308797 0x220a259c60b19e5 0x161c4d144cf8642 0x1b8446285ef0c16)) (q (w 0x145635e83cb063e 0x14541e583231359 0x145418788fe8a2b 0x1aa438643cb8796) (w 0x14d650587108a2b 0x152e27385ef1691 0x732395c6c3144d 0x13ac36f41cd86a6))) (q (q (w 0x8ec3e7475d8d76 0x24641e588e311fe 0x1c5c52a423b899e 0x133e27886e68797) (w 0x8ea3b2c1a715d5 0x12ec24a423b8876 0x22c1f0443b88d2 0x1e3e15288028edf)) (q (w 0x4400783170fe1 0x1e4038807b1632 0xd401b8c8c8f27 0x2fc3f84795900e) (w 0x356c1758d6f06ee 0x1e545088005146a 0x4401a800f06f2 0x1ec03c8071006e)))) (q (q (q (w 0x1c63c982fd100e 0x201c6ad82ed1add 0x1fc2038c071101e 0x440078071065e) (w 0x2fe176880680e3 0xe341c5841b0dc1 0x1e4c355883f0d86 0xd401b82e1066a)) (q (w 0x106e05f8071100e 0x106e20d83231075 0x8ec20d8b93106d 0x1aac41f86c30d5e) (w 0xb8419a879300e2 0x201c01a8037017e 0x1fc419587dc806b 0xcf417787ff16d2))) (q (q (w 0x20fc008800f1026 0x1e401a837712ca 0x1e4c17e80710d56 0x19aa01ac80700f6) (w 0xc843f840378bfa 0x15f2038c011001e 0x28f203ccb5d004e 0x2b441d407b8092)) (q (w 0x1fc418b832f1462 0x3c4098815103e 0x3e01a80710022 0x126a008c4ed033d) (w 0x13c44e1403581ae 0x2fe2c786b280e3 0x19720cfc58f079d 0x163c1e842fd8b1e))))) (q (q (q (q (w 0xf462d0823a879f 0x8ea20dc6530475 0x16a411d45a18b46 0x16962d2823a8b47) (w 0x8ea2d3c5a70475 0x163c0fb45a98b56 0x7d62c781f483ef 0x8ea2d5c6af0475)) (q (w 0x1a9c11d46538d5a 0x7ae0f5823a8cbb 0x8ea327c64f0475 0x196c11d46598cb2) (w 0x195632a823a8cb7 0x8ea0f6c1ed0475 0x2c3411d41e583ca 0x1ab6585823a8d4f))) (q (q (w 0x8ea357c58f1419 0x349c11d46b39682 0x1e5652c823a8f27 0x8ea151c2a30475) (w 0x163c662479b9a5a 0x1ed66a1823a8f43 0x8ea08fc11f0475 0x2ed411d45f58bea)) (q (w 0x1f166f5823a8f6f 0x8ea3e5c9910475 0x12d411d47cf9772 0x1a7634e823a896b) (w 0x8ea3eecddb0475 0x20a411d41ef83de 0x1fce571823a8fdb 0x8ea3ffcd8d0475)))) (q (q (q (w 0x1d7c11d48019aca 0x201e6c5823a8ebf 0x8ea162c58f0589 0x2a5c11d480b960e) (w 0x20465b7823a901f 0x8ea1b9c58f06e5 0x2c7c11d43af875e 0x106620c823a902b)) (q (w 0x8ea2c7c58f0e49 0x249c03841e983d2 0x1c42038c4f10bfa 0x1fc211dc65706c2) (w 0x1c960c88187830e 0x152425f85130811 0x2c7427387248813 0x3c41080051006))) (q (q (w 0x1c9600281868a27 0x101439283f70321 0x144c1fbc0051006 0x3c1fb4513801e) (w 0x1f8c18a804e87ef 0x39c53d82dd03aa 0x359c354865d0ff6 0x139c6be8821188a)) (q (w 0x205c00288030322 0x100c5b083a512fa 0x1fa4007840507f2 0x139c523472587ee) (w 0x1440181910e4a 0x140c3800f0a26 0x61c1fb8820830f 0x1014204878e830f)))))) (q (q (q (q (q (w 0x1bcc01983f90806 0x3c1bc81871036 0x205c6ad81ae87ef 0x16f409741af801e) (w 0xfe61e38c12825f 0x20a202c1bf0531 0x3c1494083801e 0xa3e007828e8527)) (q (w 0xda21b1c00f06c5 0x3c3894369801e 0x144e00788d28813 0x100a1d2c00f0749) (w 0x3c1d04403801e 0xb1e00782c68743 0x32aa389c00f17ed 0x3c1484725801e))) (q (q (w 0x1e3e0078d508523 0x3e23f1c00f1bf1 0x3c0c840f9801e 0x8de00782368323) (w 0x1a92007c00f0c79 0x10ea31ec4690ca6 0x39c53e480381ae 0x207e07b8082902f)) (q (w 0xdc2411c1c90b51 0x5c41b482570812 0x1c3438586811bda 0x1a9212bc5af0cba) (w 0x7ac10743698582 0x186030899e86e3 0x1c2a413c5950b4d 0x2e9457548298836)))) (q (q (q (w 0x20c625d8b9c9057 0x300a419c3c30b51 0x1c3241bcadf0832 0x21fa41dc65d0836) (w 0x101c6ef483f8642 0x14aa0efc22703be 0x89e4608061175e 0x20c11389eb1141)) (q (w 0x19d433d86570836 0x5ac38787150e5e 0x2b0c07b81df116a 0x1aac1b38a6100be) (w 0x1ad435e803311f6 0xadc17880610db6 0x1b840304033907e 0x230403085f30066))) (q (q (w 0x3de15c8a4e8067 0xcc46f867d11f5 0x245418b88c104ea 0xce43f88a10642) (w 0x4ca0b5c2ab0bd1 0xce6eb803305f2 0x9e42e780050ec9 0x77e4e688fa8267)) (q (w 0x77a113c061062e 0x89c43f41df861e 0x1844ce88c10c0a 0x101e31c85a8844f) (w 0x1132295c1051341 0xd6e20683b706b6 0x106a0efc1df00c1 0x17a62568711033e))))) (q (q (q (q (w 0x19ee15d82f5059d 0x23023b2c1e51029 0x77e0ef80610be6 0x285410380430e7d) (w 0x20fe1a1825e8be7 0x213e0308a4b1181 0x20ac45081e3009d 0x1b6c460882501b2)) (q (w 0xcc42d80051302 0x209603081df122a 0x21564508289009d 0x20ac5b481050605) (w 0x216c00289811182 0x21540ef89150066 0x245403086db104a 0x2096019885b03be))) (q (q (w 0x292c42acd811331 0x230403088251342 0x217e0d08060904b 0x1b6c02782ef1af1) (w 0x216c0ef891500c2 0x21ce0fc88250066 0x115c03a82fd1bd9 0x17bc2c487a1077a)) (q (w 0x21cc4d0872d10be 0x89c03086db1b3e 0x77c48a80051302 0x17a113c03310b6) (w 0x13c47d82b705de 0x292c37089a10d7a 0x7e411389990c16 0x2454019885b1182)))) (q (q (q (w 0x209403086db03be 0x2da4181882a80bf 0x2454460805f1142 0x89e019885b03be) (w 0x89c0828e091341 0x230402f88a11056 0x77c48a80051302 0x215202fc03310b6)) (q (w 0xb8a113c061109e 0x13c1b3830385de 0x7e411389a10cba 0x17c41280610db6) (w 0x216c0ef89150572 0x20ac45042278066 0x216c4608317044e 0x89e0ef89150066))) (q (q (w 0x2da460d852b0439 0x144c088c11056 0xcc42d81df122a 0x13a10ec22711f6) (w 0x2682295c6db020a 0x2454030893305fe 0x89c47d805f03be 0x17c295833280bf)) (q (w 0x2604113821d1142 0x216c0ef8915000a 0xce03086db0066 0x17e14a828d0105) (w 0xdfc1c0826f1c25 0x77e25d8e1880c3 0x85a10ecb3307c5 0x30340194217869a))))))) (q (q (q (q (q (q (w 0x13cc70b8ca88067 0x154a113cb1d09d6 0xd34408428d8df2 0x89669d8224852b) (w 0x1e8621784330b2d 0x209625188118d22 0x25ea415c3ad07b9 0x1241f0484f89f2)) (q (w 0x543d148558ba6 0x1c84019485b802e 0x1c6638c80328e43 0xca391c7230065) (w 0x12fc01945098a12 0x1ca63948032897f 0xca2acc5590065 0x64c0194195832a))) (q (q (w 0x142e28580328327 0xca38ec71d0065 0x143c019450d8a1a 0x141e28380328a1f) (w 0xca229c4530065 0x14fc019455d8aba 0x14ee29d80328a7f 0xca29ec53d0065)) (q (w 0x156c01945418a82 0x157e2af80328ab7 0xca22ac4550065 0x12e401944bd897a) (w 0x6660cc80328973 0xca27ec4fd0065 0x140401944ff89fe 0x14e629c80328a03)))) (q (q (q (w 0xca0c7c18f0065 0x62c019418d831a 0x66e0cd80328317 0xca0cbc1970065) (w 0x1584019456b8ad6 0x15962b280328ac3 0xca2b3c5670065 0x15242a340338ad2)) (q (w 0x115e2a484568a8f 0x13122b4c5490e5d 0x152439644c58a92 0x144628485108a93) (w 0x105211dc71f0475 0xbc720441587f6 0x1ee2df807a8e5b 0x13a2dfc1531925))) (q (q (w 0x7e4295404f83f2 0x190e1a686428a57 0x20c14986550d0d 0x217e29f8b4c8e5f) (w 0x10bc21685c71055 0xfb41978b809057 0x194036806b07ca 0x20441c9487387de)) (q (w 0x258c408c5bb0862 0x10c4217882490ff 0x1aa429f847e904b 0x222e43984f89107) (w 0x1e8c42d82bb0831 0x124c068850709fa 0x17344a54419892e 0x25cc2fe8bd51143))))) (q (q (q (q (w 0x22d64b5887312ee 0x19aa20cc3a70831 0x2284219842d13a2 0x22d64b988b51143) (w 0x204443986a7109d 0x22de2e388249023 0x258c4a583cd1021 0x25ea45cc8b50972)) (q (w 0x13e41ee84590832 0x10c4217842d0946 0x22e42e3841990e6 0x114c2838560917f) (w 0x216c23f884e8ac3 0xa4329806909fa 0x1b40358065117e 0x15841f783ed07ca))) (q (q (w 0x25ac45c88b510e6 0x15b43d040299296 0x25ac01480658b5e 0x1a62e9894a8053) (w 0x11ac27e82cd0929 0x1974354887e80d7 0x25ec035885b08fe 0x22d445c85611116)) (q (w 0x367c45a406b9296 0x79410840298052 0xf7403485bb1132 0x124c24a83a7024e) (w 0x11ac27e85650f1e 0x252c035802910b6 0x10b445a88b90ac2 0x16ec2ce4029885e)))) (q (q (q (w 0x35e43d181c903ca 0x10bc39280d701a2 0x300c59c40698866 0x13e44bd853b000e) (w 0xbd417c890d10a6 0x7e4439802905de 0x20444b140079b3e 0x1a2035c4b90956)) (q (w 0x1e014806b000e 0x1a6217842d10a9 0x258c1e688250d4d 0x174c445897b0a7e) (w 0x252c01480071132 0x1c4508972800f 0x10cc2168036800f 0x21cc4bb800712d6))) (q (q (w 0x252c0328418806f 0x1964b1800712d6 0x39c4bd83af11ad 0x1a444c84a909f2) (w 0x12ac429894b116e 0x10bc4b18065097e 0x1c4b588730862 0xde01b89730052)) (q (w 0xdc29f888b12f5 0x171c4a540298052 0x1c4b58029006f 0x25ec38e88b4800f) (w 0x20da003c0071116 0xaec3d1402988d2 0xa43e24065857a 0x252c2e685bb12e6)))))) (q (q (q (q (q (w 0x222c4bd806507ba 0x10bc21683a71296 0x11a425189628053 0x21dc06c849908b2) (w 0x10bc216855109ce 0x162a003c0070862 0x10b463940298052 0xdc00383a7085e)) (q (w 0x24f4003c02912d6 0xde2a087108053 0x25ac003882b12bd 0x2212003c94b0052) (w 0x291441040298642 0xc8c14480bb016a 0x78c17a82b706d6 0x21aa032c6ab06fa))) (q (q (w 0x1b8a032c0650642 0x1941af835d193e 0x1a92032c4f10db6 0x24f43838705091a) (w 0xaec33d86870b16 0x25640fb809d0e3e 0x16d4663809b042a 0xd841af82f50b76)) (q (w 0x256a034c363053a 0x2212035c8f1139a 0x1c1c290806b15f2 0x12346fb856b0d4a) (w 0x108c1d38491091e 0xc842c5893d0bde 0xaec33d8587071a 0xec04c809d0646)))) (q (q (q (w 0xbd404d821503ee 0xa741b0835d06be 0x22c2034c06906c6 0xcac035c845000a) (w 0x138c352406d81a6 0x136c215409989c2 0x1a4c16a83b88137 0x1a4c16a859a816b)) (q (w 0x5400b83f6824f 0x7de31681e3905a 0x5400b83a10b15 0x84655d86cd0d96) (w 0x2a7a10ac4530ad5 0x1c57d429d800e 0xd860038b0085ab 0x1ee21b5c0070e7d))) (q (q (w 0x1c3a9437d800e 0x1be003806e871b 0x1d621d7c0070ea9 0x1c3a143e5800e) (w 0xfbe00387be87db 0x1cf21fbc0070f79 0x1c3994419800e 0xfd600383f48857)) (q (w 0x184a216c0070f75 0x1c512442f800e 0x10ce0038bac8863 0x2f3a22cc00717a5) (w 0x1c1a4447f800e 0x124e0038c848693 0x2e9a1acc00706b1 0x1c63144ab800e))))) (q (q (q (q (w 0x55e003815689b7 0x335a270c00719f9 0x1c4ef44e3800e 0x14860038c2c89f3) (w 0x33da2b0c0071731 0x1c6c14613800e 0x1b2e0038d0e8cf7 0xd5a382c0071675)) (q (w 0x1c4a94357800e 0x1cce0038e4a8e0f 0x47239ec0070e81 0x1c4e4411d800e) (w 0x16b600385ac8e7f 0xfaa3a0c0071561 0x1c60c43eb800e 0x146e003851a8e87))) (q (q (w 0x37ca3a9c00719d9 0x1c70a4755800e 0x1e8600389d68eb3 0x17623d1c0071c19) (w 0x1c06645d9800e 0x8be003822e819b 0x9523dcc0071755 0x1c1214255800e)) (q (w 0x1d4600387508487 0x1a0a21fc007087d 0x1c08d4683800e 0x69e00381a68237) (w 0x622056c0070159 0x1c0dc4189800e 0x4ce00381328373 0x1822f9c0070be5)))) (q (q (q (w 0x1c1134061800e 0x8660038218844f 0x1682003c0070449 0x69c1c342258c72) (w 0xdfc2a087a48f77 0x1e9638e8267051e 0x1ef61db87a906f9 0x1f6a3dfc65d1051)) (q (w 0x16ac35247b18f62 0x367c69847c5856e 0x66c0c7872e9023 0x137c2a3472f8e52) (w 0x35c17b812c904b 0x20ae14886869053 0x1c3a384c5410e12 0x8ba41bc6a90a7e))) (q (q (w 0x213e33e83810122 0x6f4134827705a9 0x12403d85c31292 0x182c5ae426983aa) (w 0x216e1088c1c90a7 0x20a439cc371311 0x1a120c7c18f0336 0x39c502428f851e)) (q (w 0x2a6a43bc1d50b7a 0x14fc256487f8d7a 0x226619d8c9a9117 0xbbc0f58297041d) (w 0x195420d83769143 0x22d619e89b686ef 0x34ac00f83d906b5 0x9e410485830ce6)))))))) (q (q (q (q (q (q (q (w 0xd6e2e08601037e 0x1a2c1db879d0a41 0x1114220844b003e 0x19cc10489e50b06) (w 0x1704300835b039a 0x1faa0e6c279037e 0x7c32683b70f56 0x5e42c184450882)) (q (w 0x19cc336820918fa 0x6fc2e0860106b6 0x7e0e68aa304f2 0x20ca0e6c6c711ed) (w 0x3a425344418392 0x1a3435d86130a43 0x182c2be86e11a76 0x184e1e285af0ada))) (q (q (w 0x1b1e0e183b10b01 0x182c37086bd0399 0x7365a988bd10e6 0x6fc097479d9306) (w 0x1eae56787b4825f 0xde149838b006d 0x1e7201cc1f90071 0x84440e438b927a)) (q (w 0x207629d87be8f6b 0x1a614f80690729 0x281201bca0b006d 0x22c0ee83af0ac6) (w 0x743be8d1f0682 0xe1c5b4831d040e 0x158e13a85bd03aa 0x20a419c7a31b61)))) (q (q (q (w 0x16ec6614195832a 0xb741a086ca90e7 0x142437846cb85be 0x22e617c80f4916f) (w 0x31c09480fd0105 0x11ec16740c781e6 0x3f645c82f901ae 0x11ee07e8cb31315)) (q (w 0x394a45fc4bf1959 0x6ec3d048c187ee 0xcac25988ca9187 0x26a42e383ad1112) (w 0x135407e898b08f6 0x18342fc88c281fb 0x3f607e895c88f7 0x944544866103b9))) (q (q (w 0x16c454183dd02ba 0x33445928af30b2e 0x230e1e2856d075a 0x14462c321123d) (w 0x26d2463c0fd10ca 0x231c44448d38646 0x235e6d3891e918f 0x21944a389f50485)) (q (w 0x90e26a82ab066e 0x247c121879f1209 0x369c46388e901fa 0x135630586e68487) (w 0xa240688489030d 0x3f443280051316 0xa9a07ec24311ae 0x35dc12c829100be))))) (q (q (q (q (w 0x7ac3af83710d3a 0x10c36b405f8b56 0x96618b89048487 0xfe2052c0a50105) (w 0x38c1b582d50f5e 0xaf4697429181ce 0xdc62c48880854f 0x22021fcc28118bd)) (q (w 0x24c2a844898b0e 0x21c04485548daf 0x7241e188268113 0x1a3431c82d90946) (w 0x149c533870114fe 0x149e19789b08947 0x12923cfc3191855 0x154a169c69505a6))) (q (q (w 0x252439a482789f6 0x7fe0ff828b037a 0xfc2145c6d70aa5 0xd0c1f8c777061e) (w 0x21b2251c4a3069a 0x2ac43746d7861e 0x16fc04887048157 0x2a4c1c086fd0c8e)) (q (w 0x1fe4438834304be 0x14b40ab47778d6e 0xd341558a7d0e56 0x68420b877707e2) (w 0x42443884a3163a 0xc8c3bbc8870d6e 0x23664ed8884918f 0x1ccc36182ab0ae1)))) (q (q (q (w 0x1fe418c8bff10da 0x1ddc463886f0686 0xaba399c4a30212 0xabe399884101ce) (w 0x21040738a7d07e1 0x165412f47778e66 0xd0c6868c8f05be 0x210407388710eee)) (q (w 0xabe15788870e66 0x11dc56c821100a5 0x11b41d242df800a 0x65c0c680828e67) (w 0x11a4354888a831b 0x99408047778972 0x1a743f983cd00a2 0x1fb43ca875f0bea))) (q (q (w 0x99605d8d4a8203 0x17d61e285bb0e61 0x18fc5c9868b0b31 0x2e8425f469d8b6a) (w 0xbec1508c528ebf 0x12f442f42a18582 0x209453081428583 0x2e4610816909be)) (q (w 0x12f407d8471018e 0x399205cc2f3173a 0x65c09840c79586 0x67c5a6413180a2) (w 0x7ac098808302e2 0x12f42608aad03ce 0x31c73280fb05e6 0x1a7c23887128263)))))) (q (q (q (q (q (w 0x1ac407d8a430d46 0x20020a1ce6505e6 0x34c0944169856e 0x100c2a387f10812) (w 0x5c409882f31486 0x3ec3588143096e 0x2e2094c0c71cca 0xb0c56d81e70192)) (q (w 0x399406382f30252 0x67c0f58c8c8173 0x399407d86b10172 0x31e1fb8d168173) (w 0x102417081e9103d 0x3260f585ab05e6 0xb3c094c0d31111 0xa941c54143856e))) (q (q (w 0x2c942d58cf4832f 0x2e720f4c3c3079e 0xb0e17882b7097a 0x16a20a1c2f10285) (w 0x2ffc44342e1879a 0x100e33e886c879f 0x2daa238ca2b13ed 0x2a6406144c18f9e)) (q (w 0x26604c84e48187 0xe5226fc4b91435 0x10da2a3c729031e 0x11ac21b46a38a12) (w 0x1542281c5030d9a 0x19e2228cc100ce 0xe4c1fb80e51a2d 0x1c4e1e28d3f094e)))) (q (q (q (w 0xadc167806d10d1 0x20ea035c06b05e2 0x1c7441b406d8e3a 0x35c51087e28f2b) (w 0x1a6c15b82ef059e 0x27bc45e47cf88d2 0x41443447e380d6 0x207e03588bd1196)) (q (w 0x10b2412ca190931 0x1bf44fa84c90bae 0x4f4457833d1626 0x1adc58e81a1082e) (w 0x23243f18845103e 0x22c4459806b17fe 0x166c12881da80d7 0x9241bf413d8b2e))) (q (q (w 0x1b54036424984a6 0x207e25c8cce8fc7 0x28fa124c2490c95 0x1a12422c71f0da2) (w 0x1c7c38185410526 0x217e69485468e07 0x1ae035832110d1 0xadc168806510bd)) (q (w 0x217e2e98c1680cb 0x284a434c5af16b1 0x171c5a1488b8b7a 0x358405688ae917b) (w 0x22c403588ad1166 0x6c011820480d7 0x1ae435d837c8037 0x1ae3b5806a8047))))) (q (q (q (q (w 0xe4a1bec6a909bd 0x122c35244df8a3e 0x1f2450b8512915b 0x2fc53c84b90a72) (w 0x1c6458447c988d6 0x17c449a847e915f 0x1ac46445f1822e 0x14029406b97fe)) (q (w 0x22c64f08ae680a7 0x26fa459c1831975 0x190632081d9067e 0x231e0bd83410709) (w 0x220a3fbc5df0fed 0x12e424a48838e3a 0x170467948c988d2 0x12fc39248cb8bfa))) (q (q (w 0x237e17b872581ae 0x1b0c18081350e55 0x29f209ac2ab069a 0x11a4262415782ae) (w 0x1cae22486728603 0x642471c6c30529 0x126a477c2bb057a 0x85a180c4990602)) (q (w 0x1aa448942178d86 0x4d41ee891f078a 0xe9c3cf88ef0d4a 0x1734222846b0932) (w 0x1a9407880be91df 0x22440e48d790592 0x244c4258d9b1a26 0xb4447784b9097e)))) (q (q (q (w 0x2fe51d846b1216 0x6ce35281b30b45 0x6cc32e8a7d123d 0x12e448980e70f3e) (w 0x12e41e684bf1096 0x6cc32e891e8593 0x6ce48983cd0946 0x194c31e82a71ad5)) (q (w 0x28ec05f82c90366 0x15dc53886eb0422 0x186c316882d08d6 0x1ab410b891e817f) (w 0x11ac3cf878f0596 0xb443e4891e8367 0x344c6cb8890842f 0x85c35489131b36))) (q (q (w 0x35c165884b0d4a 0x84424781b3059a 0x15dc538890b0bde 0x18b4416846b017e) (w 0x161c2c586ef0c36 0x62e0c58194817f 0x23720cac4b9001d 0xfda0d9c6ab0d52)) (q (w 0x192c0ee87e50a4a 0x2e3c2cb82511712 0x21c210bc56d1b96 0x182c153c943065e) (w 0x160411983868593 0xb2e2b685c70afa 0x2102166c2531289 0x1ab642b848f9bf6))))))) (q (q (q (q (q (q (w 0xebc375c2cd06fd 0x1bbe0c1817b1b96 0x2272356c0b90d59 0x227c42188671be2) (w 0x19f4481479f9152 0x1f2619788e7062e 0x221c43583190805 0x100e3cf86ad0f92)) (q (w 0x2c52274c4e90901 0x11942748403078a 0x60437783f70e6a 0x17e430682c90596) (w 0x70c0dd82330c16 0x372c2c0857d037e 0x1d4a164c56d0b8e 0x192c27d83831b0a))) (q (q (w 0xfbc3f287d30e0e 0x138a165c3f70832 0xe0e4dd83870306 0x118c3fb80af094d) (w 0x8e40dd83830e5a 0xb2c2fc85e116ba 0xeb41cc8dcb0792 0x2c5416483b10756)) (q (w 0x15b41e2859704a2 0xe4a1c1c5c715e6 0x1bc232c4a702ba 0x4f4396878908c6) (w 0xf142cb82511b96 0x320c23187f68d5b 0x26ec08e83af0e6a 0x94458a8dcb0d5a)))) (q (q (q (w 0x209a377c3c50b2e 0xfbc67787d30e0e 0x6945ae85f90832 0x372c1c1827b0dde) (w 0xec41d583ad0732 0x165c1288b150592 0x171c579856d078a 0x13ec1468d7a8707)) (q (w 0x1f943e987070c96 0xa361fb841907de 0xf2414681790705 0xeac1d683991b96) (w 0x165c1288b150592 0x171c579856d078a 0x6ec3c3813c851b 0x182c39e8b5d000e))) (q (q (w 0x2c54128828d175e 0x372c1e28af30b2e 0xeac1cc856d0b8e 0x176c46040078592) (w 0x15dc3058a4b0eba 0x110c218428d8456 0x1f4c13d864b09f6 0xfdc20c82cb0fca)) (q (w 0xe0e0af83808597 0x327409e83d30aaa 0x349404b444382f6 0x22413d8183088e) (w 0x1f5c2218537075e 0x1fda044cdcb0f0a 0x4f464185b70162 0x154c2a8837b07a6))))) (q (q (q (q (w 0xdac3ef87870a6e 0xe6439a864507da 0x154a04bcd851b96 0x8404b817b0706) (w 0x1d3c3d384fb1b0a 0xec45ae81bb0112 0xb2c2f08645000e 0xe641d683ab051a)) (q (w 0x171c2b68dcb0592 0x372c16585f90792 0xeac14683ad0ada 0xf242e382c90732) (w 0x5ec0c183ae8113 0x15541e9813c812f 0x1552165c15f0682 0x361422383838992))) (q (q (w 0x1f9c219864a8887 0x1a5c0d58b8e8867 0x155426684cb07a6 0x15b429282cb0aa6) (w 0x6ac09e42cb8b8e 0x132c1e98697171e 0x1bdc1a185530aaa 0x1e1c16581dd0df2)) (q (w 0xfcc2b68dcb0866 0xf241c085c70886 0xdec20142cb8592 0x77429186c10dfe) (w 0xb2c0bd81830302 0x15b46e5808907e6 0xeac1468007075a 0xf242e382c90732)))) (q (q (q (w 0x1e3460d8a628113 0x5ec04b81dd09c6 0x11c1ec82170aaa 0x80c2e58595039e) (w 0x2240df817904ea 0x15b42e38dcb0792 0xb241d883ab0732 0x134c26685508113)) (q (w 0x6ac64181da839f 0x13442658550842f 0x5ec383889a851b 0x1afc27d85570aa2) (w 0x1e9c0e783f70d72 0x347c6178402839f 0x17e42f18b5d045a 0x85c34b828d07ee))) (q (q (w 0xf5454785990762 0x2242cb83d3039e 0xe641d683ab000e 0x171c2b68dcb0592) (w 0x347c45d8402842f 0x17e42f18b5d045a 0x119c1fb80b1045b 0x8b2058c56d051a)) (q (w 0xe0c2ab422d8ada 0x5ec0c1836a851b 0x2bc11683ef051a 0x2c434b81ab0e6a) (w 0x85c3c487870f16 0xeb41cc8dcb039e 0x166400383b10756 0x165c1ea8a8f07a6)))))) (q (q (q (q (q (w 0x171c164856d0112 0x1cf40dd81da800f 0xeba057c60b154a 0x25c1c38c9d04f6) (w 0x17e45ae81bb03b6 0x2bc27d87d30832 0x1e1404b8557051a 0xf4c1ea8a8f000e)) (q (w 0x372c04485970b32 0xeb41cc856d0b8e 0x1baa003c2c90756 0x171c003826b0ada) (w 0x16643228536800f 0x2d740dd81db15e6 0xfb43ef84310bf2 0x171c6e5836b0f0e))) (q (q (w 0x171c36340898ada 0x17e430683f6815f 0x11a406b88be8163 0x215c25c88588357) (w 0x210c69b889c839f 0x2ae461a4217913e 0x216435882ef056e 0xcd410b813110ae)) (q (w 0x14fc38e85e88263 0xd0c23488650d52 0x215c42c81cf10c2 0x3f20e7c335108e) (w 0x292c5f342178686 0x1e52116c21711d2 0x283c25689870d3e 0xa3625e86a90a7e)))) (q (q (q (w 0x237419b80f711f1 0xcd4116828d12fe 0x8b60cf8131039e 0x223414683431155) (w 0x4c40e7822d113e 0x10da098c335033e 0x223c28487230d9e 0x11a4525833d1152)) (q (w 0x227428e88ab0972 0x70434241cf8aee 0x30e41268d87061a 0x1254283855b0a16) (w 0x36c07f81130176 0xafc5078a1b0a72 0x15dc35188e70d62 0x3fe23484b90456))) (q (q (w 0x1a6444a82ad1435 0x36c49284948383 0x1ac45078a1b0aba 0x11a407f872311ce) (w 0x26c207fc4b90382 0x3fe0cf80ff0632 0x142450d82ad1191 0x3fc46689030d62)) (q (w 0xcf43ce819f0972 0xcd400385771496 0x1c0e7821701fa 0x283a07fc27d04ce) (w 0x1b2441b41c18972 0x261c44e80390e3a 0x3fc354853f0382 0x9f4003819f0456))))) (q (q (q (q (w 0x10d44ca4039866a 0x3fe36a86c911f2 0x265402782b70605 0x189c45b41cf8456) (w 0x33642cc81c9039e 0x1c3429d86390ca2 0x73e38e856d0e1e 0x23e418c804f1329)) (q (w 0x73c35581b3066e 0x1c2e3822b01fe 0xcf42f540ff866a 0x227c07f89971496) (w 0x4c401c899312fe 0x2bac1c3838104fa 0x27141c34039800e 0xa9446140398072))) (q (q (w 0x3fe2b68dcb08ee 0x19cc0dd84490d59 0x9f43008b5d1c0a 0x15b40578af30b8e) (w 0x6ec30986ac8263 0x26c449f860b154a 0x372c1c38ac504f6 0x171c2b680af15e6)) (q (w 0x398a0d9c03915d6 0xbbc41241cf8df2 0x239445380190a12 0x3fc0e680070366) (w 0xe457581310b8e 0x239c5cd81ce8033 0x2cdc38e8723136a 0xe6435681a30032)))) (q (q (q (w 0x214c52085ef074e 0xf142cb800716ba 0x2bac579856d015e 0x9ec13383810072) (w 0x1ab200cc5c7070e 0x640dd82331c0a 0x2bcc2e3838704f6 0x15b401c80af15d6)) (q (w 0x1b041a386fe8033 0x17e4058864b0a5e 0x372c2cb8b5d0eaa 0x9ac1e2856d0b8e) (w 0x1f043ad87c30732 0x1c13e83ab08a2 0x15b42e385808073 0x321c23083928263))) (q (q (w 0xe643a387490162 0x10c20d9c5f90756 0xe4c254846101ca 0x14bc05840e5878a) (w 0x2d1412481dd0fca 0x17e40d9804b01ca 0x372c2cb8b5d07c2 0x9d41e2856d0b8e)) (q (w 0xeac1cc826b04fa 0xe609880390762 0x1ce402580e1094d 0xe4a025c02b0e92) (w 0xf1426d804b190e 0x12e01583ab0732 0x2c639c80eb06d5 0xf141c984a908c6))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1a0836a81c3 0x1a54231849f0e72 0x1fdc05a84a681d7 0xac02580e101d6) (w 0x2bcc35683c50b2e 0xae2e3856d0732 0x57c0ae85b70f85 0xf843aa80e108a2)) (q (w 0xe641d586ad0056 0x171c6e58af3078a 0x6ec119857d0ada 0x9f413580390386) (w 0x1c2b685c704ea 0x136c23287548057 0x15f41ee81650c1a 0x15b42e38dcb0b2e))) (q (q (w 0x18042be4039878a 0x9440dd80070072 0xf142e3856d0b2e 0xf142e38a8315e6) (w 0x2bc2b685c70b02 0x24c08b40398ada 0x2202025c04507c2 0x2be48b89a70652)) (q (w 0x303a070c4690329 0xc9c03540eb86f2 0x4c65af806a822f 0xdaa0b2c1c506d5) (w 0x2ce403541958f5e 0x28142ba82d48367 0x1c320e2c1d51426 0x33420e6c6d506ba)))) (q (q (q (w 0x2a020e7c3c5183e 0x301210bc2ab069a 0x13cc03b422d89e6 0x17ec681811c80ef) (w 0x24e2119c4cf0c1e 0x1eec3398341000a 0x9f42e68ac506fe 0xee2124c31d0c0a)) (q (w 0xf14345868d166a 0xa36049876e849b 0xe52156c5291c49 0x2c8215fc1990e42) (w 0x139c46442c98b9a 0xb2e19e8b1d13ea 0x19b210dc5730435 0x144bf43038c0a))) (q (q (w 0x20cc270430d90b2 0xca668f81b90d76 0x169a1c1c81512b1 0x174c1c143b18836) (w 0xf264fe806a8707 0x7f61a181fd06fd 0xe8a1e9c00510b9 0x21821ecc017002a)) (q (w 0xa4a201c8510ba2 0x1cbc34485670a7a 0x15c05244338e52 0x15ac2b384bf0a7a) (w 0x195433c8677031e 0xf3418885a700ba 0x1ca41fd82c70c7a 0xf6202ec4fd0db2))))) (q (q (q (q (w 0x23c415c863d0db2 0x256c20a86b7052a 0x168c3cd894f12a2 0x7244ac838312ba) (w 0xa560ea85cf0ba6 0x174c14a865312a1 0x295c1918cb303aa 0xc4658d87b4852b)) (q (w 0x7241c181fd12b9 0x242c0ea85cf0ba6 0x27320fec5d3052a 0xc4442d429593a2) (w 0x193c25187231762 0xf3440a85a712ba 0x174c0e4897512b6 0xc460ea81fd093a))) (q (q (w 0xe0e35b83430df9 0x242c333830f11e1 0x169c4ae86390706 0x7f424e85d3079a) (w 0x7540e488150622 0x269a0feca5712ea 0x340c0ab43118626 0xd3415586bd139a)) (q (w 0x55c2798b1c82af 0xc4e190888082af 0x1a241c1c62500d5 0x1fb423483cc886f) (w 0x132421644438f96 0x30c06c8840888f 0x189c2be81e3074e 0x22dc2f786170c52)))) (q (q (q (w 0x15dc06e83790e46 0x266a061c5af0ada 0x30e0618861173e 0x211c31c81eb0b4d) (w 0x12e41e681350dfa 0xcf45b488430a06 0x11ac18c88490d86 0x18a4313806b03c6)) (q (w 0x218439188b70c2e 0xde42bb80c312ae 0x3072061c0dd0a12 0x186c0fb41358e46) (w 0x78e3e2858708d6 0xcb442489b900d5 0x217409a88610632 0x211c06e85090186))) (q (q (w 0x30c42e837903c6 0x1734336863f01ba 0x18bc035827d10a2 0x217409a88610bde) (w 0x161c06e85090186 0x370a061c0c310ba 0x114c342856704ce 0x22d443041e38e46)) (q (w 0x1424196806b03c6 0x18e437f851f16c6 0x37419e86b50dfa 0x1ba406186cf1092) (w 0x9ec11740c38186 0x2da433e82ab03c7 0x123c06e41f7867a 0x21442e9821c81bb)))))) (q (q (q (q (q (w 0x24e4525885d0bde 0x6843fa8255068e 0x218c5b48c6715d6 0x37606e88430186) (w 0xd0c620831d0e81 0x1adc3fa80dd108e 0x97a06ec0c310c6 0x87635b8d63068a)) (q (w 0x2122117c7410dfd 0x8bc12ac33d0636 0x1fd4426821d1082 0x218c06e806b0d6e) (w 0x1c1c1c340c38186 0x87435b82270372 0x1d4c2eb8d7281bb 0xdfc1c381830a9a))) (q (q (w 0x153437f41b989e6 0x9541c0421d86f6 0x37403581b9043a 0x340c37181a11082) (w 0x1adc06187f5109a 0x2c9c5b340c397c6 0xbbc3ee41b98766 0x1c7429f8710843b)) (q (w 0x8be1e2834e844f 0x9561558337109d 0x101a12fc0c31095 0xc6e5f786fd0392) (w 0x353c11d855f0e05 0xfb43e3418f831e 0x2b46df432d889a 0x2f8c2c9884b109a)))) (q (q (q (w 0xb5c12382d4868b 0x42e086810b0036 0x4362e1801d192d 0x26a21a3c60519f5) (w 0x13ac26487770df6 0x1a2c066842f1306 0x592066c4170ae6 0xd1c066826904ee)) (q (w 0x1b844c7810d048e 0x39c07183c30dc6 0x16743458575105e 0x222c2d989c1140a) (w 0x7542de8dc519a6 0x1aa429f8d00819b 0x39c1e1898f106e 0xb742ce833501b6))) (q (q (w 0x1a4c2b689a9137e 0x1dda0b2c1d50b7a 0x3341a24347833e 0x43413c8116819b) (w 0x16f46e282dd01ce 0x1a4c417893703aa 0x7542de859d0aea 0x16cc4d389171116)) (q (w 0x90c00e81c4822f 0xa0c0ea864119a6 0x45e2de8117080f 0x27040858d47015d) (w 0x2be0ea8a050b66 0x2bc1408327122d 0x754502826900d6 0x2e1a057c5b3134e))))) (q (q (q (q (w 0x1ecc39a83ed0036 0x2bc1e3442f8f5a 0x15d40868247085e 0x167401680e701c6) (w 0x27045028cd31116 0x2be0ea85bd1b8a 0x5945f7831111f9 0x1c8c0ea888b122e)) (q (w 0x16cc4d38117134a 0x45e1a280cd015e 0x146da837d1305 0x39c1e1898f022e) (w 0x28142d9859d01b6 0x7542de82d11382 0x2be1a280cd015e 0xf1c07182710329))) (q (q (w 0x28142ba8031021a 0x3714669888b0b3a 0x3362de81d50486 0x42c08c827108fd) (w 0x38c2ba80490b86 0x270412180cd005a 0x101c5028cd31116 0x288a066c1d50b7a)) (q (w 0x6c303411780de 0x2afa0b2c091157e 0x594085811706f6 0x7542de807b04d2) (w 0x45e12380e3005a 0xfb401e801b17e9 0xf1c3d687b30e6a 0x43412380e3022e)))) (q (q (q (w 0x6e2de81d5005a 0x222c2ce89c10aea 0x16f46e28a0519a6 0x334057857703aa) (w 0x9c0e2403d868a 0x15dc00d816515f2 0x9a403d8049015e 0x434123842f078e)) (q (w 0x38c44585751382 0xf42ce8dc5005a 0x28141a28cd310ee 0x286a00dc1d50b7a) (w 0x9e25d86a9033e 0x1b8c67c84170861 0x245a01ec6e11a06 0x303c61d407b8626))) (q (q (w 0x9c717887c815f 0xfc2066c32110f6 0x3341908889151a 0x2bc36d81110156) (w 0x281406d859d0036 0x222c34581d50b7a 0x1ecc3a588b0815f 0x330433883c70896)) (q (w 0x38e1b28554819b 0x27a010c6110041 0xfa429b8551082e 0x88402683d70042) (w 0x1e443f087450e9a 0xf94037838d0fb6 0x38c3d883c68043 0x60c023c08f008e))))))) (q (q (q (q (q (q (w 0x7410380cd0042 0x11c1fc402184ea 0x41eb8c7a808f 0x1ecc07180ed078e) (w 0xfb43ed87690f06 0x75402383e500de 0x743bf81c6808f 0x11c1bd80970406)) (q (w 0x11e19f834303aa 0x424023803d0041 0x16742d98cd30036 0x754502815b005a) (w 0x15cc2ba868b0d26 0xcfc19b83431116 0x862de89c1015e 0x81c39c8d2506d5))) (q (q (w 0xe346aa4047803a 0x11c141828106f6 0x8408d80e90942 0x56c2ba80af067e) (w 0x222c2ce89c1005a 0x7542de8a0519a6 0xb63a4836a8043 0x1aa023c5bd1381)) (q (w 0x4c44c7400d801a 0x27e2f786210c52 0x27c2d98587131d 0x16741e28954813f) (w 0x3360ea85bd015f 0x22dc1c5845b184d 0x1c8c42d84e715b2 0xf142ce410d8042)))) (q (q (q (w 0x16cc08680cc8223 0x4445af8954819b 0x18842f781d50b7a 0x27c066862900d6) (w 0x2be057898e813f 0x33648981111215 0x22dc1c582a50646 0x16f405782110c42)) (q (w 0x16cc010872303aa 0x2b74337409f813e 0x27e04f83231236 0x7542de811112b5) (w 0x265a04fc09f132a 0xc3c47c8a8d006e 0xcd40cc82f7072a 0x16f400d80211382))) (q (q (w 0x2bac2d68206806f 0x3584057c5bd04ea 0x244c056833f11f2 0x56c4978109006e) (w 0x6c01089c1140a 0x265a01bc5bd03aa 0x1ca438e89130686 0x842de89c1006e)) (q (w 0xdc2d9898e806f 0x21d201bc09f1326 0x16f40ea81110642 0x158c6b0410d806e) (w 0x2b402388f10686 0x44440c89211216 0xdc04f85bd03aa 0xb44584037821a))))) (q (q (q (q (w 0x19c4103808f07ae 0x334018833f0506 0x11c2ce8a0502b6 0x75400d8109006e) (w 0xbdc15f402d8b7a 0x44425086fb12ba 0x1a2c19a80210036 0x2814133802d1116)) (q (w 0x7542ce8207008e 0x40e3408f8b7a 0x1da43c0808f01da 0xa1421f827106d6) (w 0x16cc102820704f2 0xc444585750d26 0x11c2ce8a0502b6 0x16f40ea8109006e))) (q (q (w 0xa1404040018036 0x113445288b08063 0x19b4338860307ae 0x9e43b540818062) (w 0x4240108081011f 0x7542de859d0036 0x601b802d0002 0xb60ea85bd0221)) (q (w 0x1ac4ca83271225 0x242c04780368103 0xa0c13c8081005a 0x2060008037005b) (w 0xf5c45888a51395 0x2042ce80310ce2 0x6c08481d50b7a 0x81a018c0370042)))) (q (q (q (w 0x16f40ea8031005a 0x29aa000c001006e 0x12f4665402d866e 0x12f429f8cca8063) (w 0xde00d80210002 0x6c01080310001 0xcfc0578dfe8063 0x11c00d810903aa)) (q (w 0x1a2c37d8021006e 0x247a040c51f1116 0x1bec4828081061e 0xb740ad888b0d16) (w 0x147c01b804703aa 0x1a4c44540318062 0xbdc094812c8103 0x36c5f7802d0332))) (q (q (w 0xdc04082dd0062 0x8400084bd008e 0xb2000c1d50036 0x7545f7801b9b4e) (w 0x1a5a010c2ab1556 0x147c22d8cd50b22 0x1c7411387111226 0xcac03540318c72)) (q (w 0xc448d8aa9006f 0xcd435e802110de 0x41558add1556 0xa4c5548884808f) (w 0xc7c15f854100d6 0x1c8417b83210e22 0x431c8021008e 0x11e1558aab066a)))))) (q (q (q (q (q (w 0x16468f86331181 0x2104073887c8103 0x1c4429f8325011f 0xc448d409f8e42) (w 0x2222018c639013e 0x1ac018802d064a 0x1af419a82ab0102 0x1a5c2ba810a8063)) (q (w 0x90c630845d0022 0x18ec0ea85bd10ca 0x27c62340118002 0x301c554806b0022) (w 0x431c80470062 0xb745f7893515ba 0x2aac1a5833503aa 0xb4435e8c150556))) (q (q (w 0x1aa429f84b08023 0x244448984690972 0x36c073809f0063 0x212a023caa900d6) (w 0x2aa40358047013e 0x164c42540478c72 0x17cc13b81dc8103 0xc404f806b1a3e)) (q (w 0x11c0408dc501ce 0x2fbc49a8add0c72 0x2aac1a5833517e6 0x75415582dd01b6) (w 0xc616886bd182a 0x2574192826900d5 0x219401688890b7a 0x2fbc00085bd0062)))) (q (q (q (w 0xaac55581d505ba 0x4416886bd182a 0xb446f898a8063 0x27402a404797de) (w 0x142c06a856b0256 0x12fc4144055897e 0x30c204ec38b0332 0xec48d82070656)) (q (w 0x64c02a812b0e3a 0x244443780d3097e 0xb7406d81f9013a 0x4401880470556) (w 0x7545558add0b7a 0x2fc2c740118556 0x24743648719116e 0x7e4168809d1222))) (q (q (w 0x1c9c390891c8063 0x2654668895a808f 0x14ec018851f0646 0x1c4429f82dd01b6) (w 0x7545f78011008e 0xcd4000863915ba 0x242a02ac2ab1556 0x14fc02a891319a2)) (q (w 0x1c4428f853b0062 0x2b740008639008e 0x36c555833517de 0x440ea82ab05ba) (w 0xc4469802c8063 0xaac55581d517de 0x161443140318022 0x1b2441b891280ab))))) (q (q (q (q (w 0xb448e80e7008e 0x152016c3351096 0x11c388853f0646 0x234c15582dd17de) (w 0x18e40088031005a 0xb745f78add0002 0xaac555833503aa 0x199400e82908023)) (q (w 0x754121855519b6 0x81c1988c30805b 0x241c437802d021e 0xc60ea871b17ae) (w 0x221c3ae84f31701 0x198c03585510656 0x11e31d82790cca 0x1e64023893f03fd))) (q (q (w 0x1bc1d78207040a 0x7542de817f021e 0x1d5c3fb40478002 0xd2c15583490862) (w 0x10c48782d680ab 0x26c42758054813b 0x2fcc49a8001005a 0xb740738dc505a2)) (q (w 0x274200855303aa 0x16f41558aab0022 0xe6c1cf859a80ab 0x15427889b0813f) (w 0x1c7c0238553005a 0x2b7400080310156 0x2fcc16e8bef126a 0xaac555834b05a2)))) (q (q (q (w 0x7546e285bd013e 0x337c07140318022 0x1f6c3ae86610cc6 0xebc1f2822d07ee) (w 0x265431d82430d7a 0x244c38f871b1326 0x67c25b40558b7a 0x15435487150d3e)) (q (w 0x431c80310a3e 0x2fcc5f7893515ba 0x2aac1a5833505a2 0x39c2de809f01b6) (w 0x440ea82ab05ba 0x1b142f083748063 0xebc0ee876d07e6 0xd2c155809d005a))) (q (q (w 0x23a016c1d5013e 0x1ac36485150662 0x7fc32f8279008e 0xebc10382050f32) (w 0xb40bf810f00de 0x371401887110a3e 0x24d456e80010c72 0xb445f982dd17de)) (q (w 0xaac555834b066a 0x16f40ea809f0022 0xb456e8080805b 0xaac5558bef0036) (w 0x14dc145401b83aa 0x1da43b383e50fb2 0x2b845db84831c0e 0x2b745bd80aa805b)))))))) (q (q (q (q (q (q (q (w 0x46c43a40318022 0x2fcc43d802710fa 0xaac16e80db05a2 0xc842de81d5013e) (w 0x4400d80210062 0xc843bd88868043 0x4401883230042 0x861d084968023)) (q (w 0xb3a013c2b71a51 0x31a018c8b906a2 0x2392023c74102be 0x34c01840558512) (w 0x7dc4d9403185f2 0x315418b852b1202 0x261c41a85270656 0x2060188861000a))) (q (q (w 0x27625c853f0ac9 0x261c06c808100a9 0x2184190891b000a 0x13a018c8850062) (w 0xa448d404f862a 0x16e202ac987000a 0x9bc10440818ef6 0x1d242ab8097009a)) (q (w 0x1ee42bd83b507ee 0x2ca467c86330432 0xf9c0dc8b2b0dce 0x2044d840af89e2) (w 0x269423a8c548103 0x78205fc031114e 0x8d42de81fd0352 0x882066c2090402)))) (q (q (q (w 0x8e2071c231139a 0x3340db80e313a2 0x614031808b010e 0x10ac1fa87750f22) (w 0x347c319878702a6 0x2da43a8805915d6 0x2fc714806b0a3a 0x229c49f80291236)) (q (w 0x388c04089b10062 0x1aa014c98700aa 0x18ac0354055852e 0x21e30c806a8103) (w 0x1aa05fc22b0665 0x8ac11440cd8c62 0x42e115863681db 0x1aa086c61d00d5))) (q (q (w 0x8ac31a4111847e 0x16e02d806a822f 0x30c2094ca5d00d5 0x2a74035412b8456) (w 0x4c643c806a825b 0x1aa0b2cb9100d5 0x8ac0ac417f943e 0x60e111806a82b3)) (q (w 0x2520cac22b0a31 0x1e9403540958456 0x6a6450806a8333 0x1302035c28f00d5) (w 0x8ac02e41b98456 0x4c6098858680bb 0x206a0e2c3d3122d 0x78600a81c7830e))))) (q (q (q (q (w 0x211a0fbc1c51305 0x7f646788db000a 0x229a0f0c01703c1 0x144a741ff8062) (w 0x144c4420190a2 0x754468422190c6 0xca2111c09f1126 0x4fc0a642298e0e)) (q (w 0x19ec6d98022827f 0x50622981408457 0xc8448f8aeb006d 0x8b644480fd1156) (w 0x139c118c3a70601 0x143c2808da0846b 0x14e426142399112 0x4fa11fc56b0ace))) (q (q (w 0xe9c6fa40cf819e 0x4fe25c881f0ad6 0x17434383d10135 0xe0c4828293058e) (w 0x159c21985f10a7a 0xe9c1f1843d0126 0x10546ca846b0932 0x366c08a8d9f0176)) (q (w 0x174c09f899701ce 0x1ca407e88ab0092 0x8b40ba883d06f2 0x32cc4c5895d0472) (w 0x251c056825880bb 0x174444891f0127 0x16a02ecad7136a 0x20c067820704ea)))) (q (q (q (w 0x1ccc2108c030392 0x203c2d186550fd2 0xf142d585a10f6e 0x25742e988c9132e) (w 0xe9c1ef80d90786 0x364202dc95d0ba6 0x93c34181dd0926 0x2da468f82070f9a)) (q (w 0x1240d1800d04ea 0x11ac23687e90ba6 0x207c4cb80d90932 0x3f4455804900b6) (w 0x197c0be81771112 0x8b40ba8947107a 0x257411c8ad7136a 0x1744748cb31316))) (q (q (w 0xda006c889118a 0x22ac4d4888908ea 0x2b5c4da800d01fa 0x8b40c088d6801b) (w 0xa44365400d801a 0x1762d8887480b7 0x15f434b84790dc9 0x33e2d7856d0c16)) (q (w 0xd7c176829f00c9 0x188c29d82e880cb 0xe542a3818f0476 0x150429a41158e42) (w 0x2ebc44081150526 0x1aac1af806510ce 0x3ac44382ed108a 0x6c1f840658e42)))))) (q (q (q (q (q (w 0xbb417b886710d6 0x21f200dc37905ea 0x8ec28f853f16aa 0xa7c15f85471082) (w 0x6c1f8801110ce 0x194435411586f2 0x2202032c76b022a 0xaac4338069019e)) (q (w 0x21ac35e876b0022 0xd8c1af886d0336 0x221c00d806506ba 0xfc200dc72101d6) (w 0x1dac3028065939a 0x2214075888706f2 0x3584436401b8036 0x33e305848880d3))) (q (q (w 0x1dac37381158bde 0x6c075888709e2 0x2744440401b9112 0x221c08a876a831f) (w 0x2734443419b81d6 0xde41f8819b01d6 0x221c0d0801a845b 0x21aa00dc19b01d6)) (q (w 0xcd419b887d1586 0x15c434b84ab08b6 0x21bc002884110e2 0x3041ed40eb8036) (w 0x1cec2fb87631102 0x17bc43887f90f42 0xdc2060c4ed09ea 0x12120cdc3a7076a)))) (q (q (q (w 0xbc4060819b177e 0x1a5415882ab10d6 0x210464080eb0552 0x13b427a85ef000a) (w 0x21bc36e8d6110da 0x99424240c18036 0x2bdc05683a710d6 0x304348856d1102)) (q (w 0x21b4002884110e2 0x30600d886f1ac2 0x302075c15d018d 0xdca060c5ef019e) (w 0x1c740238335106e 0x1fe4119831d05b6 0xa94444800510e2 0x11e00d886f08ee))) (q (q (w 0x33e37186bd00d1 0x2222060c0c1022a 0x45628f853f189e 0x1a3c35a80471109) (w 0x18cc02c8d1f0492 0x12bc06d8d610dc2 0x12f443887f9022a 0x21b40cf80051082)) (q (w 0x21bc0608875139a 0xa9444440478036 0x67c023886b0582 0x21bc002884108ee) (w 0x1ae406340478036 0x1b84319815d09ea 0x38bc6688b250dce 0xa94060887110ea))))) (q (q (q (q (w 0x21f400d886f08ee 0x3042674047808e 0x9bc6e64047808e 0xebc19c829a80b3) (w 0xadc5ff8c53010a 0x33e45ec83ae810b 0x22643fc808510ce 0x2ec2fa8458810b)) (q (w 0x352c43e80db0392 0x6dc56182e505c6 0x167c19a81bf037a 0xbc415b87f916d2) (w 0x6c43780051082 0x33e45ec8bff0b7a 0x21b444c86ab10ce 0x11dc15288890632))) (q (q (w 0x21bc4358047110e 0x86c1fb40c18036 0x2f945db82a1110a 0x352c07a80bb035e) (w 0x3045ff80b908b6 0x21b416f8871010a 0x1442082f10632 0x21bc23b82a51112)) (q (w 0x21ac02388870036 0x3061788438810b 0x484019851f1cb9 0x290c6a580a301b6) (w 0x14406081af05f6 0x2e40138c53031a 0xadc35582df08ee 0x21bc002884105e2)))) (q (q (q (w 0x221c38c886b0036 0x308c6a54027808e 0x116c1c981cf0ae6 0x21d40cf82c110fa) (w 0x1c6401388670b7a 0x210443586ab010a 0x11c44382df000a 0x21bc23b82a51112)) (q (w 0xc6444340278036 0x95c07f8874810b 0x220c328888110fa 0xba44dc88850b0e) (w 0xc6427f850d10da 0x9c16f8bff0de2 0x11dc15288890e32 0x11c443801b10de))) (q (q (w 0x197c02e8a528147 0x28c2f78047110e 0xa1c0a8870480bb 0xaac33e82db0702) (w 0x2a1c051c7f9066e 0x1402e888504e6 0x21bc0138047110e 0x11c042405d8036)) (q (w 0x1aa443e40c190da 0xcd42b0811b00ce 0xa0c612863b1162 0x14438800103aa) (w 0x2224023888705be 0x1d241f68477054a 0x9cc3fc807f06d6 0x9c02e8c9d0b6a))))))) (q (w 0x83a033c01b10de 0x1fe13381c905f2 0xcdc155867d05b2 0x221403388670182) (w 0x21bc01380051082 0x678036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(1,69827377668161),(2,5704785945),(3,3800484196077745479725),(6,139654150995993),(7,7969961829219655180343),(8,56628808704041),(9,9297978736455878959163),(10,128657491853459),(11,128657491853475),(12,31133566426178101128306720),(13,106113341907029),(14,468400752277372933),(15,34155881024748771803996166),(16,7969952822022749978770),(17,1783494180170465346),(19,85768819875894),(20,16107864176),(21,255046176679795873351557554192),(22,20937308555150637809678441499974598662),(24,16107511920),(25,9445732883617782431840),(26,990910679573102745),(27,1286188),(28,31133566489232894897692717),(30,20771662150583563232802956914597281798),(35,85770296418389),(37,3837251568588969656337),(38,9740205143287027277828),(39,631425589262081693453235265561),(41,1026937271796539457),(42,132503030800428),(43,11275534473),(44,3837386673830488252424),(45,77831448404302908769108419226746253202214224803184644),(46,85768819966037),(47,864792295807197286),(48,237704134874942676425110585350),(50,8389492800),(51,131951865159765),(52,10469457964),(53,77380144857966262831267884),(54,9408965510002616615008),(55,1823983139865886726),(56,4612194980717128228937),(57,1148555358363099314),(59,68725986926637),(60,3984965150914137309189),(61,15301640256),(62,1144019871287689398),(63,92919000604711),(64,132507057627180),(65,11678236816),(66,12550635644),(67,132507057872940),(68,9409543107272468118957954156567456266584131354640),(71,963856092365250583),(73,9371653123863571079223),(74,77078318979193804777955353),(75,14462684238689358585862),(76,75566940523918666772398258),(77,135254897287346),(78,77380661285723988869513312),(79,57181517406246),(80,20937876475001057692959566288476381200),(81,386271447953510387610009583640),(82,62870636657588969543925896),(84,83420383000362343303684118),(85,1135012665723715625),(86,562986241667588151),(87,170159794762030912541204697341372183805958),(88,14456693229382109350876470473903882244),(90,3800421132487614685207),(91,117658147291287),(92,100616656592982),(94,1139541012483276900),(95,1135012671697158189),(97,83571407069208),(100,9408663729242681507942),(101,990910679572750483),(102,130307497500716),(103,85770296328236),(110,38388006895668355785924614),(111,138546787524713),(112,7933059288241168408631),(113,737850046256866534952769200162),(114,144296839291685566582711240661426665291782),(117,311992929976338370547667189783),(118,1053944579064422445),(119,10256777044239291973655),(120,77380660758732454326886425),(122,12349284499),(123,117110539100313),(124,534855083523274103454310801556),(126,17047036030),(128,828762948092764262),(129,100066363891861),(130,140202028228765),(131,963870386419859607),(133,9298226494919463764013),(134,130307900350508),(136,15906250796),(139,9298240007368015970349),(142,2150175605558333572413412574863366),(143,7010586996361904955494),(145,292766415063457833),(147,3837386676579804274711),(148,1085468676608557100),(149,864753254150807593),(150,125908377247788),(151,3800484178484351311913),(152,125908712448044),(153,37783101124391132622823449),(154,9335178533710396620896),(155,1134976933407760425),(158,727940178971584252433408524322),(159,5192841617139735033746291780296712),(160,9445818459157326856288),(161,139650258903166),(162,119859250946199),(165,6789162963200228384807),(167,549493036112338963),(171,4686035998006391038007),(172,8412580081103282741285),(177,1135039056016220225),(178,1085497816954929196),(179,69827377897517),(180,100616656568422),(181,563003834994483255),(188,481942341511651369),(191,15772459052),(193,1058443780108345388),(195,89070240276505),(196,257520544789322773185970839576),(197,95668317429856),(198,95668317397088),(199,10469875812),(200,990909026882715794),(201,88521223381088),(202,1026922978011217965),(203,14228119617),(204,77077913403030162427617324),(206,140204511477943),(207,1630311),(208,8523849836),(211,309519165813050287986357674017),(212,1085468126852464684),(213,1026938926835900512),(214,9224480051020600803506),(216,100067035119783),(217,132506520682540),(220,5172504729408351405383511922491437),(224,9076798001594171441248),(226,1026926278358106197),(227,89070643593281),(229,16912449594),(230,9445881518900173611195),(237,10846928735012546469922),(238,311994743918519630106273644550),(239,1026938926835900564),(240,1053962173263577153),(241,20771459224965865135453937518269235206),(242,92919941062758),(244,529898487662894661182866251861),(245,100616656707686),(246,100616522457190),(247,77075810226508333615022182),(248,819750800968704162),(249,1139496471994294327),(250,819750800968704103),(251,1026937276159164516),(253,571991241227903023),(254,954868686333870134),(255,16107044904),(256,116558433681473),(261,65288230010875998232559764),(262,1134976933407760447),(264,16980599013),(265,9298185902041624010837),(266,77380144776890474221011040),(267,69822948237354),(268,14610384314612012646466),(270,100616656584806),(272,1135023664531472449),(273,819747498138329155),(274,135253218680934),(275,9408924975958381281376),(276,20771154991298596985750088392980570118),(277,1783494178694242370),(278,1581212),(279,495452590638293065),(280,8117526742725649244229),(281,309514329408714489326117167110),(282,7858997603914000080965),(283,633902378359595188225049870480),(286,33249297426088228964196377),(287,633891799114822287118694547552),(293,139098690347059),(294,4538362960727824130103),(298,37783064226396087712546822),(301,1085497817693896828),(302,3800484182881995169835),(303,105563317854232),(304,69825297129531),(313,62126769496111),(324,12282306708),(326,468414498118836241),(330,15368953915),(332,486444290798067748),(334,311979932621640291905047756806),(337,1148557009375182950),(338,116556756066369),(339,1015875),(342,436896998114189343),(343,85770430505015),(346,14757656497436265562130),(353,968374535467466848),(354,619041354936859388411511070823),(356,508966138030923824),(357,532378597653416268904719147033),(358,468430992672546863),(361,423386197956943923),(362,163424709612943488351884935172),(363,257510570782376071020819980296),(367,139105065934913),(368,1108016364579504230),(371,3837386685926861209608),(372,128657491853468),(382,1144045712696524903),(383,4686036000755170156603),(384,8117526766915173908577),(385,4612194985665400012845),(386,4501424438782214946858),(387,9335137999115062558876),(388,463926292661215268),(390,963886878691082305),(397,609126345842500509350536634423),(398,35737819275309),(406,237708971094869592689223008262),(419,1148536116774494304),(423,60480052568134),(427,158475367750253137817556353030),(428,311980235037580650697946431494),(429,4169419077002918731817),(432,31133492715769044853112836),(433,140200686117008),(436,1126035160867201187),(437,1783450743219552262),(443,72846599040244785240850534),(449,132507057823788),(453,1736788),(454,1751925545827958790),(457,463922444504809545),(459,10872832067),(464,13221773458),(465,13355991186),(466,14161297554),(471,1765436344710070278),(472,1148550409419538534),(475,11953868503918762827780),(476,463924643527991334),(477,11953940565911115702276),(479,14228750533),(480,15302492357),(484,16175112236),(485,1148557009375559900),(486,1753287),(487,10469998636),(492,128657491853511),(498,1805968741356404742),(499,68726658211932),(501,14610114065644726198278),(502,1841997538375368710),(503,1837526928123854914),(504,524346),(506,1824016129241743426),(507,1769972933713297474),(511,1135035763789889620),(513,1080947480499396632),(514,3984951630217771065385),(516,140200551833744),(517,12885426234),(522,1085496168426414285),(524,1806001730732261442),(525,140203907735654),(526,9445818464106203160752),(530,15302434957),(532,15369609357),(534,32040076413534074370097218),(536,262470491963644309505084358662),(538,68726255214637),(539,9445818459157528182828),(541,990910129816936596),(544,1108016357062533159),(545,1126017017113288806),(547,32040076422542922892279874),(551,12396716465226405969936),(553,132505178579040),(554,132505178087520),(555,114912656490593),(567,563007134804320297),(568,16107503721),(569,137455464046739),(570,68726255099945),(573,2211032737889233837254991509766148),(574,3837377677628765667349),(580,15838969956),(581,1130529414847176891),(585,215421515808933400127878594564),(593,69825498636343),(601,563007134804508717),(602,1153061708111528038),(604,119311441764448),(606,119311441272928),(607,119311307055200),(610,119311374155873),(615,68726725288021),(618,68726255484973),(621,32039744327097051387052036),(622,138546988474418),(623,1004359347591594057),(628,436899197338927172),(636,163424709428498568361369796612),(638,121510733455456),(640,121510732996704),(643,121510330736736),(644,139103053717600),(645,121510330343520),(648,139103052759124),(649,999917878962176150),(650,9445881521099197046974),(653,180759195041015678651917811721),(654,1080956273908129837),(656,391858252256043027),(665,15052975561944064507934),(669,140202699612256),(671,140202699579488),(672,140202699120736),(674,391848905669009433),(675,72844901930778955745706080),(676,1157564759123951713),(677,130306959990909),(684,122610379333728),(685,122610379268192),(688,15053020599040051159106),(690,9445732885817342558304),(691,9445732885816805687392),(692,1157563658807017569),(720,135255903748198),(722,135255903486054),(723,130855172620390),(724,1108016363505762406),(725,16577388646),(728,486445391383535689),(729,495452590638030889),(731,118779397026608461018873860),(735,69822679621663),(737,3800358068347996520473),(748,2535541380773754514860421666775046),(767,16912900220),(777,2535556246633138598861260141641734),(783,571992890495311913),(793,8389353557),(798,1126018118638256230),(800,4169432591648816554031),(801,88860733674069567843188776),(804,12550865044),(805,13503584177088541573166),(806,13503584176538450182190),(809,16577650790),(810,132507191599206),(812,140203773485158),(813,140203772993638),(814,17114783846),(819,69826370822199),(820,1134975280180879415),(830,35738087776304),(831,463903200232415267),(846,572019281995743270),(851,140203907399782),(855,11275149415),(857,9408924974857393143910),(875,12953288762),(886,1135007169977524287),(890,4169459613798752591917),(898,29015916919841163460083718),(899,15089873537195483340806),(900,633902378027450193965175087200),(904,1153061708313116862),(905,171519927288423037495257033114416967073817),(908,141304359002208),(910,141304358903904),(912,141304358510688),(913,141304224686176),(914,117110337642592),(916,141303418986592),(917,4169450606597618663441),(920,3837386685926659637270),(921,14295916706),(923,563017030879158357),(924,14647012050793696116740),(927,277313379838514095941922979846),(928,29017724844893168734502918),(929,14462540113055049785350),(932,3252489),(937,2576128490155725788161253572739078),(940,38388006891177951573327917),(942,68726725288027),(943,65592084716189600811827259),(944,3252501),(946,1148550407473356902),(947,3252503),(949,1581100),(953,3350811),(955,1148536116775272544),(958,3837170491702391414819),(963,3252519),(966,3219755),(967,990910679573217442),(969,9445881521099397914726),(971,68727060734029),(973,1108018015256232038),(976,262470491963644302907209203716),(977,15053106174029839482925),(980,3252549),(981,4990069520628943759026617751773220),(989,309519165813050287987498549293),(990,262470492258837264976979705860),(991,9445881521099398430822),(994,137453047832678),(998,3837138964855463813125),(999,1126017018992451753),(1002,68726255427661),(1006,828762948092756070),(1009,9408924949568222445664),(1014,108863933456486),(1015,15302287460),(1016,10872914066),(1017,7010591510958326489190),(1021,117658617004118),(1023,855784546461098086),(1024,824256599686299750),(1025,120960709206169),(1027,1108016361559580774),(1029,59846514003333861282865177),(1031,1108018015256494182),(1032,132506520862933),(1033,105563989098560),(1034,140203907137638),(1035,572004985391734809),(1038,77380661420846271743967328),(1039,990910129817288800),(1040,138549337931900),(1041,1108016363505238055),(1045,9445818464105330450590),(1046,1053962173263904832),(1048,64987621946024667106189460),(1053,9445881521099398168678),(1055,4686036000755170156599),(1066,360328107062009881),(1069,1153060609002873052),(1071,328785315336847385),(1076,60480052568102),(1081,495452590436966473),(1087,68727060865083),(1089,1148550411902967904),(1100,53330676506655),(1110,74357387474467635791880370),(1111,9408979014205973307488),(1112,5354835941247647345186498911862800),(1113,508960090381361169),(1115,9445872513899808071776),(1116,11342651539),(1118,454914145604149284),(1121,311992325771710000214114377734),(1122,139648513851456),(1123,436884901674221599),(1124,990910129816895584),(1125,68727060865092),(1132,139103590121584),(1137,1107955334167093303),(1146,508960088569258009),(1169,16845856894),(1174,1130524467246309524),(1182,1876180),(1184,4169450606598088564781),(1190,837769594772398143),(1210,16106987561),(1237,128657491853384),(1243,62126769553453),(1244,508942495980642349),(1246,391858252256043033),(1247,54429986775078),(1254,8389492795),(1258,97867877523604),(1261,16980517093),(1266,3984965149814423920681),(1270,117110337847449),(1271,14295687321),(1273,101167016419481),(1274,53330676531225),(1277,8892159398779313922193),(1280,14832083052),(1281,15906611325),(1283,589882),(1292,14161477780),(1302,563005484933226569),(1303,1139541013222342768),(1308,4989928379747691700921602983436329),(1309,990912329042010260),(1315,8389361723),(1317,69827377799213),(1320,10469843045),(1322,1153061709319864540),(1323,15301681193),(1332,138546787459173),(1337,549474892626976794),(1338,4169401049959085973529),(1342,69822948237334),(1346,51682885672982),(1347,16979820602),(1349,4169450606599229415441),(1351,3726571101399275610120),(1352,10469908585),(1353,69823350890544),(1354,10805059646),(1357,68727664943205),(1363,3691397127),(1364,68727060521005),(1369,4612172464368527310884),(1371,11275305000),(1377,118210252169369),(1378,62126769414176),(1379,85764658634761),(1381,3837377677625946873861),(1386,50583374045252),(1390,463906499706937385),(1392,50583374045204),(1394,35738087776294),(1396,887266306096152584),(1397,35737148137504),(1399,92366560567303),(1400,1031443625975152818),(1401,463926292795432998),(1402,391847256133091353),(1407,328789163828871193),(1409,972894630655230105),(1416,54432134520902),(1417,69827377741886),(1422,8523849820),(1424,4169450606599229481008),(1427,67626139820100),(1431,83019436843090),(1438,92366023991336),(1444,69827377856604),(1445,9445881518900375281854),(1454,59380540940324),(1455,486445391383207977),(1456,1053962173263855674),(1460,35738289020969),(1462,137455463973027),(1465,138550478782588),(1472,47152018080079915230937104),(1473,138002401026172),(1474,4169292949822187536409),(1481,572024230469492798),(1483,69823350923312),(1485,1135008819244875816),(1487,572019281995767867),(1489,1053962173263822902),(1492,572010484829003835),(1501,572024230469492830),(1502,4169450602749327966249),(1504,1053962173263708200),(1505,572024229194113083),(1506,100616656592968),(1508,3984965149814021595204),(1515,1157564200911765568),(1516,35738087710761),(1521,10201563160),(1525,62126769381408),(1526,727940178934492593807220350984),(1527,69822948237350),(1532,508942496181854240),(1533,14905536726140376105006),(1534,959355791273533464),(1535,2072620),(1536,6174711875),(1537,1053968221517553861),(1539,563017031214604365),(1540,468400752277348360),(1541,4161200135),(1543,2072640),(1544,2147688455),(1546,100063745957947),(1549,571992890763747369),(1554,62126769553449),(1559,53330676416537),(1561,71335072429967475556556808),(1564,1135035763589218428),(1565,16912449600),(1567,1153061708313092311),(1575,572025878461554743),(1580,69827377766485),(1582,35736879570961),(1588,8412688192240398573716),(1590,436884901003075609),(1591,486447590608248900),(1596,3800484190580187258921),(1598,499956736397221924),(1599,391847256132993049),(1605,9076761955202013356184),(1608,137997233012798),(1610,436884902143959057),(1614,53330676473887),(1615,1135009372893569078),(1618,990910679572963476),(1622,1026939476592181396),(1624,572019279445549097),(1625,1876053),(1627,436884902143983641),(1628,8321974316),(1630,990910679573217433),(1631,18777536198219675247296524111740862470),(1635,15301681255),(1636,4058752127208035762198),(1638,14832099453),(1640,463922444504834121),(1641,60480119693379),(1649,14832083066),(1651,8389533803),(1653,990909030103941189),(1660,53330676359185),(1665,8389402715),(1669,3800421139085892444185),(1670,391851654649405465),(1673,3800421132487614578713),(1677,9261296970277639069883),(1679,8389484589),(1693,8389484645),(1695,51133398310982),(1696,14362312790),(1699,3578997148809330630676),(1701,12282175636),(1709,1466422),(1711,572025879736934462),(1712,1531948),(1713,572024229798092847),(1722,117110270664857),(1724,101166412513432),(1728,15368970365),(1732,828762948092846232),(1735,508967238280421393),(1740,128657693253756),(1743,16175161573),(1745,702597280158924841),(1748,102266796236867),(1749,12550602776),(1751,139098690936955),(1758,1153054011731583152),(1759,10201022488),(1763,15905841277),(1764,11274649640),(1768,3837341646082565283910),(1774,4169459609948582846505),(1777,828762948092846216),(1778,1026939476591673491),(1783,1053967671761666148),(1790,57177826205703),(1793,1108014715043799218),(1794,59380608049219),(1797,31435650401693764931584017),(1800,14361993223),(1811,391847256401567769),(1814,6308945927),(1815,85768819892295),(1818,3726571101399275610137),(1821,139101039239209),(1822,11274764328),(1823,38387564205356127529476141),(1826,9298122853297181958209),(1832,47833453600787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc002807f1081 0x92c16c407f8036 0x11c443837f00fe 0x1fe00d886f004e) (w 0x11c44381f3004d 0x1fe03f801b10de 0x3061bf82751ac1 0x1a5a063cadd1b45)) (q (w 0x177c2ee845b05a6 0x1c440ee887d0a3e 0x31c19a833f0a2a 0x219c0008cf90c72) (w 0x19c32f871700fe 0x2224013805d193a 0xb7c23b87f9054a 0x6c4378047110e))) (q (q (w 0x1fc471d811e8037 0xbc46078d4b01ea 0x303c00288410036 0x1fc40f481b8804f) (w 0x7ac05c80fb01e6 0x1d401388671002 0x6c15b82f103de 0x1442086db079e)) (q (w 0x11dc60782a51112 0x22140e48814804f 0xcdc15589b905b2 0x21b400d802710d6) (w 0xa9444486db079e 0x9e18c8477181e 0x21f2023c06f17f5 0x19743298889055e)))) (q (q (q (w 0x89c119886a80bb 0x106c35383cd1586 0x2da415283351112 0x11dc43887f90792) (w 0x210401388870036 0x140574067800a 0x2a542b2406f8b92 0x89c25e853f066a)) (q (w 0x114c035407f8e3a 0x1b4c17485410102 0x106c41d84b50e22 0x107417440818e3a) (w 0x21f461f888300fe 0xa043a08061150a 0x20419a837f04de 0x1fe4037871d0332))) (q (q (w 0x106c002884110e2 0x6c23b80531112 0x19c44085c908de 0x21bc0138887110a) (w 0x19e305829880c3 0x221c3b5806f837e 0x1860308875004e 0x20ec25a86d305d1)) (q (w 0x184659888080ff 0x2be2e9887480c3 0x31e3948dc70d01 0x195437e83350a8d) (w 0x6c06386b70c72 0x221c0308867053e 0x219c17a8885004e 0x9c4438c5900c2))))) (q (q (q (q (w 0xd8c39b8454818f 0x17bc436807f0d7a 0x1acc0e68dbd0d0e 0x222432e841b0e3e) (w 0x9c443829f018e 0x6c442806110ce 0x7ac4fd80c880ff 0x2b41198068818f)) (q (w 0x21c43fc80c710d6 0x9c443801b110a 0x21bc002884105f2 0x326030886700fe) (w 0x20ec11b84550e11 0x21b436a87bf0f26 0x324435871d015a 0xc444865d018e))) (q (q (w 0x9c443887105f2 0x6c442806110ce 0x1fc43780051082 0x197c0b183f08007) (w 0x9c44380031552 0xc55486d680c3 0x363a03fc027110e 0x1fac0c280630c9a)) (q (w 0x10641fa81530ef2 0x339c1bf8387099e 0x181413e86330f2e 0x18c03f886e80c7) (w 0x221c00d887100c2 0xfc200dc003004e 0xc554801b000a 0x63a00dc027110e)))) (q (q (q (w 0xc35e89cd1536 0x6c0348027110e 0x1fcc18584428007 0xc43d801b8572) (w 0x123402e8e02804f 0xae4013864910d6 0x108c32f80bf022e 0xc43d858b0b0e)) (q (w 0x2b40f5886a804f 0x3584088886d041e 0x21bc43886db004e 0x19f443540278b0e) (w 0xc6413e886d00be 0x9c02fc887079e 0x17c437402790de 0x18613e87ba80bf))) (q (q (w 0x2a44001886f10e2 0x2734436406380be 0x17f403180699ac2 0x9e013888100be) (w 0x3584435825510d9 0x1fe41e781a900bf 0x4fa031c88503f2 0x5d408781810e46)) (q (w 0x210404788750702 0xaac16d800310f6 0xec4444407f866e 0x125443e875f079a) (w 0x1fc06b8a190876 0xb640e4879b1b32 0x1b6c02e83370556 0x2204528800310f6)))))) (q (q (q (q (q (w 0xddc2d2407f93b6 0x1fcc0f5880102da 0x1fc43585ab056e 0x18c442886d017e) (w 0x6c013c86f004e 0x210200dc00310f6 0x20fc444804f01ee 0xc64443801b10d6)) (q (w 0x21ec4378871004e 0x173c0d3401b8006 0x1b54114806d110a 0x1fe4549831d1112) (w 0x2bac13a800310e2 0x1eea013cb69066a 0x262027c2750b9e 0x122c248848d0136))) (q (q (w 0x22042c58811059e 0xae4001887b08de 0x16ac0278885015e 0xc64443802710d6) (w 0x2ff2031c00310e2 0x1b606b80d1030e 0xc43d81ed059e 0xadc17182b710de)) (q (w 0xcdc444886b0cba 0x21b45b48335067a 0x6c433886f00c6 0x340c67c843080c7) (w 0x1fe419a833b0102 0x1b8c4e6841717b2 0x21c417f88890d7a 0x22646818b8080ff)))) (q (q (q (w 0x1af437189cd082e 0x102422a806a811f 0x23c040871d06de 0x34ec03f837f0502) (w 0x2f641e4841b1102 0x2b443589cd0bde 0x1ae43882ff1112 0x1ac4428a9b0911)) (q (w 0x21b435e89cd0bde 0x219c03183cf1ac2 0x2fb200dc86f0036 0x21041f58787158e) (w 0x19f45ec886b05e2 0xa0c2e787f917d6 0x21bc00d886d00c7 0x232203fc8851ac2))) (q (q (w 0x2b41e740818a22 0xbbc4358d6110da 0x6c438807f10ce 0xbbc433407f90de) (w 0x18e4dc806310d6 0xc4388a910f75 0x18c436808504fa 0x6c437888500fe)) (q (w 0x21f44fa808080c7 0xc6443683370a8a 0x222203fc00310f6 0x1fc4438095107e) (w 0xbe4177884110d6 0xc43d806d10e2 0xc6401388868103 0x63a013c33710da))))) (q (q (q (q (w 0x1f8c44481a11496 0xcd444380bf18da 0x9c43582f11082 0x6c437806316d2) (w 0x21b419e8888804f 0xcd401383190546 0x9e031886f16d2 0x21bc00d808110ce)) (q (w 0x1ae035886c8103 0x204031886f1ac2 0xbbc02f4085910e 0x1fe4443808510ce) (w 0x18c32f801b10de 0x2045ff405f8102 0x174471405f80be 0x1d94435886d1112))) (q (q (w 0xf3a040c2ef1ac2 0x21d2035cd6100d6 0x1ac43340859a8e 0x18c00d886f0102) (w 0x18f2013c02700be 0x201c43e86391922 0x222402e8343055e 0x219c177876510d6)) (q (w 0x18c02f82bb004e 0x21bc001887b0036 0x9e38c88b68037 0x28a02ec2110339) (w 0x174435827301e2 0x21d40cf877710fa 0xba418c846b10da 0x9c45787190c36)))) (q (q (q (w 0x4d4442886f10f6 0x6c10880030a22 0x23241b4806c804f 0x2a1a02ec4690d62) (w 0x22140138889173e 0xc1088511026a 0x21d2013c86f0036 0x17202fc87d0726)) (q (w 0x21b402f84b91a36 0x13242658b13067a 0x21c458e875909ce 0x221c001887b0036) (w 0x374202ec86f004e 0x18e69f842d081e 0x17c035c0eb094d 0x1b9c34686bb0c1e))) (q (q (w 0x38bc2dd80630dc6 0xc438887d10ea 0x16d403040819a3e 0x22241a38080811f) (w 0x21aa040c00310f6 0x1d6402e84c9189e 0xc4388081163a 0x21bc01388870036)) (q (w 0x352c6368840804f 0x21bc013828910ce 0x21bc05d808480bb 0xc43d80d71082) (w 0xbbc6f14081804e 0x46401d808110ce 0x35c03688410302 0xc43d805d0176))))))) (q (q (q (q (q (q (w 0xb5201dc86f004e 0xfc02288850c82 0x221c43a89db0b76 0x6042ec81190226) (w 0x1b404088410346 0x21c43fc80bb01ae 0x9c00d800310f6 0xfe01d886b10de)) (q (w 0x7e42ec807f110d 0x16a022c8710ff2 0xb5c024804304a6 0x40ea8cb70f9a) (w 0x11443385bd04ea 0x6c43887f90302 0xec435886f004e 0x347c0ee4043807e))) (q (q (w 0x221c1a1833f011e 0xc6467c837f193a 0x9d456e800110da 0xc00d88710ff2) (w 0xec435886f004e 0x2fc4dc88d8804f 0x219c17c864910da 0xfc0218841004e)) (q (w 0x9e437803b10d6 0x35844368295079d 0x104c2164027804e 0x21b4539886a8077) (w 0x29c6b082890272 0x219c04681190176 0xb340ad803d0e7e 0x6044fa8c2f0152)))) (q (q (q (w 0x6c2b685af0ff2 0x8ac3b085fd0006 0xfbc3b980690dba 0x9c440886f1a76) (w 0xf643880cf09e6 0x352c43680ad10d5 0x35c43788711ac2 0xf4420800310f6)) (q (w 0xbaa01ec3cf1a06 0x17a01fc87d165e 0x1c74001887b013a 0x7243bb803e8087) (w 0x18e41a785990786 0x2d2c17484530d0a 0xe041c3833504ce 0x1c74355804302ea))) (q (q (w 0x132c2638bc31112 0xadc273842d0992 0x182443586e3110a 0x2b435e85ef0bfa) (w 0x358469d886d139a 0x21c401e8bff110e 0x16bc437800310f6 0x9c440801b0ada)) (q (w 0x295430b8306807b 0x6c264805e807f 0xf2c44340438996 0x9c44085ef0c16) (w 0x1c5c01f4045807a 0xfc3708886807f 0x133426384e7008a 0xc438808e807f))))) (q (q (q (q (w 0x16e437801b007a 0x1a5c15480730085 0x6c26584cd0ada 0xc43d80271102) (w 0x221402d88870d92 0x114442403f807e 0xf401388810c02 0xb3c645806c8087)) (q (w 0xadc35589ef05de 0x1f4468f84fa808b 0x104c1db87bd0f52 0x15fc2be81c300b7) (w 0x21bc0018871000e 0x220400d856d0b5e 0x53a02ec03d004e 0x1ce409e85df08c6))) (q (q (w 0x1f4471788730f0e 0x207c21684f710fa 0x6ec1d3841300b6 0x2d7c2bf857d00f2) (w 0xc43d88710ff2 0x220400d856d0b5e 0x174273803d004e 0xfe273803f0086)) (q (w 0x210425f82f91605 0x184c443871901e2 0x219c0dd804510d6 0x1fe40218b5f0afe) (w 0xe41d3856d0b5e 0x1ddc43e803d10de 0x6c001887b033e 0x144443a80271102)))) (q (q (q (w 0x220400184d5110e 0xfe01f803d004e 0xfc021c00710e9 0x9c440801b10de) (w 0x10c00d403f807a 0x21bc01e80271102 0x11619e8a868087 0xf452588870702)) (q (w 0x9c440803f1112 0x114443405b90de 0xfc444803d1496 0x11643780271102) (w 0x147c43e84b90ac9 0x1142b6870110e6 0xc288887b10ea 0x16bc71f88850e46))) (q (q (w 0xf452588870036 0x9c440803f1112 0x10c02d817510de 0xeac42a808880bb) (w 0xe41e2852d02fa 0x10f443e8841055e 0x15942b384b9097e 0x21d4438851f02aa)) (q (w 0x1c8c001851110f6 0x221c2d78e3f110a 0x9c440803d1496 0x10c02d817510de) (w 0xfc444805d0c8e 0x36bc37f40038036 0x292c44380450006 0x220401f8889007a)))))) (q (q (q (q (q (w 0x240a001c22d004e 0x6e43189951c4e 0xa013c3210005 0xcbc001403d806e) (w 0xc7413a8228807f 0x13c01b404395d6 0x26cc190891f000a 0x26d44a38865001a)) (q (w 0xc07e88ab007e 0x24c4da400d8286 0x344748003007e 0x2ef2006c003118a) (w 0x18a01bc2790c0a 0x142c0014045878a 0x176179810080b7 0xa02fc0d50005))) (q (q (w 0x207400640698326 0xadc4f9800280e7 0x1fe013889080f3 0xcdc55481e30cf9) (w 0xbc403c40818556 0xcbc4548081111a 0x210c0018dc91c7a 0x1e63fe807f000a)) (q (w 0x1ff408280811119 0xcbc4548e3d1b92 0x227400183211122 0xb0c446407f80f2) (w 0xb2c04080dd1086 0x1ff4449807f001a 0x1e444e80d91b92 0x224471e832f1152)))) (q (q (q (w 0x1d6203fc0030642 0x2ea419e8b130a5a 0x2044468105001a 0x1e444e87fd1126) (w 0xcbc4548e3d1b92 0x227c00183211122 0x2db41d0407980fe 0x216353800c80ff)) (q (w 0x2242044c0d90005 0x1c444b408d8156 0x7fc45488a3113a 0xde01b891a811f) (w 0x24e13a812b1235 0xde48580371239 0x242a04ac30d1225 0x51c001409b8402))) (q (q (w 0x28e0c58002813b 0x2a62b785f90afd 0x2cf2057c1bf0611 0x12f407c40bb8b92) (w 0x70c23d40bf831a 0x40c4648106818f 0x88448e40c982c2 0x1a6c361831a819f)) (q (w 0x366282800281ab 0x1f1206dc03f12b5 0x26c2075c46b0d9a 0x17b205ec0bd04b6) (w 0x13f424a40f18362 0x81a079c46b097e 0xa045c1dd0116 0x19f447e80f7862e))))) (q (q (q (q (w 0x14fc00640f984ea 0x3f638e800c81f7 0x3fe20684110b05 0x872080c54d088d) (w 0x404252410380ba 0x41e1fe8414820b 0x782088c63d0799 0x32086c0cd021a)) (q (w 0x18144ad41138a76 0x456338866d088a 0x32f208ccb21197d 0x12fc01a411b8d36) (w 0x14e029838a806b 0x1f3a08fc2b70ffd 0x15dc05e41218d3e 0x4ae02a8436817b))) (q (q (w 0x13a209ac6b70df9 0x9ec015413988ba 0x17602e87dc8057 0x7ea09ecc0b0b6d) (w 0x38c10f413f86a6 0x50e2e788b081c7 0x32072ce2d01c9 0x1aa400641478d56)) (q (w 0x546368800c829f 0x320aac6d30019 0x1c7c006415b8cba 0x5861b3800c82bb) (w 0x320b1c41b0019 0x195c006416d8ca2 0x61e32d800c830b 0x320c5c5430019)))) (q (q (q (w 0x1964006418f86da 0x666390800c8327 0x320cdc5410019 0x1c34006419d8e22) (w 0x69e387800c8347 0x320d4c70b0019 0x1bcc03e400d8e2a 0x6be37982fc80fb)) (q (w 0xa0d8c6f30a91 0x34c00141498292 0x6de28b800281a7 0xa0dcc5010005) (w 0x8bc0b14003829a 0x3344489414d8c72 0x24720dec51f01f6 0x3ec1e641cd807e))) (q (q (w 0x73e0c981a90b52 0x126a0f1c6390339 0x68a02fc05f00b6 0x36451d41e982c2) (w 0x12e407d851281b3 0x58c2d341ef88d2 0x7ee2e086f483e7 0x54410dc3d90b41)) (q (w 0x5ca10ec15b02aa 0x51c0d441498292 0x5540a88dee82e7 0x8a60f0882c844f) (w 0x86a0b9c0fd02e5 0x3f410e807302b6 0x156c0b8882a8437 0x5c60ad81a90346)))))))) (q (q (q (q (q (q (q (w 0x42c2c58725077d 0x15b44df88e08457 0x1f40b18cc70b32 0xcc0928149066a) (w 0x1f633b86750c72 0x1f42ac816f0415 0x14404180d31ac2 0x6343b583830252)) (q (w 0x2d2448e40518392 0x58c27e807d80a6 0x1440f881f5002e 0x109c2f784e7007e) (w 0x1463b583830bca 0x20e454800111cd 0x228c44f88c3112d 0x23542d888e0824b))) (q (q (w 0x1abc70881250002 0x12f41c5807d02c6 0x1f601f8639097e 0xe5c0568d6116c1) (w 0x30e400b8015105a 0x1f401984d71746 0x109c2f784e7007e 0xe0c33b85e50cea)) (q (w 0x634028820f0ed6 0x2d2404140338cf2 0x98c32a8185041e 0x17bc273803f0066) (w 0x58a019c6790c72 0x1402988430b66 0x2d240b140518c72 0x224448e800100fb)))) (q (q (q (w 0xe2c0fe81f700a2 0xfc3b5822909fa 0x18e421385ef09ce 0x14601983830bca) (w 0x24745a4886902c5 0x28b410041258c72 0xe2c0fb81250442 0x7243b5822909fa)) (q (w 0xfc0198051041e 0x179421385ef09ce 0x882019c3830cf2 0x1af437240518dce) (w 0x51c0d3816111d6 0x13f4028891d1692 0x139c11484d709b2 0x179433a84270bde))) (q (q (w 0x1b9c48e4051807e 0x4962f784e7007e 0x14c0b18a010425 0xe0c01f85ef0716) (w 0xcc02889ef024a 0x179401f822b0ed6 0x9c1144033884e 0x179421380330372)) (q (w 0x13f450180ce8067 0x1794213803f0452 0x17bc273807c80a3 0x541d2802080fb) (w 0x13f425f80d7002e 0x20c0cb81628043 0xbe40108a03123a 0x109c01f805105e2))))) (q (q (q (q (w 0x14601985e50c72 0x109c01f81b91871 0x403e40838bca 0x109c0dc8ba31782) (w 0xbd417685e50c72 0xce041803300a2 0x22a44d3840512b5 0x1f60ad81a280a3)) (q (w 0x702041c14703d1 0x1482092c0fb029e 0x1e1c39c81db08c6 0x94432581c30fce) (w 0xf144398b5d034a 0x15b4092899515e6 0x256c4548171033e 0xfc32f88391286))) (q (q (w 0xe4a094c0fd0bde 0x1ae1e283ab00d6 0x179c2f28a030251 0xfc213810b0baa) (w 0x4a437389a68253 0x4a601f85ef09ce 0x15f4035816302e1 0x1a2c34686b90d76)) (q (w 0x1fec2e386e50d6a 0x26ac5e08125072e 0x37bc1ec8017002a 0x139c094808702ca) (w 0x13f407e84270bde 0x3ec0a781a8802b 0x160c1ea8b10802f 0x72428f820513ca)))) (q (q (q (w 0x2d7c0ad81cf0352 0x17940df8017132a 0x30e40b289a70bce 0x5452b8a0312b6) (w 0x3f421385ef09fa 0xeb45e44015807e 0x256c4d389890b8e 0x139c5e4838a80d7)) (q (w 0xeb41c541298bde 0x26aa094c0150252 0x23c20a4c15502a2 0x15b446a816b1ac2) (w 0x26ac26b807302e6 0x116c2f7806b0216 0x5c4a8894f09ce 0x3f421381490066))) (q (q (w 0x42e01f80150252 0x5cc46a816b140d 0x1e8435d86e482c3 0x58428f84a5014e) (w 0x206449085790376 0x3f400b895108b6 0x1ac55983b3004a 0x253c56a8ae10bde)) (q (w 0xcc00b895109ce 0x175409480fd0292 0x54213810b010e 0x5c444b410b807e) (w 0x171c52b8163043a 0x3f4213810b198e 0x21c5b4807a8217 0x68c4518def066a)))))) (q (q (q (q (q (w 0x109c0ad817100e6 0x8c36f407381fa 0x2d416c81d70e72 0x6740b9833511c2) (w 0xf1428f84a71ca2 0x941d4807319a2 0x263c570845b15aa 0x3f42f784e7002e)) (q (w 0x17bc0358937105e 0x260c4aa803f09ce 0x109c0858227002a 0x280c61c40158066) (w 0x185421381b9007e 0x3e448b4015802a 0x141c5402591c2 0x30ea039c0c30067))) (q (q (w 0x13f400a803f032e 0x542f784e71692 0x2d62a58014810f 0x17bc273805b00d5) (w 0x21c05a865f017a 0x31c23e4087807e 0x1204243845d08be 0x256c03585c7075a)) (q (w 0x15dc4a1883909ce 0x1ae01f805b1312 0x27b205ac491077d 0x3d405ec19716e6) (w 0x47c47340c3807e 0x3d619a8343018f 0x6a085ca69134d 0x239c1a1812981ee)))) (q (q (q (w 0x239a0a4c12108d2 0xf400d802b02d2 0x109400180b701ee 0x5244648499132a) (w 0x218c4fa805b0112 0x269c1c0817512b6 0x97410f402b80a6 0x199c32181d70bc2)) (q (w 0x240a05bcbef042e 0x1e1c3c680b70c92 0x4fc2df836b075e 0xbe406b8d7511ce) (w 0x14c1c080910056 0x256c0fc89a71072 0xdec00c8cb88057 0xac1a1833d01ea))) (q (q (w 0xdfa00cc95b134e 0x391200cc019041a 0xae06b82b71062 0x239c25181df1329) (w 0x14c06b802b0123 0xac17880908057 0x14a015c05301ae 0x2ba2048c02b0356)) (q (w 0x3a425084970a36 0x29f45f780d50a62 0x187c6b0890304c2 0x2444ca83cd18f2) (w 0x2f417888e70686 0x35c01584bf1bca 0x22a44d3894300a6 0xf2015c10b0032))))) (q (q (q (q (w 0xac4318049151e 0x256c00c88a9134e 0xae25d8cac8033 0x16a200cc03f0031) (w 0x56c0c9815101e2 0x240c19b891c80a7 0x24fc05640918036 0x60402d40b791ca)) (q (w 0x240a05ec0050716 0x2dc48040138026 0xaf415d81c6816f 0x3ec0d340d58212) (w 0x22a40a58ae481e3 0x352c47340f58022 0x22a207ac0f50217 0x3d40e5413f95d6))) (q (q (w 0x22a456e81ca81eb 0x3d417882f911ce 0x34c04481f681eb 0x52e0c782e28293) (w 0x9417887ef059d 0x228c1bc8149007a 0xde40a487ef13aa 0x23f404089a6804b)) (q (w 0x20bc47080f7007e 0x52414481f9007a 0xfc4d3416186f2 0x43c3898bec82cb) (w 0x1e1c252895514ae 0x40421683eb0996 0x273460d8bd9082e 0x347c07b88fd032a)))) (q (q (q (w 0x31b4464898f070e 0x7140a48937105e 0x9d4012885d03ee 0x58445180f906f2) (w 0x2baa07cc165007a 0x58445180f9017a 0x9601e802510ba 0x1ea05ec0d718d1)) (q (w 0x147c0f14025804a 0x1ee19a84a91992 0x3e62da863f0605 0x43e31c800102c5) (w 0x242a0a4c189070d 0xf02033c02500ce 0x246c07e8161842a 0x16c03480251196))) (q (q (w 0xe2c25f805f074e 0x19e01e815900ce 0x522041c9230105 0x12ca0a4c1bf04ea) (w 0x52403c4159875a 0x94033803d0176 0x5440e740678212 0x180402840bb82b6)) (q (w 0x19c4d8835b004a 0x14601f8025007a 0x44c1e687ab1871 0xfc2b2821501f6) (w 0x80a0a4c15b01fa 0x52425e83cd1046 0x2bc035815b02c6 0xfc0df85c912b6))))))) (q (q (q (q (q (q (w 0x12fc0b0805e80d7 0x9d4035838b00b6 0x14401f80fd123a 0xf40338069004a) (w 0x242a028c067156e 0x6fc049891b170a 0xe2c037890a80bf 0xf34411885e80cf)) (q (w 0x56c0b180891192 0x182c0df890b16be 0x212c02f806700b6 0x7340288025007a) (w 0x2f8c71a80da80bf 0x144012803d08ea 0x233a028c07900be 0x1a7c00b405f9a96))) (q (q (w 0x248c6a5801280cf 0x82034c3350346 0x202421840218a0e 0x5440f0406b91da) (w 0x2b4424406f82aa 0x7ac0f940af908e 0x61435080168293 0x58607e80bf059e)) (q (w 0x204a0a5c1e70295 0xa240a38c8b01a2 0x2474305806482cb 0xfc032c025007a) (w 0x52e0a3814a82df 0x5620b8c0890511 0x20450341598b8e 0x7e40ac88d51032)))) (q (q (q (w 0x6240ac8bc48313 0x6260b78051004a 0x16820c6c9b90395 0x56c0c68031029a) (w 0x26541d683cd0072 0x1fb20a6c8e712b6 0x256c1d683cd0072 0x6244ca814d031b)) (q (w 0x536012816f00a2 0x235449080ad140d 0x53424e80b9015b 0x940b7815900a2) (w 0x63e21a88f08313 0x2b144db83410231 0x171c002860104fa 0x4640b080308233))) (q (q (w 0xbe406980bf0482 0x127405c88e71072 0x940a6818912b6 0xf41c5816f00a2) (w 0x4660ac8200817f 0x9401e80bf17c6 0xfc0b7838b000a 0x14425f80bc800b)) (q (w 0x2a6c12a40bd800a 0x1fd46d588490d7a 0x218c012805103f2 0x1205fc16f017a) (w 0x2fc423805102e2 0xec25940bd817a 0x1aec26a8d1f1c0a 0x63a01dc60b0dc2))))) (q (q (q (q (w 0x11dc01d85c701ee 0x2fe0028025007a 0x2420a6cd610025 0x16c04488c901ee) (w 0x1405e8109017e 0x942e0803a8123 0x235404188f0817f 0xec2d785c702c6)) (q (w 0xc407e860b139a 0x144012803d017e 0xee048800508ee 0xc1fd814502d1) (w 0x10941e0895b0072 0x232424c8995074e 0x22401e80f70146 0x52c090802500b6))) (q (q (w 0x24401d88e71736 0x1440fc80bd01aa 0x9c01f800502de 0x7bc06485648007) (w 0x84496400581f6 0xe606b84bf02a2 0x68a01dc5070429 0x1460ad81510326)) (q (w 0x1625c85070009 0x1af464f8af511f1 0x53c07840838d1e 0x1f60c3807c8123) (w 0x25c2a9815f17f1 0x1d240a182510862 0x22cc336802307ee 0x30041f387370eba)))) (q (q (q (w 0x1c42fe87d515de 0x8e14185c509e2 0x11a038c14d1849 0x4bc0548a8b18fa) (w 0x1c430081fb037e 0x8c41c88e7118e 0x2341c585c50506 0x94001865f011e)) (q (w 0x11e23a803c8047 0x22f42a880ff089d 0xe1438387c70ac2 0x6a419a851f192a) (w 0x240c0e889230346 0x48c0bc820302b6 0xf413a81bf025e 0x250c473810f0b92))) (q (q (w 0xa41c580471072 0x2234119803c8053 0x1c644987fd1152 0x2341c580230052) (w 0xa011c0250006 0x29c0164029811a 0x25c27c8561027a 0x32541c2817b0e0e)) (q (w 0x132016c1d104ea 0xfb43a28561117a 0x3428f8e0b071a 0x2b2c01683350682) (w 0x56c48181d11246 0x48c0bc82090406 0xf413a81bf025e 0x250c47385c9021e)))))) (q (q (q (q (q (w 0xe2c00180471072 0xc2b48071004a 0x3601180290716 0x33c1788a390079) (w 0x942e482b7008e 0x1e40068029028e 0x8e30584ce801b 0xb62b6815b0d49)) (q (w 0xb82023c0470049 0x33ac2c0407188d2 0x11dc701802d07fe 0xae4038892302b6) (w 0x26c448181c9021e 0x7c33e820302b6 0xf413a81bf025e 0x239c06b883908ee))) (q (q (w 0x35c6a580250b92 0xa4006804710c6 0x2bac01e400d80f2 0x3448e80030302) (w 0x3601f8079008e 0x2ba00fc4cf0715 0x21340448dab0512 0xb615d83a08053)) (q (w 0xa2446a4047857a 0x25e14488e6811f 0xfc2015c0d30055 0x29e012891d10fe) (w 0x2a616882c90159 0x2a41648bc511a9 0x240c33e80968153 0x9f406980a901ee)))) (q (q (q (w 0x94300800d014e 0xa204bc003007a 0x7e300801f11ea 0x29c00f88f510c5) (w 0xf40068003012e 0xf34042401f804a 0x3dc0c7802b000e 0xbe4011838b1432)) (q (w 0x7c018806501a6 0x340128003007a 0x31bc277811c8047 0xeb409c85c71792) (w 0x18342fc811c810b 0x20e41d68139010a 0x632042c95b1286 0x21447380b9093a))) (q (q (w 0xc01e80650716 0x216011800d004a 0xf340f981c915c9 0x28644ad802b000e) (w 0x34c04280f71206 0xf400f803105f2 0x8c0128003001a 0x524473409780ca)) (q (w 0xac04b8007079a 0x8c0428a1912b6 0xf401280d305f2 0x194006801f0062) (w 0x38142ec401f8006 0x1b843478029154e 0x8e30581f90b8e 0x214440c89210bb1))))) (q (q (q (q (w 0x7e4267838b0046 0x4641c540238c16 0x135411a84b28057 0x224047802b0b8e) (w 0x27346df402b8056 0xa7434682ac810b 0x47c40288dd0dc2 0xe1c19a826b04f6)) (q (w 0x2140c089f5139a 0x8e011802a810b 0xe0419a8669018d 0x218c4ad8181000e) (w 0x94032801f0046 0xfc01e800d0006 0x17fc1674003804e 0x1a940a784c4800f))) (q (q (w 0xc00c81cc801b 0x292c0124019804e 0x1ff406e40038006 0xe0018018803f) (w 0x6640b80e11225 0x240c1a680e10035 0x8e03688128037 0x66467801911d5)) (q (w 0x2c200dc01b11cd 0xa14395402581d2 0xe001803c8057 0xf2400140658aee) (w 0x23e6c0800280db 0x6a41e6818b1021 0x58c0ae821d0b42 0x25e001810702b6)))) (q (q (q (w 0x29e15c89230c79 0x3b2054c5870005 0x2b617081b5030e 0x1762057cc6d0155) (w 0x2c64e688eb1012 0x21405cc06f0c79 0xef405888cf1ab6 0x161c2c585ef01ee)) (q (w 0x1762042c0030212 0x214448888d0ffa 0x58c0c98116810b 0x161c2c585a1077a) (w 0xf3405ec00302b6 0x224042805b1192 0x203c10d4085807a 0xc0ad810702c6))) (q (q (w 0x23ac554891a817f 0x31c09980b6818f 0x16c46483cd017e 0xf404280f7015e) (w 0x11cc03f40858112 0x5fc114815508d6 0xc0ad858b025a 0x9c047808480ff)) (q (w 0x87408885a0810b 0x240a05fc163020e 0x31e08388e31706 0x29d431c8441040d) (w 0x9e44ad81150092 0x123405a878e8193 0xef41678af103ca 0xbd42c585ff1af2))))))))) (q (q (q (q (q (q (q (w 0x31c31e40b58006 0x174c06485ff1362 0x128c4ca865312b6 0x31e00188a911ce) (w 0x6a069cd9f0005 0x2d40638109061e 0x56c06440c78212 0x11ac04c40e18b9e)) (q (w 0x2660aa811309fa 0x15c03e819b0149 0x126420f869f0ace 0x300c21485070b1a) (w 0xe241c880511872 0x42405a82cf071e 0xc0ad80990332 0xcd463f899480af))) (q (q (w 0x2ec028863d0392 0x724056405182a2 0x144ca80e705ba 0x34441080511872) (w 0x4240cc809900ae 0x56c18789030556 0x26c407085ff11ce 0x2d445480c7012e)) (q (w 0x27d2002c1090ed6 0x15e48e80518686 0x42404488c90251 0x15c043891d0686) (w 0x15e001858711ce 0x18f44ca83cd1015 0xef402b81170bce 0xd0c06a85870b16)))) (q (q (q (w 0xf400188e7123a 0xf341de80b880af 0x1f600180bd0b16 0x21e001815b017d) (w 0x35401e805700f9 0x4240428005123a 0x15e12f807e800b 0xc03e80470b15)) (q (w 0x11e12f884b00ae 0x162c45c802d059d 0x15e00180d705f2 0x23200fc01f1121) (w 0x246a03ec0570c3e 0x7a03fc83f02ce 0x37200fc05700fa 0x7e00f88cf100a))) (q (q (w 0xc06b80f31021 0x233c027888c80fb 0x1f403f808591ca 0x15c23b803d003e) (w 0x7e0028027008e 0x168415e82bb0745 0x1fe0ad8163010e 0xdc0218aef1069)) (q (w 0xde23b808500f2 0xb6416e82530049 0x1b840e4868f003a 0x1a94489863900e2) (w 0x29c3be83030056 0x18144e688eb0572 0x56c406891b1216 0x2da012c9750126))))) (q (q (q (q (w 0x1e4012804f01ee 0xdc01c808508ee 0x9603f805708ee 0xd460181930b41) (w 0x56c05383cd1402 0xc06b80f30c0a 0x7c012803c8057 0x7e0028027008e)) (q (w 0x1e06b82f7000d 0x125c48185ff1159 0x11a425d8653001e 0x1f403f84a3132a) (w 0x3e00188e701ae 0x218c02b8cb11151 0x3092012c91d1362 0x377431c80d700d2))) (q (q (w 0xde48e89b10ad2 0x300a023c0131849 0x13e001858d00a6 0x13c2f782250cd9) (w 0x256c2e980a7079a 0x22a400789b10506 0x35c079815b00ae 0x940ad8037008e)) (q (w 0x1c48e800f1362 0x218c02b88a912b6 0x16002801f11ce 0xa003c3830005) (w 0xef4001400f8b12 0x963168002803f 0xa01bc0cd0005 0x1941dd40478c46)))) (q (q (q (w 0x14e2c58002809f 0xa032c61b0005 0x6cc00140698c2a 0x1f6517800280e3) (w 0xa042c85b0005 0x276c00140979866 0x2b66018002814b 0xa05ac93d0005)) (q (w 0x4ac00140b782fe 0x2ee24580028173 0xa05ec2110005 0x50400140bf8262) (w 0xe0868002818f 0x1e2066c2ef00f1 0x8a202ec0cd00ba 0x34401140cd898e))) (q (q (w 0x8a401b800e8047 0x2bc02e400f815a 0x12640a880ac806f 0x22402d87330f8a) (w 0x17615b85ab0132 0xf204cc03d006e 0x2184201884b00c2 0x21c23b809900f2)) (q (w 0x8c14482b7011e 0xe00180a88133 0x2be0aa846b0f89 0x3b2007c183001d) (w 0x3dc17081870326 0x346044805b1192 0x6d4057800f006e 0xde2d581ed056e)))))) (q (q (q (q (q (w 0x218420180611095 0x40c23b803700f2 0x2bc0f6800f010e 0x27bc0478099056e) (w 0xde60d81ca801f 0x40c04cc1371151 0x27bc00140e1923a 0x17406881b48007)) (q (w 0x12410380c90392 0xa0c4ad80df10c6 0x40c00189b11152 0x38415b8087015e) (w 0x3c4f785ab123a 0x1b6c001c005004e 0x1a9405d8052800b 0x23b436d84dd0552))) (q (q (w 0x11a4329839f02d6 0xe741cd89bd125e 0x26f4476892f014e 0xe7c1ce839b02d6) (w 0x1600288d1109a 0x174c007c04907bd 0x29e01f800280bb 0x160538005054d)) (q (w 0x19415b80eb0359 0x16ac05e80a9004a 0x2be0028003014f 0x2ee057808f1285) (w 0xe641cd805d1241 0x9403281e08193 0x3ac19180a9120e 0x2be05d80af000a)))) (q (q (q (w 0x40c238800f1125 0xe6c15b80871242 0x14001884d0732 0x1600280a7015e) (w 0x3e01280650359 0x12012c30f1b51 0x3046d4406580ae 0x19444988d10686)) (q (w 0x960018025120e 0x94032c9ef0009 0x23b435e8c14804b 0x21e00189431ac2) (w 0x248449f86050591 0x241c02b807f0a3a 0x9c00280031286 0x23b2053c087004a))) (q (q (w 0x24fc30289cd0056 0x14001894300fe 0x1940538087004a 0x2f40074003807e) (w 0xc05a40058152 0x13c459387368007 0x14c05483a70bde 0xd5413f832c801f)) (q (w 0x3e4603866b06a6 0x16d435b8d5f0c7e 0xd82012c0030c0a 0x181439b402b8166) (w 0x91c34e40658d6e 0x14ca03fc003048a 0x9fc0af84c907da 0x2e4c5dd8b4904da))))) (q (q (q (q (w 0xc30286b701f2 0x29e064884c810f 0x2be2b386770151 0xcd434884df0339) (w 0x1cc409382d90772 0x2ce00185bb078a 0x53c25e80670959 0x18e40598d4101f6)) (q (w 0x19e00181d50002 0x12c0ec815f06b1 0x39c6898d0d0952 0x389c073807a8097) (w 0x1ee00185bb078a 0x6ba05dc4fd09c9 0x34c340845700ea 0x2e40388055003e))) (q (q (w 0x102a003c003000e 0x22414488cf02ae 0x23402ac027120e 0x36a2038c0270db6) (w 0x1c14480dd01ee 0x9c04486db0362 0x31b444980dc800f 0x6046088007007a)) (q (w 0x1e013825f00e2 0x9c00380a51239 0xa2402888e680e3 0x4fa028c0a50112) (w 0xfc013825f0302 0x1c0388051007a 0x62003c02704be 0x9c044828901ee)))) (q (q (q (w 0xa246c480228033 0xfc047891c80a3 0x6a03ac02700e3 0xbbc028401b81ee) (w 0x1c01f808f0036 0x11444f4007804e 0x6e0018893112e 0x40447880e511f1)) (q (w 0x2bac0538c5d1836 0x22446480f70036 0x1adc6b18ccd08ee 0x6843078d1f163a) (w 0x9c001825f0d5e 0x1c047809880a3 0x1c2003c03f00ea 0x1e013800700e6))) (q (q (w 0x9c0e680550031 0xd5c68580248033 0x1bec03f827f0a62 0x3e404381351552) (w 0x203431f86b700ca 0x33a012c0270006 0x641c58025007e 0x1c018803d04be)) (q (w 0x2e5c4814019804e 0xa244a6803f1abe 0xcc13e808901ee 0x1c12f80310032) (w 0x660138003007a 0x734012c0f90005 0x9c48d88910126 0x2bac0c0805080ab))))))) (q (q (q (q (q (q (w 0xcc01f89b103fe 0x1c01e801900aa 0x22a2019c02704be 0xfc0198025006e) (w 0xf400c80550a3a 0x1b448d4007800e 0x3dc0584019804e 0xa2446780a90bde)) (q (w 0x7e442589070112 0x6dc0424025804e 0xce013891b17ae 0xcc48e80250119) (w 0x660138019000e 0x16ec406807b0095 0x960138003078a 0xce013800702c9))) (q (q (w 0x224402480971225 0x1c0cf81250066 0xc013884b1216 0xda40118498806f) (w 0x1a4114815508d6 0xe9c01b8015008e 0x51c019889100ba 0x244c1e28025119e)) (q (w 0x3f40cf890b024a 0x246c42580070032 0x247200cc003004e 0xe2c0138c0f001e) (w 0x28c11f400f8032 0x5407e81850cee 0x342c04a4015800e 0x540b98017119e)))) (q (q (q (w 0x2a4023822902aa 0x212c069809b037a 0x3c07e80190716 0x9c001891b000e) (w 0x56554840a801f 0x3c01f891d007a 0x3406c400f804e 0x224069822908d6)) (q (w 0x1c007801f00de 0x2842738301004e 0xe1c0ff826b04f6 0x27d447a8d0315d6) (w 0x60401e8089000e 0x1bb2006c00f01aa 0xe0457588a90512 0xfc0068017801e))) (q (q (w 0xf4044800f0302 0x66014800e801b 0x1a4407780c50055 0xf14020813b0d26) (w 0x1d9c3b88bd9059a 0x10c41ee83e30ec2 0x13cc2a782190832 0x3c0bd87f5109a)) (q (w 0xb3414e401f8006 0x8e001868b0d7a 0x1b8c2738231003d 0x10c5b4817b0046) (w 0x644218aeb19f2 0x214468185bb1a3e 0x2240078477000e 0x343fa884d007a))))) (q (q (q (q (w 0x360068be30006 0x2ec0ce809d015d 0x1bc114846b0226 0xcd407e80d3018e) (w 0xe1c1c081ff04ce 0x1c01e805b158a 0x9c0fc800f001a 0x23c404088d4803f)) (q (w 0x33403540259032 0x1b8404080c70c1e 0xdfc0418c0b04ce 0xc7400380fd1a3e) (w 0x8f2014c027001e 0x202447c81dd078a 0x1c18e8029066e 0x197c2dd800f1a3e))) (q (q (w 0x11437140298006 0x16ec4688c9f11ba 0x34c014402b8006 0x93447c402983f2) (w 0x1814554837f0dc2 0xac014803104fa 0x7c0be8177004a 0x232423b81f90512)) (q (w 0x16c07b8d1f0112 0x3c01f803d001a 0x291c447401f8006 0x6e00186af0036) (w 0x183c26d84930209 0x27345ec867f0dc6 0x206447889510d7a 0xc62e8aeb1a3e)))) (q (q (q (w 0x38c18287a2804b 0x1e3415989cd0dc6 0xfb439c829d0046 0xbc0ea83eb0e86) (w 0x2bfc2e180591812 0x31740bb80250092 0x9d45758b690f9a 0x7c357801b014e)) (q (w 0x22446484771a3e 0x3402d80f7000e 0x6e001800f007a 0x240c47380131c4d) (w 0xf84206804e8027 0xfac3d487cd05ce 0x16ec41c801717b2 0x1240078275078a))) (q (q (w 0x4c14488a90006 0x6c4ad8903132a 0xf407b803f1192 0x3423b808900b6) (w 0xb343824013801e 0x2da43458153051a 0x18c42186e315d6 0xf142dd8d1f0032)) (q (w 0x1c0cf812510b2 0x11dc3fa803d10a2 0x340078be3109a 0x1e05a80030026) (w 0xb4029400d8212 0x1c45c82f9059e 0x3e00380d700f2 0x3c01386db0155)))))) (q (q (q (q (q (w 0xf1440188dc8027 0x1b8c02684e71a96 0x94c011801d0b3a 0x10c43a9805903a6) (w 0x34001800701ae 0x2da410c80430e92 0x340c68f8cf900ee 0x9d46fe8aeb02f6)) (q (w 0x3600185bd007a 0xf9460d82b509b9 0x27c16681d503ba 0x24005839f19a6) (w 0x347c0bd8dfd001a 0x9d45b48aeb19f2 0xc2de86db007a 0x2502004c00f0026))) (q (q (w 0x16d437383870a9e 0xf4001827d0c0a 0x3c01386db0156 0x3d448e40098012) (w 0x35c0138003000e 0x1c004803f0017 0x32c05f81908013 0x1c00480f3097e)) (q (w 0x233c00888ea801b 0x9c00189ef1ac2 0x1144894011800e 0x2c7468f84e71006) (w 0x241c2de800908ee 0x1c00180270022 0x2ca009c0271216 0x17c00181d5021e)))) (q (q (q (w 0x4c07e81251226 0x24485819f01ae 0x246c0018027000e 0x4e013800f039a) (w 0x352c46685ef0589 0x6441a181a1015a 0xdfc01a80cb125a 0x35c07984bf199a)) (q (w 0x306c13a81f90012 0x239a00bc0070006 0x5c06182f10c3e 0x1c0078013007a) (w 0x75418e808a802f 0xdfc0a98dfd0002 0x600182750b7a 0x68c0118ce30235))) (q (q (w 0x2e8c1e2816d051a 0x2354048803b11ba 0x3cc25f88e501fa 0xe400785bd01ae) (w 0x54c19a81750012 0x46a58003000e 0x2bac1bf8dfd1a3e 0x3c13a85bd01ae)) (q (w 0x42a000c003000e 0x3f40cf80db00ce 0x5c01e80011362 0x3c06b80090026) (w 0x2a2000c003000e 0x35c079800100fa 0x1a000c0070012 0x54008401380ae))))) (q (q (w 0x2474013800f0002 0x2dc010400f804e 0x1c06b8009001a 0x352c1118060801b) (w 0x42da80d708ee 0x1c001800d0026 0x6003800f0016 0x142408d8ca50009)) (w 0x12fc06b80f30002 0x5a80070012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1896 101),Z2766⟩,⟨⟨(R u71 Z332 71),(R Z3974 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2907 u116 116)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,(R (R Z1470 u30 30) u157 157),Z2359,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3920,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1049 u5 5),(R u101 Z1936 101),Z2790⟩,⟨⟨(R u71 Z369 71),Z3992,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1227,Z2188,(R u121 Z2941 121)⟩,⟨⟨Z576,(R Z4079 u100 100),Z576,Z576⟩,(R u94 (R u90 Z1538 90) 94),Z2383,Z3300⟩,⟨⟨Z810,Z4152,Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),Z2638,Z3610⟩⟩,⟨⟨⟨Z157,(R Z3939 u14 14),Z157,Z157⟩,Z1129,Z2025,Z2813⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4010,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u121 Z1276 121),(R (R Z2270 u100 100) u124 124),(R u57 Z3117 57)⟩,⟨⟨(R Z647 u69 69),Z4096,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1559,Z2418,Z3327⟩,⟨Z880,(R (R Z1761 u66 66) u100 100),(R u60 Z2658 60),Z3689⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3956,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),(R u57 Z2076 57),Z2862⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1388,(R u101 Z2320 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z736 71),Z4115,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,Z2482,Z3415⟩,⟨Z943,(R (R Z1843 u44 44) u164 164),(R u37 Z2716 37),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨(R u7 Z338 7),(R Z3979 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1205,Z2145,(R Z2911 u116 116)⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,(R u94 Z1475 94),Z2367,Z3257⟩,⟨⟨Z785,Z4138,Z785,Z785⟩,(R u94 Z1633 94),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3505⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,(R Z1073 u69 69),(R u101 Z1941 101),Z2794⟩,⟨⟨(R u1 Z395 1),Z3997,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,(R u94 Z1542 94),Z2389,Z3310⟩,⟨⟨(R u1 Z823 1),Z4157,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1723,(R (R Z2644 u113 113) u116 116),Z3635⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,(R u7 Z1139 7),Z2030,Z2829⟩,⟨⟨(R u90 Z469 90),Z4015,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 (R u90 Z1315 90) 94),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R u94 Z688 94),Z4102,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1564,Z2435,Z3353⟩,⟨Z917,Z1788,(R u60 Z2662 60),Z3701⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3961 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1183,(R u121 Z2093 121),Z2875⟩,⟨⟨Z509,Z4049,Z509,Z509⟩,Z1392,Z2330,(R u94 Z3193 94)⟩,⟨⟨(R u71 Z745 71),Z4119,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,Z2486,Z3427⟩,⟨Z950,(R u37 Z1875 37),(R u101 Z2736 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1020 u82 82) u116 116),(R u37 Z1908 37),Z2774⟩,⟨⟨(R u7 Z342 7),Z3984,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1215,Z2161,(R u57 Z2926 57)⟩,⟨⟨Z557,Z4070,Z557,Z557⟩,(R u94 Z1529 94),Z2371,Z3261⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,(R u94 Z1644 94),Z2606,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,(R u37 (R u7 Z1973 7) 37),Z2798⟩,⟨⟨(R u1 Z402 1),Z4002,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1253 57),Z2219,(R u121 Z3041 121)⟩,⟨⟨Z597,Z4088,Z597,Z597⟩,(R u94 Z1546 94),Z2401,Z3317⟩,⟨⟨(R u65 Z849 65),Z4163,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1728,Z2650,Z3647⟩⟩,⟨⟨⟨Z184,(R Z3948 u100 100),Z184,Z184⟩,(R u7 Z1148 7),Z2035,Z2834⟩,⟨⟨(R u90 Z476 90),Z4036,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1341,(R u37 Z2287 37),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z710 7),(R Z4106 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1569,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3380⟩,⟨Z922,Z1817,Z2666,Z3745⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3966 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1189,(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z519,(R Z4053 u100 100),Z519,Z519⟩,(R u90 Z1423 90),Z2341,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4123,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1600,(R u57 Z2497 57),Z3446⟩,⟨Z964,(R u37 Z1882 37),Z2754,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z3915 u100 100),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1028,(R u37 Z1914 37),Z2783⟩,⟨⟨(R u71 Z365 71),Z3988,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4074,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1533 90) 94),Z2378,Z3293⟩,⟨⟨Z803,Z4147,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u59 59) u179 179),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1100 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z436,Z4006,Z436,Z436⟩,(R u121 (R u90 Z1268 90) 121),Z2250,(R u57 Z3110 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4092,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1555,Z2409,Z3322⟩,⟨Z868,Z1735,Z2654,Z3665⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3952,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1165 71),Z2064,Z2843⟩,⟨⟨(R u90 Z485 90),Z4040,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z719 7),(R Z4110 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1577,Z2462,Z3386⟩,⟨Z935,Z1831,(R u37 Z2706 37),Z3753⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3970 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1195,Z2122,Z2889⟩,⟨⟨Z526,Z4057,Z526,Z526⟩,(R u90 Z1434 90),(R Z2353 u14 14),Z3231⟩,⟨⟨Z765,Z4129,Z765,Z765⟩,Z1606,Z2551,Z3472⟩,⟨Z970,(R u101 Z1890 101),Z2760,(R Z3897 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3902,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),Z2767⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3975 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2908 u116 116)⟩,⟨⟨Z540,Z4063,Z540,Z540⟩,(R (R Z1471 u30 30) u157 157),Z2361,Z3251⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,(R u101 Z1937 101),Z2791⟩,⟨⟨(R u71 Z370 71),Z3993,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨Z579,(R Z4080 u100 100),Z579,Z579⟩,(R u94 (R u90 Z1539 90) 94),Z2385,Z3304⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u116 116),Z3613⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,(R u7 Z1132 7),Z2026,Z2815⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4011,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R u121 Z1277 121),(R (R Z2273 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨⟨(R Z649 u69 69),Z4099,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1560,Z2420,Z3328⟩,⟨Z883,Z1765,Z2659,Z3690⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3958,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z2863⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,Z1389,(R u101 Z2322 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z739 71),Z4116,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,Z2483,Z3417⟩,⟨Z945,(R (R Z1844 u44 44) u164 164),(R Z2722 u181 181),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z1905,Z2771⟩,⟨⟨(R u7 Z339 7),Z3980,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1206,Z2148,(R u57 Z2923 57)⟩,⟨⟨Z547,(R Z4067 u100 100),Z547,Z547⟩,(R u94 Z1477 94),Z2368,Z3258⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,(R u94 Z1634 94),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z1958,Z2795⟩,⟨⟨(R u1 Z396 1),Z3998,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1248 57),Z2201,(R u121 Z3038 121)⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R u94 (R u90 Z1543 90) 94),Z2392,(R Z3312 u124 124)⟩,⟨⟨(R u1 Z825 1),Z4158,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1724,(R Z2646 u113 113),Z3639⟩⟩,⟨⟨⟨Z162,Z3945,Z162,Z162⟩,(R u7 Z1141 7),Z2031,Z2830⟩,⟨⟨Z470,Z4016,Z470,Z470⟩,(R u94 (R u90 Z1320 90) 94),(R u37 Z2281 37),(R u121 Z3136 121)⟩,⟨⟨(R u94 Z694 94),(R Z4103 u100 100),(R u94 Z694 94),(R u94 Z694 94)⟩,Z1565,Z2437,Z3359⟩,⟨Z918,Z1791,Z2663,Z3704⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3963 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,(R u121 Z2096 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1393,Z2332,(R u94 Z3199 94)⟩,⟨⟨(R u71 Z746 71),Z4120,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2487,Z3430⟩,⟨Z952,(R u37 Z1876 37),(R u101 Z2742 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1021 u116 116),(R u37 Z1910 37),Z2776⟩,⟨⟨(R u7 Z343 7),Z3985,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4071,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u94 Z1530 94),Z2372,Z3262⟩,⟨⟨Z797,Z4143,Z797,Z797⟩,(R u94 Z1647 94),Z2607,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1089,(R u37 (R u7 Z1974 7) 37),Z2799⟩,⟨⟨(R Z410 u137 137),Z4003,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1254 57),Z2220,(R Z3050 u124 124)⟩,⟨⟨Z598,Z4089,Z598,Z598⟩,(R u94 Z1550 94),Z2404,Z3318⟩,⟨⟨(R u65 Z851 65),Z4164,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1729,Z2651,Z3651⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3949,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u7 Z1149 7),Z2051,Z2837⟩,⟨⟨(R u90 Z478 90),Z4037,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1353,(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z713 7),(R Z4107 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1571,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3382⟩,⟨Z924,Z1819,(R u60 Z2667 60),Z3746⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3967 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1428,Z2343,Z3211⟩,⟨⟨Z754,Z4124,Z754,Z754⟩,Z1601,(R u57 Z2499 57),Z3449⟩,⟨Z966,(R u37 Z1885 37),Z2755,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3916 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u37 Z1915 37),Z2784⟩,⟨⟨(R u71 Z366 71),Z3989,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1224,(R Z2169 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,(R u94 Z1534 94),Z2379,Z3294⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3551⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R (R Z1102 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),Z2807⟩,⟨⟨Z440,Z4007,Z440,Z440⟩,(R u121 (R u90 Z1270 90) 121),Z2253,(R u57 Z3111 57)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4093,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z1556,Z2411,Z3323⟩,⟨Z871,Z1737,(R u60 Z2655 60),Z3666⟩⟩,⟨⟨⟨Z287,Z3953,Z287,Z287⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2850⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3158⟩,⟨⟨(R u7 Z722 7),(R Z4112 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1579,Z2463,Z3388⟩,⟨Z938,Z1834,(R u37 Z2710 37),Z3754⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3971 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,Z2124,Z2894⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,(R Z1445 u124 124),(R Z2354 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z768,Z4130,Z768,Z768⟩,Z1614,Z2560,Z3475⟩,⟨Z976,(R u101 Z1891 101),Z2762,(R Z3898 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),Z2768⟩,⟨⟨Z334,(R Z3976 u14 14),Z334,Z334⟩,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,(R (R Z1472 u30 30) u157 157),Z2362,Z3252⟩,⟨⟨(R Z780 u14 14),Z4135,(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,(R u101 Z1938 101),Z2792⟩,⟨⟨Z386,Z3994,Z386,Z386⟩,Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,(R u94 Z1540 94),Z2386,Z3305⟩,⟨⟨(R u1 Z814 1),Z4154,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2642 u113 113) u116 116),Z3632⟩⟩,⟨⟨⟨Z159,Z3941,Z159,Z159⟩,(R u7 Z1135 7),Z2028,Z2817⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4012,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,(R u121 Z1279 121),(R (R Z2274 u100 100) u124 124),(R u57 Z3123 57)⟩,⟨⟨(R Z651 u69 69),Z4100,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1562,Z2430,Z3351⟩,⟨(R Z885 u26 26),Z1773,Z2660,Z3691⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3959,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R u57 Z2083 57),Z2869⟩,⟨⟨Z500,Z4046,Z500,Z500⟩,Z1390,Z2325,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R u71 Z740 71),Z4117,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2484,Z3424⟩,⟨Z947,(R u37 Z1873 37),(R u101 Z2729 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u82 82),(R u37 Z1906 37),Z2772⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,Z2152,(R u57 Z2924 57)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,Z1499,Z2369,Z3259⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,(R u94 Z1636 94),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨(R u1 Z398 1),Z4000,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1250 57),Z2217,(R u121 Z3039 121)⟩,⟨⟨Z595,Z4086,Z595,Z595⟩,(R u94 (R u90 Z1544 90) 94),Z2394,(R Z3313 u124 124)⟩,⟨⟨(R u1 Z830 1),Z4160,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1726,Z2648,Z3644⟩⟩,⟨⟨⟨Z163,Z3946,Z163,Z163⟩,(R u7 Z1143 7),Z2033,Z2832⟩,⟨⟨(R u90 Z472 90),Z4034,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u94 (R u90 Z1326 90) 94),(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨⟨Z700,(R Z4104 u100 100),Z700,Z700⟩,Z1566,Z2439,Z3372⟩,⟨Z919,(R Z1813 u100 100),(R u60 Z2664 60),Z3742⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3964 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1186,(R u121 Z2100 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,(R u90 Z1421 90),Z2335,(R u94 Z3200 94)⟩,⟨⟨(R u71 Z748 71),Z4121,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1597,(R u57 Z2490 57),Z3443⟩,⟨Z958,(R u37 Z1879 37),(R Z2748 u113 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1911 37),Z2780⟩,⟨⟨(R u7 Z344 7),Z3986,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1220,(R Z2166 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4072,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1531 90) 94),Z2373,Z3263⟩,⟨⟨Z799,Z4145,Z799,Z799⟩,Z1657,Z2613,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z1988 71) 101),Z2803⟩,⟨⟨(R u65 Z415 65),Z4004,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1256 u26 26),Z2221,Z3105⟩,⟨⟨Z599,Z4090,Z599,Z599⟩,Z1553,Z2406,Z3319⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4167,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1732,(R u60 Z2652 60),Z3661⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3950,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1161 71),Z2057,Z2839⟩,⟨⟨Z479,(R Z4038 u100 100),Z479,Z479⟩,Z1355,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z714 7),(R Z4108 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1572,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3384⟩,⟨Z926,Z1822,Z2700,Z3749⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z3968 u14 14) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,Z2112,Z2887⟩,⟨⟨Z523,Z4055,Z523,Z523⟩,(R u90 Z1431 90),Z2346,Z3225⟩,⟨⟨Z758,Z4125,Z758,Z758⟩,Z1602,(R u57 Z2503 57),Z3469⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),Z2757,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u101 Z1933 101),Z2786⟩,⟨⟨(R u71 Z367 71),Z3990,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,Z2170,(R u121 Z2938 121)⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,(R u94 Z1536 94),Z2381,Z3298⟩,⟨⟨Z805,Z4149,Z805,Z805⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u59 59) u179 179),Z3559⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,(R u94 Z1104 94),Z2011,Z2808⟩,⟨⟨Z444,Z4008,Z444,Z444⟩,(R u121 (R u90 Z1271 90) 121),Z2256,(R u57 Z3112 57)⟩,⟨⟨Z626,Z4094,Z626,Z626⟩,Z1557,Z2412,Z3324⟩,⟨Z876,Z1755,(R u60 Z2656 60),Z3668⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3954,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z2858⟩,⟨⟨Z494,Z4042,Z494,Z494⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3166⟩,⟨⟨(R u7 Z723 7),(R Z4113 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2464,Z3390⟩,⟨Z940,(R (R Z1839 u44 44) u164 164),(R u37 Z2712 37),Z3756⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3972 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,Z2126,Z2900⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,Z1447,Z2356,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2562 u58 58) u178 178),Z3488⟩,⟨Z977,(R u101 Z1892 101),Z2764,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),Z2769⟩,⟨⟨(R u7 Z336 7),(R Z3978 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2910 u116 116)⟩,⟨⟨Z544,Z4065,Z544,Z544⟩,(R Z1473 u157 157),Z2366,Z3255⟩,⟨⟨(R Z782 u14 14),Z4136,(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z2793⟩,⟨⟨(R u1 Z389 1),Z3995,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1232,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨Z583,Z4083,Z583,Z583⟩,(R u94 Z1541 94),Z2388,Z3306⟩,⟨⟨(R u1 Z817 1),Z4156,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1712,(R (R Z2643 u113 113) u116 116),Z3633⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u7 Z1137 7),Z2029,Z2824⟩,⟨⟨Z467,Z4013,Z467,Z467⟩,(R u121 Z1280 121),Z2276,(R u57 Z3124 57)⟩,⟨⟨(R u94 Z681 94),Z4101,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1563,Z2432,Z3352⟩,⟨(R Z889 u26 26),Z1787,(R u60 Z2661 60),Z3696⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3960 u14 14),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1182,Z2086,Z2872⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,Z1391,Z2329,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z742 71),Z4118,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,Z2485,Z3425⟩,⟨Z948,(R u37 Z1874 37),(R u101 Z2734 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1907 37),Z2773⟩,⟨⟨(R u7 Z341 7),Z3983,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1212,Z2158,(R u57 Z2925 57)⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,(R u94 (R u90 Z1527 90) 94),Z2370,Z3260⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,(R u94 Z1643 94),Z2594,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),Z2797⟩,⟨⟨(R u1 Z401 1),Z4001,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1251 57),Z2218,(R u121 Z3040 121)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,(R u94 (R u90 Z1545 90) 94),Z2395,(R Z3316 u124 124)⟩,⟨⟨(R Z833 u145 145),Z4161,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1727,(R u60 Z2649 60),Z3645⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,(R u7 Z1146 7),Z2034,Z2833⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z707 7),(R Z4105 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1568,Z2450,Z3373⟩,⟨Z921,(R Z1814 u100 100),(R u60 Z2665 60),Z3743⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3965 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,(R u121 Z2102 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,(R u90 Z1422 90),Z2340,(R u94 Z3204 94)⟩,⟨⟨(R u71 Z749 71),Z4122,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1598,(R u57 Z2493 57),Z3445⟩,⟨Z961,(R u37 Z1880 37),Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,(R u37 Z1913 37),Z2781⟩,⟨⟨(R Z360 u136 136),(R Z3987 u100 100),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1221,(R Z2167 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4073,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1532 90) 94),Z2374,Z3292⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,Z1659,(R (R Z2615 u59 59) u179 179),Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨(R u65 Z424 65),(R Z4005 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1265 90) 121),Z2222,(R u57 Z3106 57)⟩,⟨⟨Z618,Z4091,Z618,Z618⟩,Z1554,Z2408,Z3321⟩,⟨Z865,Z1734,Z2653,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3951,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u71 Z1163 71),(R Z2059 u100 100),Z2841⟩,⟨⟨(R u90 Z482 90),Z4039,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1358,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z716 7),(R Z4109 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1574,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3385⟩,⟨Z932,Z1825,(R u37 Z2703 37),Z3752⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3969 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1194,Z2117,Z2888⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,(R u90 Z1432 90),(R Z2351 u14 14),Z3226⟩,⟨⟨Z764,Z4128,Z764,Z764⟩,Z1603,Z2541,Z3470⟩,⟨Z969,(R u101 Z1889 101),Z2758,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z2788⟩,⟨⟨(R u71 Z368 71),Z3991,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,Z2183,(R u121 Z2940 121)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,(R u94 (R u90 Z1537 90) 94),Z2382,Z3299⟩,⟨⟨Z807,Z4151,Z807,Z807⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2620 u59 59) u179 179),Z3608⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,(R u94 Z1117 94),Z2022,Z2811⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,(R u121 Z1274 121),Z2262,(R u57 Z3116 57)⟩,⟨⟨Z632,Z4095,Z632,Z632⟩,Z1558,Z2414,Z3325⟩,⟨Z877,(R (R Z1760 u66 66) u100 100),Z2657,Z3670⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3955,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z2859⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z725 7),Z4114,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2470,Z3413⟩,⟨Z942,(R (R Z1842 u44 44) u164 164),(R u37 Z2714 37),Z3757⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3973 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1198,Z2135,(R Z2906 u116 116)⟩,⟨⟨Z535,Z4060,Z535,Z535⟩,(R (R Z1469 u30 30) u157 157),Z2358,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3489⟩,⟨Z982,(R u101 Z1895 101),Z2765,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
