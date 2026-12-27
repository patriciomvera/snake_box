import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 647212) (lf 57349) (lf 57349)) (lf 53328528744465) (lf 46734412161093) (lf 128108608430249)) (node (node (lf 110512261243017) (lf 14362001475) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 663631) (lf 8523833403)) (node (lf 46730922074117) (lf 35737416622125) (lf 9076798001593970114710) (lf 3178821)) (node (lf 972865490711134356) (lf 4501284809600976371738) (lf 53332690051153) (lf 819207))) (node (node (node (lf 1089541) (lf 14228553812) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 98530627489893313900199942) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824421) (lf 14027399313) (lf 140204243140798)) (node (lf 117108525670533) (lf 3691405347) (lf 6376104027) (lf 3342675)) (node (lf 18143888236565) (lf 35738356211759) (lf 1859683) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 12214632502) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 114912455614661) (lf 1007667)) (node (node (lf 3288604689) (lf 14227898452) (lf 3288604689) (lf 3288604689)) (lf 58827026571307) (lf 8043744303020015894674) (lf 3326211)) (node (lf 84023517546408279781031942) (lf 12148056213) (lf 53332555767837) (lf 3252619)) (node (lf 4228128799) (lf 140200686117039) (lf 61029808365607) (lf 109961632350236))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 630851) (lf 974903)) (node (lf 1812127763) (lf 7449485359) (lf 531476438915366982) (lf 3227925)) (node (lf 17593863946260) (lf 135802505322663) (lf 105785658228184424664121374) (lf 12483354682)) (node (lf 14966579351) (lf 70373106761760) (lf 9076843046387410583718) (lf 109962437656616)))) (node (node (node (node (lf 286739) (lf 15033172012) (lf 286739) (lf 286739)) (lf 88521357631641) (lf 46734143692805) (lf 8255299691)) (node (node (lf 7379454317793297612932) (lf 819267) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486322024707295297670) (lf 1712335) (lf 69827243663455)) (node (lf 99516071190675) (lf 35737416605713) (lf 123709622509769) (lf 3227975)) (node (lf 1269787) (lf 12550840477) (lf 436900847076114464) (lf 17046683655))) (node (node (node (lf 4630585349) (lf 15436513382) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773776) (lf 7896134315035445444742) (lf 1958065)) (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 128104447402121) (lf 5839167571) (lf 8658083905)) (node (lf 7822230220957683957892) (lf 12282405043) (lf 6376087635) (lf 3277149)) (node (lf 144131132739452940) (lf 69823350956063) (lf 7181492323) (lf 123155503644696))) (node (node (node (lf 73735) (lf 12482797626) (lf 73735) (lf 73735)) (lf 55528088969251) (lf 119310502125705) (lf 549504032302579762)) (node (node (lf 10805715081) (lf 14362116182) (lf 10805715081) (lf 10805715081)) (lf 12483674283) (lf 50583239802900) (lf 3227913)) (node (lf 100615985504407) (lf 30239992635415) (lf 12839366271999406604316) (lf 10201653272)) (node (lf 6375596059) (lf 140200551866551) (lf 4353900032388126785574) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 116561118134336) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 745539) (lf 7986798679)) (node (lf 3025491222364862709779) (lf 7449600047) (lf 4353854987594686316566) (lf 3277079)) (node (lf 88520954929301) (lf 1107989974220161174) (lf 123710025195679) (lf 1597575)) (node (lf 18144022470681) (lf 12953575601) (lf 7047274597) (lf 117659019165736)))) (node (node (node (node (lf 1335429) (lf 12215287862) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 55531042021381) (lf 69826438324327)) (node (node (lf 42334217805837) (lf 17046683715) (lf 42334217805837) (lf 42334217805837)) (lf 26940786663433) (lf 1712209) (lf 4722938507100450308158)) (node (lf 117110136283283) (lf 11879702697) (lf 123709622493337) (lf 3244363)) (node (lf 10404368998033204142098) (lf 1581213) (lf 123710025179297) (lf 10200907800))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 44535120453701) (lf 1712305)) (node (node (lf 1695919) (lf 819279) (lf 1695919) (lf 1695919)) (lf 792726454291169416) (lf 5839151123) (lf 3187075)) (node (lf 30238650343447) (lf 12550856883) (lf 14967070931) (lf 3318163)) (node (lf 10805813403) (lf 69823216705567) (lf 126459072495778) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 13893058618) (lf 1122439) (lf 1122439)) (lf 55528088969221) (lf 128107668906121) (lf 1859795)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 26941055082509) (lf 119311307415701) (lf 3326221)) (node (lf 118209782145171) (lf 531458844581576726) (lf 69825498701915) (lf 11275395112)) (node (lf 10805829787) (lf 140200551833759) (lf 131407143526599) (lf 139648446742556))) (node (node (node (lf 79791760533807327459983364) (lf 126456722931776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120685952352403462) (lf 1794243) (lf 17114783959)) (node (lf 10403111059) (lf 16040468655) (lf 119311441649815) (lf 3211559)) (node (lf 119307817394327) (lf 1531963) (lf 140202699612375) (lf 1105999)) (node (lf 53330676293663) (lf 581699) (lf 7047274537) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 1597620) (lf 1335443) (lf 1335443)) (lf 123705863938193) (lf 109964384813188) (lf 13503584176538449985582)) (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (lf 468400752277372964) (lf 12396576851988690042896) (lf 140204310388927)) (node (lf 99516071190661) (lf 11879653521) (lf 1008925627905638552) (lf 3342673)) (node (lf 102815008776339) (lf 35738356244535) (lf 123709958062240) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 13893025846) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 468418346611163204) (lf 974931)) (node (node (lf 5435957261) (lf 17046683727) (lf 5435957261) (lf 5435957261)) (lf 1044931881915957384) (lf 14295916691) (lf 3252619)) (node (lf 47832446984211) (lf 12550824083) (lf 53332555817045) (lf 3244399)) (node (lf 720662262378037388) (lf 140200686117051) (lf 55531914428452) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 12483067962) (lf 1122313) (lf 1122313)) (lf 92370051022980) (lf 8560262138234951729288) (lf 2023543)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 26391299260428) (lf 117112082825364) (lf 3260687)) (node (lf 7896026205551422750854) (lf 105015642841255) (lf 69825498701855) (lf 1474695)) (node (lf 10671579287) (lf 35738356162593) (lf 135805189808295) (lf 102265856147496))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 6241755205) (lf 16577650871)) (node (lf 46730922074131) (lf 16040583343) (lf 8191327264458147414166) (lf 3260721)) (node (lf 119307280490633) (lf 549473243359494186) (lf 9371954918371161129118) (lf 14362001415)) (node (lf 35736342732817) (lf 1630403) (lf 57731139051561) (lf 12885426220))))) (node (node (node (node (node (lf 155653) (lf 1695788) (lf 155653) (lf 155653)) (lf 53330676293657) (lf 55530505183301) (lf 15638012073)) (node (node (lf 6198790635083801870468) (lf 14362894422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 647239) (lf 8255266875)) (node (lf 46731190509573) (lf 35737416622121) (lf 123709622509781) (lf 3195205)) (node (lf 972861642219094152) (lf 12819325083) (lf 53332690051105) (lf 1106020))) (node (node (node (lf 872488965) (lf 14362771542) (lf 872488965) (lf 872488965)) (lf 7084274890716363292816) (lf 98531217785703672605851654) (lf 1144045712428351662)) (node (node (lf 1187975) (lf 139651399532616) (lf 1187975) (lf 1187975)) (lf 92919941079177) (lf 15101206673) (lf 140203706269886)) (node (lf 117110136348821) (lf 3691405331) (lf 6241869907) (lf 3178845)) (node (lf 18143888187405) (lf 35738356211743) (lf 6913040483) (lf 13892780056))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 8338730055520019054755) (lf 119310502125765) (lf 811091)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 32438613270563) (lf 1744981) (lf 3350935)) (node (lf 87421443301523) (lf 99517749035156) (lf 53332555702301) (lf 3187075)) (node (lf 6375612447) (lf 140200686117023) (lf 61029808136231) (lf 10469629980))) (node (node (node (lf 40133852209157) (lf 109964048269376) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 876621) (lf 8523800679)) (node (lf 3422740499) (lf 7449468971) (lf 531476438915366934) (lf 3277077)) (node (lf 13745371906056) (lf 135801968320663) (lf 105785658223678075989245982) (lf 12885426183)) (node (lf 14966841503) (lf 576496490592469024) (lf 9076870068535266164902) (lf 11274936360)))) (node (node (node (node (lf 9518817198302440767492) (lf 819244) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 55530236715013) (lf 7449960491)) (node (node (lf 7379454317793767399558) (lf 1597540) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1384489) (lf 1695943) (lf 69827243663423)) (node (lf 117108257235091) (lf 35737416572945) (lf 123709622509721) (lf 3342663)) (node (lf 32437673631771) (lf 1532085) (lf 576514084926357536) (lf 17046757502))) (node (node (node (lf 2483134469) (lf 17047126142) (lf 2483134469) (lf 2483134469)) (lf 8265006124671490523280) (lf 8486430125394151096454) (lf 16040927409)) (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 97318121808009) (lf 6107603027) (lf 70927023611969)) (node (lf 1237015) (lf 12550840499) (lf 8255168603) (lf 3211615)) (node (lf 414348759850500116) (lf 34638576148511) (lf 6913024035) (lf 10201366552))) (node (node (node (lf 188423) (lf 13087752250) (lf 188423) (lf 188423)) (lf 55528357404707) (lf 119311039013061) (lf 2023651)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 12483649698) (lf 46734747664404) (lf 3326217)) (node (lf 118208171548823) (lf 34638307581975) (lf 12839352759550854397980) (lf 10469212167)) (node (lf 4228112407) (lf 140200551866543) (lf 4353927054535982366758) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 117660629778496) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 876635) (lf 7986798647)) (node (lf 10134659219) (lf 11879702699) (lf 122610110882003) (lf 3195163)) (node (lf 84122774184073) (lf 1107986125593821334) (lf 140202833862871) (lf 13422362631)) (node (lf 35736342749213) (lf 12953575585) (lf 57731273498697) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 12483723322) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 97926090784102505085681668) (lf 61030076833839)) (node (node (lf 9887797112474236461060) (lf 17047249022) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727649128487) (lf 53331750395977) (lf 4722938507100450177086)) (node (lf 86321931657349) (lf 12953460911) (lf 119311307448473) (lf 3260747)) (node (lf 10404369013426501148690) (lf 1482909) (lf 123709622460577) (lf 12080840728))) (node (node (node (lf 2508919334607006007301) (lf 13087719478) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3422871587) (lf 40136939708425) (lf 130857454665904)) (node (node (lf 927837191354318982) (lf 1695844) (lf 927837191354318982) (lf 927837191354318982)) (lf 1044931881915957412) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 47830836387863) (lf 12282388643) (lf 14967070875) (lf 3342687)) (node (lf 10537361557) (lf 69823216672815) (lf 57181383442500) (lf 10469343260))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 55528357404677) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 26391299309604) (lf 118761551708356) (lf 3162383)) (node (lf 118209782210711) (lf 531454995955236886) (lf 53332690034719) (lf 360455)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 131407143526567) (lf 11274649640))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196643) (lf 14631420098) (lf 17114783927)) (node (lf 7748434236364146507923) (lf 12819226795) (lf 135804653068487) (lf 3227943)) (node (lf 119307280507017) (lf 34638576115755) (lf 122610245099679) (lf 1695879)) (node (lf 18143888220177) (lf 680003) (lf 57731273269289) (lf 1474604)))) (node (node (node (node (lf 1597587) (lf 13423247432) (lf 1597587) (lf 1597587)) (lf 106113677861009) (lf 116561454579844) (lf 17114718439)) (node (node (lf 385055) (lf 117661166649416) (lf 385055) (lf 385055)) (lf 468396903785332744) (lf 12396644407632502292496) (lf 140203773386943)) (node (lf 117108257235077) (lf 12953460881) (lf 977398781112287384) (lf 3227987)) (node (lf 837756402579759250) (lf 35738356244527) (lf 123709957996704) (lf 10201096216))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 12013838499) (lf 468414498119122952) (lf 974899)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 1044931881915941000) (lf 14698602707) (lf 3260675)) (node (lf 47832447049751) (lf 6863008549520194945170) (lf 53332555816989) (lf 3285391)) (node (lf 1302559) (lf 106115691372719) (lf 57181383196708) (lf 105563585773596))) (node (node (node (lf 13745036271621) (lf 126456320278586) (lf 13745036271621) (lf 13745036271621)) (lf 98967120789636) (lf 8560262142083443769480) (lf 1040503)) (node (lf 1812111379) (lf 1433647) (lf 118761551593620) (lf 3293455)) (node (lf 1253401) (lf 105015642841239) (lf 69825364451415) (lf 12214255623)) (node (lf 12819095707) (lf 70922862583857) (lf 9076870068535266394310) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 1695939) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 5167947789) (lf 1144050110474928310)) (node (lf 46731190509587) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 3309873)) (node (lf 119307817394313) (lf 549473243359494170) (lf 9371954918370892693662) (lf 14362402902)) (node (lf 53328528777233) (lf 1728707) (lf 7047028777) (lf 548908))))) (node (node (node (node (node (lf 286725) (lf 14227767340) (lf 286725) (lf 286725)) (lf 53330676293649) (lf 42336097181701) (lf 128108541313192)) (node (node (lf 7379382255801213173892) (lf 15033172035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 778319) (lf 8255135803)) (node (lf 10182728842672787832836) (lf 35737416605737) (lf 119311441764553) (lf 3227973)) (node (lf 972865490711134344) (lf 855786745484361882) (lf 53332689952801) (lf 15435874311))) (node (node (node (lf 1409359877) (lf 15033860192) (lf 1409359877) (lf 1409359877)) (lf 8264866511433774596240) (lf 98531217821735768159698950) (lf 1958121)) (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 128104447402149) (lf 1008921229322158224) (lf 1148553160883421374)) (node (lf 117110136283269) (lf 3959840803) (lf 8255152219) (lf 3195229)) (node (lf 51129505521685) (lf 69823350956087) (lf 7181475939) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 119311039013063) (lf 811059)) (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 58827831877675) (lf 46734814781461) (lf 3178761)) (node (lf 100615582834835) (lf 1499191) (lf 51132995575837) (lf 3219847)) (node (lf 2080595991) (lf 105015911309487) (lf 4353927054535982596166) (lf 13892812828))) (node (node (node (lf 40134925950981) (lf 12885549120) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 745551) (lf 8523800663)) (node (lf 5570224147) (lf 4228243495) (lf 531472590289027094) (lf 3211543)) (node (lf 17593863946248) (lf 855784546461073558) (lf 123710025195735) (lf 12886007872)) (node (lf 8191210140627843104918) (lf 576496490592469024) (lf 9076870067985174806694) (lf 13892911144)))) (node (node (node (node (lf 1106053) (lf 15435874348) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 55531042086981) (lf 549499634860179498)) (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 1827023) (lf 69826438225983)) (node (lf 99516339626131) (lf 11215841098488869093392) (lf 119311441666201) (lf 3162443)) (node (lf 32437539397651) (lf 1532061) (lf 576514084926259232) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 8486466157489704943750) (lf 1908945)) (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 128104984289445) (lf 5704933395) (lf 8657838145)) (node (lf 30238247673875) (lf 12148170915) (lf 6107586587) (lf 3244383)) (node (lf 414348759850500108) (lf 69823216705591) (lf 106993846205060452603936802) (lf 126454038577176))) (node (node (node (lf 319495) (lf 109963645616186) (lf 319495) (lf 319495)) (lf 24741763391493) (lf 119310502109321) (lf 2023635)) (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 26941055131685) (lf 414377900465750036) (lf 3178765)) (node (lf 118209782161559) (lf 279253416822489110) (lf 1826911) (lf 10470088732)) (node (lf 6375596055) (lf 140200551866527) (lf 128108608643239) (lf 10469802012))) (node (node (node (lf 40134926082057) (lf 123158187999296) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 7986667575)) (node (lf 10403094675) (lf 11879702695) (lf 122610110881991) (lf 3178785)) (node (lf 119307280507029) (lf 1107989974220062870) (lf 123710025162911) (lf 13422878792)) (node (lf 53328528793629) (lf 106115624206496) (lf 57731273498665) (lf 11275108392)))) (node (node (node (node (lf 1204359) (lf 12886376512) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 97926681079912863791333380) (lf 69826438291503)) (node (node (lf 10470137988) (lf 13422420040) (lf 10470137988) (lf 10470137988)) (lf 26940786647049) (lf 53331750395921) (lf 4722938507099913306174)) (node (lf 99516339658901) (lf 106114751733905) (lf 123709622395033) (lf 3342667)) (node (lf 87421711769747) (lf 105565599989916) (lf 123709958062288) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (lf 6644097059) (lf 44535120437257) (lf 1007735)) (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 14430150867) (lf 3219847)) (node (lf 47832447000599) (lf 12282388627) (lf 14698569883) (lf 3195235)) (node (lf 10805813397) (lf 69823216672799) (lf 57181383442468) (lf 12080873500))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 99517145063587) (lf 7969930299079227113608) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 15435874404) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 216197523944275980) (lf 118761551708308) (lf 3211535)) (node (lf 6715326495144419672198) (lf 531458844581478422) (lf 69825498701911) (lf 1105964)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 135805726941383) (lf 12080971816))) (node (node (node (lf 92919001325701) (lf 13422362691) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 5436448837) (lf 16577781975)) (node (lf 1220629) (lf 12819226791) (lf 135804116066455) (lf 3309863)) (node (lf 88520954912905) (lf 34638576050203) (lf 140202699579551) (lf 14227767303)) (node (lf 35736342732825) (lf 811075) (lf 7047258185) (lf 12214255660)))) (node (node (node (node (lf 1597603) (lf 1474639) (lf 1597603) (lf 1597603)) (lf 123705863905425) (lf 1630279) (lf 16040911023)) (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (lf 468400752277372936) (lf 15101206729) (lf 140204243271902)) (node (lf 117110136316053) (lf 1466419) (lf 1008925627905540248) (lf 3277139)) (node (lf 981886983952629915) (lf 35738356244511) (lf 1013431976446263456) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 15235063971) (lf 468418346611163144) (lf 1007715)) (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 14430134419) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 12148170917) (lf 51133398294557) (lf 3309935)) (node (lf 2214846491) (lf 106115691372703) (lf 1892455) (lf 10469531676))) (node (node (node (lf 22541129293829) (lf 139650460008506) (lf 22541129293829) (lf 22541129293829)) (lf 1368103) (lf 8560262142083443753096) (lf 974951)) (node (lf 3422724115) (lf 3288719399) (lf 1761367) (lf 3326223)) (node (lf 18143619768329) (lf 100617327796375) (lf 69825364418591) (lf 12214919222)) (node (lf 14966579355) (lf 35738289045536) (lf 9076870068535266394278) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 14227767363) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 414375151351136268) (lf 8523833451)) (node (lf 15944596496389) (lf 1450033) (lf 9076770979996205891734) (lf 3277119)) (node (lf 720660063086346376) (lf 549473243359428634) (lf 9371950412022486253726) (lf 15033171975)) (node (lf 53330676293661) (lf 1859779) (lf 15638257865) (lf 1597484))))) (node (node (node (node (node (lf 286727) (lf 14362001452) (lf 286727) (lf 286727)) (lf 87046200935750735069642768) (lf 55531042054213) (lf 7449960547)) (node (node (lf 7379454313395251101828) (lf 15033983072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 909391) (lf 2089087)) (node (lf 86321931657363) (lf 26941055115281) (lf 119311441764505) (lf 3211591)) (node (lf 972865490711117960) (lf 1581243) (lf 576514084926357584) (lf 15436144742))) (node (node (node (lf 2483101701) (lf 1474660) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624773784) (lf 127008023060679) (lf 1958097)) (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 97318121824393) (lf 1728595) (lf 8658083937)) (node (lf 6641530511650192507012) (lf 3959840787) (lf 6241869851) (lf 3244381)) (node (lf 51129505521677) (lf 69823350956079) (lf 6778806307) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 24741763391523) (lf 114912455614601) (lf 679987)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11678343330) (lf 50583239802948) (lf 3211529)) (node (lf 118207768879251) (lf 34638307680279) (lf 105180088500219139439820828) (lf 10200743943)) (node (lf 4228112411) (lf 105015911309471) (lf 4353927054535982596134) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 13893107776) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 876623) (lf 8523800631)) (node (lf 5570256915) (lf 7449468967) (lf 531476438915268630) (lf 3227927)) (node (lf 17593863929864) (lf 1107989974220161190) (lf 140202833862875) (lf 1597447)) (node (lf 1318945) (lf 70373106647072) (lf 1908841) (lf 116559507521576)))) (node (node (node (node (lf 1204357) (lf 17046683692) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 55530505150469) (lf 1957999)) (node (node (lf 24740957888517) (lf 15436636262) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 1958095) (lf 4722938507100450308190)) (node (lf 117108525670547) (lf 106114751783081) (lf 123709622493385) (lf 3195211)) (node (lf 50031738724379) (lf 1581237) (lf 576514084792041504) (lf 92369177608216))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 2617548835) (lf 1646665) (lf 1908913)) (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 128104447385737) (lf 6107619411) (lf 3162371)) (node (lf 47830433718291) (lf 12148170899) (lf 4501428942933745877018) (lf 3277151)) (node (lf 414348759850450956) (lf 69823216705583) (lf 15504007331) (lf 139648178307096))) (node (node (node (lf 581639) (lf 12482895930) (lf 581639) (lf 581639)) (lf 55528357437477) (lf 128106595131529) (lf 2023603)) (node (node (lf 11879587985) (lf 15033204832) (lf 11879587985) (lf 11879587985)) (lf 26941055131661) (lf 50583239688212) (lf 3195149)) (node (lf 100615985488019) (lf 531458844581576742) (lf 53332690034775) (lf 11274616839)) (node (lf 6375858207) (lf 140200551833775) (lf 128108608413863) (lf 126454307012636))) (node (node (node (lf 79790579942186610048679940) (lf 12885721152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 1794255) (lf 17114783975)) (node (lf 12013707411) (lf 12819243183) (lf 122610110881943) (lf 3277089)) (node (lf 88520954929289) (lf 9076653868811560468630) (lf 140202833862815) (lf 1695751)) (node (lf 35736342749209) (lf 565315) (lf 7047274569) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 1474627) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 117111478853765) (lf 13503516619794991923246)) (node (node (lf 253969) (lf 13893173320) (lf 253969) (lf 253969)) (lf 216195324652584968) (lf 53331750363153) (lf 4722938504900890050622)) (node (lf 117108525703317) (lf 12953460905) (lf 1008925627905638600) (lf 3178833)) (node (lf 120407194837147) (lf 1564735) (lf 1013431976446263456) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 12214460470) (lf 11074084997) (lf 11074084997)) (lf 3615787041520735256611) (lf 57729796874249) (lf 974947)) (node (node (lf 2214731789) (lf 15436734566) (lf 2214731789) (lf 2214731789)) (lf 1044928033423917192) (lf 14698586323) (lf 3227907)) (node (lf 30238650327059) (lf 12550824099) (lf 122060489244826) (lf 3211631)) (node (lf 10537312397) (lf 96114251522628260181950494) (lf 468429893160960036) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 99517145063557) (lf 8560226109437932765320) (lf 135255098540210)) (node (node (lf 1204243) (lf 17046683748) (lf 1204243) (lf 1204243)) (lf 26391299309580) (lf 972894631594852500) (lf 3244303)) (node (lf 7895918115861830975622) (lf 4353710854812276670486) (lf 53332690001951) (lf 1474567)) (node (lf 14966595743) (lf 1581121) (lf 131407143297191) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774371) (lf 6241787981) (lf 16577781943)) (node (lf 15944596496403) (lf 16040452263) (lf 9076798002144061571270) (lf 3326247)) (node (lf 119307817394325) (lf 279255615845777434) (lf 8265145767599913156766) (lf 14228185172)) (node (lf 53328528777241) (lf 1614019) (lf 7047258153) (lf 12482723884)))) (node (node (node (node (lf 873787397950718084) (lf 1695924) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454617) (lf 56630687899719) (lf 17114718383)) (node (node (lf 647215) (lf 13422592072) (lf 647215) (lf 647215)) (lf 468400752277356552) (lf 123709085524113) (lf 140204243271870)) (node (lf 99516339626117) (lf 3959873587) (lf 1794139) (lf 3293523)) (node (lf 1286173) (lf 69823350956091) (lf 123709555343520) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 468418346611146760) (lf 1007699)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 32438747504683) (lf 14698569875) (lf 3293443)) (node (lf 84023517438318590189256710) (lf 12148170901) (lf 53332555767885) (lf 3342703)) (node (lf 2214846487) (lf 140200686117047) (lf 61029808365639) (lf 13087506460))) (node (node (node (lf 40133315338245) (lf 12885450816) (lf 40133315338245) (lf 40133315338245)) (lf 30239321546787) (lf 647245) (lf 974935)) (node (lf 5570207763) (lf 4228259887) (lf 52232641372183) (lf 3195157)) (node (lf 18143619751945) (lf 105015642742935) (lf 105784551419033653416149022) (lf 12482723847)) (node (lf 12819095703) (lf 70373106761776) (lf 8781695141208057757862) (lf 13087604776))) (node (node (node (lf 110512261177481) (lf 14228676692) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 1695823) (lf 8523833435)) (node (lf 46731190542357) (lf 26941189365801) (lf 9076798002144061472918) (lf 3350935)) (node (lf 7969714099905612644488) (lf 549471593488007194) (lf 1843297) (lf 15033491552)) (node (lf 35736342700049) (lf 1613893) (lf 15638257833) (lf 13422362668))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda243fc279078a0d92000c05d10fe00043d883930fa909ce289811702fd000602d800104e621fc4d0c3930f190006139839300b2017c095887f04e61f0449c80010f8d1bae3758953871e1eea375c9390f7e1ab43e585150c06254a139c27300b61e4a35ac7bb127a1f2a296c6ad104a149e10b8191893a14542cf400190fe016c04b80250052000c000895d027e1b9435a86eb032214b429384cc84e7017c40d8025005209cc289896d8a1a20844ae882284e7180c095805910fe02d4010898112da09ca4cec3c1078602ca4a7c2b904720aea49dc279016509ce3ac87b5030606140838209003e02cc13988db86220ae243fc8db0bce017443f805f0fc2009c01485fd0fda253c3f748db80ba016c43f878f00be1f8409580250052016446d89a1127224ec4ad87e691b7017402d887f0f1e017c3f087e50fbe016401089a111b61ab43f58515093a11744ce811d09aa12dc23949a190fe267e02e87d4933b1f7c20d487f80b621fc05e802700460b643c8499b8ce60f441b4499984fa0ada4cac66f1323186c34f498b8a2a14344c888be90ff017c43f898b1327180c40d498b90fe017c4c586030ed9262e0c4812b00be02d4012802900b200844ca8877112e24a44c5889912b622744c981850306083c08480b3003e239c4cbc27306220ac24cac60310fd25fe244848b0836115243fc12b00be00940148059004221fc3b480570eb21db449c877712be256c28a877e90ff0624095805f016a00940148059004221fc43b881b125225fc4c589931131262e08e898b0685264e02f80250052256c44e850b12ba226a4c7c39907b925fe44b8877030a060c084811d003e239c44c82b712b609cc4ca889c92eb109c33a84fc92a7127420d845c91b702f405d83e690ff254c0c4812b017a02ec05a8027004a00a402c802111b621fc4ba81850a2a144c412895b104125d64a9802100b200a40128027016a02ec05e812b0312236c43f8965103e25d405e80bb129a209243fc93912fe1454286887f131e0adc4cb899902fa042400f82771325266649481770685265e4ad899192ba231a4bfc93912fe06140c181091302239c00f82b704e626444cac20f0165264600f82771322256c4c9c5b9118526462dc88d090ff21fc4ad8886931f145449c892911ce042407984a7099622fc4a6c6ad07cd236e09580b5004a00a402c8021104e24e44a688b31182256c4678515030a060c10788db01660bb415b494d85720aec4c782390a2a25344ad88ce931f0ae402a82bb030604244c088e692a7016c4a9898d8f320e3c3c9498b91ce0d044a0498984ea0ccc1b54987877e2616339869e929b222c4a688c09307007c4c0c3f707f211624bfc87b0912122c20d845692e309e44b883bb12fb193c1b6497b84ea0ccc1b2497985de25de0ea80b292eb083c4b9c311016525c61dd836492df0c3c13c82b892db1224245845a92a7017c4a9896b90c6259e1c7881a92a704ac02f8025005201644b389530ff125a618780b292a724f4404895b12a5259e05e802700460b624b2c2bb057208e412d4963871e25524b0c4b709a9257e20d845892bb12a4265495b8a82133a4acc7450dd5255e494834292a7254c3ff4955902a24e443449538fe624e44024951894e132a4a7c5a30b6d252e289894a929b144c00f894b8216060a4a4c603056d16e62d185b8928f21fc00f4945893a116a46dc8271116236a4a1c777114e02ca4a0c4b901e524fe43b876d11cd212e4258761003d24ee3f5893b0a2a061249ec515043e061249dc7db043e1faa49cc11d0a26060a49bc399120524d61d686929267028423686d50e8a1c3a498c36706d6077c0ab492f896a13f2496c541125707f42c54929865e0cb400f492783b203c40aa49258aaa162a491c305124307d41f3491f896a13ea48ec4b70cad246e13385c6923312d427b4917821612e426a4915843a02ca489c20d0165244618b820d07d9243e05080730da61d0c362490d8cd6171c32283528dbb1c2c361c0a10d861b7247cc3ff099523c610183e091df128c2cd48ed91e2186c45088f9121a193432c86710ce620d440d889f0ffe225c43b838f10c611cc2d1889b071621341cc831f11da23ba486c8f911e2186c450876d112e21dc215861f0c1e1a8440d86250c4e18a41c7839307161ffc23987c1121a20d41e8890f113619a444f88a10b46171c2da825d048a093c15987e0921f12ec29b850101e2066a486c863072e0d141e981d50b36242444e490b872e24260fe88fc920f168c482c24f0b69240e18283dc9203003c00c825891ff08f42d848fd8d5a0f8247dc1af0356023c0c6818b0d73002c05086b30e8a1b5235bc00b0d721ada47cc8f10c3623d445048f7877e0f241ca48f18d3a19bc45088f111eb17a444f48f3814a029c1e948ed8a3e225443a876b0a6e0e2c0c488ed109923c634e8673106a1ffc33788a10ce2226c35183970cb2193444b8877112a21d43b5889f08e6168c28f853703120e0c426831f11da23be44c83510b6604d41ff879f1036047426c48ed863e168c1a7835106f616d42d9826902721a0c129840d11d7002c23686b70e821c42474c219041602ca473c25504ae007a472c5ff04fa0ae2471c84d10b2214c20384c691c304ec2ab83a311bf138c323835091bb14ec2a7858a91b7042408c8255003d) (q (ReplayFast.packedGroup 6 0x14c0ab415980a605620aac05302a90a1e02a8286850b0154142428980aa0a222bcc48d0af113061fd84c088330fdc20c48ff87fa23fa2d8c3fd0b6115f6246857c8aef12342bb457b891a15ea216c3f9085910a61fc84288c47123c311442b87f210aa044c0510111077624681dc924f014c4934a6f877e0fb2536c5a30b8d29ae33a84270bb529a62548a67826a138a36cc6d901411ace359800a94cb099c14d4a63880e10e24bcc0cf12f1298632285b48e1f05441b446f9893a14242ca446d88da185c38787450e6d1bbe37c873b0ddd297e03d8a35030e297601d809494b719e40a9836894b3014c02a878b0ce60dba52bc14d09f11d864288760847f08fc32b4a558aba156c49944c5898a131a27fc4ff01411bb630785e489ff1b4c3a186ec89f313e432684fe94a7190c2644a518cea109c27f4a4f8256060236cc73b0db1137e26f85c893e3196c4f84a4d8cbe198441e4a4b90ae21742aa8854947b28f4239441b87ee106a524c5fd0c3618ca523c05908b5291625484c6898b190c26285b692770da41b381491275290e0a2817c93af196c4eb4a418256138a51fc3bd077602ca51dca3b0bf617bc3f74a3d87ee0fe42294a3b8fc217c44504969862a25a251cc3cf07a202ca51bc14d030928d603d80d49467123c2448632946318fc2634a2f89521392310c27b0c421772516c12b09f528ae18b83ec8ec31d840594a298632289e03f82b8944712bc2a784e08d5f1d0c357800a8e0b1d043824a1f85ba0d3a4abc08105711b263a086c8925319bc30d85da91cf19bc2d7865682eb13f427f84bb0af1022e47381d503a603240f3878b143e234c5108873011605d410487d11446021c439878b1126255c151882b12520e2c1b2885d108a28961cc88fc92af1e2c44989571055288e03a852d0fe128861c7882a943f083c04547158e2a11b250ec31f0732282a4e6c64d09a5022e045882a91cf239c4154977896a141426a48e7815a1e2c45d808b0102082448a820d0fe21f4446988730a5b27f4228c305101d0aa624b843c844b0dac1b482f512ed022e154808b0072079c02c87af02ce1ebc44988bb07261f4407f88c5137e11ca045c2a9011603240f380590f5e1e2c4498085010624a40b38165025603243d7878b112622ec2288845026a23344e683430a5a239c3e88225097a03fc28484d5118914b61a181b10a5927360e883430a5b239c25e80f288a3032450e8451015a14b413c8223139a0dac32681b101e52876064897108a302cc0ea844f86ca0a8c1a142a983ce016415487ae8117079c02c87af01160aa607a816681171e2c064844f00b21ebc04584510c06020c01b8a1e81171e2c064844f00b2022c154882b03ce1ebc0b38165143a136409586550c9a12d41b588cd026a211250fc1e702ce20ac50c8a1d918a03fc50dc3930fa128661a1865509ad113e01c844f0109285e20384ca942b16a42d588ea942718fc2644a11826204b435c49ed880e27b2507c25d0539283613a8930941704d433683509413107c2e446d58daa0282503c5a30b89281618283e69407126405087170e861b4a500c13506a127fe17582c893fb1ab44fdc1fd07cd27e632185b493ef12a426449db81fe276a4fac15106d527ce0ed819c93e3198442247118e2211b24f7c1f507c127b62d185b293d7053427e49e984ba0a624f3c20302c127962a089de93c716dc32184ca93c3101c4ae49df880e133a4eec39706cd276e0fb89d980da059a4ebc65d11b127560a6836893a705bc15849d184ea0d9a389c7290d7b11b435e8712939f0dac0958160939b239c15b82b305de032c0594915841e24524e5c14d06d527263358267069d271e09a88cc938b012c0268352938717b413382989383099c2f9829a8dfb086c18a83ec876f02841db86d90e761bf24dfc4b709b126f60a480b29377079c1f049ad896e134a4d5c11b09ad26a62fb87cc934301dc20b8458933f186c34e4997893a16524c5c7cb0ace1f163e287bf08e50c4e18d831301651c3625080b28d631ac4386846c92db053421384fc92d7168c2da496386a20d3c09c826b04d21ae24a9c42d0c0210a249ec1db033508ae21389750ca21782113c227014a08aa489c6070b6507760ee85330af11a5e25484e28d2b10ec05f84388c6b1a5c31a86948dd71a041bc46b58c76190434942f18c3e0c44319405f85ee0bc415c405d8cce0eb41a8400180be0e4c02e800113521ec202fc001133d016e33c83688047109c280400180b6017c0118025017600043c981a9134109ce387846c80bf000409580bb00be02d401280290046016401082730dd60e4c4b589390d6a1d343b2877712b624f43bf46b592c624e435a89131316256c4a94913927226b40c2818312da0424473801f1356256c3dd8997122526ae1c7886c8d6b15fc0d486b48dd709cc00080bb00be009401186eb072606a43e046eb84e60e4c37549a58c060ae24bfc67306d11bae0108059025609cc05e80bb13521baa4b6c87b12fd1bae37583e68a5b0ca44d2427380be206c0958025005201644d5852d102a0854139896d030926e61e583cd016526de2dc886e936b15ac33886a093670eb4439452d817602f44d5852d07cd26c608b89af896a13524d6c603130126ae3da89a98046009405d80010351269e2aa8692934b09e41b249a38792) (ReplayFast.packedGroup 6 0x147c182824f07ce0a7c16c89e303ea018423d8ad494ff0e3c1c98a7f0bee1f3443785f703ea0f9c182880a94ff0e3c5668b0314fe2afc58988650ff221b4437824f13c616d454c840d0822191431b863d0c861694431852f0d6212740c680e9025e167c284886a957f2a140fa89ef07ce0e5c1cc83050fea203c40486730d42159c5464a8587261f445868a7b072e265455f4a7f871e29fc589886703ee2b745424a7f8afe0e4c1018b31060a2c344018add14fd2cee1c88afb1029057e1f381ff02be1b5414f82470d652ce62718b3782560da24fcc8150722209c3f987b5049e27e45594b3584060f9a599c66110212cc655b83e6965f0ed41d986d4965b09242da4b2b8fee248c3dc4b2980ce07fc0b34b2783f6163a592cb1d0f212c8e0fe83e096432be42648b05960e2c12013c299004e0a7258fcb0d16262c761cf8a7a96370b843484b1980da0a6a58bc5ab0b912c56025804902c92c4e1c78b1187261eea587c47708ea133a586c3930f652c2e1fd83fd0cad1ac638a86b10d821c04192883308292c2624084850b192c1e264847909952c1635e87290a911c8e57c86d30db21c8c397855f0952257426484790a9114be255818f0a7a2be42974b0387e60fbc2654b0183de0e741f04aff86060e6c1ef4afd8d022bcc56f816095f70e7c53d87f295f312ac29084c895ef12ac29c85510a5d2b7e34081cd15bd2bd636986d50e021acc25684c9099611e420a4af38382070c3494af1890e12143474aef8d02156456f4aed88221aca575c3930f612b9e3f28ae68ddb09743764ae9873e1a4a573c013003a006c39a4ae5851a16da571c6f304e12b86255853909912b7e1d8869295bb03fc2a08ab30356162c2538adb8312153429b4ad980b2059a3dfc0130f7d2b5e1cf89ee86ff06341bf4ad585b20b4c04982c50d621b32569c25d02560dba568c86715092b3e2548ab2959b012c02481629597107430785da95930e9c1d486be958f12643588716958b214453c4ac38d020e7c5514ac1920a1fca543c81f150d2afe3d987cf120e1f3255ec12b02c52aee1b3836b03be2ae60758156956f080c0fa87ca956b20e400e801300361dc2559c0ff156315042644aaf85ea0a1a556c68115452aae551883c9553101c2db4aa78a7214fc38a4aa5892e124c5494aa38cca269a550c6bf0e12108a54fc66b153b099c2f68a9b8b46172254cc5f9080e278a54bc23d0cad29e60098a78952b076c0f18536952715442ac89328403019c100816695230b0c2d58236951f0c1c04682d8951b200c53fc01314fd2a2e00d8740951312b42644a87803a006c0098768950b007400d80130ed90e06340869107020b8c3058a8381421cf430b4a818256017253fc01b003a1cc253ec65109ed29ee18283de94f3007400d884a8f7f00743df4a77858a11b251ec54d0b15254e1cb89478a9a1a82449c2bf0d71223e12f824705351b7624186dd0849222e127829e910f199c1a74883910a22b43be86b89033042c0a2881902fa21fc03d80b290f713e427d8675085521e603e84a101a921de32d89d705021cea430c5a50c9120ce2d3864890330ce425c8143033203ca3fec18702fa141c0ac47df8caa13622efc5df0c96178a3dfc01b0ecd1e761fb84d88eef19b4534401f8efe007a3b9c7490f391dc63ae87fc8edb1d943ef47698eb21efa3b3c777128d1d363bd87668e8b1e1c3a247438e9a1d0a3a0c7830e811cee3c5873a8e6b1d4439a47318eaa1cc2392c76d0e491c7e245895288e71dcc23946ff8ee21c7a023c0470dfd0fe602b83f8885b122c2164429891610a2215c48b08551c863b98720884b120c21244238906108a210c483084110961f8842488470fc4211442187e21082239c76908e5007600e84728027004c239401b803611ca00fc887003d1e763ce801e8ffb20cc00f47df90c2007a3dfc819003d1d9e441801e8e8b223c00f47438f7e007a3a0c88b003d1cee449801e8e6b1f7c00f47318ffa007a392c877003d1c8643d801e8e3f21e400f46ff8ece007a238c471003d0fe61fc801e87f70fec00f43f787ee007a1fec3fd003d1b0637f86c08def1bfc37b46d18dfe1b42365c6ff0d9512ce39884b281431cc4050400b8e62002a35dc73b0d751c6e3a0871a8de71d0437946e78e821b9a370c7410dc11c263a087088b5b1d142d642738e8a09ca359c7450d651c763a287248e071d1438146df8e8a1b7a367c7450d9d1b4e3a186d28b5b1cd42d644b38e3e12ca38dc71b09651b6e39084b28daf1c7425940a18db60282369c6d301411afe36b80a080171afc00546bb8d76002a360c6c10015258e3348962942b28cc51e4a1180962842470c66d11c111b6243846c93030fd450a495f9302257a53ac5ed120d243e024890e845719d41154a298c0628a2310c66f0c4129ce25b85369343144c4d04a718bd225aa4a9c3f912a521fe198887e80bb0c7c02e4271809a09c2136c04d04d904f6025813c84df013413744b387e612ca2d6c3f50b59186624386188933120424c441587de105230bc4870c2d158e24285628abf12142af4561890a1582209c3ef082501ce024807280e30124038406f809201ba212c04f0849108e02784228843013c210449b8902126a0a0c04b028104fe025813e810f0144043408380a2020a042c0510109129624484a482af))) (q (q (ReplayFast.packedGroup 6 0xd9a61dc1e30a01188e3118632987300e41584c37866a055a61ac4b9186619541a14c3384aa095c1fd4c318832135a617c05300aa0daa616c279079e0d9a615c2b3006e0ae2506c3331419274619989d0967f2cfc2724c298942115a600c27d06d503c60788c00984f0c743244c25846209b2611c663074e18543484c218a82162a60fc1fd0f19307612a82570e75306e2a08c1987261eda60bc41b08ad3056208890e98271354269811107ed30461e08c0f8c3e1a7a606c667165e1b542ac86929817123c246869c86af0c7c1d683569813020415d4c0787e60fbc2664c0580fe0aea601c6ab154530060ec815697ff140c26a4bfd8ace1a825fdc33305020daa5fcc08703092fde0c080350309173e2e7842a97eb00441434bf38072106a5f8c33307f127d615980cb056d25f619a89f488931124214436592fa0d925f7c41f0cca15542e2863d0d1d2fb632d83a50d252fae1428677050d178e33a8601084e178a5f4c2f305ea090a0aac473003600741fd83f90e9a15ac338850109ee142c0aa4be7803a2f9a076c4bf01da14da5f3c01b002611cc19d8b0a97cb132c32185b294f3214453c453b8a7615442c54b3b8b4a2cea1b6c315061e28fc059814906d92f8e0a2894a97c3053433c8507125d26f633b89bc93232f2c337899106260f043864bdf8d5e1c042094bdd829206125edc18703a6060a5ecc2df0b1e162c06281cf0d7d2f5e17082dd0b8d2f5613e867706cd2f4e040845a97a310745c84bcf893a18ca386ca4917961c325e6c56b0d392f2e30d866f17931a740f1869e978f02fc05d858c978b272413386450b8d2f0e17e82b89783107c2734bbf8e56158235cc26304be1ae25dec3530b9204ac20e84fc977719ac09a841f09ca191c1a94bb98ad613dc27c84bd02aa077c3504bb78c36264449485e30b5e0bd41424bb58c8e139253cc57114f12ece20f8a2e976303e408086b2975f11d44994bad822e136a5d5c3df07ce2dec1d0820512652ea6185820507cd2e9e0f3817c974b155c2a7893297470e9c5d0c3a912652e7e01a8041056d2e7601c8045056d2e6e06c813c973313ec1b582f503c60f5250cc11d14312e5e1ff85b2972b13f427b81e101d605525c9c4f909fa05d432a81e314b51b3636986cd01252e2e33e8b8a972312a42704b8f8d6a0d3a5c6c4b509a52e2e33f89329713190c2e24b878236135c01c81829357105c4d54b85826a282c32384e2970715542c34b81880e16ea5afc30516bd238e25484c311c52dfe1968a0c96fb07dc0b04b5d883e2d725bdc3a316f307c41f04b77830a060c109812885ef0bd417b869e96eb1acc383842092e70c644b948f18d5623c24eec25d13b92dce384871096e3074c0aa4b6f893a11725b6c4d316d71354021841880c3018407e816696d3190434849bd947e0d9c1b4828313792d9e194836a96cb0ccc19a83f696c704cc09786b896c30c8419186b28e07104c38186c696bf093c4e14b5d8be62d7432289c896bb19ac13385c896b719942aa868e959719942708acb0d1d2d662678ae1080224ca5abc5b30c86131a5aac0ff03ea27625a9c6070c912d460c78af6969f234c45188cd093a14242cf4b4d913a109c4634b4b8b4a24125a4c3230c9106f60df81cd0b15047e1ce81bd07c1043608f810d0ecd20ce1928832968f0c9c2568648968b0b9c1708298837b06f41bd4b4385c211b25a0c5a50b650eae18f813107552cfe32185c896771c442d386b6965b1d2c3de893296570c0c1d383de963f17f433b85af0502177257ec41104a2278a578c31f13912bae1d686908e271c4c2a3497f877e25fa56ec481090a161a566c32f0ee12a661f983ef098d27164e2875a951727640b384cf00c21052542c5a7165923e607a88f893f322c444487811265057e0af89f90fb129fe1cb83e093f31f9c3c789f90fb60e3c3ea49f98faa27e456b8aea93f31fc41c987b115ce07d44f78add072e0e643f587d70ace1efe33986a0804719d401146d183de0f821d5c3ab06a1057e0af87a510420e3c1c98869100a248c3e342718a9a1a4a0d3c5f71181068e45387be82bf057c3cb81a30f260e3c592879883471ebc3d58793071e0e4c3cc87910f1a093c18289fd0f5229ec1f382d9072e068c0d389b513ee1e9a0afc15f10260e3c1c98b2b108d057e0af82710bee209c58f838f15ae21ba138c27101fe2c7c59d87b487030c1c14f42718da2209c3f9838104e11b461c78b1f15ae1b443fc43818cb61a042978b03159a2bf41278a9913c61034208838083e7019c0f981668703093c32d868115e229c42da8a8f07011b4632d8ad70d0214bc5818acd15fa2bc4437824f1532278c53885b5151e103420883818c8a190c2d282730d621b540c683af07010b56459801d00262a2a138c65b16062b3457e868115e2093c4f18a710b6a103420886430b4e169426482d516421a3c34983ad075e185c39c873f0de61b0c138830705310b565668539040209cc38a86d50da20bfc15f809305a9057e4fc80ff02be17dc41383930f99057e08080f901fe29fc3ab8817103a1ed41c888150fe62bfc53d8305073a057a53fca85162527e64fc85f714fe209a4fcca7f13f220aa55fc65f0d2d27e65438abf104e1fcc4fc824f104a2a642b3881b167b12742cd4b318bee209a55fcb03165220744138a870fe6) (ReplayFast.packedGroup 6 0x333e0538228999b0e5c307854d0d45332e6178a3906ce0da414181490165332603e80b2998f17fc5cfc07504fa0d941b58cb9173e25e40be4cc580ea2fdc0c1897900820ac2661c5710d4133062b28c5a997f14242b58996979f180c5e7471f8bca1c7c2ee4cbd8bfe186c2ef4cbb8cba197c4654cb98ca609f42f08c2b17e132de02c843a996b135422184d8996709e40594cb1897a195a5f8c33517e11676284859c995f2ff4656c013003600743a64cab8036004c00e801e995317ec2fb889e994f12642c34ca588e6328e00d801d07ed328600d801d00261d1250ac4a11429327e30d8bcc93470cc44d14c9d81d6049a64dc281126132662fe8928992f105c26d4c95803a1c92649c3310cad3246029805709f9323e51c86a10d3e15d4646c61f0165322e029805506c9321e12e839706c92b5628f8ad4990b186c2ee4c0b84060592603c4b715cd2f9e3998562815f02bc6424969815e25a21b6c0af06d905560578154977302bc5f3470d815e1c325c9c0af172526460578990937b02bc4de4973815e25ca009c0af0025006e057801a903302bc40c401d815e007251fc0af147d25e60578978947302bc51c49b9815e26e24cec0af133924ee057893a844b02bc1124175815e05d2189c0af062524560578914816702bc05948e9815e23a2555c82f0cd621c201cc039083129f6269804309a9034e06680d3057111de2c584770b1928ce09589d586620daa45dc39907bd22de1ff8456916719e419889d4915f1b0438548ab87fe16ea453c6c900e1225e25c83fa910f1554496486783ce057a428c41f09c120e609584e6903f2ec436a480386520d0a3f2c14506d51e8e33c89d48edf192c121472187322c8a257ca7d0bc9123e10286c28917099c1a6446f863e221a1a5c61104e502be23780af116632444338803049e22cc2f3848b091e0c1453888b70532241412e85a10bca19bc33b834a891301b42fc434b917620e4330824f0bce12bc2fe8675112e22ac48285bb0c7a190c20388a7091222bc35385551546138c270834b08660a6a257c907116d12363388bb88913122424685950b36140c28881e711562aac3d1446f815e22cc244848f0c660bf4401824f191a22cc2fb89e9180d02be3f280af1922219a057c0af1166200c40f876f07ae0974245846f091a179c2ff8603054a22dc44b8c8f192a19744288839065209d41a18393095e1f1445d8a330e42312450488aa94671aa408c8ad70f451dbe51982fd0ede302c45d86a9071621441cf83de8edf0a8417e825d08de193c32c834307160e4c42887c50ede20e41cc831f069d1dbe339827511761aa44908c870f4502be057880288ff09cc18083090da902be23782d5191e02ba058c681192502be6488c8b116e02c4057881f0bd2325441c8329095e22ec1ea847f06ce0d9444b86790c061dbc122896a8edf0adc1a18081157112be3398c0a88ff17a432e85a30ede11fc05880af0d0e0f541b383650cf204ac455841f1712139454d861114e216cc25784b1045e310264ac85110ce02c4057848d091e0d1418f839907a61a8c45d86810d52324e1bc83df059a29c2648c38f103d323e1c5881e991b29c445b4c8b8bfe301a644c323025a0d4a643c10902321c82642cc3d18a602ca31dc8270bee1f521aac1cb02c10d361aa863b069931ce33b828106cd069e0d387e695fb199441146378c8a18dc1a74ae395c62b22555c13518e52a26555883e855301ac1544887875a221a080c10115f903e607c8a889907129c2644c818bea31fe2038be4959b0cb45664c7d8d260ba43474c7b81421cf263cc0d902c931de36c86e9028131d646b83a5108131ce036816485e730f41b3824305e60f52638c0710d961c2a27fc4ff040d222e35a89c88bf317e44454c6f80f605f2590cb031641206600a881896ff005c5bf496d8cf225b25ffc4b517fd301e245848f0bbd1ac61f786b095eb2c0c57a4b59980e2d62391c4850e452c862428b2097b32c245ec4c4187de3102552c485154930fe3328c3e974b12145d248df8cda237a35cc04d0d712e163368b84978b19ac5e24b6380962d8a52ac48514a914be342852e952712145494b898cd22e225efc3ef17bd2ede3378bb696ff00645bf4b2d8f862cb2112cc2f0449022e064808a92db14344b64a0d802e28325a8c68516a12a461928a9086bb193c1ae49ed8bd627b21abc66706ad30b63398c2c979b19c45e649eb8cf227aa57bc67f15ed2b0e3558ac28dbb013c36e487790ee27c24bec67912f9312633c8c48821b048c08645cf80aa173a224c05708911c7e02b871e885b015c216442b80ae10aa636c3df07ce0e6c10286be98b722ec0098c5a98d714545b74c6981d60612633c24f101d2aa62d185eb1551319607a818298c70464630c25706852e1e5c38bdb02b1317e08b84d48117022c1144b7d826a2df262ec39907c12eee1338bba98b722ec00e801b0e7531662d185eb0b69315e0f185310af12e265c484e498ab0c54602410f8242043c3b4435d8caa0d742804931985e24c2214c0570851314e1988279078a0d9a628c65509ed313e07f89e4989b16bc13b85dc953717ac54d4a0d80322832625c2c50c19312625e81510a01311e24b82050b1d311624b858c988717ac504c5a314113106201840b11d530fe2aa8c030c7e138261ec36b03be)) (q (ReplayFast.packedGroup 6 0x145c0a68d81020e044c6c183330ed1360e33c836b04ea1da26c0c4c30a2e053433c842b1876195419a8333066214042a686ab1b022ba44254d81801a01d40be81e704260824059827906ca0e5c47e40478d5636040238ae9109936063558d7f90b62ba63408ae8808f1aac54c858b15ba079c0be8075008e212c1cf8d629877053433c8c2f06d20dac68381dd04ea0bd40be807500f60fec61d80b29a2f01d43b442a985521fc443988d31a2e359e35683930fa207f468f4b9b88a20f7a154c52d1ace21c443687db1a2e2e6c43485070a2621ac43182a91a7b0e2c42342a98be21a9c5f786150aaa107c3b18865068a056c57784e109ce0aa42588d3c973714b46b3886d1a2e1a9c3b1885f10ca0d140ad83930f7615046bf886b0aaa12a455f858b0b0e132426381bd173607ec0d084750dca1ba457b82730db219f463e4d7f865219e40a6850d07162d9c1b4842b05ea0f5468681e301ea320c2804d679ace1fac68b8cc78d52331a6becb1d1adb0e2c42b4d0b9a160f7a6b3cd671a2e35b43f385071af735ec3f44d6d9ace1aac68b83930f6207f42a08d6d124a1fa26bdcac31af30e2c3ec4d6d9ace345c1c987b103fa1d3c3ee87e30a5a1fbc35583290cf20534286838b16ce0da43f087d905ea1f4c340828707aa08b468680f51ad935de4fe83051a3935be08e8d6e9aeb0e4c6b9c38b1a5935c618288069adf27f418288049acf359c68b4d6d9846311c47d4d6787261aac6b384dd071634746968d6b83fa28126b3c6ab0726359c33c8d698f9207f450288069acf1aac1c9838b1ace1f2469588549acf0ca40a68369072e23f41ef81fd060a2c32557c33113aa2abc1b44d6587be0f8418584fe87e70fc41f988810aaa13826b1cc470b16161c349863503e2124c30a8b8a9a2f345c40a4d3d8db21ba409e4d17904a20ac68b814d025614b441488230aaa139c55f841f1042144c40d4d179a2e2092693cb2b1a7902ee05d84fe9a2f20ac3ea8d171a4d35863e78d5f883e1f026aec04b009e139a6acc48307e212a42aa8c030c6a19f433f86151ab2356e24183e508ee3554181841f08d9345e68b838d1a7e356c68e4d5983e208146ac4d5b8d5a2c744094d5997161b6458386e91735355e0838d449aab0f9423b858d06162b1a664c0511991345e6aa86ad0cf20da41cb8d171a821f526aac3311a2934be50287f299b31ab46974a41873e204a296c67714820ca4617852d04fa33645b34d538cee09f45b38145029a0ca461e8367185e0d0c1c5825504ae0f546a4c3fd1a530be438f452d8a5a21b443986a71a5229046a4886b0aaa3544095814502922afc2bd88690716066c5398ad09aa30ca433b8369072e0e2c55688469a9319dc0a6850d16ce2fec1418d491a9b042408c876c8a5b14b43f588d30d52331c5204d0b860a2022663c38b198e2022296cd291a161fc429687d09a17342c6948d4d1481353e2aa8abe9a9b1ab41c58d1d1a5a07f45028d3e9a971ab4194867706d20e5c1c58d47964634b269fc7e915861f62685cd29148219dc0a6850d16ce2fec1418d0b11a61ab469f4d0b8cee29040a68b6705062fec2868d291a8e342c6a4c32906d20e2c68683d49a8f1aa40a68d3e9a830f7c1f0830503fa1eca69fc32906d20e5c1c583d51a7e343668683429a7f042408c8b230e8534a61c98a4099eb04ac55f4cc7963a215a519c86b0aaa09f433b8d410c7e1a042718a33108d2906520886d10e61a9c6948cc710d633d442386811a8133d669f8d28998f09f433b814d12fa2fec67a4a41904a1ab4694827d0cee20ac6638a409a8b044c3b44cc784fa19dc0a6897d17f6331c3b44a41904615545618d41102618fc52089d49a87155455f8ac3025627544094d418aaa09f433b8aa30d1e0e5c30783670ca61c7a69fc27d0cee0cc44ea8c2f19b134a66948814988b07ec6224d299a52209269ecd3b07ce0f841858ac89a7707ac0fc86be9a73162c23b853904e5280e0fe83e708ee16341858a029a6f0ea45bc4d358aaa2e42550c483154134ce1f88c3f110134c6025804f145e1de25b9c6ad0aaa300c61f8a450b0e19f433f842308ea2dca697c8131a561ed2696c7c915861ee2695c39f164534a668b87d51a4f1ed43f98d25860a27f2691c54113ca131407d810304921ada690c6bf15920c0c1f24d1f940a203a68ec80715861fda68dcac31045346608b8d029a2f0e344158d158d5a2bec3ea4d1387f214025fdc67717f52bee57d8812898b101c26289de9a2310242634d0f83e2162a686c0a503aa05f401b80869a1719dc084811902da007c1408b6699b330f466c4d098fd21f9c44387b09a0f05c46804d05820e044c3a64d03820e044c3b34d01842608920eec4bd02a203cc0ee8c4899ff0914228829e85e709f419485af04aa0bca669c5af19a533f601b804508ad33ee09189ae9937006464d4cf9822204945854afd95fa20aa67bc43b0d2a01ba67ac76d198f00346634cf390d61ab44634cc399863376009801d19b933c62b88caa99df17fc5cf8b9317e20daa676c27d06c933ae36e843c99d312845244ce78292266a1b6c27d06d9083610d820d01653396248843e99c715c434e4ce183c60f4a66fc5071361337600d877299b7084c05941558026055266cc17319af25cc4724cd5804201c2669c2810bc133466178a391275) (ReplayFast.packedGroup 6 0x346c4d38cd98726336268acac310252ac655887e710420e4c6b787c69563011c0a68679172603d468a83290726042408c8b6706d20fe413f839707aa078c27d84a71aea2ac43d84d758d5623f40fe87b9163a1eca5bbc0470b7a2ddc6bb8d950fce20846b78d749b2b0e2c02385bd1b2a2dde1988679029a2e4c6178aaf13aa0da42158019002209fc1e380b319920e2c5bb4d77808e365c0bac04702ea0ca41c98d6b0d5633644d3c7d90fd21a041cf89a699b335dc69641758b7a011c4098ac319b205d44114d97871620841988d6b1b2b1aac4118555125a364e1c687b482eb19e40a68175172635ac0c18bf180ee2fc26b5c679029a34760c1818101920892667cb230f69321e4d88d1c98af1ed46b587f297eb03142c6494994ea209a296c5a3104d082632a8bf113d505fe164824282eb053433c842b13d605d427c8655015a02941048c5702fe0dbc5fa8086855315043e84047808e14b415488731292233446c88d310560ca46438513118a12a466780f5022a2ac43e84ccf808e20ac29688d906520d0c1228a7111ad321e45185170bde04741a1824512d6235a61dc60312e6253a4a4c8d30cf20534283850d1312231421586ad10560ca461d87d1125a1534624873b183a35fa0eec1d5199e0f52023c2a9008e321c19481dd028a05b44f9834283bb321c023852d055207740408d93021204644f9801f04ea25226c9c0470a5a321c4688803048a29c446749f384aa095c00f41dd86522344215889d03ba231c28b841f023a0d0c122825504ae007c4678941153616e412e83ff06ca0e4c1c589bf13e5077633c898903ba04246c8c119003d077619481dd18c2007a643c047104930a64b982b094970f841ef80c1060213fa424c6b30de209b2023c2a9008e0ca44248a4b028a05b41a18c2184aa095c3b64a4b90921a9c2968871008e0aa4525886b0aaa321c28988690952308407a811515621eea610c51310d202042aa86a702fa079c6148c210f7530a604083890c0630a2643cc8710d5292e353852d06520aa433c85070a1a0da4434842b10c60e5c61d87bb0a8209c4263840710dd212602382a9109204ac029814d028a05b41948a4b0a26363c6a78d870685363e68083429b0f095412b87669a03095412b874c94970ca428b834304aa095c3ce4849808e361c15480810a2614b4424842d1a02155445e838b1496180c61487c903fa15041cf86ab07c6163c17e84910576115c6c6c257083534062898d8c98530ca408a8d0302fa08246808cb306c230a26c6c6ab07160e4c6c68d2d158624b44294d8d917a24b43e44d87808e2124194852d0a2e04741a182451b12361c2aa889b18b223226c4c8cb1586336a6c3c0471092361c6c48397073e0d9442a884d10b209746214d898d5636226c3c38b008d23d62f788f490930ca4154852d0cf2141c2868989185e0da42158c3b109215342808c4918660fec6bfc119068521261cb88490d561a4c3408d638716214a424c6ab10921a4c3408cdb8716216a424c6ab0d2618d4340848707161ee4426875f109215046b14c3b8652045461d4047808e2052643c8630bde107c5f7c4e10c7e190c3498c870b912f0603a81131a0605f410480b286c707f42aa841f0d56139c51184e1187e18fc25883a916b604f430886e508ee09ca023c0470d560aa42968bef0256014c0a68145029205c40b98bc10a2622f42aa84e3158618fc429869306620e5c301897305760ae44a783630ece24ec01e887897832f041c68d8717432e844144bc19b0e1aac6bf8cdb0d260e7c4268bc110a9336e31f868109c621525f7c04717de144c4104bef808e2fbc2aa8d8d10452fbe2968829008e336c6c68ba18d561d5c40b881d10361ed4411841f0bde07f45f786110c2a30fc5118c4508ee2e826c6c5071041336e296842b008e1aac1548cdb1b170e3468d4d898d261a044268855083e30fa3cec3fb0f39340e03d821302f9336e33c85071312340c61d833115d2214a520c20919b5077619a81dc808f290409580470a1a353c4114d878aaa208a520c0470a1a2904683cd071b0707f43da4d0790461aac2aa8d06948329046c0c39f1a8b0e344094ba781ea2e9a520c2a9008e02043558a4102fa041c08986030ed2253c17e83de9a37346c4094a4194820aa402380810426082465983611a8a180c6144d4590fe02cc00a800d002e1da2520c0470a1a1aac154852d14820cc46a288230aaa24b46964d4586660cd415480811b0235140be4d818552020410982091966180c6c04cb3991632cc1b24d8186620d64614c3d505de0ae2520c50d085a02043558c2f06d20dac13a82f51482208c2aa8d8102fa03d44968d2d078e02cc4ae83ff0c0630a26c0c6ab0aaa079c683cd870b1529066838d5702f9011e2618517029a19e429682a91b02011c07a8d89066229046c14d89898614b41548d81008e03d428b814d0cf20da41cb8d838856206c35582710992132c2a084070f9909c6253863f04e21402023c52d055236042618517029a19e42158d830caa0cd419983310a0215340238d878a821ed26c1c2a90986145c0a6867906d609d412e852d085607746c0876900ea05f40f38225016a20a440d86ab0bde360c2a08d8593da1f326c1c58b0b1e15342a885590926140425384c70862101c2e485cb0b5218544fc4d818986)))) (q (q (q (ReplayFast.packedGroup 6 0x7744368175008e21c41c4808110c610ac49d886b0cf2084a49dc6a716b50e260ee886d02260ca40ba804719b20e2433c8c6310d61db412a895506850e260238175022633640ee887110da1a9c3b28839085a21ac2aa8b39134e218a0eec113065205d402381dd00a201d403d8897071219dc558827d12762d9c61e80af028a02cc1798d48912f020403a8051023a0d0c12a889718610e260ba81dd00f6044c194804714a619341c48109028a03cc0c081d1036208a21c4c679010201645bb86ab17260ca45d083891b112e8645e889b1a020d0c07a811513ca1f22529c17503ba01ec0898329008e294c0848145044a0602529c04702ea0774040842b042601640898a5316ef234445f889d118e233c2f4841f080e10ea529c08100f601d40288a530aaa1aac5bb88c3167222625bbc6ab065224ec1cb8b770e8a09d40578aad10b52dde2aa86ab167224b41c987c094a701d4194874d131205ac6c741dd82260ca40ba804719b228240ee867704fa2fbc5d04a09823a060c1a18c6300a6095461983f709ad0776023817502260ca40ee8a090cf210b46318cc6941307740238175022633645f78839085a269e194860318ca257c12b82ba907305344d382131312294a0eec04702ea044c66c8329141219e441c88d1117e227446389f30952107c1a181150232007c13a84e502560e2c0ee818490732fc42aa838911aa230c5bb88a087131aac5ad85550d562264561892d109a0e2441c4bf18cf22fc44644a098856011c0ba811319b2084c50488d1117e2274463841f145e04ac0c189891b21282602381750856084c5f78a0902252fc646585e90b46315a504c6ab19b20ca45048c650576253c12b8d010e8a1d045f8872499b304240a2818298cb25cc18c8149044a2f72504ca0911aa232c46188a10aaa2dde2038abf12ba04ac6324a098bce1aac5bb85a318ae15541c98a090f8224b444c4a0999de04245048149188625cc66c4a0996ce09745044cef97b6060c4b981451886336612e82b1048a2aa46c34c57865222f444d84070b6e09141c987c913ca2e6607a834296ef2ddc4644113822620924a5c94b02360fe2089c8150226011c0ba867717de2e6435588230aaa315c1988ae91025315e13e867706d630f41b3814518ae01d403d8769016616bc6944c578cee09f45d0cc3d19ad2e6613e8677029a33ba089cc57022619e421686ab02ea011c66c85550f6a2e840fe8081173133660898679104520e63e08d610bde20e262bc1130cf2362a5d6c0510305275655f84e7083e2262089c6ab02ea011c62b80810226275421688230f6a15540fe8b998b1a1244301845a93ab05d4089814d008e315c040818513aa09744138213083a20a42d185e90b9127564ea81dd83ba0d92089c17518ae02045f780471732044c66c8117175a135420b8655096e341e00e8b0a99b302045cc8823104215546a18abf04ea09e40958bc10ed1331e301895e98af209c35580470856084c414881b10462fc62f4841f0aaa20e25d0c5551741044e0a689a70426262408983f897df014c02a80a90156322c4ea83d49733051408381829727232446a8b77913e2d6e2aa8b398bde107c41cc83917dd2bee25384e09407128422d4213829a2e4a0bac1750fd621b4663882502eb05d4023821310e2280c558886b167221a408e86a709aa129c57d4b3989521a9c57dc55509c604ac6a84ab1865219dc0a68d6b17262fec557c10914a704641fc4a038426205215ec2bd0485241e0e584e286c7135425b8ad084271aac0ba804706c6084c3f789070212045408c811d14063422483c7d504270d8c0ba80470426042408a8119023a0e2c3558907140635a46a58555158604ac34b8852940719dc0a68b9317f60fe2483c6ab0f9e34ac42d4213920e084c68d490786c605d448381170236042c41483310d561ed43b481fd14fe31ca483c21306c605d44838d071041241e41086ab0226041c41488230aaa19dc1988d35083a1da463985af05020e5c2f2860f0c69084e1b18175008e19e40a682130236042c49784b504120fe432b85af1051084e3558afb1042053433c86ab02ea011c1c6882904261ed21b1c04706c6241c1948d6b1af5241e3ea836386c6011c48383291ad63362483c3630d562bea1b1c38b1b2607f43558d2e842724b42a0854d09f62944253881b098e101c413417582ea1fac2f88809120e233a0bac17506c6084c435881512ab03d408a811d0f7621a42dfc54113ed084e1b180f502ea16f40238679029a2e4c20e842b042620541948115023a2d9c1b487bb10d20bd42a083d503c6320c27d4213829a19e407a87db0be21d942de833113aa2abc1b4825d04fe0f1c0598cc9030a084c3dd89550a82294c2e4436382ea1a9c42f88650b7a011c1a28363108e269c43585550b7e21a440a8329068609144378aad0b720e5c1ff84d7094e193459c48dd88ee237449945bf8aaa1a04353815b15de34d455f8b5b0b7e04ac3088b47030204f40f38d390dc9269e33c814d172635ac0c18bf108550d8e1c5881502eb0d8c4d3804702ea047408d8d1b0cf2053425a820917320da20bac17506c7269c1b1811d0faa1aac1b189a7023a045c62b436387161f54198838b008e35ac355834502b60e3441183f30aaa35745958d37103a1ed41b18a02934f2ddc6bb8ab10d56) (ReplayFast.packedGroup 6 0x16041f2830b052233aa001cd61188e000c36a835116c2191c68846e38faa20841da83a50d4e20e46b08d33008e056c4e28ca91036208c41386e30aaa2a8c5198a52938b0e94023815b085e2ac451d8955119520e63ea83b509ba0e9435381dd02b6255441c88290cea109c257812b14a225d42a686510d6a18d4376c6ed069d12be33a834d06a2097432086b50d22153430784ae907320841da815b09ba255440d8ca9074a1a9c41c43b5808e1edc1c983b49117091453845858c9e31421dac0471021077602381dd107e1fac1da886c86970b9c4e241dd8696141c28981dd008e1a9c2c2886510be1d8c41787db0f7621ac4318d2b0aaa311446f8aa30d6a18d4445813b069e0b9c2a18b8a8b0b0d2c35385130a0e0774023858515821f8c3ee874f0fae1fa43f08555074a07f45f68641069e23841f28c4508ee0b745c54ac1808e0d2c283851303ba1a9c2c28a4f03fa1a9c57b8555074a2fb431f867d0cfe34cc5604af7874a1a9c53d8806958313846ad8634949f07f43538801940a1fd22c2c7b70f621ef43e487c1074a15545ae84c591c230fc55186b50c6a19f433f8ac1069d0d2e1a58d42876b0e943548d0a87670c2c0fc83e48697077440087db0d4e011c43487bb0a8220bc3b1885f10ca13141da83b30b0a218c286886b0aaa12a45228d350b16161c264847503f606845c58b2f15422bdc1a5868e8b0b011c41784c507660ed435388690f761d8c42f88650bf6293c0fd8584949f17ec43487bb0a821d8c42f88650b1e125c2c2c6bf1a4621ba262c6a7008e21a43dd8541105e217c432828f0a1a21ac2aa84a9148a162c35a84c9005e07ec0f68ba0851f1a9c02388690f761504417885f10c617ec6ac888b0b0a21bc20384c5098e10fc323828f069d222e349888b0d6a18d42c3867d0cfe0d3c2498a4e9ab321a44318d670a82217c432858b0b1e156424b886f080e279426380fb1ab1359e081840912b5356632386b9069d20060ee804710021ec40fe87d71aab0e94618c6ab07c1123e0f8848e900307746ac83a5008e056c40084dd0aaa145c2178a3b10fa22943e381fd074a1aac5f6867d0cfe3552400c1dd1ab20e9435588010f9207f46b883e4946328c434848019ab20e94355815b0a1a30c40fe83e506160c0c18288009ac3012c026834c90030e940fe86ab161220143a987fb0ffe24b42fd855902261b744004c318d5614346ac815b0e961f0c3de87c10bf6044c6184d5d94f62c32618c50d0f8217ec6ac87b30f8e1ef41d286ab18621f326acc0470d561d6c418883710761edc0fe8541125a15642aa883d0a1a20d42fd8c471a42348c42041dd83ba352e1c9882483bb077469fc39310292b0613189c5040a356a0eec1dd0a0e0e4c560838d1a7d2b0602381dd0a0e144c08b8d4b0d4e208c2aa863b104e2fb431e8ac09aa300fc20c4d4b906a17ec42087f5156a093c6a4c8ab137d07760ee8d4390da1aa4023883f0fd60e9468541dd87260772694c5f5170107763ea80471a5220bc0ee8d2b875a211c1c588149a53011c0ee83a51a370e244efc38b102107763538393102a07744ef88210a1a2ac2457c8af08452ac621785bd16e6208a4efc8211952206c02381dd102216f441cc817104e30c43f946e3880e13144ef84c70492094425686bb0dc604120eec04702b60774217850d107228ec51988c2947728cc5b948399072232a0eec04702b6145c26e8811147607744144003988e06f436a86bf15621b9c001813e9a1310342dd44df84ce17c4445848b0c6e137a677c2450b6d044e1d282671392222c2458bc506420c8c0e68615027e1b9437481130d652fd60608bf49907093c5c04c578ff230c6203824f169613142db853f0a7218f431b8a4f0d212fc6552843897430d3c1a881390d712e4e307825d0bbd2dce26e86ab1a6634d45518483084619f433f8b730e0e14fc1394b7796c20d3a4e2cbed0d6a18d433e89c51507121c5414b5b882216da14ac407087210ec2c2858107ca0a5426248018d5632a43ff8b45100210e421d8585052a0f92558ca990d662d84256835101b21322400c6ab1952202c3a988010ff61ffc5a28ab10b6e18f45f64b459016101c3ff4ab18ab2154420386ab0b6e131431e85a50a7e160c348827307ca2d1418586d494a7190433e867f0a7e18d41a78a4f84c611b2519c6ab0aaa35745518c3f0d6a18fc4e484e31ab220ea4d3c68117d920e60ad88390a1a20f43f489558be20e940ee4839906a1f841d28a3b03b90e261d2839f1059077635582671392122c5e286370b920c8c35a804b090e18541f88559027e1b943748b6102271b641858026811730c402284d6808f044c023808b0712084c41541759552235a045c113118a044c43988d30f16011c356838910560ca449d87d103fa150441c807500f6020404588a302ea162c2a681dd119a12a420f84c9145e03d452748398226011c1c4882b19b2307441c85ff133120e6089882b0712011c66c88d312761f442a08839119a12a44aa80f509912556089882b0712011c66c8c1d100520e633c883892770e4c415417591b219dc13e80af16ce0bcc0ba4389822621cc41588d31ace1fc20eec679029a35ac27d80f5190505d60a2873a8227011c0ba811303ba084e194889719b228220eec1dd10da1a9c0ba8113008e084c5588a328427)) (q (ReplayFast.packedGroup 6 0xb340c781a10612079c0be8883126601642028032827f025c45f886d008e20fc1d280030d5220941c58857027e180c040846f07be09745e1413f907e0e2c42b831f0d021aa41d2877d110a22b4145813f08de01745f6869109ba12a409c825d0ab6183c17384290c92170411a860711a209bc2ef86f10bce09cc35985ad160e00b46844323865e04241a141dd8b46192209fc6a9107e0e943be88ad02b61a0418f846f00ba1a4456f82e707261f2c1f0837b1a7606340ee4097812e0c8c09f811d008e20bc1c58847075a0d8c28386a7155a21aa191c13f10290c8636086da857f26ec0c3413f8642025c001838b057e12bc023813f07260c8c6964357912e28221a5c01509bd04fe355838b071220b43408a89096a04fc04089391356051c5668a08827f047425a84d7071620b43408c19033e0e243ae86ab0d26153426f83b5083201d409f85ce8643011c3558811074a333c04b82bf18be12dc54342bf812e011c28382bf06420c8e0fe8d548643025c28383211ae61ed2190c393012e1aac2838047057e0e943f18ac31a890afe4d7881083f72dac5c6413f830e2f6c0678228812f122c353880106421a9c2458003012e20541c58847075a2ab41c588470ff22c4c18f83ad0d022d441bd86eb057e0b140c68aef075a1a042a0876310be21940ad81fb06ae04fc37286e904e61b6424a8b2683f71a4c3b2876310be219412e81fb10c6020430182b9056e25cc1a08bda83f71504552858f03f606845ac409b8bd2281a04bc3210916026c001838b07260e94618832303ce07f409581851a5a020404b409b89160e94353804702b61d5c40b8c31069607c410281fd0f6a0e344098681063e2fb42c1809a86970e942aa834b171d026e1a7809b06a11b7e2ac8d0e86970e943768d610aaa294436f88e11a6a18d4102841f069523ee10283e5018a163a190c6a709160c84400c86910420e941c98b230f8d0c860018321102a2c4c2a088010d4e145c43580810aaa12a434b84c90b1604ac5d348018a1a218c589854110de101c2fa8b568643122c35383210a2e10bc1d286df0fc7208c1c98b230f911b7e1d2855516e634d431a86b50b860d3a190c48b0a1a025e26e83a50d4e056c04b8ccf06420c8e1d2805d071630c40fe87b8812f13741d2815b06460e4c3768d61102e1fcc40d8827080e34a41258253012e12b406c84ca86470e4c1d283510c8a206c41385f5080e16ca190c38b186207f43dc83210b06269a190c3a50dda358454c81bd0dbe026c1a7864706420c8c26384c9005e025a36fc205188e0f9418487fe81371bb404d84c90c7e0a3c34886e905ce1b6204dc6ed01b204fc37286e90dbe1b6408282e7005e28c204bc6c10d761acc374813f0136025c0de8c0d0cfa2a9a376c487090a18d2245c047105e20ec001848b10221fd41c583890d5630640fe882d0d021a4c2aa883d0a9a0f8c3ae84df076a15040fe883710621d6c17e83010612173c5668771068608b407a88fa8b9f01d463182bb0562161430185ce89bf042425e81470306020443d448b808e1fd4023882f0d5620c43ad8811183207f42a0838b071220b434086930aaa20f42868835108217d4203869107c6244c2c7830115490ed612a82570ee10776373813e8007000c6a141138d520e942f884df0225000e02383b50fb61a9c417800303ba122c4358815023a1bb41d68d3c8ddb155426a864d094e194426f84e10d6a18d4438841d0dd9122e00183b503ba12d44008814876b122c00181dd13620ed43f187dd0e9e1fa452787b103fa29462aa83a50d562fb4320863f0cfa19fc1a788e109c218d42c682e70b861312527cc0718bd131630b846d0e7e125436143b5808e26c41d2848b0d56000c0ee815b076a13141c58d470d56317c64384b7163a2b1251dc4b7151913161d286ab102e208c2aa84c49363122c0238811008e26be41e8ac3071620b24aac28d14c1122e00184b503ba122c3ea8801823a1352245c0470006077424583a5100220e60fe8c30900326c43da84af823a26ba245c9b10d561edc0fe8800876b0e9435584df12a90a3e25484ad027d07b61c987f28007077400187db076a011c4178d2b10d2067c3538047105e1d8c42f886503da15342aa886b091621c4257828e8917099c2f8848b0c6e20e20f6c5410d261ad42c585870c7e19f433f834f03f607b42638263175d0ed600180470fb620bc0ee87bb076a0eb451d49c584ce29b21dac6a710d2011c417885f10de17dc527854d0aaa21ac4e28871095e0ed2527c7bb0d4e1a4c3408a3b871a211a1dacc5710c5000e3538047076a07f400187d7145b0e941f046fb85ba0b845b4834e852b028437d830c80070ed40fe86a700062814402400383ba0ed451d83a503fa1a9c0ad85411ac20ecc1f2892d1612163c181854d0ab2155436189550e321b7414a88d5000612bc46440038a8207f41d9892d0b1e358458483e506061b0c38c86dd052a1b5454c889f1952000c6b38b76852b17dc14a8a2c9477011c5274a2d893216062068b56876b0ed42c08a2d0f6128ce1c587b8945b0e943538d408523193c14849c58b4617b4133848b107304ac27c841d0b911b8e4af804508b109461288b5a85230c7432a8a2d06a1000e13182911532000a2c0c3930dc512be2138a51025612ba001c48504c6097c00182918b06) (ReplayFast.packedGroup 6 0x1e5c1c58792998b196c34383d7000603e43d24cb98662329e2f485f70bea22845ea87e0994b1e5c42a8c9b86521e8a64bc34f06a209ac1348a10992b163423b8498991f2d1c35b4c878aaa2e1263bca7d194a134a639c6510b5e304a637c5b10cad31a6340818b0ab21ad41bd4c5780da133a148c54d0521314628089270a6d30c62d18b9689371b4c38b849a98530494088801e976b04d45da8a0a982729f46094c27881610ea582c20f17b92b8e13f83649333046c64b430b86162c124a2c04507ed245628a8081128a266448a842c935f145404088b317aa26ba4d3c41f134e1a342e248a7874e2b8a04bc8a71a7501960328096984b0de45ad8c2318492cee09281110ee502be03d80ae93eb19dc08a810902321ec43a185ff04fa0bcc12a89f5015d293e32d8a4f0fdd27763a786890ef120064ee829885f70bec28a860310022cea4f5c65b01f21a1c1eb86890d52035c4f54c1f809e01342e44c0d8be2168c128824f060a2814554829f03f201c2603c28f0c913016079864d0449300634886170c161baa118c31f08de1bac34882e70c1608c430b86f70e7d2fce33b827d06dd12be0e280e1095d064e29e819297df0e7c5f6c3930f712f0e33b8c009783004c6834baf84720daa5d5cc1910212e9e0df8af30c820d42118c31f0d0208c42374aa581fa2a9259dc08116752dde33b8b76815f0cc405745ed8cd617b25b5c67319a12b7633b8b6a88ff2b7423f48dd961223725d0c66d1741258e6b08962954b102c55244c5890e13125cfcb091a712e4e0ef8d0c9677084c4af4a318c9628c22d6cc2f0b5918e63568ba884e318e413849d58cd227521fac3f516750bce33b82f2971f00346624b878ce6323a5bbc00d173d02be61780ae8dbf1aa45f646ab8d561b7a5b9c39f10712dbe3558d36938b00345e045ed8bda27121b6c67706d92dae1998c9a96d319dc6654b5d8c9e32e20a7c335029d269e33489a69543013c5504b5b8cd2310a5acc33318e52d5610d8c6e966f04546ab4b2f8ce2338a4d1c67313452c9e33b8cd2959b0ca45664b2180f60ac2266c64309992c6e1c587f282a7014c0a980b2960b07e41f34adf8c7e2b7a57bcb6106a12b7e5838b8a95a707d407f8160958304ac51745cf8cfa19fc31f85ce81772b4c0b24049809202ea4e5c67913951b6e0f786da9563006c0098c94955f114c5f9845a8abb157435f423186f208c41374aa787de0fd42d9429d80da0a72552c08f04a6018c01941958c0625cc54e82790565053e0a7819501e52a763018973180a02ca545c42d08ad2a2613a82b285f7145404089450306053421642cb85960bea441c08118d6363404085150bfe0aec15b897317b604644414a5589522574504855b098e040c07d85451675294e04085150c062514635842d1b1a245630180810a2a0adc15d82ed12e624540a58184941312a46138a0894a301ec0c34a4f87ae1a1c07c8689114210b44dd4a318b5e318c5854a098952257426380f5020603ec2a2853d06862cec6774a0787162132344c3290a1619e40a68d6b0d12262455749eb8b7a03e42168393136226ee28a8081128926c643a876b113e226c3e087ff09521a4461186930c221a5452a86e98a8a1034263469583f21ba2344c3290a1619e40a68d6b13d62fbc4c4811902120fea06bc5ef06520d1469886e51672107c06b863d0d12171206bc55d0ab6107c25484e50dda03e42bf86911846184420f84a918c6035c1a180f513622c8206bc5ef048a095455488890e82035c34a813c936312a407a89e1160e27e40fc880b0dd30c241f146e593da232234ac6e50dd209cc36c84010d2926be21689458c0625124d5c3f107ea17124d3c4a910a1225e33b832904fa30f41b38bef0bfe335c4b98c2b07160f540538085093a2fbc1b38c3d12e602cc17c8632910f22dc2d948838eba09ec13b891518d21dc2400c03500862dba3f1c7d304aa095c39846db83fe1b5207cc68707ae03e2257c04b18ed125603685fb053d03e624a80f9095e1aa41c9838b0f962b5c42b46cb8c7e132a2e7cb051425125607c8495095d16b661e8c28892b0e4c1c585ad01fe080c41c8397073e0e24194849510aa19e459b81608b5b080c3dc839f1861160e2fa85b289bf2c6c14a44cf860a17e207cc0f9095e209410186ab18620e7c409838d0f6a03fc2a0814192b6059c01483b481f312bc41282030d5603e43da8a0503d903e63558203103a1d5c07f854115662d540f98495125a058426780f90dbe163c253881b1a42208c2a6812b08ea1c1438486e700462a2c2108141153a20a224ac6ab110d122e2458494895f000c3c9848b00061ea43c984958726307c618448b873e0e2c3cb447f8d862a4c38c8ca6880b0b942e343b5899e163c0b380bf161e10d424c80730d961c62167c08d03510afe20684ce846b19fc2a88692808f2dec23f8baa8007000c4158047108a21cc46981a18d5a0e4c1c587d10e42217209fc10902321cea04bc06b0d71000e0238097107e000c412886d027e04741d286a9034212bc11a8897057d08d63bf811d186a0cbc196801f00ea2e1a0d0c6a907260e2c08e88090f96215c1d285070a26231c214889d0342234434085ff08de2e4c34841a18d520c7c34083a50efa2214456846f00ba1bac1bd811f18461a441ef83e104d204ac09c860b059e))) (q (q (ReplayFast.packedGroup 6 0x1c74103829508c211a42a48a98852b2ec45f68263864a0b0c37542078dda2c0c09b41a58dda1fdc3a9868109bd064e070811305161aa432d81f501fe2b5c56983e107ce2c540b38b03109e04ac1cb83a9074e0e2405e8adf06522f0c02d885910b6215411885a30bd22822070c0e103230e2c6c940e187160dc4089828b0d5207d407f8ad303220f841f38b1502ce04ac1cb83a507520e9c05e81a506622fcc10380e1103a1b542578959032627da118c0bd13da3052103c0ff03520b444138a71105106961d2881083231aa40fa80ff07c20f9c58a816707520e9c05e881d052904de32d85cf0e461a4a089c4c302261aa40ad813703221f6209bc6a9026e06461cf886707c104de3fb88671409044e1c58d9307161f5435481f51a5d02be00580af01af1f1c058c393104102be00587a506163314057880510422304354838b10a602c441d80d7134e226206bc31f0d02196c35482310dd60f7c1668c588163214c34087e70eea229432d86a90d0e0f5c1a283290d12318c45e80d7118610b417d889901622ce461186950de6157206bc32917860bcc0a2876681631aa46118c2516b60c9413640af80160c2c3548a7b1009002e00580b1015e21041858cc50afe044c40540b18016202c005882700160c2c0578841016222c43c0838b10b2064418f86810cb61aa41ef83e1060207ac69d86e700ba11bc34885c1180d02c618586a914f5002e05880d7061602bc0058cc50afe04dc32d86a91ac21bb41ef83e10182081c5d38641143e13fa09bc0b101ae0c2c662857f02271aa46b086ed0cb61aa41f08ba7149502c606b830b015e002c09b80d7061602bc00580b1198a15fc35481a50226269c131428d9052109c41142638322281c40d41918cb61aa434082308227067c35483df07c21a5418081e703d60644354865b0bd21bb46b085bd103621d421581130d2626c42a6850b09f22a0450341a58d520f7c6b086ed07c2069424d420781821a4457982e1040d04de35486ed1ac2196c1ef83e103f207ac37d8294822718f45c5840d0b65035e18580af001602c466287d71756196c35489df105a1a0434888110eba035c2f385e90bea210c441883481af277c41686810fea2044418875b106e196c354869507be0f8417081eb01421b5439e80d70c2e30044898327064a2bb206bc75d0b7a27b45298834801733142bf800b06061aa453d87f48017331405886a90cb617dc376857f14f60ecc3fa8d610226002c34886350c8218f433f8351069e09440e682630db21cbc2af8aa71741002e06b86a90cb617dc6b083b30dda190431e867d06a20d3c128826304be185c39f873d0d8607ac09b83e500160a341f785b681af1aa432d8d6101ae29ec349854d0ffe0d3628a89968227196c08983f1153d0c0e6b086a90dda196c59583e1174e359206bc6a90cb617dc1d9840707be0c0c06b86410c7a2b941a740d78cb617dc37686910d26244c30b873f0d8607341a88955069902c63ca80d7016110963c683930f2502c63c986a90cb60e2c3cb87910d020c7c058823081af1aa43c9838b164a1e5a057c0af104e0f5c34386a90cb6331437780af061610943f687830d120f7c17e852711aa294c06b889e8a4f0ca46a98bc302d62392212c6a914f6202a057c6ef061633142bf84250d961dac3ea87b50a4e206c3f987590eae1aa4376865b07c2292c4f681bb15e620a4340867704fa335c05788128ed7196c354868707ae0e4c3d886890ed61f3c21680d705f61f023b5c3930f6227d46a946cb884a1dac3ea87590d96206c28a8603010224545828c6b1876011412d46cb8d520f7c1f084070eae1aa4376865b0afe079c0fc81eb034a208c24d850b029a0a540c082e101ea1b2c348476b8d521bb41ef83e113ba26bc194865b0d0e0f5c3f0876b0ffe1a24180889b140e34ec340870913d6108c5278a2f02562f0a4eec5f50d521bb42bf868707ae06944ee849b0716295434487d2893707ac0fc84070bea27b41808d3b0dba1b2421c8cf70936040c58744258bee10945e787b50a4e206c64187f2979f0e4c35487b3112f2c7451944258d5229ec21287f2834b101c4f081a5148910964d788970d5229ec2fb87ff080e1d4c6068bcf09ba053435486ed07c2079c6938709084a32dc0c24bcf8ea62f3a606c7530a162f3e1c58a55880e1bb432d87f70ff6201c3408a550d25225e3548a7b112e26be35489a787c2079c0c8489793da1ffa377c30b198a1eac3c9865b0d521a1c1eb838b0f2e1e44340869107be2c7430782fd0f1e225c3d689ed179e1e7a186c6030c65081e18686ef040d238e00a800d0ee50c2e185839f1167214c1c5882086170e941858d1a914f0e2c1c4430b873e0e5c6628ccb11c6204c6628397073e332c4718827198a0e5c1cf8ccb11c622cc6c9842f06620e5c1cf88e3103a1d5c4d787d50c761fcc3548d270d920c2c453824f060a1044038829e9167364c32d8397197220743ab881b080e22cc3ea88a70fe522ce198839711662f5441188290b46269a453c6a90616349c36486a9074a093c1828c0d0b6e0a642d388a691c70e4c1c58ca50f72329c4718858994f14541c5849d0652196c35481910b2a1fdc0f3854d140a2e443ec841d17aa0bea471c75f109e0ca4653884d11c6101c4f085450a7a03d407d810307ea33bc1a14ccb873e) (ReplayFast.packedGroup 6 0x14c45068c6e826719cc4e886a10b620bca03fc07f026603fc0fa815107ba0f8417e86ad110a22b43bf81cb0ce607144ca861b079e28e434e870d016a153444e88cf1956101c2fa8809165e278c18088c704a6092c254865f16c6138a0e5c15100fe07d41f086ad0266072c41f866f0c36198434e854d19562cbc53488c6838b01fc07f81f502a20f741f086ad115a234440488cf14ea0c042f48ad302ce29c45f282d1046207140d441cb80fe04cc0fa815107ba0f8435688d1107e22b407f81f51012233c53a83010bd22b4c0b38be5026208c2099c1330ce6072c30d869d0ace11a20e5c07f033e04cc1ed867301fe130c0ad842d0396128c234856717fa1654477869d0c4a146c06488f708ae0ca41ff84ff12a2195a234c673040e0ca454341cb87b60f5c0c980a90446072c2b3847287b719cc2b589b507b6081c00d801d002619541ad8d1287b726d41e483d107b5064e3398a3903250f6e25d8c9f0ad632fc29b842b074f31240cd413388d20e9c293883d0266210c337861b07b61a72099c83700fe03fc0fa815110821fd453a83dd15a6059c4ae8301026608c2293ca4d0a4e01fc2a4831f10aa04d4569454980fe03fc0fa815106a204c409a88a910aa232c46485e9100e24dc1a783dd02ce2f9416e8230874f0e9c4ef45278cde186c34e85670a4e12a465643a78716208c09a83a68a4f15342b38a67195911a61eb8155936a15ac338869d05f2327c0aa811307a611a40ef842b0a02195425d820682ab15ac4da84dd079a055425d83830a6d13fe20d80110b6112360a883e080ff01fc24688250406054447e882489bf12ec2b88c50891b01fc3da84df0ce61d645438567091a1a7226fc07f0f6a0544408838d10260c7c3ac8a870ace12345978a0b1045123630f862711d2166a03fc15100fe0e4c3e58ab711f90dbe3368bb4822707541e9407f82260e4c03f80f50ce60ca41a187cd048a29c43e287cf0203159c4cf407f87261f0c3de87cd19021f0403f838b0f621ee459485f7020232fc3e484a9160e2c34127830515aa1f1203fc49d0ce6180c1b78cbf0f9225741ff87c517fa0f4451c897319d201fc545411381c20e4c3db86610afe056c26f87c902262f3430787cd0b4617a42e2841d091a14244f687c089bf0e4c0a88a0b07160c7c3dc42379302171c3058236895f01fc22b4469893a15ac2ce44618e5e15821edc56715690ece1e4836686df0ca461741cb967a146c2cc415181c2054441583b302a203841cb846103ea03fc1c5885d101e0e6c1cc8845065211a42a088d311ae072c1ed849b0fe217dc53a824f11b20a6433b825d06de04ac569449b865213745ea842d13c2228c24e860302ce257402c88b683970ca41d984a90cbe03fc0e581f501c2054445c83971242347c3f88bd502ce257411888d888d30ecc07f89f688c305440708a1a87670544070882b01c2054423088d307660e4c3e880ff0652054407088cd072e279c095805a88c3054407083930fa203fc46680e102a2330421bc8d70df20f9664088a2876705440708845073221741c5882a844f02f4182890e826f120c2428136834b215c1cc883e82a303840a884a9044e0ecc1f2882504061ab41f38ab30f6a0b7c35681a5102219cc40b8757103a0e5c350869f0a9a183c5fa83b70daa2e7c34181ed058a209c2d2860c87cb054411383b3102219cc1cb8bfd150d0ece0a88227073204d440983a7871a2b4c3da4355928e2afa185c54d0eed089e1138673072e1a842a68cf506520da2179c5310cad089e11382f307320e4c254838b10ae2acc3dc42f3895220fc5598c18844f089c1c9839705e60e6409a838b15a61ee2181c38b15890bce26e866f085a1934261815b0eba210c1c58ab50ace14dc42086a30fea189c312861f14ea166c2ca87d703a2146c0cd80b300fe003c60b4227872e1a845fe854d0eee2ad2103c473060505461038399072e0544411883d0ce60f5c350854d07261f2465788c719e624b20a8c20702a20e5c338835482a30e5c0a8820305f505461cb81510d5a0bea0a8c39707320bcc0a889b506e2130c1eb815b0726089c0af430380362f0217dc9b505f5054619480e114b219c402d89d1025605445858257068603d40b042f3936a19c441f82030d5a1a8460d8a3c857f091c1308a90840f0e5c17982bf0ce60e5c170830b040e03fc0c84207872e03841988a5906060d141c5881d0eae20941018b87016a0f9c16f8206857f0b841d38813109e1d7c15f80ff17d90e9e1cb82e10ce20e2c1aac6a10ae22a1a15fc39705e619c415f830b94f21a8215fc39713be0afc181c6ad05f50afe1d183a10716209441383030a7e0afa181c20301c20f9c0b38ae1017a1b64369872f0e2e158c2c68499086e31fa17dc67119e21a82179c9b505c3208c1c58854852b09745ad420783820eda0f7c0b51541072e0e78906838307041aa41a58396073c55f40939152024a0c9c6a10d3e15bc64641378cbe2e42049c8810ef224ca015c2d705a600ac04941138fa21f2c3e78c9f0f9103e61fa85b681c31aa432d80f90afe0384089819310260e7c3408b010dda0f7c1f086910eae205c3f980c105c204dc131881e8327044c07086a915ae204a089c19302260e4c3a541138d52196c070811303262fbc1ef80f905160f8406081ef0afe069418086ed0db6)) (q (ReplayFast.packedGroup 6 0x2a2d8c5df001511ce2ee800a885b1784005442b8bb6002a10ac61b001504062ea800a8157174c00540a98b9a002a051c5bd11fd015e2de85b080ab16f421640518b7a10aa00bc8e5001500562de867a801b0144006878b0d521d92006c7ef00a21d741a280ab0152005c0068015101a1db4356877f0eb20e2c239819b07a6159c5fe864d0a6d014e337810080a31d6405180ab015201444a1821500a61d2428885ce80a71d7441480530ef6028c05580a9143a1d82029c829042a028c05580a900a2250c28184b5192219c43c5805700a613e42a6875d0dbe1a043b04051905201fc3a4875d00aa014400b800d00a600541c5875510960e6445d83e114f60bf40f3875105620d040be47ad8922180c22b42158eb20e3c00b8015001a22343b3801f042a15040cf87cf0eba198405480a300a2014c3b68003045224b42a687ad099203d40be47ad80ae014c25384a910e21dea10ac00d002a005c3a187cf166e1d7410a8017001a00543b680ab0152028c45a81e707c20e643d648b58f9e0144029817c842b003400a80170e861f3c10a8051002e014c59b817c91430a6405e829a911b1d643e780a901460144029811d071e05f41c982288ecb20343b247cf8f9e1d62438c6710a011f3e1c78017002a00343b687cf0eba02ac05480a307c20e643b0c38b0ec1216e0368a64892b19c426f42dd80da12544e082dd05351f3e00b800d002a007c471820303ee1f3a421ca71006216ca074c4b101d120a61c787648fdf0e4c3ac47cf8eca0e443a145cf823a173a3aec75d01561f3c1b887ef0ce602a440683d5191520361c787588fdf1d643ae800d159a30ba3e7c0a9014602ac3d6c76107161d623c3c8af0ecd1e16040814d06ae25c410646f98ce60efc3504171841a05c44b843578a1a28da1a6c4a1014e180c31141c5862e29bc3398c110419055625a850709a9002e414838b001504ce1cb8b2280170e3c43881331086216c3308399063e22d44468785038a23441ab88c300fe1eb446a800b11b20e4c3e78155085a232c2548ca10a3e159c37c8351069e04e41a688a1190234a42038103045e131c5a0854511d51be62fb85f50fde26ec450435791aa0e3c438813310860e6418f8357023a1eb450588cb0a061be21abc38f10e204cc4218399063e2ffc465835714161eb21abc511122e135426d865507fe0d5c3f785f70b76093c40641c5871e21c435681331086216c1cc8b2303891d16340893483d304c40f481608dbb192c35042dd85ba1b72368c6710d3d04ce1c7813283270514084808112e208340be413390e223bc461807f0f5a1d1409988d10f0e064c10e86d11941240e0848a4291df1d141c9813311a20ca41c58ca10ce6159c5fe84b712051d1646c88710e8a230c457c07f00151d1643888d90d5204cc46887450f5a144410987ef101a2c7466d474590e223640e286a915ae336a0e2c3930f9d04ce438813307261f3c1c58b7310b504ce43886ad0afe0ca446c867302660e4c3e781fd038a23bc5b58c63014a01ec3a281090646051466c838b16ce05f420d82a501a222bc25e850d01e610ac0ce85330a0122be21684570a2d1d161948b6b00f6318c33988af0e8a09d42d648ef8fde281440641c587261f3c0fe86ad101a071450287ee838b0ca408e83430ce61e1c61a825518dd04ce46c87ad11de0e2c03f88c3072619cc1948ca1096e04cc0e289038cae0f4453985b10032066a477c3930f9e1fbc692880c91d30ec463448b792020c8a457cc6304aa1d12449c33304ea2c845b546fb828a0cd46818b6a8df31bec25a878716da1be42b287829107138c270812f115d0dbe32e85ef083e0dba440c0810c020ada43ac0810a0e19e40a68be11312252c0c1403f807e106a27ec5ff16ba2f520a3c4bd028e13f2433c68106f61bac0c5818d1125215653a880490632fdc5fc481f82d203ac5b84783882e328a3bcc7db10e229d443744d388e60074009801b07ee0fec269477792c213543b5c64d040d11ee16c847b0b751d7e3408aea89db13b4214429d8be60a721b7c13506de2e2466684e68eb7128431947538cea12d432b832d18251cf62aa84e6876719cc1d942bd863e0d3c1bc825d05791cbe25b8cdc8e4719cc1b38a2914710b8e1d7837905c61a42387c34110291c363378c848df7140c5c64143801e00640a1825b021205f2377c4a9157e138409c88ae8db7138c270813b15411b462b388ee8d970c4417b82b08d1317fc49445cf80a62eb22e0c86f0ff2093c3ed459d87322bc20dcc0f10371157e1948c608abb117422a85fd085915260e981568a4f08e411d836689ff087410680028937197c20f85ef0b9112361978bd504fa072c51c897d145210a2234c48718f6186221bc3a30da10f9619a870e844f15c453941cb84fa32f20a8c301044d038625d857109f501fe03f80e11056038403f815103961fc41c987d103ea240c40741cb81c201fc0a883d708d21ab4469839311ae1f440fa80ff03960f94217849d0c0610dc17e83dc886f0e2c19488d7072618cc21b86230cee2f5413e8c3d07a910de3e880ff11a6056c05380ad05f2088c24d8b4e839701fc23480e113e2211435688d307261f4407f8c5b071621740e588cd0aca10da234c0e100fe12340fa8a1a87b72f5c1ee4231863e282a0e5c151063e28020e2c6730ae2) (ReplayFast.packedGroup 6 0x1f2e106827913a625c23d4c9b5002d1df6538880c8ea3177c2138b948d9705144d1462b8c063022310c11d068513be19a87e4889f13bc29b444784362942132c32912e22d541068915089e05f2113c1cb0fde020421441eb84fa0c5c514891509f9025e0a488308007000c4f3886c8007000c404401f884e051a001c8cf003e1fac4128003107e07ac6a587cb044e111c12785f7060a0a6445f87a90ce6093c2fb83050efa22b412e8b67029a231c310854d053e19cc2fb86a10d3a08541cb88ff0b462aa413283dd016a094404b46218532097467a8b66888f000c41f8825044e1ea40f586730652007c08e83431202111a30dc305100229ea246c5071ad5111e65584b7137e2a5c4a2422783d6352c00f87eb060a2adc1ee839714ea1d220f5c01f0fd6209446986a91af9069610a869c800720946b6882500061ea40d28393156d069600187a9003e1fac50084dd063e0e644e4834518ae123444e862111a6173c3a84003803e1fac18f839913920dc433083450bee0f5c412877d110a22b400187490cf60f4c16d83930f96093c182847b16960f740f581f912661a140c7837a803f279c11381a5107e198400188250716007c467824514e217743a482150cf623cc1e9894305ea0bc415c85b1088e12920d2c825003e089c19e89f313ce0514468865d000619cc0518657097e006a00fc825044e056c4f3886d0646186c1a18c63023a007c66288d3034a19cc5b58989112601ec0b68968834b089c412861b0686047445f89e710da03d41c58857107e0694330831f119e18ac3018081056e09741a7462b9902227230dc825044e0c8c1c589e70ca6193c194832d107e007c330807500061b2c30d828905620adc4a1862b1791287e2ee85b093eb14142fe448d8d5228b2113c9e710da1ea4412838b0726215c3e589f5104a12341c9838b13ce21b43d4807f117e089c50f867316fd287e4368857140220fa113c0190ce232ac113857113b928063d48a1d118d12364f3886d0f5201fc45f8825110a22b41c5839310ae20243e58ab71852123441f81a50cc20c7c50083430ca60cbc00f802113d6234c30d8c9706120f7230dc5dd0e9219ec30d83d2940320944f3886d0f5201fc45f8c2907261f2c1c58857048a0cf446789eb11a629c42ee82150cf632ac4a18777137e2cbc319844b0a39123641289e710da1ea403f88bf18520e4c3e5838b10ae0ca42af8343003e287c2468a00943f209419489e710da1ea403f88bf07261f2c1c58857068225b45008a098ce6028c32b4a018f5227d646989eb8d522b5a4f3c38f1049277649e86a093af14145c649bd841a06124ddc5af0ba60ccc32b487590ea01445f049b9873a07ac1f0482984fa174c414801706d6016455e49b589fa01ec48a49b1922a0fb24d7c14906c9269e13e8880933f0524059499d826a01724cbc12f02c5265608e81549323107c3348a2e8f0b0c5451a400d801a1e120b8c00d02e1071600681c4832700340c944ff801a13fa3a9c00d0ea51e0e006878293070034520448d801a1232391c00d0e452516006894491c700344714979801a30ea4bac00d153925ce0068c12832b00340ca48d5801a23524b6c00d186925a60068c6486db00341b6420d801a08323f7c00d0fdd25660068cf892ab00344b44951801a30ca33bc00d0ced252e0068b648cdf00343374943801a25ca49ac00d16150fde00683f687fb00341fe4471801a11c2494c00d13050fee00683fa90f7003443d4915801a28fa489c00d12f123fe0068a3891df00344dc48e7801a2672189c00d062502ce00680b291cb093c694484b88422c5a2acc55915e6162a3cec50509ed0c0e0068471021a1dcc425801f0f0e1ab4257873b0ed21dc439083028ee300343b88acd0ce62c2a3c3c00d09861d0c68c879c895f0034086877307ae11c4343865b0006212c3c3410d821a003403f87670e76056c257879d06e22392086c00d00fe1d9c3b486a908e21e74086874315ae0c0a472c00d08e22b14472838b024d23960068471071a2b12425c51109a512be006884b08e21da41c7876d00fe1d9c3ce84af067e2f02257c6730ce21dc450e874c8943180c25084ae8b7b17742e9827d0859014e30f83c10d45002e029800a869b16f41a646898d12002a3a9c75300151de62de87789103220400544fd89fa002a246c48d00151c36386800a8397072c00548e398e6002a311c5bd0c452366626800a91ab28c400548d19786002a465cbd50015230e5fd800a86db0db400548b595ba002a446cb69001521c62de8cba90532d74005480d99d2002a3f7ccd700151f3e2de89d68f1733b4005477f9932002a3bdc5bd15551d96593800a8ec32ddc005471f8e3e002a3aecb590015008e011800a8eb325b400545e38bc6002a3aaca6b00151d465db800a8e932654005467b9796002a33bc991001519d6565800a8cdf26f40054621969a002a30ecb1f0015186e310800a8c0b2924005460191ce002a2ffc929001508ae115800a8bfb25d400542838506002a13dc27b0015175e2eb800a84ef09dc00542818502002a213c4270015179630e800a8ba3174400545af8b5e002a13ec27d001517662ec800a8bc319bc00545df8cea002a2eec5ff0015176e300800a8bab16f430245d38cee002a2e7c5fd00150a1e2de8286851316f414445cd8bca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac1cb88ff0b8a275427280b505ce191c31f837b06f20724162846893cf0e3c06b886893a71a9c2aa866290fb02bc406c38f10d107e6460883b0bd2168c402838f10d20e2c42981f90b6f094c20585b683f3197443e831f07320d4409d8393101a1f1c0fc8309131d063e0c6818f114927262f2821507a9270630f80b2873b0e745bc49b587a215bc35044f78ad613da4ccc5b514e2168445c49818a121652459c211044202ca06bc0d7015e1aa456b88b290cf174c4334963893a116a42ac8551181255e2518002911f099c03685f3053a223c12682ff060e2072499c4a30b2626c2487c5670345216e32c865f10b620ac466821d065205341124097814a025a42dc65f10562334285885a90ef14cc2bc485b93e20ca44e5814d1ad62fdc08488768f3b0884108885a83f712d42ef84270f3a173c0fd48eb8aca1e12469c07f119f288443948b98652174c32b41a58bc2069204cc5df096a0262458c4130e0a1c42381c70300e51d4e4718752915b22bc4104867828a2d9a005c00b10cd22a60058ac68013002c004415180160542452c00b11d503e600580f89063002c418489d80162e8a032c00b00c901260058048808f002c02348958016292a436c00b17150fd600583f4891f002c2474865801631b242bc00b18811ae600586b88d9b002c366484f80162d8a41fc00b15e920de0058ac8904b002c49946b180161ac2389c00b0e251af600586bc84e7002c139471580161c52361c00b0d851b6600586d88dab002c36a40a180160282369c00b0da51c4600587108d7f002c35f481f8016260240ec00b14210ede00583b6901b002c4b147c38016243a3d0c239050d1bfe56884af8036007400984ae8ddb067c093453593ee25742a083ff0a2a120624f845482c7045423240c180ce058c0b3812b0182283c1b544678a6a195a232c79100fe1fe222fc81f0685114e28288e283f712742878565084e1e0c229409f896a07ea04ec4a311cd0266213879c8127166406885948017024c46988650132027c2b588b9119e024c04c809f0aca027400584b5171a0ffc3c288950bde22b204fc093013a234c04c800b103a16642ca80d1093a014427c81d3013e12d467d84d5023a088a04fc093013a165424e86ec813b234c43280930132142c281886c8127207404986ad103a2c240fe83930f850266454800b0902002c233846508be027c04e80990bd227e2243c595093a189c5b6864d0d39120e2d185e90b651206334880d0017207424388b90bc2085434e84670132027c04e845f08ca0e4c596838f10ca002c2b581fd107d002e0058895103a121c45c85e1042a1a7433d86ff0f4222c42fa8481114a047424184a70c862e5c242c9bf09ae15dc28844839152197c242848309c11206241848114c51bfe005881d071e219403f88a502b6121c45c85e1042a1a7437f84b70ae2159c3bfc51d16d91bb644a846708ca117c04f809d013222944fc848309022272243c81d0dda20742428487071e0e2c432884f073e18d2376c6a901270e3c432400b903a024c2e7800a89d315ac52b409391a621942f085d31172209441b400b8126266445489b511a621943bf88a510ae258400589570cb612142418655094e13a441286ed025620dc1cb8368936b266445480930efe229432d88d310ca12142418125022212bc19685af15f6195a4ccc8d310ca024c3bf88a510ae109c25a89950f42135409281110ea21d94086477f91a6219409bc4c3115d024e46988651332229403f87a10126143409b88a88127266445288b908ce119422f809f013a02643bf81370126109c27b85710dfd1dfe233846508be027c04e80990ca204dc04984270efd2666469886510ae266408e8961138222a432f89b4938312d44ab49b591a6219442b811d090a120c27084a709a9266645c846708ca117c04f809d01321e841c98b2d11a62194005896993de0e5c3a449578f06135a42bc5130a1e215c3d048d3871e2072463c56b0d39216e05983131093179431942378a2a087c2cf4009801208da377c66d0ddd20a62ee8828906319ac64b46638cc62ce236dc66d0db50b8e34082e28be717cc42d404d809a21223c2c50f18ed1cf633488508ccb199439e475f8c0620c200fc50d003d1d1610d87848ccf199c3af45978cce1d1227fc0a709fd15fe28989988a2f15fc28b45198afe1462114c57f045114762bf851c894b15fc25245798afe15e22bbc57f0aed15ee2bf857a8007165c001459b8b36000a2ccc599000516562ca80028b3f167c001421d843a000a110c2210005082e1058002841f083c00142118422000a2b2c5650005087e10f80028b23164400145038a06000a285c50b0005142628480028a2b145400145938b26000a251c4a30005127e24f8002893b1274001456d8ada000a2b7c56f000515a62b480028acf159c001456b8ad6000a10bc2170005086610c80028a231444001450f8a1e000a005c8c700061aa445c800b0dfd233e45788a48dff007400d80130dfd231e35688650d4e19dc45c48bf8bbe109c216486d90da1e82456c483090210e244ec5f514c522162fd806d0879203640685a3116121b603f88a490af080c41fc6ad161120c618b8956904b1aa41d286ec901b120c24385c49013163c2c580c517492006346858a8fd716e44e08433153d1f9600c8011024d) (ReplayFast.packedGroup 6 0x1bc40940b9810224e2037c38b071e211a032c0810a26061a002c6a7190e155426e86611ac20fcc46f8aa30c6a1ad409d81390c7e19fc33e860f069e138412e82e7083a170c2d884c50bce161c05c86d301421b6c43686c50dea11e421f806500de001413740b98aaa1a9c3308aa30cfe358426e83f30c6a19f446f813b0d6a0d3c173863f09c2170c262858704ba183c20e85b10bce185c5e3843f08f211b205bc0b701721632384c0c30b0d185e2aa86a7154618d431f867d09c2108c38487390c2d1e1610f83ec8edf1a9c2aa8bf48c870cbc65844f5826a04c435f881d0e12212a12fcb6115ee0d3c096825f0d6513360818411099a0942164c305049e27a20d0cd291056022c63387f08117235c27a87bf01161ebc03f88c503420e4c3e881f507160ca43568c5b096e176460e880301ea04940868275059227fc3b789ce859306843df808b0f5e01fc46284f50d5a316c25b85d9183a200c092810d04ea0e2c159860316da140c16445d9801e006408889730a7b1364287841889eb068427a853d0b4f222c401453d83421efc04587af00fe23140928111021a09d41a080f507261f440fa83e705fa2b6415844f583420ca4465839701161ebc3df839313de1f4219ec0570cad0b260d083290116200c09281110e760aa650682750c960ac41218085014e0b220d0c38f10e60e2c42e81a1108a022c3d782a9118a12d419e41a190e6068415488c507261f441c5885d108a022c26a834109ea2db43568785093a16542cf85690446029c4ba44f58f5e0e644f741a1834213ce1c5885c8343022c3d78845055223140d08503067b287446641a183422112154c08b0f5e01fc3df408b91221e2446b808b118a0aa42d388a28553022c462808109e61454286833d119a12a4154805507260e3c3e888730a8207f4263858f07fe1eb2154c3930fa20aa42e9884509e614f428a44f381020aa43278c63011613cc2ed895f0bb2220415c834117b6250a279c08b09e60204154864f18c6015466344f38552190c040864f18c6022c301895f09e613d41a58185183a079c31582fd062e0f9c439464381020aa43278c6301160cf420d880c867b1ab43df42a98c86228c04082a907fe0cf443e880d8c06127422e435786ae0534406487d8116231432188a3067a0e4c3e8854105520ffc040838f10e61ab40fe858f0922180c22e433d8c86228c040833d0116231428a850d119a0e4c3e8854113ee03d429e88450652200c60e814510ab05f4406c4ff044914f61c7838b10e61df442e42a98c86228c04588c50a7a203428a850d119a12a41c982a9098d203604085e711ae17a413d833d101a09dc09f8bdb030e214e27f80b2901b235c2f485e70102220415c8c1d128604245ed427b84f6236a360c32904fa30f43f7453d9436235c04588c511221e242d9853d17c9190e04588c511ae22443c485a787261f442a2c5f5080e16cc63f853d8b762d0432185a7005a03ec26386c10a7a151438a47758256264219ec65d0cbe27c413e88cd0652272a045c775183a0cf412288d70116051453888d081171dd408e896d108a0e3c439880d01160684288480d8eea307428989168f7f0e3c4394775823a25b41a1832b10ba200c422838f072621cc3e887750efb0e6448447758a221352132c109028a0992083c145020e340c0a780b28e43035c41045858bde107c2e24455893a115227cc2190165064e2b381a481af064c06b887d1189035e06b805f0e920e5c1c7839310d224243e3419389f2035e02f80d7032513e602f838f10d21ab41c9838b0f8e214c5b989691189117e454858e81af243c0d2405f90aa20340c9805f0f4a117c356820307c20e5c06b84910b1a1534190c6270d45035e3f388c10cba17a419080d71132180c2d186330c1e29c42e3824504ba0aca22fc19300be1e943f3832101ae226430188c10bd2168c32e849d0c66068c1c5860f0ace16544298509117a28742e3883b04ba0ca4391432183261f9c02f87a501ae226417e8943062e21a419083e70d5a15bc1c5885307ba263c1cb87bf10750c860f38203093a15bc2cd42f186320d320c9c9e71189017e17880d71132017c46086310287222c315405f82b6035c44c8143118a02bc43488550fce180c04083170ebe30244a786331b0e017c0c982888287050c178c8550fcd050e17880ad0642035c44c88c10bd2168c32e86030102117c18b88690d5a050c15b825d09be0a2400885c9083a305a26fc32919cd050e18b886905fa02046c3814303ce0f9a22fc0810c0602b4315894f0572361c144832f028a266a178c0d71132230442a87e70c0602044a182f1057602cc122877c8643056c06b8899100a12741908869015e231422f81e7041e0874059861f05e21f9c1c58853126e20ec33988ff0d3d0bc630182f088bf035c44c849d0a2a167a190c0d7113208de24e823683930c8432440d7901a07e40e488bd085e014406b81c9117a056c05788c50ce223040fc883b085e01444028b5f0fce137c285856b028e161427c85991b0e117a26fc6ad07261f1c3908d6281af035c462867109be068a0fcc1c9117a10bc02889e7118a0e4c1c581f8876715342b586ad125507e633c81a30ae212ec29b8c4913b907260fc89e70652230440288c50ce6107c21785e90b4619743ba8b5b04ba0ecc1b5836710a6)) (q (ReplayFast.packedGroup 6 0xdb4223800f06c1111e1508b6b014a250c03d86730e9a25940a286cb19b2042437d817d043a145c4a0805708ce06721b6c2a116d601ec18c894e86c301ec052894305760c566808822855f0a845b580a5044d0aae15082a316d61c8c250805504f90a8e19488228543003443588cd02b6208c19480af1192047410983430a260914680889b028a17d44b588d084e301ec05942658a1613a20e2c07500f607143a6425792c2134a11dc2e70099087e19a89cb097a09e40834199866a21fc0cc80b301e60f1c32683688333066443f80b282f705bc19a800d10c6056c10f807b16d6228c40d80af10ea084c44d817b0a222064561884c843f05bc0a28335001a218c0ad821f015e228c5b5823b0d5a08740be8109103508ee0b78335001a218c0ad821f015e228c5b58899028a014440d8cd9021205f437d81e7043a1f0428b8541147a312210fc65d02de227c0a28335001a042c4a0817d03060744288881b03620d0c114824509fe16e436583ff137e06720e2c33316d505d6199889306322daa0b7c81b127e05bc0ba8329001a218c0ad8803023a04640578725011609d433985ac82eb0ca4006886302b601ec1578b6b02e905be006886302b6206c194816f00ea01ec3928b6b04aa05d645181718c4202ba0b7c03d0e4a04642af403d84ea095415b400d801a0a8c13882ab02de21ca006c27106da08ec156803d001a053433c89cb12fa014418a836106ca262432a85010082142c1df84710af100f60b88265007a087c1b08145025608ec1b68271048a1d7c0e2888104ae05d2132c23b055a255415c860304e20db40e28255007a087c0b88361025609140bac82304ca274c0ba42659a9e228a10fc17104760ab44aa821f0f0a24540dbc4a30b3d05c60b88265028a08ec1b2803d09861d7c28b81b682e305c411d82ad12aa00f426180110ebe145c3c28933122a28d41c8809484cb08ec01e836d04e209943a0824515521d7c3924265847600f41b6865d04e2095c0208823062a04ac0a48bb312aa269440d423b807a130c138836d04f209d4150823b028a05240a6835f128a02cc02a826504e209e411d836d029a015413a8145128a04ac152825d08b2111c020874d11521c92132c87d0f0908ee18a82710682010415082a512c900f601e874504761f2c3b3826510411f2e01e896f0f9609c243ec4a10a2d08ee3a2896f04e208ec3e5c041062a05244aa80b305720d7c37e474584e208e4495894e855b0ef44d7423b862e08ec1568511057209743e5836d10ea1d3439288a902560c540e28894855b08ec3e5836d10ea25bc106836117ba04ac4aa894f05721c943a6825d115108ee1b6887500aa1f2c4b7820d0a2626845ee892912aa253a01ec60304e20a94156836d10fa236c49c823b008200f418a81c5029a231445e89d3043e1e140c38915126628d211dc271054a0ab41b687670476272c45e81c5118a274c3c289150722128c04a874492730db419a814512fa25c41b2897f117a0834462818513a606da46dc7cb1272236c4af81c50e75257e1388255038a20aa46dc36d00a22f8443e85e704e2091446d896b1191236e4af851111b6045c10f8271055a1e1448a84a314bd257e4e9836c92730db40288be110fa09c412b8041038a236c41189d31055243e20185b291b7087c288818690fb09c444c87cb10fa1c9412b881a90fb09c412a881a8f97051408583148f5314441f4c6a715590d864b889bc862b25c4106817c836f245418a827112e20834151817d008224cc51a81b701290a8e13882a300f624541b2430f8216046c3a642718f5209c4153c08b105509c61b687a9061e21f413a890f054e06140be83170c560fb40288361072e03d41f487cb0d4e236c28b8899072209c43e043e9861e21f413a890f054e06140be83e9062e0fb448a850b1266341449c48db80a203d43e586a70a2e236c46083910f9a09c62a082710991236e1388a170e410fa64af830f121e0a9c0be818511b628ac1f48915036e24cc3a2495f854e0c3c487817d030a236c51583e9122a24cc49cca5d1469002e131800a854f21f4187807b054e26c249bc0810a2a061246dc36d061e1ea446d8a2b069b24541f4834c91b71374487830f11b624dc48a807b0a2e061249bc90f10fa0c3c37e83ed19660a9c28b8bdc91b7236c43e490f90fa09e4487487d90fa24ae4aa83e9135d236e18787a906da09e413a87cb11b601d40be890f82920d7c37e80b291b7137418787a906da22040a2831716aa26c23e5c11b11290c3e18787ca8f531ea45b583bf0df922a620f85ef0cba2cfa223c20d088e267c0c0489580a22f8408588818e9a1c944e9873a8f531ea418b82b10f960d641f647a986520cd41998d1686db0db43d4487d85621f2c439c07b136113de28184b50ce213da436c21d041e02ca1fdc4b907f52036338850b05f61a74049880d0b31212e34e86a1101b23fc47782f902251eb610e849f00051c2618483010d7d09de2d78277117d1b6e2cd8599093a146a35ac50f093a167a08fc7b5023e1e3409a805d1465047e00287b5098a1eec35483a502b61d2c1c58b0d0f722254340831f023d185e288891689c3047405744c5871e1ed2187c30f041911b61f98812868f1c242c5426f8c8e0d1c2714005800a0e941d6826f00de0fca21fc38f0fb50fce1c3881484df) (ReplayFast.packedGroup 6 0x1d605281d1180900ee069818b043a01ec052815b00ea02bc415867300b6208441384dd044e250c251805501aa00fc250881b033200ec3ba817c8077016c0b6803b16b626243b4825d09dd066610e859e8317056c03a80af105619cc06988ff0d3e1a842b789c080eb034c2888075033a05a40db819d029201d408d810b0ed209d402d84dd0166062c2e985af0eba0be438f418b80ea06740a48117016600340c580d3104e066403a811b02161da40ce8149066602cc13a85110c9627341ff81c505620bac12141c5848a16e20cec19900ea045c0698511001a0d740c2820f016621fc1ca419980ea046c0858769066608b4413881700b613741a2828b00b2020403d816b10362dac4618afd1056168c2f5841f0d52198c2ad8a9b0b8a10ec30a8611080609b437b871480eb066406980750102144420c84da8333034c288800d17b6061c10b821d01661354326818b98a60e520a7c94509b504f65838af904e62efa087c0810a2a258a069c10f0292053c059807b027a034c3f7413d80b604f441585550d5a197c087812b09c62b0c31f88130d260cc41cb818a829f016c09e882b021e05240a2814f1586204c19883c50317232c4e98992829f016c26e814f010201d4214881b0ed2274c3b2414f84f2250c15c413d827a043c0a481450ce6053c0c580b311fe2dac13c89d10caa1da408d8b9d09b1062e0a7805b021e052426e822701a701ec413805b027a043c0a284dd00aa034c40d8b5b04ba0c6415c40d380f6144c4d0845b0ed209d4069414f8c06016c32f85e7104e043c0a4812b09ba206c113894316b6107c12e8b8909ce183c2a6814f00f6222c158414f8ce623fc352413d9042043c0ad80af027a0d7c0a7416f894201144ba414f9056043c02d88270292051426e835b0e46089c4f6816e827b016c32f8821021e04ac0ad80af105619cc4a38696821f04f44bd836504f2053c3da810f13062cdc0c5414f80b604f43c5866906ca09740a78199038a067433988210d5a209c2f485a30b8e183c352854d125906660cc81c581ea053c410854113ee016a0ccc13d1966053c02d878b0cd20d9412e818b03ae041c33986a50c1e209c2f48a6c8317016c26e818a829f016c09e878b0cd225ec0a78769066a042c1b48673105606740cc8d14833b01ec27f817c829f016c09e878b0cd20d9412e80750236060c289881b1886209a087c7b50546271408780b30ed212e40a7418b830205f40408516827b071413e852d038a09d410f88ff054604f4410854104fa097402d8821095223fc26e8055093605ec26383ff094104f60e28275043e23fc15181fd00f6268c409827d04ba0e5c3ab805b02b60d140ce87690236060c289881b0d5a22a41f182ab0316063409e86e70e121fca155c49b0543191431e837a833b071413a821f11fe0a8c0cf807b13460f441ac810b12820a840ce42a586ee19041be42a182160a944df421f80b6071413e866906b209e40068107055e016c0e2827d0cd209d413c8769054201d408d83c710a605f20e2c05b038a0f141e7821e838b071400682ab0ed20cd427786590ce6041c157c10b1282076c05983d509fe2062155c05b1312230c32c8673020e20ac15083c7016601ec27f81850a26274c40d42a180b6087e68a882a838b016c0e2867311fe0dac32a8b8f09ba087c5148516843f004403a800f023605f448982b10413251426c41c5971e01d41cb805b09ba2bf4083882b023605f40ea84ff01660f143d4881280b707140a6867913120824286805b00a209f44be82ab07f1041e41088af1055016e02d81c5055e0cd44be8279020e042410f82090a0e1c841d987b480b70abc0e2814d0cf20db428081e30412141c187898900b61d9c23883b30af21d0c15088fe80b707140a6830f00b601d422389c507ee079c0fe817d02321ed2223c1c5029a19e41048507055e016c0ad8279079e2d9c057882a87ef016c18786ad14fe0aba1f2c32911a10ece187854100b607141048507115e053433c836d0a020f941d9882a87cb0ecc045436d838a195425e8679029a262449a8c63139609e44e2830f055e0e5c02d8d8311f90d86122819484130abc10481e7061e0e5c47e805a84130abc0e2814d030a2fdc040807b0412272c13c827d06c202ca187c2af038a19e40a6850b061e08244e5827904fa0d7411280b3126e0d860f1805114ad0d7603d8315843a0612187c1c50a160abc33c814d17ee2e3c10e835904490abe0e28679029a1e8c32a82af0a16082427d8bf70ada087465942af838a05343c5836504f209743d1867907ca326c02d8989055e168c32e86ad0bd2172420e835d0a9a0c3c4968769138a1ed2187c1c5029a1e2c64d887510410abe0e28c9b104d016e0e2800d00b62052155c5dd0ec1016e33c814d1312003419488d116ce016c6a682791ad61434028810718c61db2083cd6b0a16053425e810701e631240ed853310ee268c0ce42a38f6a0a8659b8d02838b0a8433982a300320ccc13a81c5062a16b2151c2a3055e0fdc02182aa855f0a8c150833516d601ec152c00f08322f8c20d42a38546180c44d85dd11920a944f688bc854b0a8433988c90546177430182a509de0abc3a6830f05550abe150867309de0c540ba42ab8abe208a152c89b04ea0a944f688bd061e200c41142a385560a8c15782a116d6))) (q (q (ReplayFast.packedGroup 6 0xa5e19484b50cf2195c1948241139d08e6402832902c60a1c151823d0472202c1228341055616e41ff82968557173c45f88b4854725143988125052f26fc5464287822224041a141638f220ca45868163100609144058a71119609f41cb828713dd09de2ed827682c70ca43c88111024a043413a828707161fdc0b1829593de2c32143c6a90e46203a0b1c397073e2744339880e826f1fcc2898213006f1f4c1c580370fed000e3f987f90986119400188af101e137c09b8397161a058c484818a84ff0ffc2dc418b8a2a062a0b1c7f9098622bc407867308ca2d9c09583291396201c2778b0d09be04dc1e78cc911fe058c13f8541157e14542a687ac82c70ca44e5880705161f8c1a189a701ea015429a41378ff2130c457880f08ca19cc19483690256326c1aa880680071fcc09b87d308ca130c3fc88af101e058c1a0800282c71fe426188af101e119419483431afe0c8c0b187310f660a1c403814d0f46230c1cb805112120992143c34301ea12a45a284ca826f119426183290ff20a2c02d84dd026e203c6168b6b18c601ec143832302ea1cc2143c7e3068233640a2851710da05f213fc329100a11943fc87d313ee03d41a180870006203a12cc9bb12e61fca121c4270bfa24640f08578844f19b459f8a230b9204e440f421f951a067625b8b6c819712a42aa8674810f22bc402403786520a2c08e848d0686201c32f80cb101e1a041cf86a9033a1ea41f081e7030e1a4c60180370a9a255c043419d8a260672065c28b01950676354865f07c2079c3498c030a9a0672005c08f011a0c7c00542178a0624ba104ca7d193a13520ddc36507da152411081d3001e006412d82b1032a02120dbc4b9065228220c1c1d90a6d05fe2b4859a82e3140c3a9416d808a30e209ec3bd122a2554513410f8c06043a069c5af02fd034645d89fd0f7102a62b3859a80070914065867306522014586880b0152272c1b3836b100e0e5c47f812b121208742518abf0a9a06940018aa90a2a1ffa054c9010ce608e412c803701520bdc3d040a98ce60ca44468749042a06941af80d302fa04f448980d1015218ca09ec32911720bcc27584c08197032c1948097023a0d0c2468673047209640a7804505ee26fc3d085770349032e1948097027a2c3408e848d0ce60d9c27788ff079e04741a180cb02d619442d7820881970e5c08e816d07c21ab4288821d019505b60f381fd0a22032e251818700063324065869b0baa18ca09ec329023a0d0c3398305027a149c1cb88ff02da079c4a6821c82db0f7c3568511030e03342cf416b8e1a08542e784290b9904f61828329023a0d0c12283930ce6056c1c5814f027a1ab43a587b907ce08140f88a7b10ca0e5c364836706d209740a28299052e1e1c2fd8cd4827b0c1408e8329068627f40a740718fe201c409e88c4829f144430b814e827b203c182811d027e0e4c09e413f8a22095a038c8d70fe205b4038832908a20d0c08a813d93fa1f42038c0970fe205b4038832910b605c44518183119a04f41ff8199036e05ac1b2827f027d05ae42d812b145e1074194834302d611520dbc85b03060ca40c581b703760dac0b583428377192c5f4813f827e0d0a0dbc49d0ab906660598cc9043a12040c2841d1581062e1af82f50166332418a4183865219e464d89cb06ae0bd4664417186520f5c203813d02e2233209ec32917322572038c0710306142c46689ed0ba604f20c1c18b00e3319c2fb88a30a2a143446686ad08a222443c4815b1a120a6414f8ba9030601c417283de83071ab4194892d0fa204541a140718aae2e9436985a50d8a0944038416d8fe2025c1228199030629c4451850d119a145419485d302da06dc664817305060daa0dbc5d30cbe0ca442a82450bee342432f889102562afc517854f08461c1c1398b4b101d060e3f88199114609142fb84c30376216c0c1812b029a23345178cff083a016437181b70b720ffc22a41838fe217dc10b821f0305085e09f88c314ea203a0ddc1bb042e174c461813f01a5085e3f885f7012e0f5c3e78217043f016467f42178306061408a81c589fe08a20ddc7f10bee06644518245098604ac0a68cff119a016432f8a2f083a1b8c53881b78b9e228a0ccc2451a51062e21784c306520f5c28b81719936272c17a838b07a905b6194816d175e04fa09ec329064635fc1a1873b02da0dac14a88c281a70ca468e4097829202b4194815b012e04f40698170827b025c0ad84e103aa025c0a4832902b62e4c0cc8180812f137c0a480ad0652025c462811d0686034c1cb81d51726062c0c040d386ca0da43d085d2812f137c3f881490652025c1b2836904ba174c2f8880f060a0a6412788d6812f137c3f88397012e1ab45cd409789be0f1c42e81e303aa0524194885b012e272c5b388cd0ba606dc25488910f1206ec4518b930e7a03d409f8af9027a1584265822d0d0616a43968409191d025e26f81d501a60524194809711861cec09f8bf70a2a2e4a04bc25d10b6078c0ea8891029206ec05280ad050e00440db88a3012e021c285817d119a03d424d841f09522e442d4813c836f14540cec49d0005062e0c585148333144c05740d389be0524052832902b6003c084807502fa060404385150a26034c1b48397015e062e3568b9b0fe1034e00c80ad0c9a2fac07981db06c9) (ReplayFast.packedGroup 6 0x171c218831b0b1a1a342b140b793fa00aa058c9df105901ae21885c480571ab432e85f500560c042d182e907bd00ae06885a30bea197460f802b0b8a171c21984cf00d61bc4538824b04da02dc35683e716f60c2436a406b8cba17d435680d10b4600ac2e28433099e10c42e382e70816100c20383ef183e01ac1aa86f50de61bdc17c864904661acc07180b10e2a0c3c0f882050d7d0c3e187858e8163168c05842f98d5a168c17c84b304e60394058c60d14e20b341228c0b01610d56356865d0bea168c60f80d107de101c20182e700561714218806b0866133c2e3840b05b2192417c82730c1a29c41668245166a02c2035c71d00d609cc33e854b0b1e161c0f8848f17cd0be629485230b0d0b661198b6104d901ae29585250b0d00ae068840b08060fbc2d185f50cba1ab460f802b049e2d2c18282990bf2170c035843505f216340f886cd05b100ae356865d0bea034420182e70816101c2d18c1f005611ac18d81f1040a080c23486cd0aa219fc34983d905b20914058431b81a21ab41f080c78d5a19742fa831b08d6168c60f83550de6031c234868d0d160e942c5858d0a4610c43248a9b046604da063c65d0bea1ab42d18553018e162c2c685250a4610c4324823315350d5639c88370c310c6e6238497061f14842c640c7839e0e8c2c68431026d02de0f882050da900ae356865d0bea168c60f80d107de101c201830f0c161844173840b14e2092c05b86cf0e3a152c623802b018e07c418d858a818f311c60f83ef0d66184436186bf0e661bcc2b1858b0b0e0f64218813716c22bdc07280d8816f19743568c1f0de21cac1aa85630daa02dc1848205092e2f1c06343558cba1ab40f88315026e10c42c6831b839e0f8218ac6ad16f50c3e13986bd061e1cdc39483090c32152c355882485cf19742fa86ad16b6168c20f85c505ce288c0688403080e0fbc60f831b16960c5218dc2730d7a1c5439b8729091e18642a58801187d0c562fa8b5b0b460344205840307de0c5418481cd045e29c20e6c65d0d5a107c2e282e71446307c05088e1008e1b543598b6109620362050c65d083e17141738c1f026e013437a84b1014213940e68850862b19742fa86ad16b6168c20f85c505ce288c068840b0806101c1f78c1f061e182c53882d704960c5402684b101b2038c27243158d5a23841f382050d990c3e13986bd0e2a1cdc394848f0c32152c1f18c47113903462d1858281630c5418784250d5a02c43da87b707160342058c0b119be0e4c41143158fd21e3c3d88cdf0fcd0c3e02d87a50f261e34091880285d30ba420242f98b46307c54d85c505ce2a4c30c84690e6e154c13942eb8ce619c441e42e58d020dec131818e8417082c27c429794ea1f5214ac811000a208a12fc19d15a109261c88d3e8477249c280421f8a9e1bba0f6c31f075a1a041bd8adb0b2d06f60fb80610bee198413385ed153e3224210870704be1acc5b082e904920d4c45084f480071fcc0018296829f12d43a889610bbe08ea082c4b50a06135206cc60916a5021e1d183508007000c0a74065823a0192001c0030fea021c3be81ec805f01fc35688fb037a1afc37086e7051e131c264802f01b20412043c21f101e021c10f880f0d52000c3fa839907ae0a543ff82af87c2079c35a421f90162a342b382af100a087c243850f0ffd0abe0d280030fea0f5c232880d00aa27b43ff859d021e1f4a155c6270d3907b60f687b285471ab445d421f829e087c3c8842f0fe60aac40382a3055d0a5610f879100061fd43f982ab100e10bc15183ad052a1fe2157c0030fea0e3c3fc839905290a8e15182588557000c3fa8a1d052d0a8e3568297871e1fe212cc503013d087e3f9842f00061fd410f838f07161fe4586877d0fed087e288821e8487129c2a6873c8437086c18d80d4842f141c04f402d8ce2085a012c025005a0a6a11ec6610be2246a0ccc5fb163101f62548515014e01f40cc88f9030d000e3f9838f000504f613e85db027908ee25a85050485014e02988b30b3506de12e8a6d04f9058e2818b8c826f17142e482e704d900de5ad823b0b09000e0018805147600da060c4b5097219341948951068604745068958806f1fe43f98003100a03043ff8137101e06dc2e98679100e00dc0b18790829f2c6c3fb40378652047401b834304aa053a0dbc7f90fe6000c40280c1026e203c3ff83290cae06dc3c8811d006e09641a1805b047a053e4e9814e836f1fcc00188050ff2030409b880f02c71aa41c581630fed04de3ff83290ce6195c2d081b7026d0966194803711aa09f443341b7865209643c8811d006e0d0c14581b684b309640ad8241865219cc32b805706520064120893084b31ffc12c805117c21e441c987b303ea19cc194829701ea25644ec81610fa604ac4c442978bde200c14b81b7836e1f8a14bc24507261ecc0fa8673065201b40b2829b025609741b54259865219cc32b85a1026f26ec4ac880b09b217d45cb40c180062014060865d0cbe201c25a850504b103063fc87f30006201409b80c0850f258454642398a9a1554287822d893a16520b1cad71619030640281630fa61e4419483930f6607d4143823906860e2c07a81250fee043414b8807116a030433989eb101d03062f881f5045a0e2c3fb83290ff6202c2d180c100c20584427839b07b5)) (q (ReplayFast.packedGroup 6 0x228c62d84b7137e26b44cc80f50a0a21144e38160832f022c3f8806d099e1efa09dc19703c9021e09d808684c309a413087d687c71e7c03f889887b7159c57342e785ce0ae21ecc0a5094205bc20d40df81be1b5a1d9c01d07650f1e40183290ce6256207dc4ad01f613221dec82f107601fc3ca435586aa23021d9c01b00260e6e086877286ab0d5443743818ce2231a033c06707010de6417805b0fb50dde1c783910f690db61c7882286bf34fc3dd435d871e2a1a1a6c78d026a1f2214ec11d020908f63548d3c841f0e644d94201893a145408e86b50b2a2584107857c8097159c116402d8bda209c2f88bc50bda0e3c4378399004f0e2c42c4025869a009413385f10cc20d145e2890d0bda172c0958135083a2324013807f18ea00b44604027869a00942f68267047a21bc14e846f070e2162012c2670be219846448bc5121a26ac11e85cb009604d409885ab004e0b7c012835d08410096383870b0d661b0c012820086bb099c486888f00050a7613386610c8a168c46b863706a60e5c09a82fb1191009e14e802716e90d6e3618718869b17b43d5429382461e620e5c98d0f2606ee0dd878f07261e34001803103fa0c144a680308377048c3d780310d5a0e4c3c681fd14fe0ca4465836900621a840f08cc3157215dc1a180a305e504f62b2859881bb12742e7879c8063010c3d780311319031e1a6813c813709e40dd404399ba159c0e580530f32165405481a50f56037406387950ce6026c34e86a10f3e187c47f850f0a12082c064805511ee115c194841b19fa010c1a141cb99ba159c25186270d3a1a8c33988e70f2a031c3cc40dd81ba19cc3ca8cdd0c5a031c2b380530f3103763128cdd0ace1a72063c1230f5e03740e580c681bb03740e5c79307260e2c3c6877d0f2d03763d58cdd02461ebc1eb87470f361e4c1c9838b0f1a1e5c2a283990f3e037424e81e7015103763d580030f32048c3d788fd018e1e4c1c9838b0f1a03743cb40c799ba1e9425b87ab0cc2159c0d2848714e6168c28780c70f261e7c2c2839307161764307893d0d4503763cc831f073219843a3879b11fa03742f485a3069e0f7453885b304d2094c166840d06f20a94341818e81bb1e6409187af06b6069204dc09b03960d74149879881370d743cc835f039619cc0018cdd0ace1a7430786270b36079c06e841f01350d7e21781cb00a20d743cc86ad0f261eac1af84070f4a13dc397824086bf1eac06881ca86bb072c37c89870c1e33742b887a7083e026c3d5435b8ace33720e5c42f034a0d6c21487ab039617d43c7879300063374127853113310d6e10a8b2f19b90d1e2b581a48583173c3aa402f805e0d42091c793091600c63d580af0d52196c1eb803100061bfc25b879307161e5c340839f14f61e3c2ee8123033a140c21481ed0d221e54307827d0b61048e057879307161e5c34083d70dfe12dc018850f093a25cc2ca89bb0a9a1b7c3ca40318d5217a42d180af09860f5c3cd8a710b66000c37f803104960ffc12784b7137e26b43c981230a1e031c1c5878d0f3e1e5c24d839f03da1a54050409b8cba026a149c02b000508ae2b5880c834f159c543414f807620420a3c6130582183203bc2670516179c2fb80771952051c46b8005093a053c437879d000a127411b86b50b361eac18581a6829f17dc0a388d7068a31d414986a907bd051e65485f70526099c33b886f0e9206941cb82d50ace1ab41ef407784ce09740a785f70bce32a43d588c906b614342ef88bf0b62051c11585af0bca1d040a58077140602ca0a7c25d04ce0d141ae815b0bee0d1c1458ca910de232403f81a703f614140a7435d871e2cc21adc5f71952109c4644357803a004c00d83f886ab01fc3d543478bf6179c44f88c9084e0c6e10a85b0861f16bc1fe42f98f4e01fc45e42eb8cd62ef2173c94f05110b862ab890685b3209c2fa881a854f0c7c1d686ea84db12d424e88eb0b2908ce5c686710ad62464220859483f323fc35041f1849e1f520e6c3050005039e47f836681c70d1c63e847e818701a421e80c302c901ae2d180dd009a28145ad85f507ce0c24538824b154e028202fc0dd140a17d42d1804d16b6205c02f83e7061201ac050405f940a1f541f080d901ba197450285f513da017c20f85a30b8a183c0268b5b005629c42d98aa704960ffc071836f07c21e4c1cb8511139a1a7a071c41f0cba171430788110142261405a88fe80bf017c41040dd93da28141f080dd01c623341cf82e081c70e5c01580e305d60e6417040e38d42159c65640dd872e00ac17d802b085e037406c802b085e096441d81f91041037612c87e681b30e9415340c78f4a140c3d3404d8bea16da015c6ad0056013459140b78b4617d432e8c1f0d7e1bcc3618733104a29c4125826d16b6171c308856280d7092c538404d816e0c0401586ad03fa19742fa8a0501a2102c20183ef0b4601ac0718315039e071c2c6843115361714538824b05a209b402681a90de2037406f80d904e501ae32e85f50d5a168c18780c700d5038e2d185f50cba1ab460f80d107de102c05b830106121afc37986d5005607f450280e305b21b0c3998403104a29c412582d104da1adc0e683a50ac6163421885c501b2037c07381a881c7168c2fa865d0d5a307c05b830906021b0c399802b03fa28140688a9b16b6) (ReplayFast.packedGroup 6 0x35c0cb86ad0342081c25b838b117226ec3ec88e3021a26fc2258b730c0a01c20d0c2fd0ba60ca431482070c3a12dc4b98513124206ea0cbc5d30652127428788e30b2a0bcc26941638ba60ca426188af027e01c40d28567040d04fe3f0813f00e219dc3a4890b0fb504fe26188af087d047e1ed81a4822f16842d185bc8173045c024401f8a1a177c00f407190561efc038811e811707d4024407180e202e445181a111ad01c60458071108a231408e838b10ba24ec024877d027d04de502800281731efc00188d70172231409b807f0f5e1ab428a808b0fe20c141278071108a17dc24e89c3053e173c02c88ab08b904de04587f1060a02e4462807f0f5e01c442288bb09e502e605c811f832e1eba05cc0b90a26047414340b98a2602e4356826d040102e604587f100e22114182824f138624ec02489fb03f60802024c4c5009102de301875a80931eec09b87d10d5202e4119865d00921a4c3408322809302e409b87d1048e18540b181bf03ce1eec3e6800300921f1c35a87c10f7a15340e185990b36140c28884910f921e3408f80d1083e156c0ff8403110a02da123c163037e079c3dd87cd026e1f4435480b900921f1c35a87c10466168c32e86350b0a15343e485030b3108ce3da87bb026e1f441cf8a32837f1eec09b87d10d520f841cf832282c71eec09b87d100061f3405c85a30bd21ef43a5802b02c61e341018a750b6a210c12581bf06020c245b786d50f861acc0e2cc7902cd06fe3dd81370fa21aa40b18b350f19058e3e680b90f76000c024802b0f821ed43e381370fa21aa432e8163112e1ec20b1c11d0a2601940408bdb038904de3e680b90b4617a43dd81630b660ffc02487c7000600ac3e089d70f76000c3e680b902c600ac3e087b50b4617a42da824514ea1ec402487c7026e1edc3398233078e144c506413782c61eec00187cd017200ac3e086ad0b4617a42da82530b6629d409b80490f8e06fc289878d069a080c0b2858f08ea02fc38141bf8f9a02e42d185e90b660ffc02487c7135a1f120b1c0030f9a02e42d185e90f7601243e381cd02c61f2453a85b50b661f043da87b1048a0ffc287838b09b608cc3dc811d0f6e28743c641638f9a02e402487c7085e014427b87c916b6097400187bb01a20ffc2d185e914ea16d43da87b1048a058c3db836f0f1a144450c41638ce608cc19488030a222aea09bc1bf049a000c3e680b90b4617a432e80490f8e1ef43a58a750b6a16cc421824b07fe11e412381630e26151c21787c90e4e357c2c286f30d6e04dc30484b11691093600187cd0172168c2f487bb009200ac2da85b304a6091e23c84130e0a1c9c2a54233865219cc119834316fe0432119c11d1006136c122827e843f144c10941cd89ee140c1198050837f147c3e241758b6a16cc129824b17bd0556338865681731ed400180b90f621eec1c587b902ea0e5c1cf83990fa21edc2f0832902aa0d9a0bac30507be1ab435487d1131606920aac3290f7602e43d8830500921f1c12e8281021a0d0c12289a90531043608e8111024a043459d40b987161eec02487c70bba1ee405c87b70ba60ca4465827d11a21b040ef89c908e616c447184f1089102e63e680490f8e19841cc831f06a204ac0aa85f50f8202e41a6815d896a27d20aac0490f8e17741cc831f0cc20d3c12e815d023a25b40aa84d50f92144c3d4842906361f420aec66107320c7c1a8812b00921f1c3c6834d096a27d43e0815d07c21ab412c415d83ce0574101841c803f176c0408277003e24a2069c30f085501de10f88a48093093426187b5162622bc3e8807f0f1a2c341c787b902ea034c3db866107320c7c1a7835104ba1d2433d83d30f9a0b6c0e687b1060a357403b824f131e1ab414f81bf009107360ba874905de1f342ee827b056602041228d290f81034e26187b5162622bc3e8807f0f1a05d4194888d014e07343d888d104fa318c0a2874304aa034a0e6c7b5162601fc3c6832902ea130c45787d10bc22c3418281cd0f9a17dc14c825d16ce272c09587c9157e15340d241cd961a093c3e6418b8d0621820bac4c50f761974261874b115e1f440ba818b0d5a0c5412387b1005a18e430781cd072e0e8436886a308d21f242a686090c0e12a41378648839b07341ef4247848e13143dd817507320c8e3dc824d87161ed2123c4c50f76062c35683df098a1eec03f878d05fa09343158246831713143dd84c3115e1f4403f878d0f9a1f144f685670f82145411641758f6e05d40c582479b0a1f020bac7b7098a1eec26188af0fa21ed403f878d0652091c631824d064605d43b8424d848a29c43e64247898a1eec35687b7098622bc3e887b507161ee41ce86730f6218e457f80030be213143dd86ad00fe1e34194874b14f6186c1cb8245049e09341238c9b06d20d9c40187c90256097407a88a9107d062e26287bb098622bc3e8842500fe1e3428a818b086602cc24f859e886719cc1e7898b0d41062e339886d079e303a03ec4250ce601f40c588ff05ee1a841b284318a9a33d2212c6731369062e03e80b2812f0ca402d80971936062c4e5442381ee265a20ec50302c6167c1ff8ce4880b0c5c41443f78b3e166c2b2851a832f065c49d87d103ea233a0cbc003032e235a0f2c12f01ee05820cbc82b01161fc446988c5049e17dc2dd83ff032e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c204bc135041e0c7c1a8408780e21a0432d882f041e0af2031c02500e20d7437f405390de22bc460404b880e103420886b0808716942da403381fe14ba012c025071e069c0128053013a0c82012c02500c619740218ad10ace121c11685950b32024c4348863092200cc190404380c619740218003004a29d40258087003a004c00d8ab1060627b43b340878ace067439089ed11d9012e025801d0026006c1d98ae707f2043a021c02505aa159c243822d0b2a166404983211182227c2488033808623bc019884a80c7000c2f081a5068e159c56882d5003a004c00d83fd07f217fc0b586890bce018a012c0250ad6159c0018ad105aa0074009801b07660ff41fc85150a222ac40d185f5012e1784344816b00c70b245734025834a018c24884a3093a010c01285110a1623b4438832111de1c841558033872e069432686990066000c4f688410f02222442c831f0bde107c04b851f0a6e06241a8834f054a10e409c8269058a102420088a4808719cc0fc40258086018c24e84a30b260694012860f07021a7435186db0c9a23bc00186310c5a021c29b80b587662b42043c1db0166021c17a83950366092429e8c2b10461f5405a8bbb16be227a012c063034a1274028802510de2b44431877b0b46161424a886a804b0694031849d00a20ecc24a80630766128c2c981a50db6000c53984b70c4e18c431686a311de076c05982f5010e0e540d9853d18561f5401280b594ea2102043c3930151018e03182fb0d421a8c326861f010e02d4059859b10da074429b83b2816b166c052806305f61a8435180870c3e183c339864d034a082c43680cf0192010c1d9862500fe14dc39080a905ce1f54012881081530e2c2ec819a810f187c307864d034a0154438886f10d6166c2d185e915a2189429b81d10b0a02cc43180c9110d018e0d28087014e02a42cd81e7043a082c031886915a2038406840638092010c0d2886f0bd2168c32e885f016a0e5c26180ff01ce0f241de816102ce04d4019886b0c1e14242e388630692018c41840e78986069405288f300062b440738509097601441d3853681cf029c02a851b07b21de2054c087015201fc07380308153021c05480e7843a166a054c087014e06941d980a90416034439080e1870629ca068c8f30e42073425b82410729021e04387210a22166c0ea82230362092453983b2812f27b416a4087834a025c03f80310a1621c428a88ed11fe23bc1cb86870b36079c42581130d320b6c0198003095227b4420878110b20c7c39e808707ba0c2416a86d90a3e118204bc8ff11de0e5c42f8763108e20bc18f886f0b36212c326867110d62b445058537006206c428a804900fb151443140338702025c44d807d0065025e261849d070201f4029822d10d6145417c407d8ace0e04656403387021b940d24001887e35e40d080010fce00cc073807d012e03443c780e113dd034608e825680fb00043f3803300fa1f5c07387ed02c6040c3f08109023a136c1ff80d0821300043f3803300fa1f5c07387ed0006058c08187e103421e3c0fa806b0d5201c40e68241090e090c3f44103865209b43bb84d3023a04344d68c311169039e0d0803300021f9c288878f03ea140c3f4865f0a1e1f8403e87d700061fb4073806b0b46161435480710c1e090433982430d39039e288878f03ea025c1f080e195ae0e5c062c74900e1025e354811e80fb00cc00087e700fa140c28887e9143a1e3a03ec0010fce00cc12b811d0f1e0e6418f81a113d6282c03887e9039a05c2019c03300e21ab40d080030fda01f43f0802b02661d2203ec1fd0d5a1d3c21789fd06120c044dc877d16461b0c3eb83970e3219cc350854d192900ce5b981a080030684261843f115e01c400087e900fe1e3c1c587d900660f5c356822a806701fc3c784c3115e01c43f4867100661f5c330831f07321df41a8850b0256038457340338fd20ca40628c9b029a35ac1cb811902122c8c39a8265012e014446140018006000426181ba80031d3c3ee8393009200043f085450fd900061c587d901ce1a14341864107260124261843f115e01c4254865f00fe1e3c3a787dd0fda01f43eb8399010e0d441a78139027e09ac13086e9104a22940468001020610441298032827f10bc09f40e787161f64261843f115e01c4254865f00fe1e3c0cb842f0fda01f43eb831f0c92168c09f407d8cbe0ca4339807d10da087417b80e6832f0e4c0cb804883771f9c1c7838b07261f6c3ec8049115e01c40fe8a250fae19cc2a086ad1646254c2c5411581ea04544fb8541009103160dd87e7115e068419480c50fd2142c48587a2818b06ec3f383450e9e1f740628515032f065c3f040c58952197c26e85170d5a07f42a0842f07ce29141f089f701f6163c16f82e117b2040c23a80c50e0a1adc40483b7082a0c940c541bb8652144c28885070fc21ab43f481bb00e219cc1c9804903fa0f841cb836706d2097409588a90e9106ee0d08b731af106861c98048832f1fb43a787dd0a89064e31285cc82c7064c2fa85e907ae058c3ea419383261f5208fc11f00e1064e2fa87e10bd204fc06b8ae70fae0e4c25b8049071e0e2c3ed87d90efa143c4b08973023a0cfc300878f13d601c209fcae70726012409f84c3071e1f6c457819300e1058e1c980490fb6174c19487e102c6) (ReplayFast.packedGroup 6 0x2e4441140978722012a01bc04b07220124025838f046e005401b4093809200de40b8757104e1c842a2881a802b012c0318015046e14440ce4015802a140c136809e802b018c025838f004a01c432d8031070e0e4402480030a3e00542878429102e1d5c41388131036208c2fa899d1022024c1ff8403081626fc07a80970faa101408b8b5b18b208bc20f8b5b0bea00dc050812f0185025e482806d08460fd2049c5b30b76045c0f8401580c6012c1c78025072212dc001819d12c229f4104849d0d6a1f940938595042208841f580dd01de015c17980151966022e14b8826810f0c9c1928aa50d6d01f6340851f04c61a4c2a68a7303120dec150837d064e16cc16288568097018c0128071009601f404b84b7010e1aa440883a5011600c40f680cf07c1022e043802500e201f40258811074a018c35480970a220abc0ce407d804a01c403e8092810f012c40a407d809620540128071010e144401880630006143c25b804b0cb61aa403e88f5015a0e7c3408ae907be153429b818906fa0dec1668a61104d01f6045806300fa021c06b80a901c2027206bc511096e03c406b856914e50386043802500e21444018806300961aa403e850f0852000c1cb83e107be079c0fa830500920e343ea85dd04fa16c4313817f139102a603184b71376174c03e80870a1e10a4288804b0ca60cc419a839508e2048426c8d5101c202a41ac8193085903862a481b881530d9414180b3041615a409d408b810e009403885110062018c02586a900fa143c00184b70cb6029425180a90b36153457480ad01ae022c04e83311025022e05280a7072e0f541f0838d0115035e2888ab902ae003c29e40ad815a033e0fa8d45009102b6354805e81531aa40f3859101c208641f08395072e0cc404e805f9036017c413409d8ba60da2043c063004a01c4025808702b6025c25b819d135a258453e849d0d6a252c2ca81e7036a15a429983950fca088c05382c7070a0e5c40a86a907c1025e01280710127012c0844087809600940318031012614c40438c5f0205021e03180930a6200c40258025010e12742cf886d0206245c1ca896114fa0f140b48ae308e1021e04380708127012c012807100c6165424e8087833a044a03ec0630aca12ec33c807d0062053428584fa80fb012c012808700fa018c2b284bb0a6e06c42cc408782b6018c2b284bb0a6e024c2cc81d1010d024e012804b00f9021e2cc8093044501f6281813880970094038806300fa012c2b284bb0a6e0e4c0248097027a140c284805301ae22bc07f8086812f056c02481d10152088c02980d7012622bc07f8509010f3204431404b80fa056c031839300920094038865b0a3e021c02980d7115e01bc4358681013a153436d81e7009602b404b83bc809712a43b180ff000217042fb84cb14c2062c0f2804a815b018c03e815b013a153404386db01c2009403880d7115e21ac1c9804901fe014c06789e110c6127405640e18a9203c425f8536813b01f40ad808700c6009403880d7115e01bc435809d105e038436d84a90d021d8c1c9804901fe014c067865b0a3e32042718863025604bc24e80ad000217042fb89e3081a10441fa8a610c9102b6194860311a2188c17880ac81c30094031807100fa021c02980d7115e01bc435853101c215a41c580cf021e179c2f485f509fa218c4e4849d0c65043e012806300e201f4043805301ae22bc037886b0a6203842b48393009203fc4f0899906c2218a070c0010b8217dc04e80d9933220ba043c07d02b6018c1c980490716000c067802500e212dc2ec80d9093a1ad428781e70b2a25844b98569067e0d0411180a712ea0004070806f0ef2238c4dd808681c31aa450240d980e2036443789eb10b1036603880e10d5207d41f3830500020f8456b80d9072e0e24426832900d6232a070c15b096e01bc43588630bea02744178999065209142e08803024a0aa4238407d80c60094018807d096e144414e820116d901f60188063072601241c580cf004a01c402980af01ae217c3b180e10232043c122862b00f904662b284bb0a160d2c29b859903a2066a087c0e1019e34a4431810f00aa177424e810f010218cc2eb82b881c3000c06780010b8234a4431849d0a2a167c4368a750b9e2122068c2c3058a2292067c02500e2018c067811f000618c42cf859b0ad2250c00080d1023200c2068c063023e033c318859b0ad2250c000859f0c5e18a41c980490716000c17e802500e2034435a84ed195203843bc85c113d216c2068c15b0b3615942a6865b00a6035c0af83f70bee29d445780ff047a10bc068885f0ec621ac3408411095220cc4414139902a01c4099c8af0e41047e08f802500e20bf440a86a901ce07d40248d8107bd047e06780630062047c25b85110d6a2db208fc0250207044c03840cf819e244c012807100c6040c1c9811f0062088c0e881d303ae14dc53986550c9a12ec06b88af00de21ac04e8369105d047e03181030c5e18c43148003004a01c40ad886d06220bb4000811f0b2a15342b28133023a2582099c65b015e035c435813317a22aba099c86b095210a443188510b61047e0ad81198a22145402980af01ae23944314113815e2052084c8ad1029040e012807103ce0bf440a80e78d520f9a056c0ad04450386354892281a317044f1409d841e)) (q (ReplayFast.packedGroup 6 0x145c4118811170a1e4c0c08bf70251007600d810f0226055c1c7813f062604f4059819f0232047c0388633019a2ee42988127085216c40d1828512ca0aec1228045008226fc390881b104e0b645c0401b832e0e1c1c78031004600742e785d300260d5c00d80d2803b005455a8bb90026006c00e80050bbe1d32011c031071e0e1c0cb80230626067c05980350b9e005414a84270b620974409846f102100d6141861d07760b2a011c38f06ee005401181e103b200d4539864d09760a540a4809e804702941c78015004612dc25d803f122a0a52041c441088a26b2011c197152a008c01f838f033900fe018838f032e173c00a803f0105008e2b9802281070a542e9842b0ca60da201fc38f014a0ddc0cb8015084e0a542e9809f071e032c41140318c4e00c201ac1e1030500c61c78377032e173c00a8629006200fc04c80c90a0a037401a8083034e174c3b283fb09b21e0c4a580f10cae02ac1b540838a0a13443768457003603b404180a502d100d620b801308ae00d44df40dd832e00c400a8377071e18a404c80c900060e1c1ab81010ba2110c25b89bf0cae03bc37680110676064c40940c989a625844d684b7082e1bb407680eb02ba05a454a81d707d9026601886290bca0ddc0cb857f0a26083404a84d310f212dc0598a9507d900fe018838f06ee0e1c0cb85cf007e02642898bd28133065c0f580150192141404c40c9832e07ac1c781a6807f07ac1ab81010bae174425b875f196a195c07786ed00220cea018c38f032e005401f81eb0062065c01f81eb0c5217941c783870b9e005455783d9019230240408cfd12c9032628c81530bbe2ee201fc38f0c5217943078377070e065c2e78015150e06ac05281b1155e00fc28c84bb0d4e057c06484570836003c09085370a9a204c34080dc807f02941068cc9007e03520d8c015032e0ddc1c785e50c52109c080809f041a0fb41cb838f070e005440983e91045027e04f8294835702cc0d884270202175c14a82ad013f072c04f88210a8206aa0d8caaf02a6083428689b10529054e05985190bbe12ec2b9815318a1032e2e9866f0e420e3c1c381970b9e005432986a710261a0406541ab93ee208a0d3c2950029054e0a98022834716bc11f419783460e3c0cb8a868123150c048840308f9069632d86a701ba31f46228a8283471c844b38377002a150454c838f0eae1514413419f8b9e1d6a0cec38710260ddc4138015000612dc35381ed1022065c0f581930faa18ec4d6824f1155065e1c38813096e005435381ed1022000c1bb88e90cb6209c28f88170eae206c16c807d072e0ebc0cb87d5049e2d2c54785bb080620920cbc31709f9064e00a86a711d2209c40b875703d6144c28287d50c761e4c411824f16962a3c1f481f704720ebc46e40f181e229cc0f08168813b12dc40d8827032e0b645b688110662005401581930b42027428e803b120a1f5204ec5030a0e1e4c10188f1072e0274095816101ea066e5cb84d8832f0e9400a88390321064e2e98c92831f044c50f4093896a140c0848093001221ea0b5c50d00a9026625a815d01321d440f0896102d5062e4a1830c8313045c059417f833e0e520b8c19f045104a60cf8128812b067c04a4121833e066a024c121009105be34383d482d71a1c2bc41698d0e15ea038c69d00e1058e350807082af1a7c03841558d4601c20a6c3cb00e1051e1e68070827f0f0c038413d878201c209dc3cf00e104e61e88070824f15c403841258aea01c208fc3b900e104661df8070822f187c0384113842a01c2087c5e100e104263388070820f19cc03840098a0a247a003c0070011040e2fd82dc81c3168c42140dd8cb61a3a06bc0a502dd011e2a08046819f1a0c62540c787de22c2061c5a9028d01d60e98074816f0c6405b40af8bba09ea056c1250abd02a619488ca81431adc384408f835606bc047818e808f03fc0fb81ae805f000c35687210142204c1ce810700fe1e4c3ab8817005e14e429f882701520814056803b1666204445d831f0732011c384835103161b9c14740ad904e1d5c40b87d50c762bfc5a58824805f204c41386ad073a01fc3c98757102e02a40fe8205005e00ec3ea863b060a093c53d8aff169611ec1cb882505a61d24255868506e619740ee402f8eae1ab4599881111760c7c1cc8301005d02a603f87930d5a2894502881100761f52050c7210eae205c356807f071a01242a081fd125a163c2a680af104e01c400189fb164615141848301072e073c36987170d421b7424c864f081a29142638823094e055204dc6ad0029025e28284b50b9e026421385fd0a9a04ac2c681650922291a049c56b00e1018e00a83050546216435689fb0321013e35f88250d6e0b14193837e807f00fc22b404b8bca0bd42d8403786b61262018c811000a0a32012c1450e81005600a802500960e3c04b8092804b018c24e80250aca2602012c04f0062127401b804b071e009418b860303d6031c04d86228063012c1c780151042012c24e838f002a00dc01880970092027c0508811026a05840f3830b0b3502861b6804a813f03fc410404f806e0054025838f0006013c05086da809f009403880370062012c001838f002a208421780970092196c2a68827013e013c1f8863b01fe2f9441187d5011610442548a851105028604580dc813f) (ReplayFast.packedGroup 6 0x914538810f022609f401a80c5015e010a01ac113018a02bc05b803480bf077c0ea817c808b11740b58456805f005401784c30d5a0094008800303fa01143c98757102e24840bf830106120dc40318397018a00ac2d185e900be0edc0e081cf01ee11dc0ba405f860210dc0484045802a1ab400881fd008a29fc0624045805a053c3308757002a00bc26186ad004a004400181fd0056168c2f4805f07c20f9c040860307420e8c17e83090e121b0c382873f14e2091412982b50b66097420985c708c61862008c35f034200540088025000600b414586ad03221e4c3ab88171026080c58083e707c20c041848709072e011406285e901c201ac538824b0f86071435b40118342004440a40ab818a04e43f7401384ea0ccc61e89788023068400a802f017200b40c880b107fe02ec20c800f0022004c25b814f004a0d1419d80ab05b216ca05dc0b90a2625843c140b588a60b0201cc8350072137402d40b1937e1f7c3b584d880a30054028877f0212049c11d8a72805b00b400087d4806f07f435689fd06020c242a28b5700c61034496858f039e00da021cce100e100b600a8025005a000c02182030d5a2812021c043102a1c8412785f715a229d453084b7021e044c0628071072e049c4358a0b01b1010e42f8763049e17dc0ad8815162203fc567854113c621ac206810900de010c058811300e2049c05a40b183ee0afc04740a38bee093c07f89e3081a15044ed81f703e62b84021845e805b005401680031a4a06840168003060a00544fe80250006093c01680150bee00bc3c98a870172352203bcad101462472016c799102a00b4390811d0b8200942fb8d4915a100b601280150f320d7c3fc85c1102a22dc016882f020e130c40a85f714ea044c03889050b7626642d084070a6213041608862805b15042fb885f0ec6151426680fb0bee29d42dd840d0bee2d2c431885f0ec6241454285a100ee21ac01682c080db01b405d819880fb17dc036807d02c902ae2d085a3021e195a052c367186e0d9201cc42902f600e204dc1130bba18ca044c13914b50106083804080a702b4401810716fe04443b6404184f2029201cc27d031d00d60a380b2804b209c012838f10dd00b6307802d0225009e330813506a50096013809b03420094420839900c500961eb803506aa026c00180251192016c64d87ed072e29ea012c3d7006a014c08383290e42026c00180250fda29ec1cb83690862058a012c3d7006a0d5402981070652026c0d08c6300c60e5c1b489d1004900d601a88c900721eac0208841143a009a020c035011200e43d58041007603040838b7f021a25cc26c80150a3a113419e86c0806b00ec01a812705a900d601d8109034200e43d581f5013600d2044c1a100721eac0fa809b000628143f640398076026c00181a107ae047404487ed060a00e40838803116e02ac26d89450a4e0e5c1ef40ab93fa1442044c11d034225b426c84d50a261444044884107161df442c40a582760d9a04fc55901c502763538b8281330464083815681271a9c0fb892481230c24538824b04a620740a8816480fb01b40968131026a0a6c0818c270d71012624980908083056c024832d065e0e6c1eb807f0e4204343ef84170caa29f41958041034201f432a80150a3a02d40938a95024229ca03ec64f02c602d400a81270a390126001807d10260f5c03f87210c9e005410186ad07c20e5c022839f10220cd41998157060605fc08980490fbe105c02f407d80060cc44088093066e193c00a82030d5a01f41cb83a50322055c50289fb022e044c3ea82fd05121894615409386720cdc3b4407d80fa0ce43b4831d1416208c03f872107c2080c0fa8049020901f603f8721068a0c7419683371666204c505882300fa080c47e407d863a0d4409580930a061aa434082910d2501161cc88128077010432d81330d520f5c01d82d9104e1d5c40d80030dfe0274409839f00f900ee00a813300821aa401d81230406209c0228813073e0f82022c42f008a080c2828977171a03d41ff81610256120c0ae40458eae080c35488230aaa163423b8003008a064201dc13300821aa41eb8513013207f404f8823000a204401d80a4813f04cc1eb8513013207f435484dd013e016c052c1370fa9027e0998811074a0f5c2898839013302e44b086fe811302b420c404183420104354806396460052020c041071606841cf86a90fb2000c50281fd002901061cf83a5008202c41cf839700060ca4465838b109a21640158014808304cc020801500c6022410f8123071606841018839073e216407382fd0c0600fc08685a68113010400a80890265018e00a813300c602261eb80890526144c08e896d09a9022645388f080c7005419488cb072e20e40d040458d5227ec591876f06020ea401b40418082048c35480030342248c00040418266144c08e8961095d00fe12a8a8880732104031886e806b29fc0b14031827e04f405940238bba09f4159401d820e04640b1401b871e2a1c00e85dd0036043c089815707d60e3c1bb813f062604f4059819f00e2153408c8397002a14cc29881270852008c0078019012a106414285cd0ca618b406a80890062208c40888df025603cc07a85bf104100c608589be804700540ac802316da14743168031137e00e40be4031823605e404a821a8047))) (q (q (ReplayFast.packedGroup 6 0x120c1ff8411008a034424882a7013a0de200dc081003e143401b8427015e2f6c06b81708017001c26181330ec6217c2a0802501ea35344f288630c06020401e882f000a0eb4435803703ce002c0d7401994e2009200bc1a10013002400a401393a6012400c80070d02009438886bd010e1924171871b01be20940c682ce801f001c012854116a2094407d88a4801b182c1724009800e00ec40a801b001e00343c980131022022c01280070076205400d865b0d4e07dc29d85a3102e1d5c1c388130d0200242a2804913a6005c00cc611019d005e2d187110d7a021c32486d701be03940b04009800e00ec40a831710360024301824505760acc62a819500b201e413a891502ce1da41f680f5066a01d2009c00d0f260094003803b102a006c40b8757001e001400987d5049e17cc0de4013804a001c01d881500360a2c5388007000a009401d88150036196c353800f001a1e4c0fb853b0b46205c3ab824b04a6004c1c388130d02017418f812d0391004e0fb854101fe0ed2004c025000e00ec0048814801b0094003803b102a006c0098811001a0a5a009c15b004a001c01d8815003617a400280130faa093c1338a9f138616e43f5829b08420c1c0148c708027001c012803b102a006c2f4865b0d4e205c3ab800f08da1a041d6831f054e0b8c23785970cce08d41bd82630c1609742e1818d0ebe206c42b8bf0802314fc2c0400f800e00ec1bb8814801329c400d40078006002400d8006801300241c7800680132524003802500121f5418b865d0bd2003c0838119013200741f6860f03ae06dc0528127150d003e003800f070e204a007c007004a005400483770eae205c3c9865d0bd2168c2d98a710496094c40883ab001e20841ff8011150e12dc0284011950e02c44d680f50a0a2df4411400f83ee150402380ff081a00cc0478a13011a030c0274009800e0e3c0128a75000e00942f480090b4600541bb881b0faa1d5c40b800d062e20442a28821002e208c20f890f0022004c326800f12221bf4059811702aa121420c802102da0974113400f800e00340074011800e0c5c004811b012a106400c83ed002205dc4e64019862e0034018813d00f6086c31682e6802f002410b4013800e0c5c0068011001f04fc018813d07d601ec3fe800f0032096c14482b08023244437e818902ad00260128a75001200040458009804a001c18b8142800f00540158007005a20540048113021e031403881e31286026c25280cd014e1b041c583d2801300ac01280030022001c4318009002a00b43cc8c4f0e4207dc009851d04bd004e40a8799096a04241c585a30bea29c42d9824507fe004c41783290112200c4ac8111131204845c6844f15a1004e2fa85a314e2092c25a806f154a197442f831f002603d40b3816100d220741748830801300b400a802b000e0024062810f022601c40f189430136129403d801711e60e2c1f94009805a00ac0038863004a00243908815023a25b42fa80138b46066a004c02b000e218c42f8763002215140124007805600b40098799000e044c08780c5016e01c41cb81e3016604ec0a682f5105e211c2f1831f141621aa003c02b0026205401680070e4200240838329005e01dc0294009805600940018011085e004c3cc8015102a00b4003872100de17a42d181f7051620bc18f802710d6042425a850505d60974004870f12ed00260848603056e0acc02c894302ca04940958008804f197401285e907560c7c2d181f710be1d8c09a823116fa009c0f2816505d203f413487c30d5e023405e87010072150c2098482807307dc0d6837505ad001e016802b004a000c008842f00261e6400a88150516150407f8007005e27dc435402f805a0ca40838603005602244a18195007e308402b8642800f1e6407f85410cba17a40fb885f0ec62b3c4ad882f081a10440b381e901f613245708647005e1acc139824b04d2001a017c6c70e5601cc2b180bf0b11004e0168603005602040178013021e044c01c80af11b235341c580c500be0f4a009c02b005a00bc04080350082041c009805a8083004400a802d005600bc01a8721004a010443580810c0629c4122862b056e0c44144832d022a0d0a020c0810c06042401b804103aa075c0b14041928605c405382e6806f02042868187030a35340a58978806b0474289836280270ca400984dd18c6010402a893507b205141128902805f2054015c02f006a00540128011000600ac00a86ad002203141cb8062805700ac1f184c3008500be01a8015004a00bc008800303fa00dc0164039821e0ca436088cb008204e41384037806e043c08980c500e20e2c0f189430136129403d80ab11e500de356802b140e317401c4035802a00940178011000600b421786ad03fa00d401b87210086180c0878113018a01c405b81e3016602d40c5804b010615da021c6ad03fa168c2f4865d14e20f9c1f0825305a20c0418480430a86307c2d9841307fe1c0405886d301ea071c0d440438cba17a42d186ad03fa0f84538824b04a60b440d681af183e2a9c0e380db014100de0fe807f0a821e6c3a388fd072e03142f48036806b180c04080350e420474032851312c22f6c4a18a1502e100d62a080810c0600d44a18043021e044c06281e300e1010e2f48b5707fe163c2488044806b020430182b90c56) (ReplayFast.packedGroup 4 0x6544e881df13110036003803b10be00043908017001607dc00486a70cb60094002886b001e025c4318049001a01ba007c0070d4e07dc29d8005004a168c3b1885f000e196c0378681063e0eb402e82a70c92098c09682c50e361b5c2418711081e1aea005c009071e002c0048001000e00ec00b80250e421d8c14985c10fb604742fb8019001e20bc19485d3091a01bc43586810aaa0fa41cb83b1075e0da41b3812b02920a0c5a58665016606940f7400f800e00144ca886a801700241c780070076002414580010e42005c353865b004a217c149806f006a218c024800b001a20bc10985d30d8205cc1f2400d8b2e0c7c15386670aa20b8c53b400b804a001c35380490ec6217c2d1804d001620bc4e9837880170c7c1d682a7001a199a000c001071e0022000c007098604cc42f80170d4e0094000800b01461f6a005c007002e000414580ff03ee150435381408003001c1498007098604cc012865b0d4e005c42f87630a8a218c2a0800900de1a0400580010b8217dc5a8801101f613345a580f907ea034404f86b1001e0a9c2aa84a7057e20bc3ac886a8017001c2618133004a217c3b1854510c60a2c00586030102007400d886b000a20bc2e986c0803b001c34084c30266009432d885f0ec6151443185410b4617a45a88011168e)) (q (ReplayFast.packedGroup 3 0x20bc1948a750ba6003c4318489009201b417f8b43072e2a4c31a400f800e1a9c0fb80250a7617dc03087630e4210bc04b886b012607942a180c701f1001600380250ec6217c0fb86a7000a01f443581bd012e218a006c009071e002c0ad80090002001c01d80170e4200344178329015a03041c5806f001e174c054827d0d8230f44a189c902de008c50f80a70e1e32d4042400f8ec6217c0fb80070d4e196c01285a315de14ec007801310c5003e00380250d4e17a42d187630e4207dc217800f10d6155423b817501ee0c9c0c6812f01d1003e06083290cf21414007834309ae09141ff89b6801f02b408883410eda) (ReplayFast.packedGroup 1 0xc00a8009071e003400b800b03ee001c01d80010d4e0094004872110be1d8c2e087db0bee019c5a5853b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  intro h26 h28 h44 h58 h60 h92 h94 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u126 (R u118 (R u94 Z3193 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3199 94) 118) 126)
  have u110 := (R u126 (R u118 (R u94 Z3204 94) 118) 126)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,Z776,Z1723,Z2683⟩,⟨⟨Z187,Z4087,Z187,Z187⟩,Z958,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57)⟩,⟨Z455,Z1184,Z2222,Z3632⟩,⟨(R Z595 u92 92),(R Z1473 u157 157),Z2437,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z4025 u26 26),Z35,Z35⟩,Z804,Z1787,Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4109,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z997,(R u120 Z2056 120),(R (R Z3260 u125 125) u128 128)⟩,⟨Z484,(R u57 Z1250 57),(R u37 Z2278 37),Z3706⟩,⟨Z653,Z1558,Z2488,Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),Z1845,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z342 7),(R Z4134 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1027,Z2112,Z3327⟩,⟨Z519,(R u94 Z1331 94),Z2342,Z3854⟩,⟨(R u7 Z713 7),Z1588,Z2607,Z3968⟩⟩,⟨⟨⟨Z155,Z4066,Z155,Z155⟩,Z921,(R u37 Z1874 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u1 Z398 1),(R u7 Z1139 7),(R (R Z2191 u44 44) u171 171),Z3415⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1385,Z2406,Z3908⟩,⟨(R u71 Z749 71),(R (R (R Z1629 u28 28) u30 30) u160 160),Z2644,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,Z785,Z1727,(R u37 Z2714 37)⟩,⟨⟨Z191,(R Z4091 u114 114),Z191,Z191⟩,Z969,(R u101 (R u71 Z1988 71) 101),Z3225⟩,⟨Z469,Z1196,Z2254,Z3645⟩,⟨Z599,(R u94 Z1532 94),(R (R Z2457 u44 44) u176 176),Z3937⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4029 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,Z1813,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1006,(R u57 Z2067 57),(R u60 Z3271 60)⟩,⟨Z491,(R u121 Z1265 121),(R u37 Z2287 37),Z3746⟩,⟨(R (R Z673 u30 30) u142 142),Z1563,(R u57 Z2499 57),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z868,Z1853,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z365 71),(R Z4141 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3353⟩,⟨Z525,Z1355,(R Z2353 u62 62),Z3896⟩,⟨(R u7 Z720 7),Z1592,(R Z2618 u179 179),Z3972⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,Z932,(R u37 Z1882 37),(R u57 Z3013 57)⟩,⟨(R Z410 u137 137),(R u7 Z1149 7),(R Z2196 u171 171),Z3427⟩,⟨Z573,(R Z1390 u92 92),Z2412,Z3914⟩,⟨Z759,(R u94 Z1634 94),(R u60 Z2649 60),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4017 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,Z1732,Z2817⟩,⟨⟨Z267,Z4101,Z267,Z267⟩,Z976,Z2011,(R Z3233 u191 191)⟩,⟨Z476,(R u120 Z1215 120),Z2262,Z3665⟩,⟨(R Z621 u5 5),(R u126 (R u94 Z1542 94) 126),Z2468,(R Z3941 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1819,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨(R u71 Z332 71),(R Z4120 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1017 u92 92),(R u57 Z2080 57),Z3318⟩,⟨Z499,(R u121 Z1274 121),(R u101 Z2313 101),Z3756⟩,⟨(R u94 Z681 94),Z1569,(R (R Z2537 u114 114) u117 117),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z880,Z1864,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1088,Z2158,Z3380⟩,⟨Z535,(R (R Z1364 u28 28) u155 155),Z2385,Z3900⟩,⟨(R u71 Z733 71),Z1598,Z2632,Z3979⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,Z943,(R u101 Z1898 101),(R u121 Z3037 121)⟩,⟨(R u65 Z424 65),(R u71 Z1165 71),Z2205,Z3500⟩,⟨Z579,Z1447,Z2420,Z3919⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4021 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z799,(R (R Z1761 u102 102) u114 114),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z306 7),Z4105,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z992 u28 28) u148 148),(R Z2034 u56 56),Z3255⟩,⟨Z480,(R u120 Z1227 120),(R Z2272 u124 124),Z3696⟩,⟨Z637,Z1554,(R (R Z2484 u110 110) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),(R (R Z1839 u44 44) u164 164),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z338 7),Z4130,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1021 u92 92),(R u121 Z2100 121),Z3322⟩,⟨Z509,(R u121 Z1280 121),Z2330,Z3821⟩,⟨(R Z700 u110 110),Z1583,(R (R (R Z2566 u54 54) u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨Z141,(R Z4059 u114 114),Z141,Z141⟩,(R (R Z913 u86 86) u114 114),Z1868,Z2999⟩,⟨⟨(R u1 Z389 1),Z4161,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z2168 u110 110) u122 122),Z3386⟩,⟨Z545,Z1378,Z2392,(R Z3904 u26 26)⟩,⟨(R u71 Z742 71),Z1614,Z2640,Z3983⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,Z948,(R u37 Z1910 37),(R u121 Z3041 121)⟩,⟨Z444,(R u71 Z1175 71),Z2218,Z3548⟩,⟨Z587,(R (R Z1469 u30 30) u157 157),Z2432,Z3923⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z2663,(R Z4002 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4007 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,Z777,Z1724,(R u120 Z2692 120)⟩,⟨⟨Z188,Z4088,Z188,Z188⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨Z458,Z1187,Z2250,Z3633⟩,⟨(R Z596 u92 92),(R u94 Z1476 94),Z2439,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z805,Z1788,(R Z2858 u117 117)⟩,⟨⟨(R u71 Z319 71),Z4113,(R u71 Z319 71),(R u71 Z319 71)⟩,Z999,(R u120 Z2057 120),(R (R Z3261 u125 125) u128 128)⟩,⟨Z485,(R u57 Z1251 57),(R u37 Z2281 37),Z3742⟩,⟨Z663,Z1559,(R u57 Z2490 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z859,Z1846,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1028,Z2117,Z3328⟩,⟨Z520,(R (R Z1338 u92 92) u122 122),Z2344,Z3866⟩,⟨(R u7 Z714 7),Z1589,Z2613,Z3969⟩⟩,⟨⟨⟨Z156,Z4067,Z156,Z156⟩,Z922,(R u37 Z1876 37),(R u57 Z3010 57)⟩,⟨(R u1 Z401 1),(R u7 Z1145 7),(R (R Z2193 u44 44) u171 171),Z3417⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1387,Z2408,Z3909⟩,⟨(R u71 Z751 71),(R (R Z1630 u30 30) u160 160),Z2645,Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4011 u86 86) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1728,(R u37 Z2716 37)⟩,⟨⟨Z192,(R Z4092 u114 114),Z192,Z192⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z3226⟩,⟨Z470,Z1199,Z2256,Z3651⟩,⟨Z602,(R u126 (R u94 Z1533 94) 126),(R (R Z2458 u44 44) u176 176),Z3938⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4033 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,Z810,Z1814,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1008,(R u57 Z2070 57),Z3274⟩,⟨Z493,(R u121 Z1268 121),(R u37 Z2290 37),Z3752⟩,⟨(R (R Z675 u30 30) u142 142),Z1565,(R u57 Z2503 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z871,Z1855,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3359⟩,⟨Z526,Z1358,(R Z2354 u62 62),Z3897⟩,⟨(R u7 Z722 7),Z1594,(R Z2619 u179 179),Z3973⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,Z935,(R u37 Z1885 37),(R u57 Z3014 57)⟩,⟨(R u65 Z415 65),(R u71 Z1158 71),Z2197,Z3443⟩,⟨Z574,(R Z1391 u92 92),Z2414,Z3915⟩,⟨Z761,(R u94 Z1635 94),Z2650,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,Z1734,Z2819⟩,⟨⟨(R Z269 u5 5),Z4102,(R Z269 u5 5),(R Z269 u5 5)⟩,Z977,Z2022,(R Z3234 u191 191)⟩,⟨Z477,(R u120 Z1217 120),Z2264,Z3666⟩,⟨(R Z625 u5 5),(R u126 (R u94 Z1545 94) 126),Z2479,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4037,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u1 Z825 1),Z1822,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4121 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1018 u92 92),Z2086,Z3319⟩,⟨Z500,(R u121 Z1276 121),(R u101 Z2317 101),Z3757⟩,⟨(R u94 Z684 94),Z1571,(R (R (R Z2562 u54 54) u58 58) u178 178),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z883,Z1865,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z2164 u110 110) u122 122),Z3382⟩,⟨Z538,(R (R Z1365 u28 28) u155 155),Z2386,(R Z3901 u86 86)⟩,⟨(R u71 Z736 71),Z1600,Z2633,(R Z3980 u86 86)⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,Z944,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z3038 121)⟩,⟨Z436,(R u71 Z1169 71),Z2213,Z3501⟩,⟨Z581,Z1458,Z2421,Z3920⟩,⟨Z769,(R u37 (R u1 Z1677 1) 37),Z2657,(R (R Z3999 u26 26) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z801,(R (R Z1763 u102 102) u114 114),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z314 7),Z4106,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z994 u28 28) u148 148),(R Z2035 u56 56),Z3257⟩,⟨Z481,(R u120 Z1228 120),(R Z2273 u124 124),Z3701⟩,⟨(R Z646 u69 69),Z1555,(R (R Z2485 u110 110) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z845 65),(R (R Z1842 u44 44) u164 164),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1022 u92 92),(R u121 Z2102 121),Z3323⟩,⟨Z512,Z1282,Z2333,Z3823⟩,⟨Z705,Z1584,(R (R (R Z2567 u54 54) u58 58) u178 178),Z3965⟩⟩,⟨⟨⟨Z152,Z4060,Z152,Z152⟩,(R (R Z915 u86 86) u114 114),Z1869,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z392 1),Z1129,(R (R Z2169 u110 110) u122 122),Z3388⟩,⟨Z546,Z1379,Z2394,Z3905⟩,⟨(R u71 Z745 71),Z1615,Z2641,Z3984⟩⟩,⟨⟨⟨Z184,Z4084,Z184,Z184⟩,Z950,(R u37 Z1912 37),(R Z3050 u124 124)⟩,⟨Z447,Z1177,Z2219,Z3550⟩,⟨Z590,(R (R Z1470 u30 30) u157 157),Z2433,Z3924⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60),(R Z4003 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4008 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,Z778,Z1725,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z189,Z4089,Z189,Z189⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57)⟩,⟨(R Z461 u26 26),Z1193,Z2251,Z3635⟩,⟨(R Z597 u92 92),(R Z1499 u125 125),Z2444,Z3929⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4027 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1791,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1000,(R Z2059 u102 102),(R Z3263 u125 125)⟩,⟨Z486,(R u57 Z1253 57),(R u37 Z2284 37),Z3743⟩,⟨Z665,Z1560,(R u57 Z2493 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,Z1849,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1032,Z2126,Z3351⟩,⟨Z522,Z1341,Z2347,Z3868⟩,⟨(R u7 Z716 7),Z1590,(R Z2615 u179 179),Z3970⟩⟩,⟨⟨⟨Z157,Z4068,Z157,Z157⟩,Z924,(R u37 Z1879 37),(R u57 Z3011 57)⟩,⟨(R u1 Z402 1),(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),Z3424⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1388 u92 92),Z2409,Z3910⟩,⟨Z754,(R (R Z1631 u28 28) u160 160),Z2646,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1729,(R (R Z2722 u54 54) u181 181)⟩,⟨⟨Z261,Z4093,Z261,Z261⟩,Z971,(R u101 (R u71 Z1999 71) 101),Z3231⟩,⟨Z472,(R Z1205 u56 56),Z2258,Z3661⟩,⟨Z605,(R u126 (R u94 Z1536 94) 126),(R (R Z2460 u44 44) u176 176),Z3939⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,Z811,Z1817,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1009,(R u57 Z2074 57),(R u60 Z3283 60)⟩,⟨Z496,(R u121 Z1270 121),(R u37 Z2294 37),Z3753⟩,⟨(R (R Z676 u30 30) u142 142),Z1566,Z2511,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4053,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z876,Z1859,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1077,(R (R Z2142 u58 58) u170 170),Z3372⟩,⟨Z529,(R (R Z1362 u28 28) u155 155),Z2382,Z3898⟩,⟨(R u7 Z723 7),Z1595,Z2624,(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,Z938,(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57)⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),Z2201,Z3469⟩,⟨Z576,(R Z1392 u92 92),Z2415,Z3916⟩,⟨Z762,(R (R Z1657 u92 92) u128 128),Z2651,(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,Z1735,Z2824⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z4103,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z982,Z2026,(R Z3235 u191 191)⟩,⟨Z478,Z1225,Z2267,Z3670⟩,⟨Z626,(R u94 (R Z1547 u86 86) 94),(R (R Z2482 u110 110) u128 128),Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z827 1),Z1831,(R u57 Z2919 57)⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,Z1019,(R u121 Z2093 121),Z3320⟩,⟨Z503,(R u121 Z1277 121),(R u101 Z2320 101),Z3767⟩,⟨(R u94 Z690 94),Z1572,(R (R (R Z2563 u54 54) u58 58) u178 178),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z892,Z1866,(R u121 Z2944 121)⟩,⟨⟨Z386,(R Z4153 u114 114),Z386,Z386⟩,(R (R Z1099 u54 54) u150 150),(R (R Z2166 u110 110) u122 122),Z3384⟩,⟨Z540,(R (R Z1366 u28 28) u155 155),Z2388,(R Z3902 u86 86)⟩,⟨(R u71 Z739 71),Z1603,Z2637,(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z181,Z4079,Z181,Z181⟩,Z945,(R u37 Z1906 37),(R u121 Z3039 121)⟩,⟨Z440,(R u71 Z1172 71),Z2216,Z3505⟩,⟨Z583,Z1461,Z2427,Z3921⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),(R Z4000 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4023 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z802,Z1765,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z995 u28 28) u148 148),(R u120 Z2054 120),(R (R Z3258 u125 125) u128 128)⟩,⟨Z482,Z1235,(R Z2274 u124 124),Z3703⟩,⟨(R Z649 u69 69),Z1556,(R Z2486 u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z847 65),(R (R Z1843 u44 44) u164 164),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,(R u121 Z2106 121),Z3324⟩,⟨Z514,(R u94 Z1319 94),Z2336,Z3824⟩,⟨(R u7 Z707 7),Z1585,Z2594,Z3966⟩⟩,⟨⟨⟨Z153,Z4064,Z153,Z153⟩,Z917,Z1870,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z395 1),(R u7 Z1135 7),Z2170,Z3390⟩,⟨Z551,Z1381,Z2401,Z3906⟩,⟨(R u71 Z746 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2642,Z3985⟩⟩,⟨⟨⟨Z185,Z4085,Z185,Z185⟩,Z952,(R (R Z1931 u54 54) u166 166),(R u57 Z3116 57)⟩,⟨Z451,Z1182,Z2220,Z3610⟩,⟨(R Z593 u92 92),(R (R Z1471 u30 30) u157 157),Z2434,Z3925⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),(R u120 Z2679 120),(R Z4004 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4009 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,Z780,Z1726,(R u37 Z2712 37)⟩,⟨⟨Z190,Z4090,Z190,Z190⟩,Z966,(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨Z467,Z1194,Z2253,Z3644⟩,⟨(R Z598 u92 92),(R u126 (R u94 Z1530 94) 126),(R (R Z2456 u44 44) u176 176),Z3930⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4028 u26 26) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,Z1799,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1002,Z2064,(R u60 Z3270 60)⟩,⟨Z487,(R u57 Z1254 57),(R u37 Z2285 37),Z3745⟩,⟨Z667,Z1562,(R u57 Z2497 57),Z3952⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z865,Z1851,(R u57 Z2928 57)⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3352⟩,⟨Z523,Z1353,Z2351,Z3895⟩,⟨(R u7 Z719 7),Z1591,(R Z2616 u179 179),Z3971⟩⟩,⟨⟨⟨Z158,Z4069,Z158,Z158⟩,Z926,(R u37 Z1880 37),(R u57 Z3012 57)⟩,⟨(R u1 Z405 1),(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),Z3425⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1389 u92 92),Z2411,Z3912⟩,⟨Z758,(R (R (R Z1632 u28 28) u30 30) u160 160),Z2647,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,Z1731,Z2806⟩,⟨⟨Z264,Z4094,Z264,Z264⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R Z3232 u191 191)⟩,⟨Z473,Z1213,Z2260,Z3663⟩,⟨Z609,(R u126 (R u94 Z1539 94) 126),(R (R Z2461 u44 44) u176 176),Z3940⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z814 1),Z1818,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1012,(R u57 Z2076 57),Z3317⟩,⟨Z497,(R u121 Z1271 121),(R Z2299 u173 173),Z3754⟩,⟨(R (R Z678 u30 30) u142 142),Z1568,(R u121 Z2529 121),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z877,Z1860,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z368 71),(R Z4147 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1079,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3373⟩,⟨Z531,(R (R Z1363 u28 28) u155 155),Z2383,Z3899⟩,⟨(R u7 Z725 7),Z1597,Z2630,Z3975⟩⟩,⟨⟨⟨Z162,(R Z4073 u114 114),Z162,Z162⟩,Z940,(R u101 Z1895 101),(R u121 Z3036 121)⟩,⟨(R u65 Z421 65),(R u71 Z1163 71),Z2203,Z3472⟩,⟨Z577,Z1393,Z2418,Z3918⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1753,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z991 u28 28) u148 148),Z2029,(R Z3236 u191 191)⟩,⟨Z479,(R u120 Z1226 120),(R Z2270 u124 124),Z3689⟩,⟨Z629,Z1553,(R Z2483 u110 110),Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z833 u145 145),Z1837,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z336 7),Z4123,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1020 u92 92),(R u121 Z2096 121),Z3321⟩,⟨Z505,(R u121 Z1279 121),(R (R Z2325 u110 110) u125 125),Z3820⟩,⟨(R u94 Z695 94),Z1579,(R (R Z2565 u58 58) u178 178),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z904,Z1867,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z387,(R Z4157 u114 114),Z387,Z387⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z2167 u122 122),Z3385⟩,⟨Z541,(R Z1367 u155 155),Z2389,(R Z3903 u26 26)⟩,⟨(R u71 Z740 71),Z1606,Z2639,Z3982⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,Z947,(R u37 Z1907 37),(R u121 Z3040 121)⟩,⟨Z441,(R u71 Z1174 71),Z2217,Z3506⟩,⟨Z585,(R (R Z1468 u30 30) u157 157),Z2430,Z3922⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),(R Z4001 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4024 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z803,Z1773,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z316 7),(R Z4108 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z996 u28 28) u148 148),Z2055,(R (R Z3259 u125 125) u128 128)⟩,⟨Z483,(R u57 Z1248 57),Z2276,Z3704⟩,⟨Z652,Z1557,(R (R Z2487 u110 110) u128 128),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),(R (R Z1844 u44 44) u164 164),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1025,(R u121 Z2109 121),Z3325⟩,⟨Z515,(R u94 Z1320 94),Z2340,Z3825⟩,⟨(R u7 Z710 7),Z1586,Z2606,Z3967⟩⟩,⟨⟨⟨Z154,Z4065,Z154,Z154⟩,Z919,(R u37 Z1873 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z396 1),(R u7 Z1137 7),Z2188,Z3413⟩,⟨Z557,Z1384,Z2404,Z3907⟩,⟨(R u71 Z748 71),(R (R (R Z1628 u28 28) u30 30) u160 160),Z2643,Z3986⟩⟩,⟨⟨⟨Z186,Z4086,Z186,Z186⟩,Z954,Z1958,(R u57 Z3117 57)⟩,⟨Z453,Z1183,Z2221,Z3613⟩,⟨Z594,(R (R Z1472 u30 30) u157 157),Z2435,Z3926⟩,⟨Z775,Z1712,(R u120 Z2680 120),(R Z4005 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
