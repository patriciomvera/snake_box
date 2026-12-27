import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2261710 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (lf 10625612834976808796176) (lf 96114251522628260181950494) (lf 811043)) (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (lf 11208532105) (lf 5436399625) (lf 7449976913)) (node (node (lf 99516339626131) (lf 15033630744) (lf 99516339626131) (lf 99516339626131)) (lf 3288702993) (lf 8043744303020015894674) (lf 16846250171)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161190) (lf 14698569883) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 140200551833759) (lf 13208400242012120989734)) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 1925315) (lf 1007667)) (node (node (lf 7822230220957683957892) (lf 10469818396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 990910679573102740) (lf 2089087)) (node (node (lf 18143888187405) (lf 1597519) (lf 18143888187405) (lf 18143888187405)) (lf 138001528610971) (lf 139103053766813) (lf 3424537))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (lf 11208532131) (lf 141300197744801) (lf 9224444023324234498218)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 15906480325) (lf 8523800663)) (node (node (lf 118209782161559) (lf 139649520484396) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579221) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (node (lf 8117414157133615939724) (lf 14362001487) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 10268844169) (lf 3457383) (lf 10268844169) (lf 10268844169)) (lf 11611185315) (lf 1613893) (lf 68726792233005)) (node (node (lf 46731190509587) (lf 16912449543) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 663569) (lf 8523849851)) (node (node (lf 31337759285257) (lf 12214362166) (lf 31337759285257) (lf 31337759285257)) (lf 31339772796967) (lf 14564368537) (lf 3227907)) (node (node (lf 14966595743) (lf 14362132566) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 141302345490653) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 140200686117051) (lf 128658095751330)) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 1368201) (lf 1477229061658427400) (lf 202317522370640)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 51133264076821) (lf 68727732019293)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 51133398294557) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 9371806279240076607646) (lf 7449960547)) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 6241787981) (lf 13651140118577370775602)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 103367511432038939215151174) (lf 14093884496544902529086)) (node (node (lf 10478164982626875768844) (lf 14362001475) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150619963546) (lf 139103322218701) (lf 3162395))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (lf 15235080355) (lf 1153027620231151776) (lf 7315742765)) (node (node (lf 82814444134824463330082835) (lf 1597575) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486540) (lf 15906480269) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387139475112869908) (lf 48934106603545) (lf 141304359002305)) (node (node (lf 2214846491) (lf 835663) (lf 2214846491) (lf 2214846491)) (lf 106115557073053) (lf 12913288357382577569822) (lf 3391789))) (node (node (node (lf 24740957888517) (lf 3391851) (lf 24740957888517) (lf 24740957888517)) (lf 11611185285) (lf 565253) (lf 130307833036972)) (node (node (lf 46731190542357) (lf 85772107743256) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1728595) (lf 8523833451)) (node (node (lf 84628054252200188107194376) (lf 116560447045686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638307581975) (lf 6376104027) (lf 3326211)) (node (node (lf 12819095703) (lf 16913268860) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 141302345490593) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 140200686117039) (lf 195720318304292)) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 96768164659336) (lf 12175328519692063703106) (lf 202317522141232)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 102814874558611) (lf 13893107776) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 68725718556701) (lf 3522833))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 2885984291) (lf 35738356162593) (lf 109412288176133265261609002)) (node (node (lf 10805715081) (lf 10470088732) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 5167947789) (lf 2023603)) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 103367511432038389123694614) (lf 115457101795695841518534718)) (node (node (lf 103914386186389) (lf 835651) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187757) (lf 121510330736797) (lf 3391773))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (lf 29140078338083) (lf 565315) (lf 1024109)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 778319) (lf 17114783959)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 103915996995749) (lf 123709622509781) (lf 17249050849)) (node (node (lf 4228112411) (lf 17046683727) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 123710025162911) (lf 3375413))) (node (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (lf 56628540137507) (lf 117111747289221) (lf 7449960495)) (node (node (lf 29139004465157) (lf 102264782405656) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 6107619411) (lf 8255135803)) (node (node (lf 119307817394327) (lf 138550679928886) (lf 119307817394327) (lf 119307817394327)) (lf 93696104703966975552176150) (lf 6376087579) (lf 3457285)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956063) (lf 9445746397716005191888) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 140200551866551) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 3506557) (lf 927837191354318982) (lf 927837191354318982)) (lf 58826892337187) (lf 1925325) (lf 974931)) (node (node (lf 117110136283269) (lf 13892812828) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 990910679573217476) (lf 1153060609606910140)) (node (node (lf 981871590655615122) (lf 12885737536) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909018) (lf 139103322218715) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (lf 6644097059) (lf 1441187619047604256) (lf 16040943843)) (node (node (lf 7674638256168252833928) (lf 12080701492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786292748) (lf 14027432133) (lf 1728691)) (node (node (lf 87421443301523) (lf 117659287601196) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (node (lf 121508719730837) (lf 17046683715) (lf 121508719730837) (lf 121508719730837)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3391779))) (node (node (node (lf 1677860873) (lf 3539301) (lf 1677860873) (lf 1677860873)) (lf 3557138469) (lf 1614019) (lf 8389500973)) (node (node (lf 1220629) (lf 1835015) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 1827023) (lf 2023641)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (lf 99517749035156) (lf 123709622509721) (lf 1157564759124213952)) (node (node (lf 6375858207) (lf 14227914836) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3506485))) (node (node (node (lf 95118293049477) (lf 3539313) (lf 95118293049477) (lf 95118293049477)) (lf 11745419427) (lf 6912925767) (lf 69826438324327)) (node (node (lf 83418980732527781374738436) (lf 10201194520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719405) (lf 14295916691) (lf 16980598971)) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617327796375) (lf 16846135515) (lf 3547567)) (node (lf 35736342732825) (lf 69823216705583) (lf 9445746397715736690848) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (lf 88521357631641) (lf 106115691405495) (lf 7181492323)) (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (lf 1368229) (lf 1477229061658427460) (lf 7449976881)) (node (node (lf 117108525670547) (lf 10201382936) (lf 117108525670547) (lf 117108525670547)) (lf 4362477585) (lf 1744981) (lf 16846119099)) (node (node (lf 32437539397651) (lf 15033909306) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 1925227)) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 1925339) (lf 811091)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 1761367) (lf 69827243663455)) (node (node (lf 51129505521685) (lf 1695939) (lf 51129505521685) (lf 51129505521685)) (lf 7010609527555859234970) (lf 123709890928845) (lf 3473689))) (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (lf 11476967587) (lf 141300197728417) (lf 1941613)) (node (node (lf 5570224147) (lf 12885426183) (lf 5570224147) (lf 5570224147)) (lf 6936768500368374268044) (lf 13758931085) (lf 8523800631)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 29140480991253) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (node (lf 8117414155484147122316) (lf 14362992726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138605) (lf 52232909938719) (lf 3195179))) (node (node (node (lf 684626317392527492) (lf 3506535) (lf 684626317392527492) (lf 684626317392527492)) (lf 12148056227) (lf 630853) (lf 139104127639725)) (node (node (lf 46732801122323) (lf 16912539772) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 123709085556881) (lf 8389615723)) (node (node (lf 84628054252200188107210772) (lf 13087719478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638441930791) (lf 15101272217) (lf 3252619)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 123710025212065) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 106115691372719) (lf 7315677221)) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 1450149) (lf 1477229061658411016) (lf 202317522370608)) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 12544200349672429731908) (lf 1711436586065690716)) (node (node (lf 10404369013426501156891) (lf 12885450816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558581) (lf 68725718605853) (lf 3260687))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671490523280) (lf 1581121) (lf 8255299691)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 7315529805) (lf 2056439)) (node (node (lf 47830836387863) (lf 102266124582956) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 103367511432038939215151126) (lf 14093884496544902398014)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 123709890863261) (lf 3195163))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (lf 15235113123) (lf 9445602264933595480224) (lf 8389501035)) (node (node (lf 10134659219) (lf 1695751) (lf 10134659219) (lf 10134659219)) (lf 8707709974640019669132) (lf 1695823) (lf 2089207)) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363446580124630417428) (lf 5973401625) (lf 17249067233)) (node (node (lf 2214846487) (lf 1695846) (lf 2214846487) (lf 2214846487)) (lf 139101174472877) (lf 12913288357382309134366) (lf 3457325))) (node (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (lf 12148056197) (lf 5704884293) (lf 1957999)) (node (node (lf 29138736029701) (lf 94568200896536) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 5839167571) (lf 8523833435)) (node (node (lf 88520954929301) (lf 117659958689846) (lf 88520954929301) (lf 88520954929301)) (lf 93694038668630720082395158) (lf 6241869907) (lf 3350935)) (node (node (lf 14966579351) (lf 17047486590) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 123709890961569) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 140200686117023) (lf 195719646969892)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 1695949) (lf 202317387923504)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 12544200349672429617172) (lf 208915598770268)) (node (node (lf 120409073885339) (lf 116561118134336) (lf 120409073885339) (lf 120409073885339)) (lf 1405154423445291032) (lf 68725718491165) (lf 3358995))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 6644080675) (lf 11806208975238511067168) (lf 16040960235)) (node (node (lf 14026940553) (lf 11543085063) (lf 14026940553) (lf 14026940553)) (lf 26941055131685) (lf 7315628109) (lf 2056403)) (node (node (lf 84022336846697872777953286) (lf 11543371820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388643) (lf 122610110882003) (lf 141304358985951)) (node (node (lf 121506572230805) (lf 1597542) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 139103053717661) (lf 3490077))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 3020202019) (lf 581699) (lf 893005)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 909391) (lf 17114783927)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 14564384981) (lf 17249050817)) (node (node (lf 6375596059) (lf 17047347326) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 140202833862815) (lf 3391797))) (node (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (lf 56628540203047) (lf 116561924366530) (lf 8523735143)) (node (node (lf 46731190509573) (lf 105563317338136) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 5839151123) (lf 17114833147)) (node (node (lf 88520954912905) (lf 139650191573046) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407757334) (lf 6107586587) (lf 3482023)) (node (lf 35736342749213) (lf 34638576148527) (lf 8302034753247350751392) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 140200551866543) (lf 13208400242012121219142)) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 1794255) (lf 974899)) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 990910679573217428) (lf 1153060609606779068)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957843482) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 3422904355) (lf 11806208975238511067168) (lf 16846282987)) (node (node (lf 1204243) (lf 12214255623) (lf 1204243) (lf 1204243)) (lf 11068532859376786243596) (lf 14832771277) (lf 1126035161941164210)) (node (node (lf 100615582834835) (lf 15033794604) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (node (lf 6936696433977169445004) (lf 17047249022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3309861))) (node (node (node (lf 9739988966106397196292) (lf 3359079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3020201989) (lf 1630403) (lf 8389501005)) (node (node (lf 29138736029715) (lf 1835143) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 1958095) (lf 2105561)) (node (node (lf 31337759301641) (lf 139650057355316) (lf 31337759301641) (lf 31337759301641)) (lf 846776247694688404) (lf 14564384921) (lf 3162371)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 9371954918371161129118) (lf 3522869))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 12282290339) (lf 113263053914246) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 13892780056) (lf 86321931657363) (lf 86321931657363)) (lf 4362477615) (lf 14698602707) (lf 17114816747)) (node (node (lf 972865490711134344) (lf 12482895930) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642742935) (lf 14832853147) (lf 3383707)) (node (lf 35736342732817) (lf 69823216705567) (lf 9445746396616225063072) (lf 3326271))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 106115691405487) (lf 6913024035)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879637129) (lf 1477224662940811272) (lf 7449747505)) (node (node (lf 117110136283283) (lf 138548666662936) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681342992) (lf 48933972369477) (lf 9372081034554964132026)) (node (node (lf 50029725442067) (lf 12483084346) (lf 50029725442067) (lf 50029725442067)) (lf 1107986125593821334) (lf 1810525) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624773784) (lf 9371810785588751483038) (lf 7449976939)) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 1053962173398220994) (lf 811059)) (node (node (lf 30238247673875) (lf 139648446742556) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 52232775721031) (lf 69826438225983)) (node (node (lf 10477894764999764770828) (lf 14227767363) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224227824150620029098) (lf 139103322218709) (lf 3490073))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (lf 15235063971) (lf 869299194305052832) (lf 893035)) (node (node (lf 3422773267) (lf 12886007872) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486564) (lf 15906611405) (lf 7986798679)) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (lf 31339638464533) (lf 1777753) (lf 17249067261)) (node (node (lf 8117414157133615890572) (lf 1835087) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 69825364418591) (lf 3309867))) (node (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (lf 99517413499043) (lf 696389) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 17046683655) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 123159329751244) (lf 8389615707)) (node (node (lf 84628054252196339615170568) (lf 12214460470) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772698647) (lf 1008925627905638552) (lf 3285391)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 123710025179345) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 106115691372703) (lf 7315431461)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 1351817) (lf 745549) (lf 1657385143260282928)) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (lf 12953460909) (lf 12544200349672429731860) (lf 208915598884972)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813337) (lf 68725718556749) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 1335331) (lf 35738356228145) (lf 7449960491)) (node (node (lf 82209907429036952849055752) (lf 10201653272) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 5436448781) (lf 2023651)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 103367511405016791359471638) (lf 14093884496544365527102)) (node (node (lf 88521223397517) (lf 1835075) (lf 88521223397517) (lf 88521223397517)) (lf 9224227823600260169882) (lf 139103322218653) (lf 3244315))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 8338730055520019054755) (lf 1153027620231053472) (lf 7315742765)) (node (node (lf 10403094675) (lf 1105999) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488437388) (lf 663631) (lf 2023639)) (node (node (lf 7896026205551489900678) (lf 12080242740) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387137825643986964) (lf 5973385241) (lf 17249067201)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 139101174472861) (lf 140202833862875) (lf 3522861))) (node (node (node (lf 9887797112474236461060) (lf 3285391) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413499013) (lf 5167947781) (lf 7449960551)) (node (node (lf 46730922074117) (lf 98966247473176) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 6107603027) (lf 8523833403)) (node (node (lf 84122774184073) (lf 15033876534) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730989123407855654) (lf 8255152219) (lf 3416479)) (node (node (lf 14966841503) (lf 16912449638) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 141302345474209) (lf 3227961)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 105015911309487) (lf 1603340847549022244)) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 1679555) (lf 1007735)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 121510599237843) (lf 141304224653501)) (node (node (lf 102815008776339) (lf 117660629778496) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 12839492372788972978204) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3227993) (lf 11074117765) (lf 11074117765)) (lf 2886000675) (lf 1441187619047669808) (lf 15906726115)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (lf 24741897609229) (lf 6241755149) (lf 2056371)) (node (node (lf 84023517438318590189256710) (lf 13892943916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 119311441748119) (lf 141304358756543)) (node (node (lf 103914654638229) (lf 16912449603) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472891) (lf 139103053652125) (lf 3522845))) (node (node (node (lf 1140924421) (lf 3457381) (lf 1140924421) (lf 1140924421)) (lf 3557072931) (lf 680003) (lf 892973)) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 1712335) (lf 16577650871)) (node (node (lf 13745439023113) (lf 15033860148) (lf 13745439023113) (lf 13745439023113)) (lf 103366241173668) (lf 119311441764505) (lf 141304224555201)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 139100905906333) (lf 140202699612375) (lf 3424565))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (lf 10846928735012479320070) (lf 112163408068740) (lf 7449927727)) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 14430150867) (lf 16980599019)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 35736342749209) (lf 34638576148511) (lf 9445746397716005191840) (lf 3522875)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 140200551866527) (lf 13208400242012121219110)) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 1925327) (lf 1007715)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 972894631594852500) (lf 1139548160517701820)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 139103053766869) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 6644129827) (lf 1441187618644951072) (lf 16040943787)) (node (node (lf 1543675923) (lf 12214919222) (lf 1543675923) (lf 1543675923)) (lf 97318390292645) (lf 15906513101) (lf 2023543)) (node (node (lf 118207768879251) (lf 11543560236) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (node (lf 8117288054694580748428) (lf 14227767375) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399599773) (lf 9298154428528259072156) (lf 3211559))) (node (node (node (lf 9731907717) (lf 3408231) (lf 9731907717) (lf 9731907717)) (lf 3557072901) (lf 1728707) (lf 8389500973)) (node (node (lf 46730922074131) (lf 835591) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 1712209) (lf 17181884632)) (node (node (lf 18143619751945) (lf 102266795671606) (lf 18143619751945) (lf 18143619751945)) (lf 103366241058964) (lf 15101272277) (lf 3187075)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 9298023808193998979228) (lf 9371950412022486253726) (lf 3359031))) (node (node (node (lf 918820095555379332) (lf 3391859) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282355879) (lf 5436399685) (lf 140203773485231)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 14430134419) (lf 17114816731)) (node (node (lf 972865490711117960) (lf 13893058618) (lf 972865490711117960) (lf 972865490711117960)) (lf 135802505322647) (lf 16846151899) (lf 3227913)) (node (lf 35736342700049) (lf 69823216672815) (lf 843875) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 106115691405471) (lf 15772442787)) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (lf 1450151) (lf 1477229060987322376) (lf 7315529777)) (node (node (lf 86321931657349) (lf 139648178307096) (lf 86321931657349) (lf 86321931657349)) (lf 11879702701) (lf 51132995624981) (lf 2072701)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974220062870) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624773776) (lf 9371810785588483047582) (lf 7315742763)) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 1679437) (lf 679987)) (node (node (lf 47830433718291) (lf 98967589650476) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 52232641470487) (lf 14093884496544902529118)) (node (node (lf 10478164982626875818004) (lf 14228676692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150620029082) (lf 123709890928797) (lf 3522841))) (node (node (node (lf 319495) (lf 3293535) (lf 319495) (lf 319495)) (lf 11476983971) (lf 1153027620231151792) (lf 8389501035)) (node (node (lf 5570256915) (lf 1105987) (lf 5570256915) (lf 5570256915)) (lf 8707655931444491223180) (lf 14832738445) (lf 7986798647)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 1387139475112869924) (lf 5973401685) (lf 141304359002337)) (node (node (lf 1302559) (lf 1835215) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 12913148743045081579550) (lf 3326251))) (node (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 12148121765) (lf 5704818693) (lf 138554371817676)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 114912791199888) (lf 8389615675)) (node (node (lf 84628054252200188107210760) (lf 13893025846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 30239992635415) (lf 1794139) (lf 3293443)) (node (node (lf 14966579355) (lf 1835110) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 123710025179297) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 140200686117047) (lf 195720318304324)) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 1450121) (lf 876635) (lf 1657385143260282928)) (node (node (lf 117108257235077) (lf 102265050841116) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 12544182333624451366932) (lf 208915598884956)) (node (node (lf 102815008792731) (lf 12885549120) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 51132995575837) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 2617548835) (lf 35738356228129) (lf 7181459499)) (node (node (lf 10805715085) (lf 10469212167) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 6241755205) (lf 2023635)) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 103367511432038939215052822) (lf 14093884494345342271550)) (node (node (lf 121506840682651) (lf 1835203) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187765) (lf 139103053717709) (lf 3277083))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (lf 1351717) (lf 1153027620096835744) (lf 68726792478765)) (node (node (lf 14161191059) (lf 1695879) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 647239) (lf 2023607)) (node (node (lf 7896026205551422750854) (lf 13893009460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387139475112755220) (lf 1549287205854937112) (lf 141304358772929)) (node (node (lf 6375612447) (lf 16913129596) (lf 6375612447) (lf 6375612447)) (lf 103915996946589) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 9887797121270329483268) (lf 3375473) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368103) (lf 5704818693) (lf 8523735147)) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 5704933395) (lf 8255266875)) (node (node (lf 88520954929289) (lf 12214648886) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730989123407855638) (lf 6241869851) (lf 3449251)) (node (node (lf 1318945) (lf 17046683750) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 123709622460577) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 105015911309471) (lf 195720318058532)) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 1794253) (lf 974947)) (node (node (lf 117110136348821) (lf 10469629980) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 121510599237781) (lf 1153060609606910172)) (node (node (lf 120409073868947) (lf 15033958464) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909034) (lf 123709890978005) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (lf 3422871587) (lf 1441187619047669792) (lf 15906726059)) (node (node (lf 14027071633) (lf 12080021511) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292772) (lf 7315496973) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 116559775957036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824099) (lf 122610110881943) (lf 140204310257855)) (node (node (lf 121508719763613) (lf 16913031292) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3178785))) (node (node (node (lf 1677795333) (lf 3506533) (lf 1677795333) (lf 1677795333)) (lf 29140078338053) (lf 811075) (lf 8389501005)) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 1695943) (lf 2105591)) (node (node (lf 31337759301653) (lf 12080431156) (lf 31337759301653) (lf 31337759301653)) (lf 103366241173652) (lf 15101272279) (lf 17248821441)) (node (node (lf 6375596055) (lf 15034122324) (lf 6375596055) (lf 6375596055)) (lf 7084401006900703232156) (lf 140202699579551) (lf 3473717))) (node (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (lf 10847144907794593103878) (lf 1630279) (lf 8523735087)) (node (node (lf 46732801122309) (lf 13087473688) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622125) (lf 14698586323) (lf 16980599003)) (node (node (lf 972865490711134356) (lf 12482797626) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642841255) (lf 14967087323) (lf 3522821)) (node (lf 18143888220177) (lf 69823216705591) (lf 9445746397716005126304) (lf 3277119)))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (lf 123708011454617) (lf 140200551833775) (lf 13208400238163494748198)) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (lf 10994736881380318601250) (lf 1794243) (lf 1007699)) (node (node (lf 7822230218758660702340) (lf 15033663516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959873587) (lf 990909030104334484) (lf 1153060608667254972)) (node (node (lf 51129237069845) (lf 1695811) (lf 51129237069845) (lf 51129237069845)) (lf 105015911211163) (lf 121510733455517) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 87650737709102135901454371) (lf 106115691421873) (lf 15772442795)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (lf 130303739125901) (lf 14832738501) (lf 8523800679)) (node (node (lf 100615985504407) (lf 138550008840236) (lf 100615985504407) (lf 100615985504407)) (lf 31339638579237) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939732) (lf 14228774996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 1826911) (lf 3227943))) (node (node (node (lf 10268778629) (lf 3424615) (lf 10268778629) (lf 10268778629)) (lf 10773132750418740527108) (lf 1859779) (lf 7315497005)) (node (node (lf 29139004465171) (lf 1106022) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 663629) (lf 2056315)) (node (node (lf 48930482233365) (lf 105565330604086) (lf 48930482233365) (lf 48930482233365)) (lf 1499191) (lf 123709622493337) (lf 3195139)) (node (node (lf 12819112095) (lf 15034138710) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 123710025212121) (lf 3408183))) (node (node (node (lf 918828892453707908) (lf 3424627) (lf 918828892453707908) (lf 918828892453707908)) (lf 819750800901554310) (lf 5973270597) (lf 131407344681134)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 4362477613) (lf 14698569875) (lf 17114816699)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 14967070875) (lf 3178765)) (node (lf 10625473221738958618640) (lf 69823216672799) (lf 876643) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2261710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dce35586dd10f61bcc35a8aa310aa1dcc4128b9b01b20d5c1e9892501d22eb44834aa388ca21ec37986b51546093c578894113de19545d5c5fd0c1d2a8e37984650c2617f44f7487b8de61be44c486df12b60c645d58545175e241c07789ef08ca21ec4f2855713d521ee2fe84eb0d8a143c551887b103d2ebe3798bab175b158c4f54bab8de61aac5d286dc90f7227c43d4ba9828214fa5d3c4650c2d2e963a889ea97472e744a04ba18bfa19543084b9f8c261a8c2874b9d8caa2dd25cdc54513d6155c4f28b9988ca2ae25cbc4650a252e562ad86dc9727058c09183829723158c36e4b8f87962e363a9871e971705041c14b8981de143a5c3c3cd04221c7c5c2c4c9038905be0b782909707199438f481b84f60e023b2c4910eca206a5c0c07b05992dfe42687a4944b28943d04b7d877e0aa41654a4d841629325bdc14107092de617f865916e12dde37383f70d862c2c3864b758c1e185c2fe825912792dce0458311085211325b8c6e707c21c34519843496df0114023837096db184434e870c94c31a8434d8a6096d31aec1d684f716d12dae1d283a30e062da60f1819896cf16942ae852096cb03bc1a7482b913e20aa5b1c33108060e9a5b0c0cd16bf15ec0cc4b5d84360c4c2264b5b875e1fde19583548f2b0214200878b10da1fda3adc1e1016a026207cc00701f21d6c445879496b30f1c38d4b5783de10da5aac3ed0869295652a87ee96a728a44474b51881e1cea40ac0b505ce02623aec75d102a12425a7c319068d2d362fe861096971b843864b49947a1c32115c88911290896112808904552d1e05180a1087518a631286290c1d2d16275852a814b121c05284828e5f03bc2a683490d4e143a396c72f0d2a1cb25a1c6ed072d2d0634d86a10e552cfe50f834695bf08441098996904722543bac88910451dbe3ea87d90ede1dd444a882715bd2c761868b1c967b1b0c1fb836e96771a843874b399656026459bc18f082e0e9a595c2a316552cd633986889667190c15d4b318e9229ea40bc81709212cbe18f83e107312cb61db83a6965710541d247b38eea1eca594c7450e351db63b688210a1d2c9e3698382964b106c20e809896471d1c590c5cf0da21cf258fc3f713392c76130829096370a941d54add8662063c20b8adc8ed71dac40e4ad3880a2b4a58cc1db15ff0e9c1d581df15fd2c5e1838098962b0f0438d41b1874a06c41d64b1388320e0a588c27d082a0dfa587c3cd0e352c36206844496171cac584ca6d111d2a3e20884130131216e547885a960f100c1c14b0584fa0262581ca530a1d2c06529834c95ff0bac04c4afd954e10f257dc26515e11ec644987b095f310f457bcaa7069d2bd6369842107052bce26084bf0e2d2bc61e8835495df1bcc38b4aed8dfe0eb2575c6e115d319743864ae7945e187a572c59115c71b9c3874ae1945e184a56fc5110d3e1c3a56ec3830d560e9a561c2bb15861c3256dc877112d2b6613d8333070909e613c829095af087c2b1817a95ab0b0c16284c900f92b4e203809895a3215443b8824958b09f4562840b159f1ac41c34acd84f60ccc1bf4acb909a2262564c2e5158f077c04c4ac588160dfa3dac7790f692b0e44b87cb90ee1f2a560c30b01312afe43888519126214255ec26306a92aee27b851a957313ac2874ab78da214f255ac5910e212ace2fe89988f5722343d547c991261f22558c3c706ad2abe19780fd06ad2ab61868267052128d651a885095571f5c554c77310aa184a553ca0310012a9607f81788f8722343e149a7934e006a551c4eb0d512a8646989bf01312a7e427861290a722244294a9d92f2230400d4a9b8eaa17ea54cc9470ea6256254bc9d70e962772530ca6108692a5636786dc8f2f222c3cb4a9383ce0662548c6cd0aa61b72547c89f10dd1f763ee889f0f392a3604284910f0e223440b4a8b894616ea544c381070a07a40a54a878d620d62542c7dd0ef62a0e3ff84369503169c28d4a7f8aba29e253ec5b30e3529ee379871894f3169428d4a77946610f253ac4f50a7d29ce448887094e329b44374a6f865e04141ab4a618e522276530889c90bf222442f47e78ef21f9a536c89f113929ae42f8889114529a6194838294cf1be435d4a6591461f8644487e094c713dc35d4a61913e1ffa52fc3490fb71de43ed4a5d89ea14e252dc1650fa71f4c52cc8930f3d295e354870f10f6295644f888e94a728ec3ec4a5181fe13e428d4a4f8b221c3a526c21d0131292e43d86a89493045c1ad4a478b0a1c2a522c07505991e3e042876b0f1d290e12c83469483091c13f4a3f841a088404c4a3d9412225251dc775104d28e618c8348946f28cc21b4a3591262002519c8011123224c4484a318ac21b72517c84f145b227c42d4a2b8ffe28a644f87dc944f09143044a259112200a511c007010a1d7c44687868ec7001c3b0c7630ec128863088a1f8fae287643b885494370c5c1a44a199052285e21988078ef2201a50ac40f08320f5a509c89310412846044808b0845283e00384910ec2221c40c4a0d8b4a1c5a505c4a30b7928263b787d4940f1b9c3864a058fba0dba501c8930fa51f3e3c2888b0f9d2806133835493ff1bec37e84a493fb085c103809893f725fc232850a93f3090c15684a18942006a4fbc2730cea18724fac2ff086927ce1c5838f11d9) (ReplayFast.packedGroup 6 0x65c498c3370755245618b836e91ef0c5c1b641978e06127c0cb83390755065e0cb849e919326fc15282a9001e22c600b8884913f00dc03e48938ec6196c40c488d802e21da445c3bd167122260478b18910f1b2462e401b91b6006a440c8e3110121fe456887e90fb22f443e4877918a21da43ac8b910e9221646989a690d7235c435486991be21a2433c8b110cd2136473884c909322d442444a5919e12923fec8cd0ff9116e028845a9107013c520447b89ae11ea423c8cf108d129646484a480330064252400f801e129200bc0170949006e4d7801a910326dc00d487f91ee006a43ec963003521de4c6801a90eb252c00d486b9356006a434c9b30035219e48a801a909b26ec00d48499262006a423c9a300351ff64d0801a893f127c00d445b88b6006a22ec45d0035125624a801a88b3116400d445f88be006a3b4c7fd0ed11fee3fe87fa8f071ff43c1408590920212003c849000d20fe4248846906b221c41a47ed910e1fb23dfc8870f7d1e664438798902f223440b475f911a1d7a3c0c88d0f011dde44587768f53222c3d44809911620fa056c809015900ae404802a8f9b20243e6479391121e4a407c889101d1e4644987908f13224c3c4423f912608fa3f8c8930fe11e164268784906321344184813909a204a3b3c8770ecd218643b8874907321dc430481190ee20423c6c89f0f1915d644f85748193227c06446a991021aa241bc8830d511ee644286a88f2721fc354479190fa1aa2318c86b0c611e3643386308f1321a43184575906e15d23c2c8390ae908fe3dc823e81931e4c06440ad8f2202b2042c78d01091dde3c280848ee31e24042402b8eee00aa3b3c7710055001e3b380068ed31da40034c0b8d8a302a5ecc04517b12dce0448b7296730cc459c4c2b862230aa5f0c45717c12c6604a8b1898bb152462e4af588422bd25c3c5b5170d27de36389f696fb198c5be4b2b86622caa588c33116212cf618f8b3c84eb011c13a4133808a04ca13bc04704ed171e26885c68b9313442e4405b8086016a2e5c4d10b9504de0228136826b011409a4c5b8832316a534c6cf14d1205626d88148eb713643ad4afb865a2bea031c04b00c5139e26a84e689cb1354272414b809a052a0a7c04d029d05260268148829b01340a64a4185d2290233fc4db0cfd09fe027827e8bb713642ed450188ba1402239c45908e511d622c8474944f117c513460988be18222eec4d90bb9176626c85d888f7116c23d4c1785da305a5ffc04b17fd2d860d98b6098cb19cc631c5fd0c393186207874f0899317e2e785f498bb13ac096852a87530ea4042486d8b2221b262dc6d30dfe1d0a3afc75f000d316602e829098af0a4c32182c498ab018458e4c5391360e643fac8090fe91fbe44f87ee959302d45644a4b913e292a628c1890739313e15283a48f5b1c041d247618312001c3b087ac8f8f0e7c161476b853a1246248876b0f8d31362df853898971b540a3838295eb1b4c2e98af518931ad439e45798af215dc39e4bd197a20d22623c4c5098e0b22622c04d009e239c36983889887308439e827d0d6a0e025e6cbcd0e1d31060a0853a987f25e404c8331009a013c1bf497992fa25e261ec331077a30e261dc33118731c0415483a4986f1c0431986370e761ac41d24c3583320e9a619c5c50b822a32618c0850f0a222c3db44298116022421449ff8ce62612436c0f513fd150626c84d50bf114ee29d86af0a811e2e370870e875321b43c543a387521ad41d14c2f8af215ec1d34c2d80ea06ea615c08904422dcc1d8844e985313ac2864b0587060e0409f8b0484571b841154c27881a102c04c4c2581ea23a2611c31315813086369863b8e7e1cf426d863b0cfd2b2e20f842101311d0603080b88e7f1d04355873e941712645054827904e2b2c3894c1f8626026260ec4eb0a59306e25185b693ff08ac1a44979918202623eac6ff12f227fa115c7d504561c3a60cc1230b7e14f260bc63d0559305613082a50585304e18c834c98231b843954c0f80ea083c0e24c0d824614b23bec8870ef9302e23c84830a523026415880a980f14fc2a084fb0bb530164f286c912e5300e4b986c713dd3006186844697ff02c4017817300c52ff6516888e97f70d245fcca530a19207640e8490950b2a145e04bf782ce289421e4bf582d22fce3e9834897e31abc28c4bef8b66146a563c38507060bbc5634bed8d720d6a5f5c3c506b92fa6355838097cf21543084be589d6151c232850f17c72b443074be18c0618145074bdf871e0f8418f843314562f025eec69f0a192f6e18b834697b304a40928a2297af0c5c1a54bd584de0e125e9c391069d2eae2328baa97a31a9c2864bcf8e222f36411850c97971d5c5e4c5570db92f1e3868bc594e61a4a5e1c27b15112f0609686c906dd2efe23c861e977b0c4418480988f9f19443074305860a1f3c0424adb8e1a183c42acadb10a92eee355855d0eae1b723d2cacb0f491e9e328870c8f4322243d047798ef21e9a5dcc6f313d61dcc4ee86ab176f157436e4bb5872226725d9c801086d1e1e3c38084976311e45d7c5fd0c352eb650f834c97370f7c2264a05822e0d5a0f3c1e703351dee3bd86c9025a28125c0c07b05952a8e4148807087129663328b8090332064248487b83f210da3b9c6f3174a1dca410ca591041)) (q (ReplayFast.packedGroup 6 0x1b5c3ab874b133627c40fc86730d220e444ac889d127e195417f8da3957e183a44ec5fd139a26d44708da1130e0f9c67886ed1152228440387f51426214421c850f0a26183c17d83030d4e15ac2c786450732060454646918d7e19cc0fc854d01d21a4417f893f113a261c6d089590e5e200442e879f086e18740b183df07da09bc091838712e13686133832b076e0d5244ecce5113a33c2348c6bf0ce607e42a680e90d2210f26cfc26719651a463ff8803100a28b43d088610c3605a424086908e5f280c509872e9b3b00e408e4d9b86520e02583c331160d3666581834a8f03069c0d481d100de1e043c34d978b4e042c28d47e390721f8a6cac03b08e9364e19483849b2313c42798a0e8b8714b429784f30ec6170a6c7c2ab0499170e40c85c30ee1049e09581271445363619083230ebd29de53b87129b170f144874d89969629ce539868a9b0f19ac30d4d8586520f3c1ab8cb304ca35426c1ca1d112e1c326c0c70d14e61a226aec0e90b2235745724d7f904205926bec60f0d46142a6bdc3291a7224ec659835704ca34d26bcc4ed0b0e35de6ac870e98bf1d2c2ab8c5e9aa70f0c6a94d7590621f925e5c6cf179535ce49d83c9123d35c648583c9124d35be4f38bcb13c135b64848c95109135ae49081131aad35a6486811310f92ae62a48ab89acf0ca41ac4cbb879e32ea614c549185135960c081f1034d358e407889499770ca465983570072099465d4d61984e11226afc77510a6185c307824f0d460d7406c850e87eb0fd41f987709abb22543ba85129ab70bac1574d59912a1dd42854d3d938a34f26abc921020221a2522c31114893556277850e9aa711242278311151d353e1f28d4f086d3546089810111090c9e19384ef0f21353e0e483989a9b17fc3074cf5863e04a467a4d4b8d46187a6a4c26f0701351e08081130ff9351640c86010ec533de45789131519314635384ef18a10ff640b83fd19ee2a3268ec35506ba0cbc1968d1c9a870fdc3944d4189da142a69fc8e513722a3269ec8d9135a2a3269dc1fd087934e648f83cf12752c9e2078b269a6f0f141e189089a6b247c0808113003534ce2c686570e1534c6197887c9a5f2dbc45d4d2d99a6341c5464d2b83fa3342694c66d0c35349e0fe877099eb0fd41b74ce999d233d432988169a4b194c322860d103a1da427780dd0a1d348e2df872a916326fc4584c898dee1bd447d800f1911348637a86f719412236446892c87fb0ffc1fe87869a3f269c40c4d1d82262a72644c8fb0dea1bdc6444d1b9a02143468cc4af1a15345e080811310fd19c63af87630f0e19c440c4d15878e0f4c4884d1386520d5a688c3d107a62422687c45d08be1aea686c817095f1434257850e9a171d9441e85949a131d7c3de4d0788aa11442874d0583ea0f9421b4d0383ea075c0b14d0189da15a42864cff81de28e2100cc31040133f626984d10e4d33ee22a8457149533e637683f919ef19dc3944cf599d2185c235881697931b345e44cf384da0d7266dc0ef19b533c61f38cb499df0f2c66f4ced846a0e72675c6730d7e1c9a674c6450bfe1842673ca710d1522c600788b099cb0f9c43d4ce387a61c6a670c2bb056e01b414d875d0efd337e2278449081a2ef264fc991193d33764cb85571329336e51c83e7199d336655384349907003c6414cd78d961b3c4b94cd58fb228ec5c44cd3808a010c0b24cd195fa28e2667caa7086d32f665e853e999b0fbc1f88770901b21444064aa995522092665c8590c25332637b8cc09943253c6504cc787020e140f48cc58196052a661c1f9123d33064b38019001e005c43e4cbf90561e7255fcabf0d1532f60a385db0a7132ee08088769973034c35d4cb787a6248265ac6ed195532ce194835499630b9c33f4caf8dda0f9c21a8cad913a32ae35f86730e5132a62fe861e990b003c6424ca78796321a652c4ef024a0322640c9bf0796323c6404c8d801e3232651c7530e8a2672650c019002e003c43a4c9f8032005c0078876911b1c6c37b871f0cca198c4c88c8f00322232643c97d190d32760778348993719545d34c99865a09941aa4c87991e321a64bc01b192b0cbc0808356992718b4648c0070f8a0a72647c71b0e3e1bd437b8665001d323600b80191091322e53687289913006400b887e990f1c6c38f86f50dee1994642c019002e2a72641c019002e219a640c71b0e3e1bd437b8665116300644584c7f9782221c1ef85bf0e7931f63a98751132d31ee14a8a2298e725d44c389450ea631ca63cc7e5106214b2639c3c718e531de36689e098eb28940b44c738e3631c635586dc98df1b0c1b64c6d877a01d41614c6b8d66146a634c25518cf26b44e288d91445317617d86471519212e1de8a448f1f1e3c4254c3f861e0c1c61f4c4786620a94130827b049a1ab41c28381027e105404c8061061e0a4209cc0ff027604e40ba8b1100c2026261cc30d08892ce601e866705992c6615287ad00312bb619c8c39002d290618b8915069226ee50187de936f1c0c2c149b388f614ea4d7c33108322bb24d5c339066e127a4d3c31b063a1d8a4d1c9a3188e0b24261851e93471314260851e93430cc420c898d8dfe0e924b1c05d017106561d883090622258a09cc33909f204e40ca80d692c72b4c04c818f0745252e389870d0b16164c3718818832f) (ReplayFast.packedGroup 6 0x155c29d4e55995619cc6734e518216148270dc82b1839380e70188f0901b183c40684829c07386c7014e3d8d961d2c5c84d1d879e3472701c5d112ba12ac4c389890dc21b0c71e8e091696223c7018a6d1ca225d2701c88f145a380a729ce091695380e7298e030db9394e366898517622602728c3ed13fe1ca270dc6cb1c3638f436e4e4f8ca22d2a726c6e50e1d189632b87128967200444887ff14da1b84608872916961c3c2b4862509662072725c85d1426142a709c6731c2539263578a309c8f1b2c3a68a309c8b1b2c3a686dc9c8720e44124e41945a38fe2df8d869c7b158c4c14e3b8d9e28c271cc0d90b0a146a5e9cbd3068e03ac4d34e378f0e1dc43af89a701b60d223eac6930d16137433585fb0e76168c3ea4e2b8ca21a4a2e8ce2b12fe174454a8e358aba260a719ce07130138c63048a629c5f1bec37e85d90cfe1cfa624c1dd03c231225e2cbc50e2538ae7158e2f0956261c32885d1130231c44c14bf981de2fe444d88950fb61dd45e84bf981de2cec3878c9d0d3e2fe2717c557130538b629b83829c571b3c2e886dc9bb729b44c286bf0956261c37086730e4e376c6264e298956261c3288c708ba3260c3a589890ba2381e2558e07130d38963238e249c4f0bec62e8a8d1c4b1b8c3864e238cee19bc5464e219812121a512c437144a059a70fc88f14da32aa702c651178d17464c085d11c0938765d589848ba317444c48e1b8e96260a2e8c4ab130e1b842e883df130a38666558a9d8ca22a722e8c8c108f61b6c25589870dc21b3c2e883810d7214e42df89850ce61afc3288727153b2c245a545d18db61c84255842b0eb217440a286cf1c3225fc52e84f50bc2146428d803b04f62a7270cc4ab130e26143288e179696385642a8baa8ba310ac36785d09c2732ac53586209c2319445d88e0f97fa2d2a706c4790911382e0a08ba90a761ae439a83829c1312ac3288986975f1afc3398bae8ba3376c29f853b0d7217441c1838505de1092703c6510956261c5a5888f145a26145d8c6c10ce62ec2702c9751c071d5c4c14e0190aa1c4a6ffcb4b07da28da624cc49070537f6144817a9bf737142974df98a7e14e40f580cb029137de655869d0c3537d60868a9c9be714ec29f8c070d7207b46254df184ce2bc26f7c7770efe01b26f6c17b02fa032c0a74deb87a60d5a5eac31517a937863748de09bd313ac2944de78906186c405ca2d101537961f782fb0875378e27a85189bc31bac5464ddf8d46186a6eec10f0a3a00c40bc4ddb918211ea5f9cbf302c5374e3198dd29bb319543454c87990e24aa42dc85b0c35375e208867e9ac31ad41aa44ab8956260a560cdd51ac2309c1028ac1088d375610a8ca78626113a639c4eb0a1a27ee294867b942620b2255c75117922604639897f18e21d4425589fb0cf61954495467b92fa329c1e585a90b3219ec38c49fb92fa1bdc37a8c850ea216a44fd871f0c8631cc4bf8bc918e226024fdc6ab18e625fc2558751078e0f344a2890f01ea2f2436e89810ac627ec4784c738ea212ac2ae8a9512ba1c1c21585a518e63754478838d062e329c36e8bbb0d5e1c5c28c8a7f0c86118406c83490fae28745ba4dd58b4a15743a8821f146217ec5dd86af0e2e146453f84bd1b29374e179867e902303bc52044ab8956190c3a88bc9130220444bf8c71930a17f4275854718e211942c2860f19ab2b442854c718a8e11e436284eb0bfa11945f2860f109e215c41588130a5a14a424184870b7e13740aa85f10ac623c2408c4ab0ea215742d286dd0d5e146453f84c11b2919ee3318c8489571d44255897f0aba16946388716895733543a8897d1792260427584ab0dba15142b188f108ca374c38b86b50dee1dcc37a8c85094e19ec2878b8901b20d644a2467b88ca1d445e4898109d622fc4bb897b130a209450e8811103e28b441586c10bfa11e430785290c360294312867b1865374e3a88bc9130216b448780e913f71a044c244ab8ea22f244c084eb12fa22fc4bb897b0d561af43658717131226142c285a90b3217f44fd8c85103e209431184650a8e11e44158a2d1022287430785290c36120c05285c10b8a19ec2558a8c9ba307e428688219042058a6e7ca4b0fa133563a88dcf12ea374c38b86ab049e1d445e486dd130215142b184eb11e211946e8890f07a625141c88cd49ba32f244c084eb1ba203a42874dd3849e1d442c28bc9130237444fdc4eb0a06151c4fd4dd1904a28744c285fd08ca184a6e7c97d0e321c7c37b86f50b52321266accd516c937362958cbf02c5372e4fb8bd89b930cb45e14dc78d961bcc35d4dc59062218a6e1c7450e75370631987189b7f09ac1318a9c9b7b1d1436e4d879b0e1ce26ddc1230b7e26ca6dcc95d0dce25c26dbc793112936d652983489b670bfc32c843914661c3265dccbb125936c6366855314b90bc617782f10e7531d63a58bc8804303ac57c843d004231d26d3c2e91b4d36660758d9902d21e7c5018a13069600a45c44daf84ba0d2a6ccc021004636626d6cdab1102313e19b8c4e9b570ce40c883a69b532f046ba88869b4b1b0c1c580f51b49369e12382ac8d2303a44f489ed0d221a045e489e29b4b0fb4520489d862e0fb41b7468188ca17f42a686c508f22f9455c881f104a28b4408861b0d02120a348c46513da17f42a689e901d2))) (q (q (ReplayFast.packedGroup 6 0x18fc53480d1135d3bbe77089e69ddb09f420f83809dd7184c06c824f06b13ba66e2852c9dcf1b1432885fd0c3e2174431889110623b963868ee38d3e14b2770c6511b063a8a29ac6ff08320cc462d8381070609f429a867f0c721aea5e1c3331785206e199881a9a97352c29641e392aa0e444cb40d181a2078a752cea512a13b7e4ab839113313b7635f86730ca23b6c34583df10de0e04516826f18c53b6e37086511ca93b6637384aa9daf098c135884c9dab3254760886b157b0cb455e4ec182263b02769c669094616e2768c6511b113b3e0658e1d14d13b361dc8356904f03a42c888270a193b2e1278b4c9d9303a4763c591179935ee387870d0b2219646bd4cad93ce32b421c4ec58df20cac1dd83a69d8724341e98ebf992a3afc196887d1ad23b06135835c9d7f243464a835506ae098c6b44ebd9b92220275dc99505fe24e275cc99305fe24da75bc99905fe24f268ec6511a3a3a8a75ac333066a21da759c95b071a25ca758ccd7071a256a757c9930ea6276a756cc7d13d13aae4ce838f12e53aa64b4838d12a13a9e4aa838d12d93a961c889929d4719445a64ea186c632aa4f9c9f311dd3a7e35f8c64976b2ed44ad4e9d8722266a74dc9950722254a74cc96b071a254a5fecbfd0e153a3635f8e8c9d2f253c1c689669d2b0f3c1ae4e81929e0e444c84e7f9cfe3a044af4e7f872239fa749c875072221da748c4db09b21ce2747c22308993a36339888f145a318a745c31f07ee0dd2744c99b13321944707c6731c1e318a743c90113ae3a0e2a489de9d03251c1c688f29cff27cc4a14e5387521ebc54681890dde0e620f1c1e3029529e62a88a789917173437e873c8aeb05dc017817a8a631b8435f867316963624447842d191504ce536882b0dc21b042e085750a6230440e881329c9b16446144e358666116a719c0f501ce23f2714c391086d38763a2841907b12cb61958b2c990724646414d238d46119466a8ba6959f1b84360865119ce19bc33b870d1c0a223c26f84e114da30cc395437f959e0dfa2c1c4e90d3e348c2c14e1785d60bbc126433b8032005c00784a50676343a704cbdd0e1529261e78a489c0f143c692c6a30c1d18363068d2509da143a701c3df1229376e13782909a8b17fc6a24dd786260c2c6138099027e0e1a6dfc1410daa155453a4d7f97ce2baa667c58b1c9931c612c865d068e302e350870c944b04fc0bd49ff82fa07740bc497b8b4a25de28d851901b21184555834e91831efc3b848bf85aa0b4430e475b84aa09744d3875f01be0d222e8c2550ec5081610a8205013112ce2bb85791bae1ce2255c8bf0ba2257470184b3071e25d43ad89891c12391425589870e2622544298976917f17444ae8e0309660e344a2838f12ea22fc1e2890f0eb6262472284ab130e164446049779b7e230671a897e917f17444ae8e0309660e3c4ba875b13121d344be88c10c76111c2278411147e260a3eac74d061a354c13383c306aa0d74223832d17fe104413f82908eb717444ae84b30faa0d8c361875b10ba27fc63189848fab17444ae86c30956261c37089ff0faa2c24394475b91221f520acc15502b2333c1a444b38eb612cc44787d58956394c4c344b3930a12ac4c3875b0dc212cc5168e0913fe2ebc2408d808eb72624365875a8f471f6c71b476989ea154c28d464f8dc6193c386475b93061d2c70b8c751c522602259c983096626043ad8d7f12fd1d6e2598981130631d46ed89888967380c2a585d112ba380c09689830eb625d45128bf703de07e448787a302ca0364259897f0aba169c540852109d2118470389890e9617d42fd85bf09ba302c4c244b38ba2257436489830956261c3ad8975144a380c45f897712f603740768e2913120fb421a84b30ffe1da4514832117811e8e4c1875b12ea28942e8895d0f461e844308803086a0f7c1f689890faa38a44bf47d58e961b2c4be855d1c121f523adc75b13121b2c3a689831c122f244c08c711c2f2edc4bf475b9306381c73689808c770c4c18586cb0e9a2a3c224875b0c7536fe7048e1c944b28944c08e33130635fe255898717921d2c70489891c2e261268ec8551695289671982f51c0617444ae812d0a9228944ba8a5b128a34746bf8d1d1c0612ac4c38c290b22260c4878757043239fa68ece0301b203a448783c517d60d5c1978dbe94b71524096831701de296c64e4a259c66380c2a485d112ba04b436482ff12563a04408894504ce347448781f9144938a63a58e289d0338cc70185490ba22574096843102ce3a0c3ce4e3392fe260c2ae8e811c662622535ca6b176138ce4bf89831c66376e2ae84ab130e1b3427a8e091bb63a164478b4a98bb0c0c32b8c5c9d0720ac73189849d031b2c3a586dc9cff0f142274e7d8a8a1b7273dc4790a5d39e642085c89cef104451f4e75825a1de43f38167039a2f02739c5a71502086428c85fb022a39c625c84749c730d2471c870e9cdf118428c4e6d8eae2f22734c6c7025a152c23c8e690a5a1a9c35183711cd71f8c30f4e698d8e20cc41787e710720dc4352861e9ccf173c29c853b0d6613f40a481e90e793996353852c94cb1ca453283729cc71b1c0968e6188f2307272fc1171501339e67387289cbb2284428860e9b4719446d14e5b81ba03b43af4e598b0e2a325f6c3cf022e2fb45404e578b9e) (ReplayFast.packedGroup 6 0xca403f8eed0aae154c50a87391e2319fc24c84a30c661c5c38c83d30b71285636586dd0aa6155c19486f30a6e175429983850d7609ec14186091966126431a83d30b721c5a28ac6cb0dba3a6c2ab81e280e73c441a08e1d0a4601fc76f84790d8a17f477c86cb0de63a4436e85450e7a1ce420f8acb0cd619fc30d84990c7218cc42e88630e2e1c6450988310a2a1aec19983350942017478a8c1d1d4a15742d984e5142a0894187807301713c560ab86811d4a15740f145158b0a151427485150a5a3a940ab850c9e230d0470e852300fe3b7c37986cb0dba078c2df84790d8a15142ae85df1d4a1c5c27586430a522d445d5407f8d961bcc74886dd065237c4788835706b20f4c141828b04c609ac1468381070a1084026814b1596034c35d86090932128c31c807f0e723c4c2ec4f118d960ca477686f31d221b747878421198a0e14027827b05120a1c5658f111a1e046401985651e261ce433f84a30c72140435d4f138bce179405c4f118de6041406785650d76182431c86350e72177c38b4f0f8d960ca47768a691e1b30840f58cc49d1f2cc470e86cb0dba0d044f68e9d1de61b2c7478ebd93c6155c4f44e8f86523af41ac828304ce0e1449f81231d1d3af629188e301b21a044ed810502323af2747c4790d8a151432a89e90aba276c6fdcbab183a2d46418885696631b2c70e86dd06820e1c5a88b3111c6273c4b88a8f071a25646fd89230d22276c2ae89e89cd71b1c73583749bf70f146ea4b318d961b743798e911bf62cc438d87190096013c45e84c5071a22e455686690c661ce42ef88da9bf71b2c36e83cd078e37ec7534e2f8caa09645d68b4c9bf715745e48ea91d32307c1c680ef1b831a044b74c1f92ae242c5ddc0e90d012d4670e83870d961b741a08b510616111c2268bbb0de60f3439e85e71c5d2eee70e830b088e1b2c36e834112e20e344ac83c51c5e248c2ae869113b52d463658b510dba15143908c1f17721bec4e789ed12e219fc363838d0e7e25642df87d5127e19546e089e308f204b4297882d10a22eac4ed8bbb13d137064e786cb1b821b7260fc6cb16a21b742a28e910e7a1cec2df866b0cfe18cc60f89ed12e217f462489e31b83154c2eb89db01321a441898923040a1132624c6c708f204b46fd861a983f1b2c74886dd16621c5c1e385df1d4d2d4604888bd11c60e3437988b90e760f1c6e0867e870f1b2c2078b51009a013c1c34b51881e1b2c36e8e8f1842136460f8b51040a31242264e8f881e024c5628eed0d6a0cd439e85370295307e36586dd1792307c0498ac51dda318619a814a983f103c61084d90bce174c60f8c6096a3103c7178c2109b22d42717c08b01260c2c7474b51881e30845a88c4986260a1c04c81eb06fd2d462078c210d961b742268c49013202bc5a886b51c5a38ba5a8c6cb081e1134624844718421b745a8867f0932128c319863d0bb2154c29b85b914d20e0c1c3871706620a0c16383da9e171644413869f1afb1c4444a877510a635f2784c259069939de028847a9cb324741e4893899c311943ba885319c2381a6e9c6950e19361e31d84471cee113a670c345174d0d0670e89030d961b7472c89050de63c241a0871b0e3224042ef873d1ba61ce21a0c8f30682240242dc85b0d110d0637985fd0d961b742a288f511f215745e488fd11fe119427586c508f2361c78588e907a616b41e083d511da1c5c25588eb068a03dc1a0864305fe2d34406884f10b2137c2708a4b0f9a1bc46704f0b88f21b1427584650bfa23d445588f901ea23b41e888eb0caa2eac406884f10ae137c270882b145a28ec60e85290c36142c0eb866d0cea16245464d8788f21b1427584650de617f42a28be50a1e190c40f8717145a177c6c34f098de61b2c48185fd0dba23ec4568f0916620f1c1e6890111da23a42ae8bc911fa38cc5f288fe96631bcc36586dd0c762cc438d844f088e13142f581df08122a3c2078dd51e1612cc33487d506753c2e26286cb094618cc2dc873915221762784c6430caa1c641e588ea9cb3387436589030dba39644804e019c022eaa72cc6510bfa151447a88ab11f215745e488fd11fe11945d584eb0d8a11e4427885710a620344158a2d1476225426f84e10a5a14a430d850b1c4a075c33a8e589c3b1d2c70e89009e0f13e478286b906b13c16131826b08b93c0e1278ee09e0319443658a8904de3bfe36286cb0bfa3b9c30f812310ba0e0c44884191db33b643864e1d8e961d3470e81e29dfb147428d84610b0a38043074efb8a3a146c25f84749d3b3a744ac4ef9802200240098e929c3b1b2c77c83291c3a3b3e026804f0709387677e86db0e961d144f4847b1ace32cc194874b0e9a1d143658f011d9e194477d83d91c3a3bfc37f881b0d3e343c08c8d3513ae15344134efb8e96359c65986511d9e0ca436583b9022612ac00d86e704f6206c6e4870d07be1cd444788950a721fbc42986b7049a0a4c1cb86a50c1e119477d4f019b4212ac3738eff8e96279c328870d112a214c3a586cb17563bee4eb810502323bec00d4ecf9ace32cc3a68ef71d9d3bf6194874b0e8a1b2c12782830702106425589e91ddf1b9c7774efb9036372439a8a5c9df31d2c3a68ef49def0cbc08083589deb265c1c7896c9de725c41c7899a9de30ca436586df0dce1aec25586090832)) (q (ReplayFast.packedGroup 6 0x335c36586cd13ca07c43268907025a27bc36786bd13120c7c6c780d9022e040c4ad8eb3109a25ec734822d133a09bc13986d708522c742e1c94104b2170a214c28f17fe018c214844c9b1f1abc36c8efa8c9b1abc2b0810b1df5170e4ad84790bfa274447289b901b2042c1a689070fa21f643eb812d1d66152c4158b7f143a05945a68f1500b2193432f85c283631aac35881b092f70f84520459781ce2fca153c6630e3107c636581f113d50a862b08efa83e31b2c0f882a112b6157436586ab0d5e0a9c4f887510b4a1c5c28c84c108e90a9e3658cd70d9a2794358826306b20444483812d13de274c4e888e51372152c23c822d0aba1af435786b10d5a1944153846108c611a428c858512f6188c6c8852d105a20bc44888390e2232a4373826f1b1e12aa153c65108f217f4307884f10a620ac44a8ee485430cf40f880150aba1abc77d811b0d9600542ae8cd70d9a1b3c150838b133a1d5c10f82a70b2e168c31484e70bf217740f581ed15ae25de147844c8c530224030814f02f50a9e35785191ce217ea150c6af0aba3bec06c86cb13de1b344f284790bfa335c18b822d11ce274c4e888e513721af435886ad06921f443eb8a2d143a32a430d826f0cd63c544bb824f04b209344a082a1054a0a9c4c4897b0a32118423a8629094e12e46c88a4b149a17ec373875113e125ee2cb85a3003125de4e986ab0d5e1ab44bb861112f6165c2d1864313e20064320865d054e250278ac46904ba184a0f8c55d0d96249436689e513de274447289b919ae1b3c357884d01763c544ad83171df6036407f8907025a3acc7348bf30a960d24139827103ee07c43ec877116fe1d8c02b81649e2b1b2c426855d0d5e041477d4bf38a962fca788c9d30032005c4264d978d5e365a787cc95157a3b044264f0b880a0eac12182ac9e0711e46ef4f018152029c3474ddf905628b46ef852c9dff11942874c5988060cc41c04c0784d23162467c6d501a111ee23d804d119e01440478c069903320449b460d84aa1832779c3b109553a3e20186f91d1d3bc63288d809ddf0abc1634a899d9e2a2276cc33104fa10541c04ea18a32146c01d80cb08bd3a3e1da833116c603441c14e89879a16d438f4e81870239fe35c8538974309645d04c018796300223dc6cf09ea154c23d8db1197a39be24b85771c431da46ca8518966332d425549f3888e112418582048a2b01cc7558e2116623bd433986bf17923c445d8847910ba218c4288891102620c44f985151d02157436e8e7f0d5e39ba740c5850b4a1e2c7794e7f88f2152c2fe8de7090e13740ad852f0b7e17c430785a50ca23bca4f9c54b08ca27ca710c0731d5638844af8e811de6194474484ab07ee1b84386888f14da39fa744c0731d563bcc370895f0d8614d46d0892d15d6223c5368b311d423a22584cb0919693a060398e2118f939fe65a8b309c433aac7108ef49c5b0eec55e4e218ea23bcc1c786510a6225ba5e1c015178538761de819103852efe2fe8bbe9af7118c2348a0e96a317f42328e6316a2184a6abc47908ca17f44f9861e9a530e140f4838093e721744318a1310622ae40ab8c1c91a73a0447d45359cfe27cc4794341920a0e344b84073870e01cc3658e1d0dba0d0446985570aa63bd429a84ab0dce3bd432881e313ce275c5d588551af514d629a8419066238b2469c3870d96387436e88d30aba0d040f18073070e1b2c70e86dd11a615741a08ef50d961b742ae83291a52359c12782830702106477784aa9a530ca43658f0f020a04642108cc5070a09ec00d48d38682387436586dd0a8a0e1c03986511a5215944698d5713aa2764752847906523c0477f801504de0e1406980cb1de2386e7818d669aaf194436586dd0a8a11946ab8e9b13c22eac7858853123a225476a8d8787723b626abc4650ca21b2c36e85451c36272c76f83291e163bb449089fd1aae0f3c1dc8eb709561b9c3868d7d1c0a223c44a858509ba20ac3ba88530bee2ae430785bf02ae1a5c5a24d5792422af41ab8ec11aad34a678885151c362cc64cc838f12dd0e1e03986cb1c3a1b742a28341070e1944598855d1792388469488d31b0e272c4df8e1b1385234e46f88d31c36235a710cea91d32386c4ab838d12dd386e5d586c50d0211e442781571c3534a61e183c5075e12ac3738d29123a2434490891b025a11e427586c5063e17f441b4d298dce19443868651112a34a44b489d5126e27644d288d1137a3882694c8530eea11940748e069663271c753896d13ce236c3ea893b166234a42554b31875e10245984d298d8e1b9c18f8d28847f0c7c2fe86c704e20a5c129861f047e217241bc52d106220da318c66d053618c2710c479063e1b9c2fe86c70ca2223c44a8a2d1496214c30f861b1d46183c138866d04b6118c6c84d298bfa23644e289ad0ca21c34770888f112a094c12d8a2d1496214c5d5860f13ae118c54889df08f234a46c84b318c76111a50ac44f088e1044102416189d616440748bce80e71b2c70e86dd0a8a0d045988e8f00e639fc50a8f111e2a26644af86c508f204b44cb855d0a2a11943408c1d02c2388278aca151e221b2c36e838f12de3b0c5dd89690aba3bd2788c995071e25aa50ac6cb0dba155c77a451592d20e3c4c9407f8de61cf439c82f31e2101ce3798e1d0d961b741a080730a2a) (ReplayFast.packedGroup 6 0x111279dc01305823cec56482e51e7a079418780989e8323644d689c513d627a456789de9e7f13d42a981b29e7b0a94009800d13560ef40e089310b620062320c31717810b061528013001a26ac1de833700f601d400c8ad3164a181c498870103ca222c2138e1705e60b043204f3b854a004c00689ab077a0cdc1308c1518da01ec00c86071262385c0f280989703004c00689ab077a1be42d9871d1493199433180188db31abc36c81b28743099452442459956255a0cac2e5032a109a0d9cf3b054a004c00689ab077a3bec12285190b6206cc4988018848b0a941de83370026003423a84c1097e130c5c082c9048a2b24172819503820e840f286bb0d9e1b2c2134f3b854a004c00689ab077a2c642d88519098209845c04f39943e0d3a79bc6510c2d2be607381f915f13cd63a286f31e671c64262871a9e631d2c4a04f2f91ca1d2c46c4f2d933a1d2c4cb4f2b92e61d2c4b64f2987ee31ba60dc49918353c9e501889116760d22792c32b06ad2a2e24c8a8a963703c44d349ab877a064c38189ab163518360778daf0c1a0d2a75fc19d1d7d2636204898c9e4710141d14abf8ce62afa790c5ad0ee61c6a78fc4e90a193326664871a8a8739dc2a14f1d84ae269a78dc19303813c6618c8f089e2f01e41664d31865a34c2788c65d1ddb11946be49318e0224c2775c2a305851eb63818193074d1e6e31b87ac826f0ea43cd81369dcb1644275854717991c166948381049a0bac212449f9a1e128424f87049d671d5c2ae8a94986330c40ff4eb1848222023eec7dd06dd3a8633786709aaf325455e8ec1110129761ef83e10e7a1bfc255414989ea29746fc81eb1df6002c0a4489d8d8622724dbc193136d341e5dc859d0e2d120e362848287fb1b0c1fe46719a0e19c2578c0e915e131462768c50967311c459c46fd8d8a355a259c6fd096520461c688108273004409c4dc980263722623c013188d3a2e1c88cfe864703741914a7989ea29e2713c6ff0df61bf46424d1b8606389a1feccfd07f904ce27881328ce3134468d415b89a619c20acc15b02b1314634f8c50967300dc59c4b1d8d8a2c726abc54b1aad35ee2288d7a8b071a642c14c498a963122259c4a30965388e2698e22824f0114093402187220082619c4d1186525ee1c5897a9bbf1b146ef4b518a962d42731c6b71d41372600a8dc89b5b0ef46d64d9188aa36426b7cc771add34fe4e88d3e99b70e4466d4cf7922e33da65ec6d519792c6619b8b18958f3b3c5634bc380262f0a52dc38d14b535e62a38e62994b1b946bc432386463292603c30f180d380e3618e8a9b2f1b4c776451582a214525d4c6d5175129161e48a44911302244444d718abe365a69bcd371ae1354608b8d509a2f042468b4c8d926a3232642c97d1909227e261889e99af0ef40e281bf00f2064442646d793a6003c78841f1878a3c3a0a6ccd703e21b5c365814d13ba1b344f2854916a227ba6e8cbc10fce1ee2578c5911ba11b5e36586d712b6093c57846d783e21b2c0a689dd0d9a27944f78cd708ca15242758b89103e20ac73141f18d96241c0a689dd1c06256c36689e513de274447289b919ae1af436b86d908f2151c2fe8b1d08ca096412e8255128207c44f8865117562f94406884f0906038c2708a2d02621d8c4fb877083e31b2c0a689dd08ca1b344f285471c06256c0f884eb13de390c1ea83bf124a262407a8b031471390e23286ab0e321c6c321858519aa2eaa701c6cb120e05344ee86cd13ca27bc35e86d91c06093c58e4e038d962bc636689e5029a27744f786b106b203645784ba38bfa13ac23c854708ca187c721850e95e317f45f286550ca2250457889f0963b151c23c84eb0bfa1194309884f10ae20ac4098a3b0a5a121c287812300a603640bc4429821a09ac1ac41f18d9607c44ad86cb0d9a27940a689dd0a8e13ac4f78cd70d7a1ac42fe84650852207c4278eeb0a1d07c63658cd7029a277436689e509d627bc35e854703e217f4214881f109e143c326c3450c2510a623c882b145a14b41b28ca883e31b2c0a6846513b90536365814d085207c475889070b2f158432641f18db21b2c214895b029a007436689e513de335c35e864d120e04b40f880d90b2e28a44158915025a23944dc84790a9639a4138852f0a5a076427884f30ebe39e22cbc95b062e1f441a441f18d96053432689070d5e147428d846100621b2c4f78cd70d9a2794734827104de152c096842912b60c5c0f885fd029a00744e888e513721af4357829109062e8c307830d0ca226744f885b314fe24946618596890711e4427885710563c0c409852d0cda120c26f8d908c9b002c36686cf0d5e043c2e1c05f1bba053e4ff814e885307c40a68119150d07c60a6826b0d961abc0a6803d007214742b08907049e09a458e894083630aa41d5414d83e21b2c32689070852170c12781b1029a250458e8d8f87723c3a0a6c6cd0d9e1b2c35586af0d6209841de884d032236ac06b81e902992c7636589ef19ae1b3c759895b062e0d1c3eb8a1d174106c62e1824f0852335c36586cd13ca07c43268907025a1b3c35e80d9022e040c4ad8eb3109a0c5c1a582430fa206c45148e028b8710a436581f10c9a241c4f786cd13ca335c36786bd0d621ab46c781170206256c759884d062e39a4116826f04e6093415285c28853)))) (q (q (q (ReplayFast.packedGroup 6 0x25f224dc49b1396136e1278097132234741ff86e71dc1126e04b899116b625f44e5849b06aa136c4e98e11070e270c4b38bcb138d136e04b8991078624d404a874d0f763d141ef896701870c7c36385fd0dce194446584cb0e1a3b84447889504a628a43f78a4b10a60dbc1cc83970c1e030c2b9829b1af5126e4e5809713222d6c4be84d909b61ad41948967070e274c3a68738870f1b9c3288b4b07ee387a04ac9cb070e19cc35f86e1012a025c4c886511a3a2d2c127888f16b628b4536897d18c632ac1fb826f07be259c3678d9a870f025c1c38990812b025c4c88095070f274c1c3874d0a82271a04acf6f012e264404a83df093609bc1b189670d9e0dfc1c08335138e1d5c736854102951eee26c84db0e9a1cfa24dc9cb012e264424d88fb1d2e271c7368eb313861bf44df449b812e26444e387570a810ffe4e9814d1c4d025e04b893505fe10ac1ff89cb0db23a444e9409793960ffc4b380971b4225f41f086e7063e1944386888f0fde0e5c1cc889510a60ac419e899f119617f475186c70c1e292c0148231018e097e00387bb04bd0ffe04b849b093a136424984db06520ffc6428c5b13a61b3c6d0893505fe3dca423c2ff0cb2362226bc06305210ffe7a386510e1a2254429888f14da025c7b889cb0bfa33c430789d307fe135c23289be89af135c26c8db10222041408c8dc9108d3dc64e58f471c36025a7b6c24f1acd025e04b89ca96af11e429448d38ade317204bc94f012e25f437386510e1a226c40388d31ee2136426d89c70e961cfc7b683df16ad3d9617d8e3691a73dc44a7809712fa0c64373842b0e0e126c249838b11a6259c7b289c30d8a19442fe870d111e2254525885309d213ac30789bf08c238ec2b0874b1dfa146408585ba9ee3025c4be89d31eee33c204bc09713a63dc41ef83ed12ce0cc44e989cb0d7e19cc3288b4b111e28b43678d4918c53dde54e89d29eeb22443d34f71812e3dc27b9cedd13953dc64e98f6f8ca21b845a5888f14da32ac4e54f6d89aa13642fc85f70a8a158c2ae858511f62fe44df4f5f845e288a04bc4db09b2316c04b4e919ebe3a4204bc42b07fe3d7c04b43ff8e4205321fec3ff07f93dae32b85930e25389e24e849b0926321426c84db1c4e10243a14f6984623242785cf0b074d233e1c088cf06fd3d9e108844496372c6c1a74f6589ae13642ad8c409ec713e422e4f6181b2359a7afc74b138d3d76086835c9e9f12742498ce307a61ad464a871f06aa3d3c3344d7788ca35da7adc8230e153d660848bea9d23274c0a680968a83158c2a04097812e025426c84db0e7e3a4437f84229eaf048c2974f558daa2e2a7a9c3bb06ad3c5e1348f169ea3099c1ae4f29863e3ca27a7c26504da211a6ceccb31b3a344a7a6c8910e19399e3688e669e8b136426d8f449e9716942f84541843e15027a4c85117552b9e2fe847915ce2eaa7a3c49b093a136424984db0dce1b846428c5b13a53d16207873e98df0e2c18b83ed18dd3d0e1178d7a9e7f07e45ef4e178d9a2e5266ccb5514662d2a155ca1f169d06be19b8e170df20f041558cd9092612744c887530e321c6c33482a5061a0eac0d7844e99b3004c66c86f907823cf44cb4cd98ea63752155ce1705561be41e08f3d138e336279ec7510b5a1c6a66cc1b31e7e279c4d0c67312aa24ec303c2ff1e750aae70b86f90a6606cc1554533829a136c26c89d30e8a1ce2155c42b1c2e0f0437c8f3f066e14cc49e89571d6e27bc12c87451e6a1c6433482ab0f3626841ef896f0716336455f4533829a385c1e086f91e7e0cdc00a8f3d0c0e14cc4ad89411e830c5c1c58b3f9742096459f4f3d84f63cf2303c14d07821be419b801512e614ce3a28f3503561c6438d86690b42181c31986bb0e72140429986dc9e7b05341e086f91e7e0cdc009838107be10644ad89d312822a9c17f8ba10caa096442c8853100e1f3443982b705760a4c03283ab03263cf4126842b086a1a4c21c8bb509ba07bc483828b0e813cf630386d7174a3cca70bce171e7a266a70bc9ed1e7e25644e781b3127e2e8442c87db04b20cdc2158abf12e21b3c13d83810832385a79fc3b91579385e4cd82ff0caa27c43398e169e7b273c0098dd50eae27a26eac3b31baa2b4c4f94f3b8caa385e345887116f721445d04abf862e0e2c1a34aa79a523b6404c4931886a28cc575437383aa058a160cabf169906ce49883bd00260a941608373182a2b2413081b30596063c5bd49ab954e286a1b9c3bd054a0b041b983a292630ef4009800d13560a94160801912620dce0c781b286d70dcc34d836a96db1f5c5048a1d112a2db262cc8a10e511f4e3e98162989b1b044a94611912a1a94429861098331b3c62c4b819452048c44e4b7b898a070258cca2d14da2ebc675847718992c5e60c872a93471b3c5bd42c1802600344d583bd00f60b0458c46d98ce63b420d9c013182a0c3c58b41ab8df229f20cac2a5077a0cdc00981950aba06cc35b86b3074a0eac16081e504c230541878e170131065619b82a5077a06ac2b081b30d660e941d581e505820a941de8013182a311c1878b25032906ae1de8013001a26ac79d8b19189e0cdc36c8f3f054a0e8c06886b3031e06ac37f8b81132e268c1c189eb12da0fb47a049a39e760ef4009800d13562c6403d82f5182906ae5de89a30356) (ReplayFast.packedGroup 6 0x3efe33282cc9f7b24fc1e489229f5f003c00c8fae9f770b843ca49c3894a270a7dcc75517793ede32c8bc497cf2f9c3864fb58dfe36aa2dbc4bf0b6d3ece10d820901313ec63328c889ca727c435f89ec9807175427d447b88f6300c66f8c751ca53ebe00b887e9f5b0fa47d5c2fb08693ea6107809881f302fc07c4fa3877e1c62728c93b0cc63de26e1c6f31b85323e2d98e5088f7300c35e8c8f1f46323c23d8c7512013e8e73b8e0a989702645658c4a991f11ec34b86950d7a3e8c6ca85630e9636f45188c8f1c4e19442328ada9f4f3b3c5658ac69c17156c70586dc9f4b0f7c33585bf0e7d3e8e47f86c512053e862ec87429f2329cc3864c039f2226464c88c029f3f2674361895e980b301436186c112d53e7602f857502f22b2401c82909f231af47ce8f910bd23d2a6fece77175117a62b181410dba39dc5d4853b0d7217a46fe89a29f3b1af47a58f910ab63e6e0a08e7718713e4623d8f909f33338444a4f97933a1b044ca4f959ab21e2a7c9c10b0b66303c4454f4b9e961afc36089e09f23241c7c7c6bf12053e3637987470e713e2e2d085b519812b061e68ac09f130a4c1614f87943e18522d7c5af1ef13e1620c8331071108a613e809883bb06fc0e181dd015e08a27c1c3c1074d38d619a8e349f03003c00b801910d53de600b800f0032006a589c0170032003c43444718b6211c255bc331162506d63a381b48aa32db41a341b58de6173c27a85510b4a29e455b803b0e3617d406581b502353a5e065811a9b371bfc19886ba94bf155c6cd49b7809a014429f469993aa1b244b4447b88f6054435e8a5f0dba3a5c7bb8699179201cc7bc469988f605447c086bd14be1b747bb8e270d321a6c4db4f8180e63d2a7bfc04d009e0dfa7becbab15a2126a53ecbb914f93dee529849a9ef31a6434d89d7129e126c4eb4f778d7a154c5db8d949d2f27ac4f785571d2d3dce5d589e69edf275c2d6891a9e9f27ac2d689249e5b1c6c33185a11161375e7a38f2c94bf297c0a880731e9e11ec34a869b1bae3dbc54b4dd782a2297c7a7874b00e61a5c34d8d950aa613d43288dd694bf11ec52f8f719e8e267252fcf4f08f61a5434d839114be27747b7cc9d188f28246234a5f88f63d3c1c8842b0e0e1a5c34d87590aba27bc362865113ca374c27a8a5e9e9f11ec5d24f4b93ca1b144f74f478eae1d344f54f4584de0f7c1bf4e978d8a27925d2ce97174a27c274bc7450e9627a2748c0d1074d394e4f386c712d9392e72982d7072d389e4ec8d538d8a275224dc54d0935337e66f8d529c3f16944cf4df3923a1b144904dd79ba6297e77e889b01b2297a6eac54b13c1366e2e785389b2b279c6c4c6c513bd337e3638cde9aa725bc36489e0991f323c4f14cef92721b1449e4cdf8d8a25aa647c6c513d9052627a81490a7d321619c801a988f22543d3402d805a3752553c02d154d06ce01681b2984700b46114a49805a292250ac02d142906560168194987f00b46eb49f3805a27ca19dc02d06752b060168ac08fab00b43ea463b805a18ea61cc02d1be508160168204984f00b466f4be3805a354a5dec02d19dd003e016800e802f00b400b4b8b805a323a576c02d15d904e60168138964b00b45de4b05805a30fa57fc02d188d0066016801895e700b46134ac9805a2b22565c02d15952b4e0168b24951f00b45474ac7805a2c12526c02d158d28fe0168a4c944300b451f49fd805a2bfa445c02d1115274e0168ad2813300b404c49cf805a27f24e5ca21068d066e0dd81c50af6066a238c11508e214824e3c02d185e005c00784a51a1d270e0168c3b15da003c68749b78a9a26dc64e49bf84aa224a4dbca53093506ae1e081aa8077146401d851a933f146428d8af31b29264636186bf12dd25f650e860e88f71afc23d86c113c2155c4f3496785fe2bf464e447b88f61afc34c86970d7a27644be84cb13da19442a6896692fb1afc4f34967893611945f1447b8d7e1b0c4b7847b0d7e1b044f084f50e4239dc6d88a910aee178465e447b8d7e1b0c4b786bf0d8227843b480d9067a1a6c23d8eb31dbe2a443a889ed0ca20d2451e8b4a88f71af439086bf0d8211ec4f0422b84560d1a27dc4fb136d253e5298c9c92331be438e48fb8b6616742d78c828a67278c3b489da89b30f9c21b44d586620e1224dc465171100b601689cf09aa13644e38751093626fc2ae8f4a8937272c29989c7093623ec01689cf0ea22eec340891901de16b47a7894e893700b44e787510936135426c85630be2272c2c285a508f226fc5d784650a8e13ac72549358ea22f22465c6890f773d244384533805a273c4e185330ea2271a2a0c3bf059914ce5e489c689b71d4c1da871889971d4436e449d8ea60ed460c8403050e111a24dc02d139e274c379853289271efc66643ff8daa0cc45c54387860610f2061c2111871025e1358f5c812b2ec45178baa805b00b44e5408d825a2042016c09713220e1c4a7849b13a61d347a289670d8e1eec1ef83ff0dce0c6424e84930e0e199c3288095011a3b8438680c3049e223c44a893514521fbc429830d06da0e5c5d5826f052626fc14882c71c8e00b4031449b8bfa194404b88cb09961b845a586bf0ce6347436c888f1b0209645168a6d015622fc6758cab03b20c121c3c0971322126c0a686cf1396259c26d838716b6)) (q (ReplayFast.packedGroup 6 0x2d44b6899707160c5c4eb855b13be13ac2a283ed11b226b44e28171123e03d46d28ffd17f60d24097813103f6163c3e887d9141228a451d880318de143c21a82d108ce319c6f08239149505c605a899712da0f048038427036605c2803c3ed12760e2c710c9f5100226ce50190068eb303d4618417182e2006a2aac6b10d5e3f220dbc759146104f6088855509ea147428d813d097e38840db85bb0aee26ca710c4f50a3a0d741ab8a6f157a09ac35889b708b126863ac8a90885304444d0842909f23f224d9c9b31c4239dc73f4e21934210a24d9c0111365176e0f085da827b04440be81770096017c4d0813d20252c6e73b84f50d9a36c453a81eb0bb6125c2ce8e208eb71e1c3b8875b1635406e2ad86cd0eb21b7280ccabd012e2abc43e45b792a62af404b8aaf10d511ce4ac8abd012e2abc4404171820e16dc0b88472a02f0bfc32a8ce6a01f0bfc72ac6551ca93ff61c58ffc841f09a4107500784b22afa239c10708e52c0e117827688df03dc2378b031b5d16de02f82690b6d3f8607190069b5f03dc6d74d55957a2abc4428fe71eb911ce134805f00f200fc00484730b6d29660718d5488e73f84239830714b13efe26984d10e5927fe36684fd027a39dc29f420f87aa017c083807913fe05f401f820f01320c1c7df8472936704f44d94eeb860e3baa7edc0fd10f91e66131826b10f904d63cc81349b77247c69a8c951fb60d7258bca2914da2c5c48a4c8f9b761caa0cac195077a1ae435984f709f211741d284710552003a635c3a5201e0eaa5f7cc8f0df20f042d9871d09822fbc27b8c6b0cc6129280ac4c10cd131ae5f78c6b032a109c27b845d0cca198c0075013865a116226cc67309b140467118de10e51403e0f28198a01b3d4c1d2835501fa0434805c24310f937ae0848deaa0130f4c1ea8926884f1be41e080fb067206446d583ab05520a8c21381bb037e01ec2d0801683630ce40c881b1002d3b36084832b1d99401e2778bfa9ffb03d47e6c9ab086d3f0e136835a9cff1ac473f417581f605d22d7c59d0b5d3e6e0cf850a9f2703d450d4f63946e1e2a01bc03708e905d619c81749e0b0cac7a94175827a05d2213c1df084d02a60548c30954f093c3094a678656299a4bec8250d3a25f22dbc0791f9915ee03c81c5037600fc2bd85b6954b0fb41f3895c82eb13f47e140b593d605d405a8329044e1b3c73b86dd1ffa1d646f889e713ae277c49d8bb10caa21744288f72844f0ca44d082270851268602f804b02220d641318f631df5150606c8b98885304440bc8359085201341318f0508b2147226cca2d14da187434e8cea844f03f409d8178816b265c0ba86cf09aa279c7cd89df016a01841448bb110be228c678898306622a9a05ac1751f36277c4aa86cf13ce13541138e3b0eb22ec44d0885f114633c44c18aff09b202d400d813b154902d608789ff016913661df86f91f25089e4eb8f9b13be1b3c4f38547163a2ec43b6886501b20d1440384d901ea247a05ac6730bfa043c134817d044e02d40578c07007e09bc2308c6310ba217c42888a30c1e33c432185410955401619a801a89b3236c4ff817d03de083c26c80991db2260a801c10f003540064488ae28c0f19cc3034bef82162fba26ac04d009e023c0488f7f09aa10924e5c6a10d3a272a24fc3b704da099477d84f9093d3d5e1278b1c9e8b20ac7ab8f449fff0efc4934c6b821631aa7fec6cf028230e222dc0fd021a116a126c29304993fee2c085009ff30edc49f4fdd831e3f727cdc6d51f353fde1dd835481631b540a0817902ee02c45264c6b8b660f54635871c9fdf2f444004e358d7238d45d4417582ea27aa405c80b090d364e1308291060e2b861878098905f2e844a041758ab61b3c2b089e713be275c4178ad902ea364c1378ae11fde359a570c24f0bfa11945708bbe82eb279c2ad89df0ac2275c2a2895502ea03643b64fcb90de1a2a0bac56113ae279c417855b13be15140ba891f15bb03d43b6c4eb17622174232876c905f156c4ef84790ac2275c2a28123183a20bc41c8bb082eb1b3c56e83351f9605d41c24add8d9e15844eb855b13be13ac4f38add13063fd637683191fe717f4588cbb110721aa20bac28902e92b767ef833116222b7420b8ecf01313fc6131826b00353fbe07e810d00353fae0838fea9fc33f7c7f04fed8ebe1ef413a4f4594da3d127f5c0fb00353fa6131826b10ed3f9e131826b11093f9608683589e8b20ac51685290d3e1a8c3958f450c3d3f8e02f81071fbe05d47f0c20301312b761988fdf159a3dfc1bf82290706080c0c78add0d5605d41d683bd00be12846d34fdf80c2083c0ba4fa984063ea2114cf7f04520dfa66ac69d0e46187262cc5fd08ca335430946798c0619e43c88c589f471be47d14bd19406284c5e84fdd840606ea616c011032230b404c419b833607940dd4fdb84da006a53ec3d514f903e601380f88317062c0644fd983e607ec3b84fd7808a012460e88d496372c6c1a34fd58df21c620d0c6551936216442b88070f9a28ec21c82bb0342143a7e5c1711f953f4e07d810711013f460c881ba9f9f05fc0f781ba9f9b071401f85b508e53f2e1078a4c9f930d641358efa9943167c2d88ca09f8f277436089d49f8b041408c8d0e989b11ec626895a9b7f39dc6df4fc38322035a7e0c2591275) (ReplayFast.packedGroup 6 0x3fda699c3ed12e134661dc8d569a2f0f3c1aa8357192a00e41328880962b00e47584137808a04da532cda1157a35b216ac2d105aa2992530c3b91a2632cc1208d1689fb13f40a2853c907f044c44045c794c22c5468c81f91a3e171c77a83291be224ec4f382ff08721ffc4008a6d0f9232d425583bb1b5d171e58b82ff03f210dc3ff8a6d0fde28a4699896d107e0eec2e3483f83f210dc40087c90ffe29b43f78a291b5e171e4c186ed063e3ca467a8b431e7e33c467c83990e560a5c0c382770b8e20fc3e04daf8df20cac78283551fe203341d5865505260ada58bc93b1b42260c3768ce5162e1ffa699cb471276279c17f8caf086612ac40083bb10a232cc32a8eca9a3f0f7c1f683e712da12ac19486f907763b145f083a49a332c5448f8cdb87a6325e55e8ec1192d321e1948abd1a6a0d5a637cd1917b92f8668980cd17c12fbe55e8d6a97c31b3c65984d50072090c6874bd7957a0d741ab826b04ce0cbc4244bd194262f725c9c01f1bdd2df638d86f9190d2d1e1948df096832d1c0b34b15832e255227dc5a109f5298609e890094b3098c135887e93870f7c1f683e711de12ac367832914d20e041dd8f5306aa032c120803910fd065e0cb8996937f195c711491985ba187241dc665193d1e2637c8b14832f065c4eb42bf923e330c2c88f62832f065c09e82bf09561bb41f3890119b63a2c0fe81f50fa228244e289ad11b227a4536889515c633e4699858720210afe0cb82bf07be0fb44f4896d0d9e0cc41c089e70ca209bc707463f94063c9c1a485871a3d0afe0cb89e90dc238644f3419793ae04f448082bf032d16e627684ef03110afe2dc83bf07aa260c1f382be8b730e4449d82ff0b7212ac1e0891f04b22be22dcc3911d160f9c504880313e9165638d8f330b71159e257856f0b29065e09e8901032e0f7c1f683e712da12ac19886f9074e0e940bf82930ace268448f8cc30a9a1b3c077839111b226b44e2863f0f3e2e4a31fc0ef0f62280c5e881a5193a2d942c285890b1e009435086a506360c7438e87630c861e222b3c93b05fe15341f384ab0df20f7c1f6896d066224ec1d286cf01de0e4446c89ad138a159c400843d03fa33342c187d91476270c37c83a50f3618fc48c86bb0b0a3c7a2c1cc9d1e3a2d922b3ca0304b22d920cbc13d12020afc0cb89831d161f445368cb513cd0afe1c88cc31c521ffc4008a6d1406327435089be832f15340ce86f907221c1c2c1893b0f720afc40087df10ba1e7c4508196857f067407788d9135a1c1c5018a1317a232745b286a706360c741278b89095e0afc01485670ec620ec2ca458381de0e4417f89f50ffe20045368a03142632743538b411d4229820cbc91f0df21ee41c888db14b225b444e81250252160c0f78b7d0b42064c5f081970e39160e18b86f901de0e4446c89ad138a379421d830316fa159c2d081930b0640442578d9918d220a43ed8bd696fb1be40d988db16f9296648f86f90f7206cc077839111b60cc4445807514b207bc5f08b7d9ef206c415f826909410afe37c81b311b63de40d88b7d00f212820cbc079057e065a5f0c5a11e352966367816302460e141378c6513cd1e263c488188b7330bc2dc47898cde1e224e1cda70701268637c87b903661b3c1988c3d1f06064c4e148f78d420d323dcc5b50cca1c7233cc31d1fc119c634f86e90ce1115622a8451134a2e2447a461982123a5209ec13d13d5170e55e8aaf1dae3d74426452781c636d452c41b795562afa0b8c38b086a10dc47b80a705a23d7a09ec0b511b605c433c81b712aa044409e8f070ac2170c7e441b78cf205c44f486e1132e02d44b68317071615844d089e713be149c3e8888f1c721abc0db452787161b841f68a2914da186448a8527182119e60b889e90dc2265c05a896d07da275c33c89550f72223c58bca6d137f32ac4f347b9a0261e2c5a585910cb234e233cc0b512da265c0b889e913ae23644d689c50f7219e41c583170dc20fb446c89ad138a13a427584ed09de277c3668b170fa2223c7128daf157e26fc5a547b991b226b44e2855b13be13ac33cc9e707161b8418b83ed0cf218643e8888f157e286c5a5878b004e038c2c3858d11262f8411787b90fce31ba30cc31707da28a45368a4b18de18643944171816a05c45f789550ac22c6c21485c391b60444783832f065a170c00d4bef82e2265c05a896d07da23644d689c50716158458d89e713be11e421387d10ffe27d449d8bb11bc2217c48f88a317de33c44c14de1871610d421b8fad014e1d660f9875a884f19cc5168a6d1bed05c64cb80b512da0fb44f3817112aa4074809898307a21bb4807893a82e302d44f389d7132e25b41f688d9138a054418b838b02e2260c107c6ed19e232bc454830305f6201c3ed87f5086e0d246a7875882e302d44b6899707160c5c4eb833d02e2279c33983ed11b226b44e2820f123e03d46d28ffd0692048c0f781fb03e61f443ec8a0902ee15d45368a3b100604843948fad13fe1a7c6f089df0a8e12ba107c9e7132e25b41078f411275083e38381af11b6109c107801a82e302d44b6855b13be05c44aa901d1306275c27586ed063e401a80fc32f01fa0d62809cabd2025407671683bb2027025c557801a82e302d480981711305404e376896d062e275c2ad89df09d6401e7f989e682e3))) (q (q (ReplayFast.packedGroup 6 0x318c4fb8cad0c8a194c1b08271130e1e4c5a184ed0ed5188619e85630b6e278454f86b1158621bc3108a6d07762cc2561c6730c9a18846f88938953f132c3104a67853200140ee842b11de14d44818a9f15861b3447f84eb0a8e11e453386e10dda241447887510776390a561c4cb05d2241254fc5450aae23fc23c8427109e299c37086ed120a23c46d08d5711d6093c64d4a679956384c453836514c320c460e49c380c205f2326c2ff1bb1188617489e28a1f1a7451686211e8913fe2fe84650c9a2e62160ca2d0bfa32a45ea8a4a853313fc16081dd0d9e158c26587ed0a1e25644f6829913c51fb636785e88a1f13fc174895713c219442a38f99169513fe16084ff0a1d1fae3708a4f15d6248449e88490c31143e0ee845b88561c8422d86cf0ac6132c4f089ed0dc21e5c7b687228347216442b8807147610e428781a30a151e6650e8c9a8f2f03640848ee512411d062c88d59149d1c8e23286511b063cda32bc2631101116e19485590daa0504058865715b2116a2e3c1fb0b8d195e19485590daa05040588ba909aa2b6408680fd08b91886391861a8b8f0bf421c453184ce186227fc2c103ba1b3c2b184cb0bd20ba44f18b1d0a8e093c7b0876c89c7163440b43dd88a6115c30d439389d6151c5ab42c1800a077436782c111da0e4c482875109962f242a2890311fe11e42fe84650eda109c1a28a9e8727240c174c6510a610b061af800503ba0cf419483930fd6240c16089050ea237c45e488eb11fe195404a42c191f223d43708cab0a62228432b86471122205c15fc5870e1d08ee01c80cb023902ee5338d571e0a033c01c845c800b077421583ed000a02ec11d8535128625c42b18751179225bc4b582998a8e2c741a2876c847702ec1f384ab07be0cc414c81dd0d9e158c1c183810996048c0a0826f13c608ec4f6429983ba2414367875107060e045e4812304de240c11d88fe817710b41f680bb0db225ba0b5c651175502ee002816b017508ee339818482d70f9c255833107be10b40ee86cf0ac605ac1c183810276090411d8039026508ee367823a82d70f7c1f381dd09561b3c2b18331057e04cc1f384ab06620f7c3678383027e04ec1c08f7f085a0a640b58707020e00cc5b582e901320b046d3830f059a1d0427186668583128c3808c34857f0f9c255833107be1b3c0ee856302660f7c1f384ab06621b3c1c1813f02763dfc3708707085a140c215816b057e0f740908033158e2c143a084dd1c090afe1f384ab06620f7c3678383027610b40838299903608ee76e8868817710b41f388f106621b3c76e8902800b0fb41ef800501762a94477897106560eec37c900c81770f7c05d832909fd02ee00283e707be02ec19484ab0d9e29a46598d6707760e0409d810d04f622020c2c54708f230746e28620818b195416040bb91e224141dd8cb2800b0afc21683ed03ba1b844e18005154a22ec4b28961018a093c3cc80bb01fa2bac32e889b15861f3403282b7030a24341dc82131fa1061637083f107de1644034806b00ce33343b18601053208ec54684ed14ad03162178aa506560d6437083ed154a3b3448685910e1e226c3da896112ca22ec1f883ef01b2043407e81a7035221f4034806b00ce08b4666876309de06140628a8d0bfe295a002c3df07ce00142e384aa800b270c1ef81dd000a0d4c3cb47e984d6219a3cbc3290d9e158c099400587ce12ac1dc800482673dfc5638061043a05f2002c9c30dc20afc19e842f07e20fb41f383df14d2359c0a080d914c216443878393111e226c3f587e90fda29b43da87ab0f2e33f40d481a700ce3334024800511aa04cc0c64a618cb214c449049c394c2093c37083e711e2140c15f89c3077223a42c8870f112a214c64d4a618dc20f9c4788503057e270c1dc88e90b221c3c44d87b514c12c562b984ef031929862c883ed11de23e4455833d085e359c06c81a900ce33343f6839293870f9c47883ed11de0f7c659832b0d9e29a46898381019600e4530811c857f0f9c1ef81dd057e270c58b8b15195a261c1e8892a995b0eec7fc4b1787da2a944b889291aae3c1457d826d1fb52c561948aaf0d9e32cc68985630702132c58a49c39386241215fc3ed07ce0afc58b8cad154a0edc4944cad87ce12ac1ef83b7077224243708a69027632b44248d66995b050449c80d91dc92c5e47883b711d50afe1f683e707be0afa424c26704c609ac42442bf89560cac1ab835500720afc55785c710fa099449445c786560d5427fc6cf05060e0215fc03911de23ac5348265019621fa0eec7210856140c0cb895503ba04f4480872108560afc17f84ff13d2347c1dd83d30956330c3768cac89ff19645a5889510a63dca15fc54d127634e41e883b713d212ac2328d5c83bb1c842158503032e255409e81dd057e27a42e3824f0856240427f8d5709560bfc65789e689ff32cc77a42bf89fe0774390842b0a06065c4aa813d12021b8458b8c97057d2c5e480842b1dea321c0fc8db289ff1c842158503032e25541ef83e707da260c4b6832b1bc10776390842b0a06065c4aa893b04ce04f44808abd1b4232cc6dd8515154a2c5a06bc1fd0f0d01ee0c881dd1c3a035c03d86b309fe06c26f0ccb30d9e29a468983810072032c120801a9b6b0c7c2554daf92463bdc1ae8abd107f20fc4914d578656) (ReplayFast.packedGroup 6 0x6145ea895913da320c4e689b511c200143398607127e13f44b88ccb0a761834396453b8d3e00142df86711d7a278c73b849b0a762e0440f4671862e03bc2a4812d178236943ef8a130ce1332e4e689b511c2183465544fd8ce603bc47189cd136a2384367854d0d023af44f18691124606cc3068cab0e5a1b7c2df8671111613f440f8881145a301c1378c648c1b11942a680ef115222843ed8a1310a2126c3068e06990727344da88e1000a0f7c1f689710d9e0cc41c0826f13da3194432885d0fb6284c428854d09362eac306c6a70c19035e0fa80d688e70fb41f783f1128622ec4b0847297ab06143acc0690ca21b840028b4b111e226c53688070fb633f441c8729182210dc33b81cf0eb1299618b8c9c90730fbc1f8875991ba26c44ab847396ca327412e8255070f269c71b8aa3070d061600281dd08e623844da89cd120a25642b189ed0ce6181c49f81850dd61ba449146eb83663f4c10983bd02fa017c3f588808dd303d42f48829115232ac350869f0dd21bac1a48a09100610d421b830305f607cc546846b0b1e14422f4c8070fb610d421b830305f61d620c2c1dd13da0f7c1f689710d9e0cc42f483830702278c091826f030911ce03486e10ca22d2c4478a6d19fa22543ba800503ba240c46e89570ac611cc53083df07da25bc36783310bd204cc4f080d90c33151c5cc44738b2221b407a86a708b7119428840698ce619443708b4b1a3a1b646c0888f06060bec2668a2d14da31943948047045e0fb403441358f7e09d2070c0e1026a001422d89ed09560f9c37680050f4e223c44d889514da201c4078729086a10dc342854d08ca1d040ae848a88b712ac376867319e222a445088a5100e22444308ce50c9a1e9c49f892304ce0f3c6d74135826a27b419586e1018b153406241359b4219cc239819d1a320ee44238ec114c9038600281dd17aa12ac09a83e70dda0cf400281dd120627b44e488dd1362116c3288ccb16960bec0708a60826b33c44528839114219cc376800503ba17f46318327008e1bb467888a11122320c4528839175e133c43086730c9a17f442888a90fce201c1f384650ed62eac3098651049e24fc4f186190d9a17a44918caf086e25c417d81f3167a04d47ec4c838f4e24125eacda117aa3b34215847313da3adc328845b199511ce641892308e62422665c9ed19b225ba641c67307ba24fc3708c35949e2fde3288e1497ab2414475847312050316062824f0e452e0e36784ca92631c6c498871896d71bd437b8c82966316a45c1480b92a62ec423c880a95d70f4449449318cc61664641436b91d20c862d6878885fb1b3c5c842d5825a0fb4370893115d60b5417e888f0ee228a43df8bc106d60c8413b4b17873e06ea3d2c1f901d21e945274ac3839e30c2551c1f51a4d20fe4918101107d2a7e1cb8a6b846a09da533c45108ae183a530c6e1111e226c53688070e52304421a84370cee073c1818c30914f06cc0e281bf00f2064443a47eb83221fac0df48638052269a3f5c59b0b5606c60d88701002d119e2a68bf90b1a03bc397846709251e963d281628c7f07f402c8bf689272244712863e85d328cc527420f86320f9c1074157801e16ac0e24069892609d2015c06904b6015c0158cca818b0d6406c8740800b00140ee842b018a15341748e9d0ea22f2474d8edf08f21a045d8815714c2218a174c42b000a03141748ede818b10ac002851503ba03143a88b470d9e132c2a28bc906521fac6b38f0506ae093c14184ab07a60e141f38123114e278449e8eb71242119427581a0914f0f9c65a88a7114a20c44308e6115851fae21580050a2a1b3c0a881dd018a1d445e48bc3168e132c2a2832901b2331c13782831aae12ac1f387eb13c235ac75b8b9903f22a8a3f5c3e70dda32d470988a508f2218456140c5800a10ac28a87eb1ace093c1338a6713da24fc17f80c494cf1b8439147eb81b200142a6842b0a2a0ca43cb89ed0d2219cc4918d191a2e12ac49f86ed07ce405a3cbc6e10e831944232870d112a1dd44298e068c8b166400740e18ca211945278591112a1c8c3ba88530c1e1a8c300851101e6038412f87631fb236ca27fc60f1c0e1a943518f9b07310d8644a877510a60a666928510800b299c14c800506c213fc4ab85c7871625ba27fc0050532299c1b081dd0ac60ba431084cb05d218840ee87511792171c33984790ed6109c376881f109e21bc255854709d613fc3268fff1c8518864ac838b12e1171e4a9838b12d50d860ee85630856191431084eb0a8e0d8446e89b108ca1d044f684cb0d6237ac6f88921127a3adc32a81a30c1e185c6a6869d049e339c1ac867701b22e6440f8829104a29b440388610e56171c34984df18651d0623289b1139223742a384eb08561b843a0879712422b3c17f8eb70f770f3c5eb436188f207742b1867306c2109c358886f05d21dac37684ab163a19341278cad06a91dae5358caa8c8b39dc0ee85630d9a27fc265864513da1b8432884650fd6223c44a8a6d0eea214c39586170c1e16fc12786a31cfe0d6406c81090a22164449046458d9a0d82239caeb0cba38521b0c1dd0ac6132c19e867306c21b843768473095632b41eec64d0caa1eea1b0c67303ba158c265833d195622a445088a511461fd4428883910c20f7417489cd08e625c42fe864d1756)) (q (ReplayFast.packedGroup 6 0xe1a360c6c10e42264400246c18d821c8436780050d7e279c5aa8f4a954b0f7c1f68aa51d8a0cac37c83bb1aae3c141d28039019a402a06ac0d51ff52a7e00780191a1d1b06002847b0d7e1b044ab4a618ca215346bb858d039d1b06002872113220ca400286950d821c840628e528d8300143908991000a2a7c3908ac30d821afc35e8bd313c205042ad8e7714c12f4e2b184ca96ab155c2654ac3800a1c842158a9f13223d2c3f6901a953f3e3c00247858d420dba329c31f0dda2a7c794429989da1e12072c46b0ca60a62053c437086a029c561402b81ca00aa57cc04316a92b9e3628ae68c930e4457c46318c9218c25dfc6d31f4d2e8e25d84bd0e3d127e1a8849e973f3efc8084b998d923742015c46900552e4e1948be08e0b0ccc382476d8a8e1db25c0c39117a502a626680a8914f0ef445344d98d7e136258dc55316352d5604e8b9296831b1473d4b3788ae3512575c3bd18592b760048f9c956f1b147814aa78366335a318c6ef0c61298636a8c38948311ec52047eb877a1faa4d0c3c1134127fe1948de092f700247f149158d2a3352465c0131b250236364808c913b11ec4bd48398d8a2e8a408c47b10211ee61ea87b89043156c4ff43938d8a0e4a405c331166d1ede3628bbe83630ef40d847a98df23e0a3acc6d31b351ba61e28ebe8d0f0134731468388f624522d7c5a50b5d19c63658dc28c8b1b2c6de460d8da63e1229fc6d3156d149e1e38abc89b70f0c7a844c38df2136a1d0c32d074100de26180368a1f0ca469844ff8d420d22240c061052111ce071831d863a0d220a3c04d028e02621eec30303f707ec21e438783f203a40b142d586360e1a107cd031a0234b20eec1fd060610ea0dbccab0bfa39720d0c69f18dd05c65e08d751af103862a38a1b14a62e62002c1a101c206dc0ee8005041e0b540b886cd0aae39dc1ee896e82e300142a680ef08ca1cbc3cf8cd30fbe200423983ed062e204450d808d0a4e04a43ec87d7138226a451d8a1d173e09740b8447388ca001439788a1100203bc2a6833d12ca25ac5cc88290fb6327423986a10d4a10d4394868317c90b560ee8005041e1d444b78bc907da11940ee8751000a278416a85ad064212ac37689030ac6084c36e85f50d5616fc79e87170e560f5432188a106d721445ba42d58a8e272446e89b1124203d42f488291731083e232833d0ea21b3c17e86dd1792240c4e488dd136227842a280ef0e5e2e6440088290fb63a2c2558321107217a449041b783ba03840d0800508ca39dc107872f10021f7c42e882d05aa0dac6bc81b70d9a155c1ee436b88ca1cbc450879f10ba1d4467884ab06420daa1eec4650e5e1f7c0778a1b113a1f640918a3b0a7e13a424d436b81de153448686730c0e2ebc0fc892902d23e8c2408643119506de2fe89c1135225ac5aa8c65036e2274181827104ba372a16ac1a108ca00140ee80e1041e1cbc450885d01de15340a887510d9e2f245e1836b08f22e6416a850f103d0dae367860719e2319449c84ab04de3e8c37c8331070a2a2427e8cb8841f07743a8800507ba083c2b184cb179213fc2758547163a390c12c836b1fea12aa1b5c54706420efc56e8908841f1d4445588f511f223bc10783ed09561ba41b544ff8ea2270446a89a912d6083c1f684ab0dd2109e190891c87bb1d4436782fd0dba2f2445588f90a8a23fc107876d095603d41b541a181c20f740d041a38a9a07e40748821173106860ee80050346255c232854d02a207743a880051792272446e89b113c213ac213896f07da04b40d084ab0dda0c7c59e860d1b521f7c3f28a290fc218042e28a1316fe1ffc4518b9919f2396c06b8b410f0d06863a88bc913c213ac232842b064236846ab89211d6e24f412781a0884f10ac3678b470a763adc49e8655084e12ac37684350ffe200440187ef142621446af84ff196d109e1948d571ea60a0c66341a38ea210ac4ab8bc91206278417e8b9109d611942a3896f0d620fb46f88deb127a3adc4908b550346200464d8a13049e2e6406c8a8687bb03841ee84268c1b0c7c6e8454187a63cf21eec1dd0ea22f241ee44fd8c6a18221eec4fd000a07741ee854d0c1a15040968d7916a220cc12787e71aae2cf425545418a9a3b0c074876c87bb1d444a9867307ba24e46f883d115f62cc435a832f0e321c6c43586630c8913f60ee87510d9e1b742a284fd0a82183623c84eb08ca202c5d8876d02aa3ba22a0c4790b6e1bb428784ab103e150478245b789d6119436785fd05aa07fc06c884f154e359a29dc3290d9e0f7c1f3838109560a0c6ab44fd92a619cc5a3853a884f07740708751179203842db81dd09fa151c23c860d07da11942fe80050ce6109c6f387ff109e2d543438baa8c1b23bc4a1867320320f7457545b791fe254c2db867307a214ee1ee893889fb1d4417e88ed0ce62d1c1ee88ea85ab13ac5cc81ff103d0b0632e82d503ea37fa0ffc4791056303416041cf8a9a1194703860f01ba03b46a241858dc219445a5888f14da33f444d88dd136225bc1f685e914c103860708185095600140e7875912b233fc3e88a6d19e227b20e7c005039e23844e68959041e27b20e7c3e70dda001432880690e1a223c44d87ef14da201c3ed8c11086a10dc0e7830312ae28e418c80e301ea0e640ff857103121ea43db418581c2) (q (ReplayFast.packedGroup 6 0x27b445488070fb632bc0ee8d051ec90b5602182c100d206bc12c893f0aba016c16a83ef12e20c5c471839107e2248c2d381b3077a116427c84f51102278c08a80791782071451481ef15050fc61c881f901ce3f321f7c55d11c226d44e68391082a248c0fc80e70bd210dc4548801093e280c27f42d5835e096449f825d0aba23844da89cd11c6016c1c883df07da0fc41f7848912e2248c367833101ce27b41c0826f1d3e219440387db05aa0d220d7c05b072206bc25583e70dda2d3c3e88a6d093f32ac4f641af8aba238c1c8860712e20fb418b867712462afc3e88a291782278c27a81af093d19de1f686ea8c0f15741c886cf066227b4303893f082a248c07386eb069e0f7c3e88381145a09bc74f445988b2146a20ac5a711c61cb40d983bd082e105424f89cf013213e403a88810c2304540e2448987be0f9c39684aa808701a4160804309121b8423d8a9d0e5616fc294ce771b61122602d83910c22095412e8a78814f11846f1404981ce029a021c2c10efa016c452825d04aa14a42a586e1072211ec3288a3f1696223c44d889514da201c3ed880f10a63efc394872b086a299c33b86850b8a38dc0248043091114a612a825d14f2016a053c47b02d22fd43ce86a7105628b40538528824f0fbc1c88127199a269c5f94a7987de0fc4370839108f619445c18b4b111e226c44a8a6d0fb6214c67e8a67147e237471b4a3f8606138470248a580b60e44308477d97062782308c651169618442a8472d832a1df2081c103022a006a375c39103f2039c57b8436858301a402d81510582256451f86eb0e491c165368a290dda323c59e46eb8d9a154c27a872108560ca43758a911cbe248c0fc8fc91cee046408289ed1b62220433985bf0bc22af4131881b04f6378c1ef803708ea1cb426088a9114a201c43084390c9a0bd449f8cad0e0a0b1a453cabd114d28fe160895913c627b423c8673175e28b442f886f11461934678893f1b4212aa453ca6f02322202423c82b16ad1fb67328bc08f8f06cc45c855d0b4e127c27c819510ea04541348079114e070c56487c68efb06cc24fc5a71502116628c803b02061162160c06900b6054424f82c10e4b39dc31042c1893e01a402d8b8313ce255c21585150aba1c8460288dd139227844b78651058237fc49e81f904ce2fb4490449f80d2127c3908b830dd613d42a986cf1cee255c53a8db106522a440a285bf1f92178432881191bc62d2c4348461111e225440d8a6d10a60f7c307869718211c161258704893f01a402d8b8313ce127c0fc855d12ae237c49081171e0e397a24fc55d0d9e05443908dd512ae3d2c46e88df13c22f0c1948725127a127c08c810510d11c963288b4b112a214c533888f10561b8417f88471b6638141ef83f10e4a137c2708a691c46048c278852a8dd739dc2e346218aa61b340a445c78aa613d46d88e6f1979167e2a589de8ad315a427885288a6709bc3db452584ce0f3c265c35d06aa0cb46a8448b8cba35fa034c0690d7e1b044ec4069800a276c03489d8890b1c843608fc6826719cc30d40b5807a1162053c7250c35016e02d80b50b3e029c53c847b0e4210ac09e85ed0266061431089ed026625c418b847b0e4210ac09e8f41127e1214281810b0b4e1bac5408533095613a43768ff2890b19cc1f688e1136a273449185e910ca22a45d7872d08ee16fc6d88bb113c506163a885a517aa132a099c47b0e4210ac09e86cf0fda13545e989e313da2ec4303885f127e228c67884ab1db22bfc51f8139090a220202dc0b50b3e029c53c847b1706016c2e3818480b7029c2cf847b0e4210ac09e865116962254429880f111e29b44d889c911ba02d42f686cf0fda278402d83df07ce206c2558331026603fc0878868890b017c087817c80b71b8423d8c110e522b3c2e285c10cee1a141818b9f0ee2118c3be8f3704ba016c2428525091529e621587210bda2b0c09e8a7912b21d442d28be194622f5635786ab133d29e65c18956814f167c53c847b000a10ac3908bd512d20e2c1f689a5137a234409e8be113b61d445e489d913aa19cc5d8886510be201c2f488a31f5a029c3964be188f600145f04bd588f6001421586cf0e4204f45e98be113b529e605a89158d8225422f6c55b0ac6313409e459f816a23b42f68bd5120a240c480847b000a23f448a88ef07da1d442d2859f14f223fc303876b11d61bb41df88f094f313d453c86cd132339dc6fc49158d9e132c48045ed91da11ec00288fd0aba24022cfc71b0e3e1acc64484c10a31089e2d881b18b3e06c205ac227016a2454390842b0bda264409e45ed8ac2044461c8a3108521ae428d8c0d0bda05f261cc561185b04442aa4c0d80be3bea552cbd30d5e29fa52ccaa51a65127e1ab849f06b124563608227016a10ac4b483ed1aaa27645c189db07760f4425589371d721bb472a4227816a1b0447e88ef07da240c5ea8905044e23c437689010ea22a443b588fe844f355c782810514b102d648a86c10856303411386cf0e42276c5e989d90d7e02d2606c6c1122a2f84113c561044d2f865c189d8922b1b0447e8bd5120a24544804bd592062e0e35f8068922b15745c1465784d6195a30fc049008e187a26cc65b0c1d047e0c8839f023e00e4636424594da28b41378957048a245426c4ac38d7e255a3eec38f0fba) (ReplayFast.packedGroup 6 0xc2a486c90cb2069c0d2864f057e1c3467b89150d420ee4419882d074a1de43f387cd14260a4c6968b6f057203b46f741a78d9204b42a4852307d207f40fa800f111e20ac4438fd7183a0ea422988450b92123424786c9025a1524275852307d210bc0fe888f11362254514882b0ef21dd44438fd7122a083c06b86e50b0e03b472d8d8d0472295a001c00f03f2020c0fe81f50c4a2a8c00180d681071bfc6c789248007189432c832b090a1fb41d383a502fe0a4c0418003034a193c15f88168007000c32c889b0f9a0ae46f7858d095a2f12041c083034a193c27187128107223c44d83230f9a1d8c15c8025056d02060a8800f07be12dc1588081071e06bc041842d0b2203a41ef824709d615246148ec9104e207c41486950dc61b94330882b0f6a069c0e88a690246218c5a242478b2203a41ca83df0c4a1964389889b112e1ed443081a70352074403384950f29020e1958c4501061fec1d383a51e4a233c06682471b4e128401c8cb28ff70ee40398924892b0b8434540838d561bfc3808703101e239c4b989250dae040440d8113092902060408591096e229432c8a76810312dc1ef800f02a2229421e87ff100220ac3e48891034a193c04186591ba61c3436f87fb0a46152448a80810772249448f890d0da629a43a581230e7a16fc5a2408186560e541ef83a7074a034414988e305720adc40e8025010124562a4800f07d6221c09688638b9230744208453102d1fee00787fa8fdb26b43f689b88ff710f440087c906560f7c24283a505260ae415b8025074e0e5421589150d2e218c49a881d01031e0c3fd808100d924d663a89a8922b10f440087c906560f7c24283a505260ae415b80250c4a201443083e907d637bc04f8692890b0e541dc8485124a1f8c48f40838b1a198453b40818106020420048e394d22582452c2ff096d218e5c989728d2f27fc4b642398d2e08e41b8480f8dfe25cc49283b91a2512de0078151096e36843d8c073128112de1ef80490f62200425b82d308791ec62c880e9001e284c61485910f6222440d38a4f02fe1b7c59689410f0324ec49c8f31164112de024854d003f1644074801f087a2004509889117ba293a00fc7a5008a164407484b7113622543bc87b50eea05a40d485130146007c2588780896f1e94022859101d2293c3898bdd10521de43da81690352028c00f84b70f011e963d2869f15e1202e0d28e25057e2a323f6c9a90fc71d2c59042998dca161c14c47778c0612bc54640498092368455e8d6d1d822422312c8e511b23cbc46a86ff16410afe2c68624834b1b9415f418d90c62d92060c58f095e2c540d3406f8eee1dfc1d487af0f0201bc2c481a501820632192c325052e2d0a3b5c6f7002d0eae38083aa8e3b0c646e78a388dd71d8c4d38251068d18562c38d4089ab0044004887e890b26041dc891c88e30db41b7827304e22f6221dc6a50c29105e5e68a57064a396a0eec68314521ffc0ee87df140610dc5208abf1f5a07d406d80eb18d10dae3678329192a2a22122c80b0295078e0968a408267012448583bd124d01261dc83b71211010e2758f7b1d15003e02187210266003c49a8b1a801f1bac09980490086016c3f6800f09561bb44ef876b13cd003e007896d03c6277c096895513ce1a0c038c7e31761003e37c81e302a21c8421586cf1db20cc426a8bc3101e247c2d9848503560f0438e84170db6190c27e809908b2298c27c845d151204542388071038a148400781ef08c2198c49d82ff08761ffc400836b0489203e0f189df11b226b44e2895513ce17a44328bb083c710ac0f147ed82661a1402146eb8266010c390868516361baa3e3c3bb1e0a1cb628b871a8dd7010c09980490dd612ac34286ed0e5a0f441338afb14de0d7408c886b0ed621a2396c6ed12760bfc72a89e68dd71a141dd8d570a7729bc7f8413380861bac09986eb0092010c2158721189a001429d89510ea2016c75289d50e5a246c19084ab0dda1dac4ec472d934a26f446885e910ca2ec44ec46eb8dd61cb23d4c3d30efb3b0464a8abd11091cb636089d68dd7012402187210ea22f247a5800513aa276433b84ab0dda1daa33bc6f907760cac6ab8f050e363ccc38c8fe70b32033400b83ab8c6e0eaa29dc721032e25421f3c31f17810126021805b07ce12ac37c87210a760124099855309ea181c58d43ed9cee0522099c6cd0e4210ac48a847b16aa065a024c3df07da012437c815102660f0479e848512d904ce1ef83ed0a76012409986850df2054448f864912da1b3c33b46858aba061233bc331070603441d383bf1275192617f82590c9104ce4a186cf12aa049e3a88bb680931c8429d8c4d000a04cc21589d512a223444de89a50a96065c3a8832113b2246c2fe8479024e07e4024453b8e0e14ec52c46078ea2387a242c6cf13420cc437c85b307821ea438e83a501a21e6c6d38388826710ac1c881af0d9e14ec4aa875116aa2edc24280051d49049e07381f908f2015c02c8127063618141a487d1145a04ca301c58709da2f3227fc2590915127e03a8b1718d91226231865b090e358c38644158232041400d43ef8c06186a160c12d05810b561de87c6858328a441587ec835f10ac28a406988f6065a021c04313d2010c160806900b606bc12e825505aa12ac37683e711c226d44e68391093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282467d8401028e1524330802909a207420a3c895034a23544e08146841f134410744019cee297a18dc01f00921b4c1af83df0a060544323852309d615243a5873d0e7616fc18d8029059e0f8c25581510cfe18f44d780d10a7d0c6e23d845313f61152014c47b072203bc33084eb0a921a3c291800f03a2083c419882d0fb6284c2398b65193a3a2c55c831b080200a400387f88cc315242918fd7197e334a0e8c39117f2161c25b866080db19640e88e2500d91a3e0ec84e28cf7119c41683928cc3003c3ca814714123a2a323c3df0fc6007c30289e081ab18f431c89af01aa1d62302c0ef0ca215347be869f0e8112560458d9718c208a21b9c1a5028f0e444018895028d07360e683728267186433d8392803f0544039800300921b4c1ef801f0d6a31d40998952891b069450741338702255c137865115cd007e0018949116e2534024835f07be003c00f81f903ea07f4218848d0dc61b9437384ab0f2a0b3c09981d10cb20afc036448d803e0f7c3a580490da61cec335848c82671b4c3a5873b124e04cc24a448d886207563288f90803f000c1ef87e312a6152402486d30e961cf42df873b03aa1a5437384ab003e10f43ff882b168a10b6091853e803f000c4a683df05a60bfc00f860483ab000c1ef87e312a61524275874b00921b4c39d866b0e7a0544764890b03aa10b4169848c83ab000c1ef87e312a613ac2a48ec900921b4c3a5873d0b7e1cec1f281d50956181421e87ff10562d14312c6c512ad181617f892702662cac24acc3b0cfd10b62e9874b0da610b4246c43d1eea2002216c95305ea0bfc1818927103610b44478a2d091a0cd436e88750296179c2f2807912c608a2246c38112ae09bc3628c628093000c02483e307ca0f844a18e8b1412225407788bb12c2259421581510a6a2b8c0d2858d1c4a346c6958a8c8093000c024896d07d60fa421581510a6a123453289c5135a23645048803112a389415f81a51a3634ec69e448d800601244aa432394ca1f645bf87d1145a0c5c077847b02c60da4092861d0d4618146cc8c6680931b2c25586ff00921b9434f86950d42000c21581510a6a0f7c0078323128625944b088bb1e5603bc64e87e30e7a1f443ec87d7141225ac2df882b16fe28ec43088950a9230a415f84e30e12123468d849486471b9437186950d42000c21581510a6a0f7c00783e907d60c8c53287d10fb22824514882b16fe28ec40188951a5e0afc24685490fda034c3f189c081a71b9437180d2891b1a5424684d10fc6083a246c1510a06115407786e50dc612dc6964323929a22dc4a487e30e96254c39e8549025a16fc5a2832310660afc68d8807102e1232024c4ab0dfe000c21581510a6a0f7c0078049128625944b088bb1e5611ec07787e30e7a1cec4b585bf0cd613ac2a48bf90c06163425b84e30f2a14de16c853710321e9c2e5c0ef113622543ed8775193a063455c45379c4a191c447889b0f1a1f6c3528c9c80432fe42c680ef0041138e0e681d51b9912de5fc858d01de07f41818021804210f424988008093000c1ef83e907d61d2c024448f9c4a03bc5fc86030b1a034a024c6ff16421cf42df83231c4a0afc0d2870d0092221c41988070fb629944a688b71292205c62e848d81ae10f2024c00f0c4a1fb44a989c10092317453281fd15f901264e08048890b03bc5328549085f04b43e9442d929a22dc4a4880a8647226c3ed888f1056221c53289528527155c73342399b2e08963a58c210506174c6628d668007000c36f86b50189083e2678de91381051e71282bf01a72a3468d8d3a8007000c25583e101a6003c4b98143865212ac37380c481a7000c25583e107be08e453481230956083c0a1814701a6140c0a88e8700e61e9448f4147856229a41948503085605440a288491966359c1e7811d044a00cc0068d97028e0c3c4b184e5097a126477741438956083c383842b0526034c1ec869681a7003c040ca690652053440d808101a6050c35d8609094618e47d042998aca2a52149ca690e0e140c2158151028a0a4c1ec8d9c852729a40a2800f010306741948c45029a206c6878081048f09ac6b3424594d21cf429b8a9484730f7c1f0896d041f003c0a681510fc61d2c39e85bf0ba6083c1948a69198a0e041418d66841f1b9c4b5896f0f4e223c415839282af1b9c14d82971cb61dda001c3df00062714007814d13a21bfc26884cf0a061f8c3a589c109d615240ab891701d21644763869518e5055e37f873b06560ee404188cd06560ee43d68dab074e0e940c782ed0c7a02644e78c4f00ea351c0ab87fc839f15fc54941a782263f0a040c1131ad231146874049935223545464003810207e4001804881071bfc3d68dab0e760e942808c1704961aea001c081086207f40fa81f9072a0f7c00781510106000c32c81a70a46073c3ca81d1034a193c15f806d1226258447183b91b560912036c2d900d90746170865914e5073e041832b008222bc45d814d077236ac40d8ec11a1d069e1ef80830cb20cac1ca8625090a1fb43ca83a705b205fc0d381a50c9e0afc036c75d0efe00943e488710929009615c82b7004a01b20d3c2d905c2196444d8895112e22643e6877510a6218415c82b70d1e0094256806d0efe20242e58299039d000e007808103f2020c217843103fa07d419583df07d2) (ReplayFast.packedGroup 6 0x3de41b9878107aa199448f87170b0a19e40d4809d026d0dce4e28745067a10ac158825905fe09141eb43238c6619f438b80990b0a026c33c8136848b067425385b515f22ccc57740d58e8a3cd438c86331ef10306007814d07be00a43b987450a0601b40608331002e0efc3c0854d07be00a400787730e8a05341988017003e0e4412c8b650fb22dfc1e0891f085a0e1a060c745029a1cf43388151164601be2e980d505a501b6014800f07be1dcc03684ab07c225ac591802080db00a400783df0ee601b4037824512d501b63a281f90182330c4ef806d07823cd438c8c371ef10306591842680df153403740a397422782037c06f003e0e445328a09100610f4077831717ea028c1f583e907be00a4338866b0646279a037c01f072229945048803087a03bc18b8bf501461f645bf816308f61f445148b6f14761ecc1f583e9072a0f7c0148745001e05343b9842b1646322c19089c1123a1e1c3d580c112ce3aec03783bf189e2cc400e8aed10d500a600f80ef000600a418dc31b13c500a601480030d66003c0a6840113d100a600f80ef0052000c18dc68113d900a61ef80030051069e53287d1105628a418b814d174a31fa00fc15100e6007a010c98307c225b200fc021003e148c2818151034e08e62b28644834f008400f81a70472250c36983df001e1dcc3a2873d0b7e152427585230636242c0fc80e906e618946e643738042007c0d383df0a4608e44a1831b121603a4091895706e60dfa18dc6d3001e1dcc3a2873d0ba619c40a885ad0e2e0bc631982d3892a19fa11cc6cb0042007c0d383df07c225144aa812d001e1dcc2a487470e7a16fc44388330ef20e1c48583c11e79005e39d871b0af23ccc38c8633002d07461dd8594834f003c3b9852307be140c0a882250e8a1b2c007877307be1cf439d81d109560f840d341d186563b141dd83a50afe3ccc31e8017894a005a0d3c745034e24340748dc0834f0f4c67187190c663e2a0a3c3d31e41007e00189590042007c00183df0a46003c0a68329070205444f4808394d20ca411c401f801e05340018971174a000c1f089870656007c09685490a460f7c281873d0b7e221c4198779070e248c1dc8083034e36b2010c02107c20f7c007850302a2051c3b981d112a608944b542998e8e3c82112c3290da61d14534829907020bc411241d187be003c0a38773164600844aa83df07c2074200bc017153d0746007877303a2003c3b98245964625b20e8c6d10e8a09120a3c02107c2000c4ac89e312e21b4400183df14d2051440d86571ace01de348883e8053278c3f189e88043000c00f80210052254a036c5d509f500a61ef800312b22c8c4aa402189560cac001801f07be00844f183bb074a1d143388f350e3618f46178f8080430cac001801f07be1b4401083bb0e8a00a2010c021000627a2010c003003e0f7c3f1832b13c61d1c1dd8f330e321c6c1d28637004100a61d2873d0e763ccc38d85d50c7a00644e340218b323e0200fc6f30dfe261a001c00f0006007c47289d112b626e40a3800f003e000c4ad80ef085611ec4dc8bb513a223944c4806d0dbe1c0438186d7094e00841af802913ca13ac2a4868f03a2180c170853680db003c00f83df0006256c2158bb5131205344f580ef08f626e447389d111ca054403b852309d61524347831b12e60cc425b8bf903a216142c3858d0b220b3c49289cf00da25044458aa7011233141c1406d85a601b21b9c26f10710c6e001800f003e256c23d842b176a03bc27585490d1e274447283e9062e29940968bfb0fa21f642c3882b16fe221c0b185c903fa1e3a03bc01f001e2794014c54d001e007c001895b08562ed44dc89d111ca008425b8bf90b1a2624198835f029a03bc23d89b913a223941ef881b07060e044f7814504de17f4426801d092621743cf861d039a3eea010c00f003e000c4ad842b13722ed44e888e512e60fa41f5807714c9007e00f80210dfe00a41c880ef138a26b446c898314720f8c1f28076809305440394021803e00842758549005211ec1c880ef138a26b446c868f00921b9c1f18e8b1412200c44a848e8093007c024802908f60e4401084eb0a9203bc34788d9135a2714291835f07be260c0e88bf9059e164448f83310da6054418d881b0a7e1d0c06881eb135e0e9c2ec83bd09460ab218dc3310da6054440d853f0246034457889af074e247c1de8c168043007c01489c5135a2364010814787c60f9474580779412009644a83728043153400f80290956277c1c88bf90b0a164448f80250042300c7bc4021803e00a41c88bf90b22247c2c688d9135a271425b80490956277c46d80ef0da60d7c1ef800f028e1d0c2eb831b1276222c0d983bd1b56006c00e84930f3e07343ca82d3004207bc03b8b051e2e12f44b1431b8722007c46c89ad138a12dc024835f001e0bfc01081f50f2a0b8479d89e6804b007c014839117f2164448f858d0b0e23644d689c5096e012425583df001e188c61e8819103a205c3c085830f060bfc32c87d700421f2c06b82d90049051e00f839117f2164448f80490956236c24c81471276222c045867e828f0e4400f88d9135a271425b804906be003c17f802103ea1e54167867e8053000c4aa801f803e03bc1c8847b00921b4c1af831b0d661b7c37f84ab07c60f9474583190fa2)) (q (ReplayFast.packedGroup 6 0x140c0a883731002280c74584ab0dfe10643f1873b00de1cf21b9c0d705e2000c1b5c74b0da62f2436e8545000210dc21a8bf90b0e163430281f51362272446e89e105f60dac68d400392ae000c400816b90a205aa001c949116e25340008437086a07d45fb800286d7172c55143238b7e0e4a178c0d700020bc44b68955135a271446c881114ca119c0948a0910020daa178ce770002003c0a8874b05260bc44a18961117625944b7896b01de1534233867b17f220043cf8d030b0e163421a85c91a36172c42142f180020bc4191881114ca02340228129141227044d4836b9f5a0092191c2f10002253445b894912ae254c6bc8437086a20b40fa889100050bc64008a030ffe20ac53289571af2254a169c957011a25ba0a1c3170fa22fd4514805780b2015c23840d781ae248c0a183291a2e24fc17f800113da090632a8bab146a10d20b8c7ff0865050e06b892313d200044b88d1918ea261c4f1817113d9008e364802281af003c0a680d70482050c2a489210d8a0ca42db86510dce2b9c255826f048b10641c0424181ae0004007890d04821b2411d89091b4212ac011c6e70045090606b8143923a31d448f40d781ae003c0a681430a4615240a881a300020ee425586e7079e148c0e8893d19de16da0d1c029065232cc6898c9506d6093c08982411a1e1b7c7708bee8287068c1dc814283a30bfc32c84351466361a0d1ced518ea321a06bc1a303a20ee41e784ab00021b9c2a484eb0a46003c66f802312c222ec4b289290cb21d0406e80d6804715242758523025a0c7c1b78da917321f7c3f284d108ae1fc45098831072e0e647eb802283a3000412284ab0dce13ac55e8ec103a23254434887d062a17f45cc42458656074211dc2ff0cb210d43ff8801145222446058bc083a32af47608c9506aa21a443e824f16a105c618f81708347068c1dc83cf0956074463a896b16f224e20e8cd3916f225b20d1ced518ea325a0c9c74b02af39dc14940d78dce0004386888f113622543f788070eea10dc21a8d0503fa0bdc06b87ab02ae0e5c1cd869b0d4a06242c38416826f28dc386402986523b3a011c57103a618bc11e85c91082396c686401f886e10d40fa8003857e069468d40018052003c00083df085605340018bb5035e0ca41c089ef04de1bf2001c029001e0004001895b0086003c0008029003e07e4001895b090a25cc4c48331001e053401483df026e0e0a001c01f001e00a4001800113e20f7c01183bb13120f844b98a69026f048c0d140238326007c0ce800f000600044f8877307be140c0a889eb004604da0c9c00f00062e9209bc98907c225cc5348cb30476344a00fc00f000600044f8842b124a007c5da81af07a6030200fc00f00062e94000800f124a04dc014854909d6148c00189f10ee60f7c281801f12b603bc0c983c1001e00044c480430051064e3b9871b1e6616142d08bfb0dae0c5418c879b1311007e0a683df07a615046718f33003e16844c486d707c218d44b983290d763254280413780521524275800f000600044f88ba50ee61c6438b83d3078216144ad898901de035618c8bfa81830ca468981011dae0d52014c00f00062e94000800f13d600a4000800f13ca02762ab8a948053003c000802913d5007e1958ec5077607440c98f33003e1c62014c00f000225cc1f0898907d60fa42158eab000627c43b983df064224940fc80e90046256c18b8c9d0fb21f5c3d98a1d13de15345d58bf50c860c8449287730e2e3e8c2c285a90b3225045fd81a90dae13b4035809d0c4634fa011c32b07761c6c79987190b32007e3cd86d6800300042a484eb0a46003c0a683df00521dcc3a2873d0b7e19c400f80ef072211ec28181510046028c2558e8b06321f445fd882b0b0a2d1457781230c6608e457a82d281471d1439e8671066214fc00b80d103d60efc4d7814b002a305a011c00f0006007c1c880290ee6000405181a7086207f40fc80ef09d605341ef87450e7a16fc2a4847b09c6198419e896d12ca243464580231e7a0c842d683d5067612ac5778929094e0f8c74583190c861f5c23782590f960dca051c1510a06007c0008549001e05341ef80290ee61d1439e85bf09d60e44077847b0a46373409180a30a7e12ac18c8bfb0b0a2bbc11c86710c6605442e982d28147000400f839101de13ac23d8549001e05341ef80290ee61d1439e85bf1b9a04b44b68c8b004633041eb892904b22d94036c7d914761862011c5bf0ce21d14319896f0e2e161423c8c728003003c0a683df00521dcc3a2873d0ce2007c0a8806d018212ac1f183e5014607e4218800113be24742e985ad05e22bba000c1fd03f23a2c3eb87cb0fb228ec5bf87d10fde0d7c338800f029a1dcc3a2873d07222c8c2ea85d711b2271466180d501ae0f543d5878104b2153446d89c511b20c6407780011ef218cc191871702ca161433c8bfb0a263144011829718cd000625382450b6a059457781370c8600041b9cdef0575028e00f80c109560f941f1806d07be00a42558e8b0fae28743ec8b7f06be19c4007814d0ee61d1439e839106e6277c64585d30a9a235c4e0874501de058c1918f81014624e41ebc5a90cca2bba1b9c54d001e1dcc3388b23029a1d1439e85d501aa236c4e285d709563a2c3eb87cb0fb21ecc5bf835f01de0e440b181690646) (ReplayFast.packedGroup 6 0xfa421887870f8609443eb8a090f96200c44a80d284af09645a640d38c9e1964389870d01a612d415c82bb04620a7a128cbdb04a2095a0d0c1ef03420bdc2d38c5f047638844a942f7800226f446889a512a20bdc63a89d485ef04b43208a410fbe28a406d80eb14060bda0d0c74b0e4205341ef84310fc61cec3358659085a109c4ab83170341109e09686590a96109a216c9531e762782213cab71f95031e32e86e7063e1b1c2fe836f0fbe1fc442888910f220e5c1cc860f0e22031c2b5829b052e35ea12bcbdb04ae38da0a1c14313e90bde3ff86eb086a0bdc551441792b23d044f643c184b23b82169c2d306431c842558321073627a44b683a996f224ea1cdc721029a1d2c5db4321800210ac54b896913ae3ae45e48bdf13a90b4e00081c305a624a44a182ff087a20045bd896e85a71bfc169832113d225544d689c511b224ec32c82ff14ee10f44008805140622444308bdb14363894386825104ae036c3728a0f09521a4a190c721029a05443a5855d1cee052466f839b05fe0c8421e8dd5100a2184326866b0e760f7c7a089590476254a1cdc927127a24e42fe812d028e0e1e1ef8a5d0e760dae2df866b18910c8617f843d100a2184190864d0cd61cec1ef8e208643200444887ff105625644ab895308f21e9c174c12d1dc50b4e000842b126e254475c8317087a20045018a4283870ee41958c95099628147f341a184b215420c9c9d502af10bc50d4147886e050e5158682818b09742e840c18132273c187849e8177070c05781be813b15dc03f406f84d201e477589cf05860b341548667097a16ac4b185f70ba60262001c05d04d200fa000c00f0856000c0008bb5035e02ec383806f124a03a44f7868113ca27ac5d2809c8177003c00189f10006003c0008151085615345da81af06520314328869f0dce209c4c489250ff6030200fc651003d00060078003000227aa037c3d31e1d0006007800300de2794000895b01de1a044f740018006003c03789e5000227c45d28147124a2eec4f740018006003c4dc89d111ca0002037c003001e26e44e888e517922e94000c0010ca22eac4f7406d8afa177202bc65117ca1a743a040498ca23dca00fc54d08ca3294307869d0d461e9c4118a608003000442c8853100e225400f40258ffe2004514889106de1a843d3400382a201cc0248003004a140c0a88239000207e40748e8300d90126024800312aa00940fc80010285012600189e7001e053401280e903f20004281854d009227a45d2877300fe175402b82ff00dd015e49d83d10e323ccc728404385a62782001c00f029a1d2c73e81570a4602ec02b800f004a054400186910ee6028c25580e900861a044ab40038176015c01280e90b22000c7f7836a82d303a4726415781761d2c01281f900022f244a9814388ca1cbc5d940bb80ae009405d81430d222d1c07481f9000210ac34086191d6e28620a1c02501d207e400080488177015c63a802501d207e400089e100921a442158b4712723aec037c655086628d45d5405782a2015c3a580251cee0a4c074800103f2050c34082d280af0544037819319be1d2c01280e900ae37040078773029a04b40ab838709561e7405d882b1af2237a02bc00f029a337c3b9802501d207e4000896b1382235c4d489e10bfa119405d84ab063e05a42c28513103e015c414416988562bbc38d864307a2183c75d8a1710b102ee1dd8e2d017613f438c414399be03a44b589c11352254c4f081431f25055e000831f025a1f72037c02501d207e4000806d8d2201262c8843700922f44400405794521de402b816880930ba421b4025809200943a2806d123e01b40ab806f001e00943b98707041e12ac0d0893b07aa1ee438c871b0533168472841a180023a2c504880311b227144d687d914761f443f780ef05fe0682107c6d30782005e20c8331002d01b60ab806f004a083c077800f0ee6054463a891d0146243c0368e8a81471b4c20c80a2841f01bc077847b001e009438380010a06054414c832107aa12ac74583190fa21f643f7882b147631d41cd84eb0a9230a42578455041d0e6e0378e8b1412200c3ec8a3b0fa21fbc07780250e0e000421588d5138226a449c8ebb034310cc0fa81fd0a9a0c640d0839707320a541d487af107a16e42b38bfa841f083c0d08a4b072e0e64317856f1a15068637786f10341055e0378025000205441cd890d011a24740ab891e8737105c2c2839b01de15344b68a650fb228ec5cb4417801e0e6c3b98789063632743eb8a1d15de190c38d83d508030dcc49d439b801e1dcc21582990b5a0c841ea8aef0636190c1608c9d0fb21f5c51d8a1d01de0e6c2328ab8873724e41b9c259174d0b063688b230b9e0b040ef8f8d05e6108a18dc31706322572160cb230b9e0b02037c0250e8a01bc4aa806f12160094007829920120bfc00084350b5a2bbc321880110a22eac4ab42c18bee284406bc4bd09cd01be037891f00de035a120c6c9058106360ef842281af336c012406f801e00943b980010e8e051c03782ff04822482037c7471a22242479a8930804b035c01289e912b203bc63a831a804b035c0378955135a271446c802508ce2002012c8d9138a26b40008437086a07d417d8025154628243ba8c9d0d4e06342a68b8885e31b9c38e406f81ae0bc4001874b0da6))) (q (q (ReplayFast.packedGroup 6 0xef46d5888504d201e47758c8b0ba6020c5504189856200044a882671b422f5c1ac84ab079e0c541f0891b178228ac43d408380f209a4187884b000631b426088c880df00044ed806f00020b044ea8029010611ec4d288d1137a05444ec84790bfa064c0fc81f503fa246c0e884ab0dce0c6451c82f10fa21f5c27984f10fde28b450e87b70c363c5416f87870f561d7c0c48cec83a31bfc19884190a7e0ef4748419380020b044ea8721152e00a404189a511a226f40a682b1032612ac0e881708327152c23d86ff083214fc39e81230b7e2fcc3538dcc80df00a400089db010625a416089d5025a22742558a1b0fa228a432083df0e4205344eb8a9714ba174c037854b032501be37f800103f2246c1de81b31b562214004826900f23bac550830f00dd020e000872102a225446d084ab047a25a46c2891b03f20b0454b8651010508f6373800107c20c7c11e89d5034306845e0423d8002094211cc3e1028d08ce3e98a1a844b083c07583190dce11ec3f987ef14121ffc4478b4f086a1c3417d8c5d1c6e13c41198792841f0c643738a39036a1f4450487ef100622541cc843511a61c320e8c3e307ca0c64373847b147206d466887d114120c0c3f78895010a389438687c518ba13c42b782f1073a08f414e417186321b9c21b87ff10021fbc5018891072e0e6451c8b4f15c61c341188627017e15bc0758892814715cc2b8852a810317f41074029810200a43a5822502e20204051802904721d2c661832912761d2c369872105fe10f45d289df1b2a279c3ff865908f228b465481d11a9108e63698e770e96154c27a8db1136e1ccc39a881b0346089648f82391275068e1948fc51f9100a60d180a302e21b4c040815107362f0c11280291276247c4f3895501ce09c2014c6f30da60e6c390832900523f146b38f0705061aec69484fd144e341c31c85d90e71089604080a302e20e6c66181a3123e24ec1cd859f044a08e63248954844b0ca46cb82ff0da61b741cd89e913be3ddc4f3865908f210f40e887ff14d2308441582d283472a44051c72100022a5c000808102e20b0471389d513b2246c0fc89370da605442fe81a30de608e405186450956151417f82b908f20ca411283df08661ffc4158a2d0f6e186c137866b070a3e34169c1230b7e14ba0d1c00102e20b0404089d9123607e449b815113b6068c041895101ce09641a787d7143a2d32041c6d306522a542b281d101050b06000872104a32a5c16c41b595c628f451c4171836a0b040fc82e9064209440b889291286039c4b782719742096479c417185d207e40b8893906d6249a0b8c2d305fe07e43a28721029a1bcc1b589570a9617f41c3827102e10b4e17b895284a31a14169864512da12ac1f0831f04a22a1449c425180020bfc128829e86430ba40fc8001085605444b48eb913aa0944190895106d7039c2a5815686431d1432286770ac90ba63a281510e4a0b660008bc913ad0b06040800105810b4e3a286f30f8e1912128cbdf095506d60408001058206d44ed823b873627a20dac00104a200040da81f9047619640fc82ff087a20044488dd30ffe20ac1cd81511cee18844f387a713be167c23c82e884771c840008a9713ae05341908bc90dfe27644ea85fd070e08ea160c91b0736247a14fc9d70aa6277a107c73b06d61cf2069c4370ffe200451488911ba61e1438640818002034c04086f30e8a0a7c3798745041e12ac00081b500020ae41cd89550556279a15cc95113b20aae12c82ab174102060408001036b06d449b41d187be106421b84ab10021b9c7a641b5873624ea040c6550101068e32e89da8103068c04086b50dbe0e6c4f489ad138a236417f870d113622543ed8853036a25544f381171d960d62040c0d303460e6c4f489ad138a236417f808112aa09645b681b481030e6c46d835f0e420ca408b8c971e0e3f240e8855307be02020d1c00113b6034c000815113ae27640d1825913963b820d1cc750da606744a88329034607441ef808381060e020dac2590cba31c45c0889b100e1f3421e8435056e0b6455140d38002034c3798745053e06d449b8929124e16cc0d587170956190c1f082d3127204b4320889d0fbe0364428893b16ce11845ba41b58002034c3798745053e06d44b48943035612ac12c8b4f0fae28745d0896e836b034c3a282c1035612ac0da83e10de61d142d982d305720bde7a089e0836b00043798745053e16cc18f83e1036a2552169c55309ea267a0dac7450de605442ae81b5133e254c66f895709d204b45e0854b08f231e2160c00101a61bcc3a2829f000225443a286f3033a10ac7b789d70e2e1e2416084ab13aa0f8415cc64113661f7a14fcce30b661ea2138c95312ae11e412041438dce2ba2069c2d30002034c255814304a325a41cd896c8287050c1d489e8828700040a1839b126d070e32081a196a61e9a0a1c00116f20e6c4ed40d38002070c069893f082e25c2069c001038607bc39080d312d23cac494896d1286169c2ae865905fe17ec26e8bc704b2272a069c001038607f40fa81ef01a624dc49d8927116624bc49985a70aba1d2c23d8c5f0bea17ec49c85bf09ba24f42a5812d1cd211e42fe827104e61944297880d106611a43d140d38002070c37f839503422554069814313ea054c4d540d391b227144d681fd03ea) (ReplayFast.packedGroup 6 0x8e611c89970ac608ec4cd875117a62f24358899506b23d5c4cc423b932e38f44ce86511c9e22544298bab133102c609e8f971f3e156c19480b08473265c084891101b2119471e899d0472266c2c8878b0ca20d8211cc751179226543b6899884671b4c1224225863e1fd43f3836d072e09bc12641d387f60e640e9872a841f0c0c17d8c3083bb0ed47ea41d18cda0fba0e1cccf086a10dc0f98d1a837b0c6452141b1877a08141518f22832f11ec5dc86f3032d068e00789dd0002241a0c9c5610c89063e141838483130fe41cb82db0e5105c638f871b0dee2922068c0d1128e093c06c81710aba265a0b8c99902e2266c0bcc6511dc22db447b4171830a265a0accba102a728bc5d8414f8d562f4c379813c828f1be438d40d38aa6378a068c1051fd10326568861881831abc2d28518810731f438c4081945a29b474f8baf195633ac137847707be16fc7404045862e21b201bc27b119500a60a78178804b005412581cf0759005e00187450e420534014802514fa011401b839b1522167c00b84ab13be0c64661891f0106279a00bc6f3077e005a01bc00300520094390874514fa01140a88725010200dc06087450de61c840a6855d07ae2834331860709ee0cea040c74500f71bcc1df8fa30e36198c2d74045804a020401bc7450de6099c1e886450e5a0d72012c7450de600040128645006e12ac02289d70002254418c8151123638cc2a281f90aae27540ab896900f62762022c7450de61c840a683d11e6a1c6438d86631162166404e403780021bcc3a2802512361c840a683bf1b423e8c79a871b12a2198c458857907be10641f88968804b0f543dc8f2d0e31000e0018025073600dc02289e88107039c03dcbf317ea01ec1ef815880f70c6451c8bf30fa2048c516853306fd01161cd84ab0dce0c644d689c511b2194451f87a70aa2226c12e8255100e1f6c6828e3707c63eaa01bc003006e1c840a6839b0052054437f833108323b6429f881b008a03444d782a90cfe316c0f58e310bb10116390814d0832206c29f839b0aa613d43ac86870c1230f45454037804a00a4158808300f612ac18d803712da0f844f486e7008a03240fa81fd01d6036c0a989ad138a23644ef8683044a1f7c5148397140622443ff83471c4a3eb47b44037804a01ec255808300061d2c2ae80d307c2032401b80e71246247437381c281a70c6c23d8961117625944b88db912d625bc3288551147e1e9c23c85fd04ba0954447889b145a292c403861b09e6341433a8a22806f169c06480d91502148427c84f7006e034c0f7804513c604b411c40d3837a079c2fa404587c2051c022812d138226a40b840c987c22274022812d0252278c4e089a9041d01ee012807b0106000c1cd80c1923e039c661896d13be167c0ab407b804a000c01481b301a61574081855d0a8a0ef4000842b02a20a7c4f4896d135a271446c812d062e01ec00e807903ba19442a883e907d609540608c691c6e036c27987d104663f3c06440c1860618fa03dc3bd0366030400d85b1067201ea069c02900060094041839b01a5057e0a686dc82bb0ef403c803f16720aa416140d3877a06cc4f4896d11b626b44e288d913be040c18b812d0ca207741ef83e907d63ed40ca801b0a3600742c287131136154477e87db04aa1a7451f8e3681830ef40d9810300360ce40d8807a810705443928002804b000c390814d00520544012839b01062f0c4aa84150145020e390814d0736154c27a8a91136e39dc6d887330e6a206c0d1895481030e6c4aa405d8aa60fb2012c0030052000411d805d004a0f7c01481511b42250c3928953025a255416a890b03f21944069405d800600a4000805d004b02041cd89550a4a330c66f896d0042277c21b812d004902060a8872480df0ac43dd405d800600a437f8da100ba254c4aa89430e4205343a5808112ad01766d0855318ea13d437f805d0ed2147425f806f0b761754294406f917206cc1de8dab19421284154826900f20e8c1618eeb031e2b8202ec55302a213d4390814d1321000e00089db00de000c00080d902a200a405189511c6603ac06d805d0842107c550809b07be1c840a6891b010612ac16089d506321b9c23d89a511a226f40b881f502a605740af89d90bfa11e441b848909e208947258ee680bb1c840a68151000200a405189511236020c25582c1178627544d288d1137a03040b881ef13ae2a5c0c489d903260c3c03a81d10d6a0cd436e873d110a017478941d187060e04068826f037a1edc2c2900110b903063908151000212ac16086e707c60f944eb8a970181064e24a8aa0818303040c4c0930ba63082060c4951542269446889bd01361e1c3af89d904aa3b82041c6ff0662106476c81d103660ef476787ad189636ac04188848147099c6b3400380de036400089db134a23444de802902a225a416089d50d3204b40c48e3301d6036c18b891b000612ac37383e10c821f7c3f28a030fe220c455f8397073208c406081f502be028c3b040c187c205c2001c721029a00040d983bd000607bc4eb8a9703261fac20d841d110a002413480c080070ef40d986ff000227540c4812d0e4205340a383df1b56221413480791dd6000c550818f074606ec15481e10cfe1d0a001c07904d20c3c4258c6d00060aa4260866683271bfc39e81b30dfe)) (q (ReplayFast.packedGroup 6 0x1544ab89e71d662edc4b7814d14361b8462342e392060ee41b8899913ce049c46f802d130a0b8c4ec855d176e1abc73942e3808627b448183b900aa255c67f87d90fae28ec50e846509360a4e35187ce834f153402a895701de2e5a093c9e70eae1d2c1f640438772240c17189e70772240c02a89570086276475985a512de0a744c281270d5e31dc0a68a7f025a0fdc06c8a40824f279c021812713b102b6056871a808701544ab89e70ea21c1c1dc89031cee010c4f7877307ca25bc14981a713c1010e481854d00aa255c07789e70ea20ee44e488dd179235bc1f2896f039a30a42c2829d130a0fdc02143e59ade279c3a88bc9120601544ab80ef07721b3c74789850c320c644a743b99206279c02a895711be3b7c1c6875712de1b3c5db807313b227bc077846507ca27b46b78619104a28741dc8fb9083630021f2c54d00aa255c0778796877301544ab8b9d12790eb637680bc870b1944141436d88060cc41d242a787960a9a188c25905050b8e1b8899885af09a477542b5889e112418889d2856715845f0429d8df20ed43a9871a84f31f6c784422385620e541df838516f903ce1d984031ecd021600789ef13ce38f41b6405580aa266400789ef010a03ca0c4c56102223c1c01440f380aa2664007836d13dd025e3738ae9127901ae195898c80ab015403589ef010b38f44f3406b93ce0fa44b78097075e261402a8d6f078624f41e389ed078a24844e489b111ba021407989d90abe01aa079c3f70cb21b9c18f859109d62b947ca8b7707522f3c44785c1030603cc3f78b43064a0a6c2358a0e810b35bc042854713b102162a2805500d704443ab8555172101566b78523120637544f38097078a24841e389ed075e261437383c3127a19646b7890302c2276411189ef0eae15745db86b10d5e0fa44b783f70dce1964481812d0d920c7c4e489b111ba2d2c5bb83a9111e225c2e085c5030628a43f78a6d1c062d0c192818904ee0a6c3de87c11f92205c3af808501b201ac12d846d00aa1d9a111c097078e27b41d789850dce0f0c49e86591ade0f14490872113ce1d3c0a68e45176e15140b089d881fb278463b8b94815b16645894097812e054407e83df07d225bc4e489b111ba088c49e827913ce35bc32a829d176e1b744ec854508ca0b8c6af89210fe603a430c8be5103e20a441286a50c0228a450e8bc1193601cc127825b13de2d6c4c28b4303020acc15a81f700b21384056429d9ade088c49e86b106aa0d5c12780d9084e2764064c0c91935088e11182798eae279a111c22313b20eb41dc89ed0b2203f40b982b1012e0f7c1f4896f139226c446f89e71cda09e46b78cdf13de30ac09684eb02d2274c40f8775130a28a43f7882b112a0c7c701888714960e5c38885c10c0217fc16b829d0cb612421dcc75313ce2cc41d58b590e3216643318b1287571bdc37a8b1284f310445108be284c70cac7828d57080e2d841d58f0a844729bc1dc8c9907de0d720b9c6e70dc2261420489ee812f240c5578abd012e21a207ec3e511be03f4611820d13cd03f61f288df01fa28844f340fd888e088c1ae80fd084e27641f28173033a2fba111c0fd084e27641f2826b04c621a464a81738126022c1f8822281fb0f9446f8fb3061603f41358263155e21a207ec35d021a03f40b9827910d10eb61d6892087cb0f94213ca6f157a21a4135842182320d721f2c9d908920fc44f342e3992a3b041f242ad857a0b8c156441d875e2d6c6898d9f04d603344fc441b8816288220bc44f0892103461143ef823221a21f4c32907de0d5c5f7832907de0d541f4819d082e0ca41f7835506ae00e4367811d0196063a20bc32907de0d541ab803914de0f921f7c9e707de2764759839b07d90fbe4f386cf07e22e4436e890307de000449083c513310fc63a5875713de1b044cc43ef93ce15142b185571206278400080e909d626641d783c7078626144f6893d0dce164432c8bce87db27bc007899887d30d5c557803907cb2af443443e3866609ec2408bbe87af04ec19a8fdf177d0ee6136826510d10eb664a8c991ad633cc43443a987322954386439d80f218421c3c3bd036207021c2c7530ea20bdc09e4371801e005c4f7436d92060c76039801681b7036c18e436b88e612320f3c57f03cd073609680ef062e11ec40f8829145220ac3ed87790c820dc460e834b02ca058c0e682dd0142021423c87c116050d8623d83190dda292a1a7c40f02760e0a19dc44f088e086c4e941818dda0e645a18181030631ea014cefb0a3a002c014432189e613c46c88d7b09b10bee3db8a2f16990bde3798b2885d306240138b4307321ca43168231017e324205ec189004e0fdc59e8f2916861ca405e822f19250b6e19781051f910b660fd83eb038507ee7128ccf1ed62a3468d81fa85ab0e2c18b86e716e21e9c447889b0fde201c2f48d4f041e10da169c24112590b066518b58857304b444e42a98cbe0aec2588616850715444e586a517cd09c62ad89a30d722ea2128c68b0ce6375a125c6ed1a8509160a0853e80d31d443a280688483198c41d423d9552186211dc12d105609046ef8fa50a5d08e6555834c80d301a44ce40b187722442018c239132604444628f070162266c11c89930ca21584088823a805300c4014423b95663bf2058c239132604440c98aa50161) (q (ReplayFast.packedGroup 6 0x215472743e9928e39b44aa43e588f21b146fd43b98d9a154c73b8a74875720ac5168d4a874f0ad419d8209024100260048416874b002456042e380120b8a15ac0090569062600481888737002420e438780120e1a0d8c00903610e3e0048fa8816b002405a433b80120cea1c4c00908b10dd60048704832b00240ca437180123c1a19cc0091f650bf60048fc4805b002401642e98012308a163c00914290a3e0048c3e84e300244f9420580121f520f3c0090c7506e6004820482e7002461341478012343a093c009177904860048b2481af002422e40c180122bca04cc009159502460048ad2811f0024547408780122b1a042c0091029014600489fc809f00244e9404d80120262025c04b001e005c426404b8012012c440842b08ba117c1c78e930a1e003c6e3884c80970544007884d00e61c1c0078003109901061dd814680270f1c22740118b7e1cc2004c0130012004400d801300220024026856310fe021c048808f0aba2a842ab886b09d6151404288cd0082012c43a838d039a126a026c01300120044060804f0026002400887571cda010c4358475009a0e6c0c28bb7109a22045f88bb10ca21b842c28bfc809f013c02840c190ee003c426839b018103364be850a80a3004c00480110035013e027805111ce003c73688c4809f004c004801111ae01340278877001e0e6c426404f8aba168c24b808f0eae0e6c36e85dd17e212e42f8404b80022314042812d009e012c46388cd00822ab402188b516a2119432a825b04a6120c5d5404d802600440048885010a012c02680c1118a2b5c26a80430d022d4406c80ef01d2093c45c8beb10cd03060098011001222140078001109a38f4456405180a2013472b40978e922d62042c8bd0d9e025c0668084812f22f404280971172004c0088009110a030426a80ef00861a0446d8bcb11ad030602680850096004c004801115ae006a056ca6d024d02160098009002221dc00780130012004442680850e8a22f4048808f010e236c0568bb7154102b60278013009a0bf426a8001118a103c1bf4085810a03044628097117202b446b88bd009e012c0098009009a00441bf83df081e239c06b888509d6236c56b84d50242049e65a804282432284509849a81af2314066c8bd002600240088eb30035030600980090022003c42680c109aa10ac05688bd009e2a241948ef90005030645e801300120044007884d00361d2c17e40ad917a01440278013001200440568885018221dc0008271115903060098009002239b400d40ad80a201342a98a74812f22f4004850f1d9d021645e8091011e021c02780130012013400889790662183447380850712100c0078876810b1b3c45e401980320aba02ac0cd03cd010e0428999012e02b449e8d6f0086036406089d900aa255c12c80c8808701544ab80c113b2025c4f380d70b5a248407a8585010a26643aa804305fa35bc056896f127a0c5c2a3825908ca1954691823881af279c0428999012e1d5419c8043043e2a6c36e817d0d5602cc06b87168183279c0428999012e1d5419c80430b4a0304724851a8183010c08789e7067202144cc8097043e169454d8e71012e279c04289990eaa0ce402180c11461025e19c80851332010c4f3805512ae11ec4d888dd13da025c4ec81271d660a3c7238a91146225bc4f786af1ae20c5c37089210b2e00a43d380d901fe223c44d88690fde29b43ed822d069a3c2412e893d076226141fb8cf904960e641cb866f0306324207ec7ef14da1f6c51c82e9068d025e4f6812109ba05cc4c286e7012e03f417a8e04812f0a3c042899915ca025c49040fd810a26644f38043043e049c226805512ae0a3c0428999067205cc4c2888f1452226c3ed86e706320f7c3f78397037224f41e4892101ea010c0938ee501f906e61ef805512ae0c6402180851332279c10f847b1362237c46e8295052e06e406c80f701c605dc0be8007024602cc3e08af312de29ac1ba41b980aa3c644ab4173851e010c4f380851332049c02a8957043e0ecc1d88921127a164407a81b9089a05cc201870f12de226c18b82788373137417a8fb6824327b402189e7010a266409385030672087c2fd85f90b0a16fc1d2812112ee01544ab8085133211ec1ef817308121c3c58589ee82430e9409389e7008602144cc821f067217ec2fc85770b7e16144f6828f00aa255c23d88df130a2b8c447889b14da1f6c090817703d60dc422683df182227bc0308a8e8243261402180851332049c4f3821f00aa255c06c802f0372304c0908a0b0b7a0f6c1278015098a131c186844d1ab60b1a1d2c12713ce010c0428999043e0ce42fd85f90aee0a3c02a88df15ae05f40f580cb037204842de8039006613141d283db164a113405c82c705d602621d2c9e7008602144cc821f0672049c2fc8ad703d6237c1b8844d0172274a1b8c0851332237c611428f808602144cc812713ce087c46f844f1846087c224844f03d20a3c56b43398086158c4f342e3876a0cec224831313a5073e2c68b36834f1bfc39d873d034e305c1d283a30672073a0d3c015066e073c1d3409787660f2404b8984815b279c3aa80ad07962cc41d540ad93ce0f2c1538b310159010e1dc890300aa255c02189ed06e22664171892101ce0f944ec8591034e20a43ba87db112a2cec64e43e5824e) (ReplayFast.packedGroup 6 0xe1c69a8feb0206047a0c4c5910e25060e02180051c2e28c44ef81719c2205320adc005002a25543d3888f113628b453687db06920e2c6eb8cab06c63a7a05fc005021e041c4eb891f0b220014052c651013b38040214015813a240400a9012803b2abc088856106ae0d7435c832d016a147200ac043013a240400e832d002a3fc41ac811113ae0014084891f0b22275c00286511c01007604e8901014a407c00d8fe50d62043405f86dd003a110c02f817c803b02740528901203e006c0868d671fca0c5419584ab02b6247c00286e70f4e2254429888f0fde194400e833d0e0e23644d6899707b2008415883a9072e060c0218ea30462097a0adc0050dce1e9c44787ef0ca223644e2819d078a34e44cb8021147e36cc1d4839703920a5461840bf800a194404e8901014a407c00d8fe5065612ac3738315021a359c00e88d9135a15142b089d708ca35f42c385910b1a247c69c83c5132e0bfc0108a3f0e463e443a08db30752094c0e480bf02b502960218005049e34744f5814d014a25b41a88353013a2404002870704ce3fc409d834f07ae14fc1ec40a5800a093c7518853112a215c409884f145a20ac2fe8651013a24041af86c713ee3fc441089df0312275c23c84650a8e0e4c0e88ca5014a0f940eb82bf1a7901ae3fb840900d61bfc0b842438dbe1b9c25583af0fee10240358171888e1cec12182bd182d0276021809d13ae00044cb8171123e03a400285910bfa153411fc4650a2608ee41281f7943a1f3a0b8c3c5192d059e2c88f5b02d1059637380c78b223c4204ec151000a140c021809d0a8a154c14f8d8900fe05c44cb83af078a0f0c255891f12761b9c0b28277018e386c4b640c7800a17f401586e708f223644d689c5025a0c7c11f883709e61d8c06383f707ea27ac7a3805903ee08ec3ce816684ef01cc14c4165800a027403f899702e20f1448f80430bfa0f0c49d802b075e12ac3738503053e11e42a98d890a8a054446c89ad01b2105411682ab12da04b418f883709e61d8c13b812d00fe265c23c8151000a23644e289eb1e8e01cc11d80c70f3a0fd402c816485571b3c6e4409d8086027414cc9eb04ef19cc0028651001e265c35f86e111b227140b883af07861b645a58ee1095624ec18082f9111e094c5168a6d1d3e32ac1258ceb04ea07644604171957a09da04ec1511c8a0c744cb407f82a2003c18e89ea800b05c44cb800f174a05344f5800514620c744804005813a24ec32a8171132e003c5d2814d13d627a4002895513ae00044808e170dba277c2a284eb0086362403f8f730b7e211c427409d82e2265c0078ba513d22ee40a689eb000a255415883d105ee3cd438c8e510b3a02720b8c9e9000a25541e3901302e20aac002895513d20f1c3a982990dba1ac435587191e66149c6f882771da50a66155891f12020a644eb80e90a8a05c42c2800512aa27a41e3842b008617f42328513104a28745d586130c86093c6b08082864b07b4224429982e2145c14c4171855600144aa89e9078e1d4c17b871b0d6a1acc35586f715620d540b8853b00721d4c36e811d01960a2c2b280130bb6150a0b8c9e9000a25541e387530e361ad41aa86f502e224ec1278ab101b21aac36e85611c2e275c06489de855700144aa89e9078e325a14cc00512aa27a41e3835706ba0cbc7f8427794de006c7f8842083030c940c041259e522cf413b81251a1109e6060844c832f04fc1bf4133866e321203dc93b0caa100200cc13f0099001623d89e900f6275c00c8c7d000a2e9200cc07b13ae27a423d801908560014000819713d6053448082790532247c07a8e170086277c2fe84790c3204cc720881e853324ec1ea87b905ee0a6438c427980f6275c00c8001120211ec002814d13d627a44d689c504b2191470b80430a8a277c2fe84790caa0bfc7a08ba101921194275880d12da213c07a81ff18b23cec26f856d0c56342a00cc07b13ae27a44cb827913d605345dc801907de24ec23282590556161414e82f715de12ac1e686430632247c5ba80f517590fbe1e582a705ee3cd42598f78803327a403d801913ad09e64cb89d707de006648080ef132e11942a680430bfa09e42c28513104a28747b986130c86093c12c84c312760f2c1868c0101060b3416286f70dea131c175801884f317f4232829d09560c6420b871f0e36190c37a8bab02e2216413c893a882f0f2c7e0823887df385c4ef83ef053a12ac18c841707960f3449d891f04b203d45808618882f385c4ef871b0dee1bd47bc81711276096406480d901ea2e1c48f43ef8b0a0aac49d83cb074e12ac70b89df09d611942a3850b103e0d84159c5fd00850aae70b89df09d6096423285470a161e64412407b93d201ec0078ead082e16bc159800f132e010c20b85af02e224ec14e84ab0a060cf448082ab1d4e1b3c1f74171879605c45c58b8f0e36006c332876a883704b459e4417801e265c37a82a71276105c02186cd02b2277a20bc00f132e1bd4153893b0a06010c1f7c6dd02b20a7a03dc9e913d62e945dc83ef120201cc03d8417002e265a20bc3cb054e16bc17b407b93d627a45d283ef00f612ac49d807307e30c640d5ca430fae28740d3cba1008501ee0a689eb035601ec1f88409076a069a1f8c99713d60fbc4808391002d0fbe0a68a3087db2eac021401f803e))))) (q (q (q (ReplayFast.packedGroup 6 0x39f40138721004200544aa8dd70016260c003891f000a01144ef8a9113ae164407a804988ca144c5298a38808b002c4c1801512aa0c6423d8005004e00844cb8007123e271446c810313ae391c480804301ce17f423c8a3905e21f443eb84f109e628b450e87b703a23a8c7a187ce80730c341e18446804f27ac003891f000a002c4c1802d056226b446c801512aa009c447889b007228b43ed83f707f228e45a780f101be09547f6804880730c6423d86e7111e03f444d400b8532002c0108997005a0ec41868403088e010c60c8dd704de3a34013ce4f0009002e01c8005000e247c0108997005a0ec4186896d062e002c48080e714361f445048a29112a014404d8027088e0f7c2048a41178227ac09189df0dc20ee402289d6804f001450d8a09112a1f4453689ad11b2375c6678f6b1c4a009c37083fc80a300844cb802d07620c34002804f088e393c6eb400b800a00844cb802d07620c3419d82090672086c2208dd705461b841d18c47005a0a8c010899707620c5c003891f061a3e4c50d834713ae03641278eeb15aa227c005819916be160428f40398042265c01683b1000e247c1868005135a236422784451bae0f7c201804f0dc225b404d804513ae009c06c80e71202158412240278dc211ec50d8a410fa2282453688950e561ca4667870d03ae26fa003c02d0042265c186819d0792001c4c1802700721112013c02d03660f240dc81b1032206b416b801a800f00b401089970792001c1388021132e00b41e48007061a001400a8955004e093c5a78a09112a0b1c72789ea804f01440108997005a0f240038027061a0b0c03c8075089e06e417784d680a300844cb802d0792001c18682eb0372113a003c299000a001c3f7888f053e281a003c005004e24044d688d9053e281c447889b145228b453687db01b628e45a780eb04aa001c3e08255063211ec0168021056226b446c8dd719f20eb413a80499d3e010a013c02d0042265c1e4819d061a001456f8531018625541ef803913061b9c18c802701b23fac51c82610fa228243f78895072e315c50340278632001437383df005a0f2415889ad11b2009c03a808f018227ac4b680490b0a06fc0bf81e507520e6402686430fe60bac50482c5049e2d3a024c3190dce11ec57181b50456223c51487ef14da02f2013c3190dce07140dd858502fe314c57140258016041c03c819a804300b40028707085601fc4808021002a255423d813d0dfe009c012810b077a0124134805f00f205747ee8eeb061e0132024c02d077a06cc099801b0322089c05d8051037d009648f8027002a255423d842b00fe240409e8005004227144d688d90086158432885fd0506097412a8057004a2efc4b68049111e226c51688070fb617a44fb83dd07d61d6a024c317000a27144d688d91c4a333c7b58049141e09cc06f83491412200c16c402580fe24040108005002a25540138651008617f4141824f00ae095412e8561123e00b41878061004a0a44137804880af158400286b9026602fc77e40498bfa001432889c5135a23647128ccf1ed61c343898a0f0d42161406f83490fa21f5c5168a1d0f6e1f3c05389de804b01fc4808061004e00544aa847b085604f4390814d000a1944141824f005a0c3c148826f0116010c73b891f00421bfc4e289ad11b2223c44d8a2d0bd21edc1ef89df07fe36c41dc8821110609fc0128b68804f00144eb829f004e247c0c4889510a60122013c07f1202008401680050e0e06cc1de8feb00ae277c0ba801b04d2009a02bc9d70a8e13ac14f801512aa11ec215807f120204f40028021138a236402b846501ee038c1418ca5049e016c44a877510a6142c0e787ce853f1944002405b93ae1bfc01680050e0e1c4c0c48585123e06cc1de8feb181e02446d5801b004f017c03c857b1dd60e3a010c027004225b44c1801512aa001403f89c5135a236402d41378dce2dc41d481370392083a02dc65105a9009e0138005002a25544c186e71472282444a829e804f01fc480804300b627ac0a68983002a255418c800508f61b9c4e288d91cee382c14f8ee10bfa277c4478895004e095423c8a2d1496214c0e88320820713ac081429f8f4e0012016c02d053300544aa42778b22382212fc3710a35091610d89c28463111c10d808e823f0ebc19d407b865610a2016c0051276196408f802d12da09645b6823113d608cc4eb807b0e46214c35086e7112a3c244c187130a7e091428489e702460f944ef4233800a010c6df8ee113be1b9c17d898304de0cc411942319276096410a8004823f24ec12c811f000a01cc4f582159a3a010a08fc259000a1964141410381ea16445fd402d9276040c1c5838d120209640028659132e0c5c23d80430bfa3a8c68e885910a628744f58f470fb622547238f0913ae03d448f802d13061b9c35485070e21040e49d83170355033e5a680428073247c0278215080e10141d981b300ea00e40dd8aeb073e006c1348c6c8073047c2c2891f0366001420489eb009e026c201896d07be1c1c69a8feb0206255448089d7183600e452284c50ccd00e61c6831701b2001437086c3135a236412780390696006c3e887d91412032c0678a2914da28ec44a836f178232ac60887290e16075c4ef8c770b7e26fc29e85451a01047e48f804f00ea06cc10a83b3038a) (ReplayFast.packedGroup 6 0x381409e815b09ba05dc3b48213157607ac2ee410985f20424492824f1d9a1c8c373898882130be44928ecd131204240a8835906ba359c18a83d312e60f844f8865d0dce08a46c3888f0fde0e5c14a89f111ca36cc51f81c9053d0be632a8ba50b220272178c3c706b9025e3798096843b003c54b8201829a011200bc00f05fe005c4a040a188f60c641a487d1145233d45e0821d14b60fcc050820085bf1d4c355816f1912011607986dc804b00940224137804a04da0c0c02503010b66012832085af00941b541cd804a0732107c025041d07ee01281fa838700940e142d5804a283a119c02504650b1e01285e8857b00943ad42a3804a2cda14fc02518610a660128304852700946bd428b804a38da13fc0251b210806012820084f700946744271804a1d92134c025102d09860128818849700943b8411b804a3172016c0570059044e10180c080d31d4c0344101801e327a05bc19d023500fe1258109007e040408980b710ed092e084803f02120004089810110fe02de1e78abc807f23ac000892c804b02dc012803f139902de34a8025139a134c2668ef0804f082c05b8208804b009c012898e804f009c122c057047f1b340f0c0c30db900b60b7871e804f2704012898f00ae010c013894d078e00b447c80f303621b7422786b105160d52016c0430d8a07842a280bf005907860218027129a263c02b83c70d8a134426786dd0d621aac1ab8b5901b2161407e89bd0a9231ca012c00f029a029c36e80f3017e0092036c23f0e3601b40f08324847f06ec0c883250bb908ee07e871a83ff1b140ff42338d8e11c2117c6c306e908ae1fb8652839b0e340e642298dce0ea20e9c6ed03a5055e1c68156844f11ec178403f807e010a035c74d00d508961c58f9284431b145ab421f8caa0dca10ec38d0909086e0a8831c84331b0c1254217871a2992002c5f90009084e2f98004841b17dc002420b8bea0012104c5f10009081e10e80048407088400241f7840e00120f2c20b0009075e1068004839f166c00241bb8b3200120dcc5eb000906c610f8004835b179c002419b8ab200120ccc5e5000906562f780048323178c002418f8ba600120c4c5cd000906162e780048307178400241758b5600120b7c5a90009056e2d38004827b084c002413b842e001209ac5ad000904ce2ef80048207157c00240fd8b4a0012079c563000903c63ab800481b71d3c00240c38aae001205fc55d000902ee10c8004814f1d44002405b8e96001202bc7550009009601288f880a32f4c002402d805a26f2013c02708f600fe26984cf099a19442fe885a804f27340028751004e15145e481851382151c4de4027804e26f423d802d89a6133c26685fd08ca379a013c9cd0d0a0012012c0011379007e0d981950711006e12c8214802b0ec41d3400b87ee0892003c54b1c19001600f802d000a247c29889550016001c00a896d07162b7c15889971ae6113c6eb8057008500560058005123e00b4298895508f600540138025027a1b4c028881b00363fac134805f00f200fc148827d071e01344b184b909c90146002891f005a14c44aa847b004a04f400a8027083e02640308037003625ec1bd8c06804b001448f802d0a62255423d8015004e002c1588d73042203cc22280250182006c13d8c54804f04ec07d8fdf07ae0134114840b027900560058005123e00b4298895508f60ac40498203027e25ec00a801b1fd60f5c09e8d731619005609f8261159a0f8c206813c8017001448f802d0a62255423d8007061e0c3418380bd132e04f41c5800f12da053404c813f177e206c4bd9004800b00b400f805b002a1b3c4aa847b004e04f405380bb000a006c13d83e3066634a405e4005805a007c02d80a7000a010c028805f0016048c0a0813f13be02f4148826f08f23b9a05ec30f060e0132005c01512aa11ec00f8027027a016c29f89830632001437380430bfa1e9c005888f13ae292c2b084e91bb902ee00f8005008617f4005865113ae158427c80ff1df9029e00f805b0d9e00b4130826900360cd409d818e804f016c73b801512aa007c00589d70ac238ec72385c7004e277a04dc33904fa05bc562405b80b6010a005c0150016255203fc8250d3a07da02dc96d000e00544aa838b132e007c02880050bfa016c72389d70b2203d411f405b800e27ac02b8051000e00544aa80051c22194472789df112a2a4467089d680af0014370801512aa0c5c0ad83451a39007e0038901003e0054753401f9202001c0028073008639dc4f5801f13ae171c70889de803f00144e289ad11b2007a028c2990016275c19e80071cee014448080730b3e171c75340518016275c0c18545053e0544003800b13ae010c00289c5135a009c4ef854f1b7e13d4366883512da252c1c5888f1bae1b8458c4027800a009c2c285930b162944003804308f20a7c002847b005a27144d685fd1c2227ac6eb838b12da08cc12a804510ba214444887cf140e11844c1852115fe400a022c5fd03a232a430d881905be04d2013c007008611e414f800508f627144d688d90e26223c44a8a2d10a607442fe8bb119522d3430d87cf1e2a375c117833f05be118c190838b04ea295c3de86e5102d002e07a80050b22002c34e869f08ca08ec288402188ca0a4c288400b800a30d402140078042009c3908dd70d96)) (q (ReplayFast.packedGroup 6 0x4fc0cd81970daa05042ba8add040e0ddc5264197827e156c7aa86b91bf90636007895a830317f432886e715b504fe09f86d302cb03cc02d86dc827f00244ca800f13c904ee417895a81370c6471740878ea61b72004c0f3001206c40434009851a0022043c08701360df4060c0f10db9026e0788180810f2b1419c813b00120a0403080c106fd002604d8009010e04ee079817a8013002413e80f102750026078809b00120594174843f032d04ee09f837b16ba013204dc13b013506062268a2505d1021e03080c103021b3c043418183020634148809b06f20ddc22686db02f506363588287051d06063588181050a0a3a0c0c0610182026c078844c82cb0a4404d806104f1035e10381e50099026627c80d681231ce439e809901220bcc0c6416383be0132086c3c7155e149c43387e9021a0bc2058c163075e02c20b1cd8b12e904ee18583388267355c09988f112ea149c1788aaf1be904ce1dd83c712e9025e02b8096820f250c374890c80bb1974188401d81e2042200bc01d120e017400089dd002e04cc6b38ed706e2041a099c01701f60074483805d0002277408c810500960aac5d28a9081f7017400e89070002277407d8ed709f2041e05f82da81f7005c02e801d120e00044ee8d67023204140258117124a07e40a680430556206c2fe8e77152213d42a983df0a72060c6f184610f9e21644298807112a10e43d382ff0dce25046d0898880bb26740f8899d002e03ec4f8805d075e041c3558b5b1a262c1c0658ed6820f005c1948403075e00745b1836d119e09f41cd40fb933a005c1e38ca3012f0ad410e405d9312249400b801d120e1b9c6eb8a95047e027c001854513ca19440b0401781f6375c00e8907035e041c04b89dd12e601744f2811113120cac6d08133002e10f2099c01d120e25cc04b89dd00ba2794096854b020e200c3d0816301b20dc405f8fc882230f8418f8a84820f025c4ee8107124a045c0ad80bf04bd041e07d801d120e07e47b8405d829a0172081c15b124903ee04b80a593ba027e0a6807a812f00744838001012e15140a6809d9bae1b7204bc465003a241c000899d01e2025c416801d120e25cc11f80431af2279204bc01d120e00044ce8a13013a249407485130b0a164404b409d803a241c00081f11339025e4f887730581007604b89dd0b8600744a0853107a224944f885910149007604e801d1339027604f85c3012e27747ac83c7078624944f889410b22197404e409f8b86025c4ee82671dae250441089e50a8e027c4ce83c7075e0f144f8898902ca249204fc267128200760a6801d0089025e0888371012e09ac150409782220d641b8901f065a213402f8d671cee040c28d802902fa064473f406b820e03ec426406781fa1c5a029c73d031a083201cc5bf09ba0822009c13b0099001e0dd8038800708044c9800713b60f1c001897f055a076a001c0530402264c00389db078e004c00140538402264c00389db078e2774722809703ce06e4227400380a60bd422383df000624dc180877d1236010c32a88d1134a08fc15a89d512d20c7c033884f0c2e11a45d881810fea2192033ca2d1761016659a8a711969014e37680430ce6000c49b877d12361954029868d10de21e44388a6d0f9a214415b82bb05520a6c14a806700b1014e0218003126e1954029885910ca185c23e8bae80a71bb40218673000624dc32a87cd056e0aec14d8295095a027c0298a6d00b3010c35f88d1134a08fc10e89d507be30cc39840538ce619547e540138402264c00389db078e1df448d8043000624dc32a88d1134a093c12d8355062a1ac435a86dd16b21c6479986690c6608fc10e81b9026627541ef80130e7211e417a89dd175e19cc4328a2d0fea21bc0c084e10d19001e00189370caa001c4ee86e100a625fc0a1888f112a28b442980430bfa19cc5d7860f08fa3602029c00713ba08044c98b5b049e0852003c20113261b2c003897f075e01aa003c201132608fc4ea8e4501e623f42a286cb04861c840018937008601cc6a98ee1049e096c129800712d20ca46cb8b27081e3c346b3400788f217f446889a5063e39a4096827304de20dc27884f30ec6210c0298059049617242708b411812001a02cc31f0bfa33d473a87e110b218c416c405380a60164148824b038e0ba2100c00f13ba0a7c0078200855b000c4ed86f903ba098c5ac41db8656111c22482e91112076c38083a316b62af415642f985d2113215ac0c10406002210ec4470892075c17441eb88260ba201cc16f1161000e00180391326003c4ee821d00e500e615a83c304ce00e418681eb089d000e00189dd001e264c186800313ba003c4c983c3056a111c227826703d5000e0018993040b0f0c6cf820480070ad4166800305f10b361e88a7a83d70b3416280af03be07aa15ac2b513b6199433188b107a21bdc0dd871a856b084c4c983c319320ad4442826d196625a417d820513b90bee6d0897f0dce393c1fb888f14da32ac02142b58426264c1e1832f1401020636a808084270ad410942f9843a23f215ac21d053f086c47e422983ae080c0264213801e27720f5c2eb0099072636881850e7904261d882b5088e080c0274101837605bc080407b817e1b7200ec2ff056210ac0538ba501e604244ee801d0222072403d8988839303cc1ca86e707b2) (ReplayFast.packedGroup 6 0xb7c47488fd054e00b414f88ed047e391447f8087120e1ac455880d90ed90a7e18b8e331c5d0a661e683c7076a0f2c47488ed11e200b404386af0086026c06c8e3301fa146a0b5cbab02d6213a146c1bb02de3eba13cc3df07ee3bcc223423791fe00044ea41df8d9a05340078994831b00c447940db81b6077c146873c81db0c7c1fb8b4281bb010c076895b116e09e44768237031a151406180bf12a625445d880dd10b9049e093802c850b0304021416b8d8a11e44158a2d1c7e0e4a076c0ed04f223b2076c0ed1c8a0a12076c28501da250c20780c312a602fc4a885450e9a22dc11b80dd105a1b2c0218323188503b60b5823681bb11942758a1310a2186428586150f9e03b406e858d054505ae0618953017e25440218d7902d620b2147c6ff08121cea142c21b128d08de11b8947001e256c13c821b11d909e60798284846f256413c80f3018602fc476895312a208dc09a8c1e846f09e405f89510186254c07988ed046e256414782958d02010a147c0d901d2242c1e680bb038a1c6c38f84c91a4109e64ac818d04f109d64128a1d07d900e6370889510e6228c38586890e4e161401c418d831a003c4a380430dba0fa435786ab04ea254a146c18f05d101fe2a384eb08ca142c03f8d76850b0a140c6c0f100b606344a3428582be003c4a38e170dba254c35786ab008609d613a8e1112b109e6322895a84eb254c1408bb103f221747a48950846f2a640078ba48463190c32a82219f4600b2060c6510dce10ac2fe80c10f4e223c44b8a2d14da218411086730d7e1ca467c861f07f60802110c6e70ca217f43d3889510a6183c0a6846513ba07ae078807a818317f432886e7018219cc27f814309161b640e38d81116e0b741fb83fb04a602ac0b8c22104e9030637383c112b5023e3398200804b244c04780c11246194437380f1047e010c48e85fd1be611e40b8891b15ce11945d5854709d6213c40683e51aee292c51684df0b0e0d9c11b802482e3010c0b8807a821b2af413c40c188561d4c2938d1504f2000c060871f0e3205bc5b540c1821a23a43a9804308563454321823f012e2474486854d0181023e485808f12461d4c02181eb124a053411886448503190c32a871904e70f2c016423180f603cc061891b11d22474077868083d7242c047892300860c6437681eb048a24720f5c5fd0ea611ec5d8885d10a21e445d084eb005a246c1e5827303c71aac03d408f92160e54383808f07b60ac40f1892500861d3404786e70ca20c6423d88af0bfa281c770888f112a095412e8a2d1496214c307846512362a4472c847903a20b620f1c2b10ca20c6423d88af085602be727888f112e1fbc5368861015d023e3288a07112a214c04781a70059023e047842b061a078c492874d00e608c40f541e385621944503889710c2223c53687ef063211ec45780ae811f1944503889710c2226c3ed888f14da1fbc373831908f622bc215805d169e00b4127808f124a02be0e98cf903c60802047c30d0e9a07ac22383df011e0e5c0578f8884f329bc3f4842110cd07ae22481eb089d09ce38d82a711f509ae1d883cb130d08ee1dd823a84d313bc27682d484c30b8448c41f789da1624285401383ee004a005c6ed0015097e3078a1f1435096e1f5836e84871f6c40382c707ba3eb41f582bc84431efc125421584761c7c35986f5202a1462104c2bf1c4a0b5a100c68b04021a22103c7a71632223a100c0ab0531079e02b823a83cb031413041e38ce6010a046c8290fb6085a016c043041224fc0f280f1085608040a8808d0a8a030c05f8939126e13ac0f384c3125600b40418717078e0f342c28927121203bc18c8bfb03c61ec2016c209127e07940f384c31256023405f893701e208043b986f50dee32340168e89078e24240f1892683cf190c04680c3127202fc49b84eb03ca08040f382071251079e321808d017e24dc06189390a8a0804060c12d07c902360f280f104022a5449480c10d561b340a68939025a023432181e7126e15241f241e7841224fc0f280f10402054407e823b16b2079c493408d841224fc0f280f10856080403384c3010624dc49583c707ee023449340c181820792104c1e501e2085410080430ca217f436e8a950d7a1b340a6892912721b843398bb108f2216c624885d09ba16fc4488a47041108560618939017e24dc2a282010ca20854494812d07ca010a0e6c1cd093508560618939017e24dc27581e50402010c103c6811efa036407489271a6e344a0f2c20103ca24b2095c54b08f215a4296822104d204ac73c420191d608044a081f180b607c2100c0430bfa003c339892d036203c4100893708ca081c49f86510dc2368c0db82f51735081e00489290d7e17f41718e17125624e418f86ed09d62c42100c0f101e628c454886af0d5624e4708893f03f303f44cf41f18d9601120f3c7150086190c47581e5125a0ed41e6892b12120c6407381e312821ec432283490fae28745d581e683c7039c0f886cf0d9a24a449c83f7071a078a0f8c0e70dba030c49c876d03cf02fc49b41e5801e086c4a041df81b608a422641c79d1a393a0d7c03b1d2e146a0a1cb090285066e2a4865d02c1065e2a680c682831f643eb8a3b143a381a09fc197027e05040cd81af1c6a268c13e81c7009a07b473b8c40838f0184103817a835f))) (q (q (ReplayFast.packedGroup 6 0x24144f1897101d2186440f882b1af2010a03fc13104b501de00580dc80df03cc58e40598a9613ac0e6405381ea05ea024c0e702ad00ce15a844e805b012c43f400b80161b2c02d807b0016016c36586dd00de00cc0c6800b00b6000c0168269053e12ac024899b0dce1514061865100ed00fe23c84eb08ca17f4285881f105628b40ff8a4b183a1edc1b388ee8067002c02d86cb008a00b4024826900b6000c00086cb120a23a42c886dd018623fc001800100fe2412016c06f0016016c365807b0dba0b7c0018545018603cc019824f04da00b401f887f120a0cbc64a835701b2028a01fc001132a266c43b8651174e325442b8911147605a2016c00b00b61b2c36e80f300f6000c03787210ee600b2019c00b00b61b2c36e80f300f6000c03783550d6a00cc016c027000200b2019c00b0d96016c1aa86b506ba1b74079807b00de000c01f832f023a00cc064802f065612ac659805305be016437380b90e72024450582af1962058a05cc199031e108c026873b017219ac17a81d4819302ac39d82e705da058a055c2eb05ca058a048c73d0e72083450882f309ce126425e82af0559014e005805b0d961b7403781b9035a06541338cb306aa1ad419580910116014a051c8ff11d213ac05185910d3a2f3203bc001132a0584488406f840a002a02cc0771209002e005805901920b6201cc6510dba1ac435e804306aa19cc127803910a63a8a02cc00b010626740c6806f13361b8402c895f152a32ec06180bf12222654056800280b3002c041899d00de266c32886e1131606341af81a10086062433984ab0432039418f88a91db606dc02c87e7015611a411940c9823e099c10e82b5089e08a45ff82ef052102d637a82a6815b19440b340a388ca08f2041c00f029a01ec36e80f3034501be024888d02021bd415e80828017002c0c484aa8017029c07d806f01b203c4053899d0062266c051895f197624440058ae50b22008644a877510a60082005c6cf06521b8407882e1019202fc08281190016051c35d80430492081c66340a3814e03c44cd899d0dc21e9c07880e5133a02b4447406f81e2029c13280a3054a26744cd895f07ee099c0378a8706b2244435c811713262b9444780b5018608ba152c0a701f5099605180f1014e068407dc00f01f627c20d0c5150319045e6b380bf0a36060c37380b50a7a048c3d380f1111e28a408b899d167a257a05ac6e701e2359c08b899d031a26544af831f07ee0682005c6b9001602d404c826d06b102d635c826506b1002e27a84f909ee1ae405a80f105fa0a94255800b0562003c07d42b189ea0634155851480171944155800a854b0a7c1528c6a8017301413280f10dce1c3444d800b022f003c00b400b8d721adc4ce800b12bd02d605f82690562056c08b82d70d7213e429080b506b50b860d189928563056c08b80bf0a35032607d80f1001e264c02180bf01e2003c36f86b31c9e38444478b19132900b6064802c84f309e4016421585620852135c26b005904ee158813a840b0814016401d803a00b2084c1090059005600a802c817b02f401642df993200b2131c2b104c50a9e153802c8447088c01642dd873a00b201bc0370059028e051802c82bb0574016406f80de00b20d9c1b300590b6626d802c85af0e8401642cd954e00b20b9c17300590b2e576802c8243048401642c995fe00b2162cc1500590b0e5b9802c80eb01d401642c1861200b215ec66300590aee158866880f301e401642a5854a00b215bc3d500590ad6186802c855b0b2c01642a9859200b2151c66500590a86162802c853f0edc016426584ca00b2136c26d0059099e133802c85330f24016428d877a00b2134c3cf0059047e1e1802c809f0ebc08f81db0626013a0bdc6e70b22144c41487750fb622540bd8c12848303cc002820b0976139a0c4cda1005905ee0bd860b156905ee3ba8895103e095412e847b0dce0c6455a8a4b0c96196c1344163858600b200fc01f005903961f08b1e81ab05ec065817c81930f44166871b0376090200fc15b003d01ce001895080930f440164027814e0324479800f120e2ee40a68299005a0a7c47680d500921c5c33186651f5e062439e87390416009c179816280930324479800f053e23b448382a111e20c6403988ab11ea161409a80fd051a23a447e86231c6628e43ec87d714762874072804908b61a8c28284ef09da079411c404991e623b4007890700e6012214fc299005a0324479800f120e029c16683d1053d035605f88fd018623fc27584650a8a0a844788299005a029c06488f3001e2ee4483807301aa1c5c17b864307aa23a47198141147103562c28135184a0352150c299005a0324479800f120e029c1df8fa3053f0bdc331828c85330324479800f029a029c14c807b11f90a6606488f3001e05340538bb9120e195414c88ff008605ae2fe816a85330324479800f120e030c3224275843e287c0de40c9814e09d4064802d07962e3c7d8871a819309d414c80bf11fa030c47f80a7053e1ad464482a111da0f1c558835501b2093c06442a184b2032406c80f511d23a2405d83cd17090a7e47e8b590e3623b41e6825911d238cc0644275853202fc47e8465018623fc2758545014e161416f850b050209d214cc043014e0a6414f871b0d56021a14fc0a7152a23bc09a80fd051a) (ReplayFast.packedGroup 6 0x26d4470847b00120ad402189710586113c22682790bfa19cc1208fbd08ca16fc0f680f50e62013411c88a911420b3c12e82550fea214419380ed1756189c6484019805a004c0088029009603c400a8018805b004c01680110052006c06e402d8086004c007899b01e603c4008802901ba096436e86cd00de278a014c00f02a2002c0c6865501e606c40648043005202544f140298ce603c40058039075e3b4425582f51736050a00bc06101aa18a2002c0f103621b343678241000a02240598dec802300b4009800f0022276c75789931c2e010c4ea81b1176221744288017003f0ad4139844e802300b4009800f003e11ec008899b029e15840538e4903f10046009802d003e0044014805101e20ad40d8844e8053158404386ab03cd0046009801f002209cc1da84ab0ac2021c02186af0ea6385c71d802901b2026a008c013005a007c23d85610012010c4b8867300a209ac37683f701e228c470b86af13c600a45d880ff0362217c31488a300220902028c0f10086385c0ac89e2803f1584007815101ba007c0c6402d81e600b4025c0130dc21944727888f112a225c5168a6d10a621840078031128e11ec46180430ce617f46758cab174209840ec8200805b007c19e8013008603042fe84ab09fe036a00fc0f101ba01cc6168a3080330a142554017834e01ca009c01712b60064009838d120e0e2c0a680f30139004e01689dd002e256c00c831713722394025806b1bae004c012803d1412286c1a380df003e20044488e25199e3dac0f2401f91ca26e400c801712b6007c121889a807b200c44a801f9f5a3dac0fd83eb0385004e00b895b005a277402580bf003e262402e8012803f00b44ee815b033a01ac6eb801712b6012c05f80191372239437383e1003e00f428d80d9021606d450d8a41120e1f4450481290fde200c44a8b2f086a281c2b7811a807b00b44ee804b0dce01ac6eb801712b6006418b89b911ca13d404c89e5045a00f40288a030fe2286c1a380f9165d00f61f0831717820ae408887df145203ac0fe81f514061ffc7d6828a803f00641f0804b0dce056c0ce801712b602fc18b88e5007613d44f286510f4e04dc3bd888e8027056c0d9828d003e0e2404c811500f20b742908013007a02aa035c02d0149012e0a68ba500f500b60a6802d120e03cc0258ba50db9012e0168907009626746eb81b108ca267400b895b00320c5c15980430f9e2cfc42c82b50fb6113c7c9805f85320092025c01712b600b400c89b911ca017c40080511f5a012c0f983eb1ff9017e00b895b00320c5c4dc88e51406224450d834708e60afc0d28e2501ee095416a4051804a005c4ad8907003220043ef805f00a20fac0e5868280bf04f421580f3003210f421b82ff07be03944c481b3051a01ac166817d02ea073c02f82cb1099014600c88011f5a21c4472820f015238aa025c225147a07ea016c02d004a00044ce8dd7009627c43b98f4f161d012e00b895b01de006410b86510a9a11940a0402d802e256c077802d0fb21f5c5048a1d112a28ec2a68001002e256c0778051009627c2028c65104ed012e4ce87730ea60a041f6402d802e256c50d801980320144016801912e6005c4ad890707222ed465183a5048a053403d8043004a27944ee80e70d0100b600b804b0fae2874016813b008501460a68050809700644b9801712b6029c0168083037a267424e8988805b00644b9814d014e020c5dc8101133900664f88973029a00b448380f3027e010c02580d900323b644c486e71dc2005c4ad847b11ca097412a83430171006606b817d02ee018400c40b988f217f43288a070dce06044478463145a292c0e8827e809725cc02185fd027e194400b895b08f6239405c817904b2095419f804b1312281c3738181111e28b452584f109e60a4c23c81d0809725cc0a680430bfa04fc00b8ed90592035c5f289dd02722134004804a8173005c4ad89730ca2041409f8009029a010c02e85fd044e2f944c489dd1db20b2406b8139109a012e02f810f01f500b64b9814d002e256c4f88151020626745da81a300f602fc0218e770ca201742fe804b020a034c113854b131227941dc8db109ea05140c1803b035e06cc016404b82a227c4081899d034602fc0a68973002e256c5da86510506093c02185fd00ba036407380b91dfa009423086b909ea13e40c08bc315122624025828705120572069c5fd002e256c23d89b9020a043435086e306921f443eb8a091056287444a860f0e26118423185850256034c4f2410d8bfa053403d870d111e22540ff885313ca183c6d884610306034a082c6a70d3e2d241a44103829a005c4ad80f100f627743028042820309cc043812703721c6a02ac055041903ee2f6817c817702ec012404581e20112064c0f1047d02c648289e307ce261a012c0251222003c492821b11d205340b240258086009448780db0caa032421580fb0d9a24745d8885d10a2095c5d580dd0162246a07dc65501e201ec48d8bab109e28b45d881e11239036e15a801c819303c4012890f124a053437f840901b6010c0e4807b051e0b9c48e891b003a19540b540b18162043205cc0d901ce040c290408d81de164404685128147197423280ef04b2028c24d86a70d463e1c78440a384b2197441488250fb6287421d8f08814303bc1c680a08123)) (q (ReplayFast.packedGroup 6 0x12ac373802180422ad2000c00100b6027a008c029004d00060028079007a00a4000807f0cba016c0a6804305fe1b740618bab046e21640088ae70156201c477836906ca10d201ec005007a035c02d81e0807b016c03c8029046e00f4008c00100fe194402184650a8e2eac0c0884f002212aa01ec23700f2000447788ab11ea01fc0a6800b0ca2037429a804b007a12ac0698062813b1644063869f013902de055836515cd029e05f8a94813b197423280cd1e2101fe013890480c70c5c275838504aa097403187d1141228a444a807f034a0afc712827105aa1ebc071812f0315018e12e82550ca20c5c23980c50412223c44d88971452201c430807f1f5a092c181843d086a3c041ef810c80c303e47a3800901aa075c114827d158a0e040308335005e01ac0a5401181aa0cc407280630702048c1378010812b03547a380bb01f2113417481030026042c047c0df1961022e7a3809e810302ec7a380fb023a112203ecf4700be049c227844902020482006c1290019010637c80410172077203ac173022601be2238449058208a2036c203194d01a61e387530439019e07e80bf0429018e06a80e5070500d615482a1006a01f2029c0f91e8e1132026c3af114d00ee2328052806f02ec08b844e8063040407f804c805f035407c8012801b046c38f4005808600340348079005e00a473b80051336019c31089951c22057a017c00d0062251c4af8317000a266c32885fd08f6019c0348079005e3bf42748036805f00c44a3895f062e0014017899a806f01b43708dd6805f03646eb847b0dc201b4014853502090036002899b0ca217f4018894708f6019c034807911861b3c36e800d0d723ad4198803b12ea16143738a071dfa3b84447889b112e036408a810f04b228b43da886111e6359412888bf011e375a006c06700d201e436786dd000a266c32885fd001a3bf427a8036801b019c03480790d9e1b7473b8031128e00144cd80d902f20964017800d01960ee401bc0a713290036033806900f21b3c36e8031001a21da017c06900f2034403386cf0dba00144cd802f1bae3b740e382f51bb50036367800d15b2206c0f480bd006e05b405b8bc300c636c4045807501d6044403782c48063019c002899b00d201e4018800b0cb2010c04e8095015221dc15581330dc22d2c040888e813b019c018809d00d201e436e8725132a010c002899b014f38446eb409d80d201e40188725132a053402180051c22266a033c069017e01e2002c043013a251c0348079017e03f405380050bfa04c435786ab0d9e2fc428d806712be118406c864304bd04c6034813100f10276053818d006204dc0348079008639dc09c8995176202fc04e8865152a25d43f3895f0342106a09cc6cd0aa62a540a4413780d201e405f8ca302bd00160348079000a23cc28a86cf0263029c03d410d8cd60432034c02911e6010c2fe81370d9a119409889470a06030c09986dd00d2266c32887cf0dc23df442784e9163104de4ca8131128e230c09b8059027104de4af8137027300a447941378262251c0778137052a265209bc131128e03bc099854d026e1e5c4cd41378d9e04c44a3850300d20782098c131008504d61fb8142826304c40c6800b02562654099c14d1bae0782095c6551756215c40984650a9a11e4340812b02aa121a098c18d001604c44af8655175604cc4278853105622546bc81df0dba029c5a5899a8263002c09881338caa2eac4278a2d17623372098c00b152a19545d5884f145a029c5d8899b132a1b84040412b8caa02aa03ec19d00f900960e08024825304d4012407580ea009208ac1150049049e1088024823b0ecc012411b879a009208bc3c500490446390842480271cf4009410d8e76004a085c73f0025040e0c780128203104c00940ff8822004a07dc409002503e6207801281ef1cdc00940eb8e6a004a072c4190025037e37d801281af1b4400940d58da6004a069c6ff002503063798012807f1b1401f40b9876a098a050c00101410046362801081670dc47e4407f8d9201fa055c54707c902a627c82da814b320403c409d8df208ea04cc3af03b5025608c8246800b064c002408784263aba041ce47000901e61098992807b164407a822514121dbc228803c80df0a34012404b8716012a02dc05b002501b66db870c80d7061400940618d6a2fa202ec1c50049014679489bb1f25013e0128299037d012e18b83e1140e04dc163889a807303a40738950805b0a5c14d82d4800f03f4003402983e2001200cc47b0d86250a008c4790755001602180190026003c0a880f3014e004406e818d078e0114064806d0009004601484ab0032029c0088013005a00e409a802501ea012c0d8801e8073004c0088019005212ac01680a7001e00e444682b7004a03d4025c00f1c2e1db44ca4039814e03cc0d88e1704e601b4105402d814e03cc2fe800f1742026c42780f506c2009470b84eb0dba04d44ca86ab161d00a600c80a700261afc0078151072a08c4014802d109e216442b8a2d0fb628ec5d78e1700720a745d88994807300e406e82590022161409a802501ea0d34353850d08fe144201cc0a70026003c0a8804f031900b65a6824f04b204cc06e4029814e088c11081bb002a0b4a00cc013002200a406e800f0032266c01680f1002a12ac18c86ed0362) (q (ReplayFast.packedGroup 6 0x37423d8001001e0014468865101b625fc18c80ae801b00040078005000600340058029002a01fc0098017002209cc348401781ba01fc0778341048a010c3408e98802b000c00580dd0002003c00286e10ca2004c07a85910041003601480030002003c002800d002702ec02f80f1006500460788074801b0034000800f000a000c06d400d895600342c8801101ba03d40da40118006002a006c001001e0014001807f00220034348401180060004007800500ee33fc3eb8a1d0fb21ecc07481ef03ae08a410181210d2209cc008858502de06a40328013006a058c321824f019d004e000800f000a015c001827305d601ba008c001001e001400180770d2209cc1678b8d0c8600441398b8d057a0a8c02b80751991004667f87d7143a11ec18c80010dda1f4467d87ef14520fdc02880ed16de0e6411a8187175608ac09287bd04ba09ea004c0290011003602b801e801300040078003001a0014004800b01ba004c1a08010802709cc02b81e303cd004600180db095600044b880f100860fdc54889e300e202c2006c0030002194400282b50012002c06e8019003a12ac18d8043140e19cc0e386d9111e225c02382d10fde29b443081d30401002636781ea8007000400780050022000c37080f1008617f435f8015145a29b430f8e9f195633ac1ef826103b202642558ee10db204d4129830102e1000e0088001001e001407880c90052010c03f85fd000602fc03d80a701521ab435886af0d5602cc0fc88a7023201341a989e312e222042558bb108f204b418f83f710ca39ac3fa826f049a03b2001c0110002003c00280f1008617f4014807f01921954001846517561534095884f10ae278c46a89a90fde28ec00683c703ee01a4074802b012e010477f851312d612ac277858f0011004600880dd00360002008c0dd0002003c0028011010603c403f801300ce00341da80e7004612aa009c259000219540218a91169a054c4f1401181ba0044009801713b5004e000800f000a03c40068245005238cc02182590002003c0028655169a026c42784ab145a1be426183b500262ec431b836d12d5004600880dc802f087c4278a2d00860004007800501e22ec475e89e30d9a1b72008c31703560e34014807e801b0004007800501e202ec094811b001a0a7438d86f505762e8c0084003810e000a00ac0010caa3a12008c4c90029002601680ec8003000404580010012004400b83c7023600e41da84ab04e60374011c09b008500460088008802f3d1c036803101823d1c22480170216064438d40158252017402a80248027077479982ba80130004009842b0116276c09989e3002a025400480431776241200ac015085604cc04589db029a25c401180450121008e215813313c6022c4ed88e11e8e02ec04082f9089212ac0448103022e090406e80a112090056215813313c6022c4ed88e11e8e03e4080803112e200f417489050122016401b80dc8027000400a8012802f112422381d70109004e7a3801301f20184017810b011e1132009c42b02661944045814d1e8e005c08580130dbe037c02180290dba32c433f8545089a024c0f780bb0046009c0b38969009201ca013c9d50b223bb2011c04f11fa164401f4017885604cc7a380fb020200c425582e900da1b9c00b8023004e016c0054027885604cc328808b1d323aa404e816700bd008e2158133007a194403e401781f612ac373842b0266022c00b80270076008c0cb89d48077005c018842b0266012c03c808c804f005c7a3803100da0404174842b0266022c02f80370046037405189d4802f03ec25586e71e8e00c4036820302020ba421581330116005c013803b01ba01cc063800a8077018c71988ff11fa0384477402780be00dc1f880dc802b000408182e9002a01840294015802a00040818f470075005600a810300d600041748f4701f600c425586e7013e009c036805b80b602767a3808b013a000c754409d8336045c05180dc80b73d1c74c808b006e065c0014027800203ec255809f002a027402d802381f612ac1ef8f470116008c4b48073004e09644dd8bda80471b9c0cd802304ea041a02dc10305d201ac7a3808b00b6275204fc00101f612ac3738031002a01ac7a3809f00da047c02f80dd1d320e3404580ad12d1027e0008031002a01ac04e808d009703ec25586e70062080c1ef8f470116002c328806d01ba017c18d804b02ce1f7c5e08968811b3d1c4b5808b0016275403680dd08ca023402f409d80020054035854b00f3022c2a689d4802b040c0008f47002a00ee17c81ad02bd005600081030076005432e806b006201e401e807d91fe23bc04588fd016e010a03cc00100d6040c01d8031002e03ec255801505d23d1c01e808b11fa016e13a80dd013a00da01ec20300c5005e1018545002e016c47f403b9e8e03e403082f8802b0004328800b01ba040c174806b1e8e005401e804f05f206c4045804311fa38cc2fe8be4802b002c06e810305d23d1c08484ab0ca201ac01880f7040601b400a805f00b6018c47a88ab011600ec47e406381e6005a02dc2030a8a005c045854711f9013e47f81b105f1012e3738a030fe2224451c83990e2203640bf819f0b0a013a00ac00b01ba3d1c47f807d146200544ea403d8176017c225402787be03ec6da8bc0802b03d42c88f47002a) (ReplayFast.packedGroup 1 0x60004004800f000a0034078800b13b6029405a80068017003400480030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261710 : (runProg 6 (evenMask 217) (s2261710,get4 s2261710 0) p2261710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h48 h50 h56 h58 h64 h84 h92 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2261710 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z782 u48 48),Z1579,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z304 7),Z3839,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z999 84),(R u36 Z1825 36),(R u56 Z2862 56)⟩,⟨⟨Z472,(R Z3953 u48 48),Z472,Z472⟩,(R u56 Z1198 56),Z2112,(R u121 Z3149 121)⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,Z1598,(R Z2619 u52 52)⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R u101 Z1899 101),(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z3975 u115 115),Z491,Z491⟩,(R u57 Z1250 57),(R Z2169 u122 122),Z3211⟩,⟨⟨Z663,Z4083,Z663,Z663⟩,Z1489,Z2365,Z3434⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,(R u65 Z840 65),Z1642,Z2748⟩,⟨⟨(R u1 Z398 1),Z3908,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,Z1291,Z2221,Z3262⟩,⟨⟨Z702,Z4116,Z702,Z702⟩,Z1536,Z2394,Z3505⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3789,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z891 84),Z1712,Z2773⟩,⟨⟨Z447,Z3935,Z447,Z447⟩,(R u7 Z1149 7),(R u56 (R u36 Z2030 36) 56),(R u57 Z3106 57)⟩,⟨⟨Z560,Z4036,Z560,Z560⟩,Z1343,(R u124 Z2265 124),Z3321⟩,⟨⟨(R u71 Z740 71),(R Z4142 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1554,Z2464,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1583,(R (R Z2537 u114 114) u115 115)⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 (R u84 Z1006 84) 116),(R (R u36 Z1843 36) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,Z1210,Z2130,Z3166⟩,⟨⟨(R Z621 u5 5),Z4064,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1393,Z2336,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1605,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,(R u121 Z1265 121),Z2191,(R Z3233 u64 64)⟩,⟨⟨(R Z678 u30 30),Z4087,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1497,Z2369,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z853 65),(R Z1655 u92 92),(R u56 Z2757 56)⟩,⟨⟨Z410,Z3914,Z410,Z410⟩,Z1126,(R u101 Z1941 101),(R u57 Z3015 57)⟩,⟨⟨Z540,Z4020,Z540,Z540⟩,(R (R Z1311 u30 30) u58 58),Z2227,Z3294⟩,⟨⟨(R u7 Z707 7),(R Z4122 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1540,(R Z2406 u48 48),Z3528⟩⟩,⟨⟨⟨Z264,Z3803,Z264,Z264⟩,(R u84 Z902 84),(R u50 (R u36 Z1728 36) 50),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z453,Z3939,Z453,Z453⟩,(R u71 Z1167 71),Z2064,(R u57 Z3116 57)⟩,⟨⟨Z572,Z4041,Z572,Z572⟩,Z1358,(R u37 Z2278 37),Z3327⟩,⟨⟨(R u71 Z748 71),(R Z4151 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1558,Z2471,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,Z1588,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z328 71),Z3874,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z482,Z3965,Z482,Z482⟩,Z1222,(R Z2142 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z631,Z4069,Z631,Z631⟩,Z1406,Z2348,Z3399⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z817 1),Z1614,Z2722⟩,⟨⟨(R u71 Z365 71),Z3898,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u37 Z1912 37),(R u121 Z2938 121)⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,(R u121 Z1274 121),Z2196,Z3237⟩,⟨⟨Z684,(R Z4093 u115 115),Z684,Z684⟩,Z1528,Z2373,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z869,(R u37 (R u1 Z1666 1) 37),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u65 Z424 65),Z3921,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z546,Z4025,Z546,Z546⟩,Z1319,Z2250,(R u124 Z3302 124)⟩,⟨⟨(R u7 Z719 7),Z4130,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1544,Z2415,Z3563⟩⟩,⟨⟨⟨Z284,Z3827,Z284,Z284⟩,Z932,Z1756,(R u56 Z2810 56)⟩,⟨⟨Z457,Z3944,Z457,Z457⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1365,(R u37 Z2291 37),Z3334⟩,⟨⟨Z759,Z4167,Z759,Z759⟩,Z1563,Z2482,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,Z1592,Z2607⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3878,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1030,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨⟨Z486,Z3970,Z486,Z486⟩,(R u57 Z1242 57),(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R Z647 u69 69),(R Z4074 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1470 u30 30),Z2358,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z827 1),(R (R Z1630 u30 30) u64 64),(R u101 Z2738 101)⟩,⟨⟨Z386,Z3904,Z386,Z386⟩,(R Z1100 u30 30),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨Z520,Z4009,Z520,Z520⟩,(R u121 Z1280 121),Z2217,Z3258⟩,⟨⟨Z697,Z4101,Z697,Z697⟩,Z1532,Z2377,Z3479⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3783,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u50 Z882 50),(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56)⟩,⟨⟨Z440,(R Z3925 u48 48),Z440,Z440⟩,(R u7 Z1143 7),(R u101 (R u71 Z1999 71) 101),(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,(R (R Z1338 u92 92) u122 122),Z2256,(R Z3314 u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z4135 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1550,Z2430,Z3569⟩⟩,⟨⟨⟨Z290,Z3832,Z290,Z290⟩,(R u84 Z944 84),(R u36 Z1773 36),Z2817⟩,⟨⟨Z462,Z3949,Z462,Z462⟩,(R u56 Z1186 56),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R Z596 u92 92),Z4052,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1381,(R u101 Z2310 101),Z3339⟩,⟨Z770,Z1568,Z2486,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,Z785,Z1580,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z305 7),Z3840,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u116 (R u84 Z1000 84) 116),(R (R u36 Z1839 36) u52 52),(R u56 Z2863 56)⟩,⟨⟨Z473,(R Z3955 u115 115),Z473,Z473⟩,(R u56 Z1202 56),Z2117,(R u121 Z3150 121)⟩,⟨⟨Z605,(R Z4058 u48 48),Z605,Z605⟩,(R Z1390 u92 92),Z2325,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,Z1600,Z2700⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,(R u57 Z1251 57),Z2170,Z3225⟩,⟨⟨Z665,Z4084,Z665,Z665⟩,Z1494,Z2366,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z843 65),Z1648,Z2753⟩,⟨⟨(R u1 Z402 1),Z3909,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1123,(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨⟨Z531,Z4017,Z531,Z531⟩,Z1296,Z2222,Z3263⟩,⟨⟨Z703,Z4117,Z703,Z703⟩,Z1537,Z2395,Z3519⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3791,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z892 84),(R u50 (R u36 Z1724 36) 50),Z2788⟩,⟨⟨Z450,Z3936,Z450,Z450⟩,(R u71 Z1158 71),Z2052,(R u57 Z3110 57)⟩,⟨⟨Z569,Z4037,Z569,Z569⟩,Z1346,(R u124 Z2268 124),Z3322⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1555,Z2465,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,Z1584,(R u50 Z2548 50)⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 (R u84 Z1009 84) 116),(R (R u36 Z1844 36) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z479,Z3962,Z479,Z479⟩,(R u84 Z1213 84),(R Z2138 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z623 u5 5),Z4065,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1395,Z2339,Z3386⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z810,Z1606,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u121 Z1268 121),Z2193,(R Z3234 u64 64)⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,Z1498,Z2370,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z856 65),Z1656,(R u50 Z2758 50)⟩,⟨⟨(R u65 Z415 65),Z3918,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1127,Z1958,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z541,Z4021,Z541,Z541⟩,(R Z1312 u58 58),(R u36 Z2232 36),(R u124 Z3296 124)⟩,⟨⟨(R u7 Z710 7),(R Z4123 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1541,(R Z2407 u48 48),Z3531⟩⟩,⟨⟨⟨Z267,Z3805,Z267,Z267⟩,(R u84 Z904 84),(R u50 Z1729 50),Z2806⟩,⟨⟨Z454,Z3941,Z454,Z454⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨Z573,Z4042,Z573,Z573⟩,Z1362,(R u37 Z2281 37),Z3328⟩,⟨⟨(R u71 Z749 71),(R Z4152 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1559,Z2474,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1589,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u101 Z1889 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z483,Z3966,Z483,Z483⟩,(R u84 Z1225 84),(R Z2143 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z635,Z4070,Z635,Z635⟩,(R (R Z1418 u20 20) u60 60),Z2349,Z3401⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z821 1),(R Z1627 u30 30),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z367 71),Z3901,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1077,(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z514,Z4006,Z514,Z514⟩,(R u121 Z1276 121),Z2197,Z3240⟩,⟨⟨Z685,(R Z4094 u115 115),Z685,Z685⟩,Z1529,Z2374,Z3456⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u50 Z871 50),(R u37 (R u1 Z1672 1) 37),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u65 Z428 65),Z3922,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z3038 121)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,Z1331,(R u124 Z2252 124),(R u124 Z3303 124)⟩,⟨⟨(R u7 Z720 7),Z4131,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1545,Z2418,Z3564⟩⟩,⟨⟨⟨Z285,Z3828,Z285,Z285⟩,Z935,(R (R Z1759 u100 100) u114 114),(R u56 Z2811 56)⟩,⟨⟨Z458,Z3945,Z458,Z458⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨⟨Z583,Z4049,Z583,Z583⟩,Z1366,(R u37 Z2294 37),Z3335⟩,⟨Z761,Z1564,Z2483,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,Z1594,(R Z2615 u52 52)⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,Z1032,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z487,Z3971,Z487,Z487⟩,(R u57 Z1244 57),(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R Z651 u69 69),Z4077,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1471 u30 30),Z2359,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z828 1),(R Z1631 u64 64),(R u101 Z2740 101)⟩,⟨⟨Z387,Z3905,Z387,Z387⟩,(R Z1102 u30 30),(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z522,(R Z4010 u48 48),Z522,Z522⟩,Z1282,Z2218,Z3259⟩,⟨⟨Z699,Z4102,Z699,Z699⟩,Z1533,Z2379,Z3495⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3784,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u50 Z883 50),(R u101 (R u65 Z1698 65) 101),(R u50 Z2770 50)⟩,⟨⟨Z443,(R Z3926 u48 48),Z443,Z443⟩,(R u7 Z1145 7),(R u101 (R u71 Z2000 71) 101),(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,(R Z1339 u122 122),(R u124 Z2259 124),Z3317⟩,⟨⟨(R u71 Z733 71),Z4138,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1551,Z2432,Z3570⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,(R u84 Z945 84),(R (R Z1814 u100 100) u115 115),Z2824⟩,⟨⟨Z467,Z3950,Z467,Z467⟩,(R u56 Z1191 56),(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨⟨(R Z597 u92 92),Z4054,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1384,(R u101 Z2311 101),Z3341⟩,⟨Z772,Z1569,Z2487,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,Z787,Z1581,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1002 84),(R (R u36 Z1841 36) u52 52),(R u56 Z2869 56)⟩,⟨⟨Z476,Z3958,Z476,Z476⟩,(R Z1203 u20 20),Z2119,Z3155⟩,⟨⟨Z606,(R Z4060 u115 115),Z606,Z606⟩,(R Z1391 u92 92),Z2329,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,Z807,Z1603,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,(R u57 Z1253 57),Z2175,Z3231⟩,⟨⟨(R Z673 u30 30),Z4085,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1495,Z2367,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z847 65),(R Z1653 u92 92),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u1 Z404 1),Z3910,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1124,(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨⟨Z535,Z4018,Z535,Z535⟩,Z1302,Z2223,(R u124 Z3291 124)⟩,⟨⟨Z704,(R Z4118 u48 48),Z704,Z704⟩,Z1538,Z2401,Z3524⟩⟩,⟨⟨⟨Z247,Z3792,Z247,Z247⟩,Z895,(R u50 (R u36 Z1726 36) 50),Z2799⟩,⟨⟨Z451,Z3937,Z451,Z451⟩,(R u71 Z1163 71),(R (R Z2058 u100 100) u120 120),(R u57 Z3111 57)⟩,⟨⟨Z570,Z4039,Z570,Z570⟩,Z1349,(R Z2271 u100 100),Z3324⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1556,Z2466,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,Z1585,(R u50 Z2560 50)⟩,⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 Z1875 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z480,Z3963,Z480,Z480⟩,(R u84 Z1219 84),(R Z2140 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4066,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1397,Z2346,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z811,Z1611,(R u37 Z2716 37)⟩,⟨⟨Z360,Z3896,Z360,Z360⟩,(R Z1072 u69 69),(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,(R u121 Z1270 121),Z2194,(R Z3235 u64 64)⟩,⟨⟨Z680,(R Z4089 u48 48),Z680,Z680⟩,Z1499,Z2371,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z859,(R Z1657 u92 92),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z418 65),Z3919,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z544,Z4023,Z544,Z544⟩,(R (R Z1313 u30 30) u58 58),(R u36 Z2238 36),(R u124 Z3297 124)⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1542,Z2411,Z3534⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3823,(R Z269 u5 5),(R Z269 u5 5)⟩,Z907,(R u50 Z1731 50),(R u56 Z2807 56)⟩,⟨⟨Z455,Z3942,Z455,Z455⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z574,(R Z4043 u48 48),Z574,Z574⟩,Z1363,(R u37 Z2284 37),Z3331⟩,⟨⟨(R u71 Z751 71),(R Z4160 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1560,Z2477,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1590,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z331 71),Z3876,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1025,(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,Z1235,Z2144,Z3199⟩,⟨⟨Z637,Z4071,Z637,Z637⟩,Z1447,(R Z2353 u48 48),Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z823 1),(R (R Z1628 u30 30) u64 64),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z368 71),Z3902,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1082,(R u37 Z1914 37),(R u121 Z2941 121)⟩,⟨⟨Z515,Z4007,Z515,Z515⟩,(R u121 Z1277 121),Z2200,Z3247⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,Z1530,Z2375,Z3458⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3780,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u50 Z873 50),(R u37 (R u1 Z1677 1) 37),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R u65 Z431 65),Z3923,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z548,(R Z4027 u48 48),Z548,Z548⟩,(R (R Z1336 u92 92) u122 122),Z2253,Z3306⟩,⟨⟨(R u7 Z722 7),Z4132,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1546,Z2420,Z3566⟩⟩,⟨⟨⟨Z287,Z3829,Z287,Z287⟩,(R Z938 u20 20),(R (R Z1761 u100 100) u114 114),(R u56 Z2813 56)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,Z1182,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨⟨(R Z593 u92 92),Z4050,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1367,Z2299,Z3337⟩,⟨Z764,Z1565,Z2484,Z3596⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z802,Z1595,(R Z2616 u52 52)⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨⟨Z488,Z3972,Z488,Z488⟩,(R u57 Z1245 57),(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z652,Z4078,Z652,Z652⟩,(R Z1472 u30 30),Z2361,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z830 1),(R (R Z1632 u30 30) u64 64),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z3906,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1103,(R u101 Z1934 101),Z2999⟩,⟨⟨Z523,(R Z4012 u115 115),Z523,Z523⟩,Z1288,Z2219,Z3260⟩,⟨⟨Z700,Z4114,Z700,Z700⟩,Z1534,Z2380,Z3500⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3786,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u50 Z884 50),(R u101 (R u65 Z1703 65) 101),(R u50 Z2771 50)⟩,⟨⟨Z444,(R Z3929 u115 115),Z444,Z444⟩,(R u7 Z1146 7),Z2011,(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R (R Z1340 u92 92) u122 122),(R u124 Z2261 124),Z3318⟩,⟨⟨(R u71 Z736 71),Z4139,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1552,Z2434,Z3572⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3835,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z948 84),(R u36 Z1819 36),Z2847⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,Z1196,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R Z598 u92 92),Z4055,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1386,(R u101 Z2316 101),Z3353⟩,⟨Z775,Z1571,(R u57 (R u50 Z2490 50) 57),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1582,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u116 (R u84 Z1003 84) 116),(R (R u36 Z1842 36) u52 52),(R u56 Z2875 56)⟩,⟨⟨Z477,Z3959,Z477,Z477⟩,(R u84 Z1209 84),Z2124,Z3158⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,(R Z1392 u92 92),Z2335,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,Z1604,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,Z1905,(R u57 Z2928 57)⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,(R u57 Z1254 57),Z2183,(R Z3232 u64 64)⟩,⟨⟨(R Z675 u30 30),Z4086,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1496,Z2368,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z849 65),(R Z1654 u92 92),(R u56 Z2755 56)⟩,⟨⟨(R u1 Z405 1),Z3913,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1125,(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨⟨Z538,Z4019,Z538,Z538⟩,(R (R Z1310 u30 30) u58 58),(R u36 Z2225 36),Z3293⟩,⟨⟨Z705,(R Z4119 u48 48),Z705,Z705⟩,Z1539,(R Z2404 u48 48),Z3525⟩⟩,⟨⟨⟨Z261,Z3801,Z261,Z261⟩,(R u84 Z901 84),(R u36 Z1727 36),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z452,Z3938,Z452,Z452⟩,(R u71 Z1165 71),(R (R Z2060 u100 100) u120 120),(R u57 Z3112 57)⟩,⟨⟨Z571,Z4040,Z571,Z571⟩,Z1355,Z2276,Z3325⟩,⟨⟨(R u71 Z746 71),(R (R Z4148 u48 48) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1557,Z2468,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,Z1586,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z327 71),Z3873,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u116 (R u84 Z1015 84) 116),(R u37 Z1885 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z481,Z3964,Z481,Z481⟩,(R u84 Z1220 84),(R Z2141 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z628,Z4068,Z628,Z628⟩,Z1400,Z2347,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z814 1),Z1612,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z362 71),Z3897,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z509,Z4003,Z509,Z509⟩,(R u121 Z1271 121),Z2195,(R Z3236 u64 64)⟩,⟨⟨Z682,(R Z4090 u48 48),Z682,Z682⟩,Z1527,Z2372,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z864,(R Z1658 u92 92),Z2762⟩,⟨⟨(R u65 Z422 65),Z3920,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z545,Z4024,Z545,Z545⟩,(R (R Z1314 u30 30) u58 58),(R (R Z2246 u48 48) u60 60),Z3300⟩,⟨⟨(R u7 Z714 7),Z4129,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1543,Z2414,Z3545⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3826,(R Z270 u5 5),(R Z270 u5 5)⟩,Z917,(R u50 Z1732 50),(R u56 Z2808 56)⟩,⟨⟨Z456,Z3943,Z456,Z456⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨⟨Z577,(R Z4045 u115 115),Z577,Z577⟩,Z1364,(R u37 Z2285 37),Z3333⟩,⟨⟨Z758,(R Z4161 u115 115),Z758,Z758⟩,Z1562,Z2479,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,Z1591,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z332 71),Z3877,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨⟨Z485,Z3969,Z485,Z485⟩,(R u57 Z1239 57),Z2156,(R Z3205 u122 122)⟩,⟨⟨Z644,(R Z4072 u48 48),Z644,Z644⟩,(R Z1469 u30 30),Z2356,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z825 1),(R (R Z1629 u30 30) u64 64),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z3903,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1098 u30 30),(R u37 Z1915 37),(R u121 Z2942 121)⟩,⟨⟨Z519,Z4008,Z519,Z519⟩,(R u121 Z1279 121),Z2203,Z3256⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,Z1531,Z2376,Z3469⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3782,(R u36 Z156 36),(R u36 Z156 36)⟩,Z881,(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56)⟩,⟨⟨Z436,Z3924,Z436,Z436⟩,(R u7 Z1141 7),(R u101 (R u71 Z1997 71) 101),(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨Z549,(R Z4029 u115 115),Z549,Z549⟩,(R (R Z1337 u92 92) u122 122),(R u124 Z2255 124),(R u124 Z3309 124)⟩,⟨⟨(R u7 Z723 7),(R Z4133 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1547,Z2427,Z3568⟩⟩,⟨⟨⟨Z289,Z3830,Z289,Z289⟩,(R Z940 u20 20),Z1765,(R u56 Z2815 56)⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,Z1184,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨(R Z595 u92 92),Z4051,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1378,(R u101 Z2304 101),Z3338⟩,⟨Z769,Z1566,Z2485,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,Z803,Z1597,(R Z2618 u52 52)⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨Z490,(R Z3973 u48 48),Z490,Z490⟩,(R u57 Z1248 57),(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z659,Z4082,Z659,Z659⟩,Z1487,Z2362,Z3433⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,Z833,Z1634,(R u101 Z2745 101)⟩,⟨⟨(R u1 Z392 1),Z3907,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1112,(R u101 Z1936 101),(R u57 Z3010 57)⟩,⟨⟨Z525,Z4015,Z525,Z525⟩,Z1290,Z2220,Z3261⟩,⟨⟨Z701,Z4115,Z701,Z701⟩,Z1535,Z2382,Z3501⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3787,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z885 u20 20),(R u101 (R u65 Z1704 65) 101),(R u50 Z2772 50)⟩,⟨⟨Z446,(R Z3930 u115 115),Z446,Z446⟩,(R u7 Z1148 7),(R u56 (R u36 Z2023 36) 56),Z3105⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,Z1341,Z2262,Z3319⟩,⟨⟨(R u71 Z739 71),(R Z4140 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2462,Z3574⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3837,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z969 u115 115),(R u36 Z1820 36),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z470,Z3952,Z470,Z470⟩,(R u56 Z1197 56),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3372⟩,⟨(R Z780 u48 48),Z1572,(R u57 (R u50 Z2493 50) 57),Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261710 ok2261710)
