import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2469965 : Store4 := (node (node (node (node (node (lf 1204357) (lf 134155184308420) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 9003074085041039229124) (lf 15101075617) (lf 15101075617)) (node (lf 1450033) (lf 16175194345) (lf 1450033) (lf 1450033)) (node (lf 140200551866551) (lf 17114833089) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 900812294115631236) (lf 1777879) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 125905692565637) (lf 128108608659625) (lf 125905692565637) (lf 125905692565637)) (node (lf 1466419) (lf 2023651) (lf 1466419) (lf 1466419)) (node (lf 13490495621) (lf 1376296) (lf 13490495621) (lf 13490495621))) (node (node (lf 14429905047) (lf 8389369933) (lf 14429905047) (lf 14429905047)) (node (lf 92919941079177) (lf 68726792478821) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015642742935) (lf 16577781943) (lf 105015642742935) (lf 105015642742935)) (node (lf 181426532859980) (lf 131952670539816) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 119857371898002) (lf 436899747296051232) (lf 119857371898002) (lf 119857371898002)) (node (lf 129205167038635) (lf 130307497500845) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224227823600260169882) (lf 2072701) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080978823225868432) (lf 131954281152576) (lf 1080978823225868432) (lf 1080978823225868432)))) (node (node (node (lf 11074084997) (lf 5906292818) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1892455) (lf 11476983971) (lf 11476983971)) (node (lf 62126769446953) (lf 1007715) (lf 62126769446953) (lf 62126769446953)) (node (lf 9371810785588483047582) (lf 16980517089) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 1433745) (lf 1843417) (lf 1433745) (lf 1433745)) (node (lf 1026915284316102788) (lf 132506789388457) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12550856883) (lf 2056403) (lf 12550856883) (lf 12550856883)) (node (lf 1026932878649892996) (lf 1572928) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 10805764233) (lf 16980386013) (lf 10805764233) (lf 10805764233)) (node (lf 128104447402121) (lf 68727060930605) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076653869361651925142) (lf 8389615707) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15705260236) (lf 117659287601196) (lf 15705260236) (lf 15705260236))) (node (node (lf 12819112095) (lf 6913040483) (lf 12819112095) (lf 12819112095)) (node (lf 1053937981860438178) (lf 132507192090855) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 139101174472877) (lf 8389492828) (lf 139101174472877) (lf 139101174472877)) (node (lf 1794259) (lf 125357748158536) (lf 1794259) (lf 1794259)))) (node (node (node (lf 13221798021) (lf 9076770979996205891734) (lf 13221798021) (lf 13221798021)) (node (lf 6778331173) (lf 901223) (lf 6778331173) (lf 6778331173)) (node (lf 106114751783081) (lf 811059) (lf 106114751783081) (lf 106114751783081)) (node (lf 4362469408) (lf 139654890127584) (lf 4362469408) (lf 4362469408))) (node (node (lf 10805715081) (lf 16846151899) (lf 10805715081) (lf 10805715081)) (node (lf 127005875314855) (lf 1080992019110232232) (lf 127005875314855) (lf 127005875314855)) (node (lf 12550824083) (lf 1728691) (lf 12550824083) (lf 12550824083)) (node (lf 15436792007) (lf 1867876) (lf 15436792007) (lf 15436792007))) (node (node (lf 101165808402568) (lf 69825498701911) (lf 101165808402568) (lf 101165808402568)) (node (lf 8560118009301034123428) (lf 139104127639781) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288719529) (lf 16980599019) (lf 106115288719529) (lf 106115288719529)) (node (lf 13758931085) (lf 109963377180726) (lf 13758931085) (lf 13758931085))) (node (node (lf 14966579351) (lf 15772475619) (lf 14966579351) (lf 14966579351)) (node (lf 6936768500368374268044) (lf 140203773485287) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69823350956087) (lf 9335178535360133824700) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832836819) (lf 125358687682646) (lf 14832836819) (lf 14832836819)))) (node (node (node (lf 13490004101) (lf 6510288983) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565667) (lf 9076843046387410583718) (lf 125905692565667) (lf 125905692565667)) (node (lf 132503030833321) (lf 2007267) (lf 132503030833321) (lf 132503030833321)) (node (lf 7121298999747529801888) (lf 3350935) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 945853788618670227) (lf 1810525) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1384489) (lf 16040943787) (lf 1384489) (lf 1384489)) (node (lf 4161200178) (lf 2007269) (lf 4161200178) (lf 4161200178)) (node (lf 5906235465) (lf 2080894) (lf 5906235465) (lf 5906235465))) (node (node (lf 972878685320429704) (lf 1144036915530088606) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96218878664867) (lf 132507057823949) (lf 96218878664867) (lf 96218878664867)) (node (lf 105565532897448) (lf 17114816731) (lf 105565532897448) (lf 105565532897448)) (node (lf 62128917192777) (lf 109963645616186) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 12953329823) (lf 59380406698020) (lf 12953329823) (lf 12953329823)) (node (lf 11745452199) (lf 1144046262788341934) (lf 11745452199) (lf 11745452199)) (node (lf 106115691372703) (lf 17114718399) (lf 106115691372703) (lf 106115691372703)) (node (lf 120960776290500) (lf 139653278580836) (lf 120960776290500) (lf 120960776290500))))) (node (node (node (node (lf 1335429) (lf 1761367) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9003074085041039229092) (lf 11208532131) (lf 11208532131)) (node (lf 35737416605737) (lf 16175177961) (lf 35737416605737) (lf 35737416605737)) (node (lf 140200551833775) (lf 17114734817) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 95117487743109) (lf 15101272279) (lf 95117487743109) (lf 95117487743109)) (node (lf 774711505958748292) (lf 132506789404841) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 450611) (lf 2023635) (lf 450611) (lf 450611)) (node (lf 125907571875973) (lf 1409068) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 118209782145171) (lf 15101305051) (lf 118209782145171) (lf 118209782145171)) (node (lf 128104447402149) (lf 68727060930661) (lf 128104447402149) (lf 128104447402149)) (node (lf 135801968320663) (lf 16577650871) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794253) (lf 138549740404776) (lf 1794253) (lf 1794253))) (node (node (lf 119859250970779) (lf 15101305041) (lf 119859250970779) (lf 119859250970779)) (node (lf 102816082649251) (lf 139104127393965) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115557187757) (lf 8389607532) (lf 106115557187757) (lf 106115557187757)) (node (lf 1080987069898653840) (lf 138551351017536) (lf 1080987069898653840) (lf 1080987069898653840)))) (node (node (node (lf 13221568645) (lf 6308954199) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 7382818914) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1369155862660481064) (lf 1007699) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1581121) (lf 16980517057) (lf 1581121) (lf 1581121))) (node (node (lf 1433759) (lf 1777865) (lf 1433759) (lf 1433759)) (node (lf 96218610196643) (lf 128108474212521) (lf 96218610196643) (lf 96218610196643)) (node (lf 12282388643) (lf 2056371) (lf 12282388643) (lf 12282388643)) (node (lf 127008023060679) (lf 1638472) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12416458903) (lf 16980353229) (lf 12416458903) (lf 12416458903)) (node (lf 128104984289445) (lf 68726792429645) (lf 128104984289445) (lf 128104984289445)) (node (lf 9076626847213796245654) (lf 8389615675) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832771277) (lf 139649520484396) (lf 14832771277) (lf 14832771277))) (node (node (lf 14966595743) (lf 15504023779) (lf 14966595743) (lf 14966595743)) (node (lf 1053944579064422562) (lf 132507192090799) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 138551150198956) (lf 16980599005) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728659) (lf 131954818023496) (lf 1728659) (lf 1728659)))) (node (node (node (lf 9731907717) (lf 9076798002144061472918) (lf 9731907717) (lf 9731907717)) (node (lf 6778363941) (lf 127008828350631) (lf 6778363941) (lf 6778363941)) (node (lf 132503030849705) (lf 679987) (lf 132503030849705) (lf 132503030849705)) (node (lf 12953575613) (lf 139654084690112) (lf 12953575613) (lf 12953575613))) (node (node (lf 14026940553) (lf 14967070875) (lf 14026940553) (lf 14026940553)) (node (lf 127005875298467) (lf 1080992018976014504) (lf 127005875298467) (lf 127005875298467)) (node (lf 409636) (lf 9224480056518695862450) (lf 409636) (lf 409636)) (node (lf 1646665) (lf 1884262) (lf 1646665) (lf 1646665))) (node (node (lf 118757994446984) (lf 1576312652513886294) (lf 118757994446984) (lf 118757994446984)) (node (lf 8560118005452542083208) (lf 130307900350637) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953526455) (lf 16980599003) (lf 12953526455) (lf 12953526455)) (node (lf 15906611405) (lf 117659958689846) (lf 15906611405) (lf 15906611405))) (node (node (lf 14966841503) (lf 15504007331) (lf 14966841503) (lf 14966841503)) (node (lf 8707709976289488486564) (lf 1144046262788374758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 69823216705591) (lf 2089087) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832787653) (lf 131955757547606) (lf 14832787653) (lf 14832787653)))) (node (node (node (lf 11342585993) (lf 5973401673) (lf 11342585993) (lf 11342585993)) (node (lf 95119098552453) (lf 9076870067985174806694) (lf 95119098552453) (lf 95119098552453)) (node (lf 106114751766673) (lf 2007251) (lf 106114751766673) (lf 106114751766673)) (node (lf 1613893) (lf 3260747) (lf 1613893) (lf 1613893))) (node (node (lf 10671546515) (lf 68725987057755) (lf 10671546515) (lf 10671546515)) (node (lf 335908) (lf 9224444023324234498218) (lf 335908) (lf 335908)) (node (lf 450610) (lf 17114783975) (lf 450610) (lf 450610)) (node (lf 7969930299079227113608) (lf 102265856147496) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 118759605141640) (lf 1843297) (lf 118759605141640) (lf 118759605141640)) (node (lf 102816082665643) (lf 132507057823917) (lf 102816082665643) (lf 102816082665643)) (node (lf 549473243359494170) (lf 17114816699) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 132506252353737) (lf 117660227125306) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 15100813471) (lf 55531914428452) (lf 15100813471) (lf 15100813471)) (node (lf 12819226791) (lf 1974385) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117047) (lf 9408965512754617893054) (lf 140200686117047) (lf 140200686117047)) (node (lf 134155184308434) (lf 138554572243056) (lf 134155184308434) (lf 134155184308434))))) (node (node (node (node (lf 1335443) (lf 51682952798290) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 9003056068993060733092) (lf 11476967587) (lf 11476967587)) (node (lf 62125695672361) (lf 16175145169) (lf 62125695672361) (lf 62125695672361)) (node (lf 140200551833759) (lf 17114734785) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 112159850864772) (lf 14564384969) (lf 112159850864772) (lf 112159850864772)) (node (lf 1026915284316102818) (lf 128108608430249) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 483379) (lf 2023603) (lf 483379) (lf 483379)) (node (lf 15369609413) (lf 1490998) (lf 15369609413) (lf 15369609413))) (node (node (lf 118209782210711) (lf 16980353243) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318121824393) (lf 62129722662957) (lf 97318121824393) (lf 97318121824393)) (node (lf 7010591510958326464662) (lf 8523849851) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925325) (lf 105564659515436) (lf 1925325) (lf 1925325))) (node (node (lf 270363) (lf 15101272273) (lf 270363) (lf 270363)) (node (lf 129204361715875) (lf 1957999) (lf 129204361715875) (lf 129204361715875)) (node (lf 139101174472891) (lf 8389607516) (lf 139101174472891) (lf 139101174472891)) (node (lf 1728595) (lf 139650862661696) (lf 1728595) (lf 1728595)))) (node (node (node (lf 11074117765) (lf 8191327264458147414166) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 7382818914) (lf 1351717) (lf 1351717)) (node (lf 97318524526761) (lf 1007667) (lf 97318524526761) (lf 97318524526761)) (node (lf 4362584112) (lf 16980385985) (lf 4362584112) (lf 4362584112))) (node (node (lf 11678236816) (lf 14967087323) (lf 11678236816) (lf 11678236816)) (node (lf 100616656707747) (lf 132506789159081) (lf 100616656707747) (lf 100616656707747)) (node (lf 12282388627) (lf 1859795) (lf 12282388627) (lf 12282388627)) (node (lf 14362935495) (lf 1753174) (lf 14362935495) (lf 14362935495))) (node (node (lf 14563942551) (lf 1135030266232520908) (lf 14563942551) (lf 14563942551)) (node (lf 128104447385737) (lf 68726792429613) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076653869361651826838) (lf 8523833403) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738501) (lf 102266795671606) (lf 14832738501) (lf 14832738501))) (node (node (lf 10671579287) (lf 15772459235) (lf 10671579287) (lf 10671579287)) (node (lf 1417261) (lf 140203907735783) (lf 1417261) (lf 1417261)) (node (lf 1564735) (lf 16980484285) (lf 1564735) (lf 1564735)) (node (lf 14698602707) (lf 138551887888456) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 92918464454789) (lf 9076798001593970114710) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119098552483) (lf 9076870068535266394310) (lf 95119098552483) (lf 95119098552483)) (node (lf 106114751766697) (lf 2023669) (lf 106114751766697) (lf 106114751766697)) (node (lf 12953575601) (lf 3285391) (lf 12953575601) (lf 12953575601))) (node (node (lf 11879587985) (lf 14698569883) (lf 11879587985) (lf 11879587985)) (node (lf 127005875364007) (lf 16040960235) (lf 127005875364007) (lf 127005875364007)) (node (lf 1499191) (lf 16980549861) (lf 1499191) (lf 1499191)) (node (lf 48383880929348) (lf 1966192) (lf 48383880929348) (lf 48383880929348))) (node (node (lf 118759605141654) (lf 1008928926708973726) (lf 118759605141654) (lf 118759605141654)) (node (lf 8560118009301034123400) (lf 139104127639725) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639145) (lf 16980598971) (lf 12416639145) (lf 12416639145)) (node (lf 14832738445) (lf 138550679928886) (lf 14832738445) (lf 14832738445))) (node (node (lf 1318945) (lf 15772442787) (lf 1318945) (lf 1318945)) (node (lf 8707655931444491223180) (lf 1080995317913796782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 106115691405495) (lf 69827176546398) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832836805) (lf 138552827412566) (lf 14832836805) (lf 14832836805)))) (node (node (node (lf 13490069641) (lf 6510288969) (lf 13490069641) (lf 13490069641)) (node (lf 125905692598437) (lf 132506789404901) (lf 125905692598437) (lf 125905692598437)) (node (lf 106114751733905) (lf 2007219) (lf 106114751733905) (lf 106114751733905)) (node (lf 125907840344261) (lf 3342667) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 12282159251) (lf 8389369947) (lf 12282159251) (lf 12282159251)) (node (lf 393257) (lf 1941613) (lf 393257) (lf 393257)) (node (lf 105015642841239) (lf 17114783927) (lf 105015642841239) (lf 105015642841239)) (node (lf 8560262138234951729288) (lf 109962437656616) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 102815008776339) (lf 436900847076180000) (lf 102815008776339) (lf 102815008776339)) (node (lf 102815948431523) (lf 139104127590605) (lf 102815948431523) (lf 102815948431523)) (node (lf 9224227824150620029098) (lf 16846250171) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709085524113) (lf 125356808634426) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 12953329809) (lf 130307766132963) (lf 12953329809) (lf 12953329809)) (node (lf 16040583343) (lf 62129789599792) (lf 16040583343) (lf 16040583343)) (node (lf 105015911309487) (lf 17114833137) (lf 105015911309487) (lf 105015911309487)) (node (lf 134154915823812) (lf 139654083887216) (lf 134154915823812) (lf 134154915823812))))) (node (node (node (node (lf 10872832132) (lf 51682952798290) (lf 10872832132) (lf 10872832132)) (node (lf 12013838499) (lf 9003074083391570215076) (lf 12013838499) (lf 12013838499)) (node (lf 62126769446957) (lf 8892402629997261095088) (lf 62126769446957) (lf 62126769446957)) (node (lf 9371810785588751483038) (lf 17114603713) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 1302673) (lf 15101272265) (lf 1302673) (lf 1302673)) (node (lf 1026915284114751620) (lf 132506789388489) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 3959873587) (lf 2056419) (lf 3959873587) (lf 3959873587)) (node (lf 15369543813) (lf 1523770) (lf 15369543813) (lf 15369543813))) (node (node (lf 963870386419851410) (lf 15101305037) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101716168335497) (lf 68727060930637) (lf 101716168335497) (lf 101716168335497)) (node (lf 9076653869361651925158) (lf 8389615723) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925339) (lf 109962706092076) (lf 1925339) (lf 1925339))) (node (node (lf 10805829783) (lf 8302034753247350751392) (lf 10805829783) (lf 10805829783)) (node (lf 129205167022243) (lf 69826572574823) (lf 129205167022243) (lf 129205167022243)) (node (lf 139100906021037) (lf 68727664902236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1761491) (lf 117661166649416) (lf 1761491) (lf 1761491)))) (node (node (node (lf 13221601413) (lf 9076798002144061571222) (lf 13221601413) (lf 13221601413)) (node (lf 3020234789) (lf 843874) (lf 3020234789) (lf 3020234789)) (node (lf 106114751783085) (lf 811091) (lf 106114751783085) (lf 106114751783085)) (node (lf 4362584096) (lf 16175079617) (lf 4362584096) (lf 4362584096))) (node (node (lf 9731940489) (lf 14967070931) (lf 9731940489) (lf 9731940489)) (node (lf 100617059377319) (lf 1080992019110461640) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550824099) (lf 1859763) (lf 12550824099) (lf 12550824099)) (node (lf 15436677319) (lf 1835104) (lf 15436677319) (lf 15436677319))) (node (node (lf 14563860617) (lf 1826911) (lf 14563860617) (lf 14563860617)) (node (lf 6789194545579406164104) (lf 132507057873125) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653868811560468630) (lf 17114833147) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906480325) (lf 105565330604086) (lf 15906480325) (lf 15906480325))) (node (node (lf 12819095707) (lf 15369789603) (lf 12819095707) (lf 12819095707)) (node (lf 103915460010125) (lf 132507192058031) (lf 103915460010125) (lf 103915460010125)) (node (lf 69823350956091) (lf 16980353213) (lf 69823350956091) (lf 69823350956091)) (node (lf 14430134419) (lf 139651399532616) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 11342520453) (lf 1777753) (lf 11342520453) (lf 11342520453)) (node (lf 125905424130211) (lf 9076870068535266394278) (lf 125905424130211) (lf 125905424130211)) (node (lf 97318390276241) (lf 2056437) (lf 97318390276241) (lf 97318390276241)) (node (lf 12953559217) (lf 3326257) (lf 12953559217) (lf 12953559217))) (node (node (lf 7674638256168252833928) (lf 16846119067) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1035923583082487970) (lf 16846282987) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 4161200178) (lf 2072821) (lf 4161200178) (lf 4161200178)) (node (lf 5906178116) (lf 2064508) (lf 5906178116) (lf 5906178116))) (node (node (lf 118759605059720) (lf 1144037465621479582) (lf 118759605059720) (lf 118759605059720)) (node (lf 8560118009301034107016) (lf 139104396091621) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526441) (lf 17114816747) (lf 12953526441) (lf 12953526441)) (node (lf 1712209) (lf 105565599039546) (lf 1712209) (lf 1712209))) (node (node (lf 6510092321) (lf 59380406698052) (lf 6510092321) (lf 6510092321)) (node (lf 12819243183) (lf 1144046262788374702) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372719) (lf 69827176415294) (lf 106115691372719) (lf 106115691372719)) (node (lf 1098999269854691524) (lf 139652339056726) (lf 1098999269854691524) (lf 1098999269854691524)))) (node (node (node (lf 13490266249) (lf 14564384969) (lf 13490266249) (lf 13490266249)) (node (lf 125905424130181) (lf 128108608659657) (lf 125905424130181) (lf 125905424130181)) (node (lf 132504104607913) (lf 2056439) (lf 132504104607913) (lf 132504104607913)) (node (lf 15369576645) (lf 3277151) (lf 15369576645) (lf 15369576645))) (node (node (lf 12282224791) (lf 8389402717) (lf 12282224791) (lf 12282224791)) (node (lf 3221561380) (lf 68727060930667) (lf 3221561380) (lf 3221561380)) (node (lf 100617327796375) (lf 16577781975) (lf 100617327796375) (lf 100617327796375)) (node (lf 8560262142083443753096) (lf 117659019165736) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 120407194820755) (lf 436900846807679008) (lf 120407194820755) (lf 120407194820755)) (node (lf 129204227498147) (lf 139104127590573) (lf 129204227498147) (lf 129204227498147)) (node (lf 9224218816401005428890) (lf 16846119099) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1080987069898653896) (lf 138550948364346) (lf 1080987069898653896) (lf 1080987069898653896))) (node (node (lf 15100813457) (lf 134706081112293) (lf 15100813457) (lf 15100813457)) (node (lf 8781505959783715651750) (lf 16175194349) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 105015911309471) (lf 17114833121) (lf 105015911309471) (lf 105015911309471)) (node (lf 134155184259268) (lf 139654889193596) (lf 134155184259268) (lf 134155184259268))))))
set_option maxRecDepth 524288 in
private def p2469965 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x56a1bac25101620d041bb837502da0b940a3832f088113ae1a383b689d301dc26483a689cf0cdc122824b03e2126c0e444a58682129224dc3510935136613984d889cb01041108499000d137619c84dc89ab055405884d5090e052a271c15501620512270c0b10221137e058811101a913760d381fc89b7069c050805c882701f4209442f808210ca04ec335013a10ba26cc0b30531060e0c1841e888b111426740138026016a26bc01d0059135600b8155016205140a584af006a0142269c01700ad110614d8441052d13461688286895f02c42578486850b0a14267c1a5039110e60948438834306840fc44cd833608e40fc44cb865a07cc143423184620cca264c16f031d131e0b38370858f08e41094241858e09041b444c58212118a261c23908d5117601e814a88870d0c22e40bb812202ea0c4c37303110e6e049844285c30264170839a85a70b4c17081c88983069c21044bf859e0a0a25ec153029111860cf822b083504560aa811488bf09ac230419d84d606721bcc34308bd08561a1821485af0b5c1bc439f866a0e7a23dc2d508f512ee04480b680cf019c023416180620082036c19f03f901860b0806d00c1125624a820889730c8418a8282892302c41a08490896f05d40948146896b091412581c889230a8424844b381260b14221411d85ce047210ac1ef00860852134c269051d0c2e18582048963002c06741cd83fa07ec0e681a8895f034400480d4895b026c06b445b8256116a255c32d03fd12a62408208872f027c06b41c1872e0702253c01f01ad129609580b30295117e096845e864b027c0a6c097000d05161928144823b0944145830906e904460ab811d022205e4016803f0299106601e8418894701041a18221082d1286161836884bf00b401f8054847b08f412f436381260b34186c133061a0d8a245c3410915127e161828c893b10f4099442d82aa10b2244c01f04560554020805680b3055401f805880cf016c0338056887f04ac00b800686f30a741358335050106ae0d5848886930ce421f413782e204da1a3c34507390afe19181fc847708ec12fc34906c908460cf81f883b30afc1a38362837307640dc418786f203f40c3420d83b2097a05fc08f017d0116106821103da0cc40398044893709c4199449983fa002c02b4497848a07ea24ac30f0515124e04c80a1000d12461358298891f08ac0fe406180c20582074c0f901d111d6097847481d302240744433825210ca246c331063a07ea245c15302f2051c0a480b5089d12261a18041082d121e095812d000d121619c819f050a106e18c841a890709441ba4481861e0a3a23fc34104e602cc14b443b82f610ea23ec26f050d11ee17181c887cb0ff41f2837d07c10ff61c0838b07f911e616f833506e110de1738374833b067414f8280873f0d44168837086bb0ad417a4317869a0dda129c39f04a505f618b832903f5031e02980c700a9046e18c8436822b04a406e8095015a022c190814b028e00fc0be802d0036045c067410f82ea058c0a981150332043c08d803f06b9045608a815703310d76094814502920c7c1a0815d01ba02da098c13106ba0722222c33904da0cca1ccc1310731100619c8400806f074c0e781fe802b005401b405d86720a1a01dc13103d600ec02e803888430c7419881fe873304bc0034201843a08021cbc399072d107e0aa841e827308ac22240db8252036a093c127027105ce0a88420814b0cdc05240f785ce05ca01ac03501ed09e6188827888ef010c0a4447581ba0572239c0df011511c600d805a808b0d0c02281488863007c02d4367865a0ca415d435d86ba03840ae4213868a0d9a106c20d0646084a20fc149028e00fc218417982f205dc0164185823a107a0c1c183030a00b2237c04100b111b600d803688d70d141b240f1812a03740784447862a0c64223442382a2108a0f6c211042607b412b41d583aa00921a5c34b073b08fc1b241c1873a0702234c1e703f904ee091813a83ef0c8c0fb40698296052407d806884c30cc40fe420183b209820fcc1f90636080208dc11b021e00b2233c329062e07fa232c0b1028d118e03b819088c30a74141445f8086052a22ec0410291012602480ce88b702b40a3439b834a0a1a1cac1c1072a0e6a22cc0f9011203aa207c125081d114e020814a88070b2420140a985420342052c24508a5000e05280030151115e161836288ab06940fb445383d207fa228c339013e069c142444f807e00b2226c075031d112e0f481f688930b3c1368280888f02c414c4445803206840de444384d209e2220c1b1054a06b2146c34506c505ce134828c827305cc09c443d861a0d9206dc0db087910fe0cf8280887b05f40ae443b867a05221bbc25106ed10e60c08148886f0cb40fd443581aa020c06b443382ea0522218c0af005910be16f8282885b02c4069442b868a0b341b14429815a04ac0a54427815a033a13dc26904f5108e057842302ee0c96192814c884b02b4095814481ef03dc034c0690059108e0bb81448843044405780d4883f0444016441d83d207ea20dc32d03f910661158056882f079c108441583d607ea209c079005910460468132881f023c099440d812604ca09bc123026d102e0488132881304940994407824604ca202c15700fa006c028440386960d8a200c19f03ed) (ReplayFast.packedGroup 6 0x76e00c8392837f0ab40ed81be80d311bc020839100d102de185803d016d014e10d805284af08cc12b42858672073c142432b83d2090c200431f88120f6a002c001000a028a0a6c31f0656053211bc35106a6133c194833506d607fa118c251086d08be1178230846b08d411b833286930a7c135834885b3070c16c404982ae0122082c15702090226115808883e3055c0f842c582a60b121c1c22707050e460148452834308ac0d040198716006212dc25b0721093612d824c8727096c1c941e384b6078a0efc25b03bd095e12d825684ab096c12a426784ce0eba03fc07f075d01ee03d83ae8487090c1d7408181020eba111c223075d098e13183ae84cb09941d741dd83ba0eba0edc1db075d091e12383ae871f0e3c1d7422984520eba124c249075d0e261c483ae86ff0dfc1d74387870e0eba1c6c38d075d089e11383ae80330df41c4801888e30b441a4419d866a0b740ce438386520d44238431187060eba102c21b040904ce1888132857f0c5415f4049882602bc024842288b30ab425340f588b203d222ec12d08b911a61a084b6864b01f423f42a5854a007c1924089833e0ce4044846903610d761358332820b0a8c082835c88e30cdc25a81fa83e301f4238417786de0662088c15706620c8c0f8811100b6006c0a6c179083d04461918331082601f40bb841e806708ac0a6402f82ae02b422d811102ee05e421a8413005e00cc236444d84e60d040958332823f12240d784a2820b047c0bc801b02ae03540a08404817f041405f419582ae04be0ca8185007e0512079c15501e5034e0aa80b101a5038e09780e308990cfe0f3833f066510e601b81c887670b9c24a425d84ba0eca001c0030765034e06983b286bb10e41d9428985120d7220bc417076503ce07983b2892312441d9409d813a0eca07cc28901f1129627383b2816f02dc1d941ab83560eca24dc4a50765125e24d83b2843f087c1d9448b895e0eca242c4e30765042608483b2864b0c941d9430b86160eca220c4410765117e22f83b285af0b5c1d9447f89160eca0cec19d076511de23f83b2888f111c1d940a981520eca05ac0b5076502ce05983b285df0bbc1d942f185e20eca174c2e9076509ce13983b2816302c41d9433b86760eca19fc33f07650a8e15183b2854b0a941d9434186820eca14fc29f07650bd614482f485370a6c1d94297852e0eca14cc29907650a5614a83b285e70a2417942ed85da0eca17cc28905f109c613883b284d709ac1d941b1851206c2157c289055d06be14481ae853b0a741d942b185120ac203cc07908ed0b1600f804108de108c20941ed843207b20b4c16906aa043c06d841284f3103404982c504f107d60fa805a814302841434481858611f611f8368884f025c213404d8826013421140898456022223cc16908f111be112846e88f70cdc21740ef82820142053c0ef001a029a23bc03f00a10e5e00b8396859b02b4166446583ce08840fd445185b605aa186c2c304ed023e04782c90619034e00f82a501a510e615184af01e507de18a81f6829b10e415584510299000e001808308810f1623d83c487830794104425d825209720a3c4ab00b9019e03380568207040c1e040878106021c0a3445380fe104c00c439b825a11da16cc4cf05b10b3604b80d085730b341cd41c1867a116a074c2b901d1042e0e0810a889b02ac04543c1820e0f0216cc2d905010d7e1af8332839f09b425f400f801e06a40e780f488730aac242442f86aa131a216c1a703f1105e135829d08be0a0408483cd8022001a1bbc47b06e1057600f815c854301041fa409d85420272192c34106490c2e1a0830a83070cf40c1404581320112170c34305c109be19c826e864b054426f431b83ce1392185c2a109a9087e1a084e081c3059c07041ab843e06aa170c153085d0a4e18d84ca84df09bc17041bd866a06f20e8c33d087104261a084d8801f0744007409d84d6027205ec3a1021202f212ec341028d082e1a1845281e70d0423240e185aa0384079420785c60dc200cc019077106f613684d082ff0cdc0f4849682e3026c04a800682df094410c825c80330ea400c8137826e0e92007c00f0351056e0b8816f079904960e6801103f9006600c83b8808b0cd40ad4019875e011400c40b785420c942164045816e01140bf83ad0432094405b804502aa04940bfc0b10682055402083790852134c003415d802e0732044c01f033e0aac0de401980320ecc04483ad00a709440ae4019808a055405b8018808b0ebc1d484e9008a02dc275805304a20864105405380ee063c0b683b3075a0d040948041029e105c0f3829302fd011602983ae80330d0c02080450062015c0d78019090d00c61a1804100ae0154018806883db0944103405380a60ea2048c0910811014e02984e882ff0d5419b833280a7014c1d0406d867201b2029c053008205fa029c4eb016e0dd4029817f8616022610c83ac80a70d5414483430746059c06d808902da05fc0f681af09ae11340294375820602fa044c35502ce04a40444117812a033c086c10d022e00b20aec481040903e6094815d028e03e425d430b86160eb205bc3af06ea0ee2044c089016d0dd611083ad042e0c2e128820a82b70b7c23e4089829e02240ae40b7829e057407c80b6824b0c2c1ba4065824a0d340b784c900ca)) (q (ReplayFast.packedGroup 6 0x1040d5801d0932008c243843a81430dac0968332813711e41d1409984a20d3421b402d866e00b203cc3730316076a039c2db074501b604c83a280d301b410881e903a6072200ec041062a0c740a984bd087601a400e817880c702841d1405f82c60e8a02bc00d09460efa028c05502c2015a023c1eb03ce011a01bc2c3006e13341b4404f80f6099a026c1e7044607ea024c227065500de186830908ad00be11b802e80630b9c148402f866a0d72016c2450895008e020822109460d0c0f381af0932083c2438443041601a407d807309ad004600884b0802f046422c4015835a0a6a007c3310646107a006c3ad02aa0d0c0208429001e001c0968379073600c40588225035e0032007c04102aa005c1108056801b05540188223008207bc01c821500de08cc12b81d100c5002600b84ac8007000c00f8037001e002404b80cd005e0c8c0278315024900260078003006e00f400480068007013405781730826003c0018155023e014403c83cd0152027c006809b0092017c01f8185005a035400a81410286008c1c281df038607140e5825505ea119c1bd402380460fdc1f883c9085612cc1fa803b87160fca011c03b078e0fa41f7842b004502be0078155010604bc21a40a980a2001a03cc003023e06c4028817308260554115813900b2001c0c28434809b000c0078155009a0b1415681b100f208ac20c80a9037602bc0f8817903c6001c0e581f708b502be00182c5036208ac0dd8155083207740bc826303ee116c00340a982aa106415582ad001e030c065819b079a121c04280a9015e05ec0e040af82aa10641628003001e0234057807d082605340bc842301fe0b9417981c700c209ec1fc83f107ba0d3424140af82aa0c2a054c15500bd01fe12c826680f306c4008822b0342017c0f881bb0396078a026c05100f201340038003001e025404b82af05f60e1403f404d80f2014400181af0946013400780a9000e025404b83c9055e0fc4215838b07e902a60aa805f00a6000a03cc04d02aa012402f8003001e027c157838505f6026c03c807f87f20f2c1fe82b907fd01e6001800f013e0abc04d81af0946014c1f883c908560e2c150405f8102052a026c00f00a2017c003809f0099017e00780970099014601e8048809b000c0d784a307ce003c157838507de013418a8323024a08a41a38022809b000c157838507de06bc25183e7001e030c0aa84b707b21174026800708b605b40a38178809b003c00182af070a0fbc1f4809b078e10ac1c583ec80930554211841300a100de00781550182006c0bc8144801f003c01b80af082605540f8825e806f000c03c815504160654067801f002e006c0c18179083e0c840a2803d0092066401f802d001e00dc1b0800701c6022c06c816a8077086c2544037831600dc1fb83ef07fe086c1c681b907c900de18a832300460a840bb81fa8047008c1f6838b071a04741f540238436008c029838f0209008e029838c801f01340aa800f030a065401f80c500a1003e007804d02aa06640bc801b01de033a007c22b00f205540c98443032e000c026821700fe003c01e803f009e033c06b80af015a02dc157802d070a0e2c182846d000e008c09f803700760fa41f7842b078d00ee134805307f100de1a383f6801f01fc01b8229032605540a2807902920c8c18a843b084a108c0cb8003009a085c0288405002e001c0078177071607fc0cd81b707d60fa407b83ee801f00b401d816b00be07fc0d4800f038a03aa02fc02d00be07540e280f4806f064c03c815502920c8c18a8425084601fc0cb836d01520e3c18180d7002e006c0168037035207fc003805f8072017c126407f8326065c03c815500fe034416680d7072e02bc00d804f005a107c25c836d000e02a401d845080ff05540c9804d00fe0514064805080ff0444154807902aa064c2218197009a000c01e803f009e033c21380af028608a419c807f03ea0a1c0a88177064e09b412d82f506f50546116825480ff01fc003413f89520a8209ec30f04110446154807902aa064c221819700060db413f827d015200fc02780cf015e050c144822904b60444194835706b210e2088c33306f607a412a40a98876096c114407982aa02a403c80cf009204fc028410587f60ffc1d983f4816f0e3c11382ae80f302a40aa8079030902a6096843e814f086c1d9400382aa02c410f8003019e02a400d847f02f20c741988485009e0572001c21f02aa000c00d80cd091611fa001c15100fa00a405b821f020a02c41a08155014e03cc105817b027a0254139800305ee0ad415b8111043e04140aa825b029708a402d411181e60d0419b84970222064c1b8413d81620554053820b01e605ec1a0814b007a054403e8029043e041415283cd000e003400a805b027a0bdc0e28264827b01f40aa805b043e04140588341054a110409e826583be099209ec32d0632072c0ff40a782a201f40aa813d025a04ac1e6815100fa02dc10f8105054a05540cc80a708da016c13281df039610820a8c21f02a2055423f8179063a0cc4096812b079a0c5c0cc83cd000e026c0b5817708410c5e02681fc828f0c5c11481f0827b04f4028407f8672027c0d3814680f701fc03d802c86d707ac00343538452092420a4351844e10c2185c01f0456016a129c39504a505460a880b108d1) (ReplayFast.packedGroup 6 0x46400440498092002202ac055001103a62608008816b02d400440e5823a0022071c1050011038608a8008804f009c00440df88c2002205bc0b70011027604e800881bb03e400440db81be0022036c06d0011026e04d8008805f00bc00440d78692002206ac2370011034e142800881a30494004408981120022066c19d0011032e1358008818f0a7c00440c584220022061c29d0011030622f80088177105c00440b1885a0022057c1bd0011011602280088157137400440a58526002204fc4cf0011025e06d8008812b0b5c0044093873e002202ec05d00110246167800881030b44004407b812e0022039c09f001101be16e800880d3069400440658502002202fc283001101661438008806f01cc004403585520022012c3350011007e0cf800880270ce4004401180120a7419c819f069208ac2248068801f002419c81e900250026007800900220d1c032400f875201fc0048011076200dc001801f004a003c07a8091074e00641df834d04620ed2007c0250762000c0048011006e0eb4029834707860fb4048822b00be034403a8413001e05ac06540258762080c11084a305c206bc04881b30039007e03f8135076200dc08880910219005e0018153044206ac020800109360c6a007c00902de0042004c00901760ec2004c3a10012003c00883b1093e004402c803700ca0f8c124811f070606840038095002e0f5c04081550069005e19b8037002203ac05783990186037406a80c102be01bc0768189019a00a4012400f8012007c1d88017002208a401b806507c6092403d80f107ae024c008806507c6092401b822900f603c419b83b101ee006c0fd8341016200a4015800f030e0052049c0110103049c1e7407b866e00dc20e83c4803f00241d88017071a0eda00bc49f002100261d08009002e04dc008401780d60ea2004c229006e0ed4055815500120ab400f8017083205140df4009801a080c0aa803704520ed40d6814905460024223810901fd01ae1c783b480b302040ab8350806f0ec413c80e3006e00440328059008f0e3c1c683fa806f00dc1a38010806f0ed401b80110762024c20684090626048c1d3804705c207b41d6404787160f5201bc01100ca0ea2008c06b002200dc1d8823f0942011a035c06b076d01c612a80e902d101ae0a18010808f051c1da401180220ec413c807b06c60eda008c10b00f60ea408580ef006e0ec409d80770322063c080816d014a09a402384b5074a055407980b108420044243404782820cdc02381c704e205440b0836f08ca093c12a810f088201ac03882190162031c106822b07a1029619b804701f603140e4824502fe02941b88465042e066c15e810f027a09da062c04701f601dc0c7816d0322040419b80c506e208e410080d7074e1024046807f075609a406940d7838e038406b80e4829309a41d8410b876e0ea407780370762052405c847d05820b2c231823b0215052601b84810761051621a83cc81df03bc1d0413f84020ef2077c0ef075204fc03dc07b076904fe262803681df0e8407783b6802b0cb40f3801481df00dc1d8823f087a102a071c363076100de03e83b704520ec40318037076903660a4825c814307cc0d38487088901e6136806d01f2028406c4065876e01e41c4824904520ed41d8827900ca0d5419b80af02fe03ba032c065074d033e0678263060d033e0678389076d033e03182bd058d02b609f8139039101661f0838907c500d6056822b003e038c067803f00b200d40a2416b847205f20b4c12f029205820b3c3730725058e1b982f882c30dec1dc415d870e0ee20a8c2f1077105360bd83b882970bb41dc414983020ee20a3c3850771050e1c083b882830cec1dc413f86b20ee209cc357077104c619e83b8825f0d6c1dc4047869e0ee201cc12d007100760a9801c80030004023401b82aa006a06fc06d01bd04961368470813708dc04d411f866e0d4a013c461004d04760068491040606b207dc337049603ea08cc339038a0b6205ac29d04da0ba414b407f82760e9203ec37f077101ee1be83b8801302ac151800880c70c441dc404986720124113819f054e11240e482d9065a018a02dc37f00fd010e0f48229048607ea01cc04303ce08d401c401382520d7a005c3410006002c209807d016a11fc197833105360a6426e82ef0565002e0a9801300b611fc005831d04c1018e19c824708a901560d18062808f00f40284033823a0efa013c339033e00cc0f5848e803701ec02d80550036113a010c021004e011a048c091074d045e1b5848e822b01cc22f411181a204a4192410f801a0f4a086c3a50752000c1d040c984ea032415d41058552073a07fc36b0399037e06f8282801300241d14017802e0e8a07dc207074503e626d83a281db04341d1400581da001207ac169074503c623d83a281df0ddc1d1408b81160e8a074c0ed01d103ae21783a2813b02741d140e582e20e8a070c0e10745038e08b83a2808b01141d140df85a60e8a06ec4750745036e13783a281b3124c1d140d782620e8a06ac1150745034608783a2819b03c41d140cb81b60e8a064c0df0745031616a83a2818703741d140a381da028a060c2e3074502de16f83a2815f059c1d14095812a0e8a055c119074502a60ba80f8811709d4239402384ea02ac072808a803b00341df83bd03ce))) (q (q (ReplayFast.packedGroup 5 0x46002838b07d5003e03f8001000a06bc251834707da014c1fa4005802200140a1800f00fe00140d9801f0456005400b80bf0002000c00e80990775005e00081530006035400b400f801e0ed200bc165057e02a200ac0df003e001401280b7008a0052008c38d0009003e1c58005801e00040088005009200c41fd40118022003a00ac055022d0046261800a801f0574002c005076d002e11580c4800b037c00f823f06d20af402e808d0939000601b800f01aa004c03f8341004e0164002802d00020924114811f071202c41c683b50752040c003812b0166113400a82e5032201d40c682fd02da075c0a7803f00b5001600980cb0442079c19f80ab090d000603f80370002004401c802700810006007807f01aa01641a080050012025400083b5047200b401383a9098a01dc09f400180fe003c06a805906820014004824b000204840e48411015d0006016801300fe005c0d68153004e003c02c8341000a1294017806d0002002c0f280a5000e023405984b703da0c7a002c07f000a04ac0284005801e01fc1a08059002600dc013802d01aa01840d68005005e00f40b281e5035a07b402b840f07b50016036800502cd018600980cb0442123419f40598682035400981e9048a11340178051825a03a400340418752040c231403d81aa0dc4049806f03910086058801303f6019c0108050805b003c00f822b018e0334068802d039100e60a1800e806f003c01b83a9013a006401c4037801e02dc03f834101aa004c065809b048a002402c80790969003e032807f001e00dc01383a9002200e605e83b480230504065814b01860a5401c8011035900e61108040806f003c032807f006e0ed401380bd075100de0a080130196052c06180eb006e038423b8295015a037403c8039000d003e032815d00ca01fc013808f001e00f404083c2807b019403f808f001e051c013808b0769003e0a68013002e054c0a080cb0252003c09780d9086600f401f807100c1023e1db807f02220d2c1d3408b811e100c1dd406580fe01941db808b014208a401383410026032c0618049008206b414a82ff0009022e05080270026022c05d80970083030c06580eb004e0d04009804103ce083c0558487045e034c0e480a3016602d205dc0270026088404bc28d035a0af4002408b81ae08fc15e8212804f009c0724065876e01fc00980cb068e08a414682bd01ba121c261806503f5020620783de800b030400280ba80db01bc040406583d20dac04b80b300da022c0e440398682004c06580d700ca06b401c809e810302040e44035806a0ed2050c28d05920ed2004c0a1001101e603c800881d7) (ReplayFast.packedGroup 4 0x36c18080c88007000c0ac8016800b000400a8013008608a4002838904920ed4005811b00fa01b417380090562017c145808d0265002600080150492004c021822903f2027c1c483b500fa07ec246806d023e02c400380d5001e01ec011801b02c60d9c06480e7020e056c0c640058742000400280150026010c114808902760eac00e8247002207241ea800d0436029c1e08139026200240fe4011800208e40088364803b000404483ab002a004c0218229082a02c402681f903f61234003810f0336027c0f2807b043606d4102802303ae093c0274005874200541da8013008608a401a8005011a01ec039836b03f607f411c809f080e12741ea801b02260bac0674019847211ac0314017802a08a40098415009a0082002c3b5006a005400980430452038c00280d2802b005400b84c5001d005e1d08001002a022400b8001011206e41d54015876a006400a83b6802f08741d5401580020e74008c309051d003e00183a8800b027c20d4003800605740018005000200c40234005800601ac002800f043612a4000400f80020d1421b823d03b2090412940038006001410e81b8800b00141d54003876a051c007807f000200140d784a30006004401980bf01ea005402983ac802b00041f3809907b100460008005035e128c00880530075)) (q (ReplayFast.packedGroup 2 0x10c00280b9001203541c4811f0492002c058804d03f207ec246811b000601f4158800700d2027c191806d00be021404182bb02c603f4014802b010e053c0f0804b00b5002600280b9001e02f400483b7002a00641da4009802a0ed400280130086003c1148415016205f40fc811b000e027c1ba80910026) (ReplayFast.packedGroup 0 0x400a82290026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469965 : (runProg 5 (evenMask 217) (s2469965,get4 s2469965 0) p2469965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u74 := (R u10 Z440 10)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u76 := (R (R u3 Z3895 3) u12 12)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u106 := (R (R u3 Z3921 3) u42 42)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2469965 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u106 (R Z2169 u74 74) 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),Z2588,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1182,(R u128 Z2890 128),Z1182,Z1182⟩,⟨Z1592,(R u128 Z3294 128),Z1592,Z1592⟩⟩,⟨⟨(R Z190 u67 67),(R u106 (R u76 Z2253 76) 106),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z909,Z2677,Z909,Z909⟩,⟨Z1235,(R u121 Z2936 121),Z1235,Z1235⟩,⟨(R u106 Z1753 106),(R u3 Z3899 3),(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨(R u76 Z529 76),(R u14 Z2349 14),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z999,Z2758,Z999,Z999⟩,⟨Z1384,(R u121 Z3040 121),Z1384,Z1384⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z2461 u64 64) u176 176),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1058,Z2798,Z1058,Z1058⟩,⟨Z1499,Z3158,Z1499,Z1499⟩,⟨(R Z2060 u103 103),Z4075,(R Z2060 u103 103),(R Z2060 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z2194 u11 11) u35 35) u59 59) u171 171),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z2594,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1200,(R u57 Z2923 57),Z1200,Z1200⟩,⟨Z1604,(R u128 Z3304 128),Z1604,Z1604⟩⟩,⟨⟨(R u71 Z321 71),(R u106 (R u76 Z2262 76) 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z916 u90 90),Z2686,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u121 Z1274 121),(R u121 Z2940 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1761 u97 97),(R u3 Z3909 3),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u76 Z577 76),(R u106 Z2367 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1006,Z2768,Z1006,Z1006⟩,⟨Z1390,(R u57 Z3111 57),Z1390,Z1390⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4009,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R u71 Z739 71),(R u57 Z2490 57),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1072 u69 69),Z2833,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1541,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1541,Z1541⟩,⟨(R u121 (R u106 Z2096 106) 121),Z4108,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z879 26),(R (R (R (R (R Z2619 u19 19) u35 35) u52 52) u59 59) u179 179),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1213,(R u57 Z2927 57),Z1213,Z1213⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u128 (R Z3311 u124 124) 128),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z2316 101),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z952,(R Z2698 u124 124),Z952,Z952⟩,⟨(R u121 Z1280 121),(R u121 Z2944 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u3 Z3927 3),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z2388,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1018,Z2784,Z1018,Z1018⟩,⟨Z1425,(R u121 Z3136 121),Z1425,Z1425⟩,⟨(R u101 Z1938 101),Z4038,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u71 Z749 71),(R u121 Z2525 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1123,Z2843,Z1123,Z1123⟩,⟨Z1560,Z3209,Z1560,Z1560⟩,⟨(R u106 Z2144 106),Z4141,(R u106 Z2144 106),(R u106 Z2144 106)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R u60 Z2229 60),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z897,Z2644,Z897,Z897⟩,⟨Z1221,(R u121 Z2932 121),Z1221,Z1221⟩,⟨Z1653,Z3613,Z1653,Z1653⟩⟩,⟨⟨(R Z436 u74 74),Z2329,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z970,(R u101 Z2742 101),Z970,Z970⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u121 (R u106 Z2980 106) 121),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164),(R u3 Z3937 3),(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164),(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R u76 Z597 76),(R Z2434 u103 103),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1050,Z2791,Z1050,Z1050⟩,⟨(R (R Z1442 u90 90) u124 124),(R u121 Z3143 121),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2028,Z4053,Z2028,Z2028⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z1167 71),(R Z2857 u103 103),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1585,(R u128 Z3246 128),Z1585,Z1585⟩,⟨(R u106 (R Z2165 u74 74) 106),Z4157,(R u106 (R Z2165 u74 74) 106),(R u106 (R Z2165 u74 74) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z2589,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1193,(R u128 Z2896 128),Z1193,Z1193⟩,⟨Z1597,(R u128 Z3298 128),Z1597,Z1597⟩⟩,⟨⟨Z285,(R u76 Z2256 76),Z285,Z285⟩,⟨(R Z911 u90 90),Z2680,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z2937 121),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1754,(R u3 Z3901 3),Z1754,Z1754⟩⟩,⟨⟨Z535,(R u106 Z2356 106),Z535,Z535⟩,⟨Z1000,Z2764,Z1000,Z1000⟩,⟨Z1387,(R u121 Z3041 121),Z1387,Z1387⟩,⟨(R u101 Z1891 101),Z3997,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R u128 Z2475 128),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1060,Z2799,Z1060,Z1060⟩,⟨Z1528,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1528,Z1528⟩,⟨(R Z2061 u103 103),Z4077,(R Z2061 u103 103),(R Z2061 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z2195 u11 11) u35 35) u59 59) u171 171),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R (R (R (R Z2615 u35 35) u52 52) u59 59) u179 179),Z859,Z859⟩,⟨(R (R Z1205 u8 8) u23 23),(R u57 Z2924 57),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z1606,(R u128 Z3305 128),Z1606,Z1606⟩⟩,⟨⟨(R u71 Z330 71),(R u106 (R u76 Z2264 76) 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z944,Z2689,Z944,Z944⟩,⟨(R u121 Z1276 121),(R u121 Z2941 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1799,(R u3 Z3915 3),Z1799,Z1799⟩⟩,⟨⟨(R u76 Z578 76),(R u106 Z2372 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1009,Z2770,Z1009,Z1009⟩,⟨Z1391,(R u57 Z3112 57),Z1391,Z1391⟩,⟨(R u101 Z1933 101),Z4016,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u71 Z740 71),(R u121 Z2516 121),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1075 u69 69),Z2836,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1551 u78 78) u90 90),(R u128 Z3187 128),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z4110,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z2221,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u26 Z882 26),Z2636,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1215,(R u57 Z2928 57),Z1215,Z1215⟩,⟨(R u128 Z1636 128),(R u128 (R Z3315 u124 124) 128),(R u128 Z1636 128),(R u128 Z1636 128)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z2317 101),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z958,(R Z2699 u124 124),Z958,Z958⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2945 121),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1818,(R u3 Z3929 3),Z1818,Z1818⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R (R Z2404 u15 15) u39 39),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1020,Z2786,Z1020,Z1020⟩,⟨(R u76 Z1426 76),(R u121 Z3137 121),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u101 Z1939 101),Z4042,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u71 Z751 71),(R u121 Z2529 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1124,(R Z2853 u103 103),Z1124,Z1124⟩,⟨Z1566,Z3211,Z1566,Z1566⟩,⟨(R u106 Z2148 106),Z4143,(R u106 Z2148 106),(R u106 Z2148 106)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u60 Z2231 60),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z902,Z2646,Z902,Z902⟩,⟨Z1222,(R u121 Z2933 121),Z1222,Z1222⟩,⟨Z1712,Z3666,Z1712,Z1712⟩⟩,⟨⟨(R u76 Z520 76),Z2332,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),Z2748,(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R u121 Z3036 121),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1866,Z3983,Z1866,Z1866⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z2435,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1051,Z2792,Z1051,Z1051⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z3144 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨Z2054,Z4057,Z2054,Z2054⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z1172 71),Z2859,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1586,Z3263,Z1586,Z1586⟩,⟨(R u106 (R Z2166 u74 74) 106),Z4163,(R u106 (R Z2166 u74 74) 106),(R u106 (R Z2166 u74 74) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z2191 u35 35) u59 59) u171 171),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z2591,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1195,(R u128 Z2902 128),Z1195,Z1195⟩,⟨Z1598,(R u128 Z3299 128),Z1598,Z1598⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u76 Z2258 76),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z912 u90 90),Z2683,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z2938 121),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 Z1755 106),(R u3 Z3905 3),(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z538,(R u106 Z2361 106),Z538,Z538⟩,⟨Z1002,Z2766,Z1002,Z1002⟩,⟨Z1388,(R u57 Z3106 57),Z1388,Z1388⟩,⟨(R u101 Z1892 101),Z4002,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R u128 Z2478 128),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1062,Z2806,Z1062,Z1062⟩,⟨Z1530,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1530,Z1530⟩,⟨Z2064,Z4078,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2218,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R (R (R Z2616 u19 19) u52 52) u59 59) u179 179),Z864,Z864⟩,⟨Z1209,(R u57 Z2925 57),Z1209,Z1209⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u128 Z3306 128),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2304 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z945,Z2692,Z945,Z945⟩,⟨(R u121 Z1277 121),(R u121 Z2942 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R u3 Z3923 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u76 Z579 76),(R Z2379 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1012,Z2771,Z1012,Z1012⟩,⟨Z1392,(R u57 Z3118 57),Z1392,Z1392⟩,⟨(R u101 Z1936 101),Z4034,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 Z742 71),(R u121 Z2519 121),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1076,Z2837,Z1076,Z1076⟩,⟨Z1553,(R u128 Z3199 128),Z1553,Z1553⟩,⟨(R u121 Z2102 121),Z4112,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨Z179,Z2222,Z179,Z179⟩,⟨Z891,Z2641,Z891,Z891⟩,⟨Z1219,(R u121 Z2930 121),Z1219,Z1219⟩,⟨(R u128 Z1641 128),Z3324,(R u128 Z1641 128),(R u128 Z1641 128)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z2320 101),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z961,(R u101 Z2729 101),Z961,Z961⟩,⟨Z1341,(R u121 Z2977 121),Z1341,Z1341⟩,⟨(R (R (R Z1839 u35 35) u52 52) u164 164),(R u3 Z3931 3),(R (R (R Z1839 u35 35) u52 52) u164 164),(R (R (R Z1839 u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z2430 u103 103),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1021,Z2788,Z1021,Z1021⟩,⟨(R u76 Z1428 76),(R u121 Z3138 121),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u101 Z1940 101),Z4048,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z758,(R u121 Z2532 121),Z758,Z758⟩,⟨Z1125,(R Z2855 u103 103),Z1125,Z1125⟩,⟨Z1580,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1580,Z1580⟩,⟨(R u106 Z2154 106),Z4145,(R u106 Z2154 106),(R u106 Z2154 106)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R u60 Z2240 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z903,Z2674,Z903,Z903⟩,⟨Z1225,(R u121 Z2934 121),Z1225,Z1225⟩,⟨Z1750,Z3670,Z1750,Z1750⟩⟩,⟨⟨(R u76 Z522 76),(R u14 Z2339 14),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2753,(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1379,(R u121 Z3038 121),Z1379,Z1379⟩,⟨Z1868,Z3987,Z1868,Z1868⟩⟩,⟨⟨Z637,(R (R Z2458 u64 64) u176 176),Z637,Z637⟩,⟨Z1054,Z2796,Z1054,Z1054⟩,⟨Z1495,(R u121 Z3149 121),Z1495,Z1495⟩,⟨Z2055,Z4059,Z2055,Z2055⟩⟩,⟨⟨(R u76 Z801 76),Z2568,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1590,(R u128 Z3292 128),Z1590,Z1590⟩,⟨(R u106 (R Z2167 u74 74) 106),Z4164,(R u106 (R Z2167 u74 74) 106),(R u106 (R Z2167 u74 74) 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z2193 u11 11) u59 59) u171 171),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z845 65),Z2592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1197,Z2908,Z1197,Z1197⟩,⟨Z1603,(R u128 Z3300 128),Z1603,Z1603⟩⟩,⟨⟨(R u71 Z320 71),(R u106 Z2260 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z915 u90 90),Z2685,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z1248 57),(R u121 Z2939 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z1758 106),(R u3 Z3907 3),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨(R Z545 u67 67),(R u106 Z2366 106),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1004,Z2767,Z1004,Z1004⟩,⟨Z1389,(R u57 Z3110 57),Z1389,Z1389⟩,⟨(R u101 Z1901 101),Z4005,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z736 71),Z2483,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1067,Z2811,Z1067,Z1067⟩,⟨Z1535,(R (R (R Z3183 u30 30) u58 58) u190 190),Z1535,Z1535⟩,⟨(R u121 (R u106 Z2093 106) 121),Z4106,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2219,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z875 26),(R (R (R (R (R Z2618 u19 19) u35 35) u52 52) u59 59) u179 179),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1210,(R u57 Z2926 57),Z1210,Z1210⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u128 Z3310 128),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z361 71),(R u101 Z2313 101),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z948,(R Z2694 u124 124),Z948,Z948⟩,⟨(R u121 Z1279 121),(R u121 Z2943 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u3 Z3925 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u76 Z581 76),Z2382,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1017,Z2780,Z1017,Z1017⟩,⟨Z1393,(R u121 Z3132 121),Z1393,Z1393⟩,⟨(R u101 Z1937 101),Z4035,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u71 Z745 71),(R u121 Z2523 121),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1119,Z2839,Z1119,Z1119⟩,⟨Z1557,(R u128 Z3200 128),Z1557,Z1557⟩,⟨(R u121 Z2106 121),Z4113,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z2223,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z894,Z2642,Z894,Z894⟩,⟨Z1220,(R u121 Z2931 121),Z1220,Z1220⟩,⟨(R u128 Z1647 128),Z3551,(R u128 Z1647 128),(R u128 Z1647 128)⟩⟩,⟨⟨Z386,(R u101 Z2322 101),Z386,Z386⟩,⟨(R Z966 u67 67),(R u101 Z2740 101),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R u121 (R u106 Z2978 106) 121),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164),(R u3 Z3935 3),(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164),(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z2432 u103 103),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1022,Z2790,Z1022,Z1022⟩,⟨(R u76 Z1437 76),(R u121 Z3142 121),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2011,Z4050,Z2011,Z2011⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u71 Z1163 71),(R Z2856 u103 103),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1584,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1584,Z1584⟩,⟨(R u106 Z2164 106),Z4146,(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u106 Z2251 106),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z906,Z2676,Z906,Z906⟩,⟨Z1226,(R u121 Z2935 121),Z1226,Z1226⟩,⟨(R u106 Z1752 106),Z3754,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨(R u76 Z525 76),(R u14 Z2345 14),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),Z2755,(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148)⟩,⟨Z1381,(R u121 Z3039 121),Z1381,Z1381⟩,⟨Z1870,Z3991,Z1870,Z1870⟩⟩,⟨⟨Z638,(R (R Z2460 u64 64) u176 176),Z638,Z638⟩,⟨Z1056,Z2797,Z1056,Z1056⟩,⟨Z1498,(R u121 Z3150 121),Z1498,Z1498⟩,⟨(R Z2058 u103 103),Z4063,(R Z2058 u103 103),(R Z2058 u103 103)⟩⟩,⟨⟨(R u76 Z802 76),Z2578,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1177,(R u128 Z2887 128),Z1177,Z1177⟩,⟨Z1591,(R u128 Z3293 128),Z1591,Z1591⟩,⟨(R u106 (R Z2168 u74 74) 106),Z4167,(R u106 (R Z2168 u74 74) 106),(R u106 (R Z2168 u74 74) 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469965 ok2469965)
