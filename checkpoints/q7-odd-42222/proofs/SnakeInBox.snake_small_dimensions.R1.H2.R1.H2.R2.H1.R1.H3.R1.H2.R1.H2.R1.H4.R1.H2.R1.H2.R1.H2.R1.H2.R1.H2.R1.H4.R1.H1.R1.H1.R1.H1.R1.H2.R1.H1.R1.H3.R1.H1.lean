import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2374571 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 175926222913568) (lf 3195211) (lf 141839281831940)) (node (lf 117108257235077) (lf 66526426882133) (lf 1376296) (lf 117108257235077)) (node (lf 8338730055520019054755) (lf 1062975421309026468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3959857203) (lf 1711436586065690716) (lf 3959857203) (lf 3959857203))) (node (node (lf 9740205143287027277828) (lf 125907571875973) (lf 3391845) (lf 9740205143287027277828)) (node (lf 1253401) (lf 14564368585) (lf 102266661453876) (lf 1253401)) (node (lf 88255274414894044026257412) (lf 7315742821) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 846776247694688404) (lf 3482023) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1140957193) (lf 1712209) (lf 3506553) (lf 1140957193)) (node (lf 8117414157133615890572) (lf 1810645) (lf 109963645616186) (lf 8117414157133615890572)) (node (lf 1384489) (lf 16913375404) (lf 1384489) (lf 1384489)) (node (lf 1531963) (lf 3522841) (lf 1531963) (lf 1531963))) (node (node (lf 46731190542357) (lf 12544200348022960848916) (lf 105563317338136) (lf 46731190542357)) (node (lf 10805829789) (lf 7181475939) (lf 136353669906516) (lf 10805829789)) (node (lf 6936768500368374268044) (lf 1728691) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 106115557138605) (lf 3424565) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 872488965) (lf 175926222913568) (lf 3342667) (lf 872488965)) (node (lf 117110136348821) (lf 66526426865737) (lf 116559507521576) (lf 117110136348821)) (node (lf 29140078338083) (lf 1908903) (lf 29140078338083) (lf 29140078338083)) (node (lf 12148170915) (lf 16980345020) (lf 12148170915) (lf 12148170915))) (node (node (lf 1155085) (lf 21878079559) (lf 3539301) (lf 1155085)) (node (lf 10330573015638421438472) (lf 136903762026649) (lf 117659824472116) (lf 10330573015638421438472)) (node (lf 99517413531813) (lf 68726792478765) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148088985) (lf 3293449) (lf 12148088985) (lf 12148088985))) (node (node (lf 82814444134824463330082835) (lf 5704933395) (lf 3391869) (lf 82814444134824463330082835)) (node (lf 2080595991) (lf 14832803997) (lf 138550948364346) (lf 2080595991)) (node (lf 11342766245) (lf 974947) (lf 11342766245) (lf 11342766245)) (node (lf 1414197357163397146) (lf 3211553) (lf 1414197357163397146) (lf 1414197357163397146))) (node (node (lf 29139004465157) (lf 990910679573217428) (lf 125354526933016) (lf 29139004465157)) (node (lf 10805813393) (lf 1859747) (lf 138553766936676) (lf 10805813393)) (node (lf 35737416622121) (lf 206716307161176) (lf 35737416622121) (lf 35737416622121)) (node (lf 139101174472877) (lf 3359035) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630814725) (lf 55531042054213) (lf 3490133) (lf 4630814725)) (node (lf 7822230218758660702340) (lf 14564384981) (lf 1409068) (lf 7822230218758660702340)) (node (lf 29139809902597) (lf 15638241449) (lf 29139809902597) (lf 29139809902597)) (node (lf 1482805) (lf 3195139) (lf 1482805) (lf 1482805))) (node (node (lf 9887797112474236461060) (lf 114912455614661) (lf 3482023) (lf 9887797112474236461060)) (node (lf 102814874558611) (lf 136903761928345) (lf 1572928) (lf 102814874558611)) (node (lf 125905424130181) (lf 8389501005) (lf 125905424130181) (lf 125905424130181)) (node (lf 16711688361) (lf 3244303) (lf 16711688361) (lf 16711688361))) (node (node (lf 12013723795) (lf 1761491) (lf 3539325) (lf 12013723795)) (node (lf 1302683) (lf 139103053717661) (lf 125357211287616) (lf 1302683)) (node (lf 10994736874783114616866) (lf 1007699) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 846779546229620890) (lf 3408169) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 117108257235091) (lf 103367511432038939215151126) (lf 94568469331996) (lf 117108257235091)) (node (lf 12953329809) (lf 1603340847750594596) (lf 12953329809) (lf 12953329809)) (node (lf 3288703017) (lf 25233924184) (lf 3288703017) (lf 3288703017)) (node (lf 139100905971869) (lf 3473729) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 13221798021) (lf 55531042021381) (lf 3342685) (lf 13221798021)) (node (lf 1252047977422446610) (lf 14564384921) (lf 117659287601196) (lf 1252047977422446610)) (node (lf 55528894341157) (lf 136904835899593) (lf 55528894341157) (lf 55528894341157)) (node (lf 1387137825643986964) (lf 3326211) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 385041) (lf 6241787981) (lf 3408249) (lf 385041)) (node (lf 1286173) (lf 68725718556749) (lf 1867876) (lf 1286173)) (node (lf 1368103) (lf 59930162339885) (lf 1368103) (lf 1368103)) (node (lf 136352328220840) (lf 3326231) (lf 136352328220840) (lf 136352328220840))) (node (node (lf 46730922074131) (lf 51132995624981) (lf 94568200896536) (lf 46730922074131)) (node (lf 35736342749209) (lf 14765719712) (lf 117661166649416) (lf 35736342749209)) (node (lf 12483649698) (lf 679987) (lf 12483649698) (lf 12483649698)) (node (lf 139100906021045) (lf 3440941) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 86321931657349) (lf 972895731106496662) (lf 125354795368476) (lf 86321931657349)) (node (lf 6644080675) (lf 1062977070778040516) (lf 6644080675) (lf 6644080675)) (node (lf 3288670225) (lf 2072701) (lf 3288670225) (lf 3288670225)) (node (lf 1581215) (lf 3227973) (lf 1581215) (lf 1581215))))) (node (node (node (node (lf 1335429) (lf 21475369008) (lf 3244363) (lf 1335429)) (node (lf 117110136316053) (lf 48934106603545) (lf 102265856147496) (lf 117110136316053)) (node (lf 1351717) (lf 1062977070777794724) (lf 1351717) (lf 1351717)) (node (lf 3557187619) (lf 208915598770268) (lf 3557187619) (lf 3557187619))) (node (node (lf 92919001391241) (lf 125908377182341) (lf 3424613) (lf 92919001391241)) (node (lf 18143619768341) (lf 16711885013) (lf 105565196386356) (lf 18143619768341)) (node (lf 95119098552483) (lf 8389501035) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953493673) (lf 3514795) (lf 12953493673) (lf 12953493673))) (node (node (lf 14026940557) (lf 14027399313) (lf 3539321) (lf 14026940557)) (node (lf 1302559) (lf 2072797) (lf 116560715481146) (lf 1302559)) (node (lf 1333091880732508196) (lf 24696946736) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1414162721943142426) (lf 3244315) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 29138736029701) (lf 12544200349672429617172) (lf 109961363914776) (lf 29138736029701)) (node (lf 10805829785) (lf 6778806307) (lf 125358687682646) (lf 10805829785)) (node (lf 8707709974640019669132) (lf 15168323762) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 106115557138589) (lf 3473717) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 2483101701) (lf 1581245) (lf 3391829) (lf 2483101701)) (node (lf 117110136283269) (lf 48933972287513) (lf 136350717116456) (lf 117110136283269)) (node (lf 55528894275619) (lf 127558517047462) (lf 55528894275619) (lf 55528894275619)) (node (lf 12148170899) (lf 139104060407996) (lf 12148170899) (lf 12148170899))) (node (node (lf 24740957921293) (lf 14430052551) (lf 3408241) (lf 24740957921293)) (node (lf 14563877013) (lf 16711885001) (lf 136351522422836) (lf 14563877013)) (node (lf 95119098552453) (lf 8389501029) (lf 95119098552453) (lf 95119098552453)) (node (lf 16711590057) (lf 3178765) (lf 16711590057) (lf 16711590057))) (node (node (lf 10403094675) (lf 14430150867) (lf 3416479) (lf 10403094675)) (node (lf 10805829787) (lf 16980353237) (lf 109964048269376) (lf 10805829787)) (node (lf 32438747504683) (lf 974931) (lf 32438747504683) (lf 32438747504683)) (node (lf 11585104749883086422042) (lf 3178789) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 46732801187861) (lf 972894631594852500) (lf 136349643374616) (lf 46732801187861)) (node (lf 12953329821) (lf 1876069) (lf 138555109113976) (lf 12953329821)) (node (lf 4362477615) (lf 25233924214) (lf 4362477615) (lf 4362477615)) (node (lf 139101174472861) (lf 3350935) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13221601413) (lf 46734143692805) (lf 3539285) (lf 13221601413)) (node (lf 17044108140563) (lf 119311441764553) (lf 102266124582956) (lf 17044108140563)) (node (lf 55528894308389) (lf 16712016073) (lf 55528894308389) (lf 55528894308389)) (node (lf 169328347856932) (lf 3227907) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 95118293082253) (lf 128107132035271) (lf 3359091) (lf 95118293082253)) (node (lf 10537361555) (lf 1728667) (lf 1638472) (lf 10537361555)) (node (lf 99517413499013) (lf 8389500973) (lf 99517413499013) (lf 99517413499013)) (node (lf 16711688345) (lf 3326223) (lf 16711688345) (lf 16711688345))) (node (node (lf 12013756563) (lf 14430134419) (lf 3383707) (lf 12013756563)) (node (lf 1302679) (lf 23488880670) (lf 136352327729216) (lf 1302679)) (node (lf 102815948431523) (lf 1007667) (lf 102815948431523) (lf 102815948431523)) (node (lf 139101174472891) (lf 3457321) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 99516339626131) (lf 103367511405016791359471638) (lf 1277980) (lf 99516339626131)) (node (lf 1335331) (lf 1603336999258325028) (lf 1335331) (lf 1335331)) (node (lf 4362477613) (lf 16712007896) (lf 4362477613) (lf 4362477613)) (node (lf 139100905906333) (lf 3522881) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 22541666164741) (lf 11953868503918762827780) (lf 3318163) (lf 22541666164741)) (node (lf 118207768879251) (lf 136903762043081) (lf 125355869110316) (lf 118207768879251)) (node (lf 55528894275589) (lf 128108474212521) (lf 55528894275589) (lf 55528894275589)) (node (lf 169328347742228) (lf 3350935) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 148437157003280) (lf 6241755205) (lf 3424633) (lf 148437157003280)) (node (lf 8117414157133615939732) (lf 68725718556701) (lf 2031736) (lf 8117414157133615939732)) (node (lf 161631296610338) (lf 68726792233005) (lf 161631296610338) (lf 161631296610338)) (node (lf 136352328220824) (lf 3408153) (lf 136352328220824) (lf 136352328220824))) (node (node (lf 29139004465171) (lf 12544200349672429731908) (lf 98966247473176) (lf 29139004465171)) (node (lf 35736342732825) (lf 14765654176) (lf 125357748158536) (lf 35736342732825)) (node (lf 1417261) (lf 13651140118577370775602) (lf 1417261) (lf 1417261)) (node (lf 103916399599773) (lf 3457325) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 99516339658901) (lf 118761685827734) (lf 136349911810076) (lf 99516339658901)) (node (lf 11208532131) (lf 1062977070778040484) (lf 11208532131) (lf 11208532131)) (node (lf 4362477585) (lf 1711436586065690716) (lf 4362477585) (lf 4362477585)) (node (lf 1532063) (lf 3211591) (lf 1532063) (lf 1532063))))) (node (node (node (node (lf 1335443) (lf 21475368992) (lf 3260747) (lf 1335443)) (node (lf 99516339626117) (lf 66526426882121) (lf 105564391079976) (lf 99516339626117)) (node (lf 29139809902627) (lf 1908963) (lf 29139809902627) (lf 29139809902627)) (node (lf 3557187603) (lf 16980476124) (lf 3557187603) (lf 3557187603))) (node (node (lf 110512261177481) (lf 116561655931012) (lf 3457381) (lf 110512261177481)) (node (lf 10330573015638421454868) (lf 14564368537) (lf 109963242962996) (lf 10330573015638421454868)) (node (lf 99517413499043) (lf 68726792478821) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953493657) (lf 3547567) (lf 12953493657) (lf 12953493657))) (node (node (lf 14027071633) (lf 14027391120) (lf 3187075) (lf 14027071633)) (node (lf 2214846491) (lf 1810589) (lf 125356808634426) (lf 2214846491)) (node (lf 1333091880732508168) (lf 202317387923504) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1414197357163462698) (lf 3277083) (lf 1414197357163462698) (lf 1414197357163462698))) (node (node (lf 46730922074117) (lf 119311307415701) (lf 116558433779736) (lf 46730922074117)) (node (lf 12953329823) (lf 1876195) (lf 136353804124246) (lf 12953329823)) (node (lf 3288719403) (lf 8121147479) (lf 3288719403) (lf 3288719403)) (node (lf 139101174472885) (lf 3506485) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 3424597) (lf 4630585349)) (node (lf 6641530511650192507012) (lf 66526426865689) (lf 138549740404776) (lf 6641530511650192507012)) (node (lf 29140078370853) (lf 16712016101) (lf 29140078370853) (lf 29140078370853)) (node (lf 12550824099) (lf 3162371) (lf 12550824099) (lf 12550824099))) (node (node (lf 24740957888517) (lf 14362935495) (lf 3441009) (lf 24740957888517)) (node (lf 32437539397651) (lf 14564270233) (lf 138550545711156) (lf 32437539397651)) (node (lf 125905692598437) (lf 7315693645) (lf 125905692598437) (lf 125905692598437)) (node (lf 16711590041) (lf 3244301) (lf 16711590041) (lf 16711590041))) (node (node (lf 12013707411) (lf 1745107) (lf 3441021) (lf 12013707411)) (node (lf 1319071) (lf 14832803997) (lf 116561118134336) (lf 1319071)) (node (lf 32438613270563) (lf 974899) (lf 32438613270563) (lf 32438613270563)) (node (lf 12685107379) (lf 3309861) (lf 12685107379) (lf 12685107379))) (node (node (lf 46732801122309) (lf 990909030104334484) (lf 138548666662936) (lf 46732801122309)) (node (lf 10805780625) (lf 59930162274341) (lf 10805780625) (lf 10805780625)) (node (lf 35737416605737) (lf 206716307161176) (lf 35737416605737) (lf 35737416605737)) (node (lf 103915996946589) (lf 3408193) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 11074183301) (lf 55530236715013) (lf 3359063) (lf 11074183301)) (node (lf 47830433718291) (lf 14564384969) (lf 105564659515436) (lf 47830433718291)) (node (lf 55528088969221) (lf 16712016041) (lf 55528088969221) (lf 55528088969221)) (node (lf 169328347856916) (lf 3252619) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 95118293049477) (lf 8560262138234951729288) (lf 3252619) (lf 95118293049477)) (node (lf 12550643867) (lf 14765670554) (lf 1736788) (lf 12550643867)) (node (lf 125906229502117) (lf 68726792429645) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711491737) (lf 3358995) (lf 16711491737) (lf 16711491737))) (node (node (lf 1220629) (lf 1728659) (lf 85772107743256) (lf 1220629)) (node (lf 1318945) (lf 14765719760) (lf 138551351017536) (lf 1318945)) (node (lf 11544125602) (lf 811091) (lf 11544125602) (lf 11544125602)) (node (lf 103916399665325) (lf 3522857) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 117108525670547) (lf 118761685926086) (lf 102265050841116) (lf 117108525670547)) (node (lf 2617548835) (lf 13134568224772871192612) (lf 2617548835) (lf 2617548835)) (node (lf 35737416572945) (lf 8389615723) (lf 35737416572945) (lf 35737416572945)) (node (lf 7084401006900703232156) (lf 3547567) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 22541666230281) (lf 11953940561512800755716) (lf 3342687) (lf 22541666230281)) (node (lf 118208171548823) (lf 119311441666201) (lf 136350985551916) (lf 118208171548823)) (node (lf 88253503491431971867082756) (lf 136904835670185) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99517816152213) (lf 3416479) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 1302673) (lf 5167947789) (lf 3449251) (lf 1302673)) (node (lf 8117414157133615939724) (lf 68725718491165) (lf 2064508) (lf 8117414157133615939724)) (node (lf 11342766243) (lf 139104127590573) (lf 11342766243) (lf 11342766243)) (node (lf 136351522816152) (lf 3424537) (lf 136351522816152) (lf 136351522816152))) (node (node (lf 46732801122323) (lf 12544200349672429731860) (lf 1245208) (lf 46732801122323)) (node (lf 35736342700049) (lf 14497218720) (lf 136352864600136) (lf 35736342700049)) (node (lf 11068532859376786292772) (lf 1859795) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 139100906021037) (lf 3375413) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 117108525703317) (lf 1777753) (lf 94569274638376) (lf 117108525703317)) (node (lf 12013838499) (lf 8707908163813707907236) (lf 12013838499) (lf 12013838499)) (node (lf 106114751766697) (lf 208915598884972) (lf 106114751766697) (lf 106114751766697)) (node (lf 12886425758) (lf 3490121) (lf 12886425758) (lf 12886425758))))) (node (node (node (node (lf 10872832132) (lf 175926222913568) (lf 3293515) (lf 10872832132)) (node (lf 117108525670533) (lf 66526426882073) (lf 109962437656616) (lf 117108525670533)) (node (lf 55528088969251) (lf 1908935) (lf 55528088969251) (lf 55528088969251)) (node (lf 12550840499) (lf 16980476092) (lf 12550840499) (lf 12550840499))) (node (node (lf 110512261243017) (lf 125357748953220) (lf 3506533) (lf 110512261243017)) (node (lf 10330573011789929414664) (lf 136903762026697) (lf 116560312827956) (lf 10330573011789929414664)) (node (lf 125906229436579) (lf 59930565189677) (lf 125906229436579) (lf 125906229436579)) (node (lf 16711688373) (lf 3227913) (lf 16711688373) (lf 16711688373))) (node (node (lf 7674638256168252833928) (lf 5839167571) (lf 3219847) (lf 7674638256168252833928)) (node (lf 2214846487) (lf 16980353237) (lf 136351925076026) (lf 2214846487)) (node (lf 1333091880732491784) (lf 1007735) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1414197357163462682) (lf 3326235) (lf 1414197357163462682) (lf 1414197357163462682))) (node (node (lf 46732801155093) (lf 990910679573217476) (lf 117657945423896) (lf 46732801155093)) (node (lf 10805813401) (lf 15369789603) (lf 138552827412566) (lf 10805813401)) (node (lf 3154468903) (lf 2039929) (lf 3154468903) (lf 3154468903)) (node (lf 106115557073053) (lf 3522869) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 2483200005) (lf 55530505183301) (lf 3473749) (lf 2483200005)) (node (lf 7822122132367603810436) (lf 66526426767385) (lf 98967589650476) (lf 7822122132367603810436)) (node (lf 55528357437477) (lf 15638241481) (lf 55528357437477) (lf 55528357437477)) (node (lf 12550824083) (lf 3187075) (lf 12550824083) (lf 12550824083))) (node (node (lf 42334217805837) (lf 12101460473106039078920) (lf 3457393) (lf 42334217805837)) (node (lf 1270031589472165906) (lf 16711884953) (lf 1523770) (lf 1270031589472165906)) (node (lf 125906229469349) (lf 7315693613) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953395353) (lf 3211535) (lf 12953395353) (lf 12953395353))) (node (node (lf 10403111059) (lf 14295916691) (lf 3473789) (lf 10403111059)) (node (lf 10671579287) (lf 16980353181) (lf 117660629778496) (lf 10671579287)) (node (lf 58827831877675) (lf 1007715) (lf 58827831877675) (lf 58827831877675)) (node (lf 12685107355) (lf 3309863) (lf 12685107355) (lf 12685107355))) (node (node (lf 99516071190675) (lf 990910679573102740) (lf 92369446043676) (lf 99516071190675)) (node (lf 12953329817) (lf 1603340847750594628) (lf 12953329817) (lf 12953329817)) (node (lf 26941055115281) (lf 206716307161176) (lf 26941055115281) (lf 26941055115281)) (node (lf 139100905971885) (lf 3440961) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 13221666949) (lf 55531042086981) (lf 3277149) (lf 13221666949)) (node (lf 47830836387863) (lf 16711885015) (lf 109962706092076) (lf 47830836387863)) (node (lf 29140078338053) (lf 15638012073) (lf 29140078338053) (lf 29140078338053)) (node (lf 1387137825643986964) (lf 3285391) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 253969) (lf 22146793548) (lf 3375481) (lf 253969)) (node (lf 837756402579759250) (lf 1810525) (lf 1753174) (lf 837756402579759250)) (node (lf 125906229436549) (lf 68726792429613) (lf 125906229436549) (lf 125906229436549)) (node (lf 105565197238424) (lf 3490067) (lf 105565197238424) (lf 105565197238424))) (node (node (lf 29138736029715) (lf 1744981) (lf 92369177608216) (lf 29138736029715)) (node (lf 35736342749213) (lf 120960776274080) (lf 116561655005256) (lf 35736342749213)) (node (lf 12483657899) (lf 811059) (lf 12483657899) (lf 12483657899)) (node (lf 103916399665309) (lf 3309867) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 117110136283283) (lf 118761685926038) (lf 109961632350236) (lf 117110136283283)) (node (lf 2885984291) (lf 1603340847750348836) (lf 2885984291) (lf 2885984291)) (node (lf 4362477609) (lf 8389615675) (lf 4362477609) (lf 4362477609)) (node (lf 1581243) (lf 3178821) (lf 1581243) (lf 1581243)))) (node (node (node (lf 40134926082057) (lf 125908377215173) (lf 3514795) (lf 40134926082057)) (node (lf 86871620378770) (lf 136903762043033) (lf 1474612) (lf 86871620378770)) (node (lf 88255274378863047984037892) (lf 1941613) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12148056213) (lf 3449251) (lf 12148056213) (lf 12148056213))) (node (node (lf 1294480) (lf 7315628109) (lf 3473785) (lf 1294480)) (node (lf 8117414155484147122316) (lf 1567303803253391388) (lf 105565599039546) (lf 8117414155484147122316)) (node (lf 11275657378) (lf 15906668716) (lf 11275657378) (lf 11275657378)) (node (lf 136352328122520) (lf 3490073) (lf 136352328122520) (lf 136352328122520))) (node (node (lf 29139004497941) (lf 12544182333624451366932) (lf 102264782405656) (lf 29139004497941)) (node (lf 10625612834976808796176) (lf 120960776274080) (lf 138551887888456) (lf 10625612834976808796176)) (node (lf 11068532859376786243596) (lf 1859763) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 139100906021021) (lf 3391797) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 99516071190661) (lf 48934106603593) (lf 98967321215016) (lf 99516071190661)) (node (lf 12013854883) (lf 1044961022799544484) (lf 12013854883) (lf 12013854883)) (node (lf 97318390276241) (lf 208915598884956) (lf 97318390276241) (lf 97318390276241)) (node (lf 1581121) (lf 3162443) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def p2374571 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a276c1730405 0x112c1ef44ef843e 0x10e2279c43909e3 0x13de22484f58896) (w 0x13ee1be84f986d6 0xf8227ec37706f9 0xb2c1c244ff873e 0xe4c21a84028a03)) (q (w 0x7f2281c001046e 0x112c205403d807a 0x141e1d283f28a0b 0xf8c284c4310849) (w 0xe4a286c2f10a17 0xe560008393872a 0x10ec287c43d07dd 0xd8a289c2050a23))) (q (q (w 0x112c224451584aa 0x65228cc3ed0a2f 0xe8c208451b8302 0x147e27f844c8a3b) (w 0xfa290c3a50885 0x64a072c0e501e2 0xe6c1d945238232 0xadc1bd43b38076)) (q (w 0xd6e219835a8a4b 0xdfa219c0ed007d 0x89417f45278576 0x1c412782688a53) (w 0x14b628e83e48a57 0x9d2297c44b0775 0xe941f345318496 0x14d614384d88a67)))) (q (q (q (w 0xd8a1c3c31f070d 0x92c13b4537849a 0x1dc04580068a73 0x49c09b80068117) (w 0x33c027809e8a77 0x33e21e843a809f 0x10aa29ec077000d 0xb441c4442b8a2e)) (q (w 0x150616383888a7f 0x8dc1d784470801 0xb9c1b145438076 0x1516186837285cf) (w 0x108a2a3c1e50711 0xa041b64423887a 0x152e28284388a93 0xf622a6c4f107d9))) (q (q (w 0xdaa2a7c3e1087a 0x81a1f9c3f30a42 0xaec1c142078a22 0x1546123825e8a43) (w 0x93413445538502 0x155e22584208aab 0xf6a210c4f50841 0xe841f143db8862)) (q (w 0xe8c1f2819a89eb 0x113a2acc25f0822 0xd441bf444f8862 0xddc1bf455b84c2) (w 0x8222afc2bb0abb 0x10e41b4456187e6 0x7742a0439d873a 0x8242a6819a8ac7))))) (q (q (q (q (w 0x159e19e82fa8acb 0xdaa092c1250341 0x1534104456989e6 0x63c0c680068a9b) (w 0x15b6296825e8ad7 0xe222b7c1f9007d 0xe222b8c2cf03e2 0x33401f4573859e)) (q (w 0x8dc1cd84088aeb 0x15de0a981d08737 0x6622bcc1fb007d 0x81c1b6457b8302) (w 0x100620082368afb 0x156a2bfc35306fd 0xe7c1d1844d0822 0x10321d1c3e107ca))) (q (q (w 0x142c0c9440d887a 0x97a2adc2f30823 0x19c145819506b2 0x160e21e844c8b03) (w 0x8da2c2c1810325 0x9aa1c7c38f07fe 0x93413343ff8102 0x162612882748b0f)) (q (w 0x162e098822305fd 0xb9410f830f05fd 0xb1c126826c8b1b 0x164627b837c8b1f) (w 0x66a20ac4530829 0x13cc0c9459380ce 0xbc41a7837c8b2b 0x166627981948b2f)))) (q (q (q (w 0xa3c1b8436986d2 0x10ce07184328b37 0x10941c0834f05e1 0xf8c1cf83a1089a) (w 0x143c1de439f87c2 0x167611082fe8a1f 0xefa2cfc2c30709 0x29c22083bf883e)) (q (w 0x168600f828f0b36 0xe5e11b83970809 0x16641b84405882e 0x1666144836e882f) (w 0xbea2d1c06704bd 0x7c05445a58622 0xdca2d4c28b0b4f 0x8442a845ab8632))) (q (q (w 0xbcc1aa825e8b5b 0x16c610882f68b5f 0x102a2d9c55707a1 0x100c11b452f8a5e) (w 0x81e10383708807 0xf4a2dac1350341 0xc4c1b943a18742 0x16562ca836e8b6f)) (q (w 0x81a1d7c3af0075 0xe941e045b982e6 0xef621e83bc874b 0x10921e0c32b06f9) (w 0x113e1778425889e 0x16ee1be842b0689 0x9721e9c4f507a5 0x102c0cb84f586b2)))))) (q (q (q (q (q (w 0xd4412e43df87be 0x162611585888b7b 0xbc2013c0270469 0xd5c1c08235884a) (w 0x144c1b645bf86a6 0xcac2c883708a27 0xe761ce84488b23 0x8222e0c2c70569)) (q (w 0x44c0a345c38a1e 0x61c0ea81a08b8b 0x102620482368b8f 0x102c03584f506d1) (w 0x17261b684390896 0xd8a296c52d04b9 0x152c12d45cb85d2 0xe9e21a83a68a97))) (q (q (w 0x21fcc43507f1 0xda221ac445071a 0x54c08045cd8afe 0xf842c1837e8b9f) (w 0x160e0ca834707c3 0x17322e8c39d06fd 0x6522e6c36d09ee 0xd342c143e187c2)) (q (w 0x91c13945838b9a 0x112c21c837084e7 0x8c02344498892 0x13e627c83828047) (w 0x64a2e6c2430add 0xb722dfc5bf073e 0xb9417e45cd8b9a 0x26c13b42fd825a)))) (q (q (q (w 0xa042a5836c8ba7 0xa542e6454b848e 0x17561b284b68b9b 0xdea24dc1130935) (w 0x90c16e45d7863e 0x15bc15680ef0bb3 0x177627b837e8bb7 0xf9c239806b0a35)) (q (w 0xf9e2ae845107ea 0x17521f0c06b07c1 0xc6c18145cd8b9a 0xdec18f832b08f2) (w 0x98c0818351041a 0x113420583df04ba 0x115421e844b00ce 0xdb42e4843b0872))) (q (q (w 0xc8c198839a84c7 0x924000837b0732 0x974088810506a2 0x19c226840b07be) (w 0x1154237843d0896 0x1724131843b0872 0x7dc22f425d86da 0xb141f3825d051a)) (q (w 0x3ac239425d856e 0xd1c2e683e101d7 0x176c12e82b7069a 0x1ac2c1425d8962) (w 0xadc162847304c7 0x97612e84b30512 0x11a207fc0ff06c5 0x1122181c4570226))))) (q (q (q (q (w 0x13d40ca437b8512 0xa0414684668737 0x41c983c287bf 0x2bc0e54393815e) (w 0xd6e229835a8787 0xf861788357032d 0x47c1c684450795 0xd5c178438d8002)) (q (w 0xfa622983e887cf 0x9a1c8c3910001 0xaec13140278456 0x102e13e82d884c7) (w 0x170221dc5bd06fd 0xc4417e443d849a 0x11161b2854885fb 0xea000c3990001))) (q (q (w 0xedc024403b8762 0x1261da80488733 0x12211bc407046d 0x10c4217404988a6) (w 0xed620f83fc8763 0xf521ccc41f0731 0x111c1c843b787ea 0xf5622384008723)) (q (w 0x8da1d4c41b0751 0xfac1dc42378836 0xf1e1f583c68773 0x47a000c3eb0001) (w 0xe541e58403066a 0xd84136411f886a 0xaf41ba840287d7 0xe521fac38306fa)))) (q (q (q (w 0x119a1fec183030a 0x118a142c285051e 0x150a142c2850a6a 0x1752200c16b0646) (w 0x143c05444078a72 0x107e2db84b28837 0xef403080a9003e 0x5b406d820907de)) (q (w 0x10bc145841e885f 0x13540d384ac883f 0x10c62a384b0885f 0x2a400f82ab0965) (w 0x36c10483ef077a 0xef6030827d02da 0xe221f7c16d0405 0xa6c1b9444783e6))) (q (q (w 0x5dc101429b8626 0x112e03381948893 0x57a229c05f0329 0x51a015c16f0056) (w 0xc7c1c24455803e 0x11e610885ae88cf 0xbea27ac21105e5 0x107a29ac2e5061a)) (q (w 0x7c42488473077a 0xef624f838903de 0x117220fc10f05e1 0x10c424f43bd877a) (w 0x4342b243bd877a 0x153428d44318926 0x152619e83848a73 0x80a218c5390862))))))) (q (q (q (q (q (q (w 0x1706278854d87da 0x5dc03385cd8a36 0x164c1e981468bb7 0x111c2efc493021a) (w 0xdcc15584c1003e 0x10c406d85db08ea 0x1592218c17700ce 0x14e629c84c50226)) (q (w 0x13041f185090b61 0x124c1558593065e 0x11d4089844706e6 0x14e406d85db098a) (w 0x10c60bb80670862 0x11d406d85c30b51 0x130400f85df088e 0x5dc03383190bb6))) (q (q (w 0x44c2e08592888f 0x10c422385db098a 0x43424d443182ee 0x126e1458478888f) (w 0x142423c82ab0995 0x9f41f283e30a3a 0x60408983730896 0xe240f484bf09a2)) (q (w 0x132a23cc0670a92 0x171400f85398626 0x119c2d885388b83 0x44c22583e30a12) (w 0x7a425f84d10302 0x11e623c85490712 0x12cc29cc2ab06e5 0x2b404983988a93)))) (q (q (q (w 0x10241ca83b30492 0x5340a5814f0806 0x1522049c0670302 0x164c1f183a108aa) (w 0x52e2488171021a 0x57c0ae802f0125 0xe240f5847708ce 0x125c265801b003a)) (q (w 0xe841ed8455028e 0x60422583e507c6 0xf44278819a829b 0x19c0a684c108aa) (w 0x12420a6c14b0632 0x12420a6c14d021a 0x11e40a6831982e2 0xe662e084d0829b))) (q (q (w 0xbdc0ae82170125 0x136c24b8477065e 0xe641c481eb0626 0x51c00e801b08aa) (w 0xc4c2604399888e 0xf940a584550732 0xf8c28483db0742 0x11e40a684470336)) (q (w 0xc6422e80670862 0x52e22e843108f2 0xc40a7838f0755 0x24a0a6c15f02ba) (w 0x57c0ae802f005a 0xf8c1ed83e50056 0x168a016c10d0b26 0x14cc28e819706b2))))) (q (q (q (q (w 0xbe1798429084e 0x24e25a814b0779 0xec41c2831f0685 0x5dc06d820907e2) (w 0x7940f8847b09a6 0xbc20a5c46b0712 0x2420a7c32105c2 0xc7c01640918096)) (q (w 0x127423d8171070a 0x13841c481e903d6 0x1732016c4ab08d6 0x19c01684d302ee) (w 0x52c23584e10956 0x112a016c093098e 0xaac2d540938302 0x120401684bc8297))) (q (q (w 0xbdc10b83d4805b 0x5a41014319829e 0xe6606c820482d3 0xef600d8011028d) (w 0x100a218c10705e1 0x44c1f0444787fa 0xf8618f833d098a 0x119e0b881770929)) (q (w 0x7940f7831f0686 0x10fc1d88389070a 0xb6a23bc28d06e2 0xc7c0bb83450482) (w 0x12560b8834288f3 0x11e425181e9091e 0xe241c28093063e 0xec4221853308ee)))) (q (q (q (w 0x11de1468371087e 0x51a23cc29505b1 0x36c103416f82de 0x7c425f846708ea) (w 0x167a103c1e503de 0x164c086849307c2 0xe2410384a100ce 0x110c21c85330aae)) (q (w 0xb423b828d06e2 0xbc41a4836a840f 0xfbe28383ee87c3 0xfbc214844307c1) (w 0x118422c831f021e 0x7960f281ef070a 0x116c0c083030325 0x11620f2c2eb03ca))) (q (q (w 0xe1418f833d092a 0x14cc1d881e508d2 0x102c1b88443087e 0xb4103845f0712) (w 0x16412f41e5896a 0xbb420480010492 0xf52103c32d0642 0xbb60a78319065a)) (q (w 0x512181c32f0685 0x6fa07ac14701ea 0x37401d414586ce 0x7960f284bc8633) (w 0x11bc190c0db0b71 0xe240f781f108fa 0x110c299809308fe 0x11fa196c28d06e2)))))) (q (q (q (q (q (w 0x122422b85470126 0x14cc246832d090a 0x115c14683710886 0x9441b140938912) (w 0xf862888202865b 0x79424180930059 0xb9418782fa805b 0x79617184308127)) (q (w 0x68401a818b000d 0x124423981350182 0x154204800101e6 0x26406481c68003) (w 0x97c2a983590492 0xe3c1dc83f7043a 0x26600d828d0812 0x3260f181e108e1))) (q (q (w 0x135a1dcc405057d 0x37410443ef851e 0x9241e1417582ea 0xb8c1ca43c386b2) (w 0x16a404c44058806 0x26614680a9014a 0x2a60c58189000d 0x10262d080c70b51)) (q (w 0x13f2218c2e105dd 0xa341b884390a2e 0x37c204821c88b3 0xe3c04c83c907ee) (w 0x31c053421d87aa 0x26410e801b01be 0x6e14683d50792 0x37c1ac80c5038d)))) (q (q (q (w 0x26400d83c904be 0x97a00dc28d07aa 0x54409083c3077a 0x740bc80f5028e) (w 0xf341e28039006e 0x8dc1cb801b07ae 0xfa40c883770576 0x110c1d283b7086e)) (q (w 0xccc195832303fe 0xdc421c85050662 0x145c1bb837f051a 0x6e14683710872) (w 0x19406480010971 0xcc400d806100b2 0x1164191832b0666 0xee2000c02d028a))) (q (q (w 0x12d200dc3450472 0x6f2000c45d0002 0x97a000c00106ce 0x4257402d8492) (w 0x9540c583628003 0x7b403981a0806f 0x16614185508073 0x1962398085000d)) (q (w 0x4fc00180fb0a51 0x26618682e50616 0x29e03080db0b51 0x316177835504b5) (w 0xc2a063c29706e5 0x147c0c940c9827e 0x37e195811306fa 0xb6207ac42b0685))))) (q (q (q (q (w 0x5c11341218582 0x9a20a2c26704d2 0xa941b082cd00fa 0x5e62b4819482a3) (w 0x81a017c113005d 0x65a0e3c2ef020e 0xbc1ab83550ada 0x29c217402f8226)) (q (w 0x4540e3421d877e 0x18412f849b06aa 0x13520e3c2110516 0x104c1d280a7034e) (w 0x12b410e8427038e 0x137c1458211005e 0x13a20e3c0610626 0x16020e3c1c7061a))) (q (q (w 0xfb410ec4f10a0a 0x71c18a848c846f 0x65e08d8196838f 0x1594104800b0835) (w 0xddc25e400b80c6 0xd841344239895e 0x96e172830a8493 0xe221a2c17708a9)) (q (w 0x14bc05243978586 0xbe033802e814b 0x31a1dbc17108a9 0xa9c2db43bd861a) (w 0x6600c8224854f 0x14d21dfc24b04cd 0xc21e1c33d025a 0x6417c43ab8756)))) (q (q (q (w 0xbe61ba837c8033 0xf160b584010a86 0x50a17cc32305f1 0x84401743238226) (w 0x112c1a8852c805f 0xdfe033857f06fe 0x1134299840d0735 0xdfe033837f08a2)) (q (w 0x155c1cdc3e70325 0x44c2e283d109e2 0x15c0ca43c98656 0xebc01d839107fa) (w 0xf561a782ee879b 0xdf21ebc32b05ed 0x34c04f440186a6 0x27e13a827b04a6))) (q (q (w 0xdf2028c05106c5 0xe02069c3750652 0xf541be4409869e 0x109e16385468837) (w 0x154a215c11305ed 0xe52217c06b0422 0x16c0ca44558216 0x46c1fe839100b7)) (q (w 0x5ec10443918216 0x116e115853088b3 0x86a210c42105e1 0x64a1fbc43507ee) (w 0x100608c83370802 0xdba202c2e10809 0xdbe1a683570842 0x108612f835505dd)))))))) (q (q (q (q (q (q (q (w 0xc961ba832506f9 0x12e12a804b0569 0x16ba0a2c2cb0289 0xba12ac5050aae) (w 0x14f4134402f8516 0xbbc2128382886b 0x9ac134820d056e 0x118608c8198884b)) (q (w 0x83e10782150a05 0x1a10ac31104b5 0xf4c0c94087810e 0xe60c5803887a7) (w 0xf12229c18108a5 0xd942a543c582f6 0x11a605a82b488cf 0x63417481230b9d))) (q (q (w 0xd8418382748247 0x11c614c82d888df 0x11d608881050729 0x174a08fc113023d) (w 0x147c1c0447784a6 0x12ca23ec3770af6 0x49c0d0448f803e 0x84414484208927)) (q (w 0x125e11183ea892b 0x76c05a856b0aed 0x1a603483fc8937 0x8b224ec34706f9) (w 0x126a255c29f0562 0x5dc23f449b8006 0x13062888448897f 0x12ca091c13d0245)))) (q (q (q (w 0x11342cb44c7805e 0x13461f184ff0a12 0x136e08a821907ad 0x147e15582970459) (w 0x572296c1df0ae5 0x15f20aec16d021a 0x66a297c0db050e 0x93c0034535821a)) (q (w 0x49e0938137049f 0xdf2034c0690335 0xaf41c1453d8666 0xcc41c142bd8662) (w 0x152610885a28a87 0x138423d82d109d5 0x138c19e849885a3 0xd1c1a680de88f7))) (q (q (w 0xd341e981468933 0x107e197841e87a7 0x107a2a5c0130449 0x944234441f8692) (w 0x5c1344469858a 0x77c29f401784ce 0x6360c685ca8aa3 0xbea286c50d0325)) (q (w 0x7cc29f4553863e 0x159618a83728a7f 0x6440db456d8546 0x15ee0ff80a10aef) (w 0x93421245818ada 0x1144299819500aa 0x7a41c34425893a 0x12f425c849105e2))))) (q (q (q (q (w 0xf8c0b88509036e 0xd241a6819307a6 0x37c08984810322 0x12cc240801f0972) (w 0xc340508347069a 0xa8c06fc3730626 0xe1c0d884b0870f 0xa2c2a443878b02)) (q (w 0x12761c384b487a7 0xe1c155851f0131 0xbc25c438781be 0xe1c06f82ab0966) (w 0x14e206fc481093a 0x52417f4387863a 0xf4c25c82e5042a 0x31c1a5822d0966))) (q (q (w 0xdcc13e85a3041a 0x112c1f2851d0696 0x37c1c3834d093a 0x154a063c0df062a) (w 0xd1c1e040df8206 0xd2e2688192862b 0x27a1c3c0c70975 0x394090449d8456)) (q (w 0xb0425a40e58522 0x147e28582f489a3 0x145c0c980df06f9 0xd3422184390a66) (w 0x1d404340df868e 0xfbe14683ee810f 0x92c2c58051000d 0x15262c884b880a3)))) (q (q (q (w 0x31c0c880a10375 0x6ee14a849c818f 0xe1c06380e50ba9 0x13c421c859a818f) (w 0x12cc06384b50896 0x2841a685d50376 0x113c18a40c7870e 0xd2427a40e58422)) (q (w 0x12cc19580e48377 0xd2425c84b5097a 0x3d607a837c81cb 0xc561a4834d0ab5) (w 0x14e21c3c1130422 0xc241b943138626 0xc8c2d981ba8613 0x26425c81770226))) (q (q (w 0x12ac15484b3096a 0x4e418484810562 0x140209cc4b10aee 0x12d428482f1063e) (w 0xc540c9821107c6 0xd342a284b90226 0xc3412d41bb8692 0x6ec25e84990972)) (q (w 0x12042db84b3045a 0xe1c25c41398272 0xaa425984b50132 0x120409c82b10956) (w 0xc1419641398aee 0x4e414f837308de 0x6d422e41398aee 0x159a09cc139018e)))))) (q (q (q (q (q (w 0xb0c23841bb825a 0x12ea14fc43304b7 0x6cc22e41398272 0x4e609c80c70553) (w 0x12ea11ac23506f9 0x88c1ff41398272 0x2dc16082b48563 0x5460c6836302a2)) (q (w 0x5041b381910371 0x13041b843058272 0xc362ee83708613 0xa6407782c305b1) (w 0x4e406385d508ba 0x48425a4315860a 0xa6407782d904ba 0x31c2ea845d097a))) (q (q (w 0xc5418281ff0272 0xc1614e858881df 0x101c028809d02a1 0x175414c84770496) (w 0xdc2028c2e50622 0x14425a828901be 0xc44219825b097a 0x120418284b305ca)) (q (w 0x1754063845d01de 0xcac21240518272 0xd341258145097a 0x117418282990692) (w 0x14425c85d5018e 0xb3c23840df8272 0x105c035843308e6 0x37c25a80e50512)))) (q (q (q (w 0xc14259834d00a2 0x4e42ea80c708ba 0x44c108855880a3 0x1a60348192818f) (w 0x61402d40df88ea 0xd3c286405b81be 0x20400340df86a6 0xc2c07d813e8103)) (q (w 0x4e009822681cb 0x145204cc22d0131 0x27413d40ef831e 0xb602e802c813b) (w 0xebc01d839100d1 0x3ee18882fe80d3 0x1a209cc1dd0711 0xfec11440d781ae))) (q (q (w 0x49c135413f84e6 0xbda093c21f0b1a 0x86a0a2c23b047e 0x111c0ca415187f2) (w 0x14142de418f89e2 0x89e15981d08437 0x149a114c1730605 0xbe40c7425b8a32)) (q (w 0x874109818f8a2e 0xa2c1bf82b900ce 0xe403285c68427 0xcc2ba403988e6) (w 0x441fe40658176 0xd1412a83d0843b 0xc6212ac28b0422 0x89c1b1426b81b2))))) (q (q (q (q (w 0x3a60748574844f 0x2d416282738176 0x7b424d8039033e 0xef404c40398922) (w 0x67e13f85ac8133 0x8140bd816b01ad 0x35e28385330406 0xff41e6826b08b1)) (q (w 0x18405285ac84f7 0xdb2052c28b01b6 0x60c13d427f851a 0x60c008825e8307) (w 0x141c1b4859306b2 0x10e428284430a66 0x60e033828d06da 0x65212fc0db0a25))) (q (q (w 0x9ee02e8185830a 0xdaa0ddc2e50375 0xb9407d430380a2 0x9e14e802681f7) (w 0x2182c0510b29 0x1442e440018282 0xc661b2852e862b 0x9a12fc05104bd)) (q (w 0xe42394027862e 0x6ee18881ba8073 0x14142ab82070841 0x9541dd8107022a) (w 0x1841458211014e 0x1c60388080820f 0xad2040c0170869 0x44c2c2404f809e)))) (q (q (q (w 0x1a60bd8068822b 0x81e1ae82e90101 0xbd2094c129037d 0x1ac0cd425586ae) (w 0xff408481928647 0x45c0cd4109872a 0xbea08bc10900da 0x19405f40198032)) (q (w 0x2fe10e859280cb 0x150a10ec17b0af9 0xcb61e282fb8572 0xe0a159c2b306c5) (w 0x27a1a2c2b90676 0x63c1f6409f852e 0x3740bd800b0412 0x2e1bf82b900ce))) (q (q (w 0x103422580bf00b1 0x19c228844d0a66 0x2fe06e821c80b3 0x6820c7c42d0451) (w 0xdbc18241298252 0x11a423942098232 0x364196421d896e 0x141c28b82050406)) (q (w 0x12ba114c4430872 0xcb4101421d843a 0x110c21c85070a2e 0xa340fe80c306e2) (w 0x8740e081ff0976 0x8a41b640c3897a 0x30c14184bb06ca 0xc1c04f40c3897a))))))) (q (q (q (q (q (q (w 0x7060d58480813f 0x52c04c421d8186 0xe419983428297 0xf040a584b88073) (w 0x145c1d880390472 0x5dc22483ed07e2 0x8740a080c304ae 0x5ac0c14039897a)) (q (w 0x80c25d849f00a2 0x60e028849e8187 0x364061421d86da 0x8742218507040a) (w 0x6da061c4bb051a 0x8761558373063a 0x8a614b8565036d 0x5ac19680590075))) (q (q (w 0xfb4102820301b2 0x12dc14582130016 0x284114849f0966 0x284061821d03fe) (w 0x12f401c800b83fe 0x1662b884728073 0x3340fe40c38072 0xb6c01e82448427)) (q (w 0x30e061849e851b 0x12ba146c4790519 0x84c14642978302 0xaae08c85b0851b) (w 0x9140fe80cd05b5 0x12ec10e80cd807a 0x112c278843904fe 0x284167852d052e)))) (q (q (q (w 0x11cc028819103fe 0x81201cc0c30072 0x143c05340c384b6 0x144413f40a78402) (w 0x73c1c441fd840a 0x73e1618251056a 0x12f212dc2c30519 0x12ec0fe83470186)) (q (w 0x73c12d428d81b6 0x73e01c828d03fe 0x73c25d85d503f9 0xfb20e7c03901b6) (w 0xaec10280c30436 0x30a0fec48d0187 0x30e01c80db00c2 0x14e40bb80a709bd))) (q (q (w 0x6ac0fe80c3038e 0x73c01c806101b6 0x29c00584bc814f 0x120408384b88017) (w 0xc4c04cc0990966 0x73c01c82570356 0x8041068236814f 0x12440a4817301f6)) (q (w 0x1a2061c3c3042a 0x141c299820102d6 0x2940cf80970826 0x127c25980c30972) (w 0x12dc04c806101b6 0x29c10e8229045a 0x95c0ff80a10016 0x1362005c1cf0072))))) (q (q (q (q (w 0xa0c1b98313013e 0x284005827d0516 0xd4c1e0400b839e 0x1a608d84548073) (w 0x25e005856d0969 0x6da04cc1c10975 0x28425d8099012e 0xccc1c1409783fe)) (q (w 0x27e16982708133 0xad2052c53b0b19 0x165a053c24d0592 0x107c1b540c3866e) (w 0x13ea07dc423019e 0x41e195805101be 0x2020a4c1810a45 0x20612583630312))) (q (q (w 0x70628285170875 0x8d2092c1890249 0x71e1a580df06ae 0xce40af823d05ed) (w 0x1441b284a8839f 0x80614b819283fb 0x5e2032c0b500c9 0x26c13c417980a2)) (q (w 0x153c0af409b84a6 0x66608681710332 0x100a09fc095027d 0x169210ac0d3068a) (w 0xd4c27d421b85ca 0x140a10ec3330326 0x15c0c2422984f6 0x144086821c830b)))) (q (q (q (w 0x155c08780c2843b 0x6c1c140c38a2e 0x10e428b833305f2 0x6e1b5843f0762) (w 0x68211ac3370835 0x74c1c4407f80fe 0x426084821483a7 0x148c08c832f07cd)) (q (w 0x8f61bb853c846f 0x10e42998557046d 0xa0418a42378886 0xf841b5425b8576) (w 0x14cc28b810884e3 0x110c21c806d00ba 0x13ea084c36d082e 0x13cc10e42798656))) (q (q (w 0xfcc102421d8606 0x5e602a81788517 0x47a0cbc063032d 0xe0c0c981970216) (w 0xc940c284010afe 0x65e1498274823f 0x101200ac0150119 0x51a016c02d00da)) (q (w 0x7c1f183a102e2 0xd8a00fc10d0a6a 0x8ac04d408d85ca 0x1fe099807e8137) (w 0x2960528077024d 0x1672084c0510211 0x13dc2cc410d8636 0x542093c3770a7a)))))) (q (q (q (q (q (w 0xaf41fa80110576 0x145c17782f10706 0x13ec21c834f0aae 0x8ec1fb401186d6) (w 0x145c1778185023e 0x42c1a785330aae 0x13ec22184390236 0x2c0288303020e)) (q (w 0x5fc01f411f8656 0x31e12380c6828f 0x5461958113038d 0xfac18082b70bad) (w 0xc2a0bfc35f0446 0xa7404d41c78456 0xa3619782aa8137 0x42104c32f0411))) (q (q (w 0xb0c2a340118656 0xb6402282d48527 0x65e1158196808b 0xfa052c2a10149) (w 0xb6402282b50196 0x9d2065c24d0582 0x3c416e4275852a 0x2c22e40f18486)) (q (w 0xa761f08444852b 0x20206ac0d505bd 0x92c0cb4081840e 0x7e02f801e832f) (w 0x81e12682c109dd 0x53205ac0b504e5 0x10ac0e7800d0082 0xf6c28485c502be)))) (q (q (q (w 0x44c08a83e30742 0x4560f78396801b 0xd0a0a6c1d9072d 0x3d20e7c43f0762) (w 0x3c1ca40f5868e 0x6140b280f704d6 0x80c10285850a36 0xfa42838533038a)) (q (w 0x7160c084370886 0x9ac01d817b0ac1 0x9c201dc05100d2 0x9ec08b406982ee) (w 0x14142ab80c4822f 0x5ee1ce84fc818b 0x4320ecc3370705 0x4f4003410d8262))) (q (q (w 0xa94165852a8263 0xba409e81c684d7 0x2d616480b4838f 0x7d2076c0ed0bb1) (w 0x45c10a41f582b6 0x110c21c85330a2e 0x81e1508206822f 0x138210ac15b067d)) (q (w 0xd4c0e4407180e2 0x2020b2c1650386 0xb1c2c340818522 0x72616082688387) (w 0x5920e3c317038d 0x80c06e83cd0726 0x15c031825f040a 0x10dc1f48181082e))))) (q (q (q (q (w 0x110c28383990a66 0xefa02bc05106da 0x5d41e640dd8522 0x15413e836882cb) (w 0x5d6028826d04ce 0xaf402d82f90805 0x96612c835a80b7 0x9da133c53b0341)) (q (w 0x13e1268291009e 0x92e125829104d1 0x10e427d855707a9 0xbda139c36b0656) (w 0x45c13f42778232 0x114c257427b80a2 0x7a60f4849084ff 0xa4616182150709))) (q (q (w 0xefc298823105a9 0x123c24042318596 0xaf604b84568557 0xd02096c12d0921) (w 0x3ec0c742c982b6 0x4dc187859c81f7 0x4d609a8490826f 0x63e18f83330602)) (q (w 0x526146850b0291 0xb3e24881dd072d 0x13b208ac1150921 0xb4e1b684430a0e) (w 0x320f7c1ef0921 0x624249400d865e 0x14cc28b805a85ab 0x1a02dc4430872)))) (q (q (q (w 0x58424842238446 0x7600e816e82c3 0x12420b7c1e10921 0x76c24841e183da) (w 0x79e0f3849083b7 0x1242099c1330921 0x754248412b8256 0x7760ee849083ab)) (q (w 0x12420f6c33d0921 0x56c0ab416382c6 0x5560ad815482af 0x12420adc17d0921) (w 0x54c248417d83e6 0xd601a849082a7 0x1242019c0330921 0x16d424841f38b8e))) (q (q (w 0xc1e24d849085bf 0x124218bc53f0921 0x4a424841bb8376 0x49609284908253) (w 0x1242032c0650921 0x48c24841398272 0xbf617e84908247 0x12420a3c1470921)) (q (w 0x158c248407f80fe 0xc760f785408637 0x12c2196c1ad08b9 0xcb60d3832d0016) (w 0x32a099c133049d 0xcb425a80cb8546 0x49409981a0849f 0x6861f5826d0267))))))))) (q (q (q (q (q (q (q (q (w 0x12c4136c2950969 0x118c00584d6865b 0xae420482f48673 0x118210bc335042e) (w 0x103c299850904aa 0x95608c83370826 0xd641aa851f08c1 0x19c08c825507a6)) (q (w 0xb7a12ac3370422 0xe3203bc18b00ee 0xdb207cc0f9080a 0x26c0034117822e) (w 0x54c113409b838e 0x89e11d83b882a7 0x23211dc2730706 0xe640b242f5849a))) (q (q (w 0x1614088810502d2 0x4460c482e6820b 0x15720b2c23f0771 0x5a621c85170772) (w 0x9c20b2c16506f9 0x17c239427180a2 0xcf6166847285cf 0x35219fc281022d)) (q (w 0x154423940d58482 0x26c11080268683 0x26e0f48396804f 0x11ca0f3c1e708e5) (w 0x39c239407d80fa 0x7a62b9847281cf 0x1212088c111000d 0x8861b381a7057a)))) (q (q (q (w 0x582044c08908e5 0x1332095c1470256 0x7f425184cf067e 0xaf619c84ca82c3) (w 0xb86170832705e1 0xe02080c13d0201 0x92a09ec2b9066a 0x65402a805f067a)) (q (w 0xcd61bb8278864f 0x284142804f07dd 0x11ca142c3ef0582 0x67400a42c5858a) (w 0x5607e8087009a 0x722026c0c108e5 0x20e041824d054a 0x30613482490265))) (q (q (w 0x30e0b680c30a99 0x8ea006c1770019 0xc9405c800b0656 0x1441b684390a2e) (w 0x10e428b80388267 0xb9a01cc05106da 0xe601c84170266 0xe601c828f023d)) (q (w 0xdaa08fc2070509 0x11ca099c051046e 0x76c239419d83ae 0x95c03880148393) (w 0x21c032401581fa 0x7fc0db4065860e 0x117404b81410322 0x36c18b847280e3))))) (q (q (q (q (w 0x5ac1cc803a81fb 0x155c0c2839b0ac2 0x110c21c85070a66 0xe1418f80510606) (w 0x9fa01dc0fd058e 0x14cc18b84730636 0x1174028836d0886 0x8c423d40fd80e2)) (q (w 0x3f413e8287050a 0x117403883850076 0x116c273403b858e 0x116c27140718072) (w 0x9f4143828500e2 0xea038c285040e 0x3f600584b50142 0x97c00584b500e2))) (q (q (w 0x36c028856102e6 0x16140858056836f 0x1441b684430a66 0x2c25a80fd00e2) (w 0x13240ed806480af 0x2c25a82cd00ae 0xe407e81b708e6 0xc1c04380b48073)) (q (w 0x2c25a805783b6 0x2bc1e3841880cb 0x8fc07b81cb057e 0x157427e8063071a) (w 0xe6428d81050b0a 0x19426283770302 0x141c2998517030a 0x10dc221843907d2)))) (q (q (q (w 0xe4274807106da 0x2c25a805101fa 0x9c201cc1b708e6 0x47c01cc03902e6) (w 0x160a032c00b096a 0x1c615b82cd05ce 0x29c0ba80b30445 0x9341be8353010f)) (q (w 0xee42bf8086814f 0x93417c80a70662 0x10e428b80390172 0x194038805106da) (w 0x15fa038c00b096a 0x21e17c835302ca 0x18c1c681730035 0xc2404384170326))) (q (q (w 0xe4175807101e6 0x14cc0c284390a2e 0x194028836d0886 0x6e0db84730016) (w 0x28c1a8809f09cd 0x60428d81c5064e 0xecc20e80570992 0x11cc07e816b01b2)) (q (w 0x97c2768203040a 0x2fc00d800b096a 0x14cc2838437082a 0x194028836d0886) (w 0xe600584d08037 0x6c04b81410af5 0x15e07484728037 0x1512031c01b08b9)))))) (q (q (q (q (q (w 0x912031c063055e 0x93c25d40438086 0x1c60d5822080cb 0x4da043c2ad01d9) (w 0xa3c2d3409785ca 0x28e1b08266813f 0x4a2053c1ab0295 0x93c0df40af849e)) (q (w 0x2c60588472816b 0x11ca059c0b308e5 0x1cc239407b80f6 0x1d603a847280e7) (w 0x11ca05fc1e308e5 0x7c423940d983d6 0x3b60ef847281d3 0x11ca042c08508e5))) (q (q (w 0xd4239407980f2 0xce0198472806b 0x11ca070c0e108e5 0x78423940f382fa) (w 0x2ee05d847281ef 0x2da05ec0bd08e5 0x2e404740b78172 0x2e605c81f4811f)) (q (w 0xb6402280e1007d 0x90c0198046808b 0x4fc2024025804a 0x105428482f105da) (w 0x44c02883dd07c6 0x70a017c283005e 0xcf41374047841a 0xb042aa40e180fa)))) (q (q (q (w 0x44c208842a81fb 0x47e01980bc820b 0x118a07fc2e901fd 0x16fa094c3ef0512) (w 0x108c1cd41378232 0x11442268533027f 0x4fe27f813e82cb 0x302009c0130099)) (q (w 0x30604480f7067a 0x1a0b5c0ed0711 0x132086c253021a 0x3f203cc03500f2) (w 0x6c24f41758546 0xe2410a81ee82fb 0x12d40458497070a 0x6240c580070016))) (q (q (w 0xa8c00b418582fa 0x12d40c5800706c2 0x64e0be81890016 0x12bc1bb85490975) (w 0x9f424b84bd0326 0x1c0458361002e 0x2c25a81890316 0xe40c2817d030e)) (q (w 0xe614c809c802f 0xcf40d082a10025 0x2009c0890182 0x5640954001858a) (w 0x3cc0f4408b8006 0xb6407180b6813b 0x15040ee824d056a 0x4ae16582a504d6))))) (q (q (q (q (w 0x5a203ec07d02e9 0xdb40bd833b0652 0x16c181416980a2 0x12e40a8848080b7) (w 0x616032849e82eb 0x44c083417582ea 0xa240e783708327 0x12e4259832b02ee)) (q (w 0x6ae0a8849e8343 0x90416b41b78972 0xcc2bc82390b76 0x1ec07b82c5009a) (w 0xcac0d082ad036e 0x12c41bc80e702ee 0x4720d0c1750972 0xb8c016838f0796))) (q (q (w 0xbdc1778431001e 0xb61448211092a 0xae41ba85330451 0xdac27c84fb0886) (w 0x41e083810b0236 0x1202085c5250099 0x60c139411b8342 0xa9407080c1041a)) (q (w 0x5d425c811b096a 0x30406184808183 0xe22060c4b90962 0xb1402640c381e6) (w 0x7ec02a803f0066 0x14cc257819b0392 0x16c408284290302 0x137a08dc1130422)))) (q (q (q (w 0xabc16c411d813a 0xc7c162838b09d6 0x19424f811d0236 0xb1416c411b81ce) (w 0x3cc27582af023b 0x46e25c80e70236 0x39c08d82ad0239 0x1f406184ea8237)) (q (w 0x30408d84b5067a 0x1f404e848c80fb 0x3b425e407d8182 0x161402a84af009a) (w 0x30e08785330336 0x137c006816b095d 0xa40618429051a 0xcbc09f83d902be))) (q (q (w 0x39c162816d021e 0xa60748388801b 0x127c0d6805909d5 0x30e07382d880b3) (w 0x16400682ad058a 0x604082400d8972 0x14041a0831f095e 0xa94070820d097a)) (q (w 0x12e403e800d096a 0x3625880c100b2 0x1f400682910919 0x27425e400d8182) (w 0x3ec25c40598182 0x16400680c109aa 0x102c10484b880fb 0xa425180e70586))))))) (q (q (q (q (q (q (w 0x1f425c80fb0586 0x11fa03ec059001a 0x123416180290266 0x304006805900fa) (w 0x544236400d8972 0x12e405a849f0036 0xa40be40598962 0x12c402c82c308ba)) (q (w 0xb62006c481001a 0xcac27c40598866 0x276161805880fb 0x139426e806b018d) (w 0x84c16c40c1893e 0x31e26f82c30272 0x67c06383130371 0xf9428e806b096e))) (q (q (w 0x12e424f81130646 0xea401040c7801a 0x59c09d8219079e 0x57401581e50856) (w 0x5b42e28143065e 0x67c1ed800b018e 0xf8c1d08509096e 0xc8c1f2851d00d6)) (q (w 0x3424f84b90226 0xab4060402b8962 0x12e4015827d055e 0x44c191402b801a) (w 0x12d4063c5690183 0x12a425f829c81c3 0x6ac01581fd01c2 0x12c425a84b9001a)))) (q (q (q (w 0x98415b80588057 0xa6410882f306aa 0x44c1f2851d00d6 0x16606083e30a12) (w 0xa6402c809d09bd 0xdcc25d4059893e 0xfc16e80390466 0x16404382990866)) (q (w 0x31a01cc00d0972 0x12b202cc4b500a2 0x6dc01c8059013a 0x12d4006802b0532) (w 0x3d427c402b8972 0x19415d81770656 0x12e425a84b1001a 0x194015400d8056))) (q (q (w 0x3ec08a84bc8073 0x12c400680390972 0x12c425a82950056 0x12e40a88184801b) (w 0xac0c180688057 0xae00680830962 0x12bc0c080470209 0x140418f82a50636)) (q (w 0x127c25e8501042a 0x20c25c800d0056 0x5f422e400d801a 0x12c400680b50057) (w 0xae4016400d8902 0x8442828557018a 0xe616180c2805b 0x41a023c1b50975))))) (q (q (q (q (w 0x90c01140598656 0x7ec0a3803f0066 0xb4252802381ce 0x16425484a10502) (w 0xdac21c851709fa 0x6a419585d50282 0xb415d807c805b 0x12d402384bd0baa)) (q (w 0xb625a800b08ba 0xb640c182b700f9 0x60a01fc0e70352 0x1134067836b0352) (w 0xa6401f82bb0706 0x6d425d84b50656 0x3425884bd005a 0x32016c32d0972))) (q (q (w 0x6a424f403f808e 0x12e4043c13300b3 0xa54016803f001a 0x1172016c4b1096a) (w 0xb6a023c00b008e 0x39c161804d0086 0x67c217805501e6 0x35c01c40b58966)) (q (w 0x141425b80b5055a 0x11741b584430872 0x117402c85d50016 0x12d401680470016) (w 0xa7c25c800d0962 0x12c425a800b08ba 0xb60168291005a 0xe607b8089015d)))) (q (q (q (w 0x6c24f80710975 0x340a0803f08ba 0x6a4006403f8962 0xadc0bc826e808f) (w 0x9e403e820d06a6 0xa9401f84b904e6 0x127c0c184bd005a 0x8d2023c45d008e)) (q (w 0x7640698557044e 0xe424f40598a2e 0x5c00d80a1005a 0x11a01cc4b1008e) (w 0xdaa038c4b102fa 0x12e402c84390baa 0xe403880890496 0xfc0168257067a))) (q (q (w 0x16441a3828a8073 0x65c2ea405981b6 0x164142828f0022 0x11c25c802d0072) (w 0x4625e84b1007e 0x3cc0748133093d 0xec24f40398a82 0x12da01dc31d0256)) (q (w 0x11740be83190102 0xe401d8173010e 0xb401f80110596 0x3625c800d0962) (w 0x3422e81b30975 0xb626384808023 0xa6c017c02f096d 0x11f415c81050432)))))) (q (q (q (q (q (w 0x44c25782970b0a 0x19c24081f70656 0x12d425d849f005a 0x19425c800d0022) (w 0xa8c16c4011897a 0x34016c0eb067a 0x3ac15282d88073 0xe40de833d001a)) (q (w 0x3407581e70026 0xeac0cc40138022 0x864243838f003a 0x9dc1d0806704aa) (w 0xcdc09b814505c2 0x46429183e30a12 0x12241db84d6803b 0x148c1f183a1003a))) (q (q (w 0x12ba00ec4b90232 0x840a4803983ee 0x2401883ad074e 0x4f41ec815f0082) (w 0x5941e4813f01be 0x12040b883370232 0x3425c84bd096a 0x72004c49f0026)) (q (w 0x12e419b811907ce 0xa6c26d802e803b 0x14242268217003a 0xcdc2c983e309fe) (w 0x4c25e84b90232 0x120425a849f0012 0x3401680650976 0xaa400640098976)))) (q (q (q (w 0x25405680488027 0x12bc06e820f096e 0xa9c0fb82b70966 0x794106835706aa) (w 0xf5c178814f073e 0xf741f185090656 0x17c25c81130336 0x340d3849f0026)) (q (w 0x12f400880090902 0x2ac02240098976 0x3ac2b78033009a 0x127a008c2c503ce) (w 0x3425c81a50326 0x120425e845d0012 0x760d2849e8027 0x164413e80f10509))) (q (q (w 0x12e40fb856f0472 0x12f40048013001a 0x340d884ba8013 0x2dc15a40138012) (w 0xb0412680fd0096 0x12bc0c183348043 0x4c00484b90346 0x2625e800d03ee)) (q (w 0x24009c20b072d 0x7c26e4009801a 0x132006c48b093e 0xe2200fc11f0122) (w 0x1172016c37905a2 0x127a00ec4b1003a 0x22017c4810346 0x7dc2504031840e))))) (q (q (q (q (w 0x2840a081bc8077 0xb7c0bf8006807f 0x2416a813500ee 0x8bc06a809e8083) (w 0x104106826500aa 0x15740b7818f056e 0x12bc11c823d09fa 0xed40fb84b30556)) (q (w 0x10e422083a50a2e 0x29414283710886 0xbc0a082e5007e 0x14da017c4bb0012) (w 0x2417284a3002e 0x93401b8110807f 0x2417283110b16 0xbc01f80a1037e))) (q (q (w 0xfe17a8008805f 0x1172017c02f0979 0xbe24f802f0106 0x22020c21f0011) (w 0xc040044045825e 0x12617f8008808f 0x22025c58b0011 0x14a4004404d8562)) (q (w 0x6600c800880ab 0x2202cc58d0011 0x24c004405f861e 0x19e172800880cb) (w 0x22038c21b0011 0x23400440778622 0x206051800880fb 0x22041c0970011)))) (q (q (q (w 0x52c0044087814e 0x23617e80088113 0x22048c1bb0011 0x7b40044093826a) (w 0x25e16f8008812b 0x2204fc12d0011 0x18c00440a385aa 0x9e013800880c7)) (q (w 0x127a004c10d0011 0x2ea017c02f049e 0x79c19e80b301d6 0xb24038407580ea) (w 0x11ac00d84d280e3 0x1d4098830a814b 0x6f411680770096 0x164033833d009e))) (q (q (w 0x1d602980b6809f 0xb042b582b503f2 0x1dc025824d0a6e 0x16c24040a780ce) (w 0x12ec02780a700b7 0x13e0c8802b0962 0x1c4053c21d0901 0x13e01784bb009e)) (q (w 0x18e2588063093d 0x40c2b481f70401 0x13c01584b100a2 0x12ec1bc802f0322) (w 0x362017c4bd0057 0x34402984a3016e 0x14dc21e8017039a 0xc84258404f8a82)))))))) (q (q (q (q (q (q (w 0x19c02784270052 0x25401882850596 0x34403a40298a02 0x36429b8031887a) (w 0xa400d84b103a6 0xbc165845d0a82 0x109c275401b80ce 0x134c00b803e8053)) (q (w 0x6c235849f0052 0x5403e40178056 0x10402c824d0b1e 0xa606c802c802b) (w 0x93403e856b0061 0xa400680770096 0x644052809b002a 0x6c275846b002e))) (q (q (w 0x32c015825700ce 0x5603380c8801b 0x3bc0c6804d000d 0x3fc00a4017849a) (w 0x39a00ac0670616 0x48400b80e30042 0x360068067054a 0x17c11580e500c9)) (q (w 0xc0ac401780ce 0x11c2a5822502c6 0x24c18f800d00ce 0x2c40aa81d08007) (w 0x5a00dc0a30102 0x67400d40178592 0x6e033836300f6 0x17c11582510029)))) (q (q (q (w 0x56c012856e802b 0x97420581088043 0x127c14b84b5004b 0x7fc25e81f70042) (w 0x9d2010c057001a 0x26033822b0012 0x12da014c00d0659 0x3425a8183067e)) (q (w 0xa40138023097a 0x3e41004023893e 0x17415c835b0a66 0x174421b844300da) (w 0x91c1408445082e 0x12d40a08239096e 0x12da015c297001a 0xac0b082d30502))) (q (q (w 0x8c0148027097a 0x60c01084b5093e 0xa140b44021801a 0x7a011c4c308ca) (w 0x15bc019808b058a 0x15c00681e703f2 0x49c252401f83ee 0xa625384ad0076)) (q (w 0x7dc0ff80250045 0x7c0148297097a 0x15c010800d0306 0x3419681af03ee) (w 0x8e1628078803f 0x34033807900a9 0x15c03b82c50392 0x9642ae4025813e))))) (q (q (q (q (w 0xbec07c84af0472 0x10e4007805d0a2e 0x16641828417086e 0x9414b84b30512) (w 0x127c25a81410306 0x45a007c4bd001a 0x3425a84b30512 0x7c24f800f097a)) (q (w 0x6f2007c1830042 0x29c25e40118022 0x6e424f800f0022 0xa24259400f801e) (w 0x83418f808c8023 0xaec03583a30a42 0x12ca00fc4ff089a 0xa2409184b70012))) (q (q (w 0x654131829704b6 0x3425a806b003e 0x117401384b2803f 0x96c13d8289096e) (w 0x3425a82bb062a 0x127c00784bd003e 0x7c02d84bc803f 0xcb2007c00f093e)) (q (w 0x6a4006800f0346 0xdc003401f801e 0x15ba010c0670106 0x62415982c5023e) (w 0x2fc07580670042 0xf7c0bd8038804b 0x9419980170baa 0x25a012c00d096a)))) (q (q (q (w 0x42a013c18b00e6 0x1c1bb8085006a 0xc00080270906 0x2fc0fb80eb001a) (w 0x10c15980bc8003 0x62416280eb05b6 0x145c05f80670002 0x12d409483710872)) (q (w 0x8f401c4001801a 0xdc421c85170002 0x3425a80250252 0x1404781248003) (w 0xe00680830042 0x157c22f80610381 0x4a41b884390a2e 0xaec0b781f70006))) (q (q (w 0xdb2001c00d096a 0xdc2002c5d507be 0x33c00280170252 0xaec0018099089a) (w 0x6fc00684b50002 0x8a000c01f001e 0x3dc04b80a901ce 0x1a400e400380f6)) (q (w 0x175405081910902 0x7c0008003002e 0x61c00d4005801e 0x12cc1bd84fc8037) (w 0xc19984b5095e 0x14006800f0002 0x3c00080030036 0xaec23384b68007)))))) (q (q (q (q (w 0x17c024820d002a 0x3400f84b500ce 0x1600780930006 0x1fc0378153000d) (w 0x56049818703e6 0x8e425982890619 0x75400a401b8576 0x12d403380050036)) (q (w 0x3c0008003001a 0x5c00883708003 0x11340678445096e 0xc15d80010132) (w 0x12f4006801f096a 0xe0e380088003 0x5aa002c0130001 0x5cc14e40098586))) (q (q (w 0x12d400184b1096e 0x1362001c091001a 0x111421982c308e2 0x3e25a8599057a) (w 0xec425881730685 0x6418f800f087e 0x340c180670006 0x14d2001c0770122)) (q (w 0x127c03584810ad2 0x3e00684b50306 0x2600182cf0012 0x30a008c0950b3d) (w 0xb0c258826d055a 0x140018011001e 0xb6a001c001001a 0xb0c258826d01ce)))) (q (q (w 0x2e41cb400f801a 0x440018245001e 0x40028009007a 0x19c0c481008007) (w 0xb0c0664005808a 0x1401b80070106 0x19c048814d02ae 0x1600080030526)) (q (w 0x27413e83090901 0x14258800b08ba 0x40018293096a 0x222000c4bb001a) (w 0x400680630362 0x800d010e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2374571 : (runProg 5 (evenMask 217) (s2374571,get4 s2374571 0) p2374571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h63 h64 h91 h92 h109 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u112 := (R (R (R Z4043 u27 27) u48 48) u91 91)
  have u127 := (R (R (R Z4049 u27 27) u63 63) u91 91)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2806 119)
  have u115 := (R (R u119 (R (R (R Z2855 u87 87) u103 103) u117 117) 119) u120 120)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2374571 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1627 u28 28) u30 30) u31 31),Z3663,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z481,Z2226,(R (R Z3982 u27 27) u91 91),Z481⟩,⟨Z859,(R Z2592 u122 122),Z859,Z859⟩,⟨(R u57 Z1242 57),(R (R Z3183 u30 30) u58 58),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z163 u3 3),Z1754,Z3776,(R Z163 u3 3)⟩,⟨Z546,(R u112 Z2260 112),Z4018,Z546⟩,⟨Z889,(R u56 Z2754 56),Z889,Z889⟩,⟨(R Z1339 u122 122),Z3335,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z2011,Z3863,(R u7 Z335 7)⟩,⟨Z704,(R u112 (R u109 Z2356 109) 112),Z4053,Z704⟩,⟨Z970,(R (R (R Z2803 u102 102) u117 117) u120 120),Z970,Z970⟩,⟨Z1447,Z3439,Z1447,Z1447⟩⟩,⟨⟨Z453,(R Z2142 u58 58),Z3945,Z453⟩,⟨(R u112 Z788 112),(R u57 Z2493 57),Z4137,(R u112 Z788 112)⟩,⟨Z1123,(R u121 Z2944 121),Z1123,Z1123⟩,⟨Z1537,Z3566,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3670,(R u1 Z36 1)⟩,⟨Z485,Z2237,Z3990,Z485⟩,⟨Z869,(R u119 (R u115 Z2627 115) 119),Z869,Z869⟩,⟨(R u121 Z1270 121),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z247,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3783,Z247⟩,⟨(R Z572 u28 28),Z2265,Z4026,(R Z572 u28 28)⟩,⟨Z901,Z2762,Z901,Z901⟩,⟨(R u92 Z1434 92),Z3357,(R u92 Z1434 92),(R u92 Z1434 92)⟩⟩,⟨⟨Z410,(R u57 Z2074 57),Z3874,Z410⟩,⟨(R u7 Z716 7),(R u109 Z2362 109),Z4063,(R u7 Z716 7)⟩,⟨(R u92 Z998 92),(R u57 Z2920 57),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R Z1471 u30 30) u31 31),Z3470,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩⟩,⟨⟨Z457,(R Z2166 u122 122),Z3954,Z457⟩,⟨(R u112 Z799 112),(R u121 (R u115 Z2529 115) 121),Z4156,(R u112 Z799 112)⟩,⟨Z1187,(R (R (R Z3073 u52 52) u58 58) u64 64),Z1187,Z1187⟩,⟨Z1541,Z3589,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1726,Z3713,(R u1 Z45 1)⟩,⟨Z490,(R u112 Z2250 112),(R (R Z4000 u27 27) u91 91),Z490⟩,⟨Z878,(R u115 Z2677 115),Z878,Z878⟩,⟨Z1288,Z3319,Z1288,Z1288⟩⟩,⟨⟨(R Z269 u5 5),Z1845,Z3830,(R Z269 u5 5)⟩,⟨Z631,Z2269,(R (R Z4035 u27 27) u91 91),Z631⟩,⟨Z906,(R u56 Z2767 56),Z906,Z906⟩,⟨(R u92 Z1438 92),Z3385,(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z427 65),(R u121 (R u109 Z2102 109) 121),Z3879,(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2374,Z4073,(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1046 u5 5),(R u57 Z2924 57),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1498 u125 125),Z3509,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z470,Z2193,Z3961,Z470⟩,⟨(R u112 Z804 112),(R (R Z2563 u52 52) u58 58),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u56 Z1195 56),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1545,Z3617,Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1732,Z3749,(R u65 Z71 65)⟩,⟨(R (R Z519 u3 3) u27 27),(R u112 Z2256 112),Z4009,(R (R Z519 u3 3) u27 27)⟩,⟨Z882,Z2687,Z882,Z882⟩,⟨(R (R Z1313 u30 30) u58 58),Z3327,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R u37 Z1907 37),Z3859,(R u7 Z305 7)⟩,⟨Z652,Z2346,(R (R Z4044 u27 27) u91 91),Z652⟩,⟨Z917,Z2772,Z917,Z917⟩,⟨(R u92 (R Z1442 u91 91) 92),Z3430,(R u92 (R Z1442 u91 91) 92),(R u92 (R Z1442 u91 91) 92)⟩⟩,⟨⟨Z444,Z2124,Z3941,Z444⟩,⟨Z764,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4106,Z764⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u57 Z2928 57),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1533,Z3530,Z1533,Z1533⟩⟩,⟨⟨Z477,(R Z2220 u123 123),Z3974,Z477⟩,⟨(R u1 Z821 1),(R Z2588 u122 122),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u56 Z1201 56),Z3158,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z3635,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3665,(R u65 Z22 65)⟩,⟨Z482,Z2227,Z3983,Z482⟩,⟨Z864,(R Z2593 u122 122),Z864,Z864⟩,⟨(R u57 Z1244 57),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z184,Z1758,Z3778,Z184⟩,⟨Z547,(R u112 Z2261 112),Z4019,Z547⟩,⟨Z891,(R u56 Z2755 56),Z891,Z891⟩,⟨(R u92 Z1431 92),Z3337,(R u92 Z1431 92),(R u92 Z1431 92)⟩⟩,⟨⟨(R u71 Z364 71),(R u112 Z2055 112),Z3864,(R u71 Z364 71)⟩,⟨Z705,(R u112 (R u109 Z2358 109) 112),Z4056,Z705⟩,⟨(R (R Z992 u28 28) u52 52),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1468 u30 30) u31 31),Z3445,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩⟩,⟨⟨Z454,(R Z2143 u58 58),Z3948,Z454⟩,⟨(R u112 Z791 112),(R u57 Z2497 57),Z4141,(R u112 Z791 112)⟩,⟨Z1127,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1127,Z1127⟩,⟨Z1538,Z3568,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u95 (R u92 Z1633 92) 95),Z3708,(R u1 Z38 1)⟩,⟨Z486,Z2238,Z3996,Z486⟩,⟨Z873,(R (R u115 Z2644 115) u123 123),Z873,Z873⟩,⟨(R u121 Z1271 121),(R (R Z3208 u125 125) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z261,(R u115 Z1799 115),Z3827,Z261⟩,⟨(R u92 Z588 92),(R u112 Z2266 112),Z4031,(R u92 Z588 92)⟩,⟨Z902,(R u56 Z2764 56),Z902,Z902⟩,⟨(R u92 Z1435 92),Z3372,(R u92 Z1435 92),(R u92 Z1435 92)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2093 121),Z3875,(R u65 Z418 65)⟩,⟨(R u71 Z733 71),(R u112 Z2367 112),Z4067,(R u71 Z733 71)⟩,⟨Z1025,(R u57 Z2921 57),Z1025,Z1025⟩,⟨(R Z1472 u30 30),Z3488,(R Z1472 u30 30),(R Z1472 u30 30)⟩⟩,⟨⟨Z459,(R Z2167 u122 122),Z3957,Z459⟩,⟨(R u112 Z800 112),Z2541,Z4165,(R u112 Z800 112)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1542,Z3613,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1727,Z3715,(R u65 Z68 65)⟩,⟨Z494,Z2251,Z4001,Z494⟩,⟨Z879,(R u115 Z2681 115),Z879,Z879⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3321,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z287,Z1850,Z3833,Z287⟩,⟨(R u109 Z632 109),(R u109 (R u101 Z2320 101) 109),(R (R Z4038 u27 27) u91 91),(R u109 Z632 109)⟩,⟨Z907,(R u56 Z2768 56),Z907,Z907⟩,⟨(R u92 Z1439 92),Z3390,(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z2106 121),Z3881,(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R (R (R Z2406 u39 39) u45 45) u48 48) u63 63),Z4076,(R u95 (R u71 Z748 71) 95)⟩,⟨Z1054,(R u57 Z2925 57),Z1054,Z1054⟩,⟨Z1530,Z3512,Z1530,Z1530⟩⟩,⟨⟨Z472,Z2194,(R (R Z3963 u27 27) u91 91),Z472⟩,⟨Z811,(R (R Z2565 u52 52) u58 58),Z811,Z811⟩,⟨(R u56 Z1197 56),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1546,Z3619,Z1546,Z1546⟩⟩⟩,⟨⟨⟨Z155,(R Z1734 u33 33),Z3756,Z155⟩,⟨Z523,Z2257,Z4011,Z523⟩,⟨Z884,Z2689,Z884,Z884⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3328,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1910 37),Z3860,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z701,Z2348,(R (R Z4047 u27 27) u91 91),Z701⟩,⟨(R (R (R Z943 u3 3) u27 27) u51 51),Z2773,(R (R (R Z943 u3 3) u27 27) u51 51),(R (R (R Z943 u3 3) u27 27) u51 51)⟩,⟨(R u92 (R Z1443 u91 91) 92),Z3433,(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩⟩,⟨⟨Z446,(R Z2138 u58 58),Z3942,Z446⟩,⟨Z770,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4108,Z770⟩,⟨Z1076,(R (R u57 Z2929 57) u58 58),Z1076,Z1076⟩,⟨Z1534,Z3531,Z1534,Z1534⟩⟩,⟨⟨Z478,(R (R Z2221 u111 111) u123 123),Z3977,Z478⟩,⟨(R u65 Z840 65),(R Z2589 u122 122),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z1202 56),(R (R Z3179 u58 58) u64 64),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3644,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3666,(R u65 Z31 65)⟩,⟨Z483,Z2231,Z3984,Z483⟩,⟨Z866,(R u119 (R u115 Z2621 115) 119),Z866,Z866⟩,⟨(R u57 Z1245 57),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z186,(R (R Z1760 u97 97) u102 102),Z3780,Z186⟩,⟨(R Z569 u28 28),(R u112 Z2262 112),Z4022,(R Z569 u28 28)⟩,⟨Z895,Z2758,Z895,Z895⟩,⟨(R u92 Z1432 92),Z3339,(R u92 Z1432 92),(R u92 Z1432 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3866,(R u71 Z369 71)⟩,⟨(R u7 Z707 7),(R u112 (R u109 Z2359 109) 112),Z4059,(R u7 Z707 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1469 u30 30) u31 31),Z3446,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩⟩,⟨⟨Z455,Z2158,Z3951,Z455⟩,⟨(R u112 Z794 112),(R u121 (R u115 Z2516 115) 121),Z4144,(R u112 Z794 112)⟩,⟨(R u7 Z1132 7),(R u57 Z3002 57),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1539,Z3569,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z3710,(R u1 Z39 1)⟩,⟨Z487,Z2239,Z3997,Z487⟩,⟨Z875,(R u115 Z2675 115),Z875,Z875⟩,⟨(R u121 Z1279 121),Z3317,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z264,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3828,Z264⟩,⟨Z605,(R u112 Z2267 112),Z4032,Z605⟩,⟨Z903,(R u56 Z2765 56),Z903,Z903⟩,⟨(R u92 Z1436 92),Z3375,(R u92 Z1436 92),(R u92 Z1436 92)⟩⟩,⟨⟨(R u65 Z421 65),(R u121 (R u109 Z2096 109) 121),Z3876,(R u65 Z421 65)⟩,⟨(R u95 (R u71 Z739 71) 95),(R u112 Z2368 112),Z4070,(R u95 (R u71 Z739 71) 95)⟩,⟨Z1028,(R u57 Z2922 57),Z1028,Z1028⟩,⟨(R u95 Z1474 95),Z3495,(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩,⟨⟨Z460,(R Z2168 u122 122),Z3958,Z460⟩,⟨(R u112 Z802 112),Z2560,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1193,(R (R (R Z3075 u28 28) u58 58) u64 64),Z1193,Z1193⟩,⟨Z1543,Z3615,Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1728,Z3716,(R u65 Z69 65)⟩,⟨Z497,(R u112 Z2254 112),Z4002,Z497⟩,⟨Z880,(R u115 Z2682 115),Z880,Z880⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3322,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z290,Z1868,Z3854,Z290⟩,⟨(R u109 Z635 109),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z4041 u27 27) u91 91),(R u109 Z635 109)⟩,⟨Z908,Z2770,Z908,Z908⟩,⟨(R u92 Z1440 92),Z3401,(R u92 Z1440 92),(R u92 Z1440 92)⟩⟩,⟨⟨Z440,(R u121 (R u109 Z2109 109) 121),Z3939,Z440⟩,⟨Z758,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4077,Z758⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u57 Z2926 57),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1531,Z3515,Z1531,Z1531⟩⟩,⟨⟨Z473,(R (R Z2217 u111 111) u123 123),Z3964,Z473⟩,⟨(R u1 Z814 1),(R Z2566 u58 58),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1199,(R u57 Z3110 57),Z1199,Z1199⟩,⟨Z1547,Z3620,Z1547,Z1547⟩⟩⟩,⟨⟨⟨Z158,(R Z1735 u33 33),Z3757,Z158⟩,⟨Z526,Z2258,Z4014,Z526⟩,⟨Z885,Z2693,Z885,Z885⟩,⟨Z1322,Z3331,Z1322,Z1322⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1912 37),Z3861,(R u71 Z320 71)⟩,⟨Z702,Z2349,(R (R Z4048 u27 27) u91 91),Z702⟩,⟨(R u115 Z947 115),Z2797,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z3434,(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩⟩,⟨⟨Z450,(R Z2140 u58 58),(R (R Z3943 u27 27) u91 91),Z450⟩,⟨Z775,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4111,Z775⟩,⟨(R Z1098 u30 30),(R u121 Z2942 121),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1535,Z3563,Z1535,Z1535⟩⟩,⟨⟨Z479,Z2223,Z3980,Z479⟩,⟨(R u65 Z845 65),Z2590,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1219,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1219,Z1219⟩,⟨(R u95 (R (R Z1600 u87 87) u91 91) 95),Z3658,(R u95 (R (R Z1600 u87 87) u91 91) 95),(R u95 (R (R Z1600 u87 87) u91 91) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3668,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z484,Z2233,Z3987,Z484⟩,⟨Z868,(R u119 (R u115 Z2626 115) 119),Z868,Z868⟩,⟨(R u121 Z1268 121),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z187,(R (R Z1761 u97 97) u102 102),Z3782,Z187⟩,⟨(R Z570 u28 28),Z2263,Z4025,(R Z570 u28 28)⟩,⟨Z899,Z2760,Z899,Z899⟩,⟨(R u92 Z1433 92),Z3353,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨Z386,(R u57 Z2067 57),Z3868,Z386⟩,⟨(R u7 Z710 7),(R u109 Z2361 109),Z4062,(R u7 Z710 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R u57 Z2919 57),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1470 u30 30) u31 31),Z3449,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩⟩,⟨⟨Z456,(R Z2164 u122 122),Z3952,Z456⟩,⟨(R u112 Z797 112),(R u121 Z2523 121),Z4145,(R u112 Z797 112)⟩,⟨(R u7 Z1141 7),Z3052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1540,Z3570,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1724,Z3712,(R u1 Z43 1)⟩,⟨Z488,Z2243,Z3999,Z488⟩,⟨Z877,(R u115 Z2676 115),Z877,Z877⟩,⟨(R u121 Z1280 121),Z3318,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z267,(R Z1844 u52 52),Z3829,Z267⟩,⟨(R (R Z621 u5 5) u45 45),(R u112 Z2268 112),(R (R Z4034 u27 27) u91 91),(R (R Z621 u5 5) u45 45)⟩,⟨Z905,(R u56 Z2766 56),Z905,Z905⟩,⟨(R u92 Z1437 92),Z3384,(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2100 121),Z3877,(R u65 Z424 65)⟩,⟨(R u71 Z742 71),(R u112 Z2371 112),Z4071,(R u71 Z742 71)⟩,⟨Z1032,(R u57 Z2923 57),Z1032,Z1032⟩,⟨(R u95 Z1476 95),Z3505,(R u95 Z1476 95),(R u95 Z1476 95)⟩⟩,⟨⟨Z469,(R Z2169 u122 122),Z3960,Z469⟩,⟨(R u112 Z803 112),(R (R Z2562 u52 52) u58 58),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1194,(R (R (R Z3076 u28 28) u52 52) u58 58),Z1194,Z1194⟩,⟨Z1544,Z3616,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1729,Z3746,(R u65 Z70 65)⟩,⟨Z500,(R u112 Z2255 112),Z4005,Z500⟩,⟨Z881,(R u115 Z2683 115),Z881,Z881⟩,⟨(R (R Z1312 u28 28) u58 58),Z3324,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3858,(R u7 Z304 7)⟩,⟨(R Z646 u69 69),Z2329,(R (R Z4042 u27 27) u91 91),(R Z646 u69 69)⟩,⟨Z910,Z2771,Z910,Z910⟩,⟨(R u92 (R Z1441 u91 91) 92),Z3408,(R u92 (R Z1441 u91 91) 92),(R u92 (R Z1441 u91 91) 92)⟩⟩,⟨⟨Z443,Z2117,Z3940,Z443⟩,⟨Z761,(R u112 (R Z2483 u111 111) 112),Z4105,Z761⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R u57 Z2927 57),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1532,Z3524,Z1532,Z1532⟩⟩,⟨⟨Z476,(R (R Z2219 u111 111) u123 123),Z3968,Z476⟩,⟨(R u1 Z817 1),(R (R Z2567 u52 52) u58 58),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 Z1200 56),(R u57 Z3112 57),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z3632,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩⟩,⟨⟨⟨Z161,Z1752,Z3763,Z161⟩,⟨(R (R Z540 u67 67) u91 91),Z2259,(R (R Z4017 u27 27) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z887,Z2753,Z887,Z887⟩,⟨(R u92 Z1328 92),Z3333,(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R u37 Z1913 37),Z3862,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨Z703,(R (R Z2351 u45 45) u48 48),Z4050,Z703⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R u92 (R Z1445 u91 91) 92),Z3437,(R u92 (R Z1445 u91 91) 92),(R u92 (R Z1445 u91 91) 92)⟩⟩,⟨⟨Z452,(R Z2141 u58 58),Z3944,Z452⟩,⟨(R Z782 u48 48),(R (R u112 Z2487 112) u128 128),Z4112,(R Z782 u48 48)⟩,⟨(R Z1102 u30 30),(R u121 Z2943 121),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1536,Z3564,Z1536,Z1536⟩⟩,⟨⟨Z480,Z2225,Z3981,Z480⟩,⟨(R u65 Z851 65),(R Z2591 u122 122),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1220,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1220,Z1220⟩,⟨Z1606,Z3661,Z1606,Z1606⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2374571 ok2374571)
