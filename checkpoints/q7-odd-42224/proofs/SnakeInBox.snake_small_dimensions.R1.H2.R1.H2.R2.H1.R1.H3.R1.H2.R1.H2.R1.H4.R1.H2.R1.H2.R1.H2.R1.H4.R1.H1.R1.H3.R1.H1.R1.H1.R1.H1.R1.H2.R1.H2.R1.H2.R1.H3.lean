import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2196008 : Store4 := (node (node (node (node (node (lf 57349) (lf 531454995955236886) (lf 57731139051561) (lf 139650862661696)) (node (lf 1433759) (lf 12953559201) (lf 16779018428) (lf 1433759)) (node (lf 103914654638235) (lf 6107603027) (lf 12886007872) (lf 103914654638235)) (node (lf 127005875314855) (lf 123709890977949) (lf 123156577386536) (lf 127005875314855))) (node (node (lf 1089541) (lf 1531963) (lf 1958065) (lf 13422420040)) (node (lf 7748434236364146507923) (lf 55531042086981) (lf 3219847) (lf 7748434236364146507923)) (node (lf 14966579351) (lf 990910679573217476) (lf 15436144742) (lf 14966579351)) (node (lf 26941055131685) (lf 140202833862871) (lf 819244) (lf 26941055131685))) (node (node (lf 1237127) (lf 12953559227) (lf 2023603) (lf 15435874383)) (node (lf 1237015) (lf 40136939708425) (lf 3195163) (lf 1237015)) (node (lf 123705863938193) (lf 9076798001593970114710) (lf 123155503644696) (lf 123705863938193)) (node (lf 1450033) (lf 1859683) (lf 17047126142) (lf 1450033))) (node (node (lf 110512261177481) (lf 106115691405495) (lf 7986667575) (lf 15435874404)) (node (lf 13745371906056) (lf 663631) (lf 3285391) (lf 13745371906056)) (node (lf 55528357404707) (lf 6107586587) (lf 123155772080156) (lf 55528357404707)) (node (lf 3959840787) (lf 4353927054535982366758) (lf 116560715481146) (lf 3959840787)))) (node (node (node (lf 286739) (lf 9076653868811560468630) (lf 128108608430249) (lf 1597519)) (node (lf 1187857) (lf 680003) (lf 1148555360443678942) (lf 1187857)) (node (lf 2214846487) (lf 14295916691) (lf 13422362631) (lf 2214846487)) (node (lf 468400752277372964) (lf 15101304989) (lf 1474604) (lf 468400752277372964))) (node (node (lf 4630585349) (lf 4501284810151336230938) (lf 974947) (lf 123158724870216)) (node (lf 46731190509587) (lf 117111478853765) (lf 3350935) (lf 46731190509587)) (node (lf 35736342749213) (lf 990910679573102740) (lf 10200907800) (lf 35736342749213)) (node (lf 1433647) (lf 9371954918371161129118) (lf 12483723322) (lf 1433647))) (node (node (lf 13745036271621) (lf 12953559197) (lf 1859795) (lf 117661971955796)) (node (lf 47830836387863) (lf 8560226109437932765320) (lf 3350935) (lf 47830836387863)) (node (lf 123708011454609) (lf 123709622509769) (lf 92369446043676) (lf 123708011454609)) (node (lf 26941055115281) (lf 7181492323) (lf 12214460470) (lf 26941055115281))) (node (node (lf 9887797121270329483268) (lf 140200686117023) (lf 16577781975) (lf 9887797121270329483268)) (node (lf 1269787) (lf 1712335) (lf 10200743943) (lf 1269787)) (node (lf 55528357404677) (lf 16846135515) (lf 11274649640) (lf 55528357404677)) (node (lf 12148170899) (lf 9076843046387410583718) (lf 126456320278586) (lf 12148170899)))) (node (node (node (lf 1335429) (lf 12953510057) (lf 1957999) (lf 15033172035)) (node (lf 5435957257) (lf 1728707) (lf 1148553160883421374) (lf 5435957257)) (node (lf 6375858207) (lf 1744981) (lf 1695879) (lf 6375858207)) (node (lf 11879653543) (lf 53332690034775) (lf 548908) (lf 11879653543))) (node (node (lf 13221601413) (lf 9224227824150620029098) (lf 1007667) (lf 14227767375)) (node (lf 46731190509573) (lf 56630687899719) (lf 3244301) (lf 46731190509573)) (node (lf 35736342732817) (lf 531472590289027094) (lf 105563317338136) (lf 35736342732817)) (node (lf 4228243495) (lf 123709890961617) (lf 13423247432) (lf 4228243495))) (node (node (lf 40133852209157) (lf 35738356244535) (lf 2023543) (lf 139652204838996)) (node (lf 84023517438318590189256710) (lf 745551) (lf 3342663) (lf 84023517438318590189256710)) (node (lf 11476967587) (lf 123709622493337) (lf 102265050841116) (lf 11476967587)) (node (lf 12953460905) (lf 57181383442500) (lf 123157516910646) (lf 12953460905))) (node (node (lf 647199) (lf 140200551833775) (lf 8255266875) (lf 647199)) (node (lf 102815008792731) (lf 1712209) (lf 11275395112) (lf 102815008792731)) (node (lf 30239321546787) (lf 9224371956933029675162) (lf 105564391079976) (lf 30239321546787)) (node (lf 103915996995733) (lf 7047274597) (lf 109964048269376) (lf 103915996995733)))) (node (node (node (lf 1335443) (lf 12953395353) (lf 17114718383) (lf 15435874371)) (node (lf 7674638256168252833928) (lf 55530505183301) (lf 794689) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 46734747664404) (lf 15033491552) (lf 14966595743)) (node (lf 32438613270563) (lf 105785658223678075989245982) (lf 1695788) (lf 32438613270563))) (node (node (lf 73735) (lf 35738222026797) (lf 549504032302579762) (lf 15033172047)) (node (lf 99516339626117) (lf 7896134315035445444742) (lf 3260687) (lf 99516339626117)) (node (lf 123705863954589) (lf 8191327264458147414166) (lf 10201194520) (lf 123705863954589)) (node (lf 11745452199) (lf 1013431976714764448) (lf 14362771542) (lf 11745452199))) (node (node (lf 79791760533807327459983364) (lf 69823216705591) (lf 974903) (lf 139652339056726)) (node (lf 118209782145171) (lf 1794243) (lf 3342667) (lf 118209782145171)) (node (lf 15235113123) (lf 1008925627905540248) (lf 109961632350236) (lf 15235113123)) (node (lf 3959873587) (lf 1892455) (lf 105565599039546) (lf 3959873587))) (node (node (lf 1302673) (lf 1581121) (lf 2056379) (lf 1302673)) (node (lf 2213753419977885646860) (lf 15101206673) (lf 1474695) (lf 2213753419977885646860)) (node (lf 56628540153895) (lf 53332555767837) (lf 11274936360) (lf 56628540153895)) (node (lf 30239992635415) (lf 7047274537) (lf 117660629778496) (lf 30239992635415))))) (node (node (node (node (lf 155653) (lf 531458844581478422) (lf 7047028777) (lf 13422362691)) (node (lf 1695903) (lf 1597507) (lf 2089087) (lf 1695903)) (node (lf 103914386186389) (lf 5704933395) (lf 1597447) (lf 103914386186389)) (node (lf 6715398561535624495238) (lf 14832853205) (lf 11275108392) (lf 6715398561535624495238))) (node (node (lf 872488965) (lf 34638576050203) (lf 1908913) (lf 13893173320)) (node (lf 1220629) (lf 55531042021381) (lf 3227907) (lf 1220629)) (node (lf 14966841503) (lf 990910679573217428) (lf 17046757502) (lf 14966841503)) (node (lf 26941055082509) (lf 140202833862815) (lf 15435874348) (lf 26941055082509))) (node (node (lf 1368199) (lf 12685107381) (lf 2056419) (lf 15436734566)) (node (lf 30238247673875) (lf 468418346611163204) (lf 3178785) (lf 30238247673875)) (node (lf 123708011454621) (lf 123709622509781) (lf 10201366552) (lf 123708011454621)) (node (lf 26941189365801) (lf 6913040483) (lf 105565330604086) (lf 26941189365801))) (node (node (lf 110512261243017) (lf 140200686117051) (lf 17114783975) (lf 17046683748)) (node (lf 17593863946248) (lf 647239) (lf 3252619) (lf 17593863946248)) (node (lf 24741763391493) (lf 4501428942933745877018) (lf 10469802012) (lf 24741763391493)) (node (lf 12282405043) (lf 9076870068535266394310) (lf 117660227125306) (lf 12282405043)))) (node (node (node (lf 9518817198302440767492) (lf 12953510069) (lf 15638012073) (lf 14227767363)) (node (lf 1140957193) (lf 811075) (lf 1148555360443678910) (lf 1140957193)) (node (lf 4228128799) (lf 14698602707) (lf 13422878792) (lf 4228128799)) (node (lf 468396903785332744) (lf 14832803997) (lf 12214255660) (lf 468396903785332744))) (node (node (lf 2483200005) (lf 4501284810151336165402) (lf 974931) (lf 13422592072)) (node (lf 15944596496389) (lf 109964384813188) (lf 3178761) (lf 15944596496389)) (node (lf 18143888220177) (lf 1761367) (lf 12080840728) (lf 18143888220177)) (node (lf 3288719399) (lf 9371950412022486253726) (lf 12886376512) (lf 3288719399))) (node (node (lf 22541129293829) (lf 12685058205) (lf 1859763) (lf 123159530176596)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 3178821) (lf 47832447000599)) (node (lf 7084274890716363292816) (lf 123709622509721) (lf 10469343260) (lf 7084274890716363292816)) (node (lf 35737416605713) (lf 6913024035) (lf 13893025846) (lf 35737416605713))) (node (node (lf 10470137988) (lf 140200551866551) (lf 16577781943) (lf 10470137988)) (node (lf 32437539397651) (lf 1695943) (lf 10201653272) (lf 32437539397651)) (node (lf 99517145063587) (lf 14832853147) (lf 12080971816) (lf 99517145063587)) (node (lf 12550856883) (lf 9076870068535266164902) (lf 139650460008506) (lf 12550856883)))) (node (node (node (lf 1597573) (lf 12953493673) (lf 61030076833839) (lf 15033983072)) (node (lf 10805715081) (lf 1859779) (lf 1040481) (lf 10805715081)) (node (lf 10805829787) (lf 46734814781461) (lf 14228185172) (lf 10805829787)) (node (lf 15637749927) (lf 69825498701915) (lf 1597484) (lf 15637749927))) (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 811091) (lf 14228774996)) (node (lf 99516339626131) (lf 98530627489893313900199942) (lf 3162383) (lf 99516339626131)) (node (lf 53328528744465) (lf 531476438915268630) (lf 10201096216) (lf 53328528744465)) (node (lf 7449468967) (lf 123709890961569) (lf 1474639) (lf 7449468967))) (node (node (lf 22541666230281) (lf 35738356211743) (lf 1040503) (lf 123159664394326)) (node (lf 118207768879251) (lf 876623) (lf 3162443) (lf 118207768879251)) (node (lf 11476983971) (lf 119311307448473) (lf 105563585773596) (lf 11476983971)) (node (lf 11879653521) (lf 57181383442468) (lf 12214632502) (lf 11879653521))) (node (node (lf 647215) (lf 140200551833759) (lf 8255135803) (lf 647215)) (node (lf 837756402579759250) (lf 15101206729) (lf 360455) (lf 837756402579759250)) (node (lf 56627600613411) (lf 1810525) (lf 11274838056) (lf 56627600613411)) (node (lf 12685058197) (lf 57731273498697) (lf 12885549120) (lf 12685058197)))) (node (node (node (lf 1597587) (lf 105565331554456) (lf 140203773452463) (lf 15436636262)) (node (lf 10134659219) (lf 55531042054213) (lf 3162371) (lf 10134659219)) (node (lf 10671579287) (lf 414377900465750036) (lf 819207) (lf 10671579287)) (node (lf 58827831877675) (lf 123710025195735) (lf 14227767340) (lf 58827831877675))) (node (node (lf 188423) (lf 35738222026781) (lf 2056439) (lf 15034081376)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 3293455) (lf 117110136348821)) (node (lf 123705863954585) (lf 9076798002144061571222) (lf 13892780056) (lf 123705863954585)) (node (lf 16040452267) (lf 1013431976714698912) (lf 15033860192) (lf 16040452267))) (node (node (lf 79791760605864921497911300) (lf 69823216672815) (lf 8523800631) (lf 15033204832)) (node (lf 6715326495144419672198) (lf 14631420098) (lf 3211615) (lf 6715326495144419672198)) (node (lf 1351717) (lf 1794139) (lf 13892812828) (lf 1351717)) (node (lf 3691405347) (lf 4353927054535982596166) (lf 13087752250) (lf 3691405347))) (node (node (lf 1433745) (lf 4362592305) (lf 17114816731) (lf 1433745)) (node (lf 3394471143134332141588) (lf 1008921229322158224) (lf 12214919222) (lf 3394471143134332141588)) (node (lf 56628540137507) (lf 53332555702301) (lf 13892911144) (lf 56628540137507)) (node (lf 279253416822489110) (lf 57731273269289) (lf 123158187999296) (lf 279253416822489110))))) (node (node (node (node (lf 286725) (lf 16577454263) (lf 15638257865) (lf 13423370312)) (node (lf 1695919) (lf 565315) (lf 69826438225983) (lf 1695919)) (node (lf 121506572230805) (lf 14430150867) (lf 1105987) (lf 121506572230805)) (node (lf 8486285992611741450374) (lf 14832853149) (lf 126455112319016) (lf 8486285992611741450374))) (node (node (lf 1409359877) (lf 2287666513556575436826) (lf 1712305) (lf 116561655005256)) (node (lf 15944596496403) (lf 97926090784102505085681668) (lf 3252619) (lf 15944596496403)) (node (lf 1318945) (lf 972894631594852500) (lf 85772107743256) (lf 1318945)) (node (lf 270242368941539340) (lf 140202699612375) (lf 17046683692) (lf 270242368941539340))) (node (node (lf 1630343) (lf 12685107357) (lf 2056403) (lf 17046683727)) (node (lf 47830433718291) (lf 114912455614661) (lf 3309863) (lf 47830433718291)) (node (lf 123705863905425) (lf 119311441764553) (lf 126454038577176) (lf 123705863905425)) (node (lf 35737416622125) (lf 7181475939) (lf 13087719478) (lf 35737416622125))) (node (node (lf 24740957921293) (lf 140200686117047) (lf 17114783959) (lf 139653412798566)) (node (lf 17593863929864) (lf 778319) (lf 3187075) (lf 17593863929864)) (node (lf 55528357437477) (lf 14967087323) (lf 126454307012636) (lf 55528357437477)) (node (lf 12550840499) (lf 9076870068535266394278) (lf 123157785346106) (lf 12550840499)))) (node (node (node (lf 1106053) (lf 12282405033) (lf 7449960491) (lf 14228676692)) (node (lf 2214731785) (lf 1614019) (lf 1148555360443547838) (lf 2214731785)) (node (lf 2080595991) (lf 14430134419) (lf 1695751) (lf 2080595991)) (node (lf 468400752277372936) (lf 1008927827197329564) (lf 12482723884) (lf 468400752277372936))) (node (node (lf 2508919334607006007301) (lf 4501275802401721630746) (lf 974899) (lf 126457259802696)) (node (lf 46731190542357) (lf 116561454579844) (lf 3211529) (lf 46731190542357)) (node (lf 35736342732825) (lf 531476438915366982) (lf 100065759117336) (lf 35736342732825)) (node (lf 4228259887) (lf 1843297) (lf 1474627) (lf 4228259887))) (node (node (lf 40133315338245) (lf 864795044787683484) (lf 1728691) (lf 14227898452)) (node (lf 47832446984211) (lf 8560262142083443753096) (lf 3211591) (lf 47832446984211)) (node (lf 2617548835) (lf 119311441666201) (lf 12080873500) (lf 2617548835)) (node (lf 11879702697) (lf 15504007331) (lf 116560447045686) (lf 11879702697))) (node (node (lf 253969) (lf 140200551866543) (lf 16577650871) (lf 253969)) (node (lf 50031738724379) (lf 1827023) (lf 10470088732) (lf 50031738724379)) (node (lf 99517145063557) (lf 14967070931) (lf 100066832859176) (lf 99517145063557)) (node (lf 12282388643) (lf 9076870067985174806694) (lf 12885450816) (lf 12282388643)))) (node (node (node (lf 1204359) (lf 12953493657) (lf 17114718439) (lf 819267)) (node (lf 11879587985) (lf 1613893) (lf 1040449) (lf 11879587985)) (node (lf 10805829783) (lf 50583239802948) (lf 14362402902) (lf 10805829783)) (node (lf 11879653513) (lf 69825498701855) (lf 13422362668) (lf 11879653513))) (node (node (lf 13221798021) (lf 9224218816401005428890) (lf 811059) (lf 14362001487)) (node (lf 117110136283283) (lf 98531217785703672605851654) (lf 3211535) (lf 117110136283283)) (node (lf 53330676293657) (lf 122610110881991) (lf 13087473688) (lf 53330676293657)) (node (lf 7449600047) (lf 123709622460577) (lf 1695924) (lf 7449600047))) (node (node (lf 40133852274697) (lf 69823350956087) (lf 974951) (lf 14362116182)) (node (lf 118208171548823) (lf 12175328519692063703106) (lf 3195211) (lf 118208171548823)) (node (lf 15235080355) (lf 123709622395033) (lf 10469531676) (lf 15235080355)) (node (lf 12953460881) (lf 468429893160960036) (lf 126456051843126) (lf 12953460881))) (node (node (lf 9961593105864873607174) (lf 7084410014100092207262) (lf 2089211) (lf 9961593105864873607174)) (node (lf 981871590655615122) (lf 123709085524113) (lf 1105964) (lf 981871590655615122)) (node (lf 30239724216359) (lf 53332555817045) (lf 13087604776) (lf 30239724216359)) (node (lf 846776247694688404) (lf 57731273498665) (lf 13893107776) (lf 846776247694688404)))) (node (node (node (lf 1597603) (lf 105565331456152) (lf 1958121) (lf 17046683715)) (node (lf 10403094675) (lf 46734143692805) (lf 3187075) (lf 10403094675)) (node (lf 12819095707) (lf 50583239688212) (lf 1106020) (lf 12819095707)) (node (lf 11678343330) (lf 140202833862875) (lf 14362001452) (lf 11678343330))) (node (node (lf 319495) (lf 33539064438813) (lf 2023651) (lf 819279)) (node (lf 117110136283269) (lf 8486466157489704943750) (lf 3326223) (lf 117110136283269)) (node (lf 123708011454623) (lf 9076770979996205891734) (lf 116558433779736) (lf 123708011454623)) (node (lf 12819226791) (lf 1013431976446263456) (lf 1474660) (lf 12819226791))) (node (node (lf 110511187370117) (lf 69823216672799) (lf 7986798679) (lf 126458870415456)) (node (lf 1253401) (lf 5167947789) (lf 3277151) (lf 1253401)) (node (lf 24741763391523) (lf 6376104027) (lf 116558702215196) (lf 24741763391523)) (node (lf 3691405331) (lf 4353927054535982596134) (lf 109963645616186) (lf 3691405331))) (node (node (lf 1302663) (lf 292768064666468384) (lf 17114816699) (lf 1302663)) (node (lf 3394471143134332141580) (lf 1728595) (lf 12483354682) (lf 3394471143134332141580)) (node (lf 56628540203047) (lf 51132995575837) (lf 116559507521576) (lf 56628540203047)) (node (lf 531458844581576742) (lf 7047258185) (lf 12885721152) (lf 531458844581576742))))) (node (node (node (node (lf 286727) (lf 105015642841239) (lf 15638257833) (lf 1695811)) (node (lf 927837191354318982) (lf 581699) (lf 140204310388927) (lf 927837191354318982)) (node (lf 8117414157133615890572) (lf 14698586323) (lf 1597575) (lf 8117414157133615890572)) (node (lf 1384489) (lf 15101305045) (lf 139649252048936) (lf 1384489))) (node (node (lf 2483101701) (lf 4501284810151336230954) (lf 130857454665904) (lf 117661166649416)) (node (lf 46730922074131) (lf 97926681079912863791333380) (lf 3326211) (lf 46730922074131)) (node (lf 18144022470681) (lf 990909030104334484) (lf 92369177608216) (lf 18144022470681)) (node (lf 270242368941490188) (lf 8265145767599913156766) (lf 12215287862) (lf 270242368941490188))) (node (node (lf 1122313) (lf 12953559221) (lf 2056371) (lf 17047347326)) (node (lf 30238650343447) (lf 8560262142083443769540) (lf 3211583) (lf 30238650343447)) (node (lf 123708011454617) (lf 119311441764505) (lf 139648178307096) (lf 123708011454617)) (node (lf 35737416605737) (lf 6778806307) (lf 109963377180726) (lf 35737416605737))) (node (node (lf 24740957888517) (lf 140200686117039) (lf 17114783927) (lf 24740957888517)) (node (lf 14563942553) (lf 909391) (lf 3219847) (lf 14563942553)) (node (lf 55528088969221) (lf 14832853203) (lf 139648446742556) (lf 55528088969221)) (node (lf 12148170915) (lf 8781695141208057757862) (lf 12483067962) (lf 12148170915)))) (node (node (node (lf 1204357) (lf 12282405017) (lf 549499634860179498) (lf 14362894422)) (node (lf 3288473609) (lf 1630403) (lf 1148555359906676926) (lf 3288473609)) (node (lf 4228112407) (lf 8043744303020015894674) (lf 1105999) (lf 4228112407)) (node (lf 468400752277356552) (lf 1826911) (lf 12885426220) (lf 468400752277356552))) (node (node (lf 13221568645) (lf 105016045559963) (lf 1007699) (lf 139651399532616)) (node (lf 46730922074117) (lf 1630279) (lf 3227913) (lf 46730922074117)) (node (lf 53328528777241) (lf 531476438915366934) (lf 102264782405656) (lf 53328528777241)) (node (lf 7449485359) (lf 436900847076114464) (lf 1597620) (lf 7449485359))) (node (node (lf 22541666164741) (lf 1564735) (lf 1126035161941164210) (lf 126458065109076)) (node (lf 47832447049751) (lf 647245) (lf 3227975) (lf 47832447049751)) (node (lf 3615787041520735256611) (lf 123709622493385) (lf 100066027552796) (lf 3615787041520735256611)) (node (lf 12953460911) (lf 126459072495778) (lf 117659958689846) (lf 12953460911))) (node (node (lf 647185) (lf 140200551866527) (lf 8523833403) (lf 647185)) (node (lf 10404368998033204142098) (lf 1958095) (lf 11274616839) (lf 10404368998033204142098)) (node (lf 1368103) (lf 16846151899) (lf 102265856147496) (lf 1368103)) (node (lf 12685058227) (lf 1908841) (lf 13087801408) (lf 12685058227)))) (node (node (node (lf 1335431) (lf 12148088985) (lf 16040911023) (lf 1597540)) (node (lf 14027071633) (lf 46734412161093) (lf 8523620417) (lf 14027071633)) (node (lf 12819112095) (lf 50583239802900) (lf 15033171975) (lf 12819112095)) (node (lf 58827026571307) (lf 105785658228184424664121374) (lf 647212) (lf 58827026571307))) (node (node (lf 1105927) (lf 1548349) (lf 679987) (lf 14362992726)) (node (lf 117110136316053) (lf 127008023060679) (lf 3244303) (lf 117110136316053)) (node (lf 87046200935750735069642768) (lf 9076798002144061571270) (lf 109961363914776) (lf 87046200935750735069642768)) (node (lf 11879702695) (lf 1013431976714764496) (lf 14228553812) (lf 11879702695))) (node (node (lf 40134926082057) (lf 34638576148511) (lf 974935) (lf 126458199326806)) (node (lf 118209782161559) (lf 1794255) (lf 3244363) (lf 118209782161559)) (node (lf 12013887651) (lf 977398781112287384) (lf 13087506460) (lf 12013887651)) (node (lf 864788446912512144) (lf 57181383196708) (lf 139650191573046) (lf 864788446912512144))) (node (node (lf 1187975) (lf 9371810785588483047582) (lf 2056411) (lf 1187975)) (node (lf 1286173) (lf 14027399313) (lf 1474567) (lf 1286173)) (node (lf 56628003282983) (lf 51133398294557) (lf 109962437656616) (lf 56628003282983)) (node (lf 1499191) (lf 7047274569) (lf 116561118134336) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 105565197238424) (lf 1958097) (lf 17047249022)) (node (lf 10403111059) (lf 55530236715013) (lf 3195139) (lf 10403111059)) (node (lf 12819095703) (lf 121510599237843) (lf 15435874311) (lf 12819095703)) (node (lf 12483674283) (lf 123710025195679) (lf 15033172012) (lf 12483674283))) (node (node (lf 581639) (lf 35738221912093) (lf 2023635) (lf 1695844)) (node (lf 6641530511650192507012) (lf 1646665) (lf 3211543) (lf 6641530511650192507012)) (node (lf 123705863938201) (lf 9076798002144061472918) (lf 117657945423896) (lf 123705863938201)) (node (lf 16040583343) (lf 1013430876934635680) (lf 15436513382) (lf 16040583343))) (node (node (lf 92919001391241) (lf 96114251527134608856825886) (lf 7986798647) (lf 139653010145376)) (node (lf 17593863946260) (lf 1695823) (lf 3318163) (lf 17593863946260)) (node (lf 55528088969251) (lf 6241869851) (lf 117658213859356) (lf 55528088969251)) (node (lf 3959840803) (lf 4353900032388126785574) (lf 13893058618) (lf 3959840803))) (node (node (lf 1433735) (lf 12953575613) (lf 1810621) (lf 1433735)) (node (lf 3394471143134332092428) (lf 5839167571) (lf 12885426183) (lf 3394471143134332092428)) (node (lf 88859811084653856798556166) (lf 15101305051) (lf 117659019165736) (lf 88859811084653856798556166)) (node (lf 531458844581576726) (lf 7047258153) (lf 126456722931776) (lf 531458844581576726))))))
set_option maxRecDepth 524288 in
private def p2196008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xad601f82b4856700fc15942fb85d20bea06dc04101b5061602181848307010c0c143a985da0ea2187c291061d0aae14682aa87570a4c1e743a785da0eaa15ec2ed074d0aee14782bc85730a3c15c41bb851e0aea082c1bb03390276082809c813f010404f46ef87860f72376c469056e0f8a375c2ff0dd3032c19744b9897201d224fc49f00151b9e0bc818a89fb0a6c16144e5886a0f4a270c2f306920eda1b4c36906ca1232261c5df09f912ce131848e86270c4c18a433f80ea12cc27284c286730ce421f833e8973138425c46bf88a61afa1b5c36906d608ca372c45708b2173a156c28d05591b8e2028415084d0c4e219831307a91b861b38365066d1b7e17782ed0b9615ec321848f049e1aba248c445091102661388273010d017e02f8098891f124421d848e8dbb0bbc174842689fb13f4043449b89ca126c00544af89c612ba36dc463082a0f8a36cc445052212041b382da89b3159c11f85a485ab136416a46d783b2094436546d5868a0d82011c61f0c8e008a369c305068a0c8a368c38306e11b3e1e483cb0cd510be21783168d9b031c06184a48d7b0a6c35e46cb819611840ff46c985620f7a25ac4b500e91b1e1e183da8d8b032c0ff46c385fe0c5a360c0ad0d691afe22c85d689af135c16a46bd87860f4235dc16f03111ae61bc831c8d6f0f542198318863b0a6c18e46b5825e015c072468588ea187c32386848d67058c0c746b18182037a357c45f02f207f2356c0cb0cb11a9e1fa817903111a961c186a4813b02741b580f48d4b0c1c19346a3848e1202350c30706411a4e23a86ac8d0f1054339c4750911156e17983b689a715841ce81d58ab6155c16d41cf83aa073c043449d85ee021a050c49d09a60b52026c3c307a5012e08e80f280930adc354844907d100a617f832e8007116c12c81fe8003012c01480a10092149c02685770002000c34540018142012c02480290a4e085402580290a9200042b840238ce61202000c04b005200040468025004615a411f80f8814300a435340038932000c2c04029809200a4050853104260124014852a8ccf0adc1a040a1814208dc0248029093212542a085470a5211d411f848107121492050c0490052008c012808d000214ac07c80a10a49135626a82d48053085c02685b100521a42260c26d04de021a25fc3a108ca123208dc2590c0100a6014811a8943093c350436187160c14191411b8046009404680010d22153408d80f886bf0914240411b847e1622000c04b00921a4c00085750af61524293856b0d1612642c0824b07121a1a050c499092a15042a3838900db092c010c47509010006024835f00420304074806d0d26149427585350236000429e80bb0142199c12581f486bf085c036c06d009214aa077c38b01a30924240406d8d2201342d886930a9a00a624c85bb00070e2409f82f306aa0efa000c693009201b401280290006000434c80d1097e128426080ef06c20d7c18d426984ce09a404346938d4a0fbc02586a3009a15dc0138029080a160c34985848d4b012c02486a30a4e1a9434586ae8d4b012c02486a30a4e01342bb857b0aea011c01086af093216041aa82f3059a1a9405b838706460c1c16d46af8d461a9e025856a8d4b15d415646a380921a9c351808f004e008c35285288d5b105424546ab84a209f2354c2b708d20cf2353c6a3011e009c01182170b121a9611f81a68d4701243488531042614aa350c47904651a7e132846709151a760e680868d370c1c191469985fe0c6234bc37906391a5617e83188d270f0c1ea4691842e08642d5460d8c1a007a347c2f305951a362898633010d028618480a08bb7176c27e801e8d17085410b857083a30744213468984a219e2343c4810d0b11dc16d468380ea0b5425a84e709a91a061c584808cff0e1c1914671860a0cf2337c479089d046e0f481e7003d027e08d809f01b5180e0bc83dc8bbb0c1419b44ab80ea016c25984e50955171e05d81f4897b117c1ee8435040112a603a84a90979142617c83ba88a3180c20a862d0ce219fc21f845108ca119c2e385b10c56165431186050cfa15dc10985f105b60f0c31386810486177412881d908fe142433746818c46181424086730d0119fe3388603082a106424685b10cfe120420f82470486165434185c70c5618b41e183d302ca08342bb46838be207dc13a811707761a0624c86288cff181431186730c52105431685950c5612642f8867d042615da33ec3c30cf705941e94679838e09f2252c00b00ea127c27384b48947002c25284a28cef0c2c1a046718c061054338862c8ceb0994135824c8ce70dfc16d46038912118c31686030ce30fc431546038b2a1224231862d08ce171c247824f08ca1144220843f0ce2180a336c07900f609d2301c6270c46181431582db07860f4c1e8815b052a16c4339862505fe14241b9847f062e028c0fa450986b61884301850909020dc411b824301d219b42ee467387060c8419380b706b119c624484670b8e1654231862d08ca189c247824f08a210fc31186050c42180c284862b05b60f0c1ad837f09020dc411b80e9045e17740ec866d0cdf18940ff83d101960a5429b85b1016e0c9a336c1d9078607f40ff822907a60f440bd80cd08e205a4150866b80160b5425184e309ad19a60a08139010d199e0b5816d003d) (q (ReplayFast.packedGroup 6 0x85c11985cb0a76036c1278277092218dc36580cb0e5d065617482ef03a20f0c00c847905d60214041845507e20f4414a85b5048607d410682170b9614ec06d871f0466128413b86dd0922065431b82c90d96032c311872f886e1ce238fc0830e2b027424044b385da0bbc25941dd83ba030c100442d870a00720a1c14307120eea101c5bd07fe15aa0fdc203085a07ea383c7070af910a621a842903f9184e0ad83d288b711e4340441b8196106a12cc25908b502be0578714814f029c309425d87120972386c3fd0cff0a6c26b459383ce1c32252c3850de1095633182550ba5106e02b80e2867f118c1f383e308860f3434f841b030504de19f8136880310042c9442b860a19fa142c2eb05de0f9a050c285014100f601e84a485130a2421546bd88be1d02236c03b0e3d0d76239835c87270b941c941df88ba1cba0ccc1df03310fce1f986bc857711943a240d988da0362059c0bb0165011602282ba837701140dd475b8c8e004c3ad475d82ca1692394c0cb0e511d6e323801d0036138a397c72f06610ae602282b88d7302b435c475985560c9a06cc30d01b20d02364c3f307861b223abc2ab06491d5623c81e5048608ca3a9c2ad05911d4615184aa8e9f0c8c19080b505191d36133841909151d2e17782ed091119fe1a1867e8e6b0e7423d848c805f00bc1564409860a0d0c39a43eb88d2102415b83ea89230bac17682ef08ca12441a0467785b213d4147804108ca19da3a4c2db00360074148828f09ea0e842328341066e0d2c06d44d7863210cc1e84347878a135a06bc0d708da0d1c338441b88c6106a349c4750e86118c34981cf04ce127220dc41b04ce122a3a3c4630d251b8e1578732893b1b8c3a1849c8e8b0e842444743882a118c244812309151d063578179086a0f72252c17502e2129239fc3a1066e0ce4222830d01b6047c246473d886e0cc239dc0e1014e02bc24f4719871e1c6239cc2b106611cde14a83d08e6b0e1c392409b867a0cdc090809b01b51cce17f832c8e630c14190472f88660f6a384c383064510ae21b842b0e111cb623b838309011cae14d83d6872b177c1c283948e3b071c38e4729825e037a38cc71909111c9e22683228373127c26682b282a706e40a9819c8d3b074c34e472586421c8e191803305551c8602780ab01c91c7e06480c50949076e0ed81dd093d1c760b286a68e37111419b471988220f6a388c6390e21147631482b70ca502e61e2867a816702e405985028367077c28e41af836606bc0c44717878a0f4212bc1d9018e095a26bc4d7078e128a38ac2a302ce1ada389c1d90d5d1c4628b86110d051c3e00185a48e1b07a42854701878e1c02385c63d0c2a146c34146f98df21a8a333c4690ccd1ace38584a3009e1aca385c15d02e20622384c1fd0b8a07fa12bc25703fd1c1e1ff864c8a2b18cc28a460588ee14ec00986048e0b07240c7412b80a604ac07246178c7e007400986168053115c014470385e60eea25ac3ff0b790976342848084b7097412d84b48e03057c1e946058a7611dc30240278312009c0c646ff80ae062a37ec3cb07bd1bee123824b0aa508760fa81e304390d8e125854a854f0a44149844e81430b54050800b0996077c28e82a686bb0c04076837706c60c041ae83168df311dc26fc57b0026007400d84de86eb0c041ba83168a2b004c28a46f784961202116c0eb045918262fa86088deb0bfc30f46f38bbe0e52306c5b50c1904d609a812d0ac11bc62e5801d0026006c285461f815a0de418b461b894e12ec15a45ef88be05e41fa83c307bd0e5600985ee87270e4c1ca86828267014c09980e4833306641e5814e89ab166400984d48c2f006c273461386060c5a307c5b5090211dc306c01d0036004c2824609803a006c009850689ab006c00e84d48c0b007400d850e8bdf007400d85da8a2b007428a45c582ea05c436645af82e205740c5423b8476152c11c8550847708ec11f858c8b2705940c7445b88b607f22bac65b07fe16022abc6110c72145c2524535878a10e228ec3c7087110f6226832687cf0f9c21e83ea8a2b006c2814513851a0c9a288c4610dd5007e28c801e8a1f13ac29a450b89f61712283c5010bdd141627c85ae8a07144c30644f58a2a164a278c5210ae913b6276855689cf147428144e38a46139a26fc4f109c5135627a84de899f142c26a43cf88ee0f3a16dc51105b5132628784ce806f00dc264428f808a0a3a141c50505050aee17582ba85730bac15c41bb85d606ea15ac2e305690ace17182b2856b0a1c15a42b3850e0aca16dc50705b5007600e82da8027004c16d401b80360b6a00fc613003d14d629a801e8b8b171400f45ef8bde007a2d7c5af003d164e307801e8aeb186c00f45578aae007a281c617003d139e30f801e89c715d400f44df8b26007a26ac605003d133e304801e8993140c00f42d985b2007a147c28f003d0a0e141801e85230a4400f428d851a007a149c293003d002e264800a80eb137c03a44bb89c6133a25bc4e709a9127e273849e80eb12ec03a44a7896e01d2005c4a700151b3601d86cc8d9f0a2c367468984721a22368c3f50cf912ae01c84aa809311a402443cf860e1b42026c3f10099000e0ec800282ff00f40bf42a7850a0a9a1ccc2e507310e5e1728396854b0a14152405b8072016a02cc03900b1) (ReplayFast.packedGroup 6 0x90c39140838dee0e5437b838504961d5411880f101060af4082848e830b125434282ff0ba2187c0c2854e894b1254342824f091a0e3c28884990ba10186252849509221a14127806104a2032c3a9837f0902090c04685508ea7032c12886f30b6b090c046877880c30cac2318045087e110418880dd09f617542da86f106fe0e741b885d3091e162c20f841d08321b441dd83b70ada044c1ab80f3010e018400787528b6b090c010836b0de1129624a8685049e123439a838f0a221bc2187c2db0ef9061625286f682ab061400c8155089e0db41874491849609721d1c3a304a2093c3bf85cf08ce09e424885b486030c0418b477f849e125434284990b310da625f846506d20e323bec01b0c85166625f8598833305740b981988747093c1d185b90bc6090c0f2802106d611f21d1c24f074611d412784990b3311942cc848c874711d425f85b90bc6090c010837f08f90ba6246848b07460ba23bdc5670ac21594177855e8ea3023c1f987508ef311e4240835f03291dde10b857c8eeb0054006850e8ee707f40ff817d02f61b3220dc769090100ce019841b0641112622483cd0c8d1dc602b84008edf004c155476d88ee14523b5c3830c191d2e1a0809f06e102f605e80b5003d1cf6065873d0d95191e019874e8c87004c32143f581560fd21eac45f07a90fd614f874a868f1174323428b85160d1a1eac3f507a91cfe22e873e8bbf00fc2ef46c988ba1b22175c46705d51da61c386dc8af711942bd459383c6164a18dc43306351d9e12185888ecb076c0ff408d825a02b406f403980720232176c01b00260bb23b1c47703a90d7e1c4835e8ec30b1c017c02f05951d7e02b818c8e97019c0b4805100591a3e1aa80630d1d1d261be82a106291d161f986548d1f102c3474741850e0a2c1ed473f85fe050a0acc15907a11ce624084790b191cbe23b84d48e570ff41e84401838e10020d8c1b107b90d7e23c835e8e4712041b5838c8d271a4c300871f8932197a384c3070e111c5610b854c8d8f1c8c398423587e21b1a07ac23101ea08d2377c3230dbf0c1c26a40f5823a03d21eac1790ddd059e0b383d48dbb0e0c22d431382ca0c4a36cc1510d4908ce11986f68d3b0ff4395415782ae0ad2349c493092a17ea337c1e50cdd19f60ad83d687ab0a8c1ea46698b420a6c2ca464780520ccc15886248c870074153463f85ee0b2a31dc3830c1118de33e865a8c671b442de416d82d605b428345138522144a311c2430add186e2408137870a116a046c08d026d184e06080288c0f12642dd45f5825204c425345df85c6186a18fc383063e113c16d8013003a006c149431d851e0d02189c29b06260c721b0c0bb06c1172e05a80bd054d16d62fc84990ca514ee009801d0a7516661d2845a8af711ec1d284888a77006c28742c180260b02286c24f08220e3c24744f1870a1d6a267c39b0eb513061a483a10ab512ce203841507cd128622a84570cad12761a483bc89231cd423ec0130036007427a445b8036004c00e801e885b100c1ff862a88370b6c204c01b003a0a321f2c01b003a004c278439387061d6a19fc2b7082a101419f42ef882a0aea175c47d05d50bb600e84ce85d707ac22742e98832021a16fc64b07121572087c10f01c50b5e20a83e48107020c21642c181061d22144c08309390a16041869284ef020c34e40138106004a00dc08300350076041801c8133020c04c42698106130212dc08304d1096604186d8839f020c0e740878106021a122c0830cd108ce1c2860883a30e1426a419f8b86117c2ff419586fe07520c9c24508b500ce1908033064506461c5838303a9056614a82c8806b00d41554157801613420a8c29507ad050e158832c81b711141a040d782f207ea04ec49f04b60a22042c1d904b1020e04e80830c7e02142fa859902ca18fc1f782eb05de071c0268643031219ec0b783c107da118c2358156810b18fc04e83ef0106181c16f82d705d20bb426a816501b60214323867d0c861014311872b0c66035c0a18409070e075431b83b707760d44092853b00ae100407187210e02070c0e4846c81af059431184530e5618cc23586070a1a0bac177863b017219ec1eb83c108660a641f6816f0312062c0e181c900ae0b041c9853b065a035c31b40db8c7e05941f781870b96036c0a8864682af191c2e5816507de05460ab84050c460f5c14d863302a2124c31d4151870e05420abc67d0c85036e0ab846301b5054e232873e82a30ba417683b707760d0c1a881250c6e106c29d40db8b9612cc36f81d90bbd021617682ef01090276041863f05d20bbc21381c10b3205940e8863f07fe1aec142408584ca123a041c57b0106064c0c886dc8107036c321809d05ae185c0a88153010a020c2e5415788ea1d2a042c20d0b69020e2fa808501060bb417781f704ea123c24a864682a7084c2da415182a2090c2da415188f20f0c1f885b503ca08d430980830e2a07d204ec2d7010a135430b819f033a054c0ab815102b202742bd8165032a0a140e841958af605940ca81d1809a190a0cac3ef02ca0bac17783ed080a11ac23486230b9618dc1eb829b0c6616d423c82d7048607d42408681014602dc1c381d50a761ca431d409d813a190c06dc4070509027600c8479010a020c0ca840b0c4611542da8243090207d4109809d041a))) (q (ReplayFast.packedGroup 6 0x3c42ea838704a2076418680b70a8a1b2c32b834304890c3611d85ff01e2175412881d90856195c18686cb0a890c361c3835106520a5410b858507fe0f5c0b285a284e70c3411dc23b0d4609cc1c283e484e708542a282130b0a09cc32e823b0d46159433083ff0b460f9433d83830866187c3274127818e049c06f427384e60cd61bf83e484e708ec351409d815e063c0c4805302e20272078c20b01e108ee23b83e481e317fc139864f0046151419a830d0cba148423a80f1028a08ec1f24273866a01b4186865d03c60e1c23a848104860f9423a8467073a1cd41838272866b17fc24a8664861b12642ff4273889e09cc1e783ab003203ca122c245060a148439284e107360aa20abc32f065a03140ab42d788aa0fdc15882d681a70c34069833c86671b442cd42a985521022198c5710bfe1b442fe4321870e0d3c14683310e110a3616d801d0026006c146829106410cc63428387090207cc1a7838705e60edc1ce85c0863b1c2419182dd887e0c3a0d3c1a705ba0f5a0c8c7630322120217bc24907161a0422284770ede0c9a177c2950c760c9a15ac335057105d606582ff0662144410086cb02e205e40ba81110bbe0ad4029873b099908ce119855285d30fec3af42d7819610340ef850d06650b2617b8426858311a4182844f03ce191a156c3070a7509ee056872884df118c16b425d88f21202122c3430e6100a617f8029065a03340ab423b873a0dfc28441ab880e1b6a0d1c5fd0b1e05942b8415584a21c4a036c38b00d9043e23d83708217042c0874153874a0f3a086c181096503e61c1830e8047125407c85c101f2008c24a84d901f2125438f8495092103e601180f90476008c07c823700420e1426a8239072903e608680f9004612640aa410d892a1a14011823709020dfc11b84d5047e1de207cc4950d0a008c11b825d0932186a046c38105b5018618583a50675008e03084950b8212540308023011a161c24c865f0922159c09686790b4902361068061092a1afc2eb84990cbe12442b380ad0d0a1d6c1bf8481048617ac046865907360da207bc36f074d03260ec86ca811b008c0ec86c480c3054c03084950d0a02b4096802304fa070424c86110c7214640648467011a1d1c20a8271013212241448089071e18a432d845b05360ff42cf857b0d6e0714329816902c20bfc22b846d065d032624c8061092a1a1406485d108c6105422c8489071e116c2bd86eb0ca502360a980ad025a008c13e84990c7219742cf865b0da207141f8808d01ca013426b81a30ea2043407c40c982a60184096802304fa126432e80c90ba103661b2838c819318e4056812d0b3e196c36881c507e2023407284d7018e1d42030c4950d0a03242338061082a12241ce81aa80c3054c07b80c9092a1a1406c8467015a0c4406e804500c20be40d5837f073a1cd424083b70a12122420e8357012619d416481e3052a091434a844e8357119c18781e30c19018606c827901e201f40a581ab00c2081e1bf82da83570e7416d40d988ce0e8425f80d9061e006c00e8013089a081c18e40d9897e09ac13980d881e3119c04c82e881b30dfc18582ef074213041b881bb01b203ca064c26f092a1a1407881ab0b9e03242ea8463082a09ec24440c98b92054c056812d0046174c2c586d104fa02340728699038a03243a841ab8dca0ab40a981ab03b2178c065808c8357054c056812d004607fc06380cb0c6a178c32b865507e2167434481fd04fa039426b81ab0ea103c624a868501e21bc41bf84810486169a156c463082a19cc1ce82ad05fe11f2078c4950d0a03c4121848106fe0b02078c5b9019603c2160c47d0c1a032c2da42ad871e0e74374847c84df125413c8685023f12fc1d084650ce606fc177826f032a09d41d1811f03760d04226830b061d09be1d084bf065609bc160837f06160dc41178480848b0ab400883aa82a7054c122860686bf0c2c1d2874a848b054c2a6835f08ce0e2427c860d073a0914339435f82a6153401185a706be16a40ec838909f218341ce82450af61b2c2dc42458832107c12283ba82a7054c24e84990ac112760a984950d0a1bdc1c2849908b51036230873c832b045c13a415382a6119c24a84910d0a08342a48563032a12041b18165009a07542b282bb873a1a1a0a9c4950922153c22c83ad0d0a0374206855f0ef60aec208856307860fc41ed82af02a60d241f98558881b1254248802301961b2c2da81d90aa1053e36783dd081a053a1d1c2f3074212721cbc4dd072d09ee1ce86f080c31c0c1ab83b88047125403085c100c2125412783a30046090c2f585a504a2175c0f1866304f608342c383ff0da20594332818908d605bc10480c10119110605686c280470e8c05684950d0a008c24083730d850e8e03084950ace1254030868509e21bda011c061092a170424a80610e3e018424a84910ace02b43428659004611fc24a8061099e0da633184e10e1a18ba0c2c5e504a217420aac561047e167a082c369090101861d180610c0e0e8c03081050b4e119c12787350c1904161d1806104a2032c2d4860701e30d7c046854c81070e3c288406180c2119c24a86850656093c188848d09160e3c3a384190c26078c104820d02a9018624a86850656093c03084a5088206141288083092a1a1417f831101e2179430f855081e3) (q (ReplayFast.packedGroup 6 0x26e10382b7013502f6359818d00a6129a04ec74d0642073c1444075846201142454005826a04dc03a85fb0b76167c002820b0ba100160028581013a0fe431b409d825200142c08561026a0dcc05e864b0b7601d42fd865b0aea04ac15f809d0ca61b0c05682150a8104ae1898628813b0cac2c0856106e6192c28b86110c7218a4098865b0aea0d340b28541015a0c5c35b812b024e029c18080b9013a0a840e18710826b01d42fd85bb048e0f62098c30d040e1b841c64129800a160405e865f0d0a04c432d86d1025104c603a85fb03d616ea05ec3cd0b7601d42fd8247083501d62cf865b00ea17442dd80bd041e150205ec0750ba20f9c05e8561047e00142c081c7026a09f412786d1066902f62dd820f00da1504011864a80eb0f9c05e80750bca00142c08165038e1a9c24185bb048611e412e8153025308c41c6836501b3011424440bd8b7601d42f284790486186a03ac0050b02076412886af044207dc1ff82790b76145c30886390d2611d41188335008a0c8413a8489035201d41258561047205940e381a7017209f409481310d0611cc076822880eb11d4241802102a6186c06c40058b76085c2a085bb041a1744002865307ca17ec011864b092a054c12186d70bc900161f285fb000a11d41f3400587ca17ec24a85bb041a17440b582430bca07642cf83e50bf6061411b8541017a0e5409a80230c960c1422c81870a2e18e432f84650cb6113c1e0827d0396071412b81fd00ea05bc26283e307d200140b4804d02fd0fa60ff80c30aae05841e943e387e20ff4022833d0c5105ae2a083e50bf6008c0b5864a872b16ec1f285fb0046192c0f7816b892a054e32f86dd004102f62dd83e50bf61504011864b02a602f4182838b04961b541938629052a196c1fe816b088e12020b5c5bb049617ec2a080230c9619f42e3415387ca17ec2a080230c9616ec0f3816b02a6092c2e341538b760f942fd85410046192c0a983950bc9054e1f285fb0046192c11084950cbe11d400c846508b6054c1d283e287cf125432f43e5842616ea1f1c04b091900ce3b4803283db09840dd81ed089d0f6624083cd88ee116a1d5c0cb00050b0606280e0801b003416042a9801a0aa21c0c00d07010e8e0068646870f003428942eb801a172a16cc00d0e9d0a260068288850b00341424277801a09da149c00d05250a4600682908133003404c4269801a09a212dc00d04b5073e00681ce810f003404342a782ca1a720f8c2b30df9064e1a28336803f003416c80b30a1e0e1c24c801e817f0034285859308ce0a9a059c0230a06125428280b309321da2059c00d0046140c27180dd05220a4c0f88513044219bc17580a3017e02cc232850b003e13b439484f4817f003428780230a060eb416c86f3032602fc1cac7690475064e28780230a06003416c81930de50e1e1d683510ed20a320f8c00d0bb611d416c85050d46141c01185030a260e1c32181f109010e1e23384650a161b5c27a4181840a06ec0c0807c848b1064133848e81e3091407841ab835603c2160c2c101e10cc61ec833084df09bc078410d821a03c21c0c44901e10dbe1ec84a0867f0cfc078419f87b2067a1b4c66701e10cf61f580f085130a24078433b8dda03c219ac74701e10c863a180f0850b0a14078430d8a3a03c216dc6db01e1012602480f085771aa407842b7856e03c2139c41701e109861e680f083030604078423188c603c2103c46901e1081620380f0837711ac07840f9880a03c2046c3ed01e101fe1f380f080fb0fa4078407787c603c2022c41501e101061ec83aa802f0f64022401587b206ea006c017001a00540208207003e12642808017002a003402082050a060dcc16d837f06ca007c24984e30cee13e40068015002e01dc27686c3015a08c2020c0410a46125428084f901f21a8a020c47500ee01040fb807f00fa005c0068015011a141c24c851909f2008412182db01e609d41ce8735087e0dc2046c4750d4613e203bc017001a0054046801f09261a1403b8260811b023416d847704c31bdc27c424588c60aea118c21509d508260c4808f031508161c182da83d71a14351410380ae1b9a021c46506bd010627d804108ce010c2918017002a003424a850680ef0e1416d4041802e003400a81eb002e005400680410a0613ec08180770a0e008c11884ea820712540814041802e003400a804103d7007c24c810380861402020c0410442005c0068015070e010c283849509c61a14190848105560b6c352839d0e6a0c1c08781030095010e02184f881f311dc16d4077802e003400a84e304ca1cd416d4043841613ea020c4fb00fe01f403b84c3040a01040218017002a00340f5820904c2141c03f807d00ee11e4118877500461a3427c80f90477090c12e4231841e13e2102c4fb040a13ec03e807700fe130c27c8017087607ac03f8243033a08c20a6c46708ea0994246411f87061352078c5bf047617fc07884990cb903c611d85ff092a19940788243061903c611d85ff01e217542f4845904a2076432086190a3e09cc32e82450c9e008c2a28661092a199434284910aca047c022865705fe0c3423f83e506b60e7419a81ff03fa033419d862d0e1a1a7414d80b1029a0c5438b837d0cd50cee1aa855a866b0ffc1fe85850d1e18b2186c33500410916330823b0bfe) (ReplayFast.packedGroup 6 0xec626a83ad87060c1c39243a187061a821cfc30d0ce10036186800c80c7102c03142cb838a0cd41a8422b84de011407c82b90119018e03182f505950896112843104550a363b4870905190e760f785c087270c341828465066d0e260a2813b010d0e0624a8684837f11941808599091201c40df834e86fb122424681bf813209a40df819486ef0d441a7822106ad0dae0bf822106910d9e2a6836b0a4a032c00185510926090c23c836709010dae1b584950aa50dae10a854c86cf0cd40ea425d848209741a3c36b0c2d0c5634583148637090c12385d8862b14c4109852683e3032c063814f026e12ec0f8417183b61d940fe80c302e2127a167c0b105460c6c0b342ab838e059435d40b58d3a17040f7875d0b0d006627886850dee1702007c00f003202d41d1832702fe0aaa0f7c20d04260b3c2eb82170c020d1c0f7823b0bd507be2a386510d0a12040f981ef09321a1418a831c868f0b3c1c98650862b0c3436b8658859f085c2a3802304261802005c3fd05360f4433f83d70e2e10cc1e3802b01520c54005837706fa0b3a19cc0ed0b6d0cce1fb82b107b505060a08086864b0e1437b41df838a0362076c1df0bee091c1a380ed0a2a11dc351836501b2124c32841df81da09e424c83250ca21a1419c80d881db0ccc07681df0bed03b624c80ec86bf107c24740ed8702120c1af853d0afa1a14076862504420d9c28a847f048607141a585e105f2192436b820d0b990e062be8651092a084c2fb435f86661dda1a3c76d06cd03b607685f70666077e109857c81db077c2e680ed0c920afc00a864d0b360e2429e834707020d7c24c8366871319340ef85cd0b361c743bb43818c1608dc12582430aba178409683f503b2094435581cb05c10d7e13c8685092e073a1a3c4950ca21a14232835f0a29077e326859b0416083410781df0bed03b60768347041617da1a3c0ed0c9a166c106820f03bf15f43b8853c81db19342e680ed0afa0e24328838105620afc1f880cb081a077c2428346871319342e680ed0afa0b5c1c0c2170a7903b60bc86c881d703ac07682e2866f069c19b41bb87a601341e081ba86d30be41a54149827a05240434367822a1202165c22105950cce199864c86c305e402b810305d216bc0b181c3039204da19cc1c50a290cb616f8480864b12542fb41cf866a04aa08ac3350a2900be11080f905f20adc01781148327052409e81ce81e30c1410382b7032603e40784033868600ca172c5a50046180434285c10d460dcc331875b0da20d9c1b28385066a159c09786c1015a18bc36186590d620da20ddc1e30376113a06cc23101b102f623a86a2801b0e04006406f80de02f2004c06f00110b8e037866a85c301bc1c4403980de00e2145c06f05150b5603785f4807b01bc01e42d380de1a0a050c06f01410b4603784b6859f01bc16a42c780de12a215ec06f097108a603785c4829f01bc253413780de1b32098c06f095504ae24a8608825314a4011858e800b08a40a48004822b0adc17c82c681e308840bf8343056e0aa41634097860a1b1a039c28904b501c61a78097069501be094807100e617cc03780f1034e04da078c071025601cc03780f10b660d3c1a580970442005419c811502620c141b08323016e052a098c07102560d2c1108130825701cc2f9807100de0c04186812a825301c40a74073873e01c42d98247073901c62d980710932084c2f940718af203c42cb86d10c7901be31a80f1025203c416982d1059e01cc038806f07e21c2a0b5c7690696088420f8725087e12220a9c3c307e20f42094c45d025203c62d983a10c8a11d41188045091205ac12385f301e212640d340f181e218842d983a10c8a11d4118804509120c840a985390c7a0ff41708631016e0b8c17e84330e6e1a9419282bd03090b8e31a845705ca0b8c19642e185c60b8427e415381e216cc0b582470be6008c31880dd074219141188475008a122423f8153060e0e940e283a986b21c920b5c3a10c8a11d41d4816b09010ea607881318c420b4c16882cf00e601c403786310e160b8c1708130874303c431085b305c60b841d083fd092a124c2f9824705860a6c3188769073e12021d0c2d305a20b3c039807100de1c2a09bc4950c8903c609b80f10be504de2d98247026e0e741cfc47702a50e760a784808737069c2444395826a106a0e7c087039e0e361398426828f0bd40a38348829f0cd40a940098012053a014c46100510e2622f877282070fec081403382fe00ca1bfc45d028504d60bf813485bf1da416f4359875a0d6217dc3ad05f50d561d683a8857b0eb415e4005877a00121a8c3bb00090d3e1dc800486970edc0024349877e00120a2c145000905260a48004827304e4002413b8276001209ec13d00090d0e1cd8004866b0dfc0024313876600120a3c14700090c361a1800486030d2c00242f98692001217ac35500090bce1d8800485cf0ed4002428985f20012114c2f500090886179800483d70e7c00241c5873a00120d3c3a1000904fe09f800482830504002418d871200120c2c351000905fe1a7800481e304dc00284950c8a03c40a9416b8706054e00e801b0026132209bc4990be6124c1428644826b111423b803280fb081c15b807c825704ac29c413187fa13f2094c129078618f2095c0230c6104a617182e707b5)))) (q (q (ReplayFast.packedGroup 6 0x14ec29e83070a8611fc23a8459038a03640b583cf078605fc05e852b0a6e0ccc1258243001e1044025848e821b14c411c81d904a211642748533093204341f883c303fa09f402683d102f605a40d082a1044e089423880ea821b0434298405984f2149c10f814d07f212542a380990112093c11b84e90496149400881c70176150c0b283c304fa06240c7816702ee016425782d4829b1264086c4950a8e11d40af80d881ab0cd429d40bb857e043423a80d50a621264295854301760a6c29e82ad008102ee2a180bb0219035623a810d029a1a7c208853b074a14fc15880d50a85057e0e2853a821b0afc23a80d902be0ae42a1810d07fa149c29580110a7605941b681ba82bf01142bd853a82ab069c06c412181f20cea078c17f0ed21d6206ac4550469034e19a860c813b0714306407d8826065c207405d8b7a079412e404982f2061c1f783ff009210b402e86630926088403e85fd0326027419a8616813b124c110814706d60d442a180830e0d01f61ff805d092a198a02ec42d07fe0fbc0bc816f04de110c02e85fd01b2185c24c81c480bb08c404e404982f205bc07883ff07de10b42a1865502da0d34103807d00fe034c024826104e6139c06a805d0c7e021a078c16f02f207dc0af80dd07fe05540c3842d0bfa1954011870701e20d14090415f82be12d20b6c3ff085a0adc32a415f82de05e41ff81550cc60fbc2168655040e01f4221844b0d460c3c2498334828f08840a3415b803a004c00d828e82ab100c1f7862b0caa0adc022807e82830984149413d8a7e008c3244139831a0752094c221069500ce3b48305044200cc1a5411f8ed21cc423281a70bba0b141a5410788ba0ac438c873e820b026424640f782ca15aa073c6fb0a9902f629e830d0a7d02ee1e1872a813f06d40d8406982720502018c069067200c404f85f105ee02ec2d8409f86720e2c340809f0176183a04fc44508ee0aa4193409b8da215aa018c0310671022e1d68608806300c4034c249049616aa018c2bf00620e2c30780bb05ed00d604f8340806316ac05d80310d4a1822018c0bb07160afc03480350b8e1c9c0f381e9070e00c410e80e7020d01a605d838b057e01a42e3816d06120c7a034c4470d01004609e854b002203dc2cd8589023e14a4056815b01790046008858880530e4401440118116167403482370252163c10a85290022026c2d284930729026e045859d0252163c10a852905d60046008858b0b3602f40aa827b0a95022e2c4815501160be404d84930b49026e04583450b360d34294854b015a00442c582f900d208dc094858f0b2211d408285a1049e096c13180890b1a1a5c0ec82a305c20a12045c08b0ad204a42c782130b11022e04d859b027a152c0af85290b4202b415f81710b1202f4097861f01be0bf4045415f8252163c10a8588827b05542c4409b80d208dc04d872f0d01026e2a5832b057e01a411b81290b1e00442c5859109e6162410a8395013614a2045c0c1057501a60348588800b0be40d38599000a096a034c5a101ee166c09e80bd02aa152c056815b057e04a42c7859109e601a41ff832280d30de409780ad0d2e0a8415180e501fe029c30f808b00d210cc25883d3095e128c0af805a82b719a434b415583a204a42c7872f0d4502f62cd81290b1e091c2c884f30b4202f42ca869d02b61c3400580a30a9607d40c684470d4502f62d080110b16166c15f833f017a032c0aa40bd874604a42c782470022162c05e870f0e710cfe094858f02e20c8e109856882e300442c583f90b2213cc05783d502e21044065851101ae0e3c1278485091e16920aac02f0b3904f6294811f825208542c740f782aa0d541918589023e1da411081290b1e0dac1a5813d05d603dc351411f86aa0884191811f06960d0c26a409b842615a404d85a1025e1c840b8409b860a0cfc04d417187fe11640bc83d50bde077415984cd02e2127c0ed81b502be080410481f086ab162424985a505d704a4175858e86471624094858f02fe124c2d282eb848e0ee2090c3050137026c38482070241055608f815484a70c141868322837f094c0ff4129825216343b3835482ab0bac2ca412989320e8c1da84750b4213540e281290b360bac0b5817f0b2904a606c80110b1609e409481bf002e0fcc2ca815500c615a21aac4950b4a12641d18020866f107c24442eb85d616343b38738863f0c9c01a81f485d70bac29482bf0b120d542ce831f066d0d56008858b01961b5c00185a5017a163a19bc30d012d0bae2c482bf05d60c7e24985a5017a12642c742eb830a0ec2122c2fd071e0dfa015c465073d0096012802b031507b622c83f90c050046008820b0b11052620186fe82430c141a2812080db09140a4835080231cbc1d9859b0dbe16241d9859b0b1e0edc1da859503c6119c22783c103da004410785288023165418f806d0a960374020835905d6004410687570ad2028c35a42eb88ce078c17583ba8083078c233844f0ed2106c020801103e61d6218fc4670b2a0c7c00a8499061a0cda18fc1e308ce113c1e081ed83da0d54175831f0b420c9c1fe873687771c2426a43b9823e00821dbc5890766166c2c783b703e612643b4817f0ddd0ede24c8394876b12542d243b38b12083c09443a3866a13521aac11f03da0e8c2c44121856e0aec2ee812106a9) (q (ReplayFast.packedGroup 6 0xdfc067827d0396185c15e835b072d018604c8269049e11d42f684ff0bb2170c0ec85fd00a60d441be843f08ca00842fc86090d96043c02c810105ea000c00585f080a70cd4304402d88ea01bc030862700a600b2030c311044211d4037800d00a601b409485f905ea04f2029c1c508ea01bc23e402d88ea01bc3a280d8801b0cd423e4001817a188c24c802d000215f424c800d0ada018403a8577092a00643428053008205ac122857e80eb078c3b4813503e60c72030c499000215f4186857f08ae05fc2bb800d0ada160c01683c30666125400c84110d0a01042338245091100b624a8074801b1264000857d001a0c340c2857f0dae149a006c0010afa126414680b70a4e09440ec8769092a1b2c00c86850afe014c0064001817a0004121856f0046149c24a80190afe1194107856d08b20764128849903fe0c04060806109bd000600884ef0ae6092c00180010aee002c2c14001848615bc05a847308e210c41258003017a0e0417f84570046149c27785730b06083c2b68251019e07fc0fe80cd015e05f4083874905a60b8c032800101620a8c0b4802c815f0afc05740b5848615bc05e838105fe115c0118527016a0afc2c1820f0ada076421c83c3015d02d612580b5000502f61238570816b15dc2c184ef0ae6002a03ac0190d0a01d2057c4df015e0cd437c8571092a077c00c40af8aee124c00c8285010b12642b8407582060362023c3c10786060201cc335017900662e0801900ea011c01c862f016a198a023c651016e12643b481850d0a1c9c18e4039807200663008019042a151a01cc0110cc600e432880230a8e126417a81ef0b0e071c0b2820f0bae0ffc11086a7031e03e40238151059900e601c80758032151a01cc353093200cc0154003807209e4073800303221572024c40b059100e62a98049007212642a940398022158c01c83c307e2154c001855d05be11d4196805300ea157c36883d10ab215342a4829502fe090c194820d0aa202dc2a786d70a4901d62b180390006157415f80150726157c00886d10a9a1524106854f05ae085c292405387260c3408f8014809312542b340398aa6126424a86850ace134c06c40038a9a000c2a7815d000604cc2a74003800604b401c856307fe01240298567092a154c12082590a9a19bc00883c10cf5014e09680030a9a11e41218110809308c4103856706ce157a014c02905c500e601c80230292152201cc11b0aa5000e00182370a9a1bec24a8567004614941c08363048e154409680530a9e116412881d903fa07fc03a832104ea158c0d482170a92071c02481650d5612640c781090071014e001854d02661bea01ec4710a69000e09d85530aa205342b3801102be153c2a6856308a61554001808502c600f410a8524807b05941ff82570186014c057803c82c7084c2a4415f8a9a04ec0aec20b0aa505360968475022104ee0968381092a159c088c0d902220082096c12d0aa6126409d41498e2a149209dc12d0aa612542b380230a4a158c0ea83f3066a07142ac82f5025104ce011820f0a4904b62a685630022084c368854882371524109854c82230d940ea40a5814a0b02085c34906a20d0c1ab401980321944172839d0b0d006608580190ace04bc09686850c021da435185c0821700440858662821b031405280de821717040f7858705ca194400c856702ca0ffc1eb82950e42042c317875b060e11dc35283a10376028c1a285d70d5a037a085c1ef0b0e05941ff80530c3a015c0a480e3080208a4300820b0bad033e06781be820f05ec0b9856c8207071426f40b3803a02ca054c30301520c5a070c5c30b9a008c29640b38036004c059850e81af0f0c08340c781960382037c4650735014e0298704809f11640bc83f903ba0094081806f031608240d7804f03e2035c10081db021501be0bc81dd02c6057424f84cd00de10a40fd83df01960aca037c15d02f207740b1849f036a042c10080c7026e0724037410b836a131c2668023086a07641ef82b30a221214088825e820705e402b810306c20ba42d7816301ae07240e184a30216053a002c231034e0be415b871b0009036e10a860c81ab02dc129405d892a17640e7823a8077094408d402b84420bd43b480b706d60d2c384813b074d009e19a81c5025100961ea85bd07f21af412783d5004a08542fe82510bce090c0f283470475009606a802502f20fe422c81f70d7a12f41ea83e10182032c1578655004e008c12a802b0c99009e06a802507aa05e41fc86bd049e07b42fe80db010a01742f3402582f20fe422c81dd0d7a12f43a081ed07c200ec06580c70796009c0d68025021a0aca012c4cd09a2127c1638025026504360bc84bd06c2004206dc17907f2116421a83c30cc610a410083e1049e030406582af0caa166423281a701b5009e1748027037103561ea8542817b0d0c1a740bb844203e40c940598096151c24a853101aa14ac30286a28097035423a84810a76071405e806d0a620d2c1658475009614b423380bb0912123429b841902fe01a429e8675041a016205ec53b038a11d4144841f0912123c233825b0a5a14c4025c4950a8e02f424c804a817b12642a1853b092a151c13c84e90a6614ac1258525001614dc05e8221024a0b2a05ec543002214c424a85470932012c295824b04861494086852e8097) (ReplayFast.packedGroup 6 0x1400c805908360904077800300220d6c00b817f057213dc2de85a90b6216e41fe83ab0b4e008c14c829f004e08442b540278cf6015c052828a80470f441eb804701ed005e006833508ee000420d83ad05020daa007c09b0b7900060028037000a0064006802b00020cd41a1847706160dc41928003001e00e418682f9002e03b424a80ad0045003e06e80030902044c007814b002e03b40388495015a0be4011c70d0be1000601580dd001a11dc19a832500061204002801908a60d6c017801701da125418d85f908de00b41c78377024a0004106802701c1000617f84ff015a00040d183ff0632139401e810d004500b6015802f001a0cd4002801901da125423b8481063617e401685c305fe11bc27f8325000602b400b845306b60cbc062820d0002068c1ff86b705420a8c14584e5087100c60dd85c2805f00ac006833508ee1204002802f02fe07cc34d402f8032005c00c8495060e11dc18d85f90be20ff401685c3037608340d1402b801a0cd40028059005e0c1c0c280d500561c92017c059000a006400b849501da1a440068477066a1204008802f0002068c34e85f104420bd41a483890da203e41c6402f800a0064006833508ee00c401d8011090210941a4835103d609dc000802f00860162017c00d066a11dc01d8481006210941a881eb04ee00041a4842308420c9400180110382001400c802f06d60ad421684950662068c35d807e805f03741a88343071e114c00b80ed02160ffc3688495015a017415f802f0bda13fc2fc846f05460bfc0d981568063003419a8477090202540028019001a0cd423b803b064a012c02c80310296044c08c83710616125418d85f9005a014610685c28097003419a803b084610942108011000a00641c481cd036e0004021834b071e0d0c02580b70d35012e229849501da17e402586e30ec1012e2fc82ff057217c40a1807e8087061417a8017092a03b415385f08077001401bc019092a16aa018c0950496075c040814a805f068c35b402d80760322013c0cb007607640ff400d800a0064006812a802f12542fe400d8c2e003400b83ff09bd008e14d82a105460282010c3c507a5007e056835c802f005c002801908a6036c02c8013003a006c00f80210de2185c01b828300220594272860d0046145434e817505da00bc23e40238036007400982910ed20b640bf830d01e20bb423e80a300ae031a010c20b0c19007e30b80110da2005e26f800d84261832002c475002e0014351809d000a005c036807306bd00160088017066a185c00f804b066a0074009801b006e0a0c3b4811502720dcc23a860d0426009c26f8441054e013c006800505d9007e00b821501a5005e00b84750046115400f80530c1207140b5812906960d3c03885f70be20bc4010835e804f0074009801b017d007e0118455005a004400b86d1004e00c400e801300360bb400f83f30a0500c623a81c5075a0ce41f98450804f009c00e8013003602cc26f828f00c500b600b84750c2e071419a816b02520d2c1a7807106be193431582f1004300c4134802106f9008e0088475046203640aa81c50c12185c00e801300360a4c14782db045606ac1f78022802f005c0d381c50022182430b801d0026006c0598293051e0bd40c282ed0a2a0ff404c8231035608ac011c2ab09bd005e23a80d9002e0bc4144822105e600c40118185060211441b7835f04d20ce419b8021849e11d406c843f090e00840168011046e0fcc2e9851b0c2a179c0ec83f7056202641ad810f01d207fc0fe8225058603340bd819b053a0a5c171403188ce0412011c475002e0bcc1738031082201bc244848f06ee10fc0118371008302cc304403188ea005c17980d90442005401885fd0c1217c40cf83c30666010c2fc403188ea036400b8221002a0bcc0598043002e02cc23a82f305ce0ddc1e78307083e123c011c11d0436106c37b800e802f11d40188599091a123c21f84110832005c011808700820c4c1c4811306e202ca020c47501b20dbc1a882cb001a02cc17a845106660f0c30b402388ea00c42cc848d091e005c208846701b2008c1a882cb031a004c37880b3004a137c0e9806b00bd008e03c847500621664246848f002e1064233843f062601a41c48021009602cc011810f0672086c007c243001e03ca00bc419082210fc23a80d9002e0dbc02985fd0bf20d441e183f10c12107408781130666021c2f8809302b100c623a80d9006201ec03a805306a204940a2806900a217dc304806100810146001804b08ea03642fe83f1078611542f68089049e0c4405680af04d6038406f80e5019600b42fc841105f20f742f881f900a20b82057c47501b219b42d58011041a0cc203ac03100f611d406c80750046016417a8301028a11441a882cb031a00341fb80af0cda119c06b8616815f006c00e84750c1a0794121819d01e901d60188075030a051408a835080eb00c403d847501b202cc165806900820ce4030c41b045e0f3a020c4750cda0ce420d817f060e0104126403188ea018419c841b0ed206141a881170296040401883cf0165018623a80d900c2008c02c82f508a201d419a809987e6185a03ac47501b20184011805906020dbc17a8451013209a4127848306a204941be8195027e121c0d48003005a004411f82ff07e6174c28d85e703b2))) (q (ReplayFast.packedGroup 5 0x1b4a003c00b004e00340088025057e00842988001015a0de427f85ab08aa0fc409785ed030e083437a86970b860a8415180e5024e02a418b8375086e00a424f82d102c205ec0034029895a136c02d839901220eba012c027005100860058217004e16aa00ac6a5087a0b741934009800200541d48009007e00d41e7400b80160214000400b800200340058011093200842d5833902ca0ffc34286090da2139418380390076007400c824f007e17e4365803080471cb430440218bda13fc0b283ff01ba1a142d58025015a1bd41bc86b70bf20a840048023046e0c6c010803d0076006401f8040807b04bc0cc802e80471a1424086090da20d9401e401d80720072005c0270a6216ac0058339016e068c00683ff0db21822005c00d000214c4014858f034616ac005820f0b85002e1bc83ff0bda13fc00582cf01520ffc368802307ad00a62d580258d0a08ca011c2a107fe02e42f885ed09fe19ec38083c1005217e40128120803700ec1028426801b16f4008801b0bfa008c029801b0bfa1a1435186170706193410585d30026185428d804f0019009620880250075011622c80cb0401006e13c801a807b00ec00c401d8076012200dc0270bf9004e02c8023007600e4342801900260d942404013804600ec01c86850092011401e801302b6006c00e814100ee0234102818280b3008c01c8685007609fc02440578ed6183a029c2130b05012e10984de80070924001401989120062024c48b0031011e1368018808b099c00c404384e2006201fc3a5003100f613280188077011400c403984620062004c4650031001e003800880570de40154037879201f2019c1d3009100be07d80ff00ce03aa015c0ad025e03fa013c4990001008e2498000802f053c16984a303360784116400d842a150a002c3850005000600b8005001a11dc19a80010d4600ac0134005801a0cd4110800506860da2002c005004608440004023801a11dc19a80010d46005c2db80010442003423b83350d46005c01180590056000c016802f0b4e032c06f812501060d42017c001001a11dc19a86a30b7100b605685b6800b008c00b800d08ee0cd400086a3002200140178376800b001400c802300b2003419a8001002211dc35180170b6e0afc015800308a60e3c2de802d007e0a1c10180ad09ae16e42b5800f05460bfc3808156805f003c05d402d8e6616e2015c00d066a11dc06880008047003423b833500020344001800d08ee0cd400086a3028e005c01140278006008e2d684f70b7a0ce400585b0802f00040068335002e051c0c283ac802f005c0068335061a00cc04b4017801a0cd423b80010d46) (q (ReplayFast.packedGroup 4 0x1c00580030b4e14ac09785ad09ee01340b08169001216a41208057067200b41bc86b904f602a41ba80e5024e003e24f80288013003400084550016001c001852b07e201340b4816107860f442d385ad09ee095c00785b700ae001c00680010016000c27b85ad0a5611541f883c307a201340b081690b4e095c00785b7052a005423f860d060e002200ac68508fe183400a83a101460d1439485b8801f08f40978379005602b4150801f005e10bc0328037002d000e001860f000a1832005c007042a003c10c80078002009c003800b0b56008401d80390d0a007400c812304ee006c17d860900f608341b2823b04e90086013800d0022009400385f10042000400585310d720ce4097802306b2022a011c5ab0a62008c02883fd078601340b0830506360fd422a85ed03b200c405180e501be015409b809f05c100c61e182ef07a1001e013800b004214c4003803b00721a1400e80330032093c09180870086011c0de85c30bb20cf40ec86cb0bf1001e01385ab001608340138011004a0afc0108531000216ac00580070672008c18d8237030e170c01a85f903e600c201ac455001a0fc412b81d9078604bc2f684ff019603243948045021a038c04f80ab02f604c424d8065011e132c01a837b054a054a01ac12f01fa088c0d240318c76) (ReplayFast.packedGroup 2 0x424980110006004c00340038006001c000800d0da21a1410586a306e60014004812f042615cc277856d09be0d6c1c1804d01da05840b480ad0dea1ae409380e5014e003a004c2790629001634286a3000a012a001c633000e15ac108800d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2196008 : (runProg 5 (evenMask 217) (s2196008,get4 s2196008 0) p2196008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  intro h26 h28 h44 h58 h60 h64 h92 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2196008 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1365 u28 28) u155 155),Z2663,Z4078⟩,⟨(R u71 Z330 71),(R u92 Z1644 92),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R u71 Z330 71)⟩,⟨Z681,(R u57 Z2070 57),Z3910,Z681⟩,⟨Z952,Z2359,Z3992,Z952⟩⟩,⟨⟨Z35,Z1447,(R u120 (R u118 Z2889 118) 120),Z4103⟩,⟨Z436,Z1729,Z3320,Z436⟩,⟨(R u71 Z749 71),(R Z2164 u122 122),Z3930,(R u71 Z749 71)⟩,⟨Z1077,Z2414,(R (R Z4011 u86 86) u114 114),Z1077⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z1530 126),(R u121 Z2938 121),Z4122⟩,⟨Z493,Z1822,Z3443,Z493⟩,⟨Z799,Z2222,Z3953,Z799⟩,⟨Z1182,Z2488,(R Z4033 u26 26),Z1182⟩⟩,⟨⟨Z186,Z1580,(R u57 Z3015 57),(R Z4153 u114 114)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u7 Z1962 7) 37),Z3823,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z871,(R u37 Z2294 37),Z3973,Z871⟩,⟨(R u57 Z1254 57),(R Z2619 u179 179),Z4056,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1393,Z2683,Z4083⟩,⟨Z334,(R u37 (R u1 Z1677 1) 37),(R Z3258 u128 128),Z334⟩,⟨(R u7 Z710 7),(R u121 Z2100 121),Z3915,(R u7 Z710 7)⟩,⟨(R (R Z992 u28 28) u148 148),(R u126 Z2371 126),(R (R Z3999 u26 26) u86 86),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1470 u157 157),(R u57 Z2920 57),Z4107⟩,⟨Z447,Z1753,Z3328,Z447⟩,⟨Z761,(R Z2169 u122 122),(R Z3941 u86 86),Z761⟩,⟨Z1129,Z2432,(R Z4018 u26 26),Z1129⟩⟩,⟨⟨Z152,(R u126 Z1542 126),(R u121 Z2942 121),Z4132⟩,⟨Z500,Z1867,Z3613,Z500⟩,⟨Z804,Z2254,Z3960,Z804⟩,⟨Z1194,(R u57 Z2499 57),Z4039,Z1194⟩⟩,⟨⟨(R Z270 u5 5),Z1589,(R u121 Z3039 121),(R Z270 u5 5)⟩,⟨Z599,(R u101 (R u71 Z1988 71) 101),Z3895,Z599⟩,⟨Z883,(R u101 Z2310 101),(R Z3980 u86 86),Z883⟩,⟨(R u121 Z1271 121),Z2644,Z4060,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1425 92),Z2806,Z4089⟩,⟨(R u7 Z341 7),(R u101 (R u65 Z1703 65) 101),(R Z3262 u128 128),(R u7 Z341 7)⟩,⟨(R u7 Z725 7),Z2117,Z3920,(R u7 Z725 7)⟩,⟨(R u92 Z1001 92),Z2383,(R Z4003 u86 86),(R u92 Z1001 92)⟩⟩,⟨⟨(R u65 Z68 65),Z1495,(R u57 Z2925 57),Z4114⟩,⟨Z458,Z1773,Z3375,Z458⟩,⟨Z772,(R (R Z2194 u44 44) u171 171),Z3945,Z772⟩,⟨(R u7 Z1146 7),Z2472,(R Z4022 u26 26),(R u7 Z1146 7)⟩⟩,⟨⟨Z156,Z1554,Z2999,Z4139⟩,⟨Z515,(R u37 Z1879 37),Z3651,Z515⟩,⟨(R u65 Z843 65),Z2262,Z3964,(R u65 Z843 65)⟩,⟨(R u120 Z1226 120),(R (R (R Z2562 u54 54) u58 58) u178 178),Z4043,(R u120 Z1226 120)⟩⟩,⟨⟨(R u7 Z315 7),Z1597,(R u57 Z3123 57),(R u7 Z315 7)⟩,⟨Z628,Z2011,Z3900,Z628⟩,⟨Z919,Z2325,Z3984,Z919⟩,⟨Z1320,(R u60 Z2649 60),Z4067,Z1320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1437 92),(R u120 Z2841 120),Z4093⟩,⟨Z386,Z1724,(R u64 (R u60 Z3283 60) 64),Z386⟩,⟨(R u71 Z740 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3926,(R u71 Z740 71)⟩,⟨Z1028,Z2408,(R Z4007 u86 86),Z1028⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1502,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4118⟩,⟨Z483,Z1813,Z3386,Z483⟩,⟨Z788,Z2218,Z3949,Z788⟩,⟨(R u71 Z1167 71),(R Z2484 u128 128),(R Z4026 u26 26),(R u71 Z1167 71)⟩⟩,⟨⟨Z163,Z1566,(R u60 (R u57 Z3003 57) 60),Z4146⟩,⟨Z535,(R u101 Z1898 101),Z3670,Z535⟩,⟨(R u65 Z856 65),(R Z2274 u124 124),Z3968,(R u65 Z856 65)⟩,⟨(R u57 Z1248 57),Z2594,Z4050,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1606,(R u126 (R u121 Z3138 121) 126),(R u71 Z320 71)⟩,⟨(R Z673 u142 142),(R u120 Z2057 120),(R Z3904 u26 26),(R Z673 u142 142)⟩,⟨Z926,Z2342,Z3988,Z926⟩,⟨Z1355,(R u60 Z2656 60),Z4071,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1366 u28 28) u155 155),(R u60 Z2667 60),Z4079⟩,⟨(R u71 Z331 71),Z1659,Z3211,(R u71 Z331 71)⟩,⟨Z684,(R u57 Z2074 57),Z3912,Z684⟩,⟨Z964,(R u126 Z2361 126),(R Z3993 u114 114),Z964⟩⟩,⟨⟨(R u1 Z36 1),Z1461,(R u120 (R u118 Z2898 118) 120),Z4104⟩,⟨Z440,Z1732,Z3321,Z440⟩,⟨(R u71 Z751 71),(R Z2166 u122 122),Z3938,(R u71 Z751 71)⟩,⟨Z1088,Z2418,(R Z4012 u86 86),Z1088⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z1533 126),(R u121 Z2939 121),Z4123⟩,⟨Z496,(R (R Z1839 u44 44) u164 164),Z3469,Z496⟩,⟨Z800,Z2250,(R Z3954 u114 114),Z800⟩,⟨Z1183,(R u57 Z2490 57),Z4035,Z1183⟩⟩,⟨⟨Z187,Z1583,(R u121 Z3036 121),(R Z4157 u114 114)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u7 Z1971 7) 37),Z3854,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z876,(R Z2299 u173 173),(R Z3974 u114 114),Z876⟩,⟨(R u121 Z1265 121),Z2641,Z4057,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1421 92),(R u120 Z2692 120),Z4085⟩,⟨(R u7 Z335 7),(R u37 (R u1 Z1678 1) 37),(R Z3259 u128 128),(R u7 Z335 7)⟩,⟨(R u7 Z713 7),(R u121 Z2102 121),Z3916,(R u7 Z713 7)⟩,⟨(R (R Z994 u28 28) u148 148),(R u126 Z2374 126),(R Z4000 u86 86),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1471 u157 157),(R u57 Z2921 57),(R Z4108 u114 114)⟩,⟨Z451,(R (R Z1761 u102 102) u114 114),Z3351,Z451⟩,⟨Z769,Z2170,(R Z3942 u26 26),Z769⟩,⟨(R u7 Z1135 7),Z2434,(R Z4019 u26 26),(R u7 Z1135 7)⟩⟩,⟨⟨Z153,(R u126 Z1545 126),(R u121 Z2943 121),Z4133⟩,⟨Z503,Z1869,Z3632,Z503⟩,⟨Z805,Z2256,(R Z3961 u86 86),Z805⟩,⟨Z1196,(R u57 Z2503 57),Z4040,Z1196⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1592,(R u121 Z3040 121),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨Z605,(R u101 (R u71 Z1997 71) 101),Z3896,Z605⟩,⟨Z892,(R u101 Z2311 101),(R Z3981 u26 26),Z892⟩,⟨(R u121 Z1274 121),Z2645,Z4064,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1431 92),Z2819,Z4090⟩,⟨(R u71 Z365 71),(R u101 (R u65 Z1704 65) 101),(R u64 (R u60 Z3270 60) 64),(R u71 Z365 71)⟩,⟨(R u71 Z733 71),Z2126,Z3922,(R u71 Z733 71)⟩,⟨(R u92 Z1005 92),Z2385,(R Z4004 u86 86),(R u92 Z1005 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1496,(R u57 Z2926 57),Z4115⟩,⟨Z472,Z1787,Z3382,Z472⟩,⟨Z776,(R (R Z2195 u44 44) u171 171),Z3946,Z776⟩,⟨(R u7 Z1148 7),Z2474,(R Z4023 u26 26),(R u7 Z1148 7)⟩⟩,⟨⟨Z158,Z1559,(R u60 (R u57 Z3000 57) 60),Z4140⟩,⟨Z523,(R u37 Z1880 37),Z3661,Z523⟩,⟨(R u65 Z849 65),Z2264,Z3965,(R u65 Z849 65)⟩,⟨(R u120 Z1227 120),(R (R (R Z2563 u54 54) u58 58) u178 178),(R Z4044 u114 114),(R u120 Z1227 120)⟩⟩,⟨⟨(R u7 Z316 7),Z1598,(R u57 Z3124 57),(R u7 Z316 7)⟩,⟨(R Z646 u69 69),(R u120 Z2054 120),(R Z3901 u86 86),(R Z646 u69 69)⟩,⟨Z921,Z2329,Z3985,Z921⟩,⟨(R u92 Z1326 92),Z2650,Z4068,(R u92 Z1326 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u92 Z1443 92) u124 124),Z2850,Z4094⟩,⟨(R u65 Z415 65),Z1726,Z3317,(R u65 Z415 65)⟩,⟨(R u71 Z742 71),(R (R Z2142 u58 58) u170 170),(R Z3927 u114 114),(R u71 Z742 71)⟩,⟨Z1032,Z2409,(R Z4008 u86 86),Z1032⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1503,(R u121 Z2935 121),Z4119⟩,⟨Z485,Z1814,Z3388,Z485⟩,⟨Z791,Z2219,Z3950,Z791⟩,⟨(R u71 Z1171 71),(R Z2485 u128 128),(R Z4027 u26 26),(R u71 Z1171 71)⟩⟩,⟨⟨Z164,Z1571,(R u57 Z3012 57),(R Z4147 u114 114)⟩,⟨Z540,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3752,Z540⟩,⟨Z864,Z2276,Z3970,Z864⟩,⟨(R u57 Z1250 57),(R Z2615 u179 179),Z4052,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u64 Z1615 64),(R u121 Z3143 121),(R u71 Z321 71)⟩,⟨(R Z675 u142 142),(R Z2059 u102 102),Z3906,(R Z675 u142 142)⟩,⟨Z932,Z2344,Z3989,Z932⟩,⟨(R (R Z1362 u28 28) u155 155),Z2657,Z4072,(R (R Z1362 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u92 Z1374 92),(R u120 Z2679 120),Z4080⟩,⟨(R u71 Z332 71),(R u37 (R u1 Z1666 1) 37),Z3231,(R u71 Z332 71)⟩,⟨Z685,(R u121 Z2093 121),Z3913,Z685⟩,⟨Z966,(R u126 Z2365 126),Z3994,Z966⟩⟩,⟨⟨(R u1 Z37 1),(R Z1468 u157 157),(R u120 (R u118 Z2901 118) 120),Z4105⟩,⟨Z441,Z1734,Z3322,Z441⟩,⟨Z758,(R Z2167 u122 122),Z3939,Z758⟩,⟨(R (R Z1100 u54 54) u150 150),Z2420,(R Z4016 u86 86),(R (R Z1100 u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z1536 126),(R u121 Z2940 121),Z4130⟩,⟨Z497,Z1845,Z3505,Z497⟩,⟨Z802,Z2251,Z3955,Z802⟩,⟨Z1184,(R u57 Z2493 57),Z4037,Z1184⟩⟩,⟨⟨Z261,Z1586,(R u121 Z3037 121),Z4161⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u7 Z1973 7) 37),Z3866,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z877,(R u101 Z2304 101),Z3975,Z877⟩,⟨(R u121 Z1268 121),Z2642,Z4058,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u92 Z1422 92),(R u37 Z2716 37),Z4086⟩,⟨(R u7 Z339 7),(R u101 (R u65 Z1692 65) 101),(R Z3260 u128 128),(R u7 Z339 7)⟩,⟨(R u7 Z716 7),(R u121 Z2106 121),Z3918,(R u7 Z716 7)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2377 u102 102),(R Z4001 u86 86),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R Z61 u130 130),(R Z1472 u157 157),(R u57 Z2922 57),Z4109⟩,⟨Z453,(R (R Z1763 u102 102) u114 114),Z3352,Z453⟩,⟨Z770,(R (R Z2191 u44 44) u171 171),Z3943,Z770⟩,⟨(R u7 Z1137 7),Z2435,(R Z4020 u26 26),(R u7 Z1137 7)⟩⟩,⟨⟨Z154,(R Z1547 u86 86),(R u121 Z2944 121),(R Z4134 u114 114)⟩,⟨Z509,Z1870,Z3644,Z509⟩,⟨(R u1 Z814 1),Z2258,(R Z3962 u26 26),(R u1 Z814 1)⟩,⟨(R u120 Z1215 120),(R u121 Z2529 121),Z4041,(R u120 Z1215 120)⟩⟩,⟨⟨(R u7 Z304 7),Z1594,(R u121 Z3041 121),(R u7 Z304 7)⟩,⟨Z609,(R u101 (R u71 Z1999 71) 101),Z3898,Z609⟩,⟨Z904,(R u101 Z2313 101),Z3982,Z904⟩,⟨(R u121 Z1276 121),Z2646,Z4065,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1432 92),(R u120 Z2837 120),(R Z4091 u114 114)⟩,⟨(R u71 Z368 71),Z1712,(R u64 (R u60 Z3271 60) 64),(R u71 Z368 71)⟩,⟨(R u71 Z736 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3924,(R u71 Z736 71)⟩,⟨(R u92 Z1013 92),Z2392,(R Z4005 u86 86),(R u92 Z1013 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1498,(R u57 Z2927 57),Z4116⟩,⟨Z476,Z1788,Z3384,Z476⟩,⟨Z777,Z2201,Z3947,Z777⟩,⟨(R u7 Z1149 7),Z2479,(R Z4024 u26 26),(R u7 Z1149 7)⟩⟩,⟨⟨Z159,Z1560,(R u60 (R u57 Z3001 57) 60),(R Z4141 u114 114)⟩,⟨Z526,(R u37 (R Z1888 u5 5) 37),Z3663,Z526⟩,⟨(R u65 Z853 65),Z2267,Z3966,(R u65 Z853 65)⟩,⟨(R u120 Z1228 120),(R (R Z2565 u58 58) u178 178),Z4045,(R u120 Z1228 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1600,(R u126 (R u121 Z3132 121) 126),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z647 u69 69),Z2055,(R Z3902 u86 86),(R Z647 u69 69)⟩,⟨Z922,Z2330,Z3986,Z922⟩,⟨(R Z1339 u122 122),Z2651,Z4069,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u92 Z1445 92) u124 124),(R u120 (R u118 Z2886 118) 120),Z4101⟩,⟨(R u65 Z418 65),Z1727,Z3318,(R u65 Z418 65)⟩,⟨(R u71 Z745 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3928 u114 114),(R u71 Z745 71)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z2411,(R Z4009 u86 86),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1508,(R u121 Z2936 121),(R Z4120 u114 114)⟩,⟨Z486,Z1817,Z3390,Z486⟩,⟨Z794,Z2220,Z3951,Z794⟩,⟨(R u71 Z1172 71),(R Z2486 u128 128),(R (R Z4028 u26 26) u114 114),(R u71 Z1172 71)⟩⟩,⟨⟨Z182,Z1572,(R u57 Z3013 57),Z4148⟩,⟨Z546,(R u37 Z1912 37),Z3754,Z546⟩,⟨Z865,(R u37 Z2278 37),Z3971,Z865⟩,⟨(R u57 Z1251 57),(R Z2616 u179 179),Z4053,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1627 u28 28) u160 160),(R u121 Z3144 121),(R u71 Z327 71)⟩,⟨(R Z676 u142 142),Z2064,Z3908,(R Z676 u142 142)⟩,⟨Z935,Z2347,Z3990,Z935⟩,⟨(R (R Z1363 u28 28) u155 155),(R u60 Z2661 60),(R Z4073 u114 114),(R (R Z1363 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1379,(R u120 Z2680 120),Z4082⟩,⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1672 1) 37),Z3255,(R u71 (R Z333 u69 69) 71)⟩,⟨Z704,(R u121 Z2096 121),Z3914,Z704⟩,⟨Z970,(R u126 Z2367 126),Z3998,Z970⟩⟩,⟨⟨(R u1 Z38 1),(R Z1469 u157 157),(R (R u120 Z2910 120) u128 128),Z4106⟩,⟨Z444,Z1735,Z3327,Z444⟩,⟨Z759,(R Z2168 u122 122),Z3940,Z759⟩,⟨(R (R Z1102 u54 54) u150 150),Z2430,(R Z4017 u26 26),(R (R Z1102 u54 54) u150 150)⟩⟩,⟨⟨Z141,(R u126 Z1539 126),(R u121 Z2941 121),Z4131⟩,⟨Z499,Z1865,Z3608,Z499⟩,⟨Z803,Z2253,Z3959,Z803⟩,⟨Z1193,(R u57 Z2497 57),Z4038,Z1193⟩⟩,⟨⟨Z264,Z1588,(R u121 Z3038 121),Z264⟩,⟨(R u92 Z591 92),(R u37 (R u7 Z1974 7) 37),Z3868,(R u92 Z591 92)⟩,⟨Z880,(R u101 Z2307 101),Z3979,Z880⟩,⟨(R u121 Z1270 121),Z2643,(R Z4059 u114 114),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1423 92),(R (R Z2722 u54 54) u181 181),Z4088⟩,⟨(R u7 Z340 7),(R u101 (R u65 Z1698 65) 101),(R Z3261 u128 128),(R u7 Z340 7)⟩,⟨(R u7 Z722 7),Z2112,Z3919,(R u7 Z722 7)⟩,⟨(R (R Z996 u28 28) u148 148),Z2382,(R Z4002 u86 86),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),Z1476,(R u57 Z2924 57),Z4113⟩,⟨Z455,Z1765,Z3353,Z455⟩,⟨Z771,(R (R Z2193 u44 44) u171 171),Z3944,Z771⟩,⟨(R u7 Z1139 7),(R (R Z2457 u44 44) u176 176),(R Z4021 u26 26),(R u7 Z1139 7)⟩⟩,⟨⟨Z155,Z1553,(R (R u121 Z2945 121) u122 122),Z4135⟩,⟨Z512,(R u37 Z1873 37),Z3645,Z512⟩,⟨(R Z833 u145 145),Z2260,Z3963,(R Z833 u145 145)⟩,⟨(R u120 Z1217 120),(R (R Z2537 u114 114) u117 117),Z4042,(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z306 7),Z1595,(R u57 Z3118 57),(R u7 Z306 7)⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z2000 71) 101),Z3899,(R Z621 u5 5)⟩,⟨Z917,(R u101 Z2316 101),Z3983,Z917⟩,⟨(R u92 Z1315 92),Z2647,Z4066,(R u92 Z1315 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1434 92),(R u120 Z2839 120),(R Z4092 u114 114)⟩,⟨(R u71 Z369 71),Z1723,(R u64 Z3274 64),(R u71 Z369 71)⟩,⟨(R u71 Z739 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3925,(R u71 Z739 71)⟩,⟨Z1027,Z2406,(R Z4006 u86 86),Z1027⟩⟩,⟨⟨Z88,Z1500,(R u57 Z2928 57),Z4117⟩,⟨Z482,Z1799,Z3385,Z482⟩,⟨Z780,Z2217,Z3948,Z780⟩,⟨(R u71 Z1161 71),(R Z2482 u128 128),(R Z4025 u26 26),(R u71 Z1161 71)⟩⟩,⟨⟨Z161,Z1565,(R u60 (R u57 Z3002 57) 60),Z4142⟩,⟨Z529,(R u101 Z1895 101),Z3665,Z529⟩,⟨(R u65 Z854 65),(R Z2273 u124 124),Z3967,(R u65 Z854 65)⟩,⟨(R Z1229 u86 86),(R (R (R Z2567 u54 54) u58 58) u178 178),Z4049,(R Z1229 u86 86)⟩⟩,⟨⟨(R u71 Z319 71),Z1604,(R u126 (R u121 Z3137 121) 126),(R u71 Z319 71)⟩,⟨Z652,(R u120 Z2056 120),(R Z3903 u26 26),Z652⟩,⟨Z924,Z2336,Z3987,Z924⟩,⟨Z1341,(R u60 Z2655 60),Z4070,Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u92 Z1446 92) u124 124),(R u120 (R u118 Z2888 118) 120),Z4102⟩,⟨(R u65 Z424 65),Z1728,Z3319,(R u65 Z424 65)⟩,⟨(R u71 Z748 71),Z2144,Z3929,(R u71 Z748 71)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),Z2412,(R Z4010 u86 86),(R (R (R Z1073 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1514,(R u121 Z2937 121),(R Z4121 u114 114)⟩,⟨Z487,Z1818,Z3424,Z487⟩,⟨Z797,Z2221,Z3952,Z797⟩,⟨(R u71 Z1175 71),(R Z2487 u128 128),(R Z4029 u26 26),(R u71 Z1175 71)⟩⟩,⟨⟨Z184,Z1577,(R u57 Z3014 57),Z4152⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1958,Z3756,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z868,(R u37 Z2285 37),Z3972,Z868⟩,⟨(R u57 Z1253 57),(R Z2618 u179 179),Z4055,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1633 92),(R u126 (R u118 Z3204 118) 126),(R u71 Z328 71)⟩,⟨(R Z678 u142 142),(R u57 Z2067 57),Z3909,(R Z678 u142 142)⟩,⟨Z940,(R u126 Z2358 126),Z3991,Z940⟩,⟨(R (R Z1364 u28 28) u155 155),(R u60 Z2662 60),Z4074,(R (R Z1364 u28 28) u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2196008 ok2196008)
