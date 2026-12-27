import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1576668 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 647245) (lf 3391845) (lf 9518817198302440767492)) (node (lf 117108525703317) (lf 6510321693) (lf 1409091) (lf 117108525703317)) (node (lf 11208532131) (lf 136904835899561) (lf 11208532131) (lf 11208532131)) (node (lf 104465887019158) (lf 3547567) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 11074084997) (lf 909391) (lf 3539313) (lf 11074084997)) (node (lf 118209782145171) (lf 53332555800657) (lf 131953610063926) (lf 118209782145171)) (node (lf 8412490009117514285188) (lf 1080994217999302828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1432179319744348190) (lf 3408169) (lf 1432179319744348190) (lf 1432179319744348190))) (node (node (lf 40134926016521) (lf 51132995510293) (lf 1523719) (lf 40134926016521)) (node (lf 87971199090824) (lf 1603340847951945796) (lf 12885549120) (lf 87971199090824)) (node (lf 89464347826477860678565896) (lf 1859795) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1859779) (lf 3522881) (lf 1859779) (lf 1859779))) (node (node (lf 1140957193) (lf 122060220711062) (lf 131951596797976) (lf 1140957193)) (node (lf 14966579351) (lf 57731273498697) (lf 123159530176596) (lf 14966579351)) (node (lf 132503030849709) (lf 140203706269886) (lf 132503030849709) (lf 132503030849709)) (node (lf 1646665) (lf 3473749) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1204359) (lf 1925325) (lf 3539301) (lf 1204359)) (node (lf 10537312389) (lf 123709890928797) (lf 14228488276) (lf 10537312389)) (node (lf 15235080355) (lf 136904835670185) (lf 15235080355) (lf 15235080355)) (node (lf 35737953558553) (lf 3195149) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 13221798021) (lf 1712209) (lf 3219847) (lf 13221798021)) (node (lf 1253401) (lf 12986944728738600452128) (lf 13423296584) (lf 1253401)) (node (lf 30239724216359) (lf 140203773452463) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 3178801) (lf 1581121) (lf 1581121))) (node (node (lf 110512261177481) (lf 120960574963908) (lf 15033491552) (lf 110512261177481)) (node (lf 10478164982626875768844) (lf 1062977070778040516) (lf 17047224384) (lf 10478164982626875768844)) (node (lf 1044931881915941000) (lf 17181909224) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 55531042054213) (lf 3375433) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1543675923) (lf 53332287348761) (lf 105563585773596) (lf 1543675923)) (node (lf 53330676293663) (lf 57731273269289) (lf 17047617648) (lf 53330676293663)) (node (lf 1466531) (lf 141303956250849) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 3408215) (lf 99135754527527676485877828) (lf 99135754527527676485877828)))) (node (node (node (lf 1597603) (lf 5167947789) (lf 3506535) (lf 1597603)) (node (lf 1237015) (lf 140202833862871) (lf 15436447846) (lf 1237015)) (node (lf 1315073083908046852) (lf 15772442795) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1532061) (lf 3326223) (lf 1532061) (lf 1532061))) (node (node (lf 1122439) (lf 62128917192721) (lf 3441021) (lf 1122439)) (node (lf 84626873552489231146975240) (lf 15504023779) (lf 14362820694) (lf 84626873552489231146975240)) (node (lf 100617059377319) (lf 62129722695761) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047669792) (lf 3506487) (lf 1441187619047669792) (lf 1441187619047669792))) (node (node (lf 647185) (lf 1761367) (lf 12483493912) (lf 647185)) (node (lf 8117288054694580748428) (lf 1892455) (lf 123158724870216) (lf 8117288054694580748428)) (node (lf 4228259887) (lf 17181909224) (lf 4228259887) (lf 4228259887)) (node (lf 125908377182341) (lf 3490121) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 7748434236364146507923) (lf 48933972287513) (lf 11544100904) (lf 7748434236364146507923)) (node (lf 53330676293657) (lf 62129453998121) (lf 53330676293657) (lf 53330676293657)) (node (lf 12282388627) (lf 1157561459784024256) (lf 12282388627) (lf 12282388627)) (node (lf 128106595147973) (lf 3375457) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 1409359877) (lf 13758931085) (lf 3408241) (lf 1409359877)) (node (lf 47832447000599) (lf 9371954918371161129118) (lf 12483739702) (lf 47832447000599)) (node (lf 11342749829) (lf 7584194637) (lf 11342749829) (lf 11342749829)) (node (lf 105565599924380) (lf 3522841) (lf 105565599924380) (lf 105565599924380))) (node (node (lf 1122313) (lf 14698586323) (lf 3383707) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 15772442787) (lf 16107651184) (lf 84628054252200188107210760)) (node (lf 1384489) (lf 13577312605488242360368) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 3408193) (lf 581699) (lf 581699))) (node (node (lf 1433745) (lf 12617996333166656798742) (lf 116558433779736) (lf 1433745)) (node (lf 6375858207) (lf 1612345848116068390) (lf 15301640271) (lf 6375858207)) (node (lf 35737416572945) (lf 140754603065566) (lf 35737416572945) (lf 35737416572945)) (node (lf 98530627489893313900199942) (lf 3244363) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 46731190542357) (lf 6510321749) (lf 131952670539816) (lf 46731190542357)) (node (lf 88521223381137) (lf 136904835915977) (lf 88521223381137) (lf 88521223381137)) (node (lf 1396149973103861798) (lf 3252619) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 8560226109437932765320) (lf 3490145) (lf 8560226109437932765320) (lf 8560226109437932765320))))) (node (node (node (node (lf 1106053) (lf 181424653697090) (lf 3424613) (lf 1106053)) (node (lf 10268876933) (lf 6241820701) (lf 1597612) (lf 10268876933)) (node (lf 11476967587) (lf 136905372803273) (lf 11476967587) (lf 11476967587)) (node (lf 100617260679318) (lf 3178761) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13221568645) (lf 1712335) (lf 3252619) (lf 13221568645)) (node (lf 118209782210711) (lf 53332555735073) (lf 12886425664) (lf 118209782210711)) (node (lf 1368103) (lf 1957999) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 3424553) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 40134926082057) (lf 1531274456747122756) (lf 1523847) (lf 40134926082057)) (node (lf 87421711769747) (lf 1603340847951945764) (lf 123158187999296) (lf 87421711769747)) (node (lf 97318121824421) (lf 1859763) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893))) (node (node (lf 3288473609) (lf 53332287348821) (lf 11544002588) (lf 3288473609)) (node (lf 14966841503) (lf 57731273498665) (lf 125359358771296) (lf 14966841503)) (node (lf 132503030833297) (lf 141304358969585) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535120453641) (lf 3490133) (lf 44535120453641) (lf 44535120453641)))) (node (node (node (lf 1335431) (lf 1925339) (lf 3359079) (lf 1335431)) (node (lf 14295474325) (lf 121510330736797) (lf 14362706006) (lf 14295474325)) (node (lf 1351717) (lf 9150666052579048063144) (lf 1351717) (lf 1351717)) (node (lf 31339772715033) (lf 3162383) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 73735) (lf 62128917192781) (lf 3375485) (lf 73735)) (node (lf 13745439023113) (lf 12986944728738332016672) (lf 1523791) (lf 13745439023113)) (node (lf 56628540153895) (lf 1974385) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356162593) (lf 3359031) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 6198790635083801870468) (lf 120960574963860) (lf 15301640199) (lf 6198790635083801870468)) (node (lf 10805813403) (lf 1062977070778040484) (lf 15033983072) (lf 10805813403)) (node (lf 837765199746654370) (lf 17181909224) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 55531042086981) (lf 3408201) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10134659219) (lf 48934106505241) (lf 10469629980) (lf 10134659219)) (node (lf 35736342732825) (lf 62129454227529) (lf 35736342732825) (lf 35736342732825)) (node (lf 1466515) (lf 141303956250817) (lf 1466515) (lf 1466515)) (node (lf 99135164195684672269221896) (lf 3424599) (lf 99135164195684672269221896) (lf 99135164195684672269221896)))) (node (node (node (lf 873787397950718084) (lf 7315496973) (lf 3539303) (lf 873787397950718084)) (node (lf 30238247673875) (lf 140202699612375) (lf 16107536496) (lf 30238247673875)) (node (lf 11342749859) (lf 1071986469458690218) (lf 11342749859) (lf 11342749859)) (node (lf 1581229) (lf 3375385) (lf 1581229) (lf 1581229))) (node (node (lf 1237127) (lf 132505178546321) (lf 3473789) (lf 1237127)) (node (lf 84628054144109948558278664) (lf 15772459235) (lf 15033909344) (lf 84628054144109948558278664)) (node (lf 127005875314855) (lf 62129722499121) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047604256) (lf 3522871) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 647199) (lf 1540282755513507910) (lf 105563317338136) (lf 647199)) (node (lf 6375612447) (lf 61029808136231) (lf 14227767375) (lf 6375612447)) (node (lf 12819226791) (lf 25502253148) (lf 12819226791) (lf 12819226791)) (node (lf 8412634141899923931268) (lf 3539273) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 1220629) (lf 53332287234073) (lf 12483625000) (lf 1220629)) (node (lf 53330676293649) (lf 136904835916005) (lf 53330676293649) (lf 53330676293649)) (node (lf 11946721428) (lf 3187075) (lf 11946721428) (lf 11946721428)) (node (lf 128106595147913) (lf 3408225) (lf 128106595147913) (lf 128106595147913)))) (node (node (node (lf 4630683653) (lf 663631) (lf 3441009) (lf 4630683653)) (node (lf 100615582834835) (lf 1843297) (lf 109963377180726) (lf 100615582834835)) (node (lf 15369314469) (lf 132507057873069) (lf 15369314469) (lf 15369314469)) (node (lf 1564735) (lf 3522845) (lf 1564735) (lf 1564735))) (node (node (lf 22541666164741) (lf 14295916691) (lf 10201653272) (lf 22541666164741)) (node (lf 84628054252200188107194376) (lf 8634112179769926238370) (lf 2031802) (lf 84628054252200188107194376)) (node (lf 89464347826477860678582308) (lf 13577312604388730732592) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1614019) (lf 3440961) (lf 1614019) (lf 1614019))) (node (node (lf 1302663) (lf 122060220809414) (lf 117657945423896) (lf 1302663)) (node (lf 10805829783) (lf 1071984270166999238) (lf 16107044943) (lf 10805829783)) (node (lf 62126769446953) (lf 140754603065534) (lf 62126769446953) (lf 62126769446953)) (node (lf 7896134315035445444742) (lf 3342667) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 10537312403) (lf 53332555767837) (lf 12215222326) (lf 10537312403)) (node (lf 123705863938193) (lf 136904835915945) (lf 123705863938193) (lf 123705863938193)) (node (lf 1396149973103861782) (lf 3350935) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1044945627757707400) (lf 3514795) (lf 1044945627757707400) (lf 1044945627757707400))))) (node (node (node (node (lf 1204357) (lf 1679555) (lf 3457381) (lf 1204357)) (node (lf 117108257235077) (lf 6241755165) (lf 13423181896) (lf 117108257235077)) (node (lf 12013838499) (lf 136905372803241) (lf 12013838499) (lf 12013838499)) (node (lf 104465886920854) (lf 3293449) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 13221601413) (lf 1695943) (lf 3449251) (lf 13221601413)) (node (lf 6715326495144419672198) (lf 12986944728738600517712) (lf 1523779) (lf 6715326495144419672198)) (node (lf 30239321546787) (lf 62129856897071) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551833775) (lf 3457321) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 79791760605864921497911300) (lf 1531274456747122708) (lf 1597575) (lf 79791760605864921497911300)) (node (lf 981886983952621714) (lf 125909316706469) (lf 125357211287616) (lf 981886983952621714)) (node (lf 92919941079177) (lf 1728691) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 3178821) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 14026940553) (lf 48934106603545) (lf 100066027552796) (lf 14026940553)) (node (lf 1318945) (lf 62129454243913) (lf 131956428636256) (lf 1318945)) (node (lf 1499315) (lf 141304358969569) (lf 1499315) (lf 1499315)) (node (lf 44535120437257) (lf 3539285) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 1335443) (lf 1053962173398220994) (lf 3408231) (lf 1335443)) (node (lf 14295408773) (lf 1826911) (lf 15033794656) (lf 14295408773)) (node (lf 55528088969251) (lf 8855486620552901755048) (lf 55528088969251) (lf 55528088969251)) (node (lf 35737953443865) (lf 3211535) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 188423) (lf 62128917192777) (lf 3391869) (lf 188423)) (node (lf 18143619768329) (lf 12986944727638820388896) (lf 1695930) (lf 18143619768329)) (node (lf 56628540203047) (lf 62129856946257) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737953509409) (lf 3408183) (lf 35737953509409) (lf 35737953509409))) (node (node (lf 1155085) (lf 117112082825364) (lf 85772107743256) (lf 1155085)) (node (lf 14832345243) (lf 1044961022799544484) (lf 15301640259) (lf 14832345243)) (node (lf 1053944579064422562) (lf 2097401) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 97926090784102505085681668) (lf 3424585) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 10403111059) (lf 53332287332425) (lf 116558702215196) (lf 10403111059)) (node (lf 53328528777241) (lf 62129454227497) (lf 53328528777241) (lf 53328528777241)) (node (lf 12550856883) (lf 141303956119745) (lf 12550856883) (lf 12550856883)) (node (lf 99135754527527676485877768) (lf 3490135) (lf 99135754527527676485877768) (lf 99135754527527676485877768)))) (node (node (node (lf 1089541) (lf 14027432133) (lf 3285391) (lf 1089541)) (node (lf 30238650343447) (lf 140202699579551) (lf 2031788) (lf 30238650343447)) (node (lf 15369281699) (lf 1941613) (lf 15369281699) (lf 15369281699)) (node (lf 1581213) (lf 3408153) (lf 1581213) (lf 1581213))) (node (node (lf 1368199) (lf 8855446076609906966672) (lf 3506557) (lf 1368199)) (node (lf 84628054252200188107210772) (lf 15369789603) (lf 15302344804) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 13577312605488510992464) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187618644951072) (lf 3277119) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 647215) (lf 1540282755513507862) (lf 109961363914776) (lf 647215)) (node (lf 4228112411) (lf 1612349146718330950) (lf 14362001487) (lf 4228112411)) (node (lf 1450033) (lf 141304358887615) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 3162443) (lf 1630279) (lf 1630279))) (node (node (lf 15944596496403) (lf 14967087323) (lf 11274936360) (lf 15944596496403)) (node (lf 88521357631641) (lf 128108608659657) (lf 88521357631641) (lf 88521357631641)) (node (lf 1499191) (lf 3195139) (lf 1499191) (lf 1499191)) (node (lf 1044949476249747652) (lf 3440993) (lf 1044949476249747652) (lf 1044949476249747652)))) (node (node (node (lf 4630814725) (lf 647239) (lf 3457393) (lf 4630814725)) (node (lf 118209782161559) (lf 53332690051153) (lf 123157516910646) (lf 118209782161559)) (node (lf 15369347237) (lf 132507057627309) (lf 15369347237) (lf 15369347237)) (node (lf 35738356211759) (lf 3309861) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 40133852209157) (lf 14698602707) (lf 1409031) (lf 40133852209157)) (node (lf 84122707067016) (lf 1876069) (lf 2080954) (lf 84122707067016)) (node (lf 89464347826474012186542088) (lf 141303419363565) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630403) (lf 3473729) (lf 1630403) (lf 1630403))) (node (node (lf 927837191354318982) (lf 122060220809366) (lf 123155503644696) (lf 927837191354318982)) (node (lf 10671579287) (lf 1908841) (lf 2031695) (lf 10671579287)) (node (lf 62126769446929) (lf 140754602934462) (lf 62126769446929) (lf 62126769446929)) (node (lf 8486430125394151096454) (lf 3391829) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 117108525670547) (lf 6510321741) (lf 1523884) (lf 117108525670547)) (node (lf 1335331) (lf 136905372803301) (lf 1335331) (lf 1335331)) (node (lf 1396146674501730326) (lf 3449251) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1044949476249747592) (lf 3539297) (lf 1044949476249747592) (lf 1044949476249747592))))) (node (node (node (node (lf 1597573) (lf 1794253) (lf 3506533) (lf 1597573)) (node (lf 14295441557) (lf 121510733455517) (lf 1695916) (lf 14295441557)) (node (lf 15235063971) (lf 132506789159081) (lf 15235063971) (lf 15235063971)) (node (lf 35737953558569) (lf 3178765) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 13221666949) (lf 1827023) (lf 3187075) (lf 13221666949)) (node (lf 7895918115861830975622) (lf 12986944728738600517664) (lf 1597626) (lf 7895918115861830975622)) (node (lf 56627600613411) (lf 140203773485287) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200551833759) (lf 3522857) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 110511187435657) (lf 12544200349672429617172) (lf 1695879) (lf 110511187435657)) (node (lf 10478164982626875818004) (lf 128108474179749) (lf 131954281152576) (lf 10478164982626875818004)) (node (lf 128104447402149) (lf 15168323762) (lf 128104447402149) (lf 128104447402149)) (node (lf 55530505183301) (lf 3211591) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 7674638256168252833928) (lf 53332287348809) (lf 12483526684) (lf 7674638256168252833928)) (node (lf 53328528793625) (lf 62129454243881) (lf 17047519332) (lf 53328528793625)) (node (lf 1532083) (lf 141304358969537) (lf 1532083) (lf 1532083)) (node (lf 48933166948361) (lf 3359063) (lf 48933166948361) (lf 48933166948361)))) (node (node (node (lf 1597587) (lf 6241755205) (lf 3457383) (lf 1597587)) (node (lf 7822122132367603810436) (lf 53332690001951) (lf 15302230116) (lf 7822122132367603810436)) (node (lf 55528088969221) (lf 16040943843) (lf 55528088969221) (lf 55528088969221)) (node (lf 1532077) (lf 3260687) (lf 1532077) (lf 1532077))) (node (node (lf 581639) (lf 62127843385361) (lf 3416479) (lf 581639)) (node (lf 48929945329673) (lf 1153045214430625952) (lf 14228602964) (lf 48929945329673)) (node (lf 100616656707747) (lf 62129856946225) (lf 100616656707747) (lf 100616656707747)) (node (lf 1441187619047669808) (lf 3473719) (lf 1441187619047669808) (lf 1441187619047669808))) (node (node (lf 1207006482650996740) (lf 120960574849172) (lf 11543969816) (lf 1207006482650996740)) (node (lf 14832378013) (lf 1062975421309026468) (lf 13422420040) (lf 14832378013)) (node (lf 8707655931444491223180) (lf 2040040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125908377215173) (lf 3457353) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 14161207443) (lf 53332287332377) (lf 123155772080156) (lf 14161207443)) (node (lf 53330676293661) (lf 57731139051561) (lf 53330676293661) (lf 53330676293661)) (node (lf 12282388643) (lf 1157564758318907584) (lf 12282388643) (lf 12282388643)) (node (lf 99135754527527676485861384) (lf 3318163) (lf 99135754527527676485861384) (lf 99135754527527676485861384)))) (node (node (node (lf 872488965) (lf 14832738501) (lf 3375473) (lf 872488965)) (node (lf 47830836387863) (lf 8265145767599913156766) (lf 2080940) (lf 47830836387863)) (node (lf 11611218085) (lf 7584194661) (lf 11611218085) (lf 11611218085)) (node (lf 1417373) (lf 3424537) (lf 1417373) (lf 1417373))) (node (node (lf 1630343) (lf 14430150867) (lf 3539325) (lf 1630343)) (node (lf 84628054252196339615170568) (lf 15772475619) (lf 15436562534) (lf 84628054252196339615170568)) (node (lf 8486285992611741450374) (lf 13577312605488510992432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 3375425) (lf 565315) (lf 565315))) (node (node (lf 9961593105864873607174) (lf 1540279456911376406) (lf 10201194520) (lf 9961593105864873607174)) (node (lf 4228112407) (lf 1612349146718330918) (lf 15033172047) (lf 4228112407)) (node (lf 62126769446959) (lf 141304358756543) (lf 62126769446959) (lf 62126769446959)) (node (lf 56630687899719) (lf 3195211) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 46730922074131) (lf 1810525) (lf 123156577386536) (lf 46730922074131)) (node (lf 123705863954589) (lf 136905372803303) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638307581975) (lf 3227907) (lf 34638307581975) (lf 34638307581975)) (node (lf 936859236700815496) (lf 3473761) (lf 936859236700815496) (lf 936859236700815496)))) (node (node (node (lf 10000343173) (lf 778319) (lf 3482023) (lf 10000343173)) (node (lf 100615985488019) (lf 53332690051105) (lf 125356540198966) (lf 100615985488019)) (node (lf 15369281669) (lf 1080994218402152620) (lf 15369281669) (lf 15369281669)) (node (lf 35738356211743) (lf 3375401) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 22541666230281) (lf 1744981) (lf 1409159) (lf 22541666230281)) (node (lf 87971199107208) (lf 59930162274341) (lf 109964048269376) (lf 87971199107208)) (node (lf 89464347826477860678582280) (lf 9445818464107209818288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 3506497) (lf 1728707) (lf 1728707))) (node (node (lf 1187857) (lf 118211594469526) (lf 125354526933016) (lf 1187857)) (node (lf 12819095703) (lf 62129454243941) (lf 2080847) (lf 12819095703)) (node (lf 11216124826914795094032) (lf 1153061708313116862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8486466157489704943750) (lf 3424597) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 14295408787) (lf 53332555702301) (lf 12886310976) (lf 14295408787)) (node (lf 2617548835) (lf 136904835899593) (lf 2617548835) (lf 2617548835)) (node (lf 104465887019174) (lf 3482023) (lf 104465887019174) (lf 104465887019174)) (node (lf 1044949476249731208) (lf 3375461) (lf 1044949476249731208) (lf 1044949476249731208))))))
set_option maxRecDepth 524288 in
private def p1576668 : Prog := (q (q (ReplayFast.packedGroup 6 0xc5415f814109690ffe0c48451010e14820f1c1d500720b7411481e309520bfc25a81f705ab070c16042ab869a0a761b284bc81f7056c19b832506761464115825f07fe100c1c780fa84bf110425582c1058611f4085801d089601cc0cb846701de0a041a9843707820e6c06381b281f70cec22084a509560eec2188353053a0a841518255088a035c0d9406986ce0d3200dc4af04f212a40eb82dd0882129425583c907960e3c278842304ae13ac28f8243060201a40e2801b01f611ca12dc34d047b0d9c25e40e3845a0aaa052c25f04b6038403580a48147098412f823d068a038c05142b783d20b5427883c8839b07340f440bd8a060ff2042c2b7068d008e042824d004602f2297c27304da114429784ae8a77098427b809d095e09bc228433988160ce229cc22d05e20ce2169c2ff05e612a425b822d04e6010c19c813f05a60f9a29bc5030841102e20582d487d30914129842307d10e460758245072202d229ac07f011a129a202c169080914ce08c8113094d14c6225851d822e11f20e6c1cd07ed07460b9852102d605a40e881ba882b067c07481b0848312bc23984b3097212d40ad827904820c5c2288353017e10dc072851c865f09e407884b9045a0b9415683f107fa0fcc27883c109e60b5c0d9832f06a5049e1b2834c81ab10541cb83bb0891031e06380c901aa013c1c1838c81f70b6409380fa8a5f027427f450582de05c40dd42cd839e0b341a0824c89eb13d41a944f98996128a266c19508cd132e0c9847c8907065c233424181e209e40ad818d048206d425483b905fe13cc25a831706a511be0e482ef058110560c6807901d61052225c16502e511260ad84f8888f0994122444586760cdc118822b0a0910fe1b3834a885309bc28f442782ee04fa009c46f00f60224009435f8436087c15242cf89b2133422583d6856b0a441af4141856a0b3a01dc03b021e050207fc14101fe04fa212c15b08fd107e03d8089094d10760df81c1068d103e10d821f05550fee181834e8483056c0c680f104810f160cd84fa870f08a4155404b878a012a1b9c373070d0fbe20083ca87db03c40da4241848206d213dc26f00f209ec12241538302060c0a9813685970ac417982ca87b30bcc1a743d1831a06d2120c3bf07f20eec1ba8397031a0902164c2b1039a08d419d8339062a0c8c16482db038607540f443cf85f20d3a1e6c3750835041e0838346874f001c1d343c3800e0f0a120c0f104810f0e007801104190906137804305e208b420a81ef04820ab21d3c011001e129a094c04304e60f9a092c129024a06da1c5c15707ad0e2619382b706250ace1598346844b0d4c14283d880271124009420d887e0e220eec447041906f601b81bc83b708940ee41b9844a076a0b1c22502c500be10e81b9005d0836222820c802300441064007800e0832007c00f0419004e26580128713120c00941bd837a004a0dfc1bf002508161028012837706ec00941c18382004a1c2c3ef070900062148000870710a41c44057884e015a1bcc3c3074d0dd621283cc85770fec1f6429987f60f4211ac41f0839076620f840e839b107c1e740578716015a0dbc02d06f100ae0158382809706dc0e6404580560112017c02f03b100c6018804a8447088c11a40a78066029a052c033014904de01a8136844f089c14c41d38376074a14bc1c10575077e113829683bb06f40ef41db837a076a0b1c1bd03b900061ba800082c3058c0b0805c8a5b070c12140a3814606021e2c373078914ae01182cc830b066c0488184885f06940d3805c87c70f8c21783528a530b940eb852783d20fae129838f07910df61be83ea847b097c130823d053114961a281728a470bec1a543db85b213c41cf420387b6080a28dc497031e12f21dac2e3076a146c161452182e60d14126451f84f209121bcc09501260de2285c1c9058113f627e833a880b04bc06f43dd813205ea1d2c50b08090e6613983dc86db0db41a64397884a0e5a1c0c38107310e361c6805686ff0dfc1d2451d878206ca1d1c42507450f7611682ac87b30f64101439187220f7228dc401074110e604e825e818b0c241a7406d80da031220ac271008602ea06ec12f02fd031606e80c487cf0bc411681ec87ab04ac0bc43b585c604ac09d438f88720f9a0d0c05703420e3c20a83b485eb0ac40e782f505990dce1b983d5040514660ae82310675145e21883df884a0f7a1aec29106b9145611b824a8a27068c0c0451186120d4220bc2790559102e20b840a8a1f0ac4164450d84760932285c41f086510be1fd843487370e041cd4401885e10021bec37d07e9142617f834e8a0f08ec0384403884a100a253c4a70886004a20bc439082d141619283d780ae080c1c6842907ad037e0bf818301be029a281c3c103691406144824a89eb13d40da43f987f60fe2163c2c7049910b6216842f07e513fe11b825e89fb13cc20c43b387020eca27dc165030113e607581b489ef08dc12d4391885e0e521c1c057008a0e2c213838286f7015c1bd839089eb0ee4279c42f085913c621c840a875710e41d544ef860a0d2a1bcc00100ae0dd4214838c86ef00041bc837689db107c20243c187020f02211c42f07b903ee000820306ee108c1ec40f781f603dc02e44eb895212d425781c9048504b6096832505ad09fe115827f0559) (q (ReplayFast.packedGroup 6 0x6bc0da8415033a03cc1eb406f84f212bc11b81ca80970aac03784b707b212d417784b3009612bc1a782f709720c5c11684bd00d2128c0ad8087004e0cec13b8419049e100416a404b8966099c00e804b097101be12d84a3002a126409582e9010212f409384b308821294255834d06c612e4116815b004e0c64116826703ae0ba416c833908220a640374081810212bc13c801a810309dc00a849904b6128c0c381d705d212f41a6836306ca12e4259822d02b6099c14084670102093c0e1852903d20a7c28183d280df075c11683e7064a0104030805f80be0a92030c28f07ad005600a834c809b0c8c1ad402789fa0d4a00ec1c905d6078418b82bd047e09e427583e109da0b0200dc2ab096500560f384f9004e006c22880f1011e005407e801d02ea110425284ab03e212e402683f107fa0e3c1e081b502ba0e2c037809704a90136044835303e212e400d845101e20134091801501fa00740ba844109560ab4153823106620cb4199806f076e0eec1de84f1074608d416b84b702660184239408983e212e400d845101e2005421b843507820fe40da815d0111023e00d8451003a09f40f884b9063208ac1a9843507f20ab425e80f106ce128a037c1b100de06d2044c1f10972005407e801b08a200740ba8441095603c40d881b5054e01be0ab80e480c30cdc09d8315062e042c05a404d869e13e416e804d08e6005407e801b08a203c405f84b700c212a418182ff097212d40ad83170a6e03ea030c0fd017e12dc00d845101e201342398015003a010c0eb806107a60f9c11e406187820e040d88185017101360b280890305005627c80fd003611440d4818d08e6059403780150306060409781310166066c22580730a6a107c257846703320a0c075844707ca0f7c1e0839b086206cc064835302aa013418a8347029e0c440a64015803611440c6847301fa007425284ab0122022409780b3089601cc29a841f00d612bc233808f050603ac00a8061088d02ce00d8451031a14742394089803603f412881650886037c035853080df006c2288165031a11cc07e8251088601bc0c181f90266076a037c0fd04a2006c228801d08861294255809100de14cc20284a70896092400a8073011212bc233828301d60914030c3e507be0e041cd8431016603241a9806104260dcc02741f983ce006c228818d08e605940c1812f049207e42574249847614d4299844a83f3006c22880f102ca060c09984b70302066c091801d095a110c13c84bd06c610bc25c832f09520c240248249055a08a40fc81c304860f941ef83c1086206cc199835284930fcc211827b0483119c0cb847c81fb03f411ec1f1097107ce1fd84b881fb12c427c834f0036114400e82dd097a0d9425980f1017e12dc0718473031a056c0da83b9077a03f42008235096a0c5c19b84f50a320c9413e825e81c70b742218309060212a40b184b5062e07cc25784f7046e0a3407183f3080213cc1608353038609dc12441f3862e08b4285841707f2101a00dc29d0035028e17281d7064a0ce2011c2e503ae07b200dc4b3095a110c1a7801b013a02fc01184b906c60c0c0b180a2804712cc1a7801b04b6128c05f809d08860cac1b78023041e058c17f81f306120cac1e28240841f027421c8261068a0d5c0c040bf85ba02fa00dc34f05ba12cc00d84b7017f0bdc17c82f305f612e425484b508e608b418b84bd06ce128c0ad80bf0675006e25881f109720d3c16e84b3097a0d9c251801b09520bfc18484b508e60c5c07d80bf883213cc1a9802788fa0a04241401b897a0d9c251834f05ba007422084a50956078411681d7004e12bc00d827903d207b40e481c5096a0c04239815b00820ce419283d701d20a3c154805f86fa094a013c1d7045a12f41a782dd003a12b42218441094a12ac01380bf04ee09f4140820308ce020412781c30a520adc146828f06460c941b0837b00be10ba05fc0bf06a5009e2218026817f10ac2188435071e0dd41fc825703da0ab40488039017d07c61b184bc839709dc140824b0102119a00ec443003a12e41b484b300960d3c18184a902c6099c29784b080970bdc1a7401d803a079a013c317096a11f4043811d03a1007619584f90352009c22884a509560a6c1b7834f05ba072c25780230962099c25482ff06120be425a8473096e0c5c07d8419080213cc16082c306a6083c00e804a8047027411b825d00460d5c0c0817102de129a0e5c2dd04f209b425482ff06120be425a8473096e0c5c0ad8353086210cc20182350582146419b81cb064a097a03ec3170969009e03e84b9004e0c5c25a834f05fe12a413981e7853a12ca013c34f004e0d4c21b83c100fa12e414e84b304e612a418484730996128c084c0f102b60f42013c23d094601f40d4829d004d01f61b484b304e60fec254402784ee110c259836f04d209bc1398281096212bc2548467046e092c124834f004e01f40f88505094e14ec1a3810906ae05fa0d0c44b02160b0c088c3a506a5039614781a0817f039405f40fd877a08d41dd837507460c04239815b05ba063416940b5859612d2022c10b03861484039807f010e02340458451094e119c07e82bf01d6129425584bd069a0d8c1b284b909660a0400e84f506a6056c0ae8157086e04440db8381073a02d4058838503ce011215fc10b0386) (ReplayFast.packedGroup 6 0x11cc00a84990882129425582dd060a01f418484b9010208b4254402380460ef411a83b90802006c0008473005e0b74182830100fa0c2425c84b509520cec0f282c0804701041f6801d824e12ca00dc2ab0996128c00d8041002a126425980f1036a0eec1cb801d0962026413480b8803b132c25184b3008203c400084730036005424c8441094a12ac1a782dd05f60c1403e84b909ea020415080e28037008c0aa800108e60314254801b00e60aac259803b003a12d408d814902e60d0c2958044803b12a40008473003a12e405a84bc807700042398305060212e400e84b480370104011800108e6031425482710076128c0268395017603c400d404d800211cc06284a908020d3c03e80be80770104011800108e60314254827106da12cc01d80bb072a012e21184288077012c0204023895e006c2218015008202a4000847305360134251803b018a01042588269002a126404c800108e612a425e8367016a10fc29184b900fa12dc11681d700460f241e983cb071e0e04279825901720a7c1a9403b869a03141a7836705f6058c01d404d85360004239804101e203142548075008209cc078804d000211cc00a849908821294255809901720e541cb84f3077606c40ce84bd016a12e40ae807706a609f41eb407786320e2a026c041055612cc073804d00eb12c4259800108e60104062834f09520bec182827301c612e2026c0150932010404a804d072601d41ee83b1057601dc05c80d304a901de020800108e609ac13484a909660c2414e835080eb005424c819f00df096c251404d802a12640208095000211cc1d5838f07ba067c06c84a3097a0d9c28884a90a4609ac25b81d704b1012e07684cc800311f4000819309450006000834e808b05a40b584a6807f09bc13c82a6807708dc27b84ff014a03841258275044d00be1b283488003010400a84990316110425284ab05ba00bc25b82f905e60bdc25484b50972010c18b815b007e066c0ce819f097a0114233804d0966012c2578271039201bc117838d00ea0e041bc813f01fe00ec0bb800100ee02da03ac40908dd01be19d83cd03dd01360ad8043031609cc078822d067610841c08379084e02e2025c4ad08860d94144808b0a02093c11c835b064e0ca41d380f7042a0aba022c15b01d613d42248285077a08d419d822f07ad00fe01784b705ee12e40ad82f3096a0c5c02082f90952010c16e80150932062c22084a5095600fc09f80ff007611f402283b907760ef42798397046a0cec1178125032e119c0758225016201d41bb4045808200bc25b82f70972005424c815b031606ba01fc02f096e0bdc25c815b0082005424c818b07460eec0d7402f85ba010400a8499031604ac01784b906060bf425484b5007e01141d98178808b0b7401784b9060612a400a849902560ff420982d705b211f419181d7096212f418184a900820d8c1ac84ad0526011418d831d074d00fe0208043002a126409584a50956066c25e8363007e104c02682d6808b0a34256844305220a54259816104e603c41c3833e807f06740c583b306f204f409f810f021a05640db817c805f010400a84990316056c16e812b005e12a4021813f073e13c425e83a307760b5c16c832303ae12c401f819b035d00fe02081b501e212cc1b282b4805f056c00a849902560b74020818b0882129425581e105fe12d418b83b5021e0434022819d00960ebc0be812b0316024c04c81b7000200fc1e3813f005e0f6a022c2ff096a0c5c0ad8015093204ac16e804103160f541d683af08020dfc022404b85fe12d418b815b002a126409582dd0082062c1bf84ed008b076411a813f05b2078c19d4041897a010425480450a1212d2022c045008212a418b81f2808b010425481f3069e096c251806f08e6056c00a8499030e01042548441094a12ac16e82ff05f212d425b8127096602040228413081a0f0427981b505460d4a022c4ab094a110400a849900de11cc12d84a3030e056c1da8081045608a4095804109520b640ea804b0582070c02281f7095e00e413c813f06a613cc1d0404b80961022037c041018a12a2020c451008211cc04b801b011e024425a834f05c2005424c830500fa12e4116806f0962099c0eb84bd01ae070c0e484af00d2128c1ff80870a1a14ca037c22d05c2078422182d102c6007425784f700de0a341a98027086a12f41fc8069055206b42514097808211cc059809681af0b041f781e8803b09b400e4097897a049c25980b50972025c27c40b586c613ba04bc097002a126422084a50956105405a80d7036a05741a7807d06a609f41c540d7802a12641168441094a12ac0d5834f05ba01f40404097897a10c4201834d06c612e404b834f017f005424c82dd060212d428582c10586011425740b5836203bc120407d860a0c0403e84b8816711440208473077213cc25e834d06ca0d8c25984b9012e0d4c13c84af010e072c1a2823b0a6605ca04bc317096a0246180834e811f12dc044c2fb069d020619d8027084209f4025c3c1010101061a6823d08a2012c15584b309620d3c0378041096a0b741168317004e056c27c404189f20aac259804b09620d3c17e84b9045a005424c82f3096e04ac03782dd08821294255818702b6009c18c8081076e0eec1d584f1074605e40be812d027e035c02083d68103))) (q (q (ReplayFast.packedGroup 6 0x340328101020e069c0588183046e011c053400582ca0a2c1438005000e08ec11b8341019e065c0c882890116003c05f844b069a0194081811506c600aa007c00f092a00c40b2844b069a0d3c010811f06c6030403d8041006e0e2409a814a806f023c02c8136801f059406e4005832e0a2c1438165011600fc0228005001a003c0428173024201b40e980c5006d01160b28077068e0ae402280e1089501160b28013038100fe0cb828b050e05941598076806f022c12680cd032e0a2c1438289032a059408380e30052004c02781bb0242003c2838045014201741a38037007e01241b8830f06b101b6045850c80b70bd408a811f0379013e02d8071037500d6045804f019e00d4125403f83be082c01f406b8026141c0c181010409019e0b280d100da065c0c08183002602c40808121028605140334065820204140bf406381da11c424a80e9009603141b2809100c60d8c249406388c6123c2468485062e01aa025c34d092900b603a849480570d5404140018002146a00bc2e702560b62000c063015200b4000818d01e6024c23c812708ee09bc03c80eb002e01bc02583b9005606ca016c01701e603ac03c802d00c602ec03280f301d6139404080af011a14241a680b305060c5c27a40bb8126018a016c26f005902be268847701aa1392040c06500c603cc03c80eb002e0314057802c80cb049c031402d850600b40d8402b866600aa031c0d30029013e0b28012807f0a5c1a3400783ba003c0034017802e0052018c1190895005e0cd8017043e137401884d701e206442358079007d00c626f821f043a00c426a8265032211ac03c828307d1005e00b80eb0185005e0548017031a063c24b8495000211c200bc19b0186013c1dc801702a206d2027c28300f2108c0258447009d005e0cd80c3002e09bc132804f831e125c246848b01020d7200bc28300f2005c0da802d81ce0ee200bc04f005a0a0c03c8065086e10c41c0839b07be02ec064824700c6005c0724065809e00b4141807906a609141f28381073602ec0648063002e084c063403f80960fcc01f403186ca0d7200fc2ff039e07ec0fa80650062008400f82cc81e7030c00a405787b2015a06fc0290375020e03d83128023020c08f8172800f001c008841c811f023c185407182e201c2024c04901bd009610c80248187063c04fc19108c501c604f80c300e1023e090830d0052023a01cc039096503b60c7801481d3064400a40e788460912072c211018d02960e782f5014a093204ac0e90129009601281d281c70064070c0290499037e183823303f90376009841c81b3020c0b940b981ea02e2069c18f092902fe0cb8494817b0f2c0f440b981f20172023c04701f2030205bc15b0a71016602c8222816b05b428940b389ce0d942714099838609dc12740078132001a007c099001d004604c801081630264217405d81320172057c26f04e2134204cc099095902ae043834f03a20b1c052c115023e08ec0df4099831e121a04bc22d017a0ab204ac0f306f5024e1b1834c811f07fc0fb82f9006d023623b815b09c9020624a8365092d01f616e834e809f01e4027407b863e0824190406f84de01ba030c21f00c101de24383c2806f00dc0ed4057806e058a027c283072101360c684488083004c06f403d806e06e2019c18f0419008e205833480030d341b3836306ca0004229846108ba008c048845e8047031422a82eb08760d3c17d8163062e08b421d802308b200f4045844d050203bc019835304ce10d422d83f909ee0a34154403d803600d611d8525022604640df4033850203bc0274023845a09b4011402f8846090a011c279004e0d4c0d6843507f2105a00dc24d0496070c13b811105810066126824b042e074a000c34f018a006c0b28001002700cc01a81828003008c0208301089601cc0b2836506ce0134000802f091e0c5c03a8019007a1074046805700261384138802a80af08b4139805708d201bc236406b845a09cc02b404d890a00060c78000805f112c1b3806b005d01060b2814702fe068c000402386c60104000401b869e0c041b2836306ce008c00d81890941008e062804d00ee062424e849f04e6008a03bc0c5009a130c262822d04e60c5c02b846900eb0644000406f81e2105c02583f280470c5c116818900ae11940cb802280d705ac03d817280af03b4140804f855a10b41a9404d897e062424d4045826206940bf4041831e124a01ec16f01b900ee28b851e8073063c246402f80d6006427d402b80f20a0c1f182448037006c2648363098d008e0c4847a803b0b7c161401b86ce0dac27440198346066200ac4bb0003005424c80410002062427c4001897a01bc00e84ab094a110400a84990002008c00d8063008203c40158155007211cc00c803b033a067c017838d086e10d41c1839b07f202d425c847d022e065c0a4846706120a0425480c904e600f413f804e80770104078829b002a12641ee807480570eb41d584f3076e00bc0d840198036006402080af01e2008c0318001002a126422084ab007610dc21a83c107f210540d8819d06f6015c01583a9008a0ab4116815e808b1294255827d040500ee020801b0156018c00080150932110425284ab02f600be0ce819f00ae0ea4017827d0716057a017c05707520d4c03b815e8047008c259834f0002) (ReplayFast.packedGroup 5 0xc241808493090a123c24b834d00d200e423f80130912021c0098489062e08b400d82370916099c0eb80d70386071c1168481087a0934127823704ee122c013826703ae00640ae806100bd00fe1a78494807b00fc24a40378072125a017c045092d00a61b18496804b004408e81150419008e01c834c8033055c051400980120252005c00904050006227800108fd002626e800909a6088401184cf069e0d34032827904da00bc1af847507ee08d426f836706c6130405b84da801300dc26784dd00c6080402a805300a2006426a803d04ce019c22b80090696015c012804308ea013c17782cf00160164014404389ba00fc04882e109b1009610f821d00c600dc267801909aa099c26e806708ae00241a5805d04b2015c10d81ed015a103c02383f08013019c22b8063006e133c00c84d504ce1374110821d04360b7401784750086013c0f6800900620dd426d84d908360092033c063006e133c00c84d504ce137410f821d0436021c1a782dd0a4e026402f4019806e133c26e8063046e019c1398457010e012400c80e301b2059c255406789ba08dc01b84cf00c6087410d8067010e0d3c28a824d05ba09dc0e181cd06bd019e26e845700ce11d4017834e80cf137401b84cf008601f401b84cf09ba087410d81ed00ae0d3201bc4dd0047031423a803700ce1364171802307f6136a033c50909b900de01b84dc80c7018c032c4dd0072137a031c34d09b9008e110821d0436008a023c21f043a011a02cc27300c500be02c802e80b70a6c1b7403986ca00e202bc05700720dd41fa805a80c7010c10e821b025207ac26d81c3067a010202ec05700720e3c1f8805b881e03c426f836709810166110821d04360b74182830109b61364011c3170045015e26e836509bd013e10f821d0436010c17483eb03d9011e1c782528043015c0234003804201fc00140458272018a008c1650021000e00180448093000c0554047841e0d32009c2790025000e0018014801b0b44006402180b60082022c0a5004101062878020807f02240104037879e008201ac3d9004100ce164802080630bcc010402f85f60082015c2f9004100a616d802080170ac4010400985ee0082001c00b000600240194025862e0cd2006c165001a026c0a9401383920c5c1a984310806004a010c491031e12da009c31705d60b02007c09d0169001e01780bc800b022c002824f02ca004c0458173000e045416280df04760d1a003c08b02ca05cc01481970322004c0028515000e00940e98207042a019c01a80cb024201ac006806501b6029c0d280b8800f02fc045816502e600a40cb80c502420594009808b02e6)) (q (ReplayFast.packedGroup 4 0x1224002800f091e012c0148493001211fc0068007005e11c408483bf07f203c424a83990015003e004847f000e00bc238818d009600a4249842501520004244800d01e2016c18b84f5000b001414084628013012c0048494801b12540118496800f12540258007006d002e2848484800f012c24a800708fe00261b38496800f113c24a800908f6012c01481a900b6124c01e847102b60064244827900161214178801304da08b424780210916009c18a8007006200cc02083e10a59002e2278509091e0bb4005848b04c60c5c13c81a106a601cc01d400b801e11f2004c00b091e113c01e8471030e125402580290926056c00c848904f21424242801504da002404b400b889e00f42388187009600a4249815b0032122413c8317002a13d4004c0ef013d001e00c848904da08b413c81d7089e00f42388481087a11fc2128007004e00240e18315030e11ec008800d041a00940a0400984da08b413c81d7000e0714004800a8033012c24a834f092a113c00d8049091d0026116801904ce002404b401b8056125416e8497007200a42498087062e006c1a28173021600742018431002a0d4c14080c28057125416e849700d200f423880290926109401c80350056123c2428317045a009c14080f2805300a424a403d892a00f401f82dd060a) (ReplayFast.packedGroup 2 0x2a063c000802d08c50006003804b092a125c1b3847f005e11c40548001091200a42498005001a03c423d8281009a0edc1dc83bf09e213cc1fc835307320c5c242848f003e075400b8002800b012c014800d000e02a4004800100b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1576668 : (runProg 5 (evenMask 217) (s1576668,get4 s1576668 0) p1576668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h58 h60 h61 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1576668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1873 37),Z3776,(R (R u1 Z18 1) u5 5)⟩,⟨Z479,(R u62 Z2345 62),(R Z4003 u22 22),Z479⟩,⟨(R u65 Z840 65),Z2688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1390 u92 92) u123 123),Z3339,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u7 Z1974 7) 37),Z3832,(R u65 Z64 65)⟩,⟨Z535,Z2446,Z4046,Z535⟩,⟨Z913,(R Z2805 u126 126),Z913,Z913⟩,⟨(R (R Z1579 u29 29) u63 63),Z3509,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩⟩,⟨⟨Z160,Z2135,(R Z3907 u29 29),Z160⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z2562 u49 49) u58 58),Z4068,(R (R Z598 u92 92) u108 108)⟩,⟨Z996,(R u121 Z2942 121),Z996,Z996⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3619,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2221 u108 108) u123 123),Z3956,(R u7 Z335 7)⟩,⟨(R u71 Z749 71),Z2650,Z4133,(R u71 Z749 71)⟩,⟨Z1212,(R (R Z3263 u123 123) u125 125),Z1212,Z1212⟩,⟨Z1818,Z3712,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1892 101),Z3783,(R u65 Z25 65)⟩,⟨(R u90 Z483 90),Z2368,(R Z4008 u22 22),(R u90 Z483 90)⟩,⟨(R u65 Z853 65),Z2693,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1400,Z3373,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z71 65),Z2011,Z3868,(R u65 Z71 65)⟩,⟨Z546,(R Z2459 u64 64),(R Z4053 u29 29),Z546⟩,⟨Z922,Z2850,Z922,Z922⟩,⟨Z1606,Z3545,Z1606,Z1606⟩⟩,⟨⟨Z186,(R (R Z2164 u108 108) u122 122),Z3926,Z186⟩,⟨(R Z678 u30 30),(R Z2588 u122 122),(R Z4078 u63 63),(R Z678 u30 30)⟩,⟨(R Z1022 u92 92),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1726,Z3652,Z1726,Z1726⟩⟩,⟨⟨(R u1 Z389 1),Z2230,Z3965,(R u1 Z389 1)⟩,⟨Z768,Z2657,(R Z4164 u63 63),Z768⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3307,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1839,Z3718,Z1839,Z1839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 Z1912 37),Z3791,(R u65 Z33 65)⟩,⟨Z493,Z2414,(R Z4012 u22 22),Z493⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z2745 101),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z3390,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2031,Z3876,(R u71 (R u65 Z115 65) 71)⟩,⟨Z567,(R u121 Z2516 121),(R Z4057 u29 29),Z567⟩,⟨Z948,Z2871,Z948,Z948⟩,⟨(R (R Z1629 u30 30) u64 64),Z3578,(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z2170,(R Z3944 u29 29),(R u7 Z306 7)⟩,⟨Z700,Z2594,Z4107,Z700⟩,⟨(R u7 Z1137 7),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1758,Z3658,Z1758,Z1758⟩⟩,⟨⟨Z436,Z2238,(R Z3980 u22 22),Z436⟩,⟨Z777,Z2666,Z777,Z777⟩,⟨(R u121 Z1277 121),(R Z3316 u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1847,Z3758,Z1847,Z1847⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1938 101),Z3827,(R u1 Z37 1)⟩,⟨Z503,Z2432,(R Z4034 u29 29),Z503⟩,⟨(R u90 Z904 90),(R u62 Z2767 62),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R u94 Z1550 94) u126 126),Z3439,(R (R u94 Z1550 94) u126 126),(R (R u94 Z1550 94) u126 126)⟩⟩,⟨⟨Z141,(R u121 Z2096 121),Z3881,Z141⟩,⟨Z571,(R u121 Z2532 121),(R Z4061 u29 29),Z571⟩,⟨Z970,(R Z2884 u64 64),Z970,Z970⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3615,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2195 u59 59),Z3951,(R u71 Z321 71)⟩,⟨(R u7 Z725 7),(R (R Z2618 u49 49) u59 59),Z4120,(R u7 Z725 7)⟩,⟨Z1199,(R (R Z3258 u123 123) u125 125),Z1199,Z1199⟩,⟨Z1787,Z3665,Z1787,Z1787⟩⟩,⟨⟨Z453,(R u62 Z2341 62),Z3995,Z453⟩,⟨Z795,Z2681,Z795,Z795⟩,⟨(R (R Z1363 u25 25) u59 59),Z3322,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z1867,Z3762,Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3778,(R u65 Z19 65)⟩,⟨(R u90 Z480 90),(R u62 Z2348 62),(R Z4004 u22 22),(R u90 Z480 90)⟩,⟨(R u65 Z843 65),Z2690,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3351,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u71 Z1988 71) 101),Z3854,(R u65 Z65 65)⟩,⟨Z538,Z2450,(R Z4050 u29 29),Z538⟩,⟨Z917,Z2806,Z917,Z917⟩,⟨Z1592,Z3510,Z1592,Z1592⟩⟩,⟨⟨Z161,(R (R Z2138 u41 41) u58 58),(R Z3908 u29 29),Z161⟩,⟨Z626,(R (R Z2563 u49 49) u58 58),Z4072,Z626⟩,⟨Z997,(R u121 Z2943 121),Z997,Z997⟩,⟨Z1712,Z3620,Z1712,Z1712⟩⟩,⟨⟨(R u7 Z340 7),Z2224,(R Z3961 u22 22),(R u7 Z340 7)⟩,⟨(R u71 Z751 71),Z2651,Z4147,(R u71 Z751 71)⟩,⟨Z1224,Z3295,Z1224,Z1224⟩,⟨Z1825,Z3713,Z1825,Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1901 101),Z3784,(R u65 Z26 65)⟩,⟨(R u90 Z485 90),Z2373,(R Z4009 u22 22),(R u90 Z485 90)⟩,⟨Z864,Z2695,Z864,Z864⟩,⟨Z1402,Z3382,Z1402,Z1402⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2025,Z3873,(R u7 (R u1 Z89 1) 7)⟩,⟨Z548,(R Z2460 u64 64),(R Z4054 u29 29),Z548⟩,⟨Z926,Z2859,Z926,Z926⟩,⟨Z1614,Z3572,Z1614,Z1614⟩⟩,⟨⟨Z188,(R (R Z2166 u108 108) u122 122),Z3927,Z188⟩,⟨(R u94 Z681 94),(R Z2589 u122 122),Z4090,(R u94 Z681 94)⟩,⟨(R Z1070 u69 69),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1729,Z3653,Z1729,Z1729⟩⟩,⟨⟨(R u65 Z415 65),Z2232,Z3969,(R u65 Z415 65)⟩,⟨Z770,Z2659,Z770,Z770⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3308,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1840,Z3719,Z1840,Z1840⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1915 37),Z3792,(R (R u65 Z34 65) u69 69)⟩,⟨Z496,Z2420,(R Z4013 u22 22),Z496⟩,⟨(R u90 Z892 90),(R Z2748 u125 125),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z3432,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2056,Z3877,(R u71 (R u65 Z125 65) 71)⟩,⟨Z568,(R u121 Z2519 121),(R Z4058 u29 29),Z568⟩,⟨Z952,Z2875,Z952,Z952⟩,⟨(R (R Z1630 u30 30) u64 64),Z3579,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z2191 u41 41) u59 59),Z3945,(R u7 Z315 7)⟩,⟨(R u7 Z714 7),Z2613,Z4114,(R u7 Z714 7)⟩,⟨(R u71 Z1172 71),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1761,Z3660,Z1761,Z1761⟩⟩,⟨⟨Z440,Z2241,(R Z3983 u29 29),Z440⟩,⟨Z778,Z2675,Z778,Z778⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z3318,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z1854,Z3759,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u7 Z1962 7) 37),Z3828,(R u1 Z44 1)⟩,⟨Z522,Z2435,Z4038,Z522⟩,⟨(R u90 Z905 90),Z2783,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1553,Z3458,Z1553,Z1553⟩⟩,⟨⟨Z155,(R u121 Z2100 121),Z3896,Z155⟩,⟨Z572,Z2537,(R (R Z4062 u29 29) u60 60),Z572⟩,⟨Z992,(R Z2885 u64 64),Z992,Z992⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3616,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2217 u108 108) u123 123),Z3952,(R u71 Z327 71)⟩,⟨(R u71 Z736 71),(R Z2641 u123 123),Z4124,(R u71 Z736 71)⟩,⟨Z1200,(R (R Z3259 u123 123) u125 125),Z1200,Z1200⟩,⟨Z1813,Z3670,Z1813,Z1813⟩⟩,⟨⟨(R u90 Z472 90),Z2342,(R Z4000 u22 22),(R u90 Z472 90)⟩,⟨Z799,Z2682,Z799,Z799⟩,⟨(R (R Z1364 u25 25) u59 59),Z3328,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R Z1868 u108 108),Z3763,(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1890 101),Z3780,(R u65 Z21 65)⟩,⟨Z481,(R u62 Z2349 62),(R Z4005 u22 22),Z481⟩,⟨(R u65 Z845 65),Z2691,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3357,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u71 Z1997 71) 101),Z3861,(R u65 Z68 65)⟩,⟨Z540,(R Z2456 u64 64),(R Z4051 u29 29),Z540⟩,⟨Z919,Z2813,Z919,Z919⟩,⟨Z1597,Z3512,Z1597,Z1597⟩⟩,⟨⟨Z164,(R (R Z2140 u41 41) u58 58),Z3914,Z164⟩,⟨(R Z651 u69 69),Z2577,Z4073,(R Z651 u69 69)⟩,⟨Z999,(R u121 Z2944 121),Z999,Z999⟩,⟨Z1723,Z3632,Z1723,Z1723⟩⟩,⟨⟨(R u71 Z367 71),Z2227,Z3963,(R u71 Z367 71)⟩,⟨Z758,Z2653,Z4149,Z758⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3296,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1831,Z3715,Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 (R Z1904 u69 69) 101),Z3786,(R u65 Z31 65)⟩,⟨(R u90 Z486 90),Z2382,(R Z4010 u22 22),(R u90 Z486 90)⟩,⟨Z868,Z2696,Z868,Z868⟩,⟨Z1411,Z3384,Z1411,Z1411⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2028,Z3874,(R u7 (R u1 Z99 1) 7)⟩,⟨Z551,(R Z2461 u64 64),(R Z4055 u29 29),Z551⟩,⟨Z935,Z2862,Z935,Z935⟩,⟨Z1623,Z3574,Z1623,Z1623⟩⟩,⟨⟨Z247,(R (R Z2167 u108 108) u122 122),Z3939,Z247⟩,⟨(R u94 Z688 94),(R Z2591 u122 122),Z4091,(R u94 Z688 94)⟩,⟨(R Z1075 u69 69),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1734,Z3654,Z1734,Z1734⟩⟩,⟨⟨(R u65 Z424 65),Z2234,Z3971,(R u65 Z424 65)⟩,⟨Z771,Z2660,Z771,Z771⟩,⟨(R u121 Z1274 121),Z3309,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1843,Z3722,Z1843,Z1843⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1932 101),Z3823,Z35⟩,⟨Z499,Z2427,(R (R Z4014 u22 22) u60 60),Z499⟩,⟨(R u90 Z899 90),Z2753,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z3433,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2061,Z3878,(R u71 (R u65 Z126 65) 71)⟩,⟨Z569,(R u121 Z2523 121),(R Z4059 u29 29),Z569⟩,⟨Z961,(R Z2880 u64 64),Z961,Z961⟩,⟨(R (R Z1632 u30 30) u64 64),Z3610,(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z2193 u41 41) u59 59),Z3948,(R u7 Z316 7)⟩,⟨(R u7 Z719 7),(R (R Z2615 u49 49) u59 59),Z4116,(R u7 Z719 7)⟩,⟨Z1182,Z3246,Z1182,Z1182⟩,⟨Z1765,Z3661,Z1765,Z1765⟩⟩,⟨⟨Z441,(R u101 Z2304 101),Z3988,Z441⟩,⟨Z785,Z2676,Z785,Z785⟩,⟨Z1341,Z3319,Z1341,Z1341⟩,⟨(R Z1865 u108 108),Z3760,(R Z1865 u108 108),(R Z1865 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u7 Z1971 7) 37),Z3829,(R u1 Z45 1)⟩,⟨Z529,Z2437,Z4043,Z529⟩,⟨(R u90 Z908 90),Z2795,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1558,Z3495,Z1558,Z1558⟩⟩,⟨⟨Z156,(R u121 Z2102 121),(R Z3901 u22 22),Z156⟩,⟨(R (R Z596 u92 92) u108 108),Z2541,(R (R Z4064 u29 29) u63 63),(R (R Z596 u92 92) u108 108)⟩,⟨Z994,Z2887,Z994,Z994⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3617,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2219 u108 108) u123 123),Z3953,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z742 71),Z2647,(R Z4126 u60 60),(R u71 Z742 71)⟩,⟨Z1202,(R (R Z3260 u123 123) u125 125),Z1202,Z1202⟩,⟨Z1814,Z3708,Z1814,Z1814⟩⟩,⟨⟨Z473,(R u62 Z2343 62),(R (R Z4001 u22 22) u29 29),Z473⟩,⟨Z811,Z2684,Z811,Z811⟩,⟨(R (R Z1365 u25 25) u59 59),Z3333,(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R Z1869 u108 108),Z3764,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1891 101),Z3782,(R u65 Z23 65)⟩,⟨(R u90 Z482 90),Z2362,(R Z4007 u22 22),(R u90 Z482 90)⟩,⟨(R u65 Z847 65),Z2692,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1399,Z3372,Z1399,Z1399⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u71 Z1999 71) 101),Z3866,(R u65 Z70 65)⟩,⟨Z541,(R Z2458 u64 64),(R Z4052 u29 29),Z541⟩,⟨Z921,Z2843,Z921,Z921⟩,⟨Z1598,Z3515,Z1598,Z1598⟩⟩,⟨⟨Z185,(R Z2143 u58 58),Z3920,Z185⟩,⟨(R Z675 u30 30),Z2583,Z4075,(R Z675 u30 30)⟩,⟨Z1000,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1000,Z1000⟩,⟨Z1724,Z3644,Z1724,Z1724⟩⟩,⟨⟨Z386,Z2228,(R Z3964 u29 29),Z386⟩,⟨Z765,Z2654,(R Z4157 u63 63),Z765⟩,⟨(R u121 (R u90 Z1268 90) 121),Z3297,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1833,Z3716,Z1833,Z1833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1910 37),Z3789,(R u65 Z32 65)⟩,⟨Z488,Z2389,(R Z4011 u22 22),Z488⟩,⟨Z880,(R u101 Z2738 101),Z880,Z880⟩,⟨(R u94 (R u90 Z1531 90) 94),Z3386,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2030,Z3875,(R u7 (R u1 Z101 1) 7)⟩,⟨Z561,(R Z2487 u108 108),(R Z4056 u29 29),Z561⟩,⟨Z945,Z2863,Z945,Z945⟩,⟨(R (R Z1628 u30 30) u64 64),Z3577,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z2169 u108 108) u122 122),(R Z3941 u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨(R u94 Z694 94),(R Z2592 u122 122),Z4103,(R u94 Z694 94)⟩,⟨Z1125,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z1125,Z1125⟩,⟨Z1752,Z3656,Z1752,Z1752⟩⟩,⟨⟨(R u65 Z428 65),Z2236,Z3973,(R u65 Z428 65)⟩,⟨Z774,Z2663,Z774,Z774⟩,⟨(R u121 Z1276 121),(R Z3314 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1844,Z3756,Z1844,Z1844⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1936 101),Z3826,(R u1 Z36 1)⟩,⟨Z500,Z2430,(R (R Z4016 u22 22) u63 63),Z500⟩,⟨(R u90 Z901 90),(R u62 Z2764 62),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z3434,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2093 121),Z3879,(R u71 (R u65 Z127 65) 71)⟩,⟨Z570,(R u121 Z2525 121),(R Z4060 u29 29),Z570⟩,⟨Z966,(R Z2881 u64 64),Z966,Z966⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3614,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2194 u41 41) u59 59),Z3949,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z722 7),(R (R Z2616 u49 49) u59 59),Z4118,(R u7 Z722 7)⟩,⟨Z1191,Z3247,Z1191,Z1191⟩,⟨Z1773,Z3663,Z1773,Z1773⟩⟩,⟨⟨Z444,Z2329,Z3992,Z444⟩,⟨Z788,Z2678,Z788,Z788⟩,⟨Z1358,Z3321,Z1358,Z1358⟩,⟨(R Z1866 u108 108),Z3761,(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u7 Z1973 7) 37),Z3830,(R u65 Z63 65)⟩,⟨Z531,Z2439,Z4044,Z531⟩,⟨(R u90 Z910 90),(R Z2801 u126 126),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1559,Z3508,Z1559,Z1559⟩⟩,⟨⟨Z158,Z2117,(R Z3902 u22 22),Z158⟩,⟨(R (R Z597 u92 92) u108 108),Z2560,Z4067,(R (R Z597 u92 92) u108 108)⟩,⟨Z995,Z2909,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3618,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z334,(R (R Z2220 u108 108) u123 123),Z3954,Z334⟩,⟨(R u71 Z748 71),Z2648,(R Z4130 u63 63),(R u71 Z748 71)⟩,⟨(R Z1205 u22 22),(R Z3262 u123 123),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z1817,Z3710,Z1817,Z1817⟩⟩,⟨⟨(R u90 Z476 90),Z2344,(R Z4002 u22 22),(R u90 Z476 90)⟩,⟨(R u1 Z814 1),Z2687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3335,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z1870 u108 108),Z3775,(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1576668 ok1576668)
