import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 6778806307) (lf 141839281831940) (lf 141839281831940)) (node (lf 18143888220177) (lf 811091) (lf 18143888220177) (lf 18143888220177)) (node (lf 26941189365801) (lf 3457321) (lf 26941189365801) (lf 26941189365801)) (node (lf 4362592311) (lf 94569274638376) (lf 4362592311) (lf 4362592311))) (node (node (lf 2751602697) (lf 1108016365787996386) (lf 2751602697) (lf 2751602697)) (node (lf 55528088969251) (lf 2023543) (lf 55528088969251) (lf 55528088969251)) (node (lf 12550856883) (lf 3457353) (lf 12550856883) (lf 12550856883)) (node (lf 4765294601) (lf 100067638165556) (lf 4765294601) (lf 4765294601))) (node (node (lf 1220629) (lf 7315742763) (lf 1220629) (lf 1220629)) (node (lf 1368103) (lf 2072701) (lf 1368103) (lf 1368103)) (node (lf 1107989974220161174) (lf 3424613) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 46734814781461) (lf 131954281152576) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 10330428900450345598984) (lf 139104396091565) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1044931881915957384) (lf 3457285) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16980074677) (lf 100065759117336) (lf 16980074677) (lf 16980074677)) (lf 9224371956933029675162))) (node (node (node (lf 10872832132) (lf 59930162520101) (lf 10872832132) (lf 10872832132)) (node (lf 53330676293657) (lf 2056439) (lf 53330676293657) (lf 53330676293657)) (node (lf 62126769446953) (lf 3391797) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115691372703) (lf 1376296) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 24740957921293) (lf 7047274597) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528357437477) (lf 2023655) (lf 55528357437477) (lf 55528357437477)) (node (lf 11363716797751741530132) (lf 3293515) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15705260236) (lf 125356405981236) (lf 15705260236) (lf 15705260236))) (node (node (lf 46731190542357) (lf 62129722662957) (lf 46731190542357) (lf 46731190542357)) (node (lf 56628540153895) (lf 974911) (lf 56628540153895) (lf 56628540153895)) (node (lf 31339772813337) (lf 3309933) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308434414017740820) (lf 131955623329876) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 720660063086346376) (lf 1974385) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 58827831877675) (lf 3547567) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953493661) (lf 125354526933016) (lf 12953493661) (lf 12953493661)) (lf 68725718556701))) (node (node (node (lf 13221568645) (lf 107598678076771388835266596) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 2056419) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751733905) (lf 3522869) (lf 106114751733905) (lf 106114751733905)) (node (lf 4362477601) (lf 98967589650476) (lf 4362477601) (lf 4362477601))) (node (node (lf 1302673) (lf 7584161833) (lf 1302673) (lf 1302673)) (node (lf 55528894341157) (lf 1024123) (lf 55528894341157) (lf 55528894341157)) (node (lf 99517749035156) (lf 3424597) (lf 99517749035156) (lf 99517749035156)) (node (lf 15906480325) (lf 1490998) (lf 15906480325) (lf 15906480325))) (node (node (lf 1237015) (lf 110016824881924623630434348) (lf 1237015) (lf 1237015)) (node (lf 127005875298467) (lf 925793) (lf 127005875298467) (lf 127005875298467)) (node (lf 35737953542169) (lf 3449251) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295802005) (lf 1966192) (lf 14295802005) (lf 14295802005))) (node (node (lf 50031738724379) (lf 1085498367650955440) (lf 50031738724379) (lf 50031738724379)) (node (lf 11068532859376786243596) (lf 3375385) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16980123805) (lf 98966515908636) (lf 16980123805) (lf 16980123805)) (lf 139103322218709))) (node (node (node (lf 1122313) (lf 1044961022799544484) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 8389566517) (lf 11208532131) (lf 11208532131)) (node (lf 3691421747) (lf 3359035) (lf 3691421747) (lf 3691421747)) (node (lf 6778691653) (lf 1409068) (lf 6778691653) (lf 6778691653))) (node (node (lf 1187857) (lf 16175145189) (lf 1187857) (lf 1187857)) (node (lf 125905424130181) (lf 16980599019) (lf 125905424130181) (lf 125905424130181)) (node (lf 93696104730989123407855638) (lf 3359067) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734800) (lf 1523770) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 86871620378770) (lf 139104396091621) (lf 86871620378770) (lf 86871620378770)) (node (lf 89464347826477860678582280) (lf 3195139) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11585104751532957909018) (lf 3441021) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15034122392) (lf 126459138850916) (lf 15034122392) (lf 15034122392))) (node (node (lf 4228112407) (lf 958515) (lf 4228112407) (lf 4228112407)) (node (lf 12819226791) (lf 3490073) (lf 12819226791) (lf 12819226791)) (node (lf 864793395117523100) (lf 1277980) (lf 864793395117523100) (lf 864793395117523100)) (lf 15101321425)))) (node (node (node (node (lf 1204357) (lf 15504023779) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 811059) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416605737) (lf 3506473) (lf 35737416605737) (lf 35737416605737)) (node (lf 4228341815) (lf 98967321215016) (lf 4228341815) (lf 4228341815))) (node (node (lf 2751668233) (lf 1108013067185963174) (lf 2751668233) (lf 2751668233)) (node (lf 55528894275619) (lf 974951) (lf 55528894275619) (lf 55528894275619)) (node (lf 1482805) (lf 3490121) (lf 1482805) (lf 1482805)) (node (lf 1477237857751433224) (lf 116560312827956) (lf 1477237857751433224) (lf 1477237857751433224))) (node (node (lf 46730922074131) (lf 16040960235) (lf 46730922074131) (lf 46730922074131)) (node (lf 30239321546787) (lf 14020088513050675347548) (lf 30239321546787) (lf 30239321546787)) (node (lf 1107986125593821334) (lf 3457381) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12544308438262509879364) (lf 1736788) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 10330428900450345582600) (lf 139104127590605) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1044931881915941000) (lf 3482023) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16980074669) (lf 105563317338136) (lf 16980074669) (lf 16980074669)) (lf 1810525))) (node (node (node (lf 78582687194285503361908741) (lf 107598678076773038304280644) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910169) (lf 2023651) (lf 106113677910169) (lf 106113677910169)) (node (lf 132503030849705) (lf 3424565) (lf 132503030849705) (lf 132503030849705)) (node (lf 860289795624386718) (lf 123156577386536) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 24740957888517) (lf 57731273498665) (lf 24740957888517) (lf 24740957888517)) (node (lf 29139809902597) (lf 2023607) (lf 29139809902597) (lf 29139809902597)) (node (lf 93091568007182266614972436) (lf 3211601) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7315529805) (lf 131953475846196) (lf 7315529805) (lf 7315529805))) (node (node (lf 46730922074117) (lf 68726792429645) (lf 46730922074117) (lf 46730922074117)) (node (lf 56628540137507) (lf 1024113) (lf 56628540137507) (lf 56628540137507)) (node (lf 35737953558553) (lf 3482023) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308438262509764628) (lf 1835104) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 1269787) (lf 132507192107217) (lf 1269787) (lf 1269787)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 16980123829) (lf 131951596797976) (lf 16980123829) (lf 16980123829)) (lf 139103322218715))) (node (node (node (lf 11074183301) (lf 107598678076773038304034852) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 2056371) (lf 123708011454609) (lf 123708011454609)) (node (lf 132504104607913) (lf 3359031) (lf 132504104607913) (lf 132504104607913)) (node (lf 11806208975238511067168) (lf 100067101294636) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 1433745) (lf 15638257893) (lf 1433745) (lf 1433745)) (node (lf 55528357404677) (lf 8389615675) (lf 55528357404677) (lf 55528357404677)) (node (lf 1499191) (lf 3473749) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078755344) (lf 123157516910646) (lf 12396716473473078755344) (lf 12396716473473078755344))) (node (node (lf 30238247673875) (lf 132507057873125) (lf 30238247673875) (lf 30238247673875)) (node (lf 819750800968704162) (lf 925761) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 31339638497305) (lf 3219847) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843413) (lf 2064508) (lf 1843413) (lf 1843413))) (node (node (lf 1286173) (lf 1085497268139327664) (lf 1286173) (lf 1286173)) (node (lf 11879686309) (lf 3408153) (lf 11879686309) (lf 11879686309)) (node (lf 16980025517) (lf 100066027552796) (lf 16980025517) (lf 16980025517)) (lf 139103322218701))) (node (node (node (lf 1677795333) (lf 1062975421309026468) (lf 1677795333) (lf 1677795333)) (node (lf 1351717) (lf 7852564565) (lf 1351717) (lf 1351717)) (node (lf 3959857203) (lf 3391803) (lf 3959857203) (lf 3959857203)) (node (lf 5704818693) (lf 123156845821996) (lf 5704818693) (lf 5704818693))) (node (node (lf 14026940553) (lf 132506789388457) (lf 14026940553) (lf 14026940553)) (node (lf 125905692565637) (lf 16980599003) (lf 125905692565637) (lf 125905692565637)) (node (lf 93696104703966975552176150) (lf 3318163) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107603027) (lf 116561118134336) (lf 6107603027) (lf 6107603027))) (node (node (lf 1253401) (lf 132507057823949) (lf 1253401) (lf 1253401)) (node (lf 89464347826477860678565896) (lf 3227907) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953542829) (lf 3383707) (lf 12953542829) (lf 12953542829)) (node (lf 1794139) (lf 131956697071716) (lf 1794139) (lf 1794139))) (node (node (lf 12819095703) (lf 974899) (lf 12819095703) (lf 12819095703)) (node (lf 16040452263) (lf 3375401) (lf 16040452263) (lf 16040452263)) (node (lf 1135009372759752860) (lf 123155772080156) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 15101206689)))) (node (node (node (node (lf 1335429) (lf 15772459235) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 679987) (lf 53328528777241) (lf 53328528777241)) (node (lf 26941055115281) (lf 3457325) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115691405495) (lf 100066832859176) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 92919001391241) (lf 1908841) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078370853) (lf 974903) (lf 29140078370853) (lf 29140078370853)) (node (lf 11363446580124630417428) (lf 3195211) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 181426532859980) (lf 1474612) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 46732801122323) (lf 1941613) (lf 46732801122323) (lf 46732801122323)) (node (lf 56627600613411) (lf 16980599021) (lf 56627600613411) (lf 56627600613411)) (node (lf 35737953558581) (lf 3539301) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544200348022960848916) (lf 125358553464916) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 10805780631) (lf 131957436268718) (lf 10805780631) (lf 10805780631)) (node (lf 32438747504683) (lf 3514795) (lf 32438747504683) (lf 32438747504683)) (node (lf 16980074653) (lf 116558433779736) (lf 16980074653) (lf 16980074653)) (lf 51133398294557))) (node (node (node (lf 10000343173) (lf 107598678076773038304280612) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893785) (lf 2023635) (lf 106113677893785) (lf 106113677893785)) (node (lf 132504104607919) (lf 3473717) (lf 132504104607919) (lf 132504104607919)) (node (lf 1581121) (lf 125355600674856) (lf 1581121) (lf 1581121))) (node (node (lf 42334217805837) (lf 7047274537) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894308389) (lf 2023657) (lf 55528894308389) (lf 55528894308389)) (node (lf 11363716796102272647188) (lf 3375445) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14027432133) (lf 102266795671606) (lf 14027432133) (lf 14027432133))) (node (node (lf 46732801155093) (lf 68726792429613) (lf 46732801155093) (lf 46732801155093)) (node (lf 56628540203047) (lf 1024097) (lf 56628540203047) (lf 56628540203047)) (node (lf 31339772715033) (lf 3359091) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832804051) (lf 1867876) (lf 14832804051) (lf 14832804051))) (node (node (lf 32437673631771) (lf 1085498367919587536) (lf 32437673631771) (lf 32437673631771)) (node (lf 59926403964965) (lf 3211535) (lf 59926403964965) (lf 59926403964965)) (node (lf 12953428125) (lf 92369446043676) (lf 12953428125) (lf 12953428125)) (lf 123709890977949))) (node (node (node (lf 13221666949) (lf 1062977070778040516) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1126035161941164210) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 132503030800529) (lf 3408183) (lf 132503030800529) (lf 132503030800529)) (node (lf 106115624206496) (lf 105564659515436) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 1433759) (lf 16175145191) (lf 1433759) (lf 1433759)) (node (lf 55528894275589) (lf 1007675) (lf 55528894275589) (lf 55528894275589)) (node (lf 93694038668630720082395158) (lf 3490133) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 131953610063926) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 30238650343447) (lf 139104396091627) (lf 30238650343447) (lf 30238650343447)) (node (lf 1035927981531652258) (lf 794689) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 35737953443865) (lf 3391869) (lf 35737953443865) (lf 35737953443865)) (node (lf 1745049) (lf 125359358771296) (lf 1745049) (lf 1745049))) (node (node (lf 51129237069845) (lf 1007733) (lf 51129237069845) (lf 51129237069845)) (node (lf 11879702695) (lf 3424537) (lf 11879702695) (lf 11879702695)) (node (lf 16980025501) (lf 105563585773596) (lf 16980025501) (lf 16980025501)) (lf 139103053717709))) (node (node (node (lf 2751537157) (lf 1892455) (lf 2751537157) (lf 2751537157)) (node (lf 24741763391523) (lf 7852564533) (lf 24741763391523) (lf 24741763391523)) (node (lf 3959873587) (lf 3440961) (lf 3959873587) (lf 3959873587)) (node (lf 125908377247941) (lf 125355869110316) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 14027202705) (lf 15638241449) (lf 14027202705) (lf 14027202705)) (node (lf 125906229436549) (lf 16980598971) (lf 125906229436549) (lf 125906229436549)) (node (lf 93696104730989123407757334) (lf 3514795) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933395) (lf 1572928) (lf 5704933395) (lf 5704933395))) (node (node (lf 10330428900450345598996) (lf 132507057823917) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1044931881915957412) (lf 3252619) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12953542813) (lf 85772107743256) (lf 12953542813) (lf 12953542813)) (node (lf 6376104027) (lf 138553766936676) (lf 6376104027) (lf 6376104027))) (node (node (lf 18144022470681) (lf 1007699) (lf 18144022470681) (lf 18144022470681)) (node (lf 16040583343) (lf 3408169) (lf 16040583343) (lf 16040583343)) (node (lf 1564735) (lf 125354795368476) (lf 1564735) (lf 1564735)) (lf 1859683)))) (node (node (node (node (lf 1335443) (lf 15504007331) (lf 1335443) (lf 1335443)) (node (lf 35736342700049) (lf 111830139851395718072385586) (lf 35736342700049) (lf 35736342700049)) (node (lf 62125695672361) (lf 3375413) (lf 62125695672361) (lf 62125695672361)) (node (lf 106115691372719) (lf 116559507521576) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 83572548509828) (lf 62129454243941) (lf 83572548509828) (lf 83572548509828)) (node (lf 24741763391493) (lf 7986798647) (lf 24741763391493) (lf 24741763391493)) (node (lf 11363716797751741530148) (lf 3244363) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1925325) (lf 123157382692916) (lf 1925325) (lf 1925325))) (node (node (lf 29139004497941) (lf 68726792478821) (lf 29139004497941) (lf 29139004497941)) (node (lf 56628003282983) (lf 139105000063196) (lf 56628003282983) (lf 56628003282983)) (node (lf 31339772813353) (lf 3457383) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509879316) (lf 126458065109076) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 10805780617) (lf 131407344877742) (lf 10805780617) (lf 10805780617)) (node (lf 32438613270563) (lf 3522821) (lf 32438613270563) (lf 32438613270563)) (node (lf 12953493677) (lf 1245208) (lf 12953493677) (lf 12953493677)) (lf 53332555767837))) (node (node (node (lf 11074084997) (lf 107598678058756990325784612) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454621) (lf 2023603) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607917) (lf 3506485) (lf 132504104607917) (lf 132504104607917)) (node (lf 4362592289) (lf 131952670539816) (lf 4362592289) (lf 4362592289))) (node (node (lf 148437157003280) (lf 7047258153) (lf 148437157003280) (lf 148437157003280)) (node (lf 29140078338053) (lf 2015464) (lf 29140078338053) (lf 29140078338053)) (node (lf 11363716797751741415444) (lf 3391829) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15906513101) (lf 116560447045686) (lf 15906513101) (lf 15906513101))) (node (node (lf 46732801187861) (lf 59930162339885) (lf 46732801187861) (lf 46732801187861)) (node (lf 127005338443943) (lf 1024065) (lf 127005338443943) (lf 127005338443943)) (node (lf 35737953542185) (lf 3252619) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804037) (lf 1884262) (lf 14832804037) (lf 14832804037))) (node (node (lf 32437539397651) (lf 1085498367919587504) (lf 32437539397651) (lf 32437539397651)) (node (lf 11068532859376786292772) (lf 3244303) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16980123821) (lf 94568469331996) (lf 16980123821) (lf 16980123821)) (lf 139103053766869))) (node (node (node (lf 13221798021) (lf 1062977070778040484) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 8389566549) (lf 1335331) (lf 1335331)) (node (lf 132504104607889) (lf 3473719) (lf 132504104607889) (lf 132504104607889)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893))) (node (node (lf 11678236816) (lf 15638257833) (lf 11678236816) (lf 11678236816)) (node (lf 125906229469349) (lf 8255135803) (lf 125906229469349) (lf 125906229469349)) (node (lf 93696104730989123407855654) (lf 3539285) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353681) (lf 138550679928886) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 100615985504407) (lf 139104127639781) (lf 100615985504407) (lf 100615985504407)) (node (lf 89464347826474012186542088) (lf 7584096321) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11585104751532957909034) (lf 3416479) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843353) (lf 131956428636256) (lf 1843353) (lf 1843353))) (node (node (lf 4228128799) (lf 958547) (lf 4228128799) (lf 4228128799)) (node (lf 16040468655) (lf 3473689) (lf 16040468655) (lf 16040468655)) (node (lf 16979959965) (lf 116558702215196) (lf 16979959965) (lf 16979959965)) (lf 1843297))) (node (node (node (lf 1677860873) (lf 108203214755541699262988326) (lf 1677860873) (lf 1677860873)) (node (lf 29139809902627) (lf 7852433461) (lf 29139809902627) (lf 29139809902627)) (node (lf 3959840803) (lf 3547567) (lf 3959840803) (lf 3959840803)) (node (lf 116561924366468) (lf 131952938975276) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 1812127763) (lf 16175145129) (lf 1812127763) (lf 1812127763)) (node (lf 6641602578041397330052) (lf 16846250171) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1107989974220161190) (lf 3391845) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 125357211287616) (lf 1744981) (lf 1744981))) (node (node (lf 10330428896601853558792) (lf 139104396091597) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1044928033423917192) (lf 3449251) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16980123835) (lf 94568200896536) (lf 16980123835) (lf 16980123835)) (node (lf 104576584825608357357961242) (lf 131956831289446) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 35736342749209) (lf 1007667) (lf 35736342749209) (lf 35736342749209)) (node (lf 1450033) (lf 3424553) (lf 1450033) (lf 1450033)) (node (lf 4362592315) (lf 131951865233436) (lf 4362592315) (lf 4362592315)) (lf 6913040483)))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (ReplayFast.packedGroup 6 0x9961d883d104bb08d4217425b85a60f7a124c2d3079108ae16983d08443104c107421f81be0f2210cc199081906be05280f8826b032409a4145823a06ba09ec239085d049e08c8145024d04d609e827b026907ee16683d283a30b441c741af83060c7a0a5c271035e09ba046c2cd076d01ae035808c815709340cc814a813f02ac04f82da836f0bfc1a6413b845e0c8a098c147015a0a740ff8119054e032409d8315062e0cfc17182ef0262083a0d8c22b03fe0a9c06480f50802087a00ac2a9002903de12d80f6825f051c09741258292049207ac29d01e9028614d80a082970a5c1764131845a10ea097c1190669043e14d810e821305440844125853e0a52038c2b700e104560a9826c81f70a64221400d8872003207ac147083902f61148410817702f405d821481c7038c07a80d481f3049413c812e816f05bc1cb40158406088413281a704860d4a009c013074205341c140138292054c1c2400d847a10c405b81310516003410c821703a206c2006c005001a004c00a80e3043203d410180d481bb066414d820e801f08fc007842f02960d9a007c23f022608dc1fa800f01ba09bc13881af037200cc08a40dd81f209cc0db803301f603720dbc267034e06e408ac03b087d03e6121826b04ce097401980dd87fa012e02580dc801f044c07c80dd01c2003c0138033022a06dc133824304e503e6089825d03f606dc0ca80f901aa001401383f882970ef40a583b0841b0924058834304190bb6161835905d60bb421b4443816204b2208c29b0821110616a83b2844f0b441da420d83fe089c106443f81c20fe406a443d876205241d2425d84e609c407d824304cd053e0a7815306c506b6027804706c9043e0e48281041503fe07f80e08177067c0d380f68097003c0134043821e097410a821704e602ec0d6819e8003010c025800088770a9c06484070342087a20dc151008e020c20b841a88730aac218c23d055d037e0a980ad022e0c3c18682e5069e10c2009c00d0026037a1f4c011002e037a084c3e902110d4e1a98301860208521fac2ab07c90c26081819284db013418440f7847208540d6827304da03dc1334301802e067a11bc2a9046e0aba14ac04d05290a3e1808230826302dc11e8131051e0aba1a6c31d032504260aa8109046109de11d83f482530d3409441cb83960c9c13b41418242050219ac335014a0c34171840681a70aa4111822101f6034a21bc20b0502070a207c1550092020c2074349837a07220d2c1a5069110d600f80628867021c017425f84b20b1a100c2b9057606a20efc1df03cb098c0d441df87b6097c0d441dd86fe09641be41c782360cf20c4c10702120e52038c1bb00e207940ef81bb03ba071a050c11f014208040c4818a886301340568346885f0aac1574309822e0c24207442d85c6036a0e0c0a5038110ae18080da88530294118440185de0c321f3c345041d0d6e131825703510226044808306f50d5e1e680a907310d4e1018233042d0d2e0f381c484cb088411180fb04c90d1e1178199064908c6011823101b50b860cd82e0867b0a7c026812885bb08d415740c381ca0b7204ec0c3013a035a19dc2a9079d0ce611982030653086410b81b18362067a073c0e707fd0c8e05480da863f0a9409b429582320c7c09481cb062908161028294863f046409c41a586760692000c3530001002e18f800a86370d5c18d4321867a0c8a170c34b05c10bbe1a5834685cf0d2c19041df86b60ce40ef41a586520692017c2ef005d002e173800a85c30b84005432585360c9213bc29f0801062613b818885b30a641f3400185b2000218cc0c901ad0a1e1ad831883170d6c1434031806600c40c541c1815a0e720c4c2810382083a0c3c189030e00da213c0b1014a0e32212c11b0259108e144842184be0b1a20fc063061204a2206c29f081909f613e81c680a7015402982dc883b02b408c812a883705440974411833210421f4c11706030fa41804331852e0b0c19881c688330a241f24351847a086217ac35105e9105e184806285c70b8c18042ff86a20bfa20ac289055d104e19f82fc882307fc1054325864a083a207c02300c5103602681c88817098c10b42f9867a0be20f5c291040a07ac16343e383260f8c17a440982360cd2203c0c9045a035a202c239055d045e14f804d025d043608b810d006d100e08d812688030134094828503910ffe15a815687fb03ec07b80e086630d64175c35106610236175831902b101a6046806887f70b541c543f981c202640714141830a0502085c10b01c10fde1a6812c87e30fc41d1829b07510fd612c821687e709140f182c687e30a7414f83c487df083c1a1c34305c60c3409643ed87c2083a1f5c34306960cca1f4c2e306190c161a58304867f0d5c19f434183d20b0a192c28103910bb61a8834080f700bc0d282ed06a60c9202cc13f028601ec02c4311855208cc15742e985d20c42184c30906ae0bca1a6c2e5061d0a1e1a68286866b029409342df85be0d62172c2e506690f9e08d812886ab0d5c1aa431386b60c4a1f2c23f055d0f8e1a8831c85bb000401782d906a60bb216dc00105ba0b6a1f0c30d069f0d2c1a1432f823204a2193c357065d07ae0f581f303510c2e00081a505b60d3c19342df85be0c2a08ac1b7022a09c20e5c357061107160e282770395) (q (ReplayFast.packedGroup 6 0x1be042807280db0ad40ac83ff00da01bc061408b828e022a04fc1ff03320a6c1178221080d0246116827c811703d4186834f05c608bc056829d03fe06c420381a1041d022614e83ee810f0e540c4842880ef074c17740118022038a030c07700c1020e08c811b075901d61ad81df04aa0f6a038c26d0711011608f80e6803f0c0410b4017826e04e406680cb00a500561418210800300040e982a28003005411b829500020f0a00ac2cf002e0a8c11581d30029005e02282cf01da01c41dc80170116000400f838703a60fea00fc017003e008c04182d5074e0f54056829d00ea106c08181288107005c045800103a60f0a03ac0ad045e10ac0568334802f005c1fd8155004605d404482d507aa01d4101401783a608ac00b8001070e0f140aa802302e60e5c03a808302ea0dda03ac103036e04ea038c07102c2074c0b28089003e0b541c583a707aa0dec01180ad00e7011c048407182c2022c0008387010e0e8a022c2cf01da05fc0c083b900e2011413a808b000201cc21c8441057a07c412f82b680e710e41d7404581da0b3c0bf83b900e20af40c08161011601cc022807507660b5c1da823904b2097c157807f839e0a2c10a407581da0b3c0bf83b902c201c404581d300e501160388161011601cc15e82ab0242074c103825f03ea07bc0e68045035101ce000818d05de00541244071830201c413a808b00020b54169807503a601cc1d94075875e0fd41e4407387ea0b541eb407182c20b24000818f05aa01c403f809f00ea0594011808700e6011c04881630381021e1e280ad010d027e16a82c902c201fc000818f00e2109c0438165013e074c1c5409f8046024402380728123105c07c4087870e0fc4011816508360dda03fc0010746074c1d3407582c60e02039c1d306f501c602d82750416007a022c2bf0409005e02282a48013005c004406383ae0bba022c25d0529007e0aa81510705002e11681308003002c18883cf0016000415181bf043a08ac167827704b208ec05c81eb0636067a005c3cd059e0004048829b001608ac11f83f5003e0664076804d03960c541d8818102320cbc09b830f061a0f3c19d80c105ca0d3c11181c503fa0a440f182c7048a098410880b10731007e151800104560fd40eb800b03fe0a6c048822903320d9c02681cb062a0ec40c08119024a049c09b8045016a028c06682db00a601fc00f841e80170004005806306760f92031c001046e096a005c2cf01da08ac1d2800102ea05cc0cc822907ea07fc14d809107620e640c0816107720ad408e80bd062a0bcc09c8137019603341bc80830092002c031801f00a500fe08c833c802b02ec0684001871203b404882a3059e000400a81bf0246034413640158046013414f81bf00e2005403983b902360ad40e3817f083e0c1c187830d050e0be4171815900be0b4c01f83df045a04540c880d9013e031c03f407382ca058c039837f02120dba039c023053e106c05282d3073d01c60df82d3043d000607682a3059e02440df800100e2034408b4071837e02ec0ba816102e60ee403882d306fd01c60bf8083081e0bd4169831d06120e7a000c0ed04560b3c04881bf01e60fc41d480f7077205fc15a826905820004128807106e100060bf82b5033208bc0118091054607dc08180a902760bec17e830305fe0c9c19f8321063a0d1c10981a303260284000824f010e0cac0d94071833208bc011818d00e60124207817905e20bcc17b80eb050e0c9c19f82e7039201c403a81a3050a0694120815681ef066411782bd02ca0dc4024840f05e60c9c19f81c507e6043a079c161077205fc079817502e60df41ce8083081e040c1f140f382ea05cc1bc8199045e012420782f3064e0cfc1ab832481a308e412c81eb042e085400b819f034e07cc0da80f7084609cc06980f301a202fa05dc23904b210bc0f580d30176085a08bc2d3075504560118117022a0c340c8842c859f0b3c1e9431b834e03da03fc07f086509f601180d8816709c4139825504cd002e01580b30036002c1f3409181da016c048820b801e08aa048c18d012203b205ec19903fe0c6c19f80bd02ad03b615181d706cd01d6105810f05060a0403a815881c7038c1f440bd817a03b4107423b847609640f5821484ef09640f5827684eb05fc0b083b8840705cc1cd41ab84ea09f2094c20306f5011614f8045025206aa093c3ed024d03fe06080fe83570a7c0228348834b06ac0d2425182ea05dc1c841c3819205120d2c1a504a101d603a81c285bb013c19742a985520b72069c2a90466034a101c1770735034e10180d30446001404c8338868702c407c4335853a100a191c2d106fd0c7e168839e862f0b441d542ef85460ef2150c1d50785081e16a82d307ad0056119801481a3081c0684091877a05541c4408b84ca0e9201bc091011600da132c29504ca0d9c15082af046a0bb60eb83cb05bf0b441e840d181a2088a15bc2d307690a9615283b085470b541e5429585460f3a13dc3e1042106760ce81a880f302f41f5821880c301e40304109814a0422132c2a3079e099411b838884d70b7c19e403d807600f40704265854a0a8c1e7826504d609e6168826f83a60f2a135c2a3079e09b4119826b04d20052135c2a3054209ac152826484db0f0c06f83cc84d70f1c1ef840501be0f6210fc21f07b5) (ReplayFast.packedGroup 6 0x8e41e680bb047e089400c8001077a066401e80df009a0104012809906da021c1dc4041809a07fc0cc80b1049a02241428078807b089400c82b100020ef41d28061006b0284015c16906f1008613783c2803300ac010800b04de0f0c01e803507a60d9c0248389019e00041de800b001e025c0208059068a0ba41a18018808302c400c403580020ef4010826f078600ac005836701be00d201ec3d30077000401bc3bd006705c41bc402b8042033c1e6826f00560f4a010c02100660f4c02283cc80670f4c0108033006e09a400083bd02e2002c01d8097007a09640ee804106d100f61de82c702d6000c1b383a5007a024a01dc021006600dc1348001077a002c0f781cf00ea00ec20283690126025c020c16b074a00f6052805c80770a2c1568215079900de1c68069080a01bc12f825900fd0086010803707a60f0c1c4803380020ef4067800b047e044c20c83f502e202dc01d8063006602ca01bc05b00160d9a010c00b06ce00041de8021006b02441d2402180020082012c00101460ef2010c0ad07a6021402e83788017002c06780e703aa00ac0fd400b809e04cc005823f00020ef40898021019a039c01a8037022601b403180250206069c03e814a8043002c0738113047e013c0998041032a019c01083fd0079010600580e7022608fc027813301fa00f406c400b801607ec073400b83aa002c1e6401982d60e92005c0ed0786033c027816b074a0e2405681470016022c04f805100820062027c0e7019e013c1d880530711013e02783b900020ef40af8001077a01ec02783b9011a06140a08057021a01940ca407b80020ef402783b90556057c046404f813a0e94150822d059a0f4c00083bd012e0f340ff819900f605c40278378813b00041de82cd012305ac1e94069847208fc1c64019809e0064034837880db02f4070406380da0652030c0bf01d9010e16583d0805f03ac031402380860e62004c0c9004602a40048091013a029c09a810502020b6c030802e810f0a7c15981e9038a0cdc17582e906b2021c21240a382da0e62043c0870412038a043c2eb06b20cb405180b5053e0994159811b01c6062c123824b010d0256011812e806b00dc0ca4033806600d404a407b823601ea05fc1670731016e0df805b021100f6138814b0077040c01e8033007602f61fc80bc816f07d4210409982b60e6204bc16f0731024e1df83dd02e20df2043c1bd03760c2a042c17107790176042805c808b02ac015c259080a08e414580cb003d00a60158029023a011203dc0b1011101ce049819480db09c4139824300f9018e0ca808f02f5017e14e811b041901660ff822901b9014e07382ab07ca0b7a01cc0e901ca01ea010c0c70215007607982c68013032401180a9012202740538101020a014a003c047022d000e144843100020ef40b5800100de000c1d183bb016e1052001c0ed02de0e9415c82bb00c606a4001807305220074004821501da030c11c822500de0af41dc806301360a24149829102e20e2400383d105a2039c1b34007809a0a7c08d815302560c34171830f05f20c1c189802301ae03040628007004100761c4806301320a7c0378001057a0ee408d809b05120a4c00e839502e20dbc027812d060e0c3c18982f90042054c202835f063e039a010c36f009e00841af802300be01440a183930386034200ec06305720aec0d48003003a03b2010c40505d900760b882bd0772018c04c829f0236026c1448293003a054c0a384050042039c113832303ce04fc027817d030e04b401c8307061e0a1c17281c503360112010c05906c100760b880630132025c15e83b901360a241498291021e001e14f8409061a0b8c18382870626032c0e182ed000e01641da4007845a046c083823101b60d741b08021003a04fc0be806c8007000c00380be80e70aec15c81e480c7047c08a800100de0a44162821700c602dc1dd4063823e0e2408a8291058a085c11c821b032e0af41dc800100e6021c03181710646039a043c1210782053c1b18375039605dc17e8086824305c40b7835d06de0dfc0a981cb014a041c17e823080e7065c039804f07a20ef41b3816f022e0e62039c11b009e0a7c03180e7024205bc039831e82430d2c073411f85760ae414881a9047a102a08ac3a502d603b600083bc80ef05141dc406f882a08e4137807700de05ac18b406f85720aec0ce82910402098c10a8239047a09bc08a81d104de05bc0378171064501be011815300de029418f40b781da016c1c38239079205c41bb81ad016e045e0a98107014a0a3c0d740ed822a0d9411c80ed0791045615d82b9033a045411c81d504f20daa08ac2bb05720a440f28214821f030c1574017854e005a02ec15300b9021e0a98086815308b4054403f829200fa04ac1f7012904260fb81d8820707dc0dc409381260f2a07bc1ed079503d60fc83ca81e707cc1e5408f811e0f2a076c1d705a20f2a073c1d7079503561aa832703d20352071c2990681036619d82ae808b011403640d583560b0a069c27f050a0cc203ec21d00f9004610e80108167087405940d181a60f3a067c2a9079d033611b83ce8197087418d40c7819e0f3a061c233079d02f610e80d4817708d41e740ab86220f3a054c023063101f607e826680e702941fb405d804601ca02ac05500fa0172050c1e90155))) (q (ReplayFast.packedGroup 4 0x11c01b400f81e203bc0168038801300241e8400d8012010a005c00905d9001611e80cd086210bc145826f06a20ca400280108013002c1b38019059a008400c82b100020ef4004800d001e0e9406782290069003e1268199052e0134058800f04320a14140827b01f5003e058824d066e0ccc174834f002a03ea006c009033200041de801900c200941d28099009a0ee40438378801300f40df8001077a00241e684050516008a004c3cd001202ac116800f001a0e92007c009015608b4015838900020ef409e8123001e013405584050516032c01e81bf003e094c144828d00320ac4160802e801300041de803d037e006415882c10012048c026802b079a101409e80ab05160a3414480cb003e094c0078013005f044c01f83730352057404780f70772020c017806305b205f407a830700d6078201fc001077a044c091800f007a0064160800b007e0c1c189837902ba01dc01780c10062012c0704013852e0ec404a8388801f002c0078012805700f41e6801903d2013409181bf0562101409e80ab0516032c00f824501c6034c21e826a80130e940158049001100ae00083bd00560e92004c03d00120f34006c00d0711002600c81e9055e0a2c21780cf052e06fc15883cd0196007c122833101aa06f418a82f305fa0ec40a68008807b) (q (ReplayFast.packedGroup 3 0xcc0c680110002026c07c8307061e0be40028313061a0c1400180250516007c0178245005a01540d4815f03b60ee400e8077001e009c07f402b801a0f4a00ec111006201ca002c0810869000e001802b0039000600280008007000c00040398862000201bc0ab0001007e00f8000806b10e4000402f84ae0002016c0b9000100ae1318000804b08f40004021801a0092000c001004200341de8025812e0f4a010c0090596008400080910779008600482cb0042008e00a826e80430e941e9803b00160d9c0d68021019a01c2010c3cd00020ef4004815f00be0ee200cc14900160d9a00ac2d10011004e14f82dc8023) (ReplayFast.packedGroup 2 0x76800102d600aa000c00b06ce008400483a5001a0f4c0198007000200d41c44001874a000400c83b0800300dc0118009074a008400683d30066001c0c6801100020e1c1c2801302320c1c187830d06260a1c17c800502be0ee40c18017005202bc00d82e080030ec40118015004200341e98039074a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h36 h43 h60 h63 h64 h92 h94 h100 h107 h108 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z2497 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z769,(R u57 Z2926 57),Z769,Z769⟩,⟨Z1183,Z3512,Z1183,Z1183⟩,⟨(R u63 Z1560 63),Z3980,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u36 Z160 36),(R Z2641 u99 99),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z868,Z2999,Z868,Z868⟩,⟨(R u121 Z1274 121),Z3656,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z1822 36),Z4017,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z440,(R u37 Z2710 37),Z440,Z440⟩,⟨Z917,Z3158,Z917,Z917⟩,⟨(R Z1390 u92 92),Z3778,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2126,Z4075,Z2126,Z2126⟩⟩,⟨⟨(R Z571 u44 44),Z2794,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R Z1021 u92 92),Z3334,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u94 Z1533 94),Z3943,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2325⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2548,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z777,(R u121 Z2935 121),Z777,Z777⟩,⟨Z1200,Z3564,Z1200,Z1200⟩,⟨Z1585,(R (R Z3991 u43 43) u107 107),Z1585,Z1585⟩⟩,⟨⟨Z261,(R u36 Z2650 36),Z261,Z261⟩,⟨Z877,(R u124 (R u121 Z3027 121) 124),Z877,Z877⟩,⟨(R Z1311 u30 30),Z3668,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z453,Z2766,Z453,Z453⟩,⟨Z926,(R u64 (R u63 Z3218 63) 64),Z926,Z926⟩,⟨Z1397,Z3816,Z1397,Z1397⟩,⟨(R Z2141 u44 44),Z4136,(R Z2141 u44 44),(R Z2141 u44 44)⟩⟩,⟨⟨(R Z593 u92 92),Z2859,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1032,Z3339,Z1032,Z1032⟩,⟨(R u94 Z1538 94),Z3954,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2348⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z801,(R u121 Z2939 121),Z801,Z801⟩,⟨Z1225,Z3570,Z1225,Z1225⟩,⟨(R u64 Z1626 64),Z3999,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z2666 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z882,(R u63 (R u57 Z3106 57) 63),Z882,Z882⟩,⟨(R (R Z1338 u92 92) u122 122),Z3710,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 Z1937 101),(R (R Z4042 u43 43) u107 107),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z493,Z2777,Z493,Z493⟩,⟨Z958,(R u64 (R u63 Z3272 63) 64),Z958,Z958⟩,⟨Z1406,Z3861,Z1406,Z1406⟩,⟨(R u108 Z2158 108),(R (R Z4143 u43 43) u107 107),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z609,(R Z2910 u128 128),Z609,Z609⟩,⟨(R Z1102 u30 30),Z3432,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u94 Z1542 94),Z3962,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2367⟩⟩,⟨⟨⟨Z141,(R Z2591 u122 122),Z141,Z141⟩,⟨(R u65 Z840 65),(R u57 Z2953 57),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z1239 57),Z3589,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z1726 36),(R (R Z4009 u43 43) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z334,(R u124 Z2684 124),Z334,Z334⟩,⟨Z906,(R u121 Z3136 121),Z906,Z906⟩,⟨Z1364,Z3733,Z1364,Z1364⟩,⟨(R (R Z2059 u100 100) u103 103),(R (R Z4057 u43 43) u107 107),(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z2790,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z995,Z3319,Z995,Z995⟩,⟨(R Z1470 u30 30),Z3876,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 (R (R Z2271 u100 100) u107 107) 108),Z4153,(R u108 (R (R Z2271 u100 100) u107 107) 108),(R u108 (R (R Z2271 u100 100) u107 107) 108)⟩⟩,⟨⟨(R u7 Z722 7),(R u57 Z2918 57),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z1172 71),Z3437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u94 Z1547 94),(R (R Z3972 u43 43) u107 107),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u108 Z2466 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2516 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R u57 Z2927 57),Z770,Z770⟩,⟨Z1193,Z3514,Z1193,Z1193⟩,⟨(R u63 Z1566 63),Z3981,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u36 Z161 36),(R Z2644 u99 99),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z873,(R u63 (R u57 Z3010 57) 63),Z873,Z873⟩,⟨Z1288,Z3658,Z1288,Z1288⟩,⟨(R (R u36 Z1844 36) u44 44),Z4025,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩,⟨⟨Z444,(R u101 Z2729 101),Z444,Z444⟩,⟨Z919,(R Z3183 u30 30),Z919,Z919⟩,⟨(R Z1391 u92 92),Z3780,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2138 u44 44),(R (R Z4132 u43 43) u107 107),(R Z2138 u44 44),(R Z2138 u44 44)⟩⟩,⟨⟨(R Z572 u44 44),Z2796,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R Z1022 u92 92),Z3335,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u94 Z1535 94),Z3945,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2329⟩⟩,⟨⟨⟨Z61,Z2562,Z61,Z61⟩,⟨Z790,(R u121 Z2936 121),Z790,Z790⟩,⟨Z1215,Z3566,Z1215,Z1215⟩,⟨(R Z1605 u127 127),Z3992,(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨Z264,Z2651,Z264,Z264⟩,⟨Z878,(R u124 (R u121 Z3029 121) 124),Z878,Z878⟩,⟨Z1312,Z3690,Z1312,Z1312⟩,⟨(R u37 Z1908 37),Z4030,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z455,Z2770,Z455,Z455⟩,⟨Z932,(R u64 (R u63 Z3266 63) 64),Z932,Z932⟩,⟨Z1400,Z3830,Z1400,Z1400⟩,⟨(R Z2143 u44 44),(R (R Z4140 u43 43) u107 107),(R Z2143 u44 44),(R Z2143 u44 44)⟩⟩,⟨⟨Z599,Z2888,Z599,Z599⟩,⟨Z1076,Z3341,Z1076,Z1076⟩,⟨(R u94 Z1539 94),Z3956,(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2358⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z804,(R u121 Z2941 121),Z804,Z804⟩,⟨Z1226,Z3572,Z1226,Z1226⟩,⟨(R Z1627 u30 30),Z4000,(R Z1627 u30 30),(R Z1627 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u124 Z2675 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z883,(R u57 Z3112 57),Z883,Z883⟩,⟨Z1341,Z3712,Z1341,Z1341⟩,⟨(R Z2035 u39 39),Z4043,(R Z2035 u39 39),(R Z2035 u39 39)⟩⟩,⟨⟨Z496,Z2780,Z496,Z496⟩,⟨(R Z964 u67 67),(R u64 (R u63 Z3273 63) 64),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1408,Z3868,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2261 108) 124),(R (R Z4145 u43 43) u107 107),(R u124 (R u108 Z2261 108) 124),(R u124 (R u108 Z2261 108) 124)⟩⟩,⟨⟨Z652,(R Z2911 u128 128),Z652,Z652⟩,⟨(R u94 Z1113 94),Z3433,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u94 Z1544 94),Z3963,(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2369⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z2592 u122 122),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z864,(R u57 Z2954 57),Z864,Z864⟩,⟨(R u57 Z1242 57),Z3591,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1727 36),Z4010,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u71 Z367 71),Z2686,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z909,(R u121 Z3137 121),Z909,Z909⟩,⟨Z1365,Z3756,Z1365,Z1365⟩,⟨(R u57 Z2070 57),Z4070,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z546,Z2791,Z546,Z546⟩,⟨Z996,Z3321,Z996,Z996⟩,⟨(R u94 Z1528 94),Z3881,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2276,Z4154,Z2276,Z2276⟩⟩,⟨⟨(R u71 Z748 71),(R u57 Z2922 57),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1174 71),Z3508,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u94 Z1551 94),Z3973,(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u108 Z2479 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2519 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,(R u57 Z2928 57),Z771,Z771⟩,⟨Z1194,Z3531,Z1194,Z1194⟩,⟨Z1580,Z3982,Z1580,Z1580⟩⟩,⟨⟨Z184,Z2647,Z184,Z184⟩,⟨Z875,(R u63 (R u57 Z3012 57) 63),Z875,Z875⟩,⟨(R Z1309 u30 30),Z3663,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z4026 u43 43) u107 107),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z450,Z2753,Z450,Z450⟩,⟨Z921,(R u94 Z3193 94),Z921,Z921⟩,⟨Z1395,Z3783,Z1395,Z1395⟩,⟨(R Z2139 u44 44),Z4134,(R Z2139 u44 44),(R Z2139 u44 44)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z2856 u103 103) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1025,Z3337,Z1025,Z1025⟩,⟨(R u94 Z1536 94),Z3951,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2336⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z796,(R u121 Z2937 121),Z796,Z796⟩,⟨Z1217,Z3568,Z1217,Z1217⟩,⟨Z1606,Z3993,Z1606,Z1606⟩⟩,⟨⟨Z267,(R u36 Z2657 36),Z267,Z267⟩,⟨Z879,(R u124 (R u108 Z3086 108) 124),Z879,Z879⟩,⟨(R Z1313 u30 30),Z3707,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u101 Z1932 101),Z4034,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z456,Z2771,Z456,Z456⟩,⟨Z935,(R u64 (R u63 Z3267 63) 64),Z935,Z935⟩,⟨Z1402,Z3833,Z1402,Z1402⟩,⟨(R u108 Z2144 108),(R (R Z4141 u43 43) u107 107),(R u108 Z2144 108),(R u108 Z2144 108)⟩⟩,⟨⟨Z602,(R Z2906 u128 128),Z602,Z602⟩,⟨Z1083,Z3384,Z1083,Z1083⟩,⟨(R u94 Z1540 94),Z3960,(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2359⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2588 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R (R u121 Z2945 121) u122 122),Z806,Z806⟩,⟨Z1227,Z3574,Z1227,Z1227⟩,⟨(R (R Z1657 u92 92) u128 128),Z4002,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R u124 Z2678 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z884,(R u63 (R u57 Z3118 57) 63),Z884,Z884⟩,⟨Z1362,Z3713,Z1362,Z1362⟩,⟨Z2051,Z4046,Z2051,Z2051⟩⟩,⟨⟨Z499,Z2781,Z499,Z499⟩,⟨(R Z969 u67 67),(R u64 (R u63 Z3274 63) 64),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1411,Z3874,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2265 108) 124),Z4147,(R u124 (R u108 Z2265 108) 124),(R u124 (R u108 Z2265 108) 124)⟩⟩,⟨⟨Z659,(R u57 Z2915 57),Z659,Z659⟩,⟨(R u71 Z1161 71),Z3434,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u94 Z1545 94),Z3965,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2372⟩⟩,⟨⟨⟨(R u36 Z157 36),Z2594,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z865,(R u57 Z2955 57),Z865,Z865⟩,⟨(R u57 Z1248 57),Z3616,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1755,Z4011,Z1755,Z1755⟩⟩,⟨⟨(R u71 Z370 71),(R u124 Z2688 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z910,(R u121 Z3138 121),Z910,Z910⟩,⟨Z1366,Z3763,Z1366,Z1366⟩,⟨(R u57 Z2074 57),(R (R Z4071 u43 43) u107 107),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R Z569 u44 44),Z2792,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R Z1018 u92 92),Z3322,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u94 Z1529 94),Z3939,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u37 Z2278 37),Z4156,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z759,(R u57 Z2924 57),Z759,Z759⟩,⟨(R u71 Z1175 71),Z3509,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1553,Z3974,Z1553,Z1553⟩,Z2488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2529 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,(R u57 Z2929 57),Z775,Z775⟩,⟨Z1195,Z3563,Z1195,Z1195⟩,⟨Z1584,Z3990,Z1584,Z1584⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z2648,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z876,(R u57 Z3014 57),Z876,Z876⟩,⟨(R Z1310 u30 30),Z3665,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u101 Z1892 101),Z4027,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z452,Z2758,Z452,Z452⟩,⟨Z924,(R (R Z3205 u122 122) u128 128),Z924,Z924⟩,⟨Z1396,Z3789,Z1396,Z1396⟩,⟨(R Z2140 u44 44),Z4135,(R Z2140 u44 44),(R Z2140 u44 44)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z2858 u103 103) u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1028,Z3338,Z1028,Z1028⟩,⟨(R u94 Z1537 94),(R (R Z3952 u43 43) u107 107),(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2342⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2565,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z800,(R u121 Z2938 121),Z800,Z800⟩,⟨Z1223,Z3569,Z1223,Z1223⟩,⟨(R u64 Z1616 64),Z3995,(R u64 Z1616 64),(R u64 Z1616 64)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u36 Z2663 36),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z881,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z881,Z881⟩,⟨(R Z1314 u30 30),Z3708,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u101 Z1934 101),Z4041,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z459,Z2772,Z459,Z459⟩,⟨Z950,(R u64 (R u63 Z3268 63) 64),Z950,Z950⟩,⟨Z1405,Z3854,Z1405,Z1405⟩,⟨(R u108 Z2154 108),(R (R Z4142 u43 43) u107 107),(R u108 Z2154 108),(R u108 Z2154 108)⟩⟩,⟨⟨Z605,(R Z2907 u128 128),Z605,Z605⟩,⟨(R Z1098 u30 30),Z3385,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u94 Z1541 94),Z3961,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2361⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2589 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,(R u57 Z2952 57),Z811,Z811⟩,⟨Z1228,Z3577,Z1228,Z1228⟩,⟨Z1712,Z4008,Z1712,Z1712⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u124 Z2682 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z905,(R u57 Z3124 57),Z905,Z905⟩,⟨Z1363,Z3715,Z1363,Z1363⟩,⟨Z2057,Z4048,Z2057,Z2057⟩⟩,⟨⟨Z525,Z2784,Z525,Z525⟩,⟨Z994,(R u64 Z3284 64),Z994,Z994⟩,⟨(R Z1469 u30 30),Z3875,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 (R u108 Z2268 108) 124),Z4149,(R u124 (R u108 Z2268 108) 124),(R u124 (R u108 Z2268 108) 124)⟩⟩,⟨⟨(R u7 Z713 7),(R u57 Z2917 57),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z1165 71),Z3436,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u94 Z1546 94),Z3971,(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2435⟩⟩,⟨⟨⟨(R u36 Z159 36),Z2618,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z866,(R u57 Z2956 57),Z866,Z866⟩,⟨(R u57 Z1253 57),Z3620,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z1760 u97 97) u100 100),Z4013,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u1 Z398 1),(R u124 Z2691 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z911,(R u121 Z3149 121),Z911,Z911⟩,⟨(R Z1389 u92 92),Z3776,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2117,Z4073,Z2117,Z2117⟩⟩,⟨⟨(R Z570 u44 44),Z2793,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R Z1020 u92 92),Z3333,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u94 Z1530 94),Z3941,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2299,Z4158,Z2299,Z2299⟩⟩,⟨⟨Z764,(R u57 Z2925 57),Z764,Z764⟩,⟨Z1182,Z3510,Z1182,Z1182⟩,⟨(R u63 Z1557 63),Z3976,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u57 Z2490 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
