import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695916) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 3837283095438648967176) (lf 508967238280806448)) (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 216195324652584968) (lf 101553901283135817486237712) (lf 141304358772929)) (node (lf 1946329093) (lf 106114751766697) (lf 69825364451415) (lf 3178821)) (node (lf 1794195) (lf 35738356211759) (lf 7584161833) (lf 15033491552))) (node (node (node (lf 2483101701) (lf 15302295604) (lf 2483101701) (lf 2483101701)) (lf 1315079680977813508) (lf 876621) (lf 974947)) (node (node (lf 9961593105864873607174) (lf 17047347326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 6107619411) (lf 3350935)) (node (lf 47832447000599) (lf 3557187603) (lf 1843297) (lf 3211601)) (node (lf 1302559) (lf 35738289143840) (lf 1080992018976014504) (lf 13087473688))) (node (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 5436448837) (lf 8523800679)) (node (lf 5436219409) (lf 15906218125) (lf 122060287959238) (lf 3277079)) (node (lf 18143619768341) (lf 30239992635415) (lf 9445746397716005126304) (lf 3285391)) (node (lf 53328528793629) (lf 680003) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 1695939) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100616656707747) (lf 778319) (lf 2089087)) (node (lf 10134659219) (lf 35737416622121) (lf 14967087323) (lf 3178801)) (node (lf 119307280490633) (lf 106115288719513) (lf 4353927054535982366758) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 1630279) (lf 140203907735783) (lf 109962437656616)))) (node (node (node (node (lf 1106053) (lf 15436447846) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 128107132035271) (lf 141303419363565)) (node (node (lf 112711552868493) (lf 139651399532616) (lf 112711552868493) (lf 112711552868493)) (lf 468400752277356552) (lf 123709085556881) (lf 141304291655872)) (node (lf 86321931657363) (lf 132504104607917) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 33537050976269) (lf 69823350956063) (lf 128108608659657) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 1417379) (lf 671764) (lf 3293449)) (node (lf 84023517438318590189256710) (lf 33538661834773) (lf 53332622835744) (lf 3244383)) (node (lf 4228112407) (lf 141300197695665) (lf 16040960235) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 14832771277) (lf 7986798647)) (node (lf 11879456909) (lf 4228259887) (lf 999917878962077846) (lf 3244321)) (node (lf 144128933447761928) (lf 531458844581576726) (lf 6913024035) (lf 3187075)) (node (lf 18143888220177) (lf 1613893) (lf 62129856929895) (lf 117658213859356))) (node (node (node (lf 110510650499205) (lf 15033983072) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 1827023) (lf 572024230805094494)) (node (lf 29138736029715) (lf 62126769446953) (lf 123709890863261) (lf 3178813)) (node (lf 119309428007049) (lf 101716973658265) (lf 130857454854310) (lf 1597447)) (node (lf 106113677910169) (lf 98531217821735768159698950) (lf 131407411994799) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 441380253823434787) (lf 128107668971721) (lf 141303419314353)) (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 97318121808009) (lf 132505178546321) (lf 3195139)) (node (lf 99516339658901) (lf 132503030800529) (lf 123710025195679) (lf 3342663)) (node (lf 10805813389) (lf 11732696719620923834398) (lf 128108608430249) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 12214460470) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 1925325) (lf 679987)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 1925295) (lf 1761367) (lf 3244303)) (node (lf 100615985504407) (lf 29140413874196) (lf 141302345490653) (lf 3228003)) (node (lf 1319071) (lf 140750441873584) (lf 7584194667) (lf 131951596797976))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 15906480325) (lf 1007707)) (node (lf 14026940553) (lf 7449600047) (lf 119311441666201) (lf 3195173)) (node (lf 17593863929864) (lf 12349530278) (lf 130307497435301) (lf 10469212167)) (node (lf 53328528777233) (lf 125907840344261) (lf 69826572574767) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 62127843418185) (lf 572022031244836926)) (node (lf 3556941843) (lf 11216124826914795094032) (lf 121510666272924) (lf 3309885)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 1908841) (lf 13422878792)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 139649252048936)))) (node (node (node (node (lf 1597603) (lf 12080242740) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 8560262138234951729288) (lf 9445818464107209818288)) (node (node (lf 253959) (lf 15436734566) (lf 253959) (lf 253959)) (lf 6789194545579406164104) (lf 8855446076609906966672) (lf 3260675)) (node (lf 810733704834072708) (lf 8855301943827497287824) (lf 140202699612375) (lf 3260747)) (node (lf 14832345229) (lf 35738356260897) (lf 132506789159081) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 15302311990) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1925315) (lf 1040503)) (node (node (lf 3288473609) (lf 17047519358) (lf 3288473609) (lf 3288473609)) (lf 11879686285) (lf 531476438915366934) (lf 3195157)) (node (lf 118209782210711) (lf 12416622741) (lf 141302345441441) (lf 3244397)) (node (lf 14966579351) (lf 1153027619828400288) (lf 132507057873069) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 13423370312) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 999532)) (node (lf 1204243) (lf 1433767) (lf 123159866572952) (lf 3211559)) (node (lf 119307817394327) (lf 106115288719541) (lf 61029808136231) (lf 1409031)) (node (lf 53330676293657) (lf 1026932878649893058) (lf 110620845065368920025317422) (lf 100066832859176))) (node (node (node (lf 6198790635083801870468) (lf 17047249022) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 53331750363153) (lf 140754603065566)) (node (lf 29138736029701) (lf 132503030849709) (lf 69825498701915) (lf 3277119)) (node (lf 1286291) (lf 4362575925) (lf 7047274569) (lf 1695879)) (node (lf 123708011454621) (lf 44535120453641) (lf 62129856716849) (lf 1409091))))) (node (node (node (node (node (lf 286739) (lf 14362706006) (lf 286739) (lf 286739)) (lf 8264866511433774596240) (lf 468414498119122952) (lf 508967238012370992)) (node (node (lf 95117487743109) (lf 15302459464) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372964) (lf 123709085556937) (lf 141303419248833)) (node (lf 3557007381) (lf 97318390276241) (lf 69825364451359) (lf 3195205)) (node (lf 119857371906194) (lf 35738356211743) (lf 62129453998121) (lf 1867783))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 1315079681179164676) (lf 745551) (lf 974931)) (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 5839151123) (lf 3178761)) (node (lf 47832446984211) (lf 3691405347) (lf 53332689952801) (lf 3342673)) (node (lf 2214846487) (lf 35738289045536) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 7315529805) (lf 8523800663)) (node (lf 2951695242168969035784) (lf 1062946280693858444) (lf 999917878962077846) (lf 3326231)) (node (lf 13745439023113) (lf 34638307581975) (lf 9445746397715736690848) (lf 3309935)) (node (lf 35736342749209) (lf 811075) (lf 130307497500845) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 14362001475) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 909391) (lf 69827243663455)) (node (lf 1220755) (lf 62125695688745) (lf 1810651) (lf 3211569)) (node (lf 119309428007061) (lf 101717107875993) (lf 4353927053985891008550) (lf 12214919222)) (node (lf 88521357631641) (lf 56630687899719) (lf 132507192058031) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 16107536496) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 128107668906183) (lf 132507192107217)) (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 132505178579089) (lf 141303352131776)) (node (lf 99516071190675) (lf 132503030833297) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 270233571774595084) (lf 69823216672815) (lf 128108608659625) (lf 16107044871))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 1695949) (lf 1007667)) (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 15772000419) (lf 5503483924) (lf 3326217)) (node (lf 84023517546408279781031942) (lf 33538661720085) (lf 6510215200) (lf 3277151)) (node (lf 6375596055) (lf 141300197695649) (lf 1941739) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 117660629778496) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 15906513101) (lf 7986667575)) (node (lf 14026940557) (lf 7449485359) (lf 122060220711062) (lf 3277089)) (node (lf 17593863946260) (lf 531454995955236886) (lf 7181459491) (lf 3219847)) (node (lf 35736342732825) (lf 5167980613) (lf 69826572574827) (lf 123155772080156))) (node (node (node (lf 92919001325701) (lf 1867843) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 1958095) (lf 572024230805094462)) (node (lf 1677893651) (lf 62125695639569) (lf 123160135155916) (lf 3195197)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 1071984270166769830) (lf 1105987)) (node (lf 123705863954585) (lf 127008023060679) (lf 140203773452463) (lf 15302197288)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 8560262142083443769540) (lf 9445818464107210014928)) (node (node (lf 139271) (lf 1867855) (lf 139271) (lf 139271)) (lf 128105521225897) (lf 132506252353681) (lf 3219847)) (node (lf 99516071190661) (lf 132504104607889) (lf 140202833862871) (lf 3162443)) (node (lf 14832378013) (lf 11732696719070564040734) (lf 132506789388489) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 13893025846) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 1794255) (lf 549504032302579762)) (node (node (lf 1140957193) (lf 139653010145376) (lf 1140957193) (lf 1140957193)) (lf 1925283) (lf 47834326425623) (lf 3260687)) (node (lf 118208171548823) (lf 32988905898004) (lf 123710025212065) (lf 3309923)) (node (lf 10805829783) (lf 140750441873568) (lf 7584194637) (lf 139648178307096))) (node (node (node (lf 40133852209157) (lf 131954281152576) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 13758931085) (lf 8523833451)) (node (lf 11879587985) (lf 1450159) (lf 123709622395033) (lf 3227941)) (node (lf 101715094462613) (lf 12349530262) (lf 1062977070777794724) (lf 10470088732)) (node (lf 53330676293661) (lf 112713432342661) (lf 69826438324327) (lf 139648446742556))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 62128917192781) (lf 140754603065566)) (node (lf 15944596496389) (lf 11216124835161333678096) (lf 123160135041180) (lf 3326269)) (node (lf 7969822190145161576584) (lf 864792845495894168) (lf 7584161895) (lf 647175)) (node (lf 123705863938201) (lf 1646665) (lf 1974385) (lf 12081004596)))) (node (node (node (node (lf 873787397950718084) (lf 13893009460) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902627) (lf 8560262142083443769480) (lf 9445818464106941382832)) (node (node (lf 385031) (lf 16107044943) (lf 385031) (lf 385031)) (lf 8560118009301034123428) (lf 712787) (lf 3285391)) (node (lf 1237015) (lf 8855301943827363070096) (lf 140202699579551) (lf 3293515)) (node (lf 121506840682637) (lf 35738356162593) (lf 1080992019110461640) (lf 100065759117336))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 1925339) (lf 974951)) (node (node (lf 5435957257) (lf 131956831289446) (lf 5435957257) (lf 5435957257)) (lf 15906250925) (lf 531472590289027094) (lf 3277077)) (node (lf 6715326495144419672198) (lf 101167217803412) (lf 9445746397716005191888) (lf 3309933)) (node (lf 1318945) (lf 1597507) (lf 130307900350637) (lf 100066027552796))) (node (node (node (lf 40134926016521) (lf 647235) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952419553286) (lf 1695823) (lf 8188166204)) (node (lf 1543675923) (lf 1958063) (lf 1794139) (lf 3227943)) (node (lf 101715094462601) (lf 101717107974313) (lf 4353927054535982596166) (lf 1409159)) (node (lf 53330676293649) (lf 918844288368394372) (lf 110621361574202983892762670) (lf 105564391079976))) (node (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663461) (lf 62127843385361) (lf 17114710238)) (node (lf 1677893637) (lf 106114751783081) (lf 69825498701911) (lf 3309887)) (node (lf 1794205) (lf 4362575901) (lf 7047274537) (lf 14362001415)) (node (lf 106113677861009) (lf 44535120437257) (lf 62129722499121) (lf 1597612))))) (node (node (node (node (node (lf 548899) (lf 15033794656) (lf 548899) (lf 548899)) (lf 8265006124671624773776) (lf 468418346611163144) (lf 508966138500743216)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 468396903785332744) (lf 132505178579145) (lf 141304291786976)) (node (lf 3556941829) (lf 132503030833321) (lf 69825364418591) (lf 3227973)) (node (lf 1286173) (lf 69823350956087) (lf 7047028777) (lf 1867911))) (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (lf 95119098552483) (lf 876623) (lf 974899)) (node (node (lf 1433745) (lf 15302574166) (lf 1433745) (lf 1433745)) (lf 11745468579) (lf 5570600981) (lf 3211529)) (node (lf 47832447049751) (lf 3691405331) (lf 6510329936) (lf 3162463)) (node (lf 4228128799) (lf 35738154827808) (lf 7449976939) (lf 10201194520))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 8412526037914533249156) (lf 7315497029) (lf 8523800631)) (node (lf 9731940489) (lf 1433647) (lf 122060287959190) (lf 3178785)) (node (lf 18143619768329) (lf 279253416822489110) (lf 9445746396616225063072) (lf 3342703)) (node (lf 53328528793625) (lf 1614019) (lf 1080994218401956012) (lf 10469629980))) (node (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 1712335) (lf 69827243663423)) (node (lf 1237139) (lf 62126769446959) (lf 1827035) (lf 3260721)) (node (lf 101715631349897) (lf 106115288703145) (lf 131407143297191) (lf 12885426183)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 140203907735727) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 17047060606) (lf 1335429) (lf 1335429)) (lf 3422855203) (lf 119310502125705) (lf 132507192107185)) (node (node (lf 112710479093893) (lf 14362992726) (lf 112710479093893) (lf 112710479093893)) (lf 92919941079177) (lf 132506252353737) (lf 3162371)) (node (lf 99516339626131) (lf 106114751733905) (lf 123710025195735) (lf 3260743)) (node (lf 17594132365324) (lf 69823216672799) (lf 132506789404873) (lf 16107233392))) (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 1679555) (lf 811091)) (node (node (lf 1695919) (lf 15302656096) (lf 1695919) (lf 1695919)) (lf 1925293) (lf 5503483924) (lf 3162383)) (node (lf 100615582834835) (lf 32988906012708) (lf 123710025212121) (lf 3318163)) (node (lf 6375858207) (lf 141300197630113) (lf 1958123) (lf 15302066200))) (node (node (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 14027432077) (lf 1040507)) (node (lf 10805715081) (lf 4228243495) (lf 123709622509769) (lf 3326241)) (node (lf 13745371906056) (lf 531458844581478422) (lf 13060772241828601151522) (lf 10200743943)) (node (lf 53328528777241) (lf 4899512325) (lf 69826572574823) (lf 15302098972))) (node (node (node (lf 110511187370117) (lf 1867971) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 1712209) (lf 572024230804963390)) (node (lf 29139004465171) (lf 62126769446929) (lf 123160135155868) (lf 3244349)) (node (lf 7969714099905612644488) (lf 864792845495992488) (lf 127558852591782) (lf 1597575)) (node (lf 123708011454623) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 7969930299079227113608) (lf 9445818464107210014896)) (node (node (lf 385041) (lf 1867983) (lf 385041) (lf 385041)) (lf 128104984289417) (lf 8265082710607389065360) (lf 3227907)) (node (lf 99516339626117) (lf 8855301943827497320616) (lf 123710025162911) (lf 3195211)) (node (lf 10537312397) (lf 1581121) (lf 132506789388457) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 1925327) (lf 1876149)) (node (node (lf 3288473613) (lf 15436906598) (lf 3288473613) (lf 3288473613)) (lf 128654538801314) (lf 52232641372183) (lf 3293455)) (node (lf 118209782161559) (lf 101716973625493) (lf 141302345474265) (lf 3342691)) (node (lf 1302679) (lf 140750441808032) (lf 1639371844329750604) (lf 92369446043676))) (node (node (node (lf 40134925950981) (lf 139650862661696) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 15906611405) (lf 8523833435)) (node (lf 14027202705) (lf 11879702695) (lf 123159866687688) (lf 3309861)) (node (lf 119307280507029) (lf 101167352037526) (lf 1892455) (lf 11274616839)) (node (lf 35736342700049) (lf 125907571875973) (lf 69826438324271) (lf 11544100904))) (node (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707362447494) (lf 53331750395921) (lf 17181958382)) (node (lf 29139004497941) (lf 97318524526761) (lf 1826911) (lf 3211583)) (node (lf 7969822190145161560200) (lf 864792845361676440) (lf 62129454243913) (lf 1695751)) (node (lf 106113677893777) (lf 44535120453701) (lf 62129856946257) (lf 12215222326)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 8560262142083443753096) (lf 9445818463007429755056)) (node (node (lf 647199) (lf 16107823216) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 745555) (lf 3293443)) (node (lf 30238247673875) (lf 3691421747) (lf 8265145767599913156766) (lf 3342667)) (node (lf 121506572181645) (lf 35738221944865) (lf 1049465172316979368) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 1053962173398220994) (lf 974935)) (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 11611185293) (lf 531476438915268630) (lf 3211543)) (node (lf 7895918115861830975622) (lf 1499191) (lf 8302034753247350751392) (lf 3211631)) (node (lf 18144022470681) (lf 565315) (lf 132507057823949) (lf 105563585773596))) (node (node (node (lf 40134926082057) (lf 1695811) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 663631) (lf 999484)) (node (lf 5570207763) (lf 16040452263) (lf 6376087635) (lf 3260711)) (node (lf 119307280507017) (lf 101717107974297) (lf 4353927054535982596134) (lf 12080021511)) (node (lf 87045020344130017658339344) (lf 1026930679425286276) (lf 132507192090855) (lf 11274838056))) (node (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 62128917192721) (lf 141304358904033)) (node (lf 3556974613) (lf 132503030849705) (lf 53332690001951) (lf 3326271)) (node (lf 1302675) (lf 4094074909) (lf 57731273269289) (lf 14362402902)) (node (lf 123705863905425) (lf 57729796874249) (lf 508967238281003088) (lf 13423181896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1867948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624741008) (lf 468418346611146760) (lf 132507192107241)) (node (node (lf 112710479126669) (lf 131954818023496) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372936) (lf 132506252353741) (lf 141304291786944)) (node (lf 83417800140907063963435012) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 33537319477269) (lf 69823350956079) (lf 132506789404901) (lf 15435874311))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 99517145063587) (lf 876635) (lf 1007715)) (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 1433773) (lf 671812) (lf 3227913)) (node (lf 84022336846697872777953286) (lf 1482805) (lf 6510329888) (lf 3211615)) (node (lf 6375612447) (lf 106115288670369) (lf 7315742819) (lf 13892780056))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 14027432133) (lf 7986798679)) (node (lf 10805715085) (lf 3288719399) (lf 118761685827734) (lf 3211553)) (node (lf 18143619751945) (lf 531458844581576742) (lf 7181492323) (lf 3252619)) (node (lf 53330676293663) (lf 1630403) (lf 1957999) (lf 13892812828))) (node (node (node (lf 92918464454789) (lf 15033172035) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 1695943) (lf 69826438225983)) (node (lf 1220629) (lf 35737416572945) (lf 123709890977949) (lf 3309873)) (node (lf 119309428072601) (lf 106115288703129) (lf 130857454854342) (lf 12886007872)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 140203773485287) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 128107668906181) (lf 141303419363505)) (node (node (lf 112711552835717) (lf 15033172047) (lf 112711552835717) (lf 112711552835717)) (lf 97318121824393) (lf 123709085524113) (lf 3187075)) (node (lf 86321931657349) (lf 132504104607913) (lf 140202833862875) (lf 3293511)) (node (lf 10805813397) (lf 11732417495893667069982) (lf 132506789404841) (lf 17046683655))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 1794253) (lf 811059)) (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433763) (lf 557076) (lf 3211535)) (node (lf 118207768879251) (lf 32988906012692) (lf 123710025212113) (lf 3342687)) (node (lf 423372451981025302) (lf 106115221553312) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 15302393920) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 14832738501) (lf 1007723)) (node (lf 11879456905) (lf 7449468967) (lf 123709622509721) (lf 3178789)) (node (lf 17593863946248) (lf 101167352037526) (lf 15638241477) (lf 10201653272)) (node (lf 35736342732817) (lf 11953832472922519257092) (lf 62129856897071) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 15435874371) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 53331750395977) (lf 572024230268092478)) (node (lf 1946329107) (lf 11215908654132681310224) (lf 1008927827197264028) (lf 3277117)) (node (lf 7969822190145161576596) (lf 864792845495992472) (lf 130857387475110) (lf 13422362631)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 8560226109437932765320) (lf 8892402629997261095088)) (node (node (lf 647185) (lf 15435874383) (lf 647185) (lf 647185)) (lf 128105521160329) (lf 8855378520966094717072) (lf 3252619)) (node (lf 810731505810817156) (lf 8855234388183685070992) (lf 140202833862815) (lf 3244363)) (node (lf 14832345237) (lf 35738356260913) (lf 128108474212521) (lf 11543969816))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 1794243) (lf 1867956)) (node (node (lf 2214731785) (lf 16107995248) (lf 2214731785) (lf 2214731785)) (lf 11879686309) (lf 531476438915366982) (lf 3326223)) (node (lf 118209782145171) (lf 12416622757) (lf 141302345474257) (lf 3195245)) (node (lf 1826975) (lf 1153027619828400288) (lf 132507057873125) (lf 11544002588))) (node (node (node (lf 22541666230281) (lf 13422362691) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 14832738445) (lf 8255283261)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 123159866687640) (lf 3326245)) (node (lf 88520954929289) (lf 12282282134) (lf 61029808365639) (lf 11275395112)) (node (lf 53328528744465) (lf 125907840311429) (lf 69826438291503) (lf 98967321215016))) (node (node (node (lf 110512261243017) (lf 17046683715) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 62128917192777) (lf 17181958366)) (node (lf 1946361877) (lf 106114751783085) (lf 53332690034775) (lf 3244351)) (node (lf 1302685) (lf 35738221977629) (lf 62129454243881) (lf 1105999)) (node (lf 123705863938193) (lf 40136939708425) (lf 62129856946225) (lf 12886310976)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 1315073083908046852) (lf 647245) (lf 1007735)) (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 679955) (lf 3326211)) (node (lf 30238650343447) (lf 3557187619) (lf 9371954918371161129118) (lf 3178833)) (node (lf 990879889489035404) (lf 35738289143856) (lf 1080992019110232232) (lf 10201096216))) (node (node (node (lf 73735) (lf 139650191573046) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 1679437) (lf 974903)) (node (node (lf 5436088337) (lf 139654083887216) (lf 5436088337) (lf 5436088337)) (lf 15906218149) (lf 122609976533143) (lf 3227927)) (node (lf 1253401) (lf 34638307680279) (lf 9445746397716005191840) (lf 3244399)) (node (lf 35736342749213) (lf 581699) (lf 132507057823917) (lf 10469531676))) (node (node (node (lf 79790579942186610048679940) (lf 1597519) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 96218610196643) (lf 647239) (lf 884796)) (node (lf 369322658711633939) (lf 1450033) (lf 67076518273106) (lf 3309863)) (node (lf 101715094446217) (lf 106115288719529) (lf 4353900032388126785574) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 1026932878448541828) (lf 140203907735787) (lf 13087604776))) (node (node (node (lf 7379454317793297612932) (lf 117661166649416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786647049) (lf 101553310987325458780586000) (lf 141304358904001)) (node (lf 29139004465157) (lf 132504104607919) (lf 69825498701855) (lf 3350935)) (node (lf 1794207) (lf 1423172670715232284) (lf 7584161865) (lf 15033171975)) (node (lf 123708011454617) (lf 468418346611163204) (lf 508967238281003056) (lf 1409103))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ce22784550aa5255e1a983510262255a538c5950aa529be132835094db186c30e84550b5210f2535c1f103fe13b252cc0350231262e26883eb14d213ac2f4c4e1098114be26983eb131629a420d89fd087a14bc24785e914b21322534c44f0892104a533c3eb0ace13242e3890a94cb1a044b04a638fbe241c3da4903920616142bc87ec94c30f141e384129207240c3f04a5f8eae16143b84a5d8206277a52dc46b08d219e249dc30d1275296609980ae94af01c406b48db8862236a52ac46b08ca186a529c65d14a318a42534a4f893612ea526c42d086e13aa2e2c4550b8a292e21d84ea949311dc3024a4784ce17ac2b44a4592d60cb2279c0af0bca185430c859308921252276c4f3085e13b2521c64d0cb9290618783b6947f13d42624a3d8b5a0ad251dc179003528e625084f7096d28de326866c946702145194a3592d225c4519c1ef033d28c6328864f085128be3a4868d000d28b63a38704945703f408181dc944b04840a64a23909a214c3458a23144928a603b82a0944b149427a84fb0cee2152511c84f0c6a2044423884108ee11cc4c285fb144628943ed4a2788ee180a512c84f108a165c24d86351022211c4208473130a16bc3fb82350aa60f242534a23909e126c31e86351022211c420858113be03f40828103094e288422285b1144a13dc51184290b8e1c5c301874708ee1c141e74a2592ee149429381a308ee11f41e781dd0e061d2c3634a2389ea13ec33988549443181423b84411309260620a89810839287e08e814c8d4f1d1c3534a1d8bc2159a50dc35f1289286618083b0942f040c4f9c9f3065d28561b2833a94270de442a4a118e3a10a2507c0f5065d283600386910e961bd41c94a0b863a0d2a504c47908091036262840d0995281e3c888a112d1281607e8150940726ac4a24a018aea0f344ff855f0ab6094c2e488de93ff151c2a488de93fb0fac2b349fb8c5212a24fcc11f023a239a4fbc477080d27d619889f38c6212a24f8c4f5099527be123828693db0484325834893d70c1c17b80ae91a70bbc46980a093d3171c30c46938d26279e35780a093cb028438f87490d59278e134835093c3074c1d249df893612a24eec0e70951276e07b89c493b311dc29549d787c2159a4eac13706a9274e31f883e93a31c5c21449cf87de136426349cd8936129a4e5c04f051127260ec814a938f04d41a949c5839a27024e1c3c9095d270602e8150937f04d44dec36306a526ee048819e937303f425549b781fa0cc24dac2df075d26ce0ab82988e3309841a8469b88521a6c38c49b181220b0a4d7c05d029926b62df89910aa526ae08d814a9353180c1ff85c707c215ba482c1eb1209269e2c184770809269609a835493470fac2c4856c91df192447749a18082010c1a5499f8c8619344ad499d84a215f4142499b88aa16ac21e499981c6138c0c148d983f60c3446c420d863a0834110499781420e4c4cac6b30e821be24c9c0d3015d2646120822d0035263e17f85170cf126362f38674931714342604989826202ba4c3c3790cb90bf617e80ae85ff0c4c17f80ae930b196431486510c9e12a42538429020a1c4e1e787130e921c02347c68f0e2610a24c1c74b0d2126061f8859107d925fe272867a92fb193432d48cb8c8a0e142e68577119525ee232846b0c2d25e605c80b7074506de0db84e50a3d25de24d84b892eb100c05d83fe8ce30cbc31884aa8cdf19c430f866e92e71894315866c92e302144b4496f8bca0bf430d496d83e207cc426495d89a625724b5c62b0cb925a6153895e92cf0fac26549658e2a10a24b1c5170ced252e430894a92c3144c33b495f82ee02ba4aec1f302d9252e49e859712951a8621486a10e39256e27d866c92b30a8410982a292af09940574955860a08d4151495384520a7a4a8c231060a0a8a4a7c269053d25362f08674928f134c26889468e1b1d04386494b8856119423383df0829097e12f829c9293006c1e283c70831251e49c88a2928b09941a7494380362506130834e927f0bec13282a0927b1194233841a92770bec0574939893612aa49bc5bf061224d624686830c3924ce1bd865e92630c041188365053124be4978301060a214a497c7f7061e202a496c301125708d42cb829c92530dac1808298924f08c4403492586d20dac408492389a607fc0b949219042164c412491f8fc2220c2ca8886923b0d9c1b487da8dbb1d0436e491b836e060a48cc0a108521abc48bc74b0e292456128857b0505244e2c58568922306d4072813a921f13ec293490d83960e92485c4f50cd12426128855c920f13a4273843c920b07f405749038af62212480c0a100c61ab43a486a291ff19242ae862f069523f62d7865e91f71c4435bc0a10d421ada47cc08501ad23de10b827691eb0c241da48f3860a1ff2478c1ed040202ba477c251068d23b632488ca91d707641d048e9810a0b0a473c00701421a44472c74b0d5d1a5e00386970d29238e18e832e91c30c7419848df800e237621486950e8e1c5a46dc43b09e123661b583b891af040c19748d581420bc4469c6ad0e921b82468c1f703ce02ba467c1f9076910e621c801a919b1abc35886930d2e1a4435f80070492049a465c2510aba18bc1a348c984aa173c2ae48c7824a13f41c188c5897218c41a448c388e614aa460c4f70a4d) (q (ReplayFast.packedGroup 6 0x17ac33d4ac789da18fc0cb8807063a04fc0398ac709a205b408d834b1593091c12889a310112b1e05180a5016220142c088070cc218fc18e87ff0ff21d6455883f3100627344ef8acb0792041454682e3157e20242c4855309c6147410a8a3d0cf52afe12888ef06960a140928ac891f300545358ab109da066c47c8ac706020bdc55f863f0ec6257a55fcab109da2afc023895e957f0b7c5588abf027e0fcc5668049007a1ddc3b5804d0f021e343b1875715961df4268816d082a039c4e14acd9562257c2764acb8b02277c5658a8d05112b2e2c0831d139a277c510802301e22a34382865706592b1e00a819b156223e455f84ed14d604fc1f983b5075e1a141b58661158e012401e876b008e01343c687630eae18fc18e8581033a05b43c284d10efa27344ef83c9020a2a3420b85890f120944477834b050a0a0c09280b905c62b261c880610d4e1bda563c01511f22aca562c2e305d62b0e1c88995932a0282359c7410d652a361958a8d0cbd2b0625a855e957f112424c498b88fa0bac30148f989da29ac1838073010a13ce06b844914f9066e19384f309da262c47c83090336011c5598ab983ea01d455bc371075d23e63fa879701fa238410c84a9095e18a41e486590b5e201c2c98552833713cc4c584ed064e0c2447c8ab706e20ec41d7867f03362acc3b1874f0f2203f432688e10cb208642d782c2956f13b447c83090b322acc025874f053a03f455ac21913e90676073819d13ea12a410c862905862ab62d7865891f30c240fa88f893a718e44e9498b89e62ac4276898b008e2ab43fa8a730c7e0c745358ab107e60ed41d78ab70cfe056c40181b708192ab6279898b008e01cc5594a7794ee12ba4c5ca6b09e62ac427683f3155a2ad43ad87f50faa18fc18e898b10062adc539c17705fd262e31f831d09a2262c40482510696201c08d859302da039c470821909c629cc2754ab78ff217cc24d83b50cfe20343268ab6956b13cc53584ed06122ae455a80490ec605b4073819d11c2086416185bf0f092ad6535830915692af622a84ea931716344c54abb863a23ba55cc4f314d60c242f983f309a22abc1da867f156a1dac3c887630efa193418e849b156f196431985a7131d2ad627688f915672ac44b484ec956310ac21984ea955f18f431f883491f3124447c4aad94d60c3c555c36b075d2a5618e834689e713cc54a8aa506121a0c1938aa986e20ec2553c5c10c312a96184868314d60ed2536ca6114d92a8e06b8457010a13c254ac3270b3224dc31b43df878a0f7a279c4f3101a1934400875b0ff61fe424686830be60fcc521837d0f6e07e448386590b46263c40184cd0a86145417f83b4931f126c4e684a9088a04142da83cf145a1ce2279c68309e6263c549ca9d0f6d13ce3418327152a2a4c18e86830612148433084f315460cbc1be88cf0f992a8e341830901ce040c07e8aa10a660ed2550c049008e1d4c4ae874e95271a0c246830915260c9c54a882d120e2a7e3dd8a9d86fa285a54dc8d70f6d263e24688010eb61fec27389070bbe263c40087fb14da164c4034a9995221f4a54ac42b08662a5454bc18509e12a56246830908d229543e3859903f20ee42a184d306e12a4e2ef85b90c312a461be8a8f8206238a299c53311e2179433c49ad81fa12a24c2c0af05ee0ed2297c0fd13bd13ce18485bf0b26187452a8937092213b43c088b309e607941da40158fee14bc3ed8829064e0db44c2884f0b02214c2bd88510ae21d9c4248843135a138c00a4a8b82360d2a4d6c52f0fb620a4193836d130a213c2bd88510fee160442985bf0ae218fc3b3844914e608b44d685e10bc6215413889a30ada212c1f0849b14860df43de84e9096e13ec42649ad8c2e15a417c8270802b16fc275843d091a177430b82f9135a00541388568935b26b41ea82ab0035261654581030f7a1fdc42488431502211c42083f3151e261421f8a7c951f213c54580fd0f3a03c408280e7063a18fc420876507e62a3452286570e0a129c24d884b09a22a3c123825113462142547c34b050a046c02781708e0b12942228633079e169c38187010e0a1d2c3a487470d4a1a3439c80070b6a0924141828505d60182546c0f1020a0cac10d8a8914a52a2e420876507e6238410d821d095e12a4314849f0cb22a2600384450d3e0f3c37f8706950b0df4197452f8a5e165c4274a778792154a297c8290a5e1fdc53b8a8902061ef42748a8495130c744248843065e0df4543c7bd150313a45404a859092210c08187bd1503139c156843c94ef29dc3fb8a81109d2a0e3148658950308d42a98a7f889e29f627184ea94f704bc2624a778fee2124423884110860fcc2d78455109e16fc2dd8853087a138432f865906fa18a432687bd10aa139c3458985094e11042fe85c70cf1235e1be88d68a5f20a42b8852f0f3a03f447084a9095e086431483c9109e1964511c5af0aa514be03b8a7d10aa29dc03b85710fee1d9c42488430a5e212c24d84a9094e040c1e487bd14f6115453f85f3109e16ec21e84e7144529fe22a87f71092210c42985e10b7210f4270867a94f715c453d87f694fb01dc2b887f70ece2124421864d0cb216bc53b852f1096126c25383c914f7213c53cc2350aa514be297898a94ef1fdc3b388510ae624bc427892b054e23da53ac1350989) (ReplayFast.packedGroup 6 0x13d42e3856f0f12173433d879089e70c1c17b8acc833b0054206819d09b213cc024804d0e9e03f4254849b098e1df2279c4ed149a0c9c55981f5075e138c1b884eb02f20aa422a89b10466006a0cec40d002a2b243b1831d09da2684279836b15921ddc3b587710eae067431386290952129c08280f1079628c4271871709d61d1c22a89b10d2a0864389c713000d067656484f306d61e043c28a6b09da0674024804702da13543ab8a5f0ee21ddc18e89a10cb216bc4ce878d08ee276429281a709ea0ed4271868509d626c433d82190b8e27d430182e305d602843628a2a95ab19ac2e3856e933b12c43b8831d14d604fc2768a4d0be60ed433f8791133a161c3c488ef071a0e2c27184eb136208644fa80f10dc926762588771009a012c004831d15aa0e341c58ad9043227d407886e50ada1e22372c9a104a20d2c4ce828300b604a417986c10e821b9256cc9b115af0f6c2a94ad5809a012c477866b0f12171c2b54ac989da29ac5268ab309c613ac2248179154601944d4c2a9003513ce53583ae881b00544148845109a18fc18e884710821d942768ab109e6214c345857f08ee149442784f5081a0b7c30286030b6216cc2e38ac90fb619e442a84f90b9a199c2148851068e1c5c12382490e8e26a434a8731079a001c2a6849f0c9a18ca569c0a103ba1b1635687490d892b263b382f50606257a206c4ed0ece29342068a7d88aa29f2557c4ed14c3066416144f389da1d9c55884f306160be44af44f389e6213a389c249042113ce2df84ed0ece2934206cab3010a0a5e16181791321066e2df8a78802b0fcc00a819b09e6103455782970ff21ffc3fd880110161e5c07e85c5120e168c4fa84a9095e18a424e80290e26196214bc2970b8b2a742e287930fa21d443df87c50f6a03f4491c9f50952087410d8629093e127400386590d3e16c42d986a08b8b2a743c980fd13ea12a425782190c520f2432c85af12461f3214bc95d052e0c042e28a61157f1db45404a618602171449e498d8c9a27d425484af0cb200a410d849f093a16cc46f45c58f4e171407e84cd1303277c446493d860e0bdc4af429783f20c9c14b8ab68b8b0c743d387e50a5e223456c8894852f171414b49238b2e154a2e2c46508ce1e9c07e84a9095e126c1e4888d099a22542cb8412852f07e42e288cf075e14dc54083c5078e298414b84148b8b07e429a83b4881b066c557893d0fea202c18e8a9b063a20043fd84d314d604fc483840d05be248c3ea85810b8a094440489810c9a2034340898c930316043fc875907e6196432e880715922afa2e2c34b050e046c02785c4924720043ad87fb09a60bec186836b00ee02bc49183b3026614dc4018ac713011036535840d0c9a2034568c68107691036535831d15561f542c087f90eb204fc1f986590cba201c2068abf957e200a206c4d315920d2c08d83b5032e14c4206816c927b24f4557caaf14ca274a49ecad1033604fc53584d3127a0c0456a830705ee0fcc54e87d10ea61eec3a887bf0f6a02bc18e858112c62b5c3268a430cb22afc3e481330a2a2b4c2614ad1833604fc53584d3127a0c045688ad587e61dd442e889d10661f9456a831d0b021a04450864d0cba196444a8ad9157e223256cc46708d2130c08d834b048e09444d1889895a324f417b8307027e2b444af49638d02258a568c18515a12b5623484650a8524f649e8a6b03360ebc1da836b0d0214dc2988ad495af235c3e94ad591f2236c269813f07e62a743e887bb0ea21efc53187d3063a16043268a430cb21f3455f87c915a6130c08d815b0696106c12885890f9d2b4e1f083eb0f9e09442e6856095a3065c5504abf863a2afa563c3c9139924f653588cf0a6e0ebc1b585310d02066c49e895d905a20cc540493d833a134c1f9831d13422b1c233885d113a1f944508581112a24f4027815b12ba0f242098589113209442e682850aba2a34567c62d0951257623389cd0986223249ec4d312ba24f408d85890696094444c4ac7863a2684269813f07e62a041e283bb078e21e453087df082a1934521857102b619642618865157f27344ef810501e20cac3824ab990ea2a02544c6d90da31d2c36844c987d6132247cc42b086613c228ec11b02dd13ce00a819b07e6147427987f90ffe1fd4405879701fa238425484af0c52127401486590b621c4e2d98713085113ce27986230c7e26b43cd44f3956213b41f984f31572079447c82df06020bdc54480ae91f32ae40dd84f307e62acc3a788f90eae03f45028a8904fe27d255cc4f309da2ac41f98ab905be0c0417b895f15131ddc3b587810f1a1d3c3ab80fd0b0227d425484af0052086c24f8763063a26845448a20957313cc19383af06e22acc47cc047009624ac3c244f389da0c9c0fa8307010a2ae4279451d956213b400a819b11f21d6c3fa880b0a3a2afc56382d3062d2b2e027816c958f0bec4af4abf85be201431f831d09da1ffc3fc875914d604fc1f98073061a1f545658803100e1344564834b023617160cb816c8a3b202c31f831d09da17143ff875914d604fc1da83af0d0a0dac33087d50b02201c0cb8ac70a3a134456483470696046c0d4816d009e2b14143451d900a1604330863f063a1d6c3ff87f90eb22ac427683f31006277c5658105151a0b8c1758abf1012138c0bb80af0a3a))) (q (q (ReplayFast.packedGroup 6 0x3f44f9424581fa27d20cec4e3064e10341d7835f081a13ac22b8455136208542248a4d15660a5c0ce8244852b1d9c5588a4d12d2138c154899b0326065c0cc817909d6006c2278449033a0adc067803a833b067416142938b7e154a0cec02d154500561dd87f5063a2a6c00a83bb0ffa1fd440087fb0fee067427481f9120e168c372857f05261a0429a8531101a193452186590b5e16cc4038537075e0b7c50080e701fa0cac3cb8175009e0a243ea8295052201ac56b4a0190021d6c3fd87ff0ff21d644fa84af13be2ae410c83c910061f542a989918b160fbc2604537900e16bc31f857f063a1ffc3fc87590a6e039c08280f101fa0cac3cb836b0faa2614401899102360d2c1248251119b001c34f86ff0e3a1cd4214854d093a18ca29bc7ff0ff21d644fa84a9095e2ae410c862d093e12741e487d50aa60dac5668796852718fc2bf85a3063a1ffc3fc8759140220343268a430cb216bc2d98807076a0ecc16f829301ce041407880fd06561e5c1b587d5119a0a0c14488030492093402d84cf000e14dc348838d0d250a4e3ff87f90eb227d42578ab904320f243ea82930aa5280618e87ff0ff21d641da83b305be258440189df01fa1e5c1b587d50d42233419646e587761fdc0ce880b100207e43ad8a730dc9257653983b489e703f447143bb833a0eec279879b01fa27cc1be895d0f7513ce1dd8015033a13cc53088f9064e2a743c987c30ea603f44fa84a9095e086431483c90cb21f342d7855314021f441848aa5054e23c2500c0fd13ea086425783c90f9a16bc2a98571079612a424e849f0c5a00a43e287bf0ea223e446d831d0c7e16c455c842914c61c5c38a858b0e8e1d2c3e786950dea2324500800707ee094c502814d068e15740d185cd07212a963418595153f0dc41dc4a61954a0c7431f89a114c211a423387a701fa27d425484af043218a424d849f093a0f2432c888d112a16bc2a98a9f0236132a54fc8950796217422d863f135e05343f283f70b2a162c44e8a011131298631f831d13422984180893d0eae1db43bb876b0e9e241c07e85a3095e0f2c55c4a6195021e8407e88e10952086431486590b5e29821ddc19d0776257454f43bb833a005454e83bb0f862a9643e885915010eee27983bb033926460b684c3009e0f8414485fb080914de1a4866b023617dc4c843bb953a0eec3b6877915021d4a1ddcaa5153a29ac1dd88f90fa214dc3e98681076a0c1c4b145378afe18fc54e87c50f7e23e418e89a114d604fc3268a430cb216c42d9853705be0c0417b83070f6a02bc4c28ab90f92039c19584cf0266264656582888a6f04fc47c8a9d0f7e1f1432686590b6216cc3e685af14861f0453583b5075e14dc29a853106d61ed44c287c915a22b6416182a7132205f40574ad195a22b6622b84e309e12b4606b815b09892ae64fa84a9043a086c24f849d11bd26162bf863f063a268446682e305d617dc33488dd8a0a140448c43bb94d60eec18388dd0d02296c4b1c68112c6261246ec3bb06020b7c552863f063a04fc49e846b08d2116c233885d113a22843f2857f1486233444684cf0986046c1a5824704a215bc44c48cd8c7e0c744d0849b139a277c1e680f106560a24141805b07ee093425d8125119a02821ddca6b15a20eec43088a10c9a19642d7889503320a5a1ddc63f09ce2a9418e89a114d62b6446783af157214dc29a853106d615fc54087df10f2193432c81990b6616c4326885f078e0eec1618177054e086405789f515460414078804f02b60a1414484c3049217dc43280070cd2140446e4ad98b5e19643268879120e16ec45c4a8786121b9634183b489e706744218849153a2a1a0cec015149a2ac40ce87f5100a1ff440384f309b21e5c07e88e1095212bc10c862909360f2432c88030b5e154c37287fd0eb616542c5880b07de11dc26084f50a491b963ea805d135e1b9408d880b134e0f842634acd8ae20f2c3ff87f90eb216542c5880b101228042e6855d07ee19ac1a1814c89e713b43fb88050ffa1d6c0c28ab109e62b3416f8ad90faa1614539880b08ee149430184f515b7171c33d4ad985f60c344af4acd8fee29ac09f87ff0eb20ed41d7867f06d6202c3ea857f08ee276429281a709ea19ec2e3860305c60bac56944f3900a1ff4403831d0c7e1ffc3fc87590fee2034326865909e60b7c566880b0afe11dc4ec85b30b62149430181a709f2171c2e686670ba210a440483470e2a091c3a5856f0ad21abc1f0858b0142101402d87d4959b13b43ad8ab114e513ce40687f714d62aac3ea84f30d0a0ed2279c7fd0b0a201431f8ac90c9a19642d7813f100e0c743ff87f90eb217cc37280f10d4229fc27988090b0e154c27184eb042a10c422482b505b6185a279c4f311dd2b2624d89cd09f60fd2372c5850b5e201c31f87ff0ff21d6447084a9095e086410e821b0c5a127c24e83c90796001c2a9869f0b0e1bfc404871d04a215742d28428881b07d4559419d833a18fc372840c955f19fc2f086148dcb1d8c2768ab1149a138c275845502ee05e441c899113d62aba362c6c501411a86078810504360cac003865d14a61a7c328864f07961a82279c38d07161b921fac52507ea12da0cec015081a13cc0ce499d8efa13d426144f386020c2416f84f3009601343c087710f1a297c23b85250c06) (ReplayFast.packedGroup 6 0x28447287368d2312943e687c50f7e1d443348a0309f613e43e787c90b0e1acc1238249134615b400387c307c21a7c34886ff0e961c743578429014211144ba46b386960a0c142812901721b04349c6b3014112963e687c50f7e1d442d285a70cd2280c31984fb0f9e12943e485871442091c12489a30ada001c3e183e10d22100c02d869294430d2c10881291307001c4c186bc8e6b193451b866b068e0d2447784fb0b4a093409485d90d861bfc3a24717953a1f143df87510c9a238410c87cd0b7e196425484af0c5a0f242228553157215c42c385a512121f3a389c6250c7e235c3dd46a18572034c39a813f153a1eec3a887bf0f8a1f443e9831d076a1a041d787cb06d61ed42c08923020a03c438987170cae0cb43508a8c8e2f18a4253831d14420b8c38b8ac5035a28c60d285268e2f193c1a388ef0492001c34f86ff0e3a1d1451885db08e617f2389ca9d0ea21efc3e2892301e204142c0831d0fa6197432c832b0b6616c44668695094e1c1423b89d90a4a069427a8ac515b6180a34ac62d093a10a438b87470d2a1c4a501c2510ac21574142862d094e0fdc38248cd868e23bc12488cc8e6b0af454c883e857b19fc1da42b985720af43d380fd0e6a27d2206c581140610344ca4a3b86420c7c10e8696932b19ac2ff82e31329280e07e864d0b9612bc32c84451571272e24f8632932b19a42ff81ad05d60e3e4ca838e91f32ae42a985a50b26161c47c42bd8572005419389cb0579280644c858b0acd1cd610c8861095218a432c85af0e69245e2838429122e1c9a4e7c691000d272e00b800f022e25c40cf453580ce0a6215cc0d3002a0ae429a8a61106525ee29e88908a6b2184232846912f614f429a83ae92f711a4235889112f60ed433d868492f718fc18e846710c21194234846b15561f9444a85bf12f618642c985870cfe21f444c88a115920944446834b075e046c261853582c614d40cf49a98b2a22524cdc5cd0cd52636128828492c70e341a481ab146d0b562c088b68573005415c85af0cb218a425480e705a924f627a867a85ab0b040cf42b992d2021451982c301ce2ad20cec1630a7d034e49e82d5033a034c3b3884912d1067649e8843055a212400a876705aa0ae40bd843d02f2067c193819d022e00dc4b480d5057611620cec76705aa005442182b903390b5616a879d15621ef415689630ece2124421824504321cd416082a902f605e40c7843d0036114401d80cd12d1258e16a879d0ece21244218015064e2ac415e87bc8b5704dc1a942bd8b560af44b145ab8e6a0b042d54963833e00d40bc81168d1b001c10f868d0e921b3a16ac2d51279250e289848d099a14ea483ca83095116ae4b4819f02f605e42d58117087a00ac46dc44b01ad1cd616185358552022c51d419d833a067a1ddc30b05f202ba1d6c11b048e0d2a1d3c0070a9a1a7c37f873485ab1d9c42489690ece210c00a8a33033b042408789a8833310a42ec87150e961cf200ac015033a1fdc54988010eb61fec46d83a70f2e03f4122821903320b521d3c3bb11b60ea41d682df10021d6c3fd87ff0ff21d641d387d505aa241c34086830a6a168c406880b0c9a160414a85b313950b5646d83bb0752138c1a884eb05aa085c21882b4874f0c3417d83a7015e042408781311285236e1dd88010eb61fec3ff87f90eb22a8c3cb80fd09c6236c3ea8963120e1a0434185a3101a263440549638f2e0914403821901fa20043ad87fb0ffe1fe43ac84eb087e113c22a855313be200c55c84a90c9e188c32c85b10b4a202c33f85930b0e203447cc4d907de19a4478c4f50981236e1af83af037607d40f28a03015d0eee40088db07761f541af830d05f60ecc0f28a808777236c1dd879701fa20043ad87fb048a086427188f10333241c0cb819902ee05e416982b3015e006c06789c3007523c63cb8245100e086407e88010eb61fec3ff87f90eb213ac21f844f08aa154c4ef88031572193c32c85b110160bfc2c985870272273a46dc19307690eee535836107650e9e1b0830d05f602bc098816b051e0d3a0cec015033a266c47884ed05ee0c1c47c83bb03da0e9c54044f182720d4a1ddc4ed11f223c41838a0106120c0427184f1087e0eec372896315650eee54e88f911b613b43a887bf0f8a1f44531879301fa0eec14a4a0191e20c1c17b88f9064e29ac1b08a01015e04c41b08352957f138433b48f191e2193455184e309e2115422b82c3043209143c9837d0cb923c655188f909da0a9c37288f1076a1a04559c7b30fa62ac607e8aa586fa27ca551ca6b14c30d841d74a01802201240048047023205aa4cdc19d127b2a743de419d802a067450081f913360c2418082df127a11ac44e87e51546298434086749547160442e877508b60d841d986810a6a228432682950b6616c44e5c65d13962ae254dc1350985272e073832b139605d249ecabf127a266a540c0af14e70124025834e933707e446783af0d021a0c1af83611336298622d877510ba227445087a70fca03f4526c40d0529266e2738a4d01fa27d410c899b055a25c43b6890693370b0c2d7899b052a21e2526c7a1150128060ce884910862a0214ac64d0cb1067600a8295033a1b941838ab112d1067600a819d0dcb012c0248356833b0a540ce80148a6f03f4197440d8b660eee2d88ab8852f)) (q (ReplayFast.packedGroup 6 0x2b8e22e84610a512b8622284ae95bf0144014828895bb11cc2924ad98cda2b5e546850695a30f041de84aa959b070c0d5814a9597127427c84de9307260c0954ac993ce273c38d4ac5834a069c33641e18d8a078255cc46308c219a255bc5d10cd52ace3f28ab2956b08f419d4ab3801e006400b87469557173432086689547038c08b4a998a5217e43374a8d893a12a2541c6030a4619ba540c11b06ad2646424899094f3126c52a495d801e2572538c041007e0532536c3e10b8e159a535c38707121a72533c4810d1e1c7a4ccc81b1331298e0ec81cb0f9529864198019001e005c3fd4a5581ee12a2526c5670ada0b742f74a3d88f211bc501495b8c86256a4cdc6411335288634e870b07cd280e27c84ff123127fe02b81d702a127e60a8814b00ae1cda06fc49f023a037a4b2c00f12c9273e24f84a89333006400b800f0f81264600c8017001e1f7a4c7c0a10e8617624c2c115033d25ee239891892cb005c00c874092c70ba41d1495d8032005c3a9495780ba269a49bc24d126d25563958506927f13d433b493784921cda488c3cd095d23ee22f88fb07d1057e14e815f05352406433888f0efe239a47cc2e50b62246247bc4930cfa1872472c361075e27ac43cc13106a521d61808aaa90e30ab400b486d80e6124406b42c185820afc01d4869863e0c8434b486580ce035a430c31d0691217e0c0843690b30a9c1548731015d210e42482ad001e212415482ad002e1f7a416c67f12b91a46325869080371e3400d48158f02210a3d0c74f0f411fee3b1882c8fbf1d9c40a47c18ebe1fea3b6c77d0fbd1da63c487c08ea71d4c3b4474b8f0a1d2a3a4c7910e911d1e3ab87468e831d6c3a047338ee21cca21ec77908791cb63bb872c8dff00f437f43c7809a0f1a350c04b0d410fc623383f087db119c1f643ef88ce0fba398c7790e610fa622f83e887cf117c1f343e588be0f921f4c3bf07d10f9e1df83e687cb0efc1f2443d8eda10f200cc0190879003e007843c802f005c21e401b90ea006a421c86900351e863d0801a905b20b400d48159086006a3fdc81500351f7e432801a8f8321c400d47698f82006a3a5c86d00351d2643c801a8e8f1f7c00d47418ff6006a399c85900351cc6430801a8e5b217c00d46ff8ed2006a21bc43700350f1e1e3801a885b10b400d43c5878a006a34fc6ff0d3d1bf637f86fc8de71bfc37946d78dfe1b5a366c6ff0d991b0e37f86c28d571bfc35544298e5a10a2050c72d0141001e39680068d531cb4354470f8e5a1c3a34cc7410d311ac63a386b08db71d1c36d46d38e8e1b4a35fc7470d7d1c2e3a3870a8e4b1d2c4b2471b8e96273a381c74b0e051bae3a586ea8d731d2c35c46ad8e921ab235ac7490e491536399854c8d631cc42a644298e3610a2050c6b501411ab635680a08d3b1ac405040078d3a001a34cc699000d1a7e34f8006919b0ba456248c986c6255a463ca5514d91cde02089f88e6b192c46345338d0614ca0ccc46303311c761e189fe8e2f00fc48047158c922322389c58b14f11c162ca89548d670d7c49f46af8b2624da12ec04304b9095e0218256824f010409342598086096212dc04304b515361e1854c8903117424043cf877a0f3a2ecc4630bb1176e23185da8a171184285450788c2141a284c4610a11018e01f806280c300fc030405f807e017a1f4c04507d10f9e02283e687cb01141f2447f88ba11fa095c041025504a6020812887b70f141ed407d808e01f203cc04700f101ee023807a892f119424b449588ca125224cc465093104f6024813c8277012409d46a185b223da13ac04b04e909ce02582728bdb11ac2f64271809609c213bc04b04ed147e234851e87b30f141ec43dd878a0f722f7c46b0bdd0fc61e383f087db0f1c1f645f188d617c21f7c3c707dd01fe023807e8d2b0b6c51e4197832e26620dbc469036d17160248910894b11a4232897a881b27ec32e43ad8d020eda15cc37d1485034e15c80d3057b2a743e340d3953a129406983af06be0ed41d682b90f261ed407e82bd0fa618e4326879301fa1f143df8751067a171420687d08b8b19343c980fd0f8a1efc3a887c10d0612a44fa8659095e126c10c85af088a0f243e488f90f990af63e287bf0ea20af449187d0894b0ae438983ad01a60c9c54e87bb0b8a2adc18e8a9d05721f4c4b1864d01a60eb43c984a50fa203f447082190f8a1efc14a84a9095e16bc2d985b1093612741e487cd0852154c1da87150b161a143a587cf0a421c9c2e685070cd11a4624d8121097117163898a9d0f761e4c25287d101fa238410c87c1064e0ed434083af0f960dc425485c5095e18a424d84d90f860f2432c87c908ee1f342d785250aa613d44c844a581fa238410c8a9d057a1f4c38b87b5052a12bc2d783c914e21f321d6c0d314c20ae406987130d421934389813f153a1eec3a887bf0f8a0c744b183ad0fa22aac3da8581094a04140788a43052a0cac2d985b1119a1a541c58633094e1c144c286b304a209241d344a5953a1f143df875114990eb654e8aab0f6a1c5c1da83ad0d061f2a1d6c0f1020a17cc18e8963153a1f143df87510c9a04fc32c8a430f9a0cac39a84a50ae215ec2c287cf0f860eb43e484fb131e169433443ad89a2268c1d68a66894b0e2c2f987c50ea2129434886670a4e149422180bf0b6a) (ReplayFast.packedGroup 6 0xf045c24b47913e2d1a0d8c0cd036130a62c58c2880f70d7c03d4bbf85c62efa609c5c11825303e2c48c0e81bf0c9406f4535860614d2624c5971891310e2cb8c42986f19fc61b4acb8caa2b2a47dc04511f517762c685dc95e304445784965900225921f8c04d07e10fbe02683ee98eb067c0458c7382f21d22633c8a1001e319a638c21704e531be2bb82e905052fc602b805117e131b608d81bb02dd0816236852a836306c41024c6b82422c2a2bac4770aea0ffa634c6b70e5e1422633c8a10032005c3a442bf86f20a5a0c9c083001600e401682b7057e035c22c819303052e9e2ba83e3174e12ea632c2690d6530c61868c308a6b08cc29a4b8d89f613e45c646b38b1615b203dc6b304ca0bec03d802d05350fb602683ec80f7029403d86b298c713c40574c61836a0d4a62fc1370995317623c81db0a55316e27d895b0c5212da62cc79918af0de43ce4c558c9a19a2629c7cd022a30e2628c1cd0a55313e1818067189b08cc15140e181c20d4a5afcb5f0975312e18188e8989301bc1ea8416988f09a41aa41b581ca06d2622c641070e175c3354c4380de08ec1514c418c9a266a61fc4fb0c9a196429285f516f930f611382370e9130ee34a867a98731d2c08687cc986f179433a4c358c8a2be44f384ff0cd930ce03b82a2986301d415141b5836a04f2617c50f0ced30b6136835480fb01f40b943df82de00ac0b9402f805e0f7a615c29b019e0a7a614c23b04520f1c2b6495d8f8e2572613c379184b0ba41cf49938362264a09dc01700320f1c3b6851309961304267813a97eb2fd41a54c2389f2149a610c4770a49307e0c3852a983b13dc1fa4c1b82060cca60cc377142d253e1b1894e982f09a460ac36306a103b6076832e982307d460845dd8bba27f2609c305136130460f280ae981f268c16e89fc981b16fc11a87130586114e019845307b5302e05c80bb0c0930262c38a1c980f144c33e8672980b02ec05b8528980709442b04a0f863a283a600c3e3096d2ffe18e832c97fb0c744f648f985da16cc47c4bfb8e4e14225fcc1d7029d2fde126824911cd2fd613e814c888f111c1ed4bef8c9204841f18bee97e707642934bf19706279a5f7c34b17db18c425d4beb87c6293a5f4c14d17cf03ac07d871a96af2d5c0a74be597060d2a5f1c44112312f861c2864515292f6e18e8bdb073d2f7e2d9891897bb194432e4bdb868e09ec1964bd983760eba5ebc39f074a2e5c1c081db12312f5617381db07492f4e27e84f712312f4607a8332979f06cc1a94b43850e2d0c1d2839f059a070c4cb4bcd84320cca5e5c387071224625dfc577177d2f1e2d88bc697930b9447c8919178f193c32d4bc58ba2172c48c4a3b866628ec1974bc3839a149a5e0c05b08f62eea5dfc5cf0c052ef606d8126977715d41f18404977313ec27e8996976f266c313855a8bf317e44bd86530cd52ed627a852897670f8c2b04bab8ca62eaa5d8c49b096d2ebe4b98346975b0e1c17283a29757195448c4ba98236130a5d3c62d0ab52e9632a866892f711f44bd42d78c3a184c16b85f0938b03d44e24ba38c62188c58b4ba187c6156a5cfc4770b06180a5cec1d907452e6e2218918973308e450a4b978706071c1d04b9586960d1c34c81a90d8204a25c9c6230936127c2af8b918e361c241f24485890a116215ac2d905690c463228b90856b085c15a42fd86220bf25c8c31d070a0d225c7c3c908292e361f28b8b8e1627425c4c48d083903ce02880f302a12e1e315866a93130d841a8835304de26225c2c4a10946237a5c1c323064a1c6a553c30b09162a9a5c0c251050d2dfe1c286450cd92df632184fb0cd129b632184b714da19a25bdc4af151a0f2c48c43b986120ee216ec2dd04e1090e121874096f31eec08a87fa96ef11f40eb852a96eb126c32184fb095212e40a0852696e71504208853e968b223c5a24b71860e23a25b7c49f09552db61b9833a96d7068c0d58526866b0cd41614b69859e0b2c1414b6784420a125b2c5db0c052d8e165819896c326bc0d189c096bf18b42af4b13945e2c4a5aec283048e0d425adc10d022a1cb25acc30901a52d5e1a18286956f1c9457c8ab712312d5634b86ed06fd2d4e222873a96a30b4448c4b4f84361c6a39dc5b508521cea5a6c0bd02a12d2e24e84a6969317543354b478f1e21dc48c4b458efe219c48c4b4385ce2d060ea83a4967f22dc456867d11712cf60e2811f029d2cee02e84029673172c3354b37875e13c44f54b358f96043408a8814966701742024b318b661962597c0bf0c092cb622e84610a492cae0a1828496530f041de84a695bf2b7c1e74b2793421d82592c9c102a212bc02883ce9647117423185fc964329c45688918963f1ffc3ac87f912312c76449886b0f06246258dc35907651b8637082f2963309241414b17868e24dc1a44b15945e0a24589c6cf04412c461f2855e961f022c01d4b0d8512082c1434b0b839a052a584c09108b127964f2847e960f227400c800f002e006a582c63d12ed2c0e08d835296030ba457fc1d907492bf631f880e95f70ba43fb4af9871a0e2c4f34af784920c8c1a58143050d2bd60d4814a83a307442954af3850600841434af1821a04543d04aef80ba0a12576c5490abd2bae020803f029d2ba622084ae95cf28b41e74ae383b22b8a572c05102a1)))) (q (q (q (ReplayFast.packedGroup 6 0x119617683a288b702ec301443383b60bb41d242bd88fa07420a4c1f110e904be1af8350814f10cc0978c9b109217cc053846708ca11a4235866109ba1a1444a814903fe332440d80150a7a133c269888d10fa116c5004149825e17cc33084dd0d0a0af444a80a70eea165c233846508260f240a4888d09361e9c64d8849137224e440d80e71731052623380a7112a11943ba8c490f4e04bc2f9866109ba1a1464d884908d21334261894b0236013c25281bb03f2052407b87c68eeb04bc2f9866109ba1a1443e8775057b14e444a8c9b1092029c3bc88010602034c15e4775825e1e9c2f9866109ba1a1464d8849094a07e43e380f71302129444a80a708ce11a423584c302361dd450044a5912a04bc2f9866109ba1a142908c9b094a005415e4775825e173431c87a70afe17cc33084dd0d0a326c42481bb03f21f1c07b84af0952052431683f70ab51cc618080d289bb332c26e8c9b1092029c50c880089bb19340978c9b1092029c42e87790eea0dac1af87a7106603f418e88d70f8e2004598830101a606ec0fc814b1122047c32c8b77151a16c455b445b825e17342b986390c9a326c42480a707c62e9c2b0899b0236091c1a1883306be0d3a053c0a70fc910d610588e68857086c46f42bd8c6a206a056c5b30cbd029e05382bd1995029e664881b02f202b40538432815b2004664881b02f210ac05682a90e6102b60f883950157022c0878015033d029e09782790be61de405680ab014e212418c8ca70b5e22544008cbd10b110ae6698cc910361e9c215845b086732fc450442b9002225421984350856086465e817912ba0df45e8445b8cc220046648a4d055209e440d85af025e225426e80ad04e6193444c899b155606b42e686390be6245c22d859f14ed245e40d87a7025e160413c862f063a157441982cd06a20d5c1ba811b072a053402b8cc689bb03f43d3445b87e604bc326899b155606b42d885b30662086c10e8acf025e173432686390b0221743ba845b0ab618cc5c684dd170a245a526c7a7025e22542aa85b10b661604450864d0c7217cc42e877508ce10d4235856f149a091c2c4887d00ba0a1c17582e30bee17ec3358669080a06b446e88fa99a732fc14a88a099a30d840f883ae993332641994ccf830e12a2666c0f1065d330663d89d0996f085c138489d823612f2097c46b08ca32dc44e812f0c263304341867d11422124521837919953306400889d025e32dc232846b0c2e184c1848689197f11a4235867a997b0904116873090b30b0c0458858825f04bc64dccc91936206a65dc8690659326e1bc846908d6290c65d4a5b83b61ada4d4c251068904be44e812f13521f9250ac233191918461188a14825f212465b889d08ca11ac0978cbf112104be30888330c7e21242b8889d14b622843268ccd025e1e9c64d81210ae2212430888330c7e227452d88a10c9a04bc3d38c9b0236333c4464c9b90ba1dd422d834b068a2fe41c5838d186a2fc45c18285004a0532097c89d109218444198433197a02ac64d888d1982206c1b38ccf025e0ebc0f88182999f119c23484ca998321243bc8433086a10ac18e88d7199d326e4248cbd14b62284660881b063a334444c8c9b10fa164c44a44b38966157a668c5871129333e400895d03e2034a660c367198133363088833048e094444c846708d615ba663c77508b60e3a308c8490c221e9c6638ccb9036332631a8894998f200407e8849196e22743bc846508d60c2430c80d303760eac662cb030295184665b889d08ca11ac3088cbf8d0632fa308ccb7113a11942358cbf11220d84308867f1142330c660888c99870d844e34cc189f62f642934cbf8c3232f6184880094b719fc52d4cbb8cf6228265cc0db069532de400889d0b7e225265ac325023a0d2a4afc01312bd32ce07e87ac9963209415f87b0869b044419d4345869a18941a24caf86f2290a656c62f0c420d1a541ca83074532ae38d872108fd32a61bc8828994f0de44be4409881215a41f84ca5904a0ba43eb4ca38fd20ba44584ca1874607641cf83790f31327e412899b104532763f588b50aee22da504c05b1411326e2be825107c6192c477855f0ac218b433384b6949710c45254c9981fe21a264bc0eb139d32562fa85d10a5614940eb8a029927195427c8669066b17d42924195832a20cc3b18c11054e1fd2159c61b089618520cacc93072a1d8c41987f5061220b441f864d075e325440786590b5e06540cf809101160aca0cac195066932563b180d2856705ec1598a6099273214648c80f191f18d441c4c8d81160b0a645c33b04621fd2644c66d05a219a2643c23d0fe932161ca8014856705e415987fa990707d4040819e99031a4c360812a98ff22e41c2883898fb01740a74c7b843a086c34b46c58d8a077a63cc97311dd31de18e864904a20d2a60ec5e50c2917e622e85f8956f191455b4bf980ae2fe25c9c3c11725303602c8a08971b0efc5c6431b860a303206fc0eb01bd0c5618a80a50635265655c899497930bb45e44ac995a22b2255bcab9156d2dee5688b7a972718b45c944a18942307262dc37713c12fc601f8bf0947b118451e46438c86316a5dcc46117712f162318bc492f711744bd4bd388c22f4a462c64b11892fde0218bf697470f045d148dd88c22372501c46114052e362308b8c970b) (ReplayFast.packedGroup 6 0xcec0bc8815047a20124bac70f04da148c4ba811106ba0cec0bc8749047a20324bac70f0a462784136811106ba0cec0bc8975023628cc60bc4fb160928ce3b6823d10052786387826d0a4604d44bac35d18b604440b58a73130e05e40628065033e10b421b84ea8e1f148c1ae83508dbf043c3e04523982e27842918a4310a9148e4f08811094a06144f0884d10aa1f6c40885230dbe1344487884a8dbf27843ed881109aa04d44ba884d108a215442781850a461a243ba864d0cb2005429589d90b5e11b442985870c3a0c2c38783570096206a291c84d10aa155419e813f0a460fcc268884b09f6126c67a8b0507ce068c38886c31465148e4268555067a135442284b10b0a148c04a80bd00b6282458686df050d148e426884510aa135429184ff034a28da291c58510821d9442384b10aaa077436486cb0d9a1c2c34983e90c9a196464484f90a4610141ff8055079621a450885d50b4e19ac31982c9059a127c63d828293c3278466f4cf9837e073c34e4c2d98f630b2076c32101d9337e4598ccb99be290a387c19f02c6332a36fc25d07d21c3c36f4cdf86f2207a4f0c555067a04fc4f083f309a233e4413881d09f633d458283e70e221b0c66f852699f30de4521878f10ee227c3f8865d13e6294c4b5865f0c9e194467bc0f1088a33041964cf589f62ec2510c45f144133ce1df864310c533c60208045149e1dea5c5c4fb12b6190c4e685250ca619541f384411715337e24d81c714672ef425449e1867a28cc4f088270f7232661bd8a4293c31294521878f113e1fc444487d303a6149c4f083a1035a31741708996985b32641964b518d3a29ac17083a2946728cc413878f10ee227c3f8888914261974529865f0c9e19441e58b510e7528ce26a81351466058c084810f185a32bc3e04a3399be05a45194cef878e132a676c2ad001d28ce5198ceb855233a65218ce786f21fca519ca4302f2135409a8a3294970de43eb4a3386f21f0400489870fe602045198a4b09c62664227803b04822082672c3cd094d33860e3852699bf271c26a4ccb94e61f9262dc15906a5274e084810f0ed9261e5e8826f06ad25d60b3835292d308ac11e8748897f04dc3bc412f805a00e420b40ab81562e9c31d863f107625a43d78cc3015618ec30f87a70cb902ae31f812f107218fc4e9812f12d21e6c05587d9097e1d8c2c58a4719aa21d43fa44bf8c7e337c097c97504d204bc4ba84bf19ba25a462b88c892eb12fc05589690f2a261c66187da8a6b100c4ba805e897f25a431e87a90c7a02ac3f3826906c6311c38c812d0eda212429a88028157316c66588c9097e0e5431f837d0f761fd415481f102f202ac3fd49b5936a0a1a665c8c918b618f425f836114e6271c1be87c9100607c442c4c5b92d212fc31f879b11920e541be87930f2e0a9c3728177112221740694625801e006466544bf98b612fc31f89690c4a261c3ce8829026a005446b87bd0fee33841a94ce398960b444cb4b5191a230942198c4b178e071c5a84ce18dca058c41944bf8c3e261c32e84bf0c7e20a431184a50eea005437289dd1065337e65488c8930f187c4c34cdb8376276262dc63d11920de44254b4f88da0ffa59bc2e918b512fe4b487ad12d218f43d48279064e0dd43ce89d3097e315c59b89710f612cde25f852112d218fc3cd863d0f521d343cf863b0c4a160466d8b370f460cbc4688c25169e040c0d287090d8e0fa40ef80bf00b6101259bc139026e01241f5858913462cdc137826d083602bc03487a099b725a431f83530f3512fe4b4863f0f3618f43d489d30f56336c3d885e1181212fc1a94cdb92d218fc3cd863d0f520ba42c08c5b0f260d4c372835109e204dc123826f04da0a0c14380af0f42086402780810f2e0ab40bd800f0b860f5c4d8803b01aa065c22c49d399b618e44b487b30c7a22ac66189d299bb04d46234cdb8c72187c509865c99b331ec1e589d099af0c4c30e4cd583f607a40574cd3821e2c3a665c0170f4133261c082e5073d331e0f780ae997f003c00b80190e9504ee007813a90930d8c4244cbd95b61802653c26d0ad92126539884892a709844a94c9b8476020401d4b4f8c4a0cbc196802501e22d3a631c073015d312e1748b9e988f0d8c6234b638b4a2d8a608c1090fbd301e62587e497a305dc0574ba78c7618f445344bf897e19ea5ccc265015d2e161e384c0950b03d45424b379346123c13780ae949b034c18387e4946b13342a14a19801e005c00c876c9403005c0078019102927ae2c28882935b065441e4993802e00644c4c00f0ed1260658189ae92e3178460349698c4626b24afc0190e65252e2c28581110d24ee1bc832e922f012402684c6920b179405748e7848e0d3a472c5e10ad1234617483a49193187c32e40a7814e257a450c0a71275226605389928277029c09d4895814e318a448c0a718212236053898885fb029c17e487d814e2cda007c0a7001d005e053801690e3029c438485d814e27aa00cc0a70031216605388e48a67029c299482d814e20b2424c0a711910eee05383ba9067029c51a42ff814e0bfa40dc0a712e1200605389048fcb029c4b440af814e02ba3e3c0a711a11e9e1bc88508ef306dc262477586f21fda26ec5c304820f5c2a944a586fa0de43de446b81a203541504469819a01e2233c06b0075)) (q (ReplayFast.packedGroup 6 0x1b0437382c50d2510463bc803100e6215460c87d306c6239c20c810f082110661b1817503de1072039c77900e60a9641381278c6a22e2039c77910aa22cc0188c190fa6049c25f8419054a01cc3bc885518321f4c20eca0710190a961f68855117230643e9880d054a281c0328c72883322ac4a0849b117216244e684a90792039c20c841d07c211b4527852b023625a24a0c8ab18321f4c44483ed11721e4440689df139a039c1e48cd3054a1d24096816d0376078c0f789d9015e22fc13785870ad90a961368ca70ade161c15282ab0bdd12fe45984bf101a250467e879100ca1f924a0c135101a33f4087816d037628fa093c779067a1fc445988bd006204fc58789c711562504093888900da20345c782a9025a1d2267ec2a90e912c3e3bc88b300622c3c4a0815b171f340c4064941827e0cf43f888bd1156049c444849b07e221544068c190fa60aa445c880d19be1d24096810902da06ec29584a708da2e3a093c49b0f1e227c2bd887707c628e425b8a4f09fa27341e583cd024e0c840788a13065d049e38e81271282157a66fc3d519a709046694ccb8aba189c5554171821604b40b84a3f947e149a61ec10f0fbd253e134858b1852253a519c04702e125d6096835291cf04b40848170913b15e41f1889d11cd1de60188779109a25d45198c990f9528ce1ae8111100a0cec11e822b102a04b461e49758ef2332c42647798ef2337c4ba884b09f61d94423813f093619345198a4299d706a425c4cdf8ef220443b28847006204fc32682b919be13d427d8a7510952e6664c8b99021e04246578ceb0f812c0e3a582a9100d1de63bc835d138e33ec27d835d160533ee31a88a48ef302d43bc4cf999f6208a66cc1790ed11de60188caf103a04d43bc4c4582ba207a616c0ed18592c0e5818976987b05c40b7804703c605c40b78cfd019a02ba587c1350e1d2a0e060852892d306ec0b6494785ce0e924a2c7c105521fca4a0c6bd04961c6a0aac5550e1d00c60188969137e22ac24d89dd12d200c40aa882706c633640968901987a0cea291c4a301b612ea0c5c20b0abd0556018885512d226fc1b18c1909aa1f4c0c58155021e04244a08748881f0c0c057418b80ee062c096840f08231d24154880c881f04c403b879106c6103c4068c4f046602bc132829e881f103c4068233161d062e3c88363150502d627d8d12806300c405a815d8c6a22b205ac031109a1dfc433888f0a4622bc4b4881f128a046c09a812d02b2057445184d5160a141420887cb06ee040c076832f0666251c315831f0052311434b890119f20e9405a818a88231e041b1880505521f940428303102a035c2088c4e928b26fc45189451a33039c4ef4cc7821e34624a2c78106c6135403b816b128a1b9c60c87ca8dcf331c3734d1982122052018c5230062346427a84fb109604d426883ef099534660188cd9023604d4582884a91cf12dc31688e70abd345e035810f198e05ac373c1e3015d0bc637382f09a2b0f8c2014cc780e207bc0b54bcb995e20725ccccaf0f712a0e0b581e303de2e624f0c1e3198d198e2528a42806325a44f08cd9009204b4098852309a2046c33181590061198e60b88a6806333c45e584fb08c201dc1f9836314de02bc0588031115217342b9866314d60d44385824707ca1582331c5cd09f60d8c4cd8a830cc60b7c401824705320aa4119876c97970d8c5e58a6f015d2f2e0588d0919e22c144458031115217345558add0cde194c32a8bca806301dc2cc82fd10da256415180310ed933664de896897332e641a74bb98cd631142e98a028cc7189c331855c93c327844b449f193e2149a4f0c9bf09a925a64f087f110aa22cc3c78cd9067a3454455849b0952039c4b487d303a60dec29383a1074a0b241738bb892d30d7419d880d02f225a24f0c9e1109a1d94423813f0c9a345432e884b09f6126c519c527199e337a4f0ca3319b2290c402837b0f960aa44f04d1592ea3362519ccd9146613ec1ae8b03160928ce5218cd906ba25d41bd87c910060444154817914660cea689cd0d148534462df8d0f87760b0a67dc7a7148531c61a882d918e133662918cd91022215442682b90c9a1d94423813f19f6212c27d8cde99f719343b28847027e04d426883ef13e2337e64485270a4a2b1405f8ad299b3337c291833d027e33643ae88271a1e207467d899e9a1f04d426883ef148627c4686ca371a170e642934cd999b21fc467bca4b1485336666c8cf69a130efc1e0886309f612da67bccf1195e21dc44f8a13115619744f9862b0c9e19444e68cf70cbd33662688d090f1e21dc44f8a13111219744f9862b0c9e194452980f119b20cb2684c52319d204d46814d07816e1b12387cc5b0e1d341602080450979340e154870e9a03117c24d84fb0cde175c29381c703b61a4c25486c1177933f616c834e98c7011c6314cfb965a0e2427d89df160a149c5de81db0d7e29aa62dc21706ad06de0db84ca8e1f0d5c16c82728a47148c1ae89e30e1e148c5cdc635109d1c3e3878b9b0f9632644594b9b98b61c3c67d87f111561f4c0e9889f10ee1e3c460837b0a4e0e9432e865f0a5613f417382e10c9e2e6a67dcc5b0e1e33ec08d8cfc99ff0dec32e4cfd94860dec60b87c899f7148c1ae835298b7148c4bac35d138d1c3e291870f04da25d44f0c11106ba) (ReplayFast.packedGroup 6 0x10d43928bd707020e6c4b989e683a7074c527473580b62fda23ac3d3007510d61cf83a1152a02f4163843483a71c241f3417183a62134018883702e21dfc447813f19321f2c23a881f06d204444e3880488eb0e1418e837910c211d45f045598b9a2eda23ac39f07420cbc16380bd0346040c36241d382e200c423a81d3147e2a4449288110fee08c419d810b02260aa43ef41d3993211d42ac8caf03a60da439a44759052193423a8cff0f7529d6073833a947f1ef451f89251022044419d82310fed28fe51f87bc938f08c419d477986d20d36118834c8e6b074c11886b9867617660888a8283a709e409f87b903a618c40bc82a9094e1f041e4806b19a620822acc7b719d21564088833b19d208dc11381790e8115661b48ce888eb11d4657880f0222322a23ac369138d074e1c285d914fe11d459481d288eb11d41de89cc83a70e14528866f068e1ae40e98c23074615642954475870a13ec23a8bae8d730d1c35c83488cdf13fc67041b1874614ac16581b08ab30b1c0d84475870a176453f84fb08ea156439a8cf50cde076c1f182cf15ba1de2528c1db074625ce060852a92d30aa445ec1790f8115661c284fb117a33d433789730ab20d1a35cc5d90d7212a43148ab50cd61b0416786928d73176406d81290d7a1b0435c8693020e0b3c0138a508e8b03c45b745d988c61184337417182e229d2039c3850af625a4039447589f60e145bf862b0c52194c32a83470e6a12dc3378529059e15640ccc97b0bb206643a284750d6d2ea61ea8552973317346654b8f84821f7a587cbc5175619aa56ec66f0cda174456e8baa956b126c24f8128939f03c44e74a0782262ad2373c1330985190e1c286e682e305c45c7864293af09442bd856111fe0f845d4464382e2213c3de81790bf2193432c85af148600543ba8a07055230f22fcc6351021104616382cb05e32e1c1a341b1818202842fc82f082e306c40b88b0f0c6a190c27d88a4836305c40d882438c6a1faa0d8c171161e06c431a813f096210441c2864309ea090c4eb88b48487090c4414ad595e60182121c4ff09ea0e142588243068a046c2624643870a28da121cb290c8508be117824293af0fac264811b15a9190e230824d0492190a481c23d0e95190e53f8c5d0c86279c1a48b830c6233920b8c17100620db40d88bcb173213ec5828c6d121d05c667b8b0f006205c4657882082e304fc258841102e232bc67488230552303a0b8c4b1070a04fc0b88caf102e16144eb4171870a240c0b84bdb8d7a04a256ac3450692091c3158ad4973701b466f4b0f806232bc64841b183622c3c3de8b8f85722e2e5cd881094b7071c52d4b0f8362198c64c8ac18f722a0e31a87cc94a329443354a7f8082010c1a241b1836229d64268031106e1fa41c28c450dcf0de45ed41b18dce06c43ed8caf0fae04443ea833b02f22506154823d0e8d06c637381b1147e2044088833b02f208544a04a3f909e193400a8a430cb21dd42d782a9140e28f60878c10940f0aa43b381790fbe090404582c3033e0a9c44c49418fbe08f43fb41b18dce00c40d88385195e203c088833b02f2085464387fa83631b9c0d886350ccb201c088833b047a18d433241b1806204fc0d88847108220a44088abb140e0fcc268884b19ea0f9c384870b0e7e2502503ca95049a091c55d885110c21d944208847030a21142c2864d0cb228dc3358b6b0b4a171c51e856f0a560f845048ad2836306c450384d107e6155445e8bca940f281c2c28caf102d281e0d88637195e275e3ae88131032205c3268659146e19ac62e84f909fe171c2d2841d0e76209423783cb0b0e275c1ff441d8c9a2cc45e241b1806204fc50383f309a210740d848a78882129a20ec41d117906c60d888a6940f240c01889c709aa12c409f817182e233e2321cc5d16d6279c34e86430d7e000409449c7995e203a16ec2a902f22052109c56d0ace084c16e498f817e1b124b4c2510af631e44d48cad158101ce1c2825111de31e44d488ed06460c940d585d702521af436080730e35256e05e8a82928313ec4ad89730cde194c32a83470e4a093456e85d892030d1c1a4812317ed239e2e382470ad522f62588cf319ea117c5c546e780620db431a86e68ef32dfc4b9866f0ca62c9c231898e84e30b1413846e782d2059c0b18337100e1acc332c2a90cc91ace045819f14fe00ea332c1790e95190e594871b1706127c1a480db095112fe31986650ab9107627d8d0512b6190c4b9862911de340425c44198c6a22d20d8c13f0362134441a87e7082315ec1c28170836320bc3f08385120605c612888ef135223b4656855f064a25cc02084630bae0efc27f81290d7a1b045c180738d260b9c57940318ef22154459803100e60d8c20884190fa6074c0b880770362222425f852709ea29d4455849b07c612a452780e70a3905c63bc8073137e22ac24d89dd0ef21044413807300620d8c0b889008833209c1b1833d027e06144e388ab083201dc444841d097f278c45e441d89360f8c25d84b70952129c0d580db004e2ef408386b90d7910660888418882301cc3bc841d04d23374208807707da1acc45c441d8ef221544598c190fa601cc1b18791113e1e3c018833d027e22f44df88ab093610440278077111215e41f184b7149e101427e811b08f212a40738bbd02de))) (q (q (ReplayFast.packedGroup 6 0x22d43628979050e091c2b785690b42102c1f584090a8510d633087ad18fe0d740898219086901ce03988cb187a30e42e6864d016a14842bb82e913922ae44cd838707121b74598860313ca289c5868a4307320b5c64b8b12919701cc33083950d0e232c61ec6351049232e4658c398c6a1f5a465c5cd0c9a02d42bb82e9155633fc30184f508da18d43cc87f30f720ab40f9817b0a8213a44cc407380e630e445b87eb119620e261cc8b70c9a155464e80b50a42173452187eb0f06224c174899b070e0e241cc870f1662180c08d89e5029d01ce61c87eb0f0621ac4498073107130e63d6882106ba304e2aa8c708db3170c2dd899884b3172c5e28725023e1b6412c83488333070c0cc495f802e003c4af49b187ba079c0048039077626c2608c06501ad09661a2832304b12f861bd8bcb8f720aa40f986df117a139c2748bb9855a26625d6c1a70d892e7615387c6917b0aa40cf808b11792b9602e8286944f15dc1748c6f0512093c4f2c05700ba27924e4c03f00860a1a4c3c1a302e12506007892589d2067a038c07102e91b7e08486de91e319343354703899e2a6a1a6c7cd069a201a36ec3bf0786156a344c49b180119be15a843b0305081610282378462089c11b8740840b25043ea411392ea29cc19d811102260d4c1a88131042e10dc0c141b188a200ea0ccc1d513cd02d605a8661072a066440f8635115a02d63308395033200c432680b50f321d740ec81b10cde0e543308031033202d43cc88190eba081410c8375193233a413c87b9144e1a24658466f872a19840188199016a1e640ec875d0c9a081410c8a43052a326467487b916ea19bc492852b103a06c415485af10261d7c3ae8385070e203c478835309e232c409b83bb191a1f02344c2ad182605ec4cc40b58c9a1b740ec8aeb016a06c60d881d915d619340ec866d052a19ac5ce8a51165214ac2d282e10886280a05ac6dd0e0607641028aeb04320e54330803114860dec31a80b5070a0e54344837310621fd43dd8a27055a05ec41e8c1314c11a261ad87ea816b0e5433080310e061b74521837b0c6a09e41b9827907120e1c0ec8aeb0c9a0a543448acb01d62ae405a8b290a5623c42218bad01622fe408d83570e1e012c4c387cc8d130e241c383850c9a02d44ff89c9192e2ae434447038c9a081410c86dd03b22bac381833b01ce05440d8827f17391c0e10c838514860dec19d80e701c61c0c54ccb7914d70aa43fa470386a6046c4e446dd872a19840188b62840b19841ca82048d13010464043fd900e0aa461c42d781f62b92140c2411a21096e2df861c840b00c40cc868915320814140838517720764575864d04f2290c32c8ab91a1a02d4513866703b214ac221846d1846325c59485af070e0e241c2873b0b46169c1fe80bb18ba05440a780fb02561af4360870317ce1b7438683cf07ca129c318821104b615542ad857105ae1c7e31a88b687fb325c59481d9070e0e241c28a6b0d5a279c35f86db0e3e04ac240814f13920fec1fe83f917ce129c2ad863104b608425dcc7970f363264118835b0f260cec1548af0850309e45b181d915d619340d8c66d09f2118459481b0840b00c40cc8689153208141408b62976f01742c282888503090c0ec8aeb0c9a07641c38389070a290c32c839715722dd464b8b29184614ac22188f1175a015c5fc82810236091c1ab8c8e975b0e1c1c4838514d61adc35f8723025631f424048f18b6225ea102c03103321a2454c8b6303b22bac10287dd0fc6193433684f9036108164788b9d05be0764326866b0b8e2eb41028872975b19b43358b9d05c20b9c0ec8aeb0cb2169450184430a55081632c85af040a1862478c1d915d62eb43ee87e30c9a196433685b309f223c25d6c1d912c52d8e31a87ac95331e643ae8813103207643268a430cb233a42d7892516ea14ac5e5846d153209e40d88a27104a0c1430e8595104106c633781b095331e640ec852b08da249468685af0c9a204c3ae875f0fae0dd454c8385101e13c421a85710b0220941dd861c953314ac221896314a219ac6508bb916c504360868115003528c65c18b16944f0e241c281d9175a149c2958c9713b213ec23e8a6b0d7e04ac0a7814b003e1c5a478c3a305da2a620ccc031195e2edc0cc885304321e7432680fd1082211c32c85af0a5e2a34257884b07921114427873b0aa616942c3859318aa13641f788f0833332bc018879d109a2edc0cc80fd043219343b28841108e19642d785b10b6632544278c93095e2ddc51889d1079200a448c8a2d0aa60b241e78571144d066607e81990c9a210442386590cd62a3425785a516a52ede01882450f3928c627f8a3095d30b342ae4063895e14ac0a880bb15d20fec2408063161f1aac391419981fa2a343b28841108e12a44ef8629109619b4335899b09ea13fc2e885cb10a2066429581d716f62c3c422814d0236259a5d7c7e5061623a2587c02101fa12a42578629093a19ac2e88bc516ba0f2c38b4a99975a0e8c58784ff15312dbe0bd862496bb008407e805704362b2256ec321199906c60d8866a947f325c63d8244938f0f041de89b90f3d249632a84f91a1619b221ac39716b905c6012886101b610d2018c171006220fc45982a510aa227c43b878f14260c7466689f317fe19745298b970cbe04143278651088a) (ReplayFast.packedGroup 6 0x200c3fa85f30a261b9433d80af056a16b434a835112ca00341ad84e90912021c18a853d01ae133403f42ed807a1d643a8877f05520ab43f2817b02f21bfc04281151281043604981d903aa070c039833d070218fc5ee810d09621a446788c68821b01cc0dd81cb03b207540e1840915060ab40bd8177021a10fc09d8a00821b05dc0bc817b055a0aa45ee810d168a2f1c176410d97ba04ec2748091033e039c08a8b210eda2f1c4b0867d021910265ee8073044602b420440818cf619d408a80810a62067a4c2c8630ef624624a3c8b3101a1f4c15482ad02f605e4633874911ab13a40488984856b16b415a46d780e60e0c34881210a12293c39383bf0e491886310820f0695024e049854b99fe18a452a4435872605fc37c409381260b241d242438ca229fa049c093081905fe5ee865d0cbe294c594864f088a1a6a049c093070606a40d68073074a2c14293817f05da0ba412142ed8c6a229445c8b3f12c222b20bfc17f0d89088e40688051016200c108c67d12c105fe31a84351071024e04980e700e60e5409f83a515d6265c19e8bdd02fe09e41b9833b0432294c594865f088a279c07d80eb12322f9c5c18bf70a9608420bfcbdd11aa02b45e4863510d5024e0588093128e05fa049c073074a0bb405c814f17ba088c1938a531652197c22280928447193c32e4093812603ec075872514221bd434f839306860c8c0498a110d3e1b5c13c873b0cb6189c111821097c318d458e407380e6290a5e5c7b9173b22f43f94b518c6a314a55cc231060a2ae419d88e906b61eea55cc23106760d6c15387bb0ec62f424aec64d157105fe3ab87b50fca1f52039c37b00e501d603a80d680e701cc5a88806811f0024041808f015e05fc4ae407380e62d443e640738c7201cc5ce85c10b722d440bd8cbe973b18e40398b5102f20aa45ce81770e962eb6004808b047a343a5cec63716a30dec31c80730c6a339c1bc87b9055205e43e08af1811605dc1404a999496339c2ca85bf046a0c1416184530525190e154876887a70e5431a8c58816b32643c98a950f62044405a87970e9e0aa45a884e915320f5c0bc842c8223326408887eb0f5a290c1bc834d1041044631c83d3107202d43d68c990f9a07cc32188210222201c15482ad02f21d2c045819f09ce2a862748cbe8ccb208c1f5881c87a732bc1e980b50cca290c5f08ce68ccb19941e9ccaf0f32326431c807307a602d24d8c01100121e821e9c7930f2e0aa45788b5109d22a640bc89b107a62a842164b9980c20a2205ac639016919961ae866493631e5c3c982a916a22bc40488a990b8226c40cf4b8790122dbe1548cd896bb151c2ad4b0982422fb44f64a99890e170458448e782422a644738344807300e41e2473580aa1cd25a8c2ad16dd199631a8b51193219943e64b5199321e4c3cb82a915e20cec11e81790f412b7e1348356959b0d6c4f14a998c8a2e1c4f64a958be62a2631c807286ef040c1bb88e285e3174412682f094ff127426f4a7387420e7c05e8bac82e30cac0b84193885e064a4ebc64913ad289e01f8b5c9203192c48041938146064a43eca7310f9263e22e898e944319045cc45598c821562505c2a918e9044e1ae8112869b0da41a6428180120a024f2c0091a2d27260338c9a937702ac505498786ba25d2344c6470d1125e60228a2091930dec464486181562182465c0ab15291b7e08886de8bef0b6465b432186420cba2d0c03f00861d5417485418b020a1a232c5ff0c06110c23f438985da0c460e783a484b30c441d088e3130e2ffa039c07304b232bc412425980e61c7a102c2f5015d01ce657864d00e60e242a08ab9146e19ac59885c70b96174423285a101f608144098c9f04b2091c134880f068a0d1c191873684b3244c410420580e615041c4864d133628dc598866b0b9617442328ab90b42039c10282790c6a193455c8a37166219ac2e585d108ca168407d899b107229fc43582590a0619644f385f717060e8c0a083488d8b18d4403420584f20d6c19d8231040a20243ac87f904d223744ea88028b432b345468b2088cb0754232454180e632641c285410ae615fc2d0880f1046208440b826918ca268c1ab83e1103a046c52745a1991e0d6c21a89e310111506039838919320e143268661072a1a1c05a85a10f721fcc4078a43072e0e64156817b133213a43af8541104609a41ab811b0296039c5ce88bc8a8313a42e68aab0c0613d42368b9d0a81168664c8385016a290c1cc85a10fea1eec3b182a902f605e415382ad15321fec3e3866d94c2022c49245a184f20d6c1a9811b01ca052c1028a74886b08c41ad833b0c6a1c646294409978e1d643fc8b1f17922d021c4c073070e02d464c843519320da431a834c870f2d8c3cc4073995e01ca16bc4e9137501ce039825d8e3e2092039c5a10812193403980b50a420ba42c08ab904ba258c3358b29139217440ea81c305d2066420e8a8d028e2c345f3425d8b020ba41c283870712290c1cc8aeb05ae19b41438289161a0884544825c8cdb193459882e900ae01744f28b510c0628b456f8b29094e127420e44098812168612187d6881302d4204864d19fe18d43cc843597961fca205c03f1a0d10260398a431042193467f82e905aa2ae433083950d0e02d429084350cd619b41d185c70ba213d40dd8ac50f06)) (q (ReplayFast.packedGroup 6 0x2094409875d1032148402c881d0a2619ec2e380a3074a2f745e380ad0e4a06640068bdd1032204c0568bc70e4a1c841d281cb0f721d7419e8073012a0b3408686ff0fad04360c883dd0ae615fc086882287bb189c30f85ff0aba16bc4118a5310421fcc1e4871283231d7c32d88210b5e1fcc11a8c06821b208440b866518c9028e006875f05be32943f9854b0f721f9415682a902f605e40fb808513321f04244886480eb00343af8059072a04fc33e8191185e258433b86750146124c40e84f50bc2177c0478b051046266408d83e3102e04341d2890d03761ee4043807504470dd41a9410d85be20843f985bf0b2623da049cbdd11bd0166006839501260e5c1cc837b06f2339c3dc880f055205e43e08059103e149c27a86770d16339c04586770cf618242f0860f104628541618a4b0432245202cc09306f200341bd87b9101e339c15481790f8210d441285210c7e0e0c1c0881907320e5c02c86290c9e194432b84a7021a20740908b050dae13d42208cbc821b144c56d810c80b30de41bd87b919ce0aa40bc87c1086a2094290863f003a204c3ae881900e62cc4204881d093604845828a4f0296053c27a80eb07ba19ec11187090b8e02ec02c86030ae60f9a204c37906f61ee467382a902f21f0421a88250c7e022c00e88130eba20643af85130cf6171c08685af192e208412082c30fca02c418186b713ce292c383871b0b022bdc592410d8bfe18042b985810afe11b44118a4b1042205c1f58c4881270034049840907020e0c27988190eba204c086881e812700340498297101d024e0068381070613cc40c875d1026024c41284358cfa258440e8121127e2c12204c2bf101d0f765f383739706188431942ed9116261216bc35b0e3208c459a833a856b117c5d8888a855f076457f82c9055e06b429342af80e610d20c8c67d0cee19d428b8904821b07642958aff17ba197452980c10c9e2f8a049c0ad17ba2f1c5e48b41123101d617e8074801b00340498ae3111d024e039889f08be1184047888b084a108c20f809f013a025c289867b163e024c2a587c481271ddc0bd817902ee0b6c2d680af0f8e0aa40428b5b12821cb2047c63d176101a6272891a801b0034049837b073201cc0478791101a1f4c15482ad054e05ec0bc81770e92319c0578115011608f40c888bf13b201a4444408f81260034290837b07320e5408687b705520ab415382af0f76149c27a867b0cee1a2c2f086090c1e023c3a980e301ca2ae4387408f847a023c16142af87060e04049837b021a1edc153800d0a4213b43a88399072a0abc005801102fa06044388635015e10fc04480b10d6e1c8c293852b09ea11b433d86770d1617cc304848108b20fcc1ee42af86f61edc15382ad055214841cc83950ea608f4047852709ea19ec33b868b0c12183c16140a78d16029c33b41b181ce2de419c8cc480d301a423a41918b822eb2086c0930d8a00342908399072a149c067c4f5055205dc0bc867b0cee1a2c3048bad0c6a1d2a053c4f517e50036049837b00e600343c888b3101a1f4c15482ad054e05ec0bc874918ce1f1c46a400d81260dec0538a8302ba05e40bd837b00e60e5409f800d05520ab415380810dca1f943e3808500fe12c40da83530672102203fc6e50f8e01fa040c7630f8e0ad2006c7f50dca003425881b506ae0b643e38080801b05ec1ca80cf1006003428982db0cf5029e049837b150604fc19e85c5072a05ec0bc8177014e063c0c881b102420abc15482ad054e0434053813f067a17140d88121055e18d415387850f8d0abe2e281b102ee20140fb8b0509ea30ec103c013055e02ba0d8c191031e05dc0bc817b072a033c15482ad054e037c086c781102a28041038899047a03340d888e881bf1f1c004804d0eda144c4b085390985033e40288030a2619ec16d869500261f1a053c09302ee05e40bd838307020dec1cc810d014e0aa415380df0f022cd440a80af0116033a06fc09307320e041c1810d014e0a9c156864b0242126c258817702f601cc58280df19e212ec0a583bf01ce03ec11180b1015e0b5c21e42238d261a744f3872b0d2e2e0c28486210ca218ca053c1210eb21fe458284f501be052c07d8c3b04120abc053869701621a72086c17702f205ec09f833d0b8a0dec1ca80df021a0aa415682a704461e0459a8815015e08f4359833b00ce0dca111c13b09d20244111819f0a260454677410d95d620143fc88030a2619ec16d85ad0d2a2594009820909d202bc05884890d3a279c29e869717ce13340a880530ff9024e03980930376072c0ec894700e6024c0dd81cb03b20e6c0ea81c3027e04341768997058a0b4449284b1036a19b4541497f8cf625fc48d466d82f605e404082a9055a0ad437287e506a6021419c8635033e2a8445642b5906e2de433687fa810305dc0bc88050fea1b941ab8c5b015e0ad40408740924b06ec0e581d900e60bb40ea8395027e01fc53187bf0f6e1eec3e482ad0a26258433d867d0fa217b45ee8bc7015a2b3439287b50e421bfe2c08b4300ba119203fc17b02f205dc00682a9055a01fc37287e5010a1bfc59a8815019f067c11e8abd0d66033c47446ff82f605e40bb82a9055a01fc37287e5010a2d44204c635062b2a840cf42238eda286408a892480ff20dc09d8b7905ad00360bb88050446) (ReplayFast.packedGroup 6 0x1e06082867100520cca396c07706d60a8a391c8090e1e1f3c20c88230f12190c3d7800d10a2063c526470f88322a7441146ff85a2180a321c109021e190a36bc36b076119b633f88d91091187e336861e81030984040466d8cda1064411837d0f9e20243c4885106121a5420c80d310451a5615388908cdb187c1ca84190f4e208a32bc833101118860458b868c3f17cc44b886f0cba2f743278a5316a6197a29cc37b0a71183e328865885e30e2c1784601805a035a2e2c5af052914ce08f814b021a069c46241bd823e06f40a54475886a14cc23a40238c7e03dc0a8814b095e2a344fd852718a20fec05d811f004611041e787010d6a1ab4347850b07162d222decb9702e1152e0dd89aa89130df447144598c5e0cba205c5b70b7a003a1ebc2a9055a05e40bd8988871f0e7c1418289034a0b342054037806e2e2a190c1d700ae14ac0608288806f1fdc01b884d109e1d944238841002a0aa44e7860f0642039c51e89f5151a241c25789df0f3a087410d8c7b0b5e0f24222884b0d3e27442a987070b620f3c42983f3135e161c26c811b07de131a190c2a90c3e06ec295846d02f21f7c045817b0782210c1eb8458806f213c13c80150c4203f41908845138206ec3fb8767055200dc0bc87df011609040bd81770782344442182c308b20a9c2448318806f187c15480370c010c8642787f705520c841ea86008643188442787f707e609e4193813f06ea195c2c483210a961712190c84f0b12214419085f30c4203f400a87650ece211c42a86870c9a266c55581ad09ea2dcc0dd87c7140a0b1402b8a2711c20e3a32bc2a902f60f040bc8b8f0aa5171609f80ab0eca21044258c6110520c7419c43218c42213c429859306420f241e883d5137218c429b877505521f7c0c088428643171414987f681d303a419046218c421e72049cadd01251886290896d002a18843fb46378eea18861548a3d0c3f0aa40cf808b0c01171610c85c50fee183e11682410c0305e43ef45df80ba28122e2c7bd094a306a0a9c16302a6131a2d6c59717510f7e17182eb0d2501f61ef807c8aeb0d2c1a381a90251152e28986770cf619f402c4539999202b4188838304b50c465e38bdd015a24645e483108a131d9c265c3790ebd11462e7824f0ac1103e02d83dd85d60a1a1e0c5c30b7626421adc8cb023e0e4219cc121093612ec348834b13da0924128824d035a25e41f3805717d21c2219bc52f10950c5607d891085fb15f457242d78dd60dfa13dc27b06950afe17582e3123109661c28258856b069420542af8b922d7212dcbdd073e0e840df8bc8846f03dc6354205897212dc092897883ab165412d41b1809228ca0c8c1ab10c105fe31e83e30af2157a09ec35906a1037606e8632814f0efc1e084ba814730ac102829a810308a414d407f877e0ef442b857510dd01ce5ee89d0801b003403980a700fe0de4413407f80e6049c006c00d014e0e5425280a706f62b02006c0a706f20032033c21d11c10036053800d00ce339c3af8637055201fc40f81d90102292c4b18177103620940bc82810f810206033817e80ff019c05180a680cf01fc03383950dca18d44038081027a13d45f988ac827b19ec33b868b0c122ebc2f0833718e102060c282d703b205e419e818506b608dc38c81b10675019e03f86c500ce0aa40c28395027e05e40408b35102a08f45b640678d8a01fc03340cf809a132c3be406781020ab4153817702f605e415481850f022cd440a8a01015e022c0338451032102061ca80cf17e501fe31a80810d8a05e409e82a7055a1b940bd87c710360c540bb833d0a4206140398395027e0ce403f8352827b05e41548635072a04fc09e890316d904f631a8185022a0ff2040c521030a01cc1ca813f02f2020419e835b06a629bc0bb807f827a12c403f413b89d2139c21e40818d8a075411881790552148431a818502f605dc15382ad01021e1400680af0f8e0c0c04288e9033e16bc274813b0cb218ac4f641d5855218d40c28c5282ff029c0bf8ce683870bf418280110012004c3a04191855205e421682a702ee103c50a417f85521d7c0bc817b0f820a9c156899902ee022c0578303142a112c2288865031e019e03382330075029e0bf8073014e05fc039812682ff0a5c0ea82af0c7a06641ee81c3056a01cc0c88bdd0a1205fc39542af83aa084667d881c83ab07541088297055d08460ea8211057d075629c8635001a0e841cf8bdd0386075445b8bc7015a0b9458e45398c6a084415a88ac8903192c58442bf856a0afc40f44758cfa250a21ac67d091a144c51a42af801a20643ae8813055e2092204c6270cb90abe1d0839f03860aba1eec00d07410ad600688ea855f02b45ee8bc88397117c230808e80b316b416d85ec801b01cc02c800d014f209c03980fd072a284c4f9407582f6319a02cc2bf001a01d440f8395014e003403a881f10321d7c02c833d055e0dec67387b9055a1f94154817b02f2266418587c1091617040c988e880eb0afc03a419988c20ad2086c1a515e901d6006807501471d7c1bd8ce70f720a9c3f282ad055202140bc817b0f8e26643e084e9091222f401b802b08b20aec06b4075801a204c3ae88190a4201cc03a882501462f745e380ad0e4a1c9c0868bc90a120e940c8cb050282277a086c1a9035a2c12051c00d00ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8743a088f50f1a2a3459889cf11bd058e08c80e7019e1d9c53289df0ef901360db8643023200440048117019e1d9c0fc80130b4604ec0268749076a0ecc16f816306d614fc2a2850f08da10f4241848714be1e342d88604809b033c2d1813b036e190c00880090232045c3b381f9083218fc026804b0c9a06742e385d30b961e243c686570ad5067633484f5033a0eca0dbc4190c7e190c3af811901ce238410c80110012045c3b3831d019e004c34086830f221e343268741166213bc3ab85810436087454681b7093e1d1431983d708321dac3bb803d13a210a4392854d145a2aec12883cf081e2be21ebc0a9009a012c2d185470bde0f5a0dbc21d0436193420c876b0eee00f463d871b13a2172c2d8866b0bfa17fc0608af88233190c3af80cf0ece07e40098009002200540cf81190e8106c623d860282d71d9c20c86430ebe0c7406780470ed600f4009800900920044197832d01ce040c3a981f909e62b743a7816b06d61d5c63d8741150e1dac3bb878d17ba2f1c05689d08347068c1d04149889a125a067c0cf028b190c54e875e819f00440098009028a1d4c0d886210e820e5400a81f1019e12bc073819f023305ec04884d4819f06c40a280090022004c3a988150e8205243ab8049036e142408c824309ea13dc06745098012004400987530e8210fc0bd84d5855a10f20dbc011002600240a28753036218843a084190c7e0c740f8804d0092193c32c85a70b6218cc3c6849b11ea1df433f81b68233004c0088009028a1d4c0d88621083218fc4e7831d027e04643b58777007a1a6c34789d10d821c0463d88e1020a237c1248575096213541f983ce8363004c0048011102a10643b58777007a1f7c0d88381070616f4284865d17ba197c327844517ae24641cd89728a13190c28445bd802600240088815009a01244e68a530efa0e644f841b18012004400988150362106431f8013002200243ef876b0eee00f418e8379065e16f4196462183e2011c00980490ebe1b7c1b3816a81730a0c05c828489df012c023892889af067c0bd843d01221d6a0a2c1450c6212a40a280131362106419280fb0c622954006831d0dc9051626b80130012004440a814509de13d429344ef8092033a0ecc05d1319051608c84d90c421d7c00989b10e0605140a084190012004440a81d90ece07140eb84d70efa18fc02583f309de1d5c387876908321ddc01e88ef04a20a1c16486b70e220f94567855e8e1f012c2bd876889df011c02584ee8c43004c4d88703028a05040048011102a07643b381c503ae06ec20c81190096011c470821909b21884465870f0eae1c8c2cb87848c43106400989b111c20c9c08e84d70efa0cf43bb803d001200441a187630c421a741c587490ee21e3433f83b507660c3c1b84771809615cc3b4c78513461e22310c5710432012c023876b007a31ec3ab8785053a268c18786208ec70c9c3b18419067a1d5c1b889b48ec7012c0238013001200443c2892d0e811c8e14e83010eb51c3e20c876b0eee087449b4703883218fc1a4834b002600240088815136207143bb81d7007a0b3435686cf0d261bbc36581cd03b22b0c521837f145609140a68a270042082c10f44d7823212c426b41198232245c3be46578b0e1e1208cc0130232195c4d846e588321dac01e832316aa25aa32bc9df01fa06c6321875e82a719fc33b4119808e012408c816d01ce05cc02689df02a61df208cc4190026004400486430ebe205419e804d008e01240dd81190362195c293852b020613d42368753098607c43be836d139a0f2420a877113b21e143c6859503361d6a08cc41900220024321875f01ce046447181f10a11195e026804913be267429346438c6a1e12310c02d0ae61e32277c9310eb513b6289870288331b943b143d78ade1e22016c02d115e0f5c276885103fe10644118789002a202442c84ef10762a443e7461f86d60eca277c02d115e0f5c276885103fe190c310819e871f0e3c1d244ed901200b445783d709da07cc32182a902f21da4045819f09ce13a467644ed8f9e106441183950f4e285a271c2f918390f5e38787ae805b1064411861f117602ac1eb87ed09da214459b87cf005a0ba41d28c25034a202438787af0a4200c43308433116a225c3c38b6f173622142718ce289db10644118c850cad115e42c82a719a90f5e40486570a42115c276865708aa0f5a271c8850c3e22ec016889710de1e1c4ec865d03b6071c328864f19922f7c32f445788ae138c20c882301561c3c3d785210062214430f88bb005a225c4378787116a1a2c27785710b2e221423b89d90cba31740e3865f178e19442d988f91232180c168839e89df195c2908553089e2afc27544578e1e1ebc391845709c708d445a44578602195c29082c30292115c27184ee8e4723f4016c70f0f5e106441187a70cae0df43e781f11012138c0bb82a902f21da401684550e4500b63c4885d0c42195c29082c309d60a9c016844901ae02ba3e3c0b708091c8e4c985bb11691c3e32b841910463214006885082b333540ac8a1a8caf1c3c3e787c710a200343d787230cad1f1e3e387ed0e1e1f3c1ca861f11761064411889710de1e243c38809124603f43d781f114991f1e38787cf0832208c3c487c70f5e003442888090d2a1cc23e3c7230e1e1f3c32bc7890cad) (ReplayFast.packedGroup 6 0x300c3f143ad83fe0ddc44f8361075a21e42f887fe86ef080c313846108c602ac3344203912602ac1bb889b0ae6080a1bbc3770fc6118c22f80ab0406158c2bc824710f62574055889f08de10ac3d2800d033211d4423446f806211bc3d28ae3108e227c3d2803108c2117429481bb039a17ac3e2446f88de0c143ff446f80ee24ac3ff4435861e1daa215c59509a601dc2468b890836012c215889f195e211c18789350aa21cb2215c48d0cfa25bc2f3843486ef02ac2bd820285bb15ec055820305ba00343d242dd85ba226c3ff857b08be02ac231856104a220c431384610cd2227c3168b2d00620bd401e887b180213b444542f58cfa16fc24684d30b26187427183bb0bce145c2a142dd8af60aee231845d05d2180a101c45f08c6156a0fdc52b0a4e03045e9415d88de14aa0adc66b0cd20e2c46e414586f22b745ff8bdd015a2f1c66040f5947631ec0828cba806322b40ad884d001a03d401887e9028a22c42c08ca3111e219c3bf8635103e0de44f98add015a2f1c5ee838f020a10aa0adc15d02b505a61b38a0682b7207c0ad8a9d0f95056e4028169054e056c5b8873082b720141548179102a0a9c1568695057629f40ad4169900a0aa40bc8815048222b20adc8050116067c015817702f602bc46d8a00828b03d43e588ad100a0aa40bc8af1102903d654e8c44818f0c0c17a80ae809f1c0c13289b3143500c66228031109a013c0ad816906be031c5e788490405031e018884d100a0d7c18083b10b1a0ab402787cb014a07ec06387ab01ea0b74459867f06a60514072897e85bb013c3e5837d100a00c4426830112fa16bc5e682c282d3056c018884d02d21c0c153880482d320dc02781690f95056e018815a82d30df450787aa809f2014018884d030a0aa4027816902b6207a0b4c805166a18420adc8050e262132027c695100900c60ae881f001a1eac40288ad046a013c2d7877f10ce00c4458815d103e0de456e888f178e2f7405689d1115a1afc51680ab001a1eac40289f30cba25ac0828627065a237c105815b114615d43af415b939a0f241e7817f0899013e40287670f960aa46638179102a01ac35982a70e4500c66228805060a00343d588ad046a1654149803102b60f543b88363106e0ddc027415b900a22042bc831a8063201445682350b2a0a4c00687ab06f20c1401883d50ee20d8c41b8a8f009f0b743e54031809e201445680ab072a00343d580311102056c0058169033a111e1b1897482d316fc2ca823505260c1402684470c2d056e0558805115a08d4027859505260f242df8395001a1eac018830502b61c141b1819d009a135c30b83e1169d056e402806b05522052027c805115a08d42ca8293079202ac1ca800d0f5600c4182829b0b360a74027807702d2056c01e84c7110215e468a88a282e30c740558bff065e05c41a447718b3230ca151c36f054501c60fd8070899707ec265476b86d628a22cdc0130b351da60bb85f08ecf0df432f4673809a19ca350c3b107660bec35047638e0605ca3afc9bf106d1c8616986a088cb1c84232475b86d61b943abc131069d1d3e1d7874582ee1b920d1c3630b1905c60d1817083d30ecc1d881e90be100260048b5888af002422b415980120562398c00917a11a56004869488eb002423a47238012278201cc00900711c4e004873081470024051470f801220ca381c00919a91b9600488a08d43002444c465780122252321c0091121132e00484ca8c43002442f45f1801221721e2c009078910de00484368bdf00244a44439801210e2216c009085917b6004885881a7002406945eb801220b21ddc00907750bfe00482fe8bcf002440045e380121f92057c009015d17861f28aec8bbb00242248455011605dc42e82c3054e064c05745bd8082260a2cfc829135a1eea2cec4ff158a149a2aac00d0f4101662aa8058805b2534016459b91ca00b203fc55500fd1646473802c8b1f2b7c016458d93c600b22c5cc65005916264a7802c8427084c01645878aaa2e9a2b7c913005915b64b8802c8ad7329c0164569988e00b2264c4c90059159e4b3802c8acb30a4016431b863600b2284c9fd005913ce607802c89df177401644d7981200b226aca6d0059132e446802c892f2abc0164483948e00b2226c713005910f650e802c8833268c016426b84d600b2137c26f0059099e133802c87e31594016426384c600b2136c26d00590fae1f5802c87df178c01643d78bd600b214cc5e7005909a6134802c84f7163c01642778b1600b213ac591005909ce2aa859c84b3162401641b78b1a00b20cec5550d4105ae2aa827482c7155413941458aaa17b209dc55504ed04662b7802c81bf15a401640cf8ada00b2054c567005901362f0802c809715541f840498aaa17c2023c5550b3500f62aa83ee8027161c01640118aaa167a004c419019e190c3af831d009a04640a2813b09960cbc07384d70026002400884190c861d7c31f8777007a1dac02680cf0232132c12c8749063a0cb410c8395067a02a40258047009206ec0f983a513620dbc16f80df0532048413d8756828b0ab43ad41198026002400881450ea50136321875f00260024008816b009a0df43a9404d8832190c3af80cf0232039c3bb876b02c61e44326804d036e23840088009022e1d9c0fc803d00260ecc1b587570436)) (q (ReplayFast.packedGroup 6 0x17fc23685a70a1e056c269847b0f85046618e863f023215ec12888ef0cce12cc3168557096d04663e68663040a171c18e87b70f4a193424d863f072a07fc15d80d30fa20b7c2f882f10b02068408c825901be13541238667068d1e9610287b70c9a126c25887a50fa22a242c087bd002a07fc06982df0be20684178811909a6096428684f509a904663a887bf09620fb43e18119048e26ec2078283024631ec29f47a5802616fc309848d0ed51b8624686128c631f443b4880a888312fc35b852687eb05dc17f4037806e1ef219fc70b0a85081631f84fb133e0cfc68284b11a120e2c1c6849b011e081425384bf0a4a1e9c22087170c650bee17d8702840b12fc24d84a707ea081225fc7a50a4d12e62a286e0867f18c419f84b889670d2c25984be8e9f0dac0f8874e8f4f189c2ab8b7c8f4b02fc2924791870a05c2173c2e7170101ce0a5807302991e363268a370cd60d242e581ab0f13166c4aa45e18b361caa2c6c35f0b1917761d683da88970df4015c80d00561f4a07cc21d01f22382065c121023e14fc23a870b0bc1031606580c5082d063e0be80ae80eb0c1c04182c280570ab43b485dd031e01d4154809102f205dc3a4803500560b0c153844b01ae02ba2eec5dd0d2a282a2eec17b18ce0aa40bc85dd0e910f7602b83dc8f0f12340f984d309d10fc61f886168f0b29bc32b43b985760ee23bfc029004e0cca3bec5f3072a21dc509877797ba1974529865f0c9e11142f54589972e2f5429f82e107020e7a2b4c569025a16223b9c1f7015d19ce22f86728ee307b426b80308a4313ec290476b87da02a22f4c46d176914b6128857b024223fa277c3bb0c3108060f68201015d130e246841a897b124c018446383f20ed21aac45d0ced0376214873b0a9a0372135c26b026b134c09a841907d6130c137846284d706dc269848d09de0fac0e5841909e6106c1e8826b0032318c2f481eb06a912ee0fc8b1a805f12340db84cd07d612ec0e584e9083629a401744bb857608040f6852c894728b42a1405387c611dc5dd84bb097a014c25184fd0d2e14fa039c0b703c1017e02f8072828b017c0a2417180be05c229cc05f0a711d9e02f89228047017c011438f80be0e3a049c05f01250f7e02f83de857f017c15f42b580be0ad23afc05f14cd0c4602f831084b7017c12d473b80be237a39ac05f0e691cde02f8a728e4b017c518471d80be289a38bc05f17551c4e02f89008e0b017c52d46b780be2b4a359c05f17e11abe02f88d28d5b017c61a469d80be2f2234dc05f17ed1a4e02f8ba28d1f017c5eb468b80be2b0a342c05f16f5078602f81e08d07017c58b468180be2b2233ec05f15f1184602f89188bd7017c39d442980be10a22f3c05f0d1d166e02f869a8b07017c392457780be28422b6c05f0d6d158e02f86928aa3017c4f340a180be02822a2c05f0d59150e02f89d08a7f017c34e453d80be27e229dc05f11f114c602f88cc89a3017c38e447580be1cda230c05f132d109602f87168847162c13489d507d9107e2bf87e0868318bc1a0817e86ab11d428742ed80ae05340a8811b017a06664f78354813f1e5c00687f6813b08e4493409780be1ca4393870b0e4a0f94157405f8332017c40c84250846107c04f809d012e2f820ccc1991125072e1f584cd082506660e5819910f5072e2308425012e027c04e841f0846072c17683eb165a133422e84c088c7134426b80af18c6123c20d4199833218d440c4461913e1184231864d0c7219a2296c0af05fe0fbc30d452989a607fc274425b86f6096a0adc64502b5008e0e680228a43190444e42058c960812004c3950011147e1ca871283b315f40ec42f18c8a0bc2027c36b009d145e3238c0088a315dc228440f8b06103a21ac599086901c61b58070833716540cd45158a421a1226cc52109b113ae29084ea8a27148434544958a42125224cc52109311446290851e8063150c018450f8a7a00c2286c53f006113b629d803089d3151401841fd83fa00c2100c2010061079e0f3803083d707ac01841ed83da00c2273c50d0061138e273803083ff07fc01844cf899e00c2266c4cd0061134e26980308927124c018448f891e00c2246c48d0061135e28a8030890f145c01844758a2200c222fc50f006111762898030887b14c401843ad890e00c21bbc4e900610bd633e803083e707cc01841f783ee00c216ec52d00610aee341803084f71a0401841f983f200c2101c5eb186e190a067c3eb019d0666101857f03321f8c02f8b230b5e1ffc22f845d07fe0f24226889284072cb401881990fc60fcc02f889b04f60aec44f856d04050aee055895c84070fb421e4199815616140cc820300be02ac4ae889f14ca211c2b682bb113509f62c28b3280bf017c101cb2d0061017e4498377113e0b7444d805f0ffe0bd435787a5001a211a02fc20306ee227c16e889b075a1524317885b012e1dcc231845f08ba02ac43d8579065a1584197853715ba1014012871b04fa1a9402f43ad875a0df43e243ad86f2211c0fc85ea85bb080c44985490c5e0eb442382dd06f2216c3b9832d065e0094237c21f0d9e03c451743ad8ae60ddc44f82030c5e118c22e8681075a1e9430182df119e2a143e2442b91c60cb4012821e875b15cc231845f01560eb4418846f06d610aa237c1ff06ee227c34083b28857) (ReplayFast.packedGroup 6 0x1b143f9863f01c203c408280fd063a1fe43ac832b0d1a02b432e820b0522055c35f85748523193c3288542803f007c012828485170c9465c41df8bfe077c2fe4245863a18fc5fe878c8407080c3ba422f85761092112c0bd165d038648380810fea1fe43ac80e10b6216cc403822f0faa2a342a1822511c2273c63d422f81c216cc2d8822f01021fd431f87f90eb209e41228a8d0a861afc36287f3063a23844ef84af139e00a42ba82530d190386070828a851f18fc2bd8908851b0c944e5428b8ff20996546828a845f0384546822e81c3270c070422f95c21fe42f582650faa02043fa822f0c9a1fe4570859b0e56160c3ac824518822aac1c5838d0cfa0a345bb8506851b00341028a79024214cc039428b95c217aa13ac3230cfa1a0a117c22f04cb1fe457085430eb2201c51f8224845f201c112822f101602043fa87d5048a15cc3fc8ae108521bec006875911c2325c25484af0c5a00a438a868d04a60d6c4dd424581021fd440385af04ee18d43f988e1043229da117cae10ff217cc2f542278cd219ac1c6850681c3201c07082258c6a1fca070c8070b62202c2d285a70b5e02043fa863f11c208642a985710b2a004c48487d481031fe43ac808101c20d7c1ac83610faa1fcc3cb80fd151a08942d78a3f15c2150c4fa84af0432201c1e482270ae2154a113c7590ff20384040835f0faa0d643f983610f2e089451f85af044e02ac07e85b10c9e169c2d2880b057619fc4ff84af101a0f242ce866b0aa614fc5748012844f020407083590fe60d843cb80fd154a1edc546835f0faa1fe43ac8177044a091464b84af043a086c63d8445145e150c38085b1164a202c0dd80d4844b038404083590fe60d843cb80fd120d03861178797044a03844c3822684c31614577422f86a604fc0da85ab01c20894113c22f100d07b615d83b303da0ec2070c227044a038419d4227844e08963f982251525095e1d88721076507b60f682fe844b02043f987f90eb205dc12b83af0e8a0b4c3ea82ff062e089440580c9033e039c3b342578c860b641a8422786760d4411387b7022a1d0438c8c1304d9089e19d80e7044e277c4014227830a0d44278866e83bf030435741a58c9a02ac4ca40e986fa02b41be8bdd185a2f1c2a140d585fe0ed2040c7f7044e02043fc85568103089c3ba822701021fdc57d858101aa0a2410e8c25050e0b34586833d184a23440d287f90eb2290c56e8a0c81ab1fdc54a8081044e1fdc46880b7184a069457d8581067a1fe43ac8461059a0b441418af3043603540748b0100ba1c6c23240d5844e1fdc0408afb0b02309446880b7034a0cf43ac8461059a0a0c10d8af30ff2035403086a515ba1c6a06ac22701021fdc57d8581184a234405b81a5067a1d6423082cd05060b443fc80d51896095c36481df020619c212bc7f90eb22b7463d40d591a202dc61281a50b0211843bf82cd05a20a0c2ff8603043611141fd83cf0e021c1c51786ab01d2018204fc55b0abe0b3c12b4081813e1f541328261048e056425888070346012c1b1897510920d4c3a0811b01aa0202132cc150fa9098e1368239836e033a119c27504c5089e36287f2844b32143f9421589f219546118c89097e167435b41c38792288a0b9c49b09f61352098c599026102060ac8173010105d62c18bfa826301dc26984c2809f26f44108131025a046c0ac84b106c605d403b85970ad2254c02587c104760354027829e82eb18f425883ed102e2fac2c54159937e229401c884b0c6a20740ac8c190f91035662180d51891056622383630e321db44e988491392153c627880282af05fc2a4868c8103111c0408157111226f44df811b10fe2c1427a80590cf5055e01c884501022a5444340818be609e448f836311e61ff4038873304c2089414d407180d63132027c265015d011e1b1826101021d5c0e14039809e00e41488363051a055c1d7403986c60a2c4d2804f02b20a3c09682150072039c01a89df0ed900e610a8159051e04b41b1804f02ea07c401c823904761f043b68a5d0ea500e60ac8363042a089c147812d02360a2c2c6804f007210d4336874904660c34401403982b201c41b1817503e2013c147812d042a00e4113858d00960a2c3ab86e50542011c20a8499085e060a10ac215009d0c363c88c171111089e0ac830d05160d8c3ab86e5009e07fc0ba828f025a089c6688a58861b013c0ac836303fe05d401a828f025a1d2c0278035025a0c32145c04f04ca1c0c14583fe851f0d8c147430d846a1d02147ca1b0ec50a360278363051a0d3a0b9c3e30af218ec5af404f82b2013c132870306c60c340b9828f075d0c3602782650e060d8c09886e5075d013e1b1875b009d05660ac830d109105660ac83fe8f23148445c47498eda1ccc2908748809f013c1d743ff86c60eba0fec44508860ffa0f5c1fd03d602ba331c8730aaf0de43bb426384c6033a25bc0cf0992091c08d89ba884b0d9c1d943f585760fd4231411982321e4c0908a830f7221841c6838b063a048431f849b137203f452788e1029a052c0148bf507ee02dc21244b383c2053a08ccac10ea21efc10281190f6a12cc3de84a50f2112ce0ff88750f6d056e1b58a408233126c08c831d0ea21efc102863f0c9a19ac3198669070a1edc27a87bd002a07fc00480d30fa20b7c59885810c06))) (q (q (ReplayFast.packedGroup 6 0x15ec13c847d05be0b24175856d0e220f941f98477002217f42d782c308a6154a2a3c28f0a8e189c2bd88ed04a223fc0d480410c7e158436e8141027e1564091847d166214c41a782be88fb2e7c30183e508fa1c4435581488ab3087414785490c5a189c317857b04a223fc020863f0ac21b740a0813f0e361af42ba8b31096a137c268452d84a215ec1a88635104a0cac2544351850602e416484b88613094c00383510bf2094c00383090be615ec14785470c5a189c31f86dd028218d41538703076a196433f8827069e17ac22284a686a3187c0a0837d006e0a9c381800884a7187c129884f0af623b4147862d04a205042968351016202e410c855910420df440385e30f9914b642782c90506086429688210ab30d9c4ee833a8a5b213c1be8559100d0d46129828f0a9218b4317857b11da094447f81a9008218fc2b086dd028215b42b187110df204fc1c882050b820f92129c57b11da0a3c2a4862704a223fc0d480410702094c32e837b072e1f34003828315e60a9c0bb8221015e1b3c058854484a70de430f41418bc214b42f0825304a215ec31f8cb511fe1b74147856111da15242bd8251008218f4164811f02820f9438487110e3615b4028801f16990506164811f008209442bd81d906a2050425c839b13810d4605e89c1003e28bc36780fd0441094e128857b0c7e1b7414783dd06a2189c02e82fd03b20b8c1298029080e17ec32c43518af609441ee863f196a1b74147856111fe1524022863d07ca047c17183508c871c24388871b0ada007c4ff463d85fa2bcc5c841418286050400f8b57059211d22acc5590f99189616f82fc8c3f102414745e196c61e6418e828f0c4e235c32e879318ae0de42eec559000d170631f857b04a20f8c254801f0b7f0a2c5ca45b5855a18922d3c0b50f3916962e080068b472a9c00343d387a61eb21c3c0ab070d08f611e80068b3316fc003456997ba197432f8a53081a193c22280270541120e246848289df13bc003404f809e203a2adca99104108d62cb82350e5915663b4869501a5155e11f800683a704845f381d28a9f1384018453393d60fac4524529891a14a2283c22d000d0f1e00c800f002e0f1a235c00d0f5904ee00687a881a308d400340a58c360acc24a846b014a03444ac813a89ff10b421b84ea89f725ec2fe44f18afe2922261c4fd19d5128e05f87c68933134c210448383d600c2232c17b1771041e4ef89cd004e041a223cc930c1d110e23b85830c221c241f48405016e14aa21fca8d0bc22b5a21acc970b9a0d3c157855b0ab21584313862d0a920b342ce84a9094e25ec07d85fd088a1cea156c2ad000d092e09585bd0d821524125870d16210a4e149800684ab19141c6867d0d362f92129c2510c92242447f854908e9014e1f18c0d0c8e2fbc090825304aa014a212c5b30c2110860068798882b0c2400343ff8e4a15421fac1bb0a550d6e1bd8ce70f722e6c4b443518e1614fa0e5c48d036e072a180c301000d0d3e27c8ba483b7071c0ed8550862f0b4457441c393ea086448381c3095d0bee0f3877285b312342ee42d3901e081440e429f88f61812121c69b0695071636b82fb0c3d021e2c085cd04a2021a070c1c5071a0382103c3830691052656a854082230e741cd817081c3047c27f81ae811b00340884087944213d44eb408189ea145a003c149000e082436287f301c2040c3db80fd0f2e039c521877519ce07c400a819f02f605e40bb82d2800f001c40580810fea1b143f9863f01c2040c3db80fd01e204143fc87590d2e1b24043843f0eee02343ba8ce7101a193414a844302f605dc4b283f50b3a14ac0ee80b104070ac40574087810e0526406808d800e202c36287f301c2040c3db87f904061dda043c7f901c21b143f980f1020a1d6434b82910e72001c08187b701fa1e5c0738a430cb21dd467381f1002a067c0bd817902ee16d42d18965011a021c1038740800f038436287f301e21d6408287f905b21a7c38380070e36039c07e879702061edc14f880d152a1fdc0f88015033e02043fa863f0c9a2cc42f9831d0cb216c439d849d169608541218633079e13d4280854d07e6200c62084cf0cfa143c058814885b3038436287f302061edc07380fd0f2e0a7c4068a950fee07c400a817702f205ec0cf820905a71d04641808d015e0ac44b2429f8d8a1fcc07081050ff21d6414f87d505a60cac10d80ad178e024a169c7590d8a1fcc14f87d50cc202043fa82d304a2038436287f301e21fe4082875901021fd414f87d50cc20b4c12486970e7e093407e858105b2108459885b30bb618a445385fc85b31fe43ac86970dee02043fa81450cc20c7414882d910c20e440d6831685b31fe43ac869705221c6c35e80070b0202043fa863f05b206ac18bc2430e760c362d8865885b314fc55a82eb0c660a242a685a718150b4e2c088cb13760a0c0d48530853f02043fa86c50fe6038408187b701fa1e5c18e829f05b20b4c19642d982061edc07e879701e2041404087f50ff21d641958bdd015a2f1c39d82090416201c46589bb04ee06a408d848302f21d044f2836b0fee332430880b10e610a7e13c80810fea1b143f980e102061edc07e8797063a0b4c14f832c85a71d3c3ba429f8d8a1fcc07081050ff20cac14f8a5317ba02b45e382a189460f3a14fc0810fea) (ReplayFast.packedGroup 6 0x6d60da8154893f1f9c29787948903006c3f7446b803211aa125cb6b049503be24f80ef095111fe414800d0f3511f62ab809d0fd511ae00b800f0aa9094e235884e800f094c0034235846a001a232c465000d01c6038800688c71b64003407580ea001a22dc769000d07a60f4800688af281c003416982d2001a063c0c7000d113622b800680130024003431b8636001a1e0c3c1000d07560ea80068147028c003419b8336001a140c281000d112e5cd80068813334c00343f98e1e001a1e1c4dd000d064e0c9800685570aac00343bb90fa001a160c2c1000d0ee64388006872f21d400343818be2001a1adc8e9000d034e069800686ab254400340838106001a15bc2b7000d0c2e185800685f30be400342f785ee001a045c08b000d024604880068113022400343518b86001a161c2c3000d0c1e2dc8006845708ac00342418482001a181c303000d0c161828006859f0c1c00342a983fe0a9e2f6800684ab09541a2427f81d6287a118c1210672293c191832507ce074c3848a2500a21c6a031c48107c2164200dc01b00c6209200dc27f0f62001c1b48231140e0cec08582a90035018e13f87b10cc6214c01c883d00c62a443e8427f916e18d403187d115622092110c2a9000d0876226800680c708843d8800d10a609fc10e402181fa27d4502802100c50216042800684ff09fc1b28825072a1772147c5e3000d09fe11087b1001a214a11fc8250cc6214a110c2210e9e214a0bac737035a05d2117c51f000d088633188250ef2001a10ec395000e24bc34a83ae84230a9c0034197859e0b444654191835a06420b7c5cd000105063298b388223112c50940b78d6e02dc06dc0bd050d03661df83c30abd035602b895b16ad028647a8006810f001c13d867908ba121c2f884630f2604843e44001800213d406a80870c7e0a3c3138669024d00060a080110142000206ac1410022000426780d48143133c4eb40878142036440880870022028400080db06aa209a06dc14100220004267863f051e275c313890a810f02840a080110002133c15d827b104a021c41340d9814205040088001099e03641c2882701ab11744eb40bb863a087410d832c8143028418e81410022000426784b1027e09442bd863f067a2c9c36e828f13ae189c2a484f508ba135c10e8669117e02ec42a81ff0576035205dc395142502860a0813f04a215ec31f80bb01b20e0c050856081770c740a080110002133c258813f04a215ec31f833d164e021c36e828f13ae152422e821d08962152030c62f0a922e52000c1110022050409f82510af618fc06c828f0ac223fc317862d008a06a405d800104220f7c360806107c615d406d816e80c30364128857b0c7e23fc0d481970ac201140a0813f0022084417185450d4615b4388827f05be07fc03083e5003e12d44708a21076a0ebc13d8367104d08460cb85ff0c0616cc1fc847f161e05220cbc2eb08b505be1fb84aa8003050400880bb03fe15ec128813f0222036431f856111fe06a40508045051e15243178285050e0b7c17583df05c6001c29f86c10da605bc2ba800101a608820b7c63f0af609440888561008a0a1c17180d911fe06a4175853f050a0a3c2a486dd02461a5c00f8029127102ee2bd8251028204fc08880d90c7e158447f81a90142011414785490c4e1b74008884b1766048c25a8669017614c414340bb8a6217fc3018af30b6602ec65540a1808a0e041748603050e02ec1fc80a102910446008814104a215ec31f833d04222ecc0b78111116e0364441884f09a6123463f82f511fe001c08d82a703d6120c2748487032e318c0b641118c6a05bc11f814104a215ec31f881102220a3c1ad840882df084411f804b00220504128857b0c7e05bc11781111242134c2468ac7082508be008823f042208bc0b7c141002207fc31f857b04a22ecc443882509a60d9c147862f0696046c68c816e845f08bc0a04211847e0842184c3bb000d08fe11f877b000e22a44318011028204fc128863f051e152410e8379109607fc15d88f4843b0c7419688e3043a16fa173c48d0b26187211fc23f063a00440a0866310a607fc46b80070c62034a129c5bb0b862c1a11fc23f002209442bd863f05760bd463b828f0ac2189c25a866904a6215211fc0070c7e15ec147831d04a22ecc008814111ae094c11f81ff11e9094e1bc8408847f00543de8787108908be0ff822e845b0ee40034111903a2ecc40b40d98af623b2050c6a70a7d0046128857b0c7e23fc36e828f0ac223b402081a90a9200441c080a1024612d406c839b0a4d036657982870d2e301429f40a18af623b4008828f0a9218bc12888ff0352010431f85610dba050409f80a1070206a402082510af618fc08880d90ac615b436087110a5615d41f280db07f2238c1cb8286822318fc088839915e61624197828b0d2d02861c0825101420e6c0ed828315e61b4411040a184a203642b180a10ada1b0436a87110a5615d41f2800107f22d9a06cc2e7017614aa008c253051e18bc2bd88ed04a223fc0d480410c7e050409f80070022086411f822d04820a0c1a883df0d820c242ba80d901b623843e0430983520104102853080230c24003861f04a60a3c2a4862d0af623b412888ff0352010431f85610dba050409f852d00220814091853105062bcc2a38b128023)) (q (ReplayFast.packedGroup 6 0xdc3ed413387c62d7a093c673005504460f980088207332405683110706096a015c02b02a503c610d824911c22cac4dd40bf8e7e14fc2ed898a8057049c413802b0fe2044443b878f01ea1dda015c0bf0be600ac3438181024e08bc41340bf824e209c0be802b04f2120415d877d10a900ae09980bf02da01ac09388270056044418e832f065a009413c88770f1e040c07880090d1a082463940bf84f212040c08127104e04440be802b063a02ac43b878f09a6133c1978889115615fc117810501e22ffc42a868d040e2f1c5ee80ad1992082c214869d0c22055c3a183a5017e2d920b6c279026612040c08127104e0444015831d10ee1e3c19780e702da0cb408d80251376082c237418182fa00ac43b878f03e607fc004853910a904ce0be818103fe04cc42a41978452097a0c0c13302b621520bec877024e209c08887770be614540be81c510a905f60938827022200ac5ee843319922e5c5e380ad168d00ae093882700561fc4088817d10aa197c60c85af001222e414780d106060d6a0bec02b107e1fc401c8153854a1eca015c02b02fa054c093882710ee1e3c07a417d872a049c509882682a722fc099c1270efa209a015c133005504de1dd8c608267049c54e8826823307e400440dd872a0dac48e87d681ab065c2ff82c70592232a05dc2bb04020282044c211030205f405783b9018e02241614097860208d203ec2cf075d0026560800901ba035404b87d30be62a243de8273045d002606e80d5012e1f4c32685f315122cc43df87510f6a1604004879301fa2a3403e80bb0b62172c0d2407d8b0202ac18e82f1048a03e4470821b17ea11d41a183dc8013035406e85f3012e1f4c54480150f7a002415481ff0f76034c08c8381059e1f2426b8133099e143426483a900f9037606a80970fa619342f98a890f7a2cc405580090f7e1d44223865d0cb230fc4e7859d0b621f242a181370f6a16043b382bf147e31ec082832901ba1e4c1418cc304921eea09bc0970fa603543e685f315121ef428a8009060209dc36b8136812f035400487bf0ea2025c3c980fd0ece12bc48387b507921f342d7821c812f198404b87bd02a61ed405c822e82a7198404b87bd001202ac06a87bf0ea2160407a8153036a070c3b389cf0656041414b81a1093a19443078633074e083c14182df0bf60fd406942978b66230c23981bb0c0a0b7c06941a181aa1efc3a889cf0386150c63d80d50386054c19880f10341070e327830c8343198404b87bd02a60cc408280d500121efc3a881b50b0204fc2cd85770d961a7c0d084f50cf60f5c38182a701a61eec16f8b188343149c25f81bb03ba034c0d08380836b07fc13d80d30cee121c1c041538ea21efc06a80f506521d9a07acadd17ba02b45e380f50a85025e09f80d50f7e1d441bc8add17ba02b45e385430aee054c613858105d2234463d809705060b34382415381aa0de43df875117ba2f1c056854308521d0c36980090f6a068c3dd831d17fe332421585db0416232c1c1869d0c220e9405f86030afe15a2010c0210376034a06acac10fa200243e6801301aa04de3c980fd038503563e887bf0eee0354252412591f6255c35b408784360c7c196400980121ef40438ac106f2197a04bc2e918f60e3a043c0090f7a021c1bc8ac0810f00243de800d0f2618ec3df875115061ee43bb89f315ba19742d985b1020a18ac3138651065a15a4148873b18f61afc10587b502fe15d40ac87ba80d30aec29440099582002413c863b0f7e1d4411781bb01721e4c034864d04220804010852713b219642b988c3086a16c45c64069801208bc05c879301fa06ec0a582790f7e09cc07e8a8d0c760084297852713b215cc46180970a150026034808700121e4c66182a703fe1f240dd890e8013021c19e80690c9a1ed42bd83950f7e1d4407e8a8d00121f442e681a50b622cc405dca3f0a85002607e8087001206ec0a5811b02a9021e03487b5064e1eec0b7800115761f443338009037603541b8852703d901a63da857b072a1d443e980bb00d21eec000825118ee2aec2e3819703521a2c1c886f7145a1afc043813f01aa2ad43e88531081e0a1c1418af318160cac2d983cf0959021e3c9808701fa27fa034c12502aa06d409b897f00d2054c02c40bb95ba0a5c3da83950f7e1d443c981250f760c7405d832d18f61bda092c361182502ee31d800104a231dc55d8197017604941c842b38b6216cc39d426188f209845db82c7097109ce108820081ab02e400440cb842202ba05cc2110e0500fe26582a6805b0b5c33e4011892e0a9433f802d082a0a9433f83950be600443c180cb017200fa065c5c704a209e42f983f300ba0bf41398b3d059612e430d82b30162125205cc63f0f0615ec0088415054a19fc2f9851f064e171c1288395017223bc1a581a905a20ed433c868b037613d406a40b984a232d406c862f0646157c05c8b3d050e0b2c32184b907ca04845fc40b984a20c8c65a80d900a22c4a01fc57b04a218fc06c8b69050a02e4141803f00a20bcc0658be50dc5147e19e8279027e2aa224bc2a50b32147c33f8415092e00442e38674892f004c24b451f8c6a003401b8ab11021142e0d5850a805700ac42a42a5854a003407e8855154a00aa103c125040d13a60ac88348917122c27544dd8afa2e82255c00d0f45) (ReplayFast.packedGroup 6 0xbf404d401f8af60944145801f07d60f94030855e87d71c243888b830d8615d219fc27d0a4a0fa427c833e878f133c17e86e6876f0a9404d43938b5e0b0a1c7c00d109508ee02e823a86ab02a40b583ec8107020c22a84490c020b0a03ac24106a201d216ec04d05ca0c32135c27b076d08de045810f04dd02e61b5830101720eba116c237004505860fa83ae824f0e3c3ed40178b8a005a04ec00d0169005e165801709c2026a00bc017013a18342d48607024e12341658455118e2664269846b0029005e165822d060e005c22a8cbe802f049c24682cb08aa16dc2c9840b078e006400b83c508260b7418541278b32115409385a9013a32fc4108a9d0651049e44182cb02d62294093868909ea0faa093c2cb08aa049c0b0422d89c20c2a0b5c2a5061505861838cbe813b027430686090b5e0a541748201076902760b0809d06d20d740b541618b5211542d783a7065205843ce80f7120d05862d78932813b027413583930b3216a422a85af0cbe0dec1948cbe813b02742cc85af02c208b4129409d8b5e02740b0c29505d10276306860702c205ac04e829a82d716642d785c7052a01343f58001107105862d7816102d60a54026416183d6182c304860708aa02741aa833b0bb205842a78a96845b080411643eb85960c2a1ebc2e906150e9e235899087470ec41da870306e10e8627a811b0acd0e7e266839d87d60a9426041b7836e1b821c7c841071e1dda1cdc17706110e66026830c87271664427438f90821d9407a431180b200aa0dcc4c703720c421c3c2b70fbd0dde045803a86b7069c05b43398b8e0c2a18fc333065a041418f873a83ef13d404d40d788ea2184086807280df05dc15b80c704421f7c037808b042202bc0fb848f01ad079e08781090fbd06162d180ae830706140c1400983ce00220fbc1f700110cae1bb80088653138c00441e383c600220f2c1e50011021604280088117022c004410f821e002208ac115001107d60fa800883df07bc00441f183e20022084c109001105de0bb80088627198428a43118cc21442024c661009100ae33d802a861b19d4015430b8cf200aa17ec487005509ee13d802a85330a6401542fb8a3200aa17ac51b00550bce1eb802a85d31794015404d809a00aa172c67f0055049609281e085c32b4421f41d38c96074a0a4c581029101ce538807285af0c7421542c78c960ce2113c645044d0b161c584108267191c099428f8c6e1292140c64709b908ee2bf89f683b7134c241413584b204d20eac4150c61011e2ca804680f70c140ea4039807201ea003c599000d067e11d85ac83270de45ff417b85f600220bcc93d005504e622f802a813304e426b84c48123010402189bb0ec101162e485cf12f50076006801d0c4602ac1c384a9094e232407383c9001205e4147822107f21f04042806508ca00ec2248192803b00341ca804506f60de4004879904420adc3e0808b012205dc04c801d16960f2441084090422019405740998c9e196441085b1050208d2048c04506f220841bd8009001a1e641ca808b089605dc40b828102ba08d41ce85b309e10076022837b001200341bc879904421b7c3ae8b290aee024415b87c1011605dc04c82c5003a1c8c0cf409981161c1429583a308da0b7c1088723182202ba00ec04506f600241108379001a2ca42bb82b70f8202442c186a50f320e54162809902f6007411a81db0a490ade0bc800882f71c8c0458177015e0c240bd848b1821076e27a83950be62a54289809b8cee00aa00ec045073a0dec004800d06f21e6411086df0e462e74528839508da05e43e0801d011605dc057817b00ca3044275830b0606113c11a8a4b0076160423b821917310266594804506f20dec0048577012229441ca852b07460b8417282350ebe0fcc2ad4091801a1e6411086df0eba0e640bd82ad0a56149c4cc846d035a02440bb8099058a1c8c0bc80af173a10b4227806518220adc01d40998ada02c406540459652290c32e8bdd0cbe294c4b5864f088a01142c186f50ad2076c04c809b13420e4a0edcb290eee15fc4ec847707361bfc0ed41c794a6111459482e90bd50116006865d17ba197c529862b0c9e10341de844507420e7c2c181c70d7a0b1c5de82d7008a1d345938a4f02b216842f542d7838e14ec3bb42c793420d1c16381da85970bd401542a588ba00aa02fca53178e02b402f802715cd0a5e180836b17b214aa0c0c1810011097e1ca825e842f0d6409e85ab042e1d2c11e8aad00e909be0cf8008805f0aec017426b86b207b2118c49119ad072e4298279091a05b4156823107d6133413581cb08360f441ea84691322139c287423190a60ab40b68811109629742cc8009046208a44c8426381a62a74318425f857209162ee800884630f441224195857629e400484bb04620652067c205114a17dc067412f9042160445b8585110618e42bd857106b22dd4452853304c6193428485c707de19a432b84f509220c4c2b38c5f075e046c3a581bb025e29d40a542458122121211fc091001108d638f823e845305ec004422386be1e12107c26f01bd062e2a4818a840f163c11141f98a02137a046c08d109d07ce2bd87ea838b203c0daca5d1069069600687da834312ac422413b8276212a0c0c39508b6034a0bec3bf011e218a0b6c0151021055e0558afc82a7)))) (q (q (q (ReplayFast.packedGroup 6 0x9ce137808b070d09b6088828e8177084405d41b983721302111cc31044506ce16d80488307191433e8a3681cb0c041a9858d075e06cc18884e501ca060a0fbc1f7178509ae17281da84af0ba430a4255823a0eba129c2290b6907960f882e5014102360f2808c82c30d7c5378177037a1b940b0409b85ea026a121c2fb0acd081e08d8206847b2dac27e89768287032c0a14239803a08ae4088217953a054a104c2f3061907ee38a861083eb2a8c13741f384f61a820f5c27b0fb21e540c7c36103fe063a0f1c1190769076e08f830c83af07fc0ca41c9823206520e3c2fd0671063e0c7826a835f105454f419584f60ed40c7c061070106162e3802a82e30de40b840b1816203020b4c11102ee084406380af010a123c52b40eb81d60b0a0a3c221056e1f020a1c26f01d708440bb83ea802b0be418482fd03b500460088821153a0052071c2a51535032e0f781e3019500560088015003a03aa060c1770195005642780150022097c4104083810a09bc11482b709d6020c06040cf821e042427f40c1844213fa00ac84f0022208400a80c105ca22dc008882110d61e0c0678cb30ece1fac08e822e819f08840f880e3019d030642780c1023b07d40f280ca81d703ac08e412f86020d7c1d7411d909e04640088821021701f406940eb801a1eb4088822101c6033c194832b07dd038e071810f0e95033e13782b7025d030642783b500fb0b3c17b81bc80af133415284b680a31cd4144403b81fa0c74163805d144900be11d847713b20f2c29281d717a60492008c03b109e00443d68169005e00ec42780110f5a05a41b3833b04561d2c1b382110e0601f40c7402f82162c0a008c03b109e01441ac836510721fac02b82d5005e004401d884f00a20d6441c802f06ca015c0f987eb13d615c4067402f8076213c028836500ae07cc1ac88390fd616144f582d50c7e21ac3c1802f032a229202bc03b109e01441ac883901d60d943f58147002221ac02b80c101c219342f9863f064e1e0c32e822d192e00b2060c783007601444278359107218fc07585f3028e0d943f5801101c2015c0a681af040a2294579824704a208e2016c02d030a1a6c0a1825480af00ec427805106b220e40a383650fd60c9c435878313fe075c5fc8057023a03ec190852b1626030458641af80a200ec42783591072051c07583650fd6004407085f30c7e21ac3c1888300ba0c5413f818503ae063623c852a830b1a6c0a68286805b27fc254802d0d25053616284b8828f00ec42780eb082a0aec1da8119028e29e445241478076213c08c81bb00a20d943f58147110603dc4e041478076213c15d83650fd60d6441c848d099a071c00b83070b4a13b42738cbe823f171c000804c81d7047c01d884f00a20d6441c886b0f0608b401d884f04e600ec427811f01d601441ac8839116e0ed41c0886b0f0602cc030411f8076213c075817707020ed40fa80ca81d700ec427805107520eac075803b109e01441ac883910d61e0c1088221055a08b40de82b70452314c042874b197e020c13740eb8076213c13d803b109e01441b287eb06b220e445b832710d61e0c059864d166203ac090811e81d70bc431f813701d603ec09e8147022a12ca0a3c0570d66090a09ec38d158a06bc1a281410a06092439d413780e62b140a5411f8c9a18fc59882f1023e04dc546813d07ba0d0c51b814105c104f6326856d083a1cbc1134137823e047405982f10c9a03ec0a181150aa21bac1bf865c822b0f7417582491629014601d884f022a20e402880f714f222941dd854b06a5014601d884f00a2046408a8839027e00ec09b884e825f022c3a54051825e014408a88390676039c01d884f0c9a277c4528211042e195a028c12f0676045441c803b109e04f412383530236061417288b70f06039c0a382090e3209b43f58573135e05340288b930951051e08a883906a6039c08d8b0b18a504be1158219022a20e40c2803b109e0c9c23e823d0e9604bc0a38b750b5622920a3c1151072061401d884f10d61e0c17288b7027a16ac12388a5050a0a0c4ef814705c6070c46181fa825f04bc17282d4822b088408a886b0f06063419d80e718a631ac011418d822a21ac3c1822d039104560c68115067608ac0e4c23d056e1d2a08ac18d022a0ff20dec177015d063601d884f030a09ec15d88b710d61e0c059c64d01ee0a542d885b3037a2a3455b81c902a202cc0c641c7891a1334017877100020bfc4f441858076095c4274113876607941c083b0811b07d4057406583d612f4057403b872a094c01d8113072a094c01d835d08ae08ac1ce403b869a22dc1ca8253042202341bd83f5044205dc18480af010a07bc137886d056e1d2c11e80650076020c1ec408d872a094c04687eb08fa0da419d80e7081902361ca808d069a084441c88b710d61e0c15681c705960e6400085c706160bf409c8184838f2f7432e865f14a6193c22281c70d1d0e661658398869b0e54129834d10720d7422b8221073b261c3a5434d90d61e0c29c8221072a094c04682110be60fd41a687eb02ee02bc04281ef073a09bc00085c700560c34289843c873b02141378229056e1d2c11e806500760f2422789cd09d60f6445284d307390fd62ec825287df0ab465f43eb810a02ba0c2c185197d0a2e08c80a0806307fc15d803080c3) (ReplayFast.packedGroup 6 0x1a9c0b8808b07da02a414c814306520cac530408b81a204fc13c84b1099e0a941f48a7b0a6a0b141e4808b08cd05c66648168800b0efc00283bd043e14d435486d482d32f1c2bf81710b060e0c39e869d0c22176c0d84149827e20bc422876f10ae023e18e8cc903262b7447180ad17ba2f1c0ba80250a86024c38586bf04160f9c0478574818f03440bb80c1018e0214161822907550506068862b02ee030432d80c7010a0e4a098c073001200b423f80a3045605ec110813106f20492098c31d0a6e0cbc3ce80e7050a0cac12940a388422042004c06f005a01cc004811106362a240928810801301cc13b802d013a0dbc40880d1024a00240bd826701450496069810782ee031a05ac5cb044d01be01680b500e605a41cf812507e609dc4e3806f0f3a0f4c3d48bdd0f02041c11a80ad178e179c4e68701079d01be006806e824b204400681690f3102d60168073016a32bc0b68125022208840f34125813a01ba05ac2771022003405a8a8901a20c9c03b848d02620c141f8829c80e700b40924063893604843488063149e14141c583e700e61c2407d837303a5049608c839507d60c0411480d30755041e055804d01520f840bc8bb0819b19f40a0402f809a004c06f402d85ee00b400e8811042e09dc0688a9d01820c0c06981ef019a0a8a016c2f7072a00b40fe802f0ec220ac40787d905ba2a7441e876701fa02543cd40bf86220ce2017c02d03fa00bc1ca8a9d01222ca402f80bf024a1d9c07e8107072a02543d14125872a1f84083c9d90376042a05fca9d0122017c1ca8259017e1d9c07e809504420adc3d0835904a502fe1ca822106d2127c04ac1f10215017e1ca81d5023a034a017c7d70eba204c0ab839505ba20940178581038620744ef89cd047a009c02f881709420f2c2c18543057e1cf43698b9f0bb602545b482d1041a1c4a02fc9cd13be009c24d81c310260fcc02f80bf183e333c23988c1054102fe409875d0fae16044ef83f3024a009c0ab823d0386041c2e38149088202fc27b8a2d09f616cc1e74149812a0934171837f02921aa4378410790261d743eb858113be0fcc092825902ae08f405480df07c2084c51c85231186166c35d8106824b074c19182c6805f0b7441287d70eba204c0ab83950962022440b858513b211dc0e1852509ea069c017813f024a0af401585c7173e17f417185b308861a140c38bdc824b04941f487110e161b3405f809503b904964d38a0900aa04940ee824d05c61b1c5cf8b8305a20d1a109c7d70eba091c05b822104e100be40b88250fae1d74409823b04660f743cc83f705f200ba0fec02d045607f4109880e83fb00b40fe822b0426086a115c2f30739086e40e89cd13be0f24073821d075608841148a790c420b04035879883fb055c0fe821b07620c6c2d7801b153a08bc48381bb03e203f44ec87a2843709dc28482f304272a74046822e83fb07f440b83b1063616bc1d5801b0cbe241c23b8c1f045107f63ae88130962025c1b28799048e008c1f585af07561964121862b1515014618e863901fa038407c88e113fe086c340838b0d0500b601682f7006700740b688110456193415c8659044216bc10e83c9095e039c07e82730196169a016c2f70b8a0b5401684b100660c1c09f825f0c9a0ec41ca8639101e204c3ae88170fae19642ce81fd01de01444128acb0b620bc415e842480a316141d883950c7217cc00984150526086410983e114120534028828283fb1d7431c821503f900b62e284b100660c1c1d88371072a00b415c811d075e044a016c6390f32203c409875d102e1f5c1198a43192e0c54070833f0b0a07f401684f9097d0ec6068830107aa0872183c22106d208740cf831107720f12019c5c500660b5612f82d283fb18e440788130eba205c3eb8a430c9a161414a837f0dda1bac379870b07d228240fe867d0d5a0b542bb403387b200cc04484b109b618e440788130eba1f5c40b864d052a16142ce83b1104a2cc418343b180660224009841505260ec4120862087d7034418080ea875f0c4c20a83ae87bb1e6440b87d712ae20921ecc2b904510a4e14983d588a60b0a1e8c2b904671e6440b89db0fad02262fb836480670344180821d0586114c0198233086e0344044439d84ce0e721e1c3bd077e0eec42b433f88ee0a542d985b1067d0f061be812684771f5c3cc8817047620921ddc58516750c86190801a80eb252c240894b083d004603a80108397072c0084197832e0042120c241002103460688010812f025c00843b38aae004210ec21d00210b9e1738010800f001c00843b18a0e00421d5c4630021011e0238010826b04d400843a98846004213bc27700210e762b78010870f162c008425984b200421b4c4f300210d9620c80108027004c008431b863600421aec3c10021067e0cf801080f701ec008419b833600421acc3c300210d4e2b2801085270a4c00843518b2600421a6c3d500210cee1a880108673154c00843278b320042190c59500210c461e88010861b165c008430785e216c422142f9849a0b8c2a042f78c6a004216dc05508050b562ea88f0844b1afc34b8249064615d20a8c1d501a5035606a80d7181608940a841378c72193409b41e783ce09ca167c76510822f144ca85ff05c61c5a14fc2eb053d0b1653587fa850b09bc15b808b0aa9)) (q (ReplayFast.packedGroup 6 0x271c2bf8279070e08ac1f0817b011e315c0568bc717ba1e042a186a70a6a0f24002865e811f0034092402f807202240d080a30026000c00e815304d200bc0928cdb0469022601c80a30026000c12c8089011e0e640bd8235014e02ac059800d06f216843cf80f48167028c044816d01a60c6406482ad03ea08a41ac800e815706943ca40a7815609a41c3839f07c204ec5408a4e811f00e40518003003a054c3ce826906ca0cda044c2f3041d00e6009805b153a1e6407b803904f6277c031c3b7103900e60018063007208ca031c799039a03dc4ef8bc302960e8440e405b80ae08a415680c1133200440a34057872a0912009c09d00b6004c15c88108027016c009800300ae00e419e82b910261d743cc88170fae03dc18a858500ba26bc4e08b6114f203bc0dd85bd0256002458686c107be209202bc05b00060ae432686390f320a542d78a7900ad016e009809d0006016c40885a701fa018c42280890fb60dd42c2805d00de26bc069811b05be0662044c12500cf08440bd40638006027440885a701fa18e4546864d0eca210419e825900c61f6c1ba81cb0b022cc41768067021a0b3c03eca3f0b62150a033c639151a23c451b85d1083a06ac09b40638006169c31c8269070e0d941f0838f040e293a02dc013006a046404e810a806b08a408c83ab055a2664195823f00fa09bc1618035056e045a009c0030066016c00983d1007309a413b838700720d7c1f686570752018a009c03300b6000c2c6825f0c7219342ce8b290cba02743ae87990fae205c5ba858500ba0cfc1bf825d0dda004c385821907d20984202406386a630aa02dc0030066096431c864d0cb205cc2d7825f00af096440e86650a1215ac2e3866909ea317c3e08055869a090419c404d86562aca01dc3b306ce1ae2001c2f7000500162d7821c8007001454e80028027004c20a802d864e0a4a012c1ff072d0016001802d101e204c3ae8005004a204429c83990469009613d820904020652002c0030eba204c4078157005a193464c8811000a1f5c012881714860a54077803b104a0bc42d885b30166013424d89cd079a07e42c180550e750136326804d0202061c0c482250a86127426f85030a7e016c175847b0185013654684af0a860f34112403b805a07b400481ff06e1009612c83f319322044326881300e6209414a85b10b66022440e849b139a277c08083cf0e02135428085e6800b000c13b8c99102200b400282950b5e0ec2002c75d1026203c04b80730f3202cc00d4003805a001400180b5004a0db401d8063046a01d4048804d00ae019c0068379184e05144688cc907060efc1de8857056a263c20040679082049c0b6884500ce09b43ce406780ce03f402e80f101aa2a3413f82b2809b1f6c3ee87d90fc2292c66480ad17ba05a201dc04d046a055c04780910076015e4158ca901e900ee12c80570076044426980a7018f049c0b6828e814f0c741bc8145065e218c073851d014d00ee4e380f5028a315c01d884a811f013411a83f302ae06943ed87dd0eaa1f64525808e804b000c01240b5800600b401280a30163044404580a986520cac1568998811708845e5823702121f02031c0130115013602682cb064e06da012c02d0391000e0028157005a018c0018025195e20a44208765024e05b442287db063a19342c2806f051e034c2d382df01fa017401d89b7050e26bc5b0827f18f60d0c3948ad880df06ec08885df0b4d019e0828066804b055c408880f102e1f5c0068a89070a19342c2801316fe19ac2e3802500de12c43b5406f8eba204c06f8247068e0d141928b8303562f6a012c01301620f840544003805a0284031800502ae00b440788170fae01bc09f875d102604641ca8009104a16143268003093602d41bf86ed0dde1bac02a8025018e1a6431981230d620d242d8829f0cf900962c2864d16620f340128b4b053e03342cd40b58c9a2cc432d8bc717ba160c2148577004a015434f854d051901561918249081e19f41a340258b0a0f3402a8939080e00942fd82888007161432680fb06fe1bb4374870b0d6a0fa4058822500060a343588427016903ee2c2864d16620bc432d8bc717ba150c2c185770e161c9c1f48227016217d4202805b0cfa060c2b681ab06920c9409e40c786460c9434c40b1879a0b6a037c00500c6205c016880f0fae16143cc805d04fe1d744098119072a055c037882505e202c40908691144a053c28280fb022a0782058c05d04fe02c41bf86ed0dd61c2c1f483bb04fa0f3423d82750d2d02c63268b310cb62f1c5ee85430b361c2c39583e9044e17d413e406f857606ba031c00502ae00b41f9825900de02c4657882910821d94093816d0c9a0224425806304da169a058c811101e12640518a890c9a044424682ad16fe13d4287832906562662037c005005a01bc050c119030101ce15d848d082a0c9c30e406f8c9a1f5c3ae8813101e04641ca83f302ae022440e8009104a16041788b3100de0dfc37686ef0de61c2c1f38bb10a0214142bb83df0b62172c2ff406f8c9a2cc43ae881307e62f745e385430e160f9c5d880b111b9002615d80a0800b00b4037800900e60014098408b809a0b2c1aa4005818e08ac0bd8157024a0de418d8235027e09dc13c81490afe0504197832d01ce041459380ad17ba2f1c00285430e16) (ReplayFast.packedGroup 6 0x2e402c800300fe02442b985f306fa03a40568bc717ba197400282bd0fb2189c0c881fa80b307c40c040538052014c0314057938a00ca029c01700ae000c2b9807f01220df40398ab1015a19745e38bdd057a27643cd8627038207ea014c00300c615cc0188017072a1d7440b880f08ee00a409f80530fae2efc128840f00b214ac0e085630d161b0447789a9064a0d040944059827e1d741ca852b06b61492029c017102e11dc14b40298006018c31d8017102e11dc407875d102615cc2f980310f323144029881d00b21f5c11d8bbf00ba094420781d9167a0a1c014853107fd0166001803100c6005c2f9803d00b20eac17d84d909810166001830101a20b0c042823f00b200ac17d82f504062662031c069089a018a011c3610045018e034803100c601d40418003072a1e2c2408873107a0df4244800118ee2aec04380ed01fe06a416886970dee0e42041c03100d20b94041841504220e8a03ac0751049020e00182e5002e0dac190830f01060294174870280eb0b94407826b01ba07a2031c063000604fc00b83950b3e079400d878b0902221c03a8c770002094455d82d1035202dc0c6868a81070b940ad40698062020c54e80688107015c031407395621e8a034c8250f320b940fb4063904a0b941938415076a06ec04682e90c3217a4185403395621e52018c003006619042e685730dba018c018839505720252031c0030c8217341a78573002e0e543ae88170c9a2cc447881c308ee16742c186030a561b8c16482bf017a0bba019c03100660e5415c81f102a100ce00b8817027e0e5401d803306c2330c034403380061f5c320864d0af2167414a875d1026203c102800104a2175c2e9803301de018c23c81d080c7000c00085d704a219040a6853f15e60892019c0030c8219342ce8215016e05742f54031800600c403185f3062619042e685730dba097c00185730b9a190400b875d102e1e64019864d166231540e18b7708ee0d7c501860305c61f5a031c25f002e1e645ba881d09b200ec1e88003002e00f411481b88063000c00b803100fe097c00186410b9a0d3c3ae880f0f3219345988b770386038455b403184be00c201dc01700c6006a018c01704ba018c01d8371006101b600185170c5a0a02034c003102e148440e401985560062031c30f005900ce00b88170f3211dc62881128063209420a8254805b034400d8321005900be00180d1033a0a6a00fc0310005005e17b8033002e007c0eb40178066007c0ff802f002e025c1538003153a00c63eb816f101d005e001802f002e012c031801f09a600bc034848d06a229a401884e1152d018e12e8a5d1151005e00f84d3005e330c0318069091a0aec00b406384ba2a4441e403385ee00ca013c0030c9a266c5558295035a16c42d980f714f20b8200bc771002e009a019c01f006600bc026c27b153a1e6453c806280671934017804d0066007c01784b10006193462082950b6216cc5558a43035a0df43cc80f705c1013632e837d009a1e62019c01f005e00cc022c2b904b9009e17f82e68047304c001401f85ee008c226802f003e0fcc03681c50006161c2bd8395004e000412880d900e60df43ae881d093609ac254823d199e097460f88c1008901ce0018251000215ec4b5865d01062c9c477834b0c4e18a416884c30abe1a2c25a84be80db00bc03680970045009e54882d2803f008c17b813f005e025c66180030c7612c41f9839500da01cc013808306fa204c3ae880f04ba00042e3801f0056241c27a83348107000c31d857b0cba25ac3138083142e203a041c00304a223bc1a5855f062e06a41f283910dfa1c42013c02706fa09ac407402785ca0d4432f85af0462026c0134073800618ec32682b90cb2204c3ae880f02de00042e9801f04c901b654e87d680470bdc011405f82aa000a011c02f0046017c54e879880bf2ac4026c0f713be207201dca9d10261d743cc822d101d008e17b84b1005e0fcc011833d00762a7400188130f321f5c31d80f7039a15ec079814b192e092a01dc02306be0c340688222804700bc2588a9d10261d743cc8023101d00be026803b005e013408c82a7005e04641ca805f0216324202fc02f009a01b401981c9000605bc02f882480db04641ca809702161f5a026c2f7005e04640c0803480670d44039402f806600ec01981f1072a042c110808b019e051c1a6806d005d00ce17b8010804f0bfc12b80ae8023015c156822913320474008401381a20c3419d80be802308440bb81bd056e0e040418011022d00163f08c210901000e17b8003000a004c019804d153a068c19e875d10221f5c00e837b073208d46528581004e205c1d28c2514a6073c0df846105a20b3430183fb0a81009e40983f3026a207432f89cd13be16cc32e8027079e28b4148404d8066000c00281a3002602240478399022208d40638379034616845e38bdd015a0de40268b2901e901361bc87dd0a861e04434893b01ce0ab4114804d0285023e00e81528113204401fc01d016100ce00180050346004c0198039195e0f0201ccc99102100ce00180050346004c0198caf02a500ce01980b0805f09041bb4013800a00fc00140058072028c54e80390146004c0018089034200bc1cc8235138e00141ba80ab011e315c3a680f4811f028c07e8980800b028c0d08399046a))) (q (q (ReplayFast.packedGroup 6 0x1f6c40887651082001c0b6803301e9002e00c8009800a05b4408800500022a74004822101ce032c13940078022004c00e800700360014000823500160b2c010812d00bd004600280070026007400d8235002a002c165802100222a7415b4011803a203c00887d68043066c16c807a803700146578039056d004e0028001102205b4420877706fa032c14740078036004c0738007000a0de40144007800a08d400380210036007411087c1005a009c01840078036004c003800106f2039c4718a9d021e0b12003c005046a004c011801b003a203c3eb8007004e251200dc005002605b4408801b005e00ce002800106fa09b2017c00501ce00a611a8333043200ba011c3210002000c0688305033a057a00dc005046a0064010801b0031004e1108012802b00041658327002a0b9a009c005004608d40098021003200a4120802d004e00c40028235005f2a740174031800a000c01e8031046a0b2c31d8817103a1a241f18a4f09ea046c1eb816306ad00c600084cf01c500be193839b01d5009e0028001195e00e40134029800a008c11a8013004200643e08caf06f200a410c8a448053001454e823505960c9c030830901d5008e000800502da204454e814280430004190830503360d8c02380710789004e1108012800f001411a82cb064e047c003848d06a2184a009c0050026006411a8023005200b40178031000e203c4158ca90eed001e00282350596001a008c005046a047c165881700420042018c7dd14961dda017c005046a0b2c3ed8007105100b6193835100a900a600c82cb0e8e076c3fd4023800a00040098019004632bc01c87c1004f0444054823680470004002801902da20444148a91022209ca00cc0050471004e0028235064e0c84182819b0036008c1e282d900f6185c16580270052004c00c402980060f6c21881b2804f000c000842f08760f6c0248077032d008e000800301a201ac0ce829c803700140008235060a0c84193801d108205b44088777051e00b400d822102ce05940cf85ee8043000c128811f0045007e1bd88130eba040c000804f0fad005e09f8000801b000c313831708c1000617b80050006005c00e800d01460f4c3a6879f0c76000400f857301ea2b745ee8bc7015a0c7c012802107c61e0409d84d101260a9410581850ab900960018bdd0a861b6c3698add063e062c04982d7020a116404f4021815a2f743cf8bc70a8628b43c083cf14a5007e00b800d07a61e7c3bb401785ee00144088a9d000a054c002879d171603f4004c0d1120e16bc060808506060b0a000c0050b4e003417b800500022a744084001800a02745c580050006000411a85a70c9a2cc42b985cd013a1d94420864101fa2a3400480ab02de01f44ca4009800a034404e82ad04520d741d3823f020e0b0a000c2f7000a000c2d3809d014603f4004816d0572007c055857b000204ec02589390792005c0d089c107c6128c0104017864e12341a88055082e01e423480c503e900060018005013a028c2d38009057203f400f80ab0af60dd400082ed0042068426680990612005a010c00500061d9415c80fd13822d8403781e101a6093c312401f860a005e03380d2801300142f982b9002e00dc0044017800a204455881528003001400185a7014603f423f831d013a21041b782b90662005c00d80ab000209442bd8abb01f203c42eb838d01ae14f438e80da803717cc1908305005d005e002876510820ae42f9808f00a200261828020800b0bdc0028009003e005c13d818e802f001400f80090052005c0488025003620ac3ec80e9004d006e5488058802f00a4001803106fa005c13d803d0036001c417883d082a00cc2e3803509ea0a940368834806b20f417481b5099e0f1c0324033864e0c2c30c813905fa124c1d6820314c1001e00182510002171c1858139054a0bf40038033110e008c454403389de124c1d680af0066008c1588a1880670ac44af401b803604fc54781ea80630e542cf800304f60a2c0f184810702071c000401b83fe09ec1b58a41003500a6001827b002e205c40780250fae094400085c7076e008c40e402586d607ca011c00302fe18b4040830a803f0014004804d00b500460b5881c801300940088005000600242e6857b0c76005c00f86dd004e0df4074803b0045009e0ff8180803f002413c82a9003d002601382b903fe0024412402783fe0e54013803104c5009e0188824804b000c008857b002e19340148027004a2aac2808505006a00ec07480328077000c020804302661dba019c003002e00440148027004a193455585010a0a00cc01ac0030af618ec3ae88170f320f8c5e0827d055e11442a884710b0500ce00280a080630aec1454027802e00440148005004a009c050837d0045009e0128005004e00d2012c025000a02ec02280a080530f0c3cf4025800a02ec4124023800619342e6863b11e22aac5ee8bc7015a008a008c02505720042012c00501420042011c1ad0f110046002802300221f5c0128027800a009c3cc40238022193408c80030fae173400b88170af21d741ca899b155606b4097880f0716077c2d783ea802300ec3eb4005800a00a401180030052018c00b807f002200c4019807300ae1d340744031902e1e6423b8c508053001403185f300620d7c0728161000b018c00b802900a6) (ReplayFast.packedGroup 3 0x9e4004800f139a2ca4008c00506f2001c00980150f0212c467880ad17ba2f1c2a18025145a00441e74001899e0002001c6dd0005005e53d8000802b18ec00140138ae6000a008c3e30005003e0018001002e0014003863b00120de456e81590122003c2748863063a064c47180ad17ba2f1c2a181050d7e1a5c1058574801f0004002801d0222001c54a84cf054a29ec110800b06560ca45c2800d855a003a005c00114f6088411b8b8480130024000803f0009002600180090fae1d744098005000e15cc31d8a9506f614e467f80ad04b60e2446881bf001900260008005000e007413c801f01610016002800b0012)) (q (ReplayFast.packedGroup 2 0x16841bc8a9501ea000c0be85c702f1000600380050026005400785a100120de454a801d00160cac19480190fce2acc00082a5002e088400684388017001400e80070026005400785a100120de454a800b003303d400188630b8e0a94015400b800a00740338007001e2a543f38001054a002a007c009153a) (ReplayFast.packedGroup 1 0x5ee002454e800f0012000400187dd00222732001c009000a001c00980150962))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h42 h44 h46 h50 h58 h60 h62 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4007 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,(R Z1841 u164 164),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z284,Z4107,Z284,Z284⟩,(R (R Z991 u28 28) u148 148),Z2034,Z3300⟩,⟨(R u42 Z458 42),Z1219,Z2394,Z3632⟩,⟨(R u93 (R u77 Z644 77) 93),Z1558,(R u60 Z2665 60),Z3926⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4028 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z889 u22 22) u50 50),(R u37 Z1876 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4131,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u57 Z2076 57),Z3328⟩,⟨Z503,(R u57 Z1245 57),Z2435,Z3690⟩,⟨Z705,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2699 u124 124),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,(R u37 Z1906 37),(R u57 Z3010 57)⟩,⟨(R u7 Z344 7),(R u85 Z1112 85),(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨Z547,Z1355,Z2485,Z3823⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),Z2795,Z3967⟩⟩,⟨⟨⟨Z163,Z4084,Z163,Z163⟩,Z945,(R u37 (R u7 Z1973 7) 37),Z3211⟩,⟨(R u65 Z415 65),Z1187,(R u101 Z2304 101),Z3545⟩,⟨Z587,Z1426,(R Z2619 u179 179),Z3905⟩,⟨Z782,Z1765,Z2837,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1850,Z2887⟩,⟨⟨Z289,Z4113,Z289,Z289⟩,(R (R Z996 u28 28) u148 148),Z2052,(R (R Z3313 u124 124) u126 126)⟩,⟨Z467,Z1223,Z2406,Z3644⟩,⟨Z669,Z1563,Z2676,Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z328 71),Z4143,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 (R u85 Z1054 85) 93),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3357⟩,⟨Z515,Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u7 Z722 7),Z1650,(R u101 Z2729 101),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨(R u71 Z363 71),(R u7 Z1137 7),(R Z2221 u123 123),Z3471⟩,⟨(R (R Z568 u44 44) u140 140),(R (R Z1364 u28 28) u155 155),(R u57 Z2503 57),Z3866⟩,⟨Z769,Z1712,Z2807,Z3972⟩⟩,⟨⟨⟨Z180,Z4090,Z180,Z180⟩,Z952,(R u101 (R u71 Z1999 71) 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z443,Z1200,Z2370,Z3598⟩,⟨Z592,Z1434,(R (R Z2642 u113 113) u123 123),Z3912⟩,⟨Z790,Z1791,Z2845,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z833 u21 21) u145 145),Z1861,Z2903⟩,⟨⟨Z293,Z4119,Z293,Z293⟩,Z1008,Z2056,Z3319⟩,⟨Z478,Z1227,Z2412,Z3651⟩,⟨(R u77 Z680 77),(R Z1577 u29 29),Z2683,Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,(R u93 (R u85 Z1064 85) 93),Z2170,Z3385⟩,⟨Z525,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2464,Z3769⟩,⟨(R u77 (R u71 Z733 71) 77),(R (R Z1654 u94 94) u95 95),(R u62 Z2755 62),Z3956⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,Z926,(R u101 Z1937 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z367 71),(R u7 Z1149 7),Z2258,Z3489⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2586,Z3897⟩,⟨Z773,Z1750,Z2815,Z3976⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,Z964,Z2023,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u42 Z450 42),(R Z1205 u22 22),(R (R Z2380 u106 106) u126 126),Z3603⟩,⟨Z596,(R Z1444 u124 124),Z2647,Z3916⟩,⟨Z796,Z1817,Z2858,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,Z1868,Z2909⟩,⟨⟨(R u7 Z311 7),Z4123,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1017,Z2061,Z3323⟩,⟨(R Z491 u106 106),Z1233,Z2420,Z3666⟩,⟨(R u77 Z687 77),Z1609,Z2692,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,(R u101 Z1899 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z340 7),(R Z4157 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u85 Z1105 85),(R (R Z2193 u44 44) u171 171),Z3413⟩,⟨Z538,(R u122 Z1330 122),Z2480,Z3813⟩,⟨(R u71 Z749 71),(R Z1658 u94 94),Z2783,Z3962⟩⟩,⟨⟨⟨Z159,Z4080,Z159,Z159⟩,Z940,Z1957,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z387,(R u85 (R u71 Z1167 71) 85),(R (R Z2275 u106 106) u124 124),Z3500⟩,⟨Z579,Z1421,Z2613,(R Z3901 u22 22)⟩,⟨Z777,(R Z1759 u106 106),Z2829,Z3982⟩⟩,⟨⟨⟨Z188,Z4102,Z188,Z188⟩,Z970,Z2029,(R (R Z3262 u95 95) u123 123)⟩,⟨Z454,Z1212,Z2385,Z3610⟩,⟨(R u93 (R u77 Z631 77) 93),(R u62 Z1513 62),(R u60 Z2655 60),Z3920⟩,⟨Z800,Z1825,Z2869,(R Z4003 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4009 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,(R (R Z1842 u44 44) u164 164),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z285,(R Z4108 u50 50),Z285,Z285⟩,(R (R Z992 u28 28) u148 148),Z2048,Z3310⟩,⟨(R u42 Z459 42),Z1220,Z2398,Z3633⟩,⟨(R u77 (R Z647 u69 69) 77),Z1559,Z2666,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z890 u22 22) u50 50),(R u37 Z1879 37),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1022,(R u57 Z2080 57),Z3351⟩,⟨Z509,(R u57 Z1250 57),Z2444,Z3696⟩,⟨(R u7 Z710 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700,Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,(R u37 Z1908 37),(R u57 Z3011 57)⟩,⟨(R Z360 u136 136),(R Z1128 u94 94),(R Z2218 u105 105),Z3430⟩,⟨Z548,Z1358,Z2486,Z3824⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),Z2798,Z3968⟩⟩,⟨⟨⟨Z164,Z4087,Z164,Z164⟩,Z947,(R u37 (R u7 Z1974 7) 37),Z3225⟩,⟨(R u77 (R u65 Z418 65) 77),Z1189,(R u101 (R u77 Z2311 77) 101),Z3546⟩,⟨Z588,Z1428,(R Z2620 u179 179),Z3906⟩,⟨Z785,Z1773,Z2839,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4013 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),Z1852,Z2888⟩,⟨⟨Z290,Z4116,Z290,Z290⟩,Z997,Z2053,(R (R Z3316 u124 124) u126 126)⟩,⟨Z469,Z1224,Z2408,Z3645⟩,⟨(R (R Z673 u13 13) u142 142),Z1571,Z2677,Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z331 71),Z4146,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u85 Z1056 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3359⟩,⟨Z519,Z1305,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3754⟩,⟨(R u7 Z723 7),Z1651,(R u101 (R u85 Z2736 85) 101),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨(R u71 Z364 71),(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3472⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),(R u57 Z2506 57),Z3868⟩,⟨Z770,(R u42 Z1723 42),Z2808,Z3973⟩⟩,⟨⟨⟨Z181,(R Z4091 u50 50),Z181,Z181⟩,Z956,(R u101 (R u71 Z2000 71) 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u42 Z444 42),Z1201,(R (R Z2376 u106 106) u126 126),Z3599⟩,⟨Z593,Z1437,(R Z2643 u113 113),Z3913⟩,⟨Z791,Z1799,Z2850,(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),Z1865,Z2906⟩,⟨⟨(R u7 Z303 7),(R Z4120 u50 50),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1014,Z2057,Z3320⟩,⟨Z480,Z1228,Z2414,Z3661⟩,⟨(R u77 Z682 77),(R Z1579 u29 29),Z2685,Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z335 7),Z4152,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u93 (R u85 Z1067 85) 93),Z2185,Z3386⟩,⟨Z526,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2465,Z3773⟩,⟨(R u71 Z736 71),(R (R Z1655 u94 94) u95 95),(R u62 Z2767 62),Z3959⟩⟩,⟨⟨⟨Z156,Z4075,Z156,Z156⟩,Z932,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨(R u71 Z368 71),(R u85 (R u71 Z1158 71) 85),Z2267,Z3491⟩,⟨Z575,(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z2590 u113 113),Z3898⟩,⟨Z774,Z1751,Z2817,Z3979⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z966,Z2025,(R (R Z3258 u123 123) u125 125)⟩,⟨Z451,(R Z1206 u22 22),(R (R Z2381 u106 106) u126 126),Z3604⟩,⟨Z597,(R Z1445 u124 124),(R u60 Z2652 60),Z3917⟩,⟨Z797,Z1818,Z2859,(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z866,Z1869,Z2910⟩,⟨⟨(R u7 Z312 7),Z4124,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1018,(R u57 (R u42 Z2067 42) 57),Z3324⟩,⟨Z493,Z1234,Z2427,Z3668⟩,⟨Z693,Z1614,(R Z2694 u124 124),Z3943⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,Z906,(R u101 Z1901 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z341 7),Z4158,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u85 Z1106 85),(R (R Z2194 u44 44) u171 171),Z3417⟩,⟨Z540,(R (R Z1335 u89 89) u94 94),Z2482,Z3816⟩,⟨Z758,Z1659,Z2786,Z3963⟩⟩,⟨⟨⟨Z160,Z4081,Z160,Z160⟩,Z942,Z1958,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R u85 (R u71 Z1171 71) 85),Z2276,Z3501⟩,⟨Z580,Z1422,(R Z2615 u179 179),(R Z3902 u22 22)⟩,⟨Z778,(R Z1760 u106 106),Z2832,Z3984⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,Z971,Z2030,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u42 Z455 42),Z1213,Z2388,Z3611⟩,⟨(R u93 (R u77 Z635 77) 93),(R u62 Z1516 62),(R u60 Z2656 60),Z3923⟩,⟨Z801,Z1831,Z2875,(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4010 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,Z808,(R (R Z1843 u44 44) u164 164),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z287,Z4109,Z287,Z287⟩,(R (R Z994 u28 28) u148 148),Z2049,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u42 Z460 42),Z1221,Z2401,Z3635⟩,⟨Z652,Z1560,(R u60 Z2667 60),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,Z891,(R u37 Z1880 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z321 71),(R Z4141 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u85 Z1050 85),(R u42 Z2126 42),Z3352⟩,⟨Z512,(R u57 Z1251 57),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3750⟩,⟨(R u7 Z713 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z914,(R u37 Z1911 37),(R u57 Z3012 57)⟩,⟨(R u71 Z361 71),Z1129,(R (R Z2219 u105 105) u123 123),Z3469⟩,⟨Z551,(R (R Z1362 u28 28) u155 155),Z2487,Z3825⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),(R Z2803 u126 126),Z3969⟩⟩,⟨⟨⟨Z178,Z4088,Z178,Z178⟩,Z948,(R u101 (R u71 Z1988 71) 101),Z3226⟩,⟨(R u77 (R u65 Z424 65) 77),Z1191,(R u101 (R u77 Z2317 77) 101),Z3548⟩,⟨Z589,Z1431,Z2639,Z3909⟩,⟨Z787,Z1787,Z2841,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4016 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z819 1),Z1853,Z2889⟩,⟨⟨Z291,Z4117,Z291,Z291⟩,Z999,Z2054,Z3317⟩,⟨Z472,Z1225,Z2409,Z3647⟩,⟨(R (R (R Z674 u13 13) u46 46) u142 142),Z1572,Z2679,Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z332 71),(R Z4147 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 (R u85 Z1058 85) 93),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3382⟩,⟨Z522,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2462,Z3756⟩,⟨(R u7 Z725 7),Z1652,(R u101 (R u85 Z2742 85) 101),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R u101 Z1935 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z365 71),(R u7 Z1146 7),Z2254,Z3475⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1366 u28 28) u155 155),(R Z2511 u50 50),Z3895⟩,⟨Z771,(R u42 Z1727 42),Z2811,(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z182,(R Z4092 u50 50),Z182,Z182⟩,Z958,Z2011,(R (R Z3234 u64 64) u191 191)⟩,⟨Z446,Z1202,(R (R Z2378 u106 106) u126 126),Z3601⟩,⟨Z594,(R Z1442 u124 124),(R (R Z2644 u113 113) u123 123),Z3914⟩,⟨Z794,Z1813,Z2855,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z843 65) 85),Z1866,Z2907⟩,⟨⟨(R u7 Z305 7),(R Z4121 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1015,Z2059,Z3321⟩,⟨Z483,Z1230,Z2415,Z3663⟩,⟨(R u77 Z683 77),Z1606,Z2686,Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u101 Z1896 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z337 7),(R Z4153 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u85 (R Z1072 u69 69) 85),Z2188,Z3388⟩,⟨Z529,Z1328,Z2473,Z3774⟩,⟨(R u77 (R u71 Z742 71) 77),(R (R Z1656 u94 94) u95 95),(R (R Z2776 u22 22) u50 50),Z3960⟩⟩,⟨⟨⟨Z157,Z4078,Z157,Z157⟩,Z935,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),(R u71 Z1161 71),(R (R Z2270 u106 106) u124 124),Z3495⟩,⟨Z576,(R (R Z1391 u89 89) u123 123),Z2594,Z3899⟩,⟨Z775,Z1754,Z2821,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z186,Z4096,Z186,Z186⟩,Z968,Z2026,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z452,Z1209,Z2382,Z3608⟩,⟨Z598,(R Z1446 u124 124),Z2653,Z3918⟩,⟨Z798,Z1819,Z2862,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z878,Z1870,Z2911⟩,⟨⟨(R u7 Z315 7),Z4125,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u57 (R u42 Z2070 42) 57),Z3325⟩,⟨Z496,(R u57 Z1239 57),Z2430,Z3670⟩,⟨Z696,Z1620,(R Z2697 u124 124),Z3945⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z907,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u85 Z1108 85),(R (R Z2195 u44 44) u171 171),Z3424⟩,⟨Z541,Z1341,Z2483,Z3820⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),Z2791,Z3965⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,Z943,(R u37 (R u7 Z1962 7) 37),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z396 1),(R u71 Z1174 71),(R u37 Z2287 37),Z3503⟩,⟨Z581,Z1423,(R Z2616 u179 179),Z3903⟩,⟨Z779,(R Z1762 u106 106),Z2833,Z3985⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,Z973,Z2031,Z3298⟩,⟨(R u42 Z456 42),Z1215,Z2389,Z3612⟩,⟨(R u93 (R u77 Z637 77) 93),(R u62 Z1519 62),Z2657,Z3924⟩,⟨Z802,Z1837,(R (R Z2880 u64 64) u184 184),(R Z4005 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4011 u22 22) u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,(R (R Z1844 u44 44) u164 164),Z2886⟩,⟨⟨Z288,Z4110,Z288,Z288⟩,(R (R Z995 u28 28) u148 148),Z2051,(R (R Z3312 u124 124) u126 126)⟩,⟨Z461,Z1222,Z2404,Z3641⟩,⟨Z664,Z1562,Z2674,Z3929⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z892,(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z322 71),Z4142,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 (R u85 Z1051 85) 93),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3353⟩,⟨Z514,Z1288,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3752⟩,⟨(R u7 Z714 7),Z1649,(R u37 Z2706 37),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨(R u71 Z362 71),(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3470⟩,⟨Z557,(R (R Z1363 u28 28) u155 155),(R u57 Z2499 57),Z3854⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),Z2806,Z3970⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,Z950,(R u101 (R u71 Z1997 71) 101),Z3231⟩,⟨Z440,Z1199,Z2359,Z3550⟩,⟨Z591,Z1432,(R (R Z2641 u113 113) u123 123),Z3910⟩,⟨Z788,Z1788,Z2843,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),Z1858,Z2894⟩,⟨⟨Z292,Z4118,Z292,Z292⟩,Z1002,Z2055,Z3318⟩,⟨Z477,Z1226,Z2411,Z3649⟩,⟨(R u77 Z679 77),(R Z1574 u29 29),Z2680,Z3937⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u93 (R u85 Z1060 85) 93),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3384⟩,⟨Z523,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2463,Z3757⟩,⟨(R (R Z728 u13 13) u143 143),(R (R Z1653 u94 94) u95 95),Z2753,Z3955⟩⟩,⟨⟨⟨Z141,(R Z4073 u50 50),Z141,Z141⟩,Z924,(R u101 Z1936 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z366 71),(R u7 Z1148 7),Z2256,Z3488⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1388 u89 89) u95 95),(R u122 Z2581 122),Z3896⟩,⟨Z772,(R Z1735 u50 50),Z2813,Z3975⟩⟩,⟨⟨⟨Z183,Z4093,Z183,Z183⟩,Z961,Z2022,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u42 Z447 42),(R Z1203 u22 22),(R Z2379 u126 126),Z3602⟩,⟨Z595,(R Z1443 u124 124),(R (R Z2646 u113 113) u123 123),Z3915⟩,⟨Z795,Z1814,Z2856,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z849 65) 85),Z1867,Z2908⟩,⟨⟨(R u7 Z306 7),Z4122,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1016,Z2060,Z3322⟩,⟨(R Z490 u106 106),Z1231,Z2418,Z3665⟩,⟨(R u77 Z685 77),Z1608,Z2689,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R u101 Z1898 101),(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126)⟩,⟨⟨(R u7 Z339 7),(R Z4154 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u85 Z1103 85),(R (R Z2191 u44 44) u171 171),Z3390⟩,⟨Z535,(R u122 Z1329 122),Z2475,Z3811⟩,⟨(R u77 (R u71 Z746 71) 77),(R Z1657 u95 95),Z2780,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,Z938,(R u101 Z1940 101),(R u62 Z3167 62)⟩,⟨Z386,(R u71 Z1165 71),(R (R Z2272 u106 106) u124 124),Z3496⟩,⟨Z577,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2606,Z3900⟩,⟨Z776,Z1757,Z2824,Z3981⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,Z969,Z2028,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R u42 Z453 42),Z1210,Z2383,Z3609⟩,⟨(R u93 (R u77 Z628 77) 93),Z1512,Z2654,Z3919⟩,⟨Z799,Z1822,Z2863,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z887 u22 22) u50 50),(R u37 Z1873 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u57 (R u42 Z2074 42) 57),Z3327⟩,⟨Z499,(R u57 Z1244 57),Z2432,Z3689⟩,⟨(R Z704 u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2698 u124 124),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,Z1905,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z343 7),Z4164,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u85 Z1109 85),Z2214,Z3425⟩,⟨Z546,Z1353,Z2484,Z3821⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),Z2792,Z3966⟩⟩,⟨⟨⟨Z162,Z4083,Z162,Z162⟩,Z944,(R u37 (R u7 Z1971 7) 37),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z410 u13 13) u137 137),Z1182,(R (R (R Z2299 u13 13) u46 46) u173 173),Z3505⟩,⟨Z586,Z1425,(R Z2618 u179 179),Z3904⟩,⟨Z780,(R Z1763 u106 106),Z2834,Z3986⟩⟩,⟨⟨⟨Z191,Z4106,Z191,Z191⟩,Z982,Z2033,Z3299⟩,⟨Z457,Z1217,Z2392,Z3613⟩,⟨(R u93 (R u77 Z641 77) 93),(R (R Z1521 u22 22) u29 29),(R u60 Z2664 60),Z3925⟩,⟨Z803,(R (R Z1839 u44 44) u164 164),(R (R Z2881 u64 64) u184 184),(R Z4006 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
