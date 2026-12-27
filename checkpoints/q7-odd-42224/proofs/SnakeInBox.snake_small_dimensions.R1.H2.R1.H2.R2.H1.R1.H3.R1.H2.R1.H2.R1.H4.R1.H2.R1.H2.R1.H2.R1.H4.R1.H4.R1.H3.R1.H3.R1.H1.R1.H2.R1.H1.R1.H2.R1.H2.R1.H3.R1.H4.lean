import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2469963 : Store4 := (node (node (node (node (node (lf 155653) (lf 64875347238934) (lf 7584161895) (lf 125355600674856)) (node (lf 2214731785) (lf 125907571875973) (lf 508967238281003056) (lf 14362001475)) (node (lf 6375596055) (lf 53331750395977) (lf 3227913) (lf 6375596055)) (node (lf 22542605918217) (lf 2072801) (lf 3219847) (lf 22542605918217))) (node (node (lf 10000375941) (lf 69823216672815) (lf 128108608430249) (lf 15436447846)) (node (lf 1677893637) (lf 3837319128084159971396) (lf 7986798679) (lf 117661166649416)) (node (lf 4362346521) (lf 1613973) (lf 3195163) (lf 4362346521)) (node (lf 15772016811) (lf 140202833862815) (lf 1597575) (lf 15772016811))) (node (node (lf 22541666164741) (lf 35738289143856) (lf 68727060930637) (lf 16912449588)) (node (lf 1253401) (lf 12175328519692063703106) (lf 2089087) (lf 16912449615)) (node (lf 2617548835) (lf 6510288983) (lf 3178821) (lf 2617548835)) (node (lf 11745452199) (lf 6778806307) (lf 16912449543) (lf 11745452199))) (node (node (lf 1207006482650996740) (lf 1597507) (lf 69826572574823) (lf 13087801408)) (node (lf 7969822190145161560200) (lf 1712333) (lf 141304224555201) (lf 138553766936676)) (node (lf 125905692565637) (lf 15101272217) (lf 3342673) (lf 125905692565637)) (node (lf 97318524526761) (lf 61029808365639) (lf 125354526933016) (lf 97318524526761)))) (node (node (node (lf 1597573) (lf 12416516248) (lf 7047274537) (lf 139649252048936)) (node (lf 5436088337) (lf 1630279) (lf 974947) (lf 15301640259)) (node (lf 14966595743) (lf 62128917192777) (lf 3195149) (lf 14966595743)) (node (lf 468396903785332744) (lf 1826911) (lf 11274616839) (lf 468396903785332744))) (node (node (lf 13221666949) (lf 11732696719070564040734) (lf 128108407095464) (lf 442420)) (node (lf 10268876933) (lf 3837319128084159971336) (lf 8389615723) (lf 138551887888456)) (node (lf 6510092321) (lf 52232641372183) (lf 3195173) (lf 6510092321)) (node (lf 8707655931444491223180) (lf 1843297) (lf 1695751) (lf 8707655931444491223180))) (node (node (lf 40133852274697) (lf 106115691389105) (lf 139104127639781) (lf 1597494)) (node (lf 396334361072549908) (lf 1794255) (lf 572024230805094462) (lf 125358687682646)) (node (lf 29139809902627) (lf 5973401625) (lf 3211591) (lf 29139809902627)) (node (lf 8781505959783715651750) (lf 59930162274341) (lf 92369177608216) (lf 8781505959783715651750))) (node (node (lf 647215) (lf 811075) (lf 69826438291503) (lf 117660629778496)) (node (lf 4093861909) (lf 1679501) (lf 141304157438144) (lf 139653412798566)) (node (lf 30239724216359) (lf 1794139) (lf 3318163) (lf 30239724216359)) (node (lf 97318390276241) (lf 4353900032388126785574) (lf 139648178307096) (lf 97318390276241)))) (node (node (node (lf 1409359877) (lf 8389140541) (lf 7047258185) (lf 1409091)) (node (lf 11879587985) (lf 98531217821735768159698950) (lf 67078128943186) (lf 917571)) (node (lf 14966579351) (lf 101553310987325458780586000) (lf 3244303) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 53332690001951) (lf 425991) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 140200686117039) (lf 16040943787) (lf 13422362676)) (node (lf 30238650343447) (lf 8560262138234951729288) (lf 13946306041455445885018) (lf 15033172047)) (node (lf 53330676293649) (lf 4353854988144777674774) (lf 3227943) (lf 53330676293649)) (node (lf 1433647) (lf 436900846807679008) (lf 15033171975) (lf 1433647))) (node (node (lf 79791760533807327459983364) (lf 141300197695649) (lf 139104127590573) (lf 14362001462)) (node (lf 88520954929301) (lf 1925339) (lf 140754603065566) (lf 139652339056726)) (node (lf 55528894308389) (lf 5973286937) (lf 3195211) (lf 55528894308389)) (node (lf 62126769446959) (lf 486445941139210276) (lf 105563317338136) (lf 62126769446959))) (node (node (lf 1695889) (lf 55530505183301) (lf 140203773452463) (lf 12885819456)) (node (lf 32987496529932) (lf 647239) (lf 3227907) (lf 32987496529932)) (node (lf 56628540203047) (lf 549490837693284378) (lf 3342701) (lf 56628540203047)) (node (lf 33538661720085) (lf 1071984270166769830) (lf 105564391079976) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 35738356211743) (lf 62129453998121) (lf 1695916)) (node (lf 1220629) (lf 8486466157489704943750) (lf 974903) (lf 17046683715)) (node (lf 6509830175) (lf 1008921229322190992) (lf 3211543) (lf 6509830175)) (node (lf 8560118009301034107016) (lf 105784551419033653416149022) (lf 12885426183) (lf 8560118009301034107016))) (node (node (lf 1237127) (lf 35738356260913) (lf 68727060930667) (lf 15033172020)) (node (lf 84023517438318590189256710) (lf 745551) (lf 8389607484) (lf 15435874383)) (node (lf 123708011454617) (lf 118761685827734) (lf 3326257) (lf 123708011454617)) (node (lf 4228243499) (lf 17248821457) (lf 15435874311) (lf 4228243499))) (node (node (lf 110512261111941) (lf 1153027620231119008) (lf 1957999) (lf 917558)) (node (lf 7969714099905612644488) (lf 7315529805) (lf 140203706269886) (lf 138553498501216)) (node (lf 10773348927598900822020) (lf 123709622509769) (lf 3342667) (lf 10773348927598900822020)) (node (lf 62126769446929) (lf 127558718357668) (lf 10201194520) (lf 62126769446929))) (node (node (lf 1695919) (lf 13758963909) (lf 62129856946257) (lf 13423370312)) (node (lf 6375612447) (lf 1695943) (lf 3326211) (lf 6375612447)) (node (lf 95668787273862) (lf 1843419) (lf 3342703) (lf 95668787273862)) (node (lf 32988905898004) (lf 62129454243941) (lf 11274936360) (lf 32988905898004))))) (node (node (node (node (lf 548899) (lf 64874877337622) (lf 62129454243913) (lf 126455112319016)) (node (lf 3288473609) (lf 15369609413) (lf 508967238012370992) (lf 14362894422)) (node (lf 6375858207) (lf 62127843418185) (lf 3293449) (lf 6375858207)) (node (lf 26940786663433) (lf 16980385997) (lf 3309947) (lf 26940786663433))) (node (node (lf 11074117765) (lf 69823216672799) (lf 128108474212521) (lf 1409136)) (node (lf 3556974613) (lf 3246987285079943315464) (lf 7986798647) (lf 125357748158536)) (node (lf 6509830169) (lf 14497120404) (lf 3244315) (lf 6509830169)) (node (lf 128654538801323) (lf 140202699612375) (lf 13422362631) (lf 128654538801323))) (node (node (lf 40133852209157) (lf 35738289143840) (lf 68726792429645) (lf 17046683700)) (node (lf 18143619768341) (lf 1695949) (lf 69827243663423) (lf 16913129596)) (node (lf 6644080675) (lf 53332287348761) (lf 3195205) (lf 6644080675)) (node (lf 16040452267) (lf 7181492323) (lf 16912539772) (lf 16040452267))) (node (node (lf 112159850864772) (lf 565315) (lf 62129856897071) (lf 109964048269376)) (node (lf 1270064574955216914) (lf 1679557) (lf 141304291885280) (lf 139653278580836)) (node (lf 125355601207428) (lf 14564270233) (lf 3211615) (lf 125355601207428)) (node (lf 106114751783085) (lf 61029808136231) (lf 126454038577176) (lf 106114751783085)))) (node (node (node (lf 13020217476) (lf 12752076954) (lf 57731273269289) (lf 1409076)) (node (lf 5436219409) (lf 56630687899719) (lf 1007715) (lf 15302418532)) (node (lf 10671579287) (lf 53331750363153) (lf 3326221) (lf 10671579287)) (node (lf 468400752277372936) (lf 53332690034775) (lf 11275395112) (lf 468400752277372936))) (node (node (lf 13221798021) (lf 12953575599) (lf 1925227) (lf 12885426228)) (node (lf 10201768068) (lf 3837319128084159954952) (lf 8389615707) (lf 139651399532616)) (node (lf 35736342700049) (lf 4353854988144777773126) (lf 3227941) (lf 35736342700049)) (node (lf 1062946280693907596) (lf 53332622901328) (lf 1105999) (lf 1062946280693907596))) (node (node (lf 40134926016521) (lf 141300197744801) (lf 130307900350637) (lf 13422362678)) (node (lf 396330512580509704) (lf 1925327) (lf 572024230804963390) (lf 126458199326806)) (node (lf 55528088969251) (lf 6510288969) (lf 3227975) (lf 55528088969251)) (node (lf 1450033) (lf 486445941139456068) (lf 11543969816) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 1614019) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 4093911061) (lf 15906480269) (lf 3162371) (lf 16912449648)) (node (lf 56628003282983) (lf 6376087635) (lf 3195245) (lf 56628003282983)) (node (lf 106114751766673) (lf 4353927054535982366758) (lf 11544100904) (lf 106114751766673)))) (node (node (node (lf 2483101701) (lf 8389107765) (lf 7047258153) (lf 1597612)) (node (lf 14027202705) (lf 127008023060679) (lf 1040503) (lf 1597552)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 3260687) (lf 1318945)) (node (lf 8560118009301034123428) (lf 69825498701855) (lf 1105972) (lf 8560118009301034123428))) (node (node (lf 319495) (lf 140200686117023) (lf 130857723322538) (lf 647220)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 2072701) (lf 15034081376)) (node (lf 106113677910169) (lf 122060287959238) (lf 3309863) (lf 106113677910169)) (node (lf 3288719399) (lf 53332220182560) (lf 15033491552) (lf 3288719399))) (node (node (lf 79791760605864921497911300) (lf 141300197630113) (lf 130307497500845) (lf 15033172022)) (node (lf 119307817394327) (lf 1053962173398220994) (lf 140754603065534) (lf 125359358771296)) (node (lf 55528088969221) (lf 15101272279) (lf 3244363) (lf 55528088969221)) (node (lf 35737416572945) (lf 130307766132933) (lf 10201096216) (lf 35737416572945))) (node (node (lf 1302663) (lf 55530236715013) (lf 1076488969238724782) (lf 138551351017536)) (node (lf 1302559) (lf 778319) (lf 3252619) (lf 1302559)) (node (lf 88858040197222780681601030) (lf 1827035) (lf 3211631) (lf 88858040197222780681601030)) (node (lf 4026966052) (lf 127558852591782) (lf 11274838056) (lf 4026966052)))) (node (node (node (lf 4630683653) (lf 69823350956087) (lf 7047028777) (lf 14362706006)) (node (lf 1677893651) (lf 1646665) (lf 8523800679) (lf 17047249022)) (node (lf 53328528793625) (lf 6107619411) (lf 3227927) (lf 53328528793625)) (node (lf 163834346455083) (lf 105785658223678075989245982) (lf 12886007872) (lf 163834346455083))) (node (node (lf 1368199) (lf 35738356260897) (lf 68726792478821) (lf 15301640244)) (node (lf 118208171548823) (lf 876623) (lf 8389492796) (lf 15436734566)) (node (lf 123708011454609) (lf 122060220711062) (lf 3244351) (lf 123708011454609)) (node (lf 4228243495) (lf 9445746397715736690848) (lf 15436144742) (lf 4228243495))) (node (node (lf 92919001391241) (lf 1153027620231053472) (lf 62129856929895) (lf 16912449590)) (node (lf 7969822190145161576596) (lf 5436448781) (lf 141304359002337) (lf 139653010145376)) (node (lf 95119098552453) (lf 123709622509721) (lf 3178833) (lf 95119098552453)) (node (lf 11215908654132681310224) (lf 129757741613220) (lf 13892780056) (lf 11215908654132681310224))) (node (node (lf 927837191354318982) (lf 125907840344261) (lf 62129856946225) (lf 647235)) (node (lf 2080595991) (lf 1827023) (lf 3350935) (lf 2080595991)) (node (lf 126455515504774) (lf 16980386011) (lf 3252619) (lf 126455515504774)) (node (lf 34638307581975) (lf 7047274597) (lf 13892911144) (lf 34638307581975))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115288604825) (lf 62129454243881) (lf 11275206696)) (node (lf 5435957257) (lf 15369543813) (lf 508966138500743216) (lf 15033172035)) (node (lf 3468267126628559306774) (lf 62128917192781) (lf 3326217) (lf 3468267126628559306774)) (node (lf 26940786647049) (lf 2072781) (lf 10200743943) (lf 26940786647049))) (node (node (lf 13221601413) (lf 11732417495893667069982) (lf 128108541542600) (lf 16912842876)) (node (lf 29138736029701) (lf 3837283095438648967176) (lf 7986667575) (lf 126457259802696)) (node (lf 4362346513) (lf 1761367) (lf 3277083) (lf 4362346513)) (node (lf 792728653582860428) (lf 140202699579551) (lf 13422878792) (lf 792728653582860428))) (node (node (lf 40134925950981) (lf 35738289045536) (lf 13429734148749317144652) (lf 12885426230)) (node (lf 13745439023113) (lf 1794253) (lf 69826438225983) (lf 17046683727)) (node (lf 441375855776923683) (lf 5973401673) (lf 3227973) (lf 441375855776923683)) (node (lf 16040452263) (lf 6913024035) (lf 17046683655) (lf 16040452263))) (node (node (lf 647185) (lf 581699) (lf 69826572574767) (lf 12885549120)) (node (lf 14631026843) (lf 13758931085) (lf 141304291885248) (lf 15435956326)) (node (lf 1368103) (lf 123709622395033) (lf 3244383) (lf 1368103)) (node (lf 106114751783081) (lf 4353927054535982596166) (lf 10201464856) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 4362575925) (lf 7584161893) (lf 1409078)) (node (lf 9731940489) (lf 98530627489893313900199942) (lf 1007699) (lf 15435874371)) (node (lf 14966579355) (lf 62127843385361) (lf 3162383) (lf 14966579355)) (node (lf 468400752277356552) (lf 69825498701915) (lf 1409031) (lf 468400752277356552))) (node (node (lf 1105927) (lf 12953575583) (lf 7449976939) (lf 548916)) (node (lf 1237015) (lf 7969930299079227113608) (lf 8523833451) (lf 14362001487)) (node (lf 53328528744465) (lf 4353854988144777773078) (lf 3309861) (lf 53328528744465)) (node (lf 1062944631225090188) (lf 53332622901280) (lf 1695879) (lf 1062944631225090188))) (node (node (lf 40134926082057) (lf 106115288670369) (lf 139104127639725) (lf 647222)) (node (lf 396334361072549896) (lf 1794243) (lf 572024230268092478) (lf 14362214486)) (node (lf 55528894275619) (lf 53332287234073) (lf 3342663) (lf 55528894275619)) (node (lf 35737416622121) (lf 486445941139456036) (lf 10200973336) (lf 35737416622121))) (node (node (lf 1187975) (lf 1630403) (lf 140203773485287) (lf 125357211287616)) (node (lf 17593931038732) (lf 1695823) (lf 3187075) (lf 17046683760)) (node (lf 56628540153895) (lf 8255168603) (lf 3244397) (lf 56628540153895)) (node (lf 106114751733905) (lf 130857454854342) (lf 11274715176) (lf 106114751733905)))) (node (node (node (lf 4630585349) (lf 1564735) (lf 7584161865) (lf 13423181896)) (node (lf 1543675923) (lf 7896134315035445444742) (lf 974951) (lf 16912449603)) (node (lf 2214846489) (lf 123709085524113) (lf 3293455) (lf 2214846489)) (node (lf 8560081976655523119240) (lf 69825364451415) (lf 442375) (lf 8560081976655523119240))) (node (node (lf 581639) (lf 17114325151) (lf 1941613) (lf 1695796)) (node (lf 47832446984211) (lf 8560262142083443753096) (lf 8389607532) (lf 15301640271)) (node (lf 123708011454623) (lf 999917878962077846) (lf 3195179) (lf 123708011454623)) (node (lf 4228259887) (lf 15101321377) (lf 15301640199) (lf 4228259887))) (node (node (lf 92919001325701) (lf 869299194036617376) (lf 139104127393965) (lf 15301640246)) (node (lf 88520954912905) (lf 1679437) (lf 140754602934462) (lf 126458870415456)) (node (lf 55528894275589) (lf 14564384969) (lf 3260747) (lf 55528894275589)) (node (lf 62126769446953) (lf 129757943210180) (lf 13087473688) (lf 62126769446953))) (node (node (lf 1433759) (lf 11953832472922519257092) (lf 1144045712696787118) (lf 139650862661696)) (node (lf 2214846487) (lf 909391) (lf 3260675) (lf 2214846487)) (node (lf 88859811084653856798556166) (lf 1794203) (lf 3285391) (lf 88859811084653856798556166)) (node (lf 4026966036) (lf 130857387475110) (lf 13087604776) (lf 4026966036)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 128108608659657) (lf 15033794656)) (node (lf 29138736029715) (lf 40136939708425) (lf 8523800663) (lf 13422420040)) (node (lf 53330676293663) (lf 5839151123) (lf 3277079) (lf 53330676293663)) (node (lf 11745468587) (lf 123710025195735) (lf 1597447) (lf 11745468587))) (node (node (lf 1630343) (lf 35738356162593) (lf 68727060930661) (lf 15435874356)) (node (lf 86871620378758) (lf 745539) (lf 17249050861) (lf 917583)) (node (lf 1008894837821472912) (lf 1777753) (lf 3277119) (lf 1008894837821472912)) (node (lf 7449468967) (lf 6913040483) (lf 917511) (lf 7449468967))) (node (node (lf 110512261243017) (lf 9445602264933327044768) (lf 69826572574827) (lf 17046683702)) (node (lf 7969822186296669536392) (lf 7315497029) (lf 141304359002305) (lf 126459138850916)) (node (lf 125905692598437) (lf 119311441666201) (lf 3211601) (lf 125905692598437)) (node (lf 11216124826914795094032) (lf 1062977070777794724) (lf 117657945423896) (lf 11216124826914795094032))) (node (node (lf 1187857) (lf 15369576645) (lf 62129722499121) (lf 1695811)) (node (lf 4228112411) (lf 1958095) (lf 3178761) (lf 4228112411)) (node (lf 1384489) (lf 2072795) (lf 3187075) (lf 1384489)) (node (lf 34088551759894) (lf 57731273498697) (lf 117659019165736) (lf 34088551759894))))) (node (node (node (node (lf 1106053) (lf 12886417576) (lf 7047274569) (lf 138549740404776)) (node (lf 3288604689) (lf 8412634141899923931268) (lf 1007735) (lf 15033983072)) (node (lf 10805829783) (lf 53331750395921) (lf 3178765) (lf 10805829783)) (node (lf 468400752277372964) (lf 138553499271372) (lf 10201653272) (lf 468400752277372964))) (node (node (lf 11074183301) (lf 11732696719620923834398) (lf 128108541313192) (lf 17047060606)) (node (lf 3556941829) (lf 3837319124235667931144) (lf 8523849851) (lf 13422690376)) (node (lf 6509830161) (lf 47834326425623) (lf 3178789) (lf 6509830161)) (node (lf 1062946280693907620) (lf 9371954918371161129118) (lf 647175) (lf 1062946280693907620))) (node (node (lf 22541666230281) (lf 35738154827808) (lf 13429788191944845590604) (lf 548918)) (node (lf 144128933447761928) (lf 1925325) (lf 572024230805094494) (lf 17047347326)) (node (lf 1351717) (lf 48934106505241) (lf 3342661) (lf 1351717)) (node (lf 16040583343) (lf 1876069) (lf 17046757502) (lf 16040583343))) (node (node (lf 647199) (lf 680003) (lf 69826438324327) (lf 13893107776)) (node (lf 4093911067) (lf 1941709) (lf 141304291655872) (lf 138553901154406)) (node (lf 30239321546787) (lf 1008925627905540248) (lf 3277151) (lf 30239321546787)) (node (lf 106114751766697) (lf 4353927054535982596134) (lf 138548666662936) (lf 106114751766697)))) (node (node (node (lf 872488965) (lf 68723839311925) (lf 62129454227497) (lf 12886310976)) (node (lf 14026940557) (lf 98531217785703672605851654) (lf 811091) (lf 15436636262)) (node (lf 12819095703) (lf 62128917192721) (lf 3211535) (lf 12819095703)) (node (lf 128104447385737) (lf 69825498701911) (lf 1409159) (lf 128104447385737))) (node (node (lf 73735) (lf 17114341567) (lf 16040960235) (lf 1597492)) (node (lf 30238247673875) (lf 8560226109437932765320) (lf 8523833435) (lf 14362992726)) (node (lf 53330676293657) (lf 4353827965996922093590) (lf 3211559) (lf 53330676293657)) (node (lf 1062946280693858444) (lf 53332622835744) (lf 14362402902) (lf 1062946280693858444))) (node (node (lf 79790579942186610048679940) (lf 141300197695665) (lf 139104127590605) (lf 1695798)) (node (lf 396334361072533512) (lf 1925315) (lf 572022031244836926) (lf 138552827412566)) (node (lf 29139809902597) (lf 6510288921) (lf 3162443) (lf 29139809902597)) (node (lf 62125695688745) (lf 468429893160960036) (lf 10200989720) (lf 62125695688745))) (node (node (lf 1302673) (lf 1613893) (lf 131407411994799) (lf 126456722931776)) (node (lf 32987496529940) (lf 663631) (lf 3195139) (lf 139654889193596)) (node (lf 56628540137507) (lf 6376087579) (lf 3309933) (lf 56628540137507)) (node (lf 797232803100295312) (lf 130857454854310) (lf 11274731560) (lf 797232803100295312)))) (node (node (node (lf 1409392645) (lf 35738356211759) (lf 7584161833) (lf 1409103)) (node (lf 1812127763) (lf 8486430125394151096454) (lf 974935) (lf 16913031292)) (node (lf 4362346527) (lf 941365585509941392) (lf 3326223) (lf 4362346527)) (node (lf 8560118009301034123400) (lf 69825364451359) (lf 1105974) (lf 8560118009301034123400))) (node (node (lf 1122439) (lf 1581121) (lf 62129722712165) (lf 14362001460)) (node (lf 47832447049751) (lf 647245) (lf 68727664902204) (lf 15302516836)) (node (lf 106113677861009) (lf 122060287959190) (lf 3178801) (lf 106113677861009)) (node (lf 7449485359) (lf 141302345490593) (lf 15301927012) (lf 7449485359))) (node (node (lf 110511187370117) (lf 1153027620231119024) (lf 1135037413930598604) (lf 15435874358)) (node (lf 6789122479188201341064) (lf 5436448837) (lf 1153061708313116862) (lf 15033303136)) (node (lf 10773348921001831055364) (lf 14564384921) (lf 3293515) (lf 10773348921001831055364)) (node (lf 62125695639569) (lf 129757943210148) (lf 109961363914776) (lf 62125695639569))) (node (node (lf 1695903) (lf 11953940561512599404548) (lf 1144045712428351662) (lf 13422362691)) (node (lf 4228128799) (lf 1712335) (lf 3285391) (lf 4228128799)) (node (lf 127005338443943) (lf 14967070875) (lf 3309935) (lf 127005338443943)) (node (lf 3557064724) (lf 1908841) (lf 109962437656616) (lf 3557064724)))) (node (node (node (lf 13221568645) (lf 69823350956063) (lf 128108608659625) (lf 15302230116)) (node (lf 3556941843) (lf 44535120453641) (lf 8523800631) (lf 13893173320)) (node (lf 2214797329) (lf 1777861) (lf 3326231) (lf 2214797329)) (node (lf 15772000427) (lf 140202833862871) (lf 1105987) (lf 15772000427))) (node (node (lf 1122313) (lf 35738221944865) (lf 62129722662989) (lf 917556)) (node (lf 117658348609670) (lf 876611) (lf 17181941996) (lf 1695856)) (node (lf 1008911880453079184) (lf 53332287348809) (lf 3350935) (lf 1008911880453079184)) (node (lf 7449600047) (lf 7181475939) (lf 1106032) (lf 7449600047))) (node (node (lf 1155085) (lf 1153027619828400288) (lf 62129856929839) (lf 12885450816)) (node (lf 7969822190145161576584) (lf 14027432133) (lf 141304358772929) (lf 15301738596)) (node (lf 125905424130181) (lf 15101272265) (lf 3244369) (lf 125905424130181)) (node (lf 11216124835161333678096) (lf 1892455) (lf 123155503644696) (lf 11216124835161333678096))) (node (node (lf 1140957193) (lf 13490495621) (lf 508967238281003088) (lf 1597519)) (node (lf 4228112407) (lf 1712209) (lf 3211529) (lf 4228112407)) (node (lf 26940786663461) (lf 1843405) (lf 3195259) (lf 26940786663461)) (node (lf 64875347238950) (lf 57731273498665) (lf 123156577386536) (lf 64875347238950))))))
set_option maxRecDepth 524288 in
private def p2469963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242ce47f1801216823f7c3050e411fb61c487eb85120cd23b3c04d069a1d9a3dec1690f790c5e2b383168f7b059c3b4474585e2145c148471388da0fb234dc12901dd042e08580be8d2f1b4c0a686938d0a1ac42d884f28d1f074421c87208d1711b4219468783ce081412a467f8cfe1aca341c5d50692160a33fc3410d5d19e633c87130bad19e61a283510bb919861a7834b0bad1926300843d0c0918be3d084f10a4e154c22181568c270d2c3b7400b8b7e002a2d9c5b30c9117d62e1862e8bab161c2ea45ad8b2e184a2d0c59b0be916762c9859c8b0716bc2c145818b7616022bfc5b70afd15f62e3857c8af7162c2bd45758b1e15d22b5c5a50ad50b4e2d682d28ad316ac2b4453f805a14fa136c03d04d909862cf826082f700ec0bd429985f20a6214ac2f905290a5e17c829685230bc4148428f85e20a3a146c2f105190a461328290851f0994147428d84ca0a32169c5a105a5002600482d280171a4c00546498d0e002a317c697001517562ea800a8c27192400545f58cc2002a2cec62f0015160e341800a8b031a3c005457f8d16002a2bec69b001515ee2fa800a8aeb184c005456b8cf2002a2b4c67f001514fe2ce800a859b0b34005426d84da002a130c261001509ae135800a89f314fc27c45398a7e14e228fc53f0a3d142e29f850a8a0b14fc28242c18ad20b02035c56900d5140e2b48502800b15d400245318af614c2295c57b0a55146e2bd851a8a9715ec2a545118b0214422abc5810e8913be2c084ee8a8716042b545158b02150a284c5810a1114362be850c8963160c25845118afe12c2160c557058101ae28a806a8a1b143403544f58a2201aa002c4f5000913e627c8004845b08bc116478b83aa1ef23b4c0310f151bde25286f68aa30bd42a846f989461be23a7c44d0ed111ae1fd874e82e700cc0b94175806605d2189c2ef06250e6e17a846a87330bcc1cd431785e60e6213bc26304ed09d6131827480a700bc0294051805e0142027c02f009d0a4601a8290851f00d4147428d806a0a32188c2ef062102e601880b885ef0bdc18b431985ee0c6205fc039017d02f601c80bc82f707040bd447385fa11ca0bcc03b02f10e9e17d83a6850f09ac143447585fa11d223bc2fd08ed0a661368298852b09b414a429784da0a5a3f4c4610fcf0ef41f347e586761aba3f1c48709711e3614983ec8a7b0a4c3c645138a2601aa112c53d04491f860598202839305dc0e444ef89de00123efc46109911f760b681888fb709a424847d98826105c36f4573810a0632275c00502ae13ac2be85268aa30b0423585510b0215ca3ebc37309a91f5602e80e08fa7129c25a47d1828e069a3e7c42f09a51f3611784d68f970e241d547c988b211fa3d9c4df0f6508b626f822c8f8f0bec17b83ba8f8b05b423083ea8f87084c3d345298b0214a23e0c0ad007e03623dfc41d07a91ef60e781d70f77089c29ec53d00d5144e2ba85128f73051c0fb476d89261db23dbc1510c3d1ed624b84990ca11ece117825a8f63084c0fa47af82ba0f623d6c401082a1a923d5c37306651cc60f687308f530c2424243ef82ee11c41f747a7894e12e23d2c0ad07120cda3d1c31b07160caa3d0c57d09d600122a2c57b0a891e7e0d984808f3b084c25d479b8166032a3ccc05d032d14062bd85008f2f079c12b42e985d2018a3cac20f0ce915662ac82c08f27028c0fa479182a2103c0c6478f86160aa23c6c05d05611e2e05880af09e51e260a881f68f0f0c24155478581661e0e25282008f030a2c1f4477f83d6078c03d46ff83b61bfc035477d869a1dba3b5c34d0ed51dee05980c88a1f143c0354779877a0f923bbc09903e91dd60a88773814607da3b8c129048d1dbe18483b28edb126432e45538aa60b023b5c1230aab013406744f7858213dc2aa4769833e06b23b3c41906120aa23b2c41f03251d8e018803304051d861ff816d030d1d7e0b6840b03110dd61ba80e48ebb04dc0f6820504b908a603582290a7b144c2ba853c8eb710f425b475984fa10741ec475782be0a141ec475588da08bc269439d873a0cca3a9c21b0481153e054832289db13b42a782c08ea311841c784cc8e9f0ef41e6474d894e12da267c2a7010a0a82266c4cf090e133239cc1390e711d2e13e83d48e93118423f474789ba12fa3a2c551058108b61d084d4845708ac1164743871e132a3a0c36f075d1cfe118823300f51cf622883d68e770a4c19c473989c2097a39bc27d07b11cd61de83fb079d1cce005826b04da0ac2175c1a5034e0bac031422d845a01ea398c1e500f51cbe09c80d88e5b084425d45218b021482395c62303ce19c2394c451097d14d62c085348e4f0814315472589b619aa391c66d02721b4a086c10d01c91c8603582c10a1e16042a8471f85a20e1a38ec26f0645017e02f81ae8e3704a41d64719871e0eb238bc389098d1c560b683e68e270d243504711807e0332387c4a304051c3621a84ba8a2f153427dc06b09f6145a385c14703e51bf625186fc8e1305440f947078252090a279c00500d613bc2c0850e89e3001427984f08e0b02b41004703800a0b04278857b0aa51c06102825e8dff14342be8536859f0b3c00546fd82da07fa37dc4a501660d0c19746f982e2118c1f346f7816e086410046f5860a0eca379c38b07591bc61a0834f0bb9) (ReplayFast.packedGroup 6 0x804056833a92cf06cc0c44965917e0f324b1c4350fa51f1e09c87c692c305440c4495f812a080a4aec21509b11f3617d82fd0f99256e057820292b308bc26e84d68c33114430c41c7838e11da4abc7d90c09122624481fe92ab139c25f495389de15741884951841e19123a6c20f0e99253e17384be8f1f012c3c7471f858e1c7a4a6c37d070a202a4a5c1d7039e1ffa23cc4af071a131c23c83aa8ae7022c2b94949888612ea4a3c14f029213c24a2c4a302da080a4a1c40d09052506102805b01ad24fe02388e090f7099443d43f185f20bf41f848b3871e22ca466c1d91199077611c81dc88bf0bd422f48f3903e23ca46fc20d0ee12086207882090130bcc404489385a2224a3f7c2ef0fdd0e2e179838a918300cc46f47ff85e61ffa43dc2f310f51506131854090ef099c43b48618d8a2182420c1cf11811a6e108869a8eab13743aa4745806a1d12415c44d10811c9641587248fef18643fb4299807a0a6214bc03d052d24f636380090af924ee04c871c927309f41914937889a12fa423c0b30686211a201c30908060a8249ac309054124ce1398155079d2296201828b114a0cba498c451035d21ee1c7838d10f524be13e892d88460f52495c28507b50a5601e82949223100c230891092530c2c09883b28f030c2c1d843fd87fa0ef43c0492786160aaa00fc01f03210b8e19182e3050d249609183b29247056c0cc486790ce0cba490c4a70fbd0dbe1b780e2923f10f43e9491d89361fa248dc2fd05f6134248cc8910659243e097890e922f084c1068672922b083c489c1d504812446145849d071e0f9424584c6921f01341a680ce921b11443a341818302080a485c151013a07da484c4a9087612da483c38d075924160b2819092070c241d54901887a12ea47fc1f5029a055404f862e91fb084c3c94739840a079c39c48fb81d60eca47cc38d075515063d0854104e923de10981f291eb11c411884d2820f038408380dc91e706d41d983ad0116040c27a48f1836e06cc1f342a585560a941a2829091d705340aa88ea91df027c0fa48ed829a13c2475c1f5013e13ba474c0e301d9239e04180850909224e1b987d711261342472c01504ed234e46984b68103021404083b08d1f05b41f5453785160caa0eec2170432143429b84b9097612ac34781dc91c70764347c4410d1d238609680cc91bf05a40b384f283030604065486590ca033246ec21b093e07fa46dc4ab09712366089825491af09041238887042e04c439048d583a604c4123438b87220e2c39048d389160f2a468c8bf07950f460a883d0919f103c0a8818683f3051c0fc48c1880a2302465c439119523360e8868f0e42232e25484b691930c242018748918f048c1d648c581321e92461c4031183118c24143f987f2126c23087788fd30fe43f448bf891612d245ec309076122ee04c832291730ce41998111017922de1068242916b1f7c24583e4916709142668743023a119422e84af0fde0eaa458c28b07d522ae25688aa915f08740e88244902710dc40948ad88c21f7c26684ad0ffd22ae2578720915309c415048a7815a0cd2452c48f07c9228e25784c6914309fc2a747ef861e1fba44fc0a30ed5227609483ae91370a2c1f2489989f2151a44bc3090832120a44ac38f0755224e118847291231234438488f83da097a446c161059d222e1b1832291130dbc07880ef002e0182443c219023a090a002c20303fe001407f851d0171221627788838a920a32440c1c1034521fe0aa81f690fb127c10d820090f70a342a5855290f305441e7451787ce0f940b585168f4b03243d283ac8a2f145c14640a180820284067487786360c74381451584ea145427f487586c20e7c199487382da062a438c49d071e131a437c1c502f121b612c825f03d61cfa435c0f502020eb2434c1590311219e24783e890971e84425486583f6062a2b7c1cd043a0902222c445058215ba431c087019d21862e286990e4104ae095824690bf046c05880cc90bb050c248485b88ba132242cc04d0551215e22084b490ab0bbc17983aa90a703140c448518ec61652427c2ef05ea11fa41bc3c1106d213635a86890b6a1c820efc53703bd1ef60ff87bd0401212e2938158909301040a9818c908f048c06448458d8600242fa484384de0f6a420c455107f1afc004800a904b2094311483d825e091a41dc4990c5120e611182210a1d20de0a583cc906b03fc0644833824e0eca418c1870026062a22fc4ef09e2143c22f8552905f01340c4482d806200bc066482b89ba138436d47258e4a19d2414c6ed09b61b5a413c2ef05ea120a412c4510dbd208e097881e9043073c0dd81bf030e0f24240481f85de0bcc1d8481d8d8a1374332481b8ce2206626e86ec902f190c26e862a81f303dc07c84ca902b0bd417984c68fb7099c3ed457b8bf615ea409c43f0aa515ee004857a8f9310d43e4481188c2126c26343bf886e0efc1e647bf88ba10dc240427b84f61efa3f8c6670fe1203e10e821f09e9156e18984ed0ab51fce31a87f2901b10bc239480b8c9e00242d6480986160c043ff480784de201614482a08e8712743a147df89361f7a401c4f50a960a3a0d4c08f03512006251816d07fe0ef41f447ff871a0e4c39047fd808e1fee09680ce8ff3033c06480470ed11fde00485748feb011c0eb818c8fe7)) (q (ReplayFast.packedGroup 6 0x196c17d8634890f1264322876d0f6a1edc2f782df083e083424387c70cb5121e1cf897f10910fbe280804e85bf126432c849907de195416f865b090e1f921f7c4990eda1e542e787b70bde133c2cb841f07de245411786870c19133e24c82df106d0e9615384cf009d0b7e24c876d0f6a1e542e787b70bde165c16f864509ba23d41028915074a08cc038825e874b1d741d284d485bf12643b687b50f6e17bc32c87950b9e0acc32582c90ca50ace1ae829300ba108429e871305660b7c40583a306651f8e1be838513091ede3db84990cb6084c3f140d78eee035a3dbc76d12d2137424c87b6930b00242ea497d8e8a0a824b4c4990c8a12644b48837922e20da4b4c9690eda126426d897d073e13444bfc46d06f60e0c405497d92d2083424b897d0e121b224bec76d09b6125c394861a92f705444bcc20d03e525b6089861292d3126432284990ca6246c32c495d89b61ca24acc91b0bc9153e142854e874b0e9403d4951850a24660b083da922b04dc099807a8e7b057439e48b381b6038405d805b00f5225610b81d104812206004857e8d17067c345486d83aa225a424c4db09a120de3f1865a9067083433a47ed815a1fb2412c4950932195a3f4c44907b51f3624a84970d951e5647e87948f8f121c0f9864f096d1e5624c87950eda196c26e87b7897e1834226894c8f2b1d443bfc4990c891d6e33187538246184a3a8c20d0f251cfe30986a48e730e143614731870a1bee1be893c8d8f00242c146c3801216ca35fc31307550a0e142828305a609aa35dc0a30ed61a9a35bc0090b01199e09186668d67048c3d246af828e1dca34fc20f03e919fe10787088cfb1ddc191466781460322066c0ff0199193e0a3840e8c6b121c3ad45fb870a1fc22edc7b70bd516a637d8398881f10d41eb43f183aa091a038c0710e610cee038886c801301c4004433580e21dfa17ec0710e7d08ae038822a80f701c403d42fb92a2196a17cc7950ddd0bb613782aa8597103c1e641dd904a1baa0d1c6c908a2186a038c8370c6a01c433381dd0d860bec17e81a3042a0e0416584bd09ae1b1c10d864e8597077436182fb05fa12fc26c84e680bf017c07842c98252184a161c28b0805068e038866703ba1b0c106824302520cd2095c1d90255034e0428482817b04c40ec824680e3077436182fb05fa01c44ac86c680f30c3c419407180e201e4357821512d2193a03cc6b7064a1afc03882150cfa16a4359867f0e860e3c24684ad095e133419684650c9e02dc03bc7ef075501c617c807905960bec17e864f00e2212436380bd00ee22cc10583f50676068c35d86af0d7e11840ee86c30bf619f42d486870e72044c35989790ea20e3c4388907044608841d884ad0fdd01de164807701ca17ec17c807900ee0b2c17d820b017e0ccc0d180d30d0d02f603b80bd10921b1c0ee86c300e217ec16186bb0fd20fc4210867907021a7c35786bf0d660c2444a42c390921b1c17685db0d7e118416186af06921adc359838f12311ade0ee87c685db176c32780b305861aba038c75305da193c0b281ff12da01c2176c2c900ee039410540718d5e077436182fd05f62564363864f0442088c35f82370bf601c433e85a905da0b2c0bd8881122a1a1c39c86b702261acc33f840d071e241c1d8830f0fde1bfc3df475382ca193c2ed82c30fc21aba161c2f900ee0bec05e833a83bb077425982c905860e1a0eec7530d8e077433384df0ea61b1c0ee87cd0ccd24562fd82f905fa107c1f647e584261d6a3a9c7a7042618d20eec21103b917ee03885fa83bb18d435f864f0ea607440ec80710cfa16a4176883703e607d40ee80190cfa16a41768243040207fc04a80f509e7050427947538482091c10b8219024a1afc465867d0b520bb427d88db12161562038c6bf00e2193c3f2866703aa18d410789150ea6257436347e580e21afc3278499082e05f417c82fb12fe212435d86c702da11842538203098e0fac05683290fc9242e22084ba91670b2403b80e490930bec17e822f09b120de24c864e80e301c431a47e985f20bec19d47c787021b0a19ac3810d6501c645986670d8601c427089790d8622cc333807109c21acc32786bf082e0bf417d89590d8e12640be867d0b520be43e386bb02da1bf42308203042a088c11083e7015a122c1e1881110e20e3435787ef066a0ecc2418113039609541ab82088f8f0bf40be82f900f225f230cc16d0fd107be07583ac80e3193c35f84171166199c36182fd05f62564363849902fa19f4176807900e218642ed820912f608541118257039607bc39486b71216233c4248791008e230230cc7c70d8612fc21a89850c32029c04f86b30d7e105c2d4870907a220dc075861312da150433f86f4930b1b0c3c486198c321ada3e3c8b30cce0d843e348b39166193a48dc1d511bd22ce31a86c311661acc4c286c709b6246a4c2c6bf03aa08343a948b38d7e12640ea867d0b520bb41d489850d8e086c4b486af0cfe22ca4c2c95d09320be417e86fd03fe1aec0b283f4930712344084981878205124bfc2f900f20bf44bec17907e925ee4b487850d5d25e617c82fb067a0ccc33f495d85f60bf44ae497782d6062a4bac21b0e0f0834383497380a2140427a497186c61c724b7c08b07650c9e19383e892db0be417d896b86ae0cca4b4c2f905f6) (ReplayFast.packedGroup 6 0x12ac25a48f5844223d24ebc37d0d6d045605881150191275636a84e1070612fc1bd844d0d6d274e19a8620825f04bc2bc49d18cde07640e886b90d1a16e410683570cae221c45b86dd0a9e16024e7c2130dcd0a161428580939b0e0436a48ff842a26721d1c4bb097212a446d88fe873b0acc199839d074608724e5c1cf03ae144a4e4c25f04ae04dc11540b9840607fc07f80b8919b22544858125043220f2092c8cb11b6242c39088cd024909ae13f826a938f166c2c9820f0b85212621182b10eae09b20fcc27d03f20f6a419c8330c1d127624e8848938b118c0b583ea9387012c4e0c1d70315238602488e0937f028c4234833889a20ca4aac40b12a926f610a87389377075c0e787208d7f12a435f487d8b9a173c10d84930bb2174c2c2820d10f926e63d385e6936f086c43e49a788b6269a41ec8db0482090c08b88cc903f11ec3b045a9865a0cac05b84ce8acf131c26681b5115504be097834f04221e9c41e81b5105a236c25d84b9118e0ecc40f82d9091a12a4081808b0e42144c11482650ace16a2412c03910490ede26c83b709a50406080899c892f125c145840707d106360a8818c819b03dc06649b58d521d64373482b897e0df441549b388960f5a4c0c15d0fd1100e13282630cee100c34648ed82aa23b241ac82b0c450b2e24582ca87cf10041f34473861e0eca0e1c431038611ca1bbc0f7106904361bb810c8337066c4c04815902a129c36049ad842226b24d8c2110bcd26be31e82930c6d26b610686409357001c2ea49a983fe08040b8816f0ed10d0e1a187188aa304842a8436986d20a0a4d3c3c307c91cde2118736934b074c092402b805609aa1b5c04506d5268e054800a85c7017402a82e2934303d410048f582d207fa07dc0fb0401229e20f873c89e707c42794781841a1e02452c4a3114d0ffe25183fe8a7b108429e40ef836a03ba2b0c8550ac10a1e1068286860f0bd418342fb893623d2163c2c705f5121e24d84868fcf128445243ff87fe1f9a29ec35d0a79186624d8618933f0acc10144cf806a133a450c36311410ff625083fc8f5f107c3d74941826e25024cec2b304011ce615981fe85cb0e0439c41dd878e0772012c2e5004907060e081789337016c0c8402f805e00cc2c481d51333105c0c549978902120c16c8310927b0764092c125048d21f643e824303ea24f40f94989883e0f5a4bac45308961fca3c0c241048607640e8878092df113c3fb4955809a062a49ec0f509e523ae02d80e08993129c26448d784ca09a41f248b5809a106c0c646bf887612d2151c2a30556101c148456189f61ffc2b086be90bb06ec1f3483388aa1fc23dbc5050ac10be601f819484f311340cf81a6843b0874321821d0cea197413c86ef05f220cc37186db0d8a1a642e287b7067a0d2c35588a10af91ede0fa888703e612e425d890909e612ac22187b690671b6c419833d0a9e15f2419c6c50d3217140fa888703e612e425584f3042e04a447780ef048d13ce00c8201012a13ca3dbc55711ae085c11e896f0a1d09e610e82790c850dae02588c084f3087432e86750db61edc41988b511d61b1434c85c506d60d2c35588a103e607d40a3809906fa0c8c13c893d05f6189a1b5c217043204a40fa88ef048e029c0f983ad01de23cc1b5836d10ba13c2475c21d0cea197441988b5042e086436d81290d8a171419e835711de091c36886f301dd22d638386da89e7090412181ff010e06cc27947b7843a19d436d88330c12197436286990b8a04a43838219042e0a1e12386350f6d087610e82870c711e0608b88b6890f118445a4287843a19ac3298287043607cc10088dd0482090c0fa8095028206cc08b8087014e1a4a143c20d0cd5087610e862b050e1e0217dc44d033e1d3c0d381e900c50a1e4c4821d843a121c10e8975050d087610e860b06fa0e144aa87f2843b25d417d821d0696192c45085ac916f143c47581f2843b04a4106864d0b2a23bc45b8247043e087448380ef8766022c289850d0a4a141c07180ef01e2029c16dc2db00c10bee19e835705f51de61fd8778932b04c44b7824493270bd417984cc9323056c2d6498f8132245c0fa498d871e0cfc481498b86360dc24c4c37d070a1fc44aa860e930f1a5425387da8af304a42a8c21104850c1e3f7839b0aa215e418384fa91eb118447a48a782da10241f5870f0512229a3f3c16d0fcd260e0d981fe92ff20c4028473986fa1ce24aac44d12a90bee09487190ca107f6018803303f90a1e32d82fb0f4d0096012828690df0fcc43783ec92d300242b544c38922130c1f3491185c600ac19148f587ce122c408488f815216ca361c455089a0df4361484993060cb241bc0a90b410ac602e827d08460ac2412c03701b9203e30d86151222188a2fdc37d0bf5202e07f832c8c6b23bc31a480386820eb23e3c3ad022603623dbc1d309e90cbe18e8095065d1ed60a083e88f2b044c1d6446788ce20223c0c7c30ce5099e13282670d020e3c195456f841a15ba3b6c031006a0cc23aec1270f0115be2b788ef0c6a1c4c123824303a6203a389c117024a13d231ac94703e5133e1788802890f190417bc2110f4d0b7e2f6820f0c0d0ace41284990f2a1db43db82df0f6a173c2f7839f06b60acc32c8487040a137c09c83bb05c2223c17b44878932121c32a82df0702))) (q (q (ReplayFast.packedGroup 6 0xb1c13c892b03c207a434b80f300f513ce30e844d05c903be07784f28b0f05b415982030dfa03fc3b08961036a020c4b944718b1e161c099833483db07b4238859383da0b9c168883508e310d437587d30dd90b9e1c2837d107d07b6338847105cd001e00381ec8b1f001c4f1458b800e2772135c00704d500ae003802a8b0f001c4e44581800e245229ec007116501c600380708a47001c446433b800e0cea19ac00706690b3600382cc8957001c39942cf800e0b3a17ec00705f908ae003822a80f7001c03d447189ba1bac21a879d0c7d0b9e338822f0f9e0b9c3eb883e88df23f42f240f9872603e41d6436f86aa0cca10ec007046e0f7c2ea849309820874167846e812f025c1b743df846e0f7a237c3a905c90f7e2ce87510b41071e1ef81c683870f7c0e1415f9312057a236c3df1019100e1ef84028863229c0af442790de057a212c3df0f991086345815e883f1ebc0af441d8a7a057a1fac3df11250fce3c6815e84f709ec0af41c98392057a1f6c75902bd0ede3aa815e87471cec0af417782ee057a149c29302bd0d0e238815e85a711b40af429988de057a14bc41f02bd0936210815e82f710740af413f87be05ea07ac3f502bd01ce1f9815e80db0fb40af403b87be0a6201cc3df084900de1ef8296805b0f7c213400780da165c24c8593007600dc2cf85ab005a001c01c820d03ea26dc04c80a30afa161c1b080d90226090c10a807306f20edc1bf820b08620b4a036c593007601b4003859b027e03d410981f70b8615d40a3838300c61d3c1bd82d2840f096c12c81e7041104fe2c9803b03ea166c07ac099006e00e4051858706c21cba077c0f5048501ce0398374807b061c04181888077164c01e81f3028e00ec2e1813f0b1d00f601d85c301de08dc1038593007a0d0c1ab85af06c6169400385b30aea09340f788fb071e0c2440d882a8077164c109859303e6051c077803d06860d5c2d783630b4a001c01d84b9091615d41d18149028205342c584970b6e08140f387650b750e8e0f981f50032236c47784b90952167c2d5802d0e06242c2df40ef8686001c2d08593007a0d5c2d785b3040e165c37b85ab005a04a4383820d11be1bcc47780ee86870e8c4d583430b5e00f41aa85a5000e16cc3be85be88ef01343ee43a3800e16cc09189aa845b02141d9405f87c6080a01ec03d007208b402f83439356165c00385b3137e164a190c0a510fd0ac609683b284a302c408d80c880bf0ac42d780070b66164c02f85c7071e081c01b80390f86170c12680990f8d093600381f7028e15d409fc37d00da001c1c282e90e9e0b4a02fc593000e017c0fa820d0426166c2e18575070a0df426e824c80bf164c01b80390132209406c805f00e601b40038213027e170c2ba838504a20df4126c93705a5017e01b8039013203640898825040e164c15885af000e16cc039806d0b3e00b40f98147027e23bc3798205049a162c38486350b6e15d4291890d0b860eb425d839101c610d402f42b1807a00e419c4207807a001c01c833d06420cf401e80070072081c19c8682840f0d0c2e1833d0b2e126401e859f0b5600b4003859308ee16844e3820702fa26dc2be88750b5e0d141d185a5056216da103c3430b2611dc4e3833d040e1ddc41244778686170c19e8037007204e406c80990f610d0e1c0833d007a001c01c83218b660d04116c3390b5d063e109870882bf063c33783430dce08b4255847713b6057c36a8321031e19bc09c87b2845b1b9c23b818f0cde057c36a87a7045a1ba2255c18f0cde16ec4e941ed840a272412c81ed04550e8e1d181f2831f1b940c786e70d721a342dc88cd0cad0d0e310815f13a90c860c7863d139e1e4c2f1418f939a057e31e86e502be180c23b86b90d1a16e40c786e7050b12ec46584b9088212ac31a8552831f063c36e84770c7a188422881f3028e24ac2c0418f8c7a057c30184770e11057e0af86dd031e19bc09486e50c7a0d0c2f184770d721a342dc8781017a237c0da89d1116e1b2c1c88802831f0a14373837d070a1adc4fc862082bf1b9414286e706fa0e1435b8449125e1a9418483430bc61eb4309834b022604a4337820502be00fc155826f031e1fa20afc37d070a1adc19087e902be1602190c31f06420382142c62109661b941d4899b0cde275c14282e70e3e04a422b87370e7d0a164cd89d70cde1b9423b86b90d1a16e44fa828507ee108c35283090696184c25c8929023a12ec46584ab0882238c3908483037e0902142c28507b927d6372847712021b724ebc63d08ee1c2a4cdc63d08ee0d0c2f189d70e16079c10285bb034e067448a868702f6266c11549d78e1a11de31e89cf070a27d431089d7089a067c4fb81c78866071c23b820b00ea0dd24fcc19f089a079c13c81ab004616024fbc4dd045e1f3c3a349f3845e1f3a1a1c9f7068607d431e434393e627d44fc834f09ba1ba44fb86e50246184c06483ad06861a9405683890d960d5419b49f9939e18f24fac9f50c7927de051863c93eb083433749f393e61b9c31084bf129e11344eb49f391fa18f24f8c7450ecd27be21e879c93db0d8c158418f831e0f524f5c05d040a06624f4c2150d0d279e476855293cb05d439c49e384be09640f5822a93c308340fa49df897e0df441a49dd840a27224edc7a70dd1233610888cc93b3) (ReplayFast.packedGroup 6 0xee41784457910e235415c81cd042e0902168c407113501f603e84e0827b0e241c0834b0e350246048813c858b0b1416884568b770a4c3d5413b82da02cc3874135826a04ec03d458f870213522a2c58f04ae04ec11540bb81760e9a046c08d0321145613a82db8a8a0aea165c51500a5003e00782da80db11640364045808a0b2a077c04501dd032e02280ca8b0f01142c345b9808a23322d9c045139516c602288128b5f01144dd4567808a159a2adc0450ab50496022812489c7011427145ab808a1c0a270c04509c116a6022878086d701141b545a7808a22da143c045050d169602288aa844b01141124569808a1c4a2b2c0450dfd158e02288ac8ab301144604557808a21da2a9c0450f75145e02285168a6f01143de4513808a20e2287c0450e41111602284448583011416044ed808a13b227bc04509ed1436022855689f701142ac44f5808a13ea274c0450a250e66022850e80d701140354315808a143215dc0450aa50ae602284f4856f01143fc425d808a18ba114c0450f1508760228768821b011411440698fe2002410e4067873201142b285630a96155c14689a680cb0c5409d8178808b1af431982bb05720adc034806700ca011412e869d021a213c20b840d0bf221341f6815d0c2d0436022869d04ba043436082bb05720adc034806700ca10d421e884d09cf05ec3a5436f85260dba086c10d0c65138e108883c89c3128c4d444df894a16a226dc0f7134111de25085aa8817102c23b4465893e23d207dc49f01f5113e2508536883310144e2434d8832270a11ac34d11c1042611a81088777081423243a98752138a09ec3a902790e1e1d4838686cf0ea41b343b98752139a1dac3a909d10c661d48318874f0ea41d34179877605e209dc13b02f104d609a817886f70dec0bc437986f205e209cc13902f10d4e1a9817886b70d6c0bc435986b205e21b2c36502f10e861dc8178862b0c540bc439f876a05e21c1c3a102f10e061cf817886ff0dfc0bc4361870605e21afc36102f10c7626d817885eb137c0bc42ef89c205e213dc35f02f10436022869d04ba043435a817b089e09ea086c10d0cca0c742fc82f505de1af40ea8942821b011434e825d046e0e041c2837d0c2e05e42b4893710aa20741a089930d5a067c10a8293041604341b7444f88921d2a13dc0450d3a097413d837d0ad109ee227827a863b097418e84310c2d15a60048568863b011434e838102f20c7433285b10bb2097442a83410d5a166e135841c863b1ad4022869d04ba0c742ec838102f20d3c42a431d846e093435e840d104e072c2c584210c2e20740bb89930b0227a2039c29300e5011635e84150b3605e402285f904ba213c21a861705e61ad421e83810d810bce0ae815e85e30e040bc404585e20bbc20d85af0bb216e415482a1007e0114159867b056e169c17982f10b761b1442a817906c216cc1c0832b06621b0418e80ad0b7e05440a485a48b7f07cc0fb820f01321cbc33245bb85e60bbc159881507020eac0bc45b985660bbc17885af0bb2106c19e834b068a05e42d986c5070220522d9c6ad073e0cdc056864d133a085435e882703960754332813909be096a2d7c41b0b5d169644c82768adb02cc198425d84ba05e42b6869d0b370d2c42a456d8b360ef435a82f505e20bbc159827d0d7a10041f5847f086a24b42fc816d0c99097635e85b30d8a166c1de86b5078a122c17a82ef0802097433285a508fe185c2b6820f12ba1b022b6c2bb056e07cc0fa801902ae14ac2b684b9088d09762d986c50b360ef435a825d0bb2185c48688fd0d8116de0fa81f30032055a12ec40105ea0bc4159864d04ba08142db425d8c9a04e42d986c509be097411982588b6f1a3c2fc425d84ba085437e85f900e2097a12ec25d066a185a2d9c59b09160bcc17a82b3098d166e15986bd0802166a2d8c34f104516962d286bc8b5f0d4442c45ab868a14da2d2c40905ea0bbc0ea84828b370bc417a83e48b2f0c041d944f3929e113437d42cb93ce111214ec29d0e6905e60bc86d6853b1d7c14e880082f305e431c4285887a0b2c25a417982f2084c27985ff02f21ac434285b1050915be29189b289e718e42b784f30cd618740f3859b0b1604cc2c0824b033a0dd41054109821213522b7c179042613cc335861d0ade1a1c2cb459f852622e22b7c4f30cd6085411586530b36223c2b7459b82f2084c2cbc7930bbd15be15984f30cd61c144a044f382f21b5c35886850b62233432940ef856607cc0fa80ef040106b60cf844b0359119609b88ea885304dc17e4421840a1e620bcc1790c7109160e8821704890b961aa83a282f305e430e401f8056007a14ac449125d07ae02d80de83c30d8c42441798db207840bc82e483d30884232879f0e71032e06780cb023e1da20bcc66b02f217fc0f3827902b616ca0bcc6c305ca05e4291819f035a09e40c6c92b03d60ba20bcc6d302a207dc36b86c30e8e1b6c17280a30bbe027c05380990da6105c0be82b3033e194c30c88f50866116414c817904f2072c19a88cf031a120c0798167010a1a4a0bcc1790b6600ac450832308520d5c14a807283c31b640f0820d0bfe18742d886850d6207cc0a381510da6114417287e9136609f4016856f08421b6a0f0c6d909e6187436b820d127a0b9432981f5112a07cc00c809f028e)) (q (ReplayFast.packedGroup 6 0x148c00343b788a2001a0f6c1ed0bb90bb631b881700bf017c31441278c52017c31b40e382ee0642003c0070c5e185431086250c3a0edc178837d070a188c3fb861301d60464093860b0c5e18542f5841b0612038c307860d0f1207dc30f8147099e1fa43a3826f07ae189c150802d03fa11943a240078c42189431786150c3a038c307860d05e2188c20a83090aea18f42e582050c26044c00384dd0c4e07f430d835706460bb407045758c7a15d42e5463d8c5e1854310862505e21d4c3114575815215d2317c62f0c4a188631083b68c5f18bc30d80e30c1e183417881fd0c4e18e626e8747129e0df44f987f68c5f0d5431740898b160224003462f876e182c109862505e215d445085cb0bb7028c1a786b28337233c4af85f903ae066a2c6c41708c21632243c40108c2126424382010fda13322c6c16d0c5d137e24c857686b305dc210406586b20e042c7806505f9130e08d822309850ade05082b685270df414943b78c1618f431183b70c4a07cc0a384bb086a10f431c861e876f185430e85db0c4e038c30784dd076e0bc426f86230c1a038c2c683090c260eac093811907121354268821508b21ce437e848302e2159226fc37d070a1fdc17880e30c1e137430e82d30c46134418487ca876f189c071860f080e0edc26f45bb86aa16ec14945db8bb618f60fa80a30b9622842ba45db8c2a07cc0fa863d0bb602643d386250c1a038c30782f103fa186c05185cb06ae0b8c102862312da0382326c1270232159231ec1470f4e189431c837d099d18e649585748a6f13bc29b4611887a10344694117822e143a071c0e30c4a1834308858d0b72188a29ac6f902e2085c244419b933e1ce407f8399057214d427788ed033518ce4bf8998847f08fc11e80ee81c7038c31144c3816203ec1c9810481c718cc305860d0c22163410680ef0c721d442e5820d0c1a163410d8219042e189c18e81290c7a07d412388ef014e07641cc86f50a12148403084c301c603c231ec33d0a9e15d2319c60d0c3e18442c686328c7312fc4ef860d0c2216341be84cf0c3e18ce30585a7841a16a449e88950432169a317c2fb071222921e9c47f036e1592036c43507a601b423f425d813e097223bc38908ed18761a582f10c4a1874313834b05e218943d386218426182a30ec3450c360d2c19e829b0c1a18442c68381066600dc311861d05ea16e4307461d8c3a0b4c1bf83790fed18761c084d08bf3004400c818882ff12042fc847e816f14640eb817f073202e405b82028c2f126420487148a6f144c29b4603883620ba149c355052517fe16e82d9055517e604585648bc7084c48585df8426236c31a88cb057505ce1f283e9037a05ca26fc38506fa1fda1d1c34f05e10a4e14983a309be0cca2bbc4050f89158604e855889bf04441d344cf889225ba15ac2b506aa00ea046c15d011a24c2261c889075912de1088770893b051c482442d914216721fec49707fa0f1427543e380aa248a1f0c13906be0382163c0a90b050a1e1c782fa841f016c4824143815217d209ec13d0cb1011602288f6827b25e44f0801903e2083c1e386910b7a027c0a1860509d604f40a088dd0dd9050e31a80ef042e08642b48286827b051c1078623027a1bac0ee892b058e0b9a09ec5bd0d22083c1e3817d09d61d442f284bb028e1cdc3538623086a0bcc01b81430282125c366813d12d5083e34885bd0dbe0f84375820f03e60116022879c87c316f434889df0c4608340f980ef028e086c41488df039609e4173439b82ca267a198c9a3064503660b280ad133d015e054805701b10c9e25b82dd04ed099e1b287d483fb017c3e181fd06820e3c3ca41fd80ee07f410d867303da017c1a08215071e1304133832d028e1bac1d48259040a181c0a886e1131a26d2133c077093a1baa0f6c05f0f86017c03b89bf0bcd039e2a582ba80bf01dc320862d0b22017c31884a710e207f41118221094e0e3c1a083ad0f4e1d743e983ab01ce10b4180898b0a1d02260f2858080bf18b42c880770c820a6c02f863b03fa0884111838f06821afc3e98089087a110c2b0405f878e0a6c03b864100be05ec4b1874a80bf01dc32084a7071e0d041928499007607b425780b30662017c43841ed83fa0d0424c832680ef0d040fe81ed093201dc1108223071e1db4192826707560224035857705ce10ac1cd8871091a169418084de80ef07f41a0838f0932088c11081ed00ed0cb60fb81ef03e50cae1c78341075501de03b830f075501de1c7876d064a099c4c684cf09be1e8c448845d00ed02261d580890759077e18a81de83db0e3c1a0849903da02cc1968331040612341f18870864f05b4204832b064e080a195c38f091e0f841954327864e130a1f0c48b07c221c224ec1fd071e0d0424e41ed83fa086c1c7834103da127624e840103f60bea0f6c3250bca13040f6800b11420b9c0e3819f101d12be2e685ed0c6227b431d430780ba0d8c07042ed807e0bb20fec38f06820c9424c81fd04ce1e0c3a184cd016e123425784ad03fe0cac0de83e3060e0eaa18bc21b01dd074e0e98872835b13dc18b40a5829e02940fb418d833e112c0d6818d034d170e2e185e889e713cc25f45d9808e27022e3c9610f82080a2e1c1230dda184c35583550da226fc32e4045888610ec21e821311b623bc02245bf8e52) (ReplayFast.packedGroup 6 0x235c02080c100d6085c07f803102da102424c80b7016213a427a851d0a9a0ecc05c828d012a0a7c0fa8239031502de24c823f047620c422b81f512be13c2035c21702da01ac11e811d030e20c4294815880d705b405884e900d613d428e852d0a9a0ecc05c828d00020a7c43440b1845a074a048c07708121bf40b6870f01fe00c424c80410182001c048814702c2061c05b85b30a3a02c405c809503ee1672058c0ff006207f41144091816201dc30b83c508121bf40b6870f01fe00c424c83eb07fe235c02080c1018603140fe80b50452061c418809110950316204817d018a06d40eb84f50a9a0a3414d8309005a103c23f40918c2e0f0c24584090dfa05b438780ff006212641f583ff11ae01040608091016a03140da81d7030a13d4084854d0ae20a34184847f0bfe111a084c857045204c42d740c5912e120c146830f0a9a14143194091829e185c1e183c508121bf40b6870f006212641ff88d70082030427782130121030e003817d0c7e030c10986ea818711441eb83db04fa00b205bc187007a06d40ef40b180ee185c1e183c5091605b4204870f00621bf41ff849911ae010406080b103ea257c2fc84ef097212640fa895f0a3202e40fe81f3000e024437686eb121a19c2048c499012206d405b40b18c2e122c25c862b00ee0104320863f076e1d1c25f864305da0d5c14340778c2e122c1ff80770dc212e41ff80770dc2084c31d407780ee13041ff84b308121bf40b6861707861c3c07f80310082030436f82290123225c0c584810906021416c8633088e150c27f407787fe185c245849900821b8c03b84c70d920e241ab88a48083024409d8303069e04240b684090932256c38788d70c2e0fac37e803101620f1406281b509120a34026840b028e010415181dd0186210c49340c3836a02c401880c3121e077a020c16d08121c3c048849911ae04ec181834f07d6256c01880b10c2e0f1437e80c5036a1224146840b009a122c08483c7008207c43c3801d09450c0e048830306d204241e3816d081212644ad870f11ae185c1f586fd0062122c1e2804106a20a342a484ef014a0192020c40902da00c406281b501620c9c14685490a9a13bc27a80410bf2218a193c1b5016200c40b68409081607c406181df047a15520f8c04d010e022c2aa82ab0bf213e43d085470a4e05640f8832686d305b4204849911ae185c2ec844f09160d4402689550816073c251801d055611f425a43038122071c1818351089d0c0e0e382f10d2a1704151c409012205b42ec810902fa113c30b870f053601344aa840b078602c401681cf028e0ae400384a30a960074151830307b226cc1b4850e889f10240b685d90932256c46b861707d61c3c1e28035018a0a3405881cf089d071e17886ea8213024408483ff038e1b7a244c5490a9a13bc27a85f90ff9071e0b684090932071c1a7895b0e1e235c30b83eb0bb200c405980b1078a03140e782b90946152c020828d03120c2400e82aa838f102424c81c703aa05b429a88d70bb220c425141c787fe1b84336861702da102424c83eb078a16d4344816d081212644ad82030166031424c816d040602c40598489042a0f1417785b50d12072c0e781d7057208742a5825b051a044c1a880a0821302440b68409093204244ad88d70c2e0ffc38783eb0bb20f142da80b3016203140e782b9043a152c020828d03120d4400e82ab08fa22fa062c95510622212061c0c5018617e443281b5043904261ff86de812302442f385cd0b0a174c30b848b0bca215c2ef40918a2e17344ac83ff0bc21bf410a817d0412174404887e30892001c0cf81c68123145c26e825904ae0424048400592be001229cc61d000d13ee0cf800683b70ef4230849f07f21be4098828d0a9a152c29c85b108fe120418781da80970c2427d83090f1e075c02584848c3b24dc3f145c390fa17422dfc4ff00a20e644b387908acf1e5c00344fb8e8a13d445484fa8a2f159c18e82ef0bd2145c2e845678b4a159a226c44d000d169649b80068acf0dec1b089848a2f145c17889b08a2f0bc44dc445588aa001a286c5bf000d10c62188006891b09ec1b185c2836f12140db847e880b12543bc415d884605744f543e5880a1184184830f060a04c428b82fb099a131c0b5848b091a12b42d283e50a1a159c4414517880a1184184830f060a0e3c1c9851707861ffc43d8418820b0aa447282a080970a443a28549009617fc28640fb8726088c43580fb09b6041230dc37b1101185640c81fd05dd183e004826c8c1b0574003460b882a1ea22b7c39101ee0ec22b3c391101511e621f8437082e124c184804d05560f2445a847b1296075c45e84cd01ee159a1a4c47913b101961a782f106a218c41a48637069e17ac315856f0c860bd4032456f89820d44318834f0c1618ec1bc837f0fe6001c2b78975033e071c0bd460b8c7e247c32045eb8c82172e31685910c7e16e431445779232001a2bac5af112d128e0b684a30e2a1c3c1e2821c8a17018428584fa889f152c15c4287880a05b4251894505f60a1c2bb80ad07121fac31b44298d9a184c350425f89ba079e102800703ce1e5c214825e86db097c16dc1e7000d09de13182db04ed0c6e18d849106da113a299c353066504c61c688a2823b04740988398899f06fc42e417382e60e9428185328837)))) (q (q (q (ReplayFast.packedGroup 6 0xee401a42d989de16fa161c33f05850aae22c82a389f610ca127c2050bd9092e12781a683d70854117822b049626741d480ad03d50a1e0808481036606d439c41e983d2159424241eb86be08140f5406d84de20140364023827a008c174427d842a248213cc30906960aaa0e4c0bd0a1d057616d815c8373093402e84aa8337056c0e4414582a20f040b38739028a06e40cd425d839a25da0c1c14903e505ae002881f08d504c61fd849508c224741f2813102d6250c3a481d7030610dc21f8563019a143a124c30b0c0622d40d981de847f02a42a788a10646244401280c4847b23f4315423b8016181211cc44d0bf508b621e88d0804300241ef85d4800f0084003415d82ba001a114c3e3000d02360468006840f25d400341f19262001a0f1c545000d06360c6800683bb254400341d388e2001a0e1c2f3000d06f620f80068363081c00341af9302001a0d5c9b3000d06a64c88006834f09e400341a58e7a001a0d1c687000d068619a8006833f1d3c003419d85d6001a0c9c1e3000d0626225800682ef06ac003416188a6001a09ec1a7000d03160d7800681770584003400b8c7e002c37581770bca04f4338865901121854366825f0175002e31f8213097618fc0be86910b7a031410981f502ee179409e86710f861bb436f809903c21a9c117820504261a4446d84b90952002c1a5872b088a23642cb400b82ee17941028055001505de0bb863f030b23f4375417981a21bb4338881b105618e203ec21500fa08aa0bbc0d10b2618fc17380a3000e1cac0fb819f0fa1035e102819100e204cc06b405580aa0f820acc63f027a19c2068c13d0c7d02ee1be838505e20d5c05d83bb00ea08ac06840bb86ae02a4136896b01760ce203ac20500ea04cc29e40d1874e01ec03a8375041625ac0d0860e803f1604044824b04a604cc177825f040a056419e834b06821a841be83a7066e03442b583750646007c105813f02ed05660ac82b30b0206c4044811305de097c3b181790d221a9c40c83ad07660b9c215880882f30acc3b181790c261aaa0bcc1b1120e0e141be8613076603ec33b87ef085625a20adc19d000d05662c081b10112044c177825f0cb2197405b89070c8e16544a683ad076610ac0a7c3930fdd00860d282050e72267c10a80ad0d0e04dc17580550042037208ec205078e001c0a78109023a05944de8256829f051c0fb893b0e69047610283c7021204fc25e81a6821306440c9805d007104060de81bf0e71034e081810081230acc3b1816d01221e22062c21311ee1afc0fa84bb11b605340aa825c816f0d2c325834f0b9e22842d640b182b6001a043c30f0906021c1d7408f88c20012040c4ad10b501ae03285cc8083099413483e8806b13cc0034005800a0204315808f00d6001401a86fd042a01042c7864280830104035803506b6126430b88a509161c5a047c005008201ac01a835b05ea18fc2c6864281030014020806b006a0d6c37e821b0c860e044524005800a0104035803506b6126430b88a509160e241c084c70dd9001602080c102da102424c80050dfa086404083ea800b0104035803506b60c94060816d0812126400383ff10a2163446b8617114a0f141c080050cea084c04782ef0ddd023e1ad8139011e1bbc370838102f20fd417088450896148c2c784d105fa070c04981a8811f1ca4371858f06760e0417e8231049213440bc808f038611b40d540518e52001a01ac06b00a20ffc05b840902da03140c581d5012a073c0eb81890dfa126446b83eb0e1e00d407f80b50572251c058862a818b02dc0358041018205b4204849901a60fac0628483053e18cc3db899681a7014405b806b03aa02c4061c2f10ce502c6020806b027201441ff80b703aa02540e586fd042a05b4204825b05de0bd437784df128a0ca417d40958d9e19a40d1808585de12fa028c0b700d60104060816d0812126437e83eb0e1e00d407f80850162034c2d9851d00a20a2c05c80950185014637e816d0812126438780ff018a0fac01a8041018201ac06981cf062a13f427a854d030a072c09c821500a20a342fc832903ee0bec12d82f50c85034e06284810906110414f83110f6e18ca062c1d701a5030e14f8483030a07dc31b40b1808210240b680c1016e1bf424c83eb0e1e03fc01a8617078a0ffc0c4818b03ae16cc0e782b90a3a14ac05880b9000202543d8815881631264204816d016e0fac01a818b039e1bf438780ff03ae0ae40038189028e235c1ff806b016a251c31d80b104fa0de44ba83da810b10240b68041018202dc37e849907d61c3c07f8081006a185c1e2848b11ae01ac33488b1016a0ca426380850452062a042c2290902120c4188441010a254a040c035042e0754241818b010a0a7c0408632816f02dc366400583e607d40a78004816f1024020849902da22c41ff86df00d61a9c1b2827d066102c631b88b10c6102460a885f90b0d01ae24c806b067a02440b684090e1e0fac0568289067102460b684090e1e01ac1a08499008203041a583eb051a153428f80b9012a1bf407f803507fe1b2431b81f7028e031436640818a020ae2035c16d0812126438788d70c2e0fac37e803101fe0f14048821700d602d41948081047a0eb2040c831031613c404082b880d7102437e80910c2e0f140b6870f01fe00c424c83eb07fe) (ReplayFast.packedGroup 6 0x15403b410580fe0bec17785e1020a180432a81fd0d920b6c1ab84bd047e15fa082c07f0dbe0bec3ec82ef0c7616d432a81fd011e1194364838506a21a8c1a5830901ae0df425e8079110213d43a282a30a8e0a84082845905ba11fa128c42f07e501fe25f844d08aa095203bc34f0246028434485b500fe1ff4064884704a21a8c05680af0d92117c03b82e483bf0ba40ef419387120cfa09ac25704b2064c09a425586fa220210dc2d30545085e314856d0b99081e1bc820703ba1672100c2f70c55037e31d84170b2218b431883090696263448188f9072618a430c8465009501be06f831a801b08dc0ac82010ea2167409083850c5201942c8862d001a085410b821b04320bc41be80790ede0eb437a806f00120ae41c4863b0856152c00f838b08b20b4c146840484031d442f5400d89660cec3a8859d001a01943c2863702920804056862d066e0e141be8995001213840a2c2d309f605120e0c04d04f103d616981c101e9074e35481d3059219ca0e9c6a90ea6179c354820505b6074c19a822f12da095202dc4150d52100420b8607081a016c370435986b2160219dc3690b821a54320820d062e196a034c33b00d10dd616b82ca86a32284166835086d308dc1b2c06906760bc2034c385097e0df4226806886c3037c2994233800a15ea118c607000a196a03dc233046201ea1a8c2e506a20dba1adc2710a1d0d1e2dc8158866f0d4c06f833681b319cc39280d885570aac384866c85570d1c32f85990c6a0c9c2fd844909ce198c1a5861300f2046415c81cf0556225a193c65f0b320c9a1a3c65f0b320bc4193c5e30ce5067e161866880870d1c3cd401b84ee143c021801b0ff50096012819e82230b941b7811106fa0c9a11cc239097d0ce619c835182220c9a1a1c45906290cfe22c8310867713041dc433589820ea2193c4c1074d0c762608474803f136400f431b89aa007a18ac4d3003d0c4626b801e86070e0c00f42f585ea007a169c2d3003d08ce119801e846308c400f42fd8686007a117c22f003d0bee26e801e85e70d4423c41258422049207dc49f01f50bb624d83e485d712943f042e98442260a170c4a106350476250811c811b0b6c04642d189420b42128c34f04a109e620a82788597098c28a4015802a0b2a03fc3510aa9015e1b18056801f01fc00742b78016255a140c3510501097e0f9864f097501be06081dd004305840c4802080470df41c2802105e204a427d844d041a091c12181cb042a008c105806f01c9094e18e801e83cf029c04f85aa839300c4019899f0b2905de1e283e68047008c0bb419d9216232c46d88870391057e18484150c1a06f4036815e802f1a6c078801711b624244a4850a8323236c22240df8702007a06ec7a7003e079c17a86df045e037435186130226068a06ec1e70caa18ec06f877706c60174102830701ba094c056839b0841037e0f3863b06c6081406f8099060e0eec129858103e6056c45081470339037e31d80df03ea07dc0c8801f04be084c37041918caa09340a3805d040a07f4364835d05b606440b2813f000d037e32a863b00ba081411b872306ca037c05688ff03450ad611385530a76251c01e41878ab2061a157c2b5055d0ace0c481dc8383070421942938d9e07f432d428f8f8618c2140c3a30d52030447e806a8453056c09a81b083730f143da418d850215da0c0c1390e010526159883a828b1134219411d8516219a087c3551271042e0fe85fc81b30dec41984be81af0acc06984db117903162d283610c3502fe085820b021e02fa01ac8951216049410c84e2803f00d400f82f10ddd007e3218213003e1e4c2f440358dda00d420b840d0802105430486e30d56016e30683ec806b190c00f85e900b607d410986ef03ee051c01a86090ea219d416d81a70e61004e0fb834f0246033c0098667015e0534277875309fe0ecc1878052811304b447380ce80b7007c2f480a30c8500d600f85e90cba190c1a78055006a0acc04e80af030207da02ac14902ce07dc429899e806b007c2f4865d0c8602941a786ed05661a642e284f90a9a048c44f80a311fa26fc15b86ab051a1bbc36884190525007e00f860900b61b8c32187090c86083400f860900b61b8c02a86ef006a1bb439284130c86054432e83bf02d607dc15986990b8a03ac053809f028a184c27c86ab0a9a16ec14786d106821e8c37a85aa80b70154377805b0e6219d420d818c80b708dc28640558dda007c30486430d3217142f1401f8c86016c37782130112139410281f50132007c02a857c8113016c377817d0476022432e86990b8a16e205ec35d0371016e178801f803e1b8c05e86ef0a1a10c41db860d040a0b6c062813d125604fc04682e8803f02f437780d705c200d440c82db040a197432180d90d56007c1a5830904aa23ec10a822b03ee1ce402d849c81b3190c05e86ef05c20b6c32e8363023a0b6c102824d045215f206bc0bd0dde0b84102865d0c860b6c0fa809903e6051c06b848d00ba037406c819081af171434c86430cba02f43778035103207cc0aa814d05b61aac47784ef0a5e035c10a801f0345035e0f9814d028e103410283c702fa267439c80ad02ca035c084803f02ea09e41e48286817b05f411d84b3075202f4044c0890ce902f632182130cba236c05e8895110e232c485886085c3)) (q (ReplayFast.packedGroup 6 0x1d3412b4115800e030e19d80c2809308ec02480ed01c7078c09c82db0346060417781eb0cb5012611d800700ee012448f833a809303cc06181e3018a001c24980770476103414081c905b6028c178837906fe1a54354865b022e21140fb84fb0642051c0a6813d01c60454065804900e5045e34a800700ee103401c891d02ca0ef405182810d52196c499817102de07dc065814705f103ce11d80ed80ee039621e87d3000d03661008006817b1eac04bc339066501ce1cc82b909de14c40ba895a80bb196c088865080531c9c20e835d017a00a402e401d87e6094403981c50639005e2498055014a14da009c34f0826249409183ad01421dac3fe80c910d6073422183130aba14242908061012e03b2003c077000e036400980c101ca01ac09180170826028431f843d0c26073200bc07701b2005c003801301ca18fc206843d0c5a164411b81b70039039600988fd000d004e00980770826036400384b3002e1afc117818f0b2218b431f843d050a08b44ec815301ca18c4305861304e204642d740e585360b2c16a8305070e038623f8373051902c6054859c80f70544209807a8027001c03b801305ba1732009c0070966005c03b82dd0bda0b6c11781a30b0204cc0ad859d041602c408b80e4801308bc0d1400781b201dc0048641000e1dd432085e70dd605440fb870901d6184c35488a10be9001e00480770c821a542e080d9000e1bac009865a800f005c00486070bce03cc0a3800705b60382003c0090c82036437580170cb6081416d810903a6059409f8363000d04de12689ea820f0ff405c40f38012190400b8607040a01dc06c86eb03ee02640f980eb0c261aa40b589710e69038e21a828681a30324239821c812302742a0408788fa0eca03dc29d0121002600b80d900ee0bec2d2838506fa12fc3f98009106a14fc130807b0a72028c3c48013129901ee00b82fb0b4a0df41c2800904c21fcc25f8835086a036403b807b129a034415b815103ee11ac11780a7013e0c042c0808681c308bc0d1858105fa066a03dc20505f60db42b3813700f5021e18a831b04b611641c481cb0342021c46780f30ab101d605680b305ca1b3a038c35712220b8c03a80e100e2038c2c0405d80ba093408380e082d70934183858103ca0d6208dc0ad01660b9431b4107820e01c41ac409385c624440cc4017802e002c049811b002e03640b5823e802b00541e5423f929a18a4094820d048e072c0d481a682d7024c06c811b00ee08fc259816b001a173211fc4b302d604a4155416b8252091424c820d039224f444385a707320af415f85110fb5024e00b800b01b2024c00b80770c8a197c2cc817d0c56004e05180128127046c00b80d900ee174411f816b0c8a10341a083bd0df218ac192803b0efe197c2cc84b3070a094c331836300ba024c21b843f0bf601e427d838b017e20dc3e34093877a11ac1e5814704de0ab41be83190126069c3f84253877a0d0420682e105860b4424b893304e2116c0b782c10aae12c4248423f8ba219a400b83570236168405480b111420c8c01285fa82d705142fd411b8236005c03b816b0016196c34a85c10b4e19020b5c017001608fc08dc07702d6005a00ec43d13b210341a788d112ca1afc00e82cb039a0c14096811b07a612120dbc309036e0c2421e89d9081a0d3c1d988d10d7e04b408d835a82d7002c31589ef0ce5005e00b823b002e17c42f680770b1217cc2d385ee81a30e1425f837d04a5005e00b800d002e01dc3ba862a802f005c0b5823901a20364094891b0557184c21686308473008c2e6416b8ba2005c03b80d90c8a18ac155843502a208e440d85fb02d6086a155c2390c56054440d846b03ee0aac07586130cc60c0e45085a084ab19cc3a88640839b27641d986bf06ea234200bc303002e095430340178606005c03b897b0c81005e18180d900ee19fc3168591025208442bc88db0d7e091c46a8949039a143c07e80168607095c339430185fa0c52162c6f90a1d0ade03b840d056d041617a810481b3036417a82c506360bd418181a1073e096a16ec9ef04750b4e0c7863e858b08bc06c41b1845e096c0d083030635037617a822f0361036617880d8808b011403b40d981b218a4162865a81b3036406e807705a6170434a86410b4e002a169c0d901ba0b1431685910b72002a162c0d901ba01dc106890100150a3622c801e84b3083407740d981b2095e03b85990cbe01143154117858a04f206ec11701ba045c2f882558422192425d41e791b6079a129c44d0af508fe03b82111201078e1788640822f01dc0f1811702b200bc17881d50c821a544d685a90c6a233c12381bb0ad1045e0f1807702b2084448488db134a25ec308891307e200bc485862d1042045a0f1c0d90c56197c2cc85e30ce103761788606818b145c2f3407f842a0d0a03bc0dd00ee1b8431d8213018a23f403f40dd8cda037432a41918252084c1a5861309720ecc2548301032212ea082c2db03c5037631d80770dc2084c34485b5006a1b7a062c6890c7601dc37086010b6a178c36f407f81ba178203bc0770cda031431d8385025208344bc8247028e072c03f40c5896601dc336833b04a6031203bc63b020a01dc1c282db014607dc0a3807f834e095203bc07f05de0414091834f05f6241c36f86f50c021f6432a863b0146) (ReplayFast.packedGroup 6 0x5a40e78998802b00040a4862900ca1644060817d02f6046c213893f051226bc10b878504060e440dd8552802700042f682970eae1672007c0010bda057c3184007878e0006007800104d2098c132800700ee18b400a85f300260fe43484015882621e2009c00f0002191c00985d30cbe001c01f81fd00521a02009c00f0002001c01f864703fa1a04131826500ee0d3c3168667015a1a4415b83f905ca24d433b400f800e0bdc19d4001802600040078673007e01a4003400f8b320112000c013000200fc0038077001e104c0a881c911ee005405b865b0cb20efc01c8651004a118423582ed128610fc4a583aa8073001c01f807702a20e3c19640258cb201dc01f800706ae0d4405e864b129a0a244818309089a0a8c150838d072611641388574802b004c0078007007e01dc0e4815111ee05f400080c103fa01ec0fb87090132029c04f80eb00720244024837d070a005421486c7089a169415184fb053202fc2c0805701b6058c1254015800e00fc0fe809106fa00541918911004a25a2024c007007e07f436780150d5100e60758007092600fc03b84130696184c47d80fb0616022a007c001000e01dc00785ef05b6081411d8039123a05940d48108807300fc00380490c96263401c8650809306a403a4039840a166c03880a90b59003e009803f000e01dc0fe800f077a0fec0e4804b0475003e003803f03fa000400980c100ee0adc11d81c9001e17f41ab8015017a17dc144834b0612035c03c82a1055223e40f4827307de16c2007c00100ee001c01f82b70052081411d81fd01820b1c0b586a10696003a014c205007e001c1ab801500e202a413680bc802718ac0008029002600e400380770c52186431f4039800e00fc314863f03fa18dc00a838506fa1fcc21580de8027000401f800700ee093c31485ed002607f431f82db0c6e0d5c02481db123a121c14d8165042a00e40cb81a301aa024a024c59b016201c2014c64101da18fa00ac03f06a2001a009c07708220fec01f800700be00a2000c013007e001c03b80490002173c0fe85dd0bca0adc00a834b0bae044403d81da802b00fc009800700ee00042f282b70b0a173c00a81510f121c24232832d077e23ec1c6814e802b00fc00380770002179415b85cf03fa161400a83bd009711840ed86f90612250c3268612802b00fc009800700ee000402485e5056e173c0fe85dd0b0a04442eb800f8612035c47c800f086e16c4061854b0a020a4403c82a104e6013a007c03f0612001c0fe847f013607a2000c013009201dc0518789007e0adc1a781230146033c064807704761bd40408001001e02241de8014801f00fc091834f0476028c06780c9039212cc00081f700e60172000c03f000e1bd44838077086e16c427b84ed0a0214942838079076621ac029800f000223a2024c00700921f0c2f34049807e001c249807702460d3c47e80a30b82196c0fb80c9120e0c840578185081a1bd402440138b9a0284009803f069e001c03b8123120e20b4209862903fa130c31f863708ca04c4088863105e6012c184845d08fd02862e6803f002618a405080cb0ea608ea065c07707f6001c01f81fd03b608ea050c007007e18a40fe8637022208ec04086308137117406540818ea600fa009c64101da001c03b80f30fa610ec22185e500ee00fc00384930f4e104c07684a702460d3c00980a1076620b448380f9013616ac0a582490101032e47380c280bb00fc1a780070c961c6402e407380ee05540a68007092600fc1a7840d09860a1c068807302fe027418784ef076214bc26289e4818f18dc1b78630818700fc184834b00ee0aa413c829104e2039a048c36306ae1a82014c5ed0c6e00a4318408b83be061a040c03f000e07bc47d838d0ae6156a03ec20505b6068c10a822b041e1ce203ac2db026d012603b814d000e23b427785ab0b62117404087bf08fe022c289403f80ea001c024803f05ee19c203ac0ed0093045401fc075009200fc169807680eb071c024c0ed00ea0bc414d8007007e01dc2098493009204e41af80c103c6170434a815103e6196c04781f70132029c04f80e90b8e059c27c84f109de151c03e8275087e0b5c1e684850916075c16c851301a6132a03ec077000e054434a841307a20f3c2d8848b091e0dc41c4839506de1b3a03ac07700ea03940f14075809200fc00380770826124c09c835f02a2063c178865b0b821a5435481f70e120264053809f01d2171c0b384f909e2153438e8007011e01dc0a8841307a20f3c2d8848b091e0dc41cb855906d60c34152404980ea012431f407581da01240f140598d2a1aa432d804d08ca032a024c03f00ee063c062803f0eea01da01fc03f0476001c17880590c0d00fe11d8049007e03b400380c30272081413380e30162001c25387e500ed00fe11d80ed007d016648f8076807f001c061823b00ee0394062823b00ee10340038237009209ec14d82f10b821a5432d8641064200fc1de846107f2247437c807d051205bc03a822302fe10d421f8059028e1cd404881f680b30bc416d827b027a08a42fa805904fe0e8415640758f0a121c367403f800e01dc02482f10c821a542e0849305b6093403a899d044608844cf81650642028c0fb8147029a0654039803f023e031a024c23b0092045c06c8114822f01dc08a843d000e))) (q (q (ReplayFast.packedGroup 6 0x129c203863f08c20c243ef834910ae232419a84830446088421c81cb0aca020c2c58279000e1732000c0010052003c009803908c2024400080c701ae0b3c01e403984d60d8c198401380020bc400080130051009e06883551189004e01c8237004e00ec007846100261bc406d808f0ca2191c2ca838f05da13341d888410ade04b4112403b8d9a07f432c4027807209ac00080d1013200ec007846104d600f40398027015500f6007838506fa08cc4a640238046003a01dc2e70c7e1ee4039403980020074034401785ea08bc03786cf0bce037432d81130ef50006000801706f20dfc04e88448047008c2f64001802e09ec1bc826b06fe0004109867c80031fcc000859c8047023c31440178072008c3678017046e0244303803b001e1904048860708121a542e0865b046205b44a286fd020203fc05a82b48077003c1a086950b82010c1954039801e008c2128017007608dc135803d0072214432386290bc6196201ec26b042602c44454039801e05b4002840909761e9c21a88510dfa080c01c81bf01fe051c01e85528077008c00b800f0076030414d826b0126084c25d84350e1600e2011c0170046050c0684023802e034404c87b10161005e01f80170bce008c367404385da1baa011c641137e196a00bc03f0086005c47e81c90ba6008c2e44043803a00fc378826b0086173410981f30976051c21a801e8087003c135812311fa249431b862905fe02cc38882ae807f00fc32083550bb6179a01fc35501a202643d885cd00d61aca012c0ff0aa5006e00784950812029402a816d000a1bf44a2895b020208742788047025a23cc0c54017801e18a42e685ed027618da00ac5f7120608ea001c2650006098c02583a50a0614b2009c10b0bdd003e00780c7015200540098145070a0bc42fd82e706fa04a43098968802b004c1b2800e8027003c1be80c7010a00a405b80130b5a07f42c14013802e0d5c1368096801f003c00a80130036005c1af804d008619cc028804900a6211200dc013002a1bac32d86950b82003c0128607007e1aa400d8673076a0834077807f10d9006e375803f0d520c241a5805b00ae23ec00d81f680af016c0f9801b828e006c11782cd016e10d40704051802e0d7c026821b00ca00e40a38978809b01c41664013801e0054009404382720bd40d840138426004c38680b704d9004e012870d0e1602dc1668012807f020405d807a804b022402b80cb059a013a007c62d001d005600a8493130d008e2f185e4802f005c01286950046009400b803f0d29009606f806d00470bc401280430052008c2e840438b9a009606380a902f200943a8875b00530bec0284025818e02a406180d502f218a431885ed017e0c24026876704de217c0128029064a010c1b388ba80db037c007806d002e179c35780170bce1d4433982f5015e0824117813480db005c2f3800f01aa038c354800f0cb61bac02d830900da181c0528767009a217c012802901660bac02182350ac1038e2f386af00f5037e01f801481b707b42e7403f85e200fc0a380c70152036c2e685d703e617940fb80eb0c25036e06380a901861dcc31485ed0c6207f42618603116a18fc0d981d713e100fe17880c7007209bc01f83f70152030c06a80db0b9e17bc32581c10cb1036e06180c7015209bc05f81fd01b603ec2e485d70bca0c24232807912f9036e18f80a302461e9421440bf8bda173431881c10c7d005e00b85d3017e051c47b862c817f098c132807b0cee0a043488415054e01342f9808900ae098200bc4b3002d02be0448379009d01b605f806d015d02ee05d80cb04da109a06ac33d0de2167c3304017801e084c23781c911fa178c06a80890b91005600b80db0cb6005405d85f4802b00541bc801b813a2114032801a813b00042fa401583fa1b3c00a86a906961bac02d830902860d5c1918807017901661a5828e809f013c03a8064802f003c06d865b0b821bac2f3805b00b2051c06581f70c0e02743fa801680b3196c00785e70dd6016c03d82810146037c3038055014a016206fc08900ae17d206dc7c3001d006e0248038800f001c00d40d9800e0642000c2b300010086010800081af063400040d584be0002036c06d000103460878000817702ec00040cf835e0002065c60d0001032614a8000812b001c04a40c7876e0002061c431000102fe0e18000816f077400040af837a0002046c08d000102b60f880008153139c00040a1800e09da04dc00709d5014602880008127001c257409183c20002045c0070b6d022614b8000810305ec000407b87da000203bc1f9000101d60d5800080e71fa400040718a9e0002034c1a500010196141800080bf24bc000405d9256000202bc7570001014e0c48000809f0f64000404b800e055a024c161000101161ea8000807f0f5c000403987b6000200fc3dd000100762118000801f003c320401380020f6c07a8282801f004c2c885cd0c52003c1a3862a801f000401c801d085a18c400785ed0c7e105c1a5830900020eac2ce822f071207743e4801e801f00040be815d0c6218fc1a5800e807300043148039003b0d7c00e4039800207f431b8357003b153c2ce40158002139c0bd801c8027004c006862a8027004c11b863f002a081c00040158c5201944638753071218c406381fd002900a61588744804b) (ReplayFast.packedGroup 6 0x7600280170252002c2f680910c2618c200dc0050016004c303809103a5005e0058005001e00042f88091006e004c339801106120d2c2fd83ab019e0e24137831f0666067a009c00f001612cc24a84010026026400b81290422090c3098247097607640e8847d088210e423d869b03ea227446b874101fa1e9c2c8838b00cd005e000898f0c55004e0058013096600540ea84b6802b0004193862a8027003c005840100260d041a58015002218c433b85a3041a192c29a819c8027002c00985cb02521cb404388de802b001406880910bf9004e00080050966166431585f10022024400d4011800200142f880910cc50036000834b0cc500260608004800f003c24584cf02190016006800505e2001a002c00f001a12540028009042200442e985850b9a002c20085e30b92232c48581f3002600dc2eb83610bba0a2c0dc81e70d3d004e00283790042017a008c00504221d44090862d0b2201ac123855111b606d4005812b1196242c09284ed019a0ddc07e850700220184078400d800a004c003800d0471004e00284b3042204bc2e985cd01b2175c135800b123612ec01584350196007400f4007800e179a005c00102b10016000800505e219cc000823d0ba1001600085d10016000400985f102460d3c315889f0cc6009c0028668802700043158001024623f433985fb0c260324331400b800219c2004c00102b2000400785c3001204843a8862d0b2222bc1b48007024a087c49040098002170c0048365000d0026000823d0b85001e0008254800b00040078645027617c2000c00f000e00240008037000a002c00a83610025005600480050052196a009c2f5000200a400786a90462181c367845902da004a005c007001200540054005801e001c00580090002001400a802d042607cc1bc8147009d001600782f5000218c431480150bda05b4002822f08b201bc0098636802b08140824013801e12540ff8497042a123c23b83108017001c00580c50002002400980290c82028c00b400b801e00542008001000e002424a803700160724109890b11960d8401c88fd0ba617743d881f3051606e40f3400b801e005400080070012004c24a82f5006e18c42e6862906c218dc14580b30f0a085c00587e68027003c01b83610cf1002e10a81928013001c0058009001e00cc0e340098016001c007802508c212cc204817d092a000401188d7042600242f18013068a00c2011c02502fa008a019c46102fa0bc41184031801e00c4019811d0b4500963e1863e802b11bc31f400b800e002c00a813905e208ec012803f001e100423084950002129c01d85f7068a0a2c3ef87e707d607ec2f74025801e17b40128640802b003c000800b064a19e411d800705e2118400a80c50d521f9c059865a802b003c005823b092a100400a846111ae129c40883950426232c48582bb0a5600f43c985ce807b003c24a808b02de05da00ac00f08c2000419286790c6217343f380b30c51002e003800b0476005409c82f1007a00fe303865b019601f201ec213007a17cc009403d827200ea009c00f094e118424a84c91022236c465890b002500ee007802584fa068a00ac00b000e00542ee823711fa025200ac00f000e000401b83531171004e08181ac801718dc11d800f000e0bc432084a7000200dc40883890a65002600086a90cee168c01d4007800e00a401e8007000208dc00480130016072401f834b004a003c20181c90802084c2f1890b1196236c25c801500f217bc24580d305890096007865b0462181c2318025001d00fe00086a90cee00ee2f185f68017000400581c90037003c1a5849508060c2420081d30426242c46588db097201e41d9848b0232143c47888c28017000435480cb05b6084c25d822f086a002c0d14013801e002401e8007000208dc33081c90806004c00d83090076227c015403b801e173c2e48841004b05b44a286fd069a009200dc0010bae192c00d85f6802700040078401080607240e98213007623f448584b91196236c03c86130b9e122c08c82c48013003c01e8007000208dc2c886310c520d2c1848013001217b4420816d069a0ecc08c85530df90026000863106120d2c1d98113001100f601e8007005100f6003863f001e08dc37585bd04761a4432c82130f6200144a286fd030623bc05380ff037e13c429d822680771aa401cc8fd0bad00ae30388fd0b91002e09e815b0b01001e0078007001600ec0008039005a003c23080c7007a01d401580448073001c00580390076003c00082e7005a08ec353865900ea1bf4002834b028e1314196403b840a003c063838505b6032c056805d027a018c09f808c8073049c0078357000200dc05e400b801e001c0058039000200b401d800f08c20004063803d00ea01140a3826f007e192c2e781c10bdd00fe007808f0ee6172201dc23b0d761792005c00700260004005803b0c961d4c2e7403b80160724007840108c205f424d8001046e0e1416d80cb06fa00ec184861309060ba4326403b834e25a2009c0010c6217343a9863e800f001c00980390f860a4c1ab80710be900e6011863e8027001c000866100261f0c35485e7113e181a009c00f0c5a16442f686290c6217340028925118e11a42334007800e002c00087c303a5001e007817d0936000411b862d0b221904314863100b2)) (q (ReplayFast.packedGroup 4 0xe00580030cb60014004800f001a0004314820d0122192c01b8401092a232c17b81f50972236c053890b06c207cc24580a10ca2125c1a2828b028205ca001c005001e024401b80010016100424a800d0a6a00441068979039207d400c80030d2a1aa418b825906c208643678345051606e419784ef127a0e62001c005001e0024000800b080200444bc820d03ea00640e48091006e003417b803506c219dc34083450005004631685910b721902000c00d05e20004008862b0b32197c33985e30015004600682f1000218ac48b86730022166432f800b1196242c46d82bb0a3614ac0f98645001e002424a81f50116029c04f816f020d003600580170026003400a82c9123618c406380d70b39005648d8640801b003c000800b002e05f432f85990c56005400d800d005a198c18488410bf6184c03c807502320ae40a3863511f607da00dc0010606001200bc01b002e002c00e820d0042008c2fb834b0be6007c2f74023800a031c13580770132222a010c00f000a000400580170252007410682470396006c04880cb006e008419e834106961a840d3839d070a25a2010c005001e02440948403003e184c325401f8012003c10688ef0252100424a824703b2090c0da8979110e07d40e48019013613a40b781b90a3a267c05c83290759) (q (ReplayFast.packedGroup 2 0x91c12080f7000a001c34a86350abe0ae423188410832097414f8996800f003c00081d5092a0904204824701ee24f40be802f0bc60bdc25c804102da001a002c00f0002075424a89ad0482102412380f7127a05f4017862d0c8200d417b80070971000e00682f10002002c00186070b1217cc16f80350bdd) (ReplayFast.packedGroup 0 0xd05e2003c001840902fa000424a800d0016075401789ad127a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469963 : (runProg 6 (evenMask 217) (s2469963,get4 s2469963 0) p2469963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h22 h28 h58 h60 h64 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469963 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1364 u25 25) u28 28) u155 155),(R u60 Z2652 60),Z3993⟩,⟨(R u7 Z339 7),Z1754,(R (R Z2881 u64 64) u184 184),Z4087⟩,⟨(R u7 Z723 7),Z2022,Z3353,(R u7 Z723 7)⟩,⟨Z973,(R u110 (R u106 Z2367 106) 110),Z3868,Z973⟩⟩,⟨⟨(R u65 Z66 65),Z1571,Z2683,(R Z4012 u22 22)⟩,⟨(R u14 Z451 14),(R Z1839 u164 164),(R u57 Z3013 57),Z4106⟩,⟨(R u14 Z770 14),(R u110 (R u106 Z2161 106) 110),Z3443,(R u14 Z770 14)⟩,⟨(R u93 Z1064 93),Z2418,Z3914,(R u93 Z1064 93)⟩⟩,⟨⟨Z155,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,(R Z4032 u90 90)⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),Z3211,Z4128⟩,⟨(R u1 Z814 1),(R u60 Z2229 60),Z3632,(R u1 Z814 1)⟩,⟨(R u71 Z1167 71),(R u57 Z2497 57),Z3935,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1659,Z2811,Z4066⟩,⟨Z598,(R u110 (R u101 Z1933 101) 110),Z3306,Z4156⟩,⟨Z909,(R u106 Z2262 106),Z3696,Z909⟩,⟨Z1209,Z2606,Z3954,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1444 u90 90) u91 91) u124 124),(R u60 Z2656 60),Z3998⟩,⟨(R u7 Z343 7),Z1765,(R u57 Z2920 57),Z4091⟩,⟨(R u71 Z740 71),Z2028,Z3373,(R u71 Z740 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2382,Z3899,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1579 u29 29),(R (R Z2699 u120 120) u124 124),(R (R Z4017 u90 90) u91 91)⟩,⟨(R u106 Z481 106),(R Z1843 u164 164),(R u57 Z3110 57),Z4112⟩,⟨(R u14 Z774 14),Z2188,Z3489,(R u14 Z774 14)⟩,⟨Z1125,Z2435,Z3918,Z1125⟩⟩,⟨⟨Z159,Z1637,Z2784,(R Z4037 u91 91)⟩,⟨(R (R Z569 u28 28) u140 140),(R u101 Z1895 101),(R (R Z3233 u64 64) u191 191),Z4141⟩,⟨Z866,(R u60 Z2233 60),Z3644,Z866⟩,⟨Z1177,Z2560,Z3940,Z1177⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1678 1) 37),Z2824,Z4071⟩,⟨(R u14 Z658 14),(R u110 (R u101 Z1940 101) 110),(R (R Z3316 u120 120) u124 124),Z4161⟩,⟨Z922,Z2276,Z3756,Z922⟩,⟨Z1220,(R Z2618 u179 179),Z3959,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1516 14),(R u60 Z2661 60),(R Z4003 u22 22)⟩,⟨(R u71 Z368 71),Z1791,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),(R Z4095 u120 120)⟩,⟨(R u71 Z749 71),Z2033,Z3385,(R u71 Z749 71)⟩,⟨Z1017,Z2389,(R Z3903 u90 90),Z1017⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1588,(R u101 Z2742 101),(R Z4022 u90 90)⟩,⟨Z499,Z1868,(R Z3129 u29 29),Z4118⟩,⟨Z778,(R Z2195 u171 171),Z3501,Z778⟩,⟨Z1129,(R (R Z2460 u64 64) u176 176),Z3925,Z1129⟩⟩,⟨⟨Z163,Z1651,Z2797,(R Z4042 u91 91)⟩,⟨Z573,(R u101 Z1901 101),(R (R Z3258 u123 123) u125 125),Z4146⟩,⟨Z879,(R u60 Z2243 60),Z3663,Z879⟩,⟨Z1191,(R (R Z2567 u58 58) u178 178),Z3945,Z1191⟩⟩,⟨⟨(R u71 Z322 71),Z1724,Z2850,(R Z4075 u120 120)⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R u37 (R u7 Z1971 7) 37),Z3321,(R (R (R u14 Z676 14) u46 46) u142 142)⟩,⟨Z935,(R (R Z2299 u46 46) u173 173),Z3817,Z935⟩,⟨Z1305,(R Z2643 u113 113),Z3984,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1559,Z2666,(R Z4007 u22 22)⟩,⟨Z440,Z1817,(R u60 (R u57 Z3003 57) 60),Z4101⟩,⟨(R u14 Z762 14),(R Z2061 u120 120),Z3424,(R u14 Z762 14)⟩,⟨Z1022,Z2404,Z3909,Z1022⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1608,Z2755,(R Z4027 u90 90)⟩,⟨Z515,(R u37 Z1879 37),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4122⟩,⟨Z803,(R (R Z2220 u105 105) u123 123),Z3551,Z803⟩,⟨(R u7 Z1143 7),(R u110 Z2475 110),Z3929,(R u7 Z1143 7)⟩⟩,⟨⟨Z183,(R Z1655 u94 94),Z2806,(R (R Z4046 u91 91) u120 120)⟩,⟨Z594,(R u37 Z1908 37),(R (R Z3263 u123 123) u125 125),Z4151⟩,⟨(R Z889 u22 22),Z2254,Z3670,(R Z889 u22 22)⟩,⟨Z1202,(R (R Z2591 u113 113) u122 122),Z3949,Z1202⟩⟩,⟨⟨(R u71 Z332 71),(R u106 Z1749 106),Z2862,Z4080⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),Z3327,(R u7 Z714 7)⟩,⟨(R (R Z964 u81 81) u91 91),(R u110 (R u106 Z2356 106) 110),Z3825,(R (R Z964 u81 81) u91 91)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2648,Z3988,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2653,Z3994⟩,⟨(R u7 Z340 7),(R u106 Z1755 106),(R (R Z2884 u64 64) u184 184),Z4088⟩,⟨(R u7 Z725 7),Z2023,Z3357,(R u7 Z725 7)⟩,⟨Z976,(R u110 Z2369 110),Z3871,Z976⟩⟩,⟨⟨(R u65 Z67 65),Z1572,Z2689,(R (R Z4013 u22 22) u120 120)⟩,⟨(R u14 Z452 14),(R Z1840 u164 164),(R u57 Z3014 57),Z4108⟩,⟨(R u14 Z771 14),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3445,(R u14 Z771 14)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2420,Z3915,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z156,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,(R Z4033 u90 90)⟩,⟨Z547,(R u101 Z1889 101),Z3226,Z4129⟩,⟨(R u1 Z821 1),Z2230,Z3633,(R u1 Z821 1)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),Z3936,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u37 (R u1 Z1666 1) 37),Z2813,Z4067⟩,⟨(R (R Z625 u5 5) u29 29),(R u110 (R u101 Z1936 101) 110),(R (R Z3311 u120 120) u124 124),Z4157⟩,⟨(R (R Z914 u81 81) u90 90),(R u106 Z2264 106),Z3752,(R (R Z914 u81 81) u90 90)⟩,⟨Z1210,Z2613,Z3955,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2657,(R (R Z3999 u22 22) u90 90)⟩,⟨(R u7 Z344 7),Z1773,(R u57 Z2923 57),Z4092⟩,⟨(R u71 Z742 71),Z2029,Z3380,(R u71 Z742 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2383,Z3900,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1581 93),Z2700,(R Z4019 u90 90)⟩,⟨(R (R (R Z487 u73 73) u78 78) u90 90),(R Z1844 u164 164),(R u57 Z3111 57),Z4113⟩,⟨Z775,(R Z2191 u171 171),Z3491,Z775⟩,⟨(R Z1126 u94 94),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3919,(R Z1126 u94 94)⟩⟩,⟨⟨Z160,Z1642,Z2786,(R Z4038 u91 91)⟩,⟨(R (R Z570 u28 28) u140 140),(R u101 Z1896 101),(R (R Z3234 u64 64) u191 191),Z4142⟩,⟨Z868,(R u60 Z2240 60),Z3645,Z868⟩,⟨Z1182,(R (R Z2562 u58 58) u178 178),(R Z3941 u22 22),Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1692 65) 101),Z2829,Z4072⟩,⟨(R u14 Z664 14),(R u101 Z1941 101),Z3317,(R Z4163 u120 120)⟩,⟨Z924,(R u37 Z2287 37),Z3811,Z924⟩,⟨Z1222,(R Z2619 u179 179),(R Z3980 u22 22),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u14 Z1519 14),(R u60 Z2662 60),(R Z4004 u22 22)⟩,⟨(R u71 Z370 71),Z1799,(R u60 (R u57 Z3000 57) 60),(R Z4096 u120 120)⟩,⟨Z758,Z2034,Z3386,Z758⟩,⟨Z1018,Z2392,(R Z3904 u90 90),Z1018⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1589,(R (R Z2748 u113 113) u125 125),(R Z4023 u90 90)⟩,⟨Z503,Z1869,Z3158,Z4119⟩,⟨Z790,(R (R Z2217 u105 105) u123 123),Z3505,Z790⟩,⟨(R u7 Z1135 7),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3926,(R u7 Z1135 7)⟩⟩,⟨⟨Z164,Z1652,Z2798,(R Z4043 u91 91)⟩,⟨Z579,(R u101 (R Z1904 u69 69) 101),(R (R Z3259 u123 123) u125 125),Z4147⟩,⟨Z880,(R u106 Z2250 106),Z3665,Z880⟩,⟨Z1199,Z2579,Z3946,Z1199⟩⟩,⟨⟨(R u71 Z327 71),Z1728,(R Z2855 u120 120),Z4077⟩,⟨Z705,(R u37 (R u7 Z1973 7) 37),Z3322,Z705⟩,⟨Z938,(R u110 (R u101 Z2304 101) 110),Z3820,Z938⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z3985,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1560,(R u60 Z2667 60),(R Z4009 u22 22)⟩,⟨(R u14 Z441 14),Z1818,(R u57 Z3010 57),Z4102⟩,⟨Z765,(R u57 Z2076 57),Z3425,Z765⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2408,Z3910,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1609,Z2758,(R Z4028 u90 90)⟩,⟨Z526,(R u37 Z1880 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4123⟩,⟨Z804,(R (R Z2222 u105 105) u123 123),Z3609,Z804⟩,⟨(R u7 Z1146 7),Z2486,Z3930,(R u7 Z1146 7)⟩⟩,⟨⟨Z184,(R Z1656 u94 94),Z2807,(R Z4048 u91 91)⟩,⟨Z595,(R u37 Z1909 37),Z3293,Z4152⟩,⟨Z902,Z2256,Z3689,Z902⟩,⟨(R Z1203 u22 22),(R (R Z2592 u113 113) u122 122),Z3950,(R Z1203 u22 22)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1750,Z2863,Z4081⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z3328,(R u7 Z716 7)⟩,⟨(R (R Z969 u81 81) u91 91),(R u110 Z2358 110),Z3854,(R (R Z969 u81 81) u91 91)⟩,⟨Z1358,(R u60 Z2649 60),Z3989,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1437,Z2654,(R Z3995 u120 120)⟩,⟨(R u7 Z341 7),(R u106 Z1758 106),(R (R Z2885 u64 64) u184 184),Z4089⟩,⟨(R Z728 u143 143),Z2025,Z3359,(R Z728 u143 143)⟩,⟨Z982,(R u110 (R u106 Z2372 106) 110),Z3895,Z982⟩⟩,⟨⟨(R u65 Z68 65),(R Z1574 u29 29),(R (R Z2694 u120 120) u124 124),(R Z4015 u22 22)⟩,⟨Z454,(R Z1841 u164 164),(R u57 Z3015 57),Z4109⟩,⟨(R u14 Z772 14),Z2170,Z3446,(R u14 Z772 14)⟩,⟨(R Z1123 u94 94),Z2427,Z3916,(R Z1123 u94 94)⟩⟩,⟨⟨Z157,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2776 u22 22),(R Z4035 u91 91)⟩,⟨Z548,(R u101 Z1891 101),Z3231,Z4130⟩,⟨(R (R Z833 u25 25) u145 145),(R u60 Z2231 60),Z3635,(R (R Z833 u25 25) u145 145)⟩,⟨(R u71 Z1174 71),(R u57 Z2503 57),Z3937,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u1 Z1672 1) 37),Z2815,Z4068⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R u101 Z1938 101),(R (R Z3312 u120 120) u124 124),(R Z4158 u120 120)⟩,⟨Z917,Z2267,Z3753,Z917⟩,⟨Z1213,(R Z2615 u179 179),(R Z3956 u120 120),Z1213⟩⟩⟩,⟨⟨⟨Z35,(R u14 Z1512 14),(R u60 Z2658 60),(R (R Z4000 u22 22) u91 91)⟩,⟨(R u71 Z361 71),Z1787,(R u57 Z2924 57),Z4093⟩,⟨(R u71 Z746 71),Z2030,Z3382,(R u71 Z746 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2385,(R Z3901 u22 22),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R u93 Z1582 93),(R u37 Z2703 37),(R Z4020 u90 90)⟩,⟨Z493,Z1866,(R u57 Z3116 57),Z4116⟩,⟨Z776,(R Z2193 u171 171),Z3495,Z776⟩,⟨(R Z1127 u94 94),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3920,(R Z1127 u94 94)⟩⟩,⟨⟨Z161,Z1649,Z2788,(R Z4039 u91 91)⟩,⟨(R (R Z571 u28 28) u140 140),(R u101 Z1898 101),(R (R Z3235 u64 64) u191 191),(R Z4143 u120 120)⟩,⟨Z873,Z2241,Z3651,Z873⟩,⟨Z1187,(R (R Z2563 u58 58) u178 178),(R Z3942 u90 90),Z1187⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u65 Z1698 65) 101),Z2843,Z4073⟩,⟨(R (R (R u14 Z674 14) u46 46) u142 142),Z1958,Z3318,(R Z4164 u120 120)⟩,⟨Z926,(R u37 Z2290 37),Z3813,Z926⟩,⟨Z1225,(R (R Z2641 u113 113) u123 123),(R Z3981 u90 90),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1553,(R u60 Z2664 60),(R Z4005 u22 22)⟩,⟨(R u1 Z389 1),Z1813,(R u60 (R u57 Z3001 57) 60),Z4099⟩,⟨(R u14 Z759 14),Z2055,Z3388,(R u14 Z759 14)⟩,⟨Z1019,Z2394,(R Z3905 u91 91),Z1019⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1595 93),Z2753,(R Z4024 u90 90)⟩,⟨Z509,Z1870,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4120⟩,⟨Z794,(R Z2218 u105 105),Z3519,Z794⟩,⟨(R u7 Z1137 7),(R u110 Z2465 110),Z3927,(R u7 Z1137 7)⟩⟩,⟨⟨Z181,(R Z1653 u94 94),Z2799,(R Z4044 u91 91)⟩,⟨Z583,Z1905,(R (R Z3260 u123 123) u125 125),Z4148⟩,⟨Z884,(R u106 Z2251 106),Z3666,Z884⟩,⟨Z1200,(R (R Z2588 u113 113) u122 122),Z3947,Z1200⟩⟩,⟨⟨(R u71 Z330 71),(R Z1734 u42 42),(R Z2856 u120 120),Z4078⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1974 7) 37),Z3323,(R u7 Z710 7)⟩,⟨Z940,(R u110 (R u101 Z2311 101) 110),Z3823,Z940⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z3986,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,Z2676,(R Z4010 u22 22)⟩,⟨Z443,Z1822,(R u57 Z3011 57),Z4103⟩,⟨Z768,(R u57 Z2080 57),Z3427,Z768⟩,⟨(R u93 Z1051 93),Z2409,Z3912,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1614,Z2764,(R Z4029 u90 90)⟩,⟨(R (R Z540 u73 73) u91 91),(R u37 Z1882 37),(R u110 Z3198 110),(R Z4124 u120 120)⟩,⟨(R Z806 u78 78),Z2223,Z3610,(R Z806 u78 78)⟩,⟨(R u7 Z1148 7),(R u57 Z2490 57),(R Z3931 u120 120),(R u7 Z1148 7)⟩⟩,⟨⟨Z187,Z1657,Z2808,(R Z4049 u91 91)⟩,⟨Z596,(R u37 Z1911 37),Z3294,Z4153⟩,⟨Z903,Z2258,Z3690,Z903⟩,⟨(R Z1205 u22 22),(R Z2593 u122 122),Z3952,(R Z1205 u22 22)⟩⟩,⟨⟨Z334,(R u106 Z1752 106),Z2875,Z4082⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z2000 71) 101),Z3351,(R u7 Z719 7)⟩,⟨Z970,(R u110 (R u106 Z2361 106) 110),Z3866,Z970⟩,⟨(R (R (R Z1362 u25 25) u28 28) u155 155),Z2650,Z3991,(R (R (R Z1362 u25 25) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1442 u90 90) u91 91) u124 124),(R u60 Z2655 60),Z3997⟩,⟨(R u7 Z342 7),Z1761,(R u57 Z2919 57),Z4090⟩,⟨(R u71 Z736 71),Z2026,Z3372,(R u71 Z736 71)⟩,⟨(R (R Z992 u28 28) u148 148),(R u110 (R Z2379 u78 78) 110),Z3896,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1577 u29 29),(R (R Z2698 u120 120) u124 124),(R Z4016 u22 22)⟩,⟨(R u14 Z457 14),(R Z1842 u164 164),(R u57 Z3106 57),(R Z4110 u120 120)⟩,⟨(R u14 Z773 14),Z2185,Z3488,(R u14 Z773 14)⟩,⟨(R Z1124 u94 94),Z2432,Z3917,(R Z1124 u94 94)⟩⟩,⟨⟨Z158,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2778 u22 22),(R Z4036 u91 91)⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1892 101),(R (R Z3232 u64 64) u191 191),Z4131⟩,⟨Z864,Z2232,Z3641,Z864⟩,⟨(R u71 Z1175 71),Z2541,Z3938,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u1 Z1677 1) 37),Z2817,Z4069⟩,⟨(R u14 Z655 14),(R u110 (R u101 Z1939 101) 110),(R (R Z3315 u120 120) u124 124),Z4160⟩,⟨Z919,(R Z2274 u124 124),Z3754,Z919⟩,⟨Z1219,(R Z2616 u179 179),Z3958,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1513,Z2660,(R Z4002 u22 22)⟩,⟨(R u71 Z364 71),Z1788,(R u57 Z2926 57),Z4094⟩,⟨(R u71 Z748 71),Z2031,Z3384,(R u71 Z748 71)⟩,⟨Z1012,Z2388,(R Z3902 u22 22),Z1012⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1583 93),(R u101 Z2729 101),(R Z4021 u90 90)⟩,⟨Z496,Z1867,(R u57 Z3117 57),Z4117⟩,⟨Z777,(R Z2194 u171 171),Z3500,Z777⟩,⟨(R Z1128 u94 94),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3924,(R Z1128 u94 94)⟩⟩,⟨⟨Z162,Z1650,Z2796,(R Z4040 u91 91)⟩,⟨(R (R Z572 u28 28) u140 140),(R u101 Z1899 101),(R (R Z3236 u64 64) u191 191),Z4145⟩,⟨Z878,(R u60 Z2242 60),Z3661,Z878⟩,⟨Z1189,(R (R Z2565 u58 58) u178 178),(R Z3943 u91 91),Z1189⟩⟩,⟨⟨(R u71 Z320 71),Z1712,Z2845,Z4074⟩,⟨(R (R (R u14 Z675 14) u46 46) u142 142),(R u37 (R u7 Z1962 7) 37),Z3319,Z4167⟩,⟨Z932,(R u37 Z2291 37),Z3816,Z932⟩,⟨(R Z1231 u120 120),(R (R Z2642 u113 113) u123 123),(R Z3982 u91 91),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1558,(R u60 Z2665 60),(R Z4006 u22 22)⟩,⟨(R u1 Z398 1),Z1814,(R u60 (R u57 Z3002 57) 60),Z4100⟩,⟨(R u14 Z761 14),(R Z2060 u120 120),Z3390,(R u14 Z761 14)⟩,⟨Z1021,Z2398,(R Z3906 u91 91),Z1021⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1606,Z2754,(R Z4026 u90 90)⟩,⟨Z512,(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4121⟩,⟨Z801,(R (R Z2219 u105 105) u123 123),Z3545,Z801⟩,⟨(R u7 Z1139 7),Z2471,Z3928,(R u7 Z1139 7)⟩⟩,⟨⟨Z182,(R Z1654 u94 94),(R Z2800 u120 120),(R Z4045 u91 91)⟩,⟨Z593,(R u37 Z1906 37),(R Z3262 u123 123),(R Z4149 u120 120)⟩,⟨(R Z887 u22 22),(R u106 Z2253 106),Z3668,(R Z887 u22 22)⟩,⟨Z1201,(R (R Z2589 u113 113) u122 122),Z3948,Z1201⟩⟩,⟨⟨(R u71 Z331 71),(R Z1737 u42 42),(R Z2857 u120 120),Z4079⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1988 71) 101),Z3324,(R u7 Z713 7)⟩,⟨Z950,(R u101 Z2317 101),Z3824,Z950⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2647,Z3987,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1563,Z2677,(R Z4011 u22 22)⟩,⟨(R u14 Z446 14),Z1825,(R u57 Z3012 57),Z4104⟩,⟨(R u14 Z769 14),(R u110 (R u106 Z2154 106) 110),Z3430,(R u14 Z769 14)⟩,⟨(R u93 Z1058 93),Z2414,Z3913,(R u93 Z1058 93)⟩⟩,⟨⟨Z141,Z1620,Z2765,(R (R Z4030 u90 90) u120 120)⟩,⟨(R (R Z545 u73 73) u91 91),(R u37 Z1883 37),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4125 u120 120)⟩,⟨(R Z808 u78 78),Z2228,Z3613,(R Z808 u78 78)⟩,⟨(R u7 Z1149 7),(R u57 Z2493 57),(R Z3932 u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨Z247,(R Z1658 u94 94),Z2810,Z4065⟩,⟨Z597,(R u101 Z1932 101),Z3300,(R Z4154 u120 120)⟩,⟨Z906,(R u106 Z2260 106),Z3691,Z906⟩,⟨(R Z1206 u22 22),Z2594,Z3953,(R Z1206 u22 22)⟩⟩,⟨⟨(R u7 Z335 7),(R u106 Z1753 106),(R (R Z2880 u64 64) u184 184),Z4083⟩,⟨(R u7 Z722 7),Z2011,Z3352,(R u7 Z722 7)⟩,⟨Z971,(R u110 (R u106 Z2366 106) 110),Z3867,Z971⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),Z2651,Z3992,(R (R (R Z1363 u25 25) u28 28) u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469963 ok2469963)
