import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2076677 : Store4 := (node (node (node (node (node (lf 286725) (lf 26941189365801) (lf 16040943787) (lf 286725)) (node (lf 1677893651) (lf 35738356244535) (lf 141304358772929) (lf 1677893651)) (node (lf 121506572181645) (lf 7969930299079227113608) (lf 1245208) (lf 121506572181645)) (node (lf 94569074278532) (lf 6510321755) (lf 94569074278532) (lf 94569074278532))) (node (node (lf 11074183301) (lf 106114751766673) (lf 17114718383) (lf 11074183301)) (node (lf 47832446984211) (lf 140200686117051) (lf 3211535) (lf 47832446984211)) (node (lf 14966595743) (lf 13758931085) (lf 1753174) (lf 14966595743)) (node (lf 216195324652584968) (lf 69825364451415) (lf 216195324652584968) (lf 216195324652584968))) (node (node (lf 110512261243017) (lf 409620) (lf 974935) (lf 110512261243017)) (node (lf 396334361072549908) (lf 4362584112) (lf 3211559) (lf 396334361072549908)) (node (lf 88521357631641) (lf 4353854988144777773126) (lf 88521357631641) (lf 88521357631641)) (node (lf 102815948431523) (lf 9445746397716005191888) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 2214731785) (lf 106115288604825) (lf 8188166236) (lf 2214731785)) (node (lf 87421711769747) (lf 178125984538628) (lf 3178845) (lf 87421711769747)) (node (lf 2617548835) (lf 5973286937) (lf 2617548835) (lf 2617548835)) (node (lf 1433647) (lf 127558852591782) (lf 1433647) (lf 1433647)))) (node (node (node (lf 1335443) (lf 26941055115281) (lf 7315497005) (lf 1335443)) (node (lf 1946329093) (lf 35738356211759) (lf 3195139) (lf 1946329093)) (node (lf 8117414155484147122316) (lf 745549) (lf 100067101294636) (lf 8117414155484147122316)) (node (lf 56628540153895) (lf 6510321693) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 12953460905) (lf 1153051262549885104) (lf 40133852274697)) (node (lf 10256777044239291965458) (lf 140200686117039) (lf 3326223) (lf 10256777044239291965458)) (node (lf 14966841503) (lf 53331750395921) (lf 2080894) (lf 14966841503)) (node (lf 468400752277356552) (lf 140202833862871) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 86321394720901) (lf 531458844581576742) (lf 8523800631) (lf 86321394720901)) (node (lf 88520954929289) (lf 106115691389105) (lf 3277119) (lf 88520954929289)) (node (lf 123705863954585) (lf 122610110881991) (lf 123705863954585) (lf 123705863954585)) (node (lf 59926672416811) (lf 7181492323) (lf 59926672416811) (lf 59926672416811))) (node (node (lf 5436219409) (lf 104466222637226) (lf 2089087) (lf 5436219409)) (node (lf 981871590655615122) (lf 1630279) (lf 3318163) (lf 981871590655615122)) (node (lf 93469629776035) (lf 123709622509769) (lf 93469629776035) (lf 93469629776035)) (node (lf 7449485359) (lf 57731273269289) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 1957999) (lf 2483101701)) (node (lf 10537312403) (lf 69823350956063) (lf 3285391) (lf 10537312403)) (node (lf 4228128799) (lf 15705260236) (lf 117659958689846) (lf 4228128799)) (node (lf 100616656707747) (lf 14832853149) (lf 100616656707747) (lf 100616656707747))) (node (node (lf 9740205143287027277828) (lf 483379) (lf 1007699) (lf 9740205143287027277828)) (node (lf 100615985488019) (lf 140200551866551) (lf 3277079) (lf 100615985488019)) (node (lf 53330676293663) (lf 15101206729) (lf 53330676293663) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 1144037465621479582) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 112711552966797) (lf 855785096552431766) (lf 1040507) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 141300197695649) (lf 3227975) (lf 7969714099905612644488)) (node (lf 123705863938201) (lf 122060220711062) (lf 123705863938201) (lf 123705863938201)) (node (lf 97318390292645) (lf 4353927054535982596166) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 7674638256168252833928) (lf 106115557187757) (lf 572024230268092478) (lf 7674638256168252833928)) (node (lf 18143888236565) (lf 127008023060679) (lf 3285391) (lf 18143888236565)) (node (lf 3020202019) (lf 15101272217) (lf 3020202019) (lf 3020202019)) (node (lf 7449468967) (lf 15638012073) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 11879702697) (lf 16040943847) (lf 10000343173)) (node (lf 1237015) (lf 96114251522628260181950494) (lf 3178761) (lf 1237015)) (node (lf 4228112407) (lf 7315497029) (lf 1572928) (lf 4228112407)) (node (lf 127005875298467) (lf 1826911) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 110511187370117) (lf 3691405347) (lf 679987) (lf 110511187370117)) (node (lf 963870386419851410) (lf 140200551833759) (lf 3326235) (lf 963870386419851410)) (node (lf 35736342700049) (lf 5839151123) (lf 35736342700049) (lf 35736342700049)) (node (lf 32438613270563) (lf 436900847076114464) (lf 32438613270563) (lf 32438613270563))) (node (node (lf 1433745) (lf 855785096552431766) (lf 8523833451) (lf 1433745)) (node (lf 7969822190145161560200) (lf 9445602264933595545760) (lf 3244363) (lf 7969822190145161560200)) (node (lf 106113677861009) (lf 5973401673) (lf 106113677861009) (lf 106113677861009)) (node (lf 6936768500368374268044) (lf 4353927053985891008550) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 1812127763) (lf 105565801365676) (lf 140754602934462) (lf 1812127763)) (node (lf 144131132739452940) (lf 1646665) (lf 3219847) (lf 144131132739452940)) (node (lf 3020201989) (lf 6241869851) (lf 3020201989) (lf 3020201989)) (node (lf 12819226791) (lf 7315742763) (lf 12819226791) (lf 12819226791))))) (node (node (node (node (lf 286739) (lf 35737416622125) (lf 130857723322538) (lf 286739)) (node (lf 1946329107) (lf 35738356244527) (lf 17248821441) (lf 1946329107)) (node (lf 8117288054694580748428) (lf 8560262138234951729288) (lf 117658213859356) (lf 8117288054694580748428)) (node (lf 1368103) (lf 6241869853) (lf 1368103) (lf 1368103))) (node (node (lf 13221798021) (lf 12953460909) (lf 17248886993) (lf 13221798021)) (node (lf 47832447049751) (lf 106115691372719) (lf 3244303) (lf 47832447049751)) (node (lf 10671579287) (lf 14832738445) (lf 139652339056726) (lf 10671579287)) (node (lf 468400752277372964) (lf 69825364418591) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 900803498022609028) (lf 3355738132) (lf 974903) (lf 900803498022609028)) (node (lf 396334361072549896) (lf 4362584096) (lf 3309863) (lf 396334361072549896)) (node (lf 106113677910173) (lf 4353854988144777773078) (lf 106113677910173) (lf 106113677910173)) (node (lf 129205167038635) (lf 8302034753247350751392) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 3288473609) (lf 549473243359494186) (lf 999532) (lf 3288473609)) (node (lf 102815008792731) (lf 13758963909) (lf 3277149) (lf 102815008792731)) (node (lf 2885984291) (lf 15101272279) (lf 2885984291) (lf 2885984291)) (node (lf 3288719403) (lf 1908841) (lf 3288719403) (lf 3288719403)))) (node (node (node (lf 10872832132) (lf 35737416605713) (lf 1639370194860736556) (lf 10872832132)) (node (lf 10182728842672787832836) (lf 35738356211743) (lf 3227907) (lf 10182728842672787832836)) (node (lf 8117414157133615890572) (lf 876635) (lf 117659287601196) (lf 8117414157133615890572)) (node (lf 56628540137507) (lf 6241755165) (lf 56628540137507) (lf 56628540137507))) (node (node (lf 40134926016521) (lf 11879653521) (lf 1007735) (lf 40134926016521)) (node (lf 100615582834835) (lf 140200686117023) (lf 3178773) (lf 100615582834835)) (node (lf 1318945) (lf 1513254010118275088) (lf 1318945) (lf 1318945)) (node (lf 128104984289445) (lf 140202833862815) (lf 128104984289445) (lf 128104984289445))) (node (node (lf 95117487743109) (lf 531458844581576726) (lf 7986798679) (lf 95117487743109)) (node (lf 119307817394327) (lf 141300197744817) (lf 3350935) (lf 119307817394327)) (node (lf 123708011454623) (lf 122060287959238) (lf 123708011454623) (lf 123708011454623)) (node (lf 59926403964965) (lf 6913024035) (lf 59926403964965) (lf 59926403964965))) (node (node (lf 10805715085) (lf 104466222637210) (lf 572024230805094494) (lf 10805715085)) (node (lf 981886983952629915) (lf 56630687899719) (lf 3178861) (lf 981886983952629915)) (node (lf 1351717) (lf 123709622509721) (lf 1351717) (lf 1351717)) (node (lf 4228243499) (lf 7047028777) (lf 4228243499) (lf 4228243499)))) (node (node (node (lf 2483200005) (lf 106114751783085) (lf 69826438291503) (lf 2483200005)) (node (lf 10537345173) (lf 69823216705591) (lf 3293443) (lf 10537345173)) (node (lf 6375612447) (lf 6241787981) (lf 123157516910646) (lf 6375612447)) (node (lf 127004935774371) (lf 15101305037) (lf 127004935774371) (lf 127004935774371))) (node (node (lf 9740205152083120300036) (lf 417827) (lf 1007667) (lf 9740205152083120300036)) (node (lf 118209782145171) (lf 140200551866543) (lf 3326231) (lf 118209782145171)) (node (lf 35736342732825) (lf 14027399313) (lf 35736342732825) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 1843297) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 918828892453707908) (lf 104465954168998) (lf 1007723) (lf 918828892453707908)) (node (lf 7969822190145161576596) (lf 141300197630113) (lf 3342663) (lf 7969822190145161576596)) (node (lf 106113677893777) (lf 1777753) (lf 106113677893777) (lf 106113677893777)) (node (lf 103915460059301) (lf 4353927054535982596134) (lf 103915460059301) (lf 103915460059301))) (node (node (lf 1204243) (lf 106115557187741) (lf 572022031244836926) (lf 1204243)) (node (lf 51129505521691) (lf 14362935495) (lf 3342703) (lf 51129505521691)) (node (lf 3020234789) (lf 14564270233) (lf 3020234789) (lf 3020234789)) (node (lf 7449600047) (lf 1925227) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 12953460911) (lf 17114718443) (lf 11074084997)) (node (lf 30238247673875) (lf 106115691405495) (lf 3211529) (lf 30238247673875)) (node (lf 6375858207) (lf 7315628109) (lf 123158724870216) (lf 6375858207)) (node (lf 1384489) (lf 69825498701911) (lf 1384489) (lf 1384489))) (node (node (lf 92919001391241) (lf 3691405331) (lf 549504032302579762) (lf 92919001391241)) (node (lf 1253401) (lf 9371810785588483047582) (lf 3178785) (lf 1253401)) (node (lf 53330676293657) (lf 120960776175764) (lf 53330676293657) (lf 53330676293657)) (node (lf 58827831877675) (lf 436900846807679008) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 11678236816) (lf 106115288719529) (lf 8523833435) (lf 11678236816)) (node (lf 1269787) (lf 9445602264933595480224) (lf 3260747) (lf 1269787)) (node (lf 123705863905425) (lf 5973401625) (lf 123705863905425) (lf 123705863905425)) (node (lf 8707709976289488486564) (lf 130857454854342) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 10403111059) (lf 103916332482716) (lf 140203706269886) (lf 10403111059)) (node (lf 414348759850450956) (lf 3837319128084159971396) (lf 109961363914776) (lf 414348759850450956)) (node (lf 10773096719422698307588) (lf 6376087579) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040452263) (lf 7449960491) (lf 16040452263) (lf 16040452263))))) (node (node (node (node (lf 141839281831940) (lf 35737416622121) (lf 1941613) (lf 141839281831940)) (node (lf 1946361877) (lf 35738356244511) (lf 3162371) (lf 1946361877)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 1277980) (lf 8117414157133615939732)) (node (lf 30239321546787) (lf 6510321741) (lf 30239321546787) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 11879686289) (lf 1153052362329948336) (lf 40133852209157)) (node (lf 10256632915856673923090) (lf 106115691372703) (lf 3260687) (lf 10256632915856673923090)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 1835104) (lf 12819095707)) (node (lf 468396903785332744) (lf 12913288357932669026334) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 900812294115631236) (lf 294932) (lf 8523800679) (lf 900812294115631236)) (node (lf 396334361072533512) (lf 4362469408) (lf 3309867) (lf 396334361072533512)) (node (lf 123705863954589) (lf 4353827965996922093590) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 9445746397716005191840) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 5435957257) (lf 549473243359494170) (lf 999516) (lf 5435957257)) (node (lf 102814874558611) (lf 13490495621) (lf 3342685) (lf 102814874558611)) (node (lf 6644080675) (lf 14564384969) (lf 6644080675) (lf 6644080675)) (node (lf 3288719399) (lf 7047274569) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 872488965) (lf 35737416572945) (lf 15906726061) (lf 872488965)) (node (lf 86321931657363) (lf 69823350956087) (lf 3252619) (lf 86321931657363)) (node (lf 2214846491) (lf 181426532859980) (lf 123156845821996) (lf 2214846491)) (node (lf 10846928735012546469922) (lf 12839366271999406604316) (lf 10846928735012546469922) (lf 10846928735012546469922))) (node (node (lf 40134926082057) (lf 12953460881) (lf 974899) (lf 40134926082057)) (node (lf 100615985504407) (lf 105015911309487) (lf 3195157) (lf 100615985504407)) (node (lf 35736342749213) (lf 15101206733) (lf 35736342749213) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 140202699612375) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 531454995955236886) (lf 7986798647) (lf 95118293082253)) (node (lf 119307280507017) (lf 141300197744801) (lf 3227973) (lf 119307280507017)) (node (lf 88521223381137) (lf 122060287959190) (lf 88521223381137) (lf 88521223381137)) (node (lf 216197523944275980) (lf 1892455) (lf 216197523944275980) (lf 216197523944275980))) (node (node (lf 10805715081) (lf 855787295844155546) (lf 572024230805094462) (lf 10805715081)) (node (lf 981886983952621714) (lf 179226167279687) (lf 3211631) (lf 981886983952621714)) (node (lf 24741763391523) (lf 119311441666201) (lf 24741763391523) (lf 24741763391523)) (node (lf 7449468971) (lf 15638257865) (lf 7449468971) (lf 7449468971)))) (node (node (node (lf 4630683653) (lf 11879702701) (lf 1648378493627318318) (lf 4630683653)) (node (lf 10268876933) (lf 69823216705583) (lf 3326211) (lf 10268876933)) (node (lf 2080595991) (lf 7315529805) (lf 1490998) (lf 2080595991)) (node (lf 100617059377319) (lf 15101304989) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 417811) (lf 811091) (lf 92918464454789)) (node (lf 118209782210711) (lf 140200551866527) (lf 3195163) (lf 118209782210711)) (node (lf 35736342732817) (lf 15101206673) (lf 35736342732817) (lf 35736342732817)) (node (lf 8560118009301034107016) (lf 436900847076180048) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 148437157003280) (lf 104465954168982) (lf 1007707) (lf 148437157003280)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 3162443) (lf 7969822186296669536392)) (node (lf 123705863938193) (lf 6510288983) (lf 123705863938193) (lf 123705863938193)) (node (lf 130303739125925) (lf 4353900032388126785574) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 1543675923) (lf 103916399599773) (lf 140754603065566) (lf 1543675923)) (node (lf 51129237069845) (lf 15436677319) (lf 3252619) (lf 51129237069845)) (node (lf 24741763391493) (lf 123709622395033) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819226795) (lf 7449976939) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 10000375941) (lf 106114751766697) (lf 17114718439) (lf 10000375941)) (node (lf 30238650343447) (lf 106115691405487) (lf 3195149) (lf 30238650343447)) (node (lf 10805829783) (lf 7315496973) (lf 1638472) (lf 10805829783)) (node (lf 26940786663461) (lf 53332690001951) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 110511187435657) (lf 3959840803) (lf 1040503) (lf 110511187435657)) (node (lf 48930482233367) (lf 1581121) (lf 3178789) (lf 48930482233367)) (node (lf 53330676293649) (lf 1761367) (lf 53330676293649) (lf 53330676293649)) (node (lf 10994736874783114616866) (lf 436899747296051232) (lf 10994736874783114616866) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 106115288719513) (lf 8523833403) (lf 1187857)) (node (lf 10404368998033204142098) (lf 9445602264933327044768) (lf 3342667) (lf 10404368998033204142098)) (node (lf 123708011454617) (lf 6510288969) (lf 123708011454617) (lf 123708011454617)) (node (lf 8707709976289488486540) (lf 130857454854310) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 84672462880915) (lf 105565801250972) (lf 17249067233) (lf 84672462880915)) (node (lf 88521223397517) (lf 3837319124235667931144) (lf 117657945423896) (lf 88521223397517)) (node (lf 95119098552483) (lf 14967070875) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040583343) (lf 16040960235) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 7315742765) (lf 1204357)) (node (lf 1677893637) (lf 69823350956091) (lf 3187075) (lf 1677893637)) (node (lf 8117414157133615939724) (lf 8560262142083443753096) (lf 1376296) (lf 8117414157133615939724)) (node (lf 30239724216359) (lf 53332555702301) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 40134925950981) (lf 106114751733905) (lf 1153052362061512880) (lf 40134925950981)) (node (lf 10256777031044749778962) (lf 140200686117047) (lf 3293455) (lf 10256777031044749778962)) (node (lf 14966579355) (lf 53331750395977) (lf 1884262) (lf 14966579355)) (node (lf 468400752277372936) (lf 140202833862875) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 9887797112474236461060) (lf 1499191) (lf 8523800663) (lf 9887797112474236461060)) (node (lf 84122774184073) (lf 141300197744829) (lf 3178801) (lf 84122774184073)) (node (lf 106113677910169) (lf 4353854988144777674774) (lf 106113677910169) (lf 106113677910169)) (node (lf 1417261) (lf 9445746396616225063072) (lf 1417261) (lf 1417261))) (node (node (lf 3288604689) (lf 549471593488007194) (lf 884828) (lf 3288604689)) (node (lf 120409073885339) (lf 112163609419908) (lf 3277151) (lf 120409073885339)) (node (lf 11208532131) (lf 14564384921) (lf 11208532131) (lf 11208532131)) (node (lf 4228259887) (lf 7047274537) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 11215841098488869093392) (lf 15906480301) (lf 1409359877)) (node (lf 10268876947) (lf 69823350956079) (lf 3260675) (lf 10268876947)) (node (lf 2214846487) (lf 1794253) (lf 1409068) (lf 2214846487)) (node (lf 10847144907794660253730) (lf 15101305051) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 9740061028098951421956) (lf 450611) (lf 1007715) (lf 9740061028098951421956)) (node (lf 118209782161559) (lf 105015911309471) (lf 3211543) (lf 118209782161559)) (node (lf 35736342749209) (lf 14027432081) (lf 35736342749209) (lf 35736342749209)) (node (lf 8560118009301034123428) (lf 140202699579551) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 95118293049477) (lf 105015642742935) (lf 7986667575) (lf 95118293049477)) (node (lf 6789122479188201341064) (lf 141300197728433) (lf 3211591) (lf 6789122479188201341064)) (node (lf 106113677893785) (lf 118761685827734) (lf 106113677893785) (lf 106113677893785)) (node (lf 486415151055323172) (lf 61029808136231) (lf 486415151055323172) (lf 486415151055323172))) (node (node (lf 14026940553) (lf 103366643761306) (lf 572024230804963390) (lf 14026940553)) (node (lf 1286173) (lf 179227241021511) (lf 3244399) (lf 1286173)) (node (lf 2751766563) (lf 15101272265) (lf 2751766563) (lf 2751766563)) (node (lf 4228243495) (lf 15638257833) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 1648386740300103726) (lf 4630814725)) (node (lf 10537312389) (lf 69823216705567) (lf 3350935) (lf 10537312389)) (node (lf 4228112411) (lf 6241755205) (lf 1523770) (lf 4228112411)) (node (lf 127005875314855) (lf 14832738461) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 92919001325701) (lf 3959873587) (lf 811059) (lf 92919001325701)) (node (lf 963857191877664914) (lf 140200551833775) (lf 3244315) (lf 963857191877664914)) (node (lf 53330676293661) (lf 6107619411) (lf 53330676293661) (lf 53330676293661)) (node (lf 1400875) (lf 436900847076180000) (lf 1400875) (lf 1400875))) (node (node (lf 1302673) (lf 101167352037526) (lf 1007675) (lf 1302673)) (node (lf 7969822190145161576584) (lf 9445602264933595545776) (lf 3195211) (lf 7969822190145161576584)) (node (lf 123708011454621) (lf 53332287348761) (lf 123708011454621) (lf 123708011454621)) (node (lf 130303739076749) (lf 4353927054535982366758) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 1812111379) (lf 106115557073053) (lf 140754603065534) (lf 1812111379)) (node (lf 51129505521685) (lf 15436792007) (lf 3187075) (lf 51129505521685)) (node (lf 2751766533) (lf 6376104027) (lf 2751766533) (lf 2751766533)) (node (lf 16040452267) (lf 7315742819) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 13221601413) (lf 11879686313) (lf 16040911023) (lf 13221601413)) (node (lf 47832447000599) (lf 106115691405471) (lf 3162383) (lf 47832447000599)) (node (lf 12819112095) (lf 14027432133) (lf 123159664394326) (lf 12819112095)) (node (lf 26940786647049) (lf 69825498701855) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 110512261177481) (lf 409636) (lf 974951) (lf 110512261177481)) (node (lf 144128933447761928) (lf 35738356162593) (lf 3195173) (lf 144128933447761928)) (node (lf 87046200935750735069642768) (lf 52232641470487) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102816082665643) (lf 123710025212113) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 3288473613) (lf 101717107875993) (lf 8255266875) (lf 3288473613)) (node (lf 10404369013426501148690) (lf 9445602263833815416992) (lf 3178833) (lf 10404369013426501148690)) (node (lf 123708011454609) (lf 6510288921) (lf 123708011454609) (lf 123708011454609)) (node (lf 8707709976289488437388) (lf 1071984270166769830) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 1220629) (lf 1564735) (lf 17249067201) (lf 1220629)) (node (lf 121506840682651) (lf 3837319128084159954952) (lf 123155503644696) (lf 121506840682651)) (node (lf 95119098552453) (lf 1810525) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450033) (lf 15906726059) (lf 1450033) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def p2076677 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f61aa835f09f9 0x14ae1a184390495 0x6241e984370491 0xfbc0cb81b28a5b) (w 0x127c27b84c68a5f 0x118a298c055041e 0x125c24a453388ae 0x13d426c4495800a)) (q (w 0x14d6002830d0916 0x8fa29bc22f0481 0x123424545398462 0x1282246c0050917) (w 0x1402a848909f2 0x14f609b82c28a77 0x90229fc13b0585 0x113429645418462))) (q (q (w 0x150e0c482488a5b 0x12a22a2c173047d 0x119a24bc055092e 0x932254c40506fe) (w 0x10de22683d3086e 0xcc24f84f70931 0x51c16e403380aa 0x6241e945478452)) (q (w 0x152e06d82648a93 0xc3425084f909ad 0x49c074454d80aa 0x154611484268a9f) (w 0x14640aec15d0a49 0xdcc04780d48aa7 0x12bc27c84b48aab 0x16a06fc0df095f)))) (q (q (q (w 0x6540d944b5842e 0xa8c1284557842e 0x156e08f805a8ab3 0x16a2acc1950ab1) (w 0x8bc124429f853e 0x11da2afc4430abb 0x64412b4561854e 0x159622b84648ac7)) (q (w 0x16a0d8c1970361 0x65402d456783ea 0x15ae14d82548ad3 0x15b60d981670369) (w 0x159a2b7c2b104a9 0x47e135826f023e 0xa7a2b3c39b08dd 0x704137429f853a))) (q (q (w 0xacc15a805a8ae3 0x15d615682688ae7 0x15d22bbc0e500f9 0xabc1354575837e) (w 0xabe2ba805b01c6 0x92a2bcc43308c9 0xaba2bdc4490526 0x10cc237457d809a)) (q (w 0x1174131457f885a 0x11cc21584708b03 0xbf403282fa88e3 0x11ce228846285fb) (w 0x121e24384d50619 0x86e116821b00b5 0xc0a2c1c19707b9 0xf8201cc03905ca))))) (q (q (q (q (w 0x86402d4303832e 0xf8614682c08433 0x22c24284f70955 0x13c426444ab800a) (w 0xa6602a8299094a 0x564113826105b9 0x161614d826a8993 0x15122a1c44d0a85)) (q (w 0x48c07645878462 0xc3424884da8b13 0x3240d6449189c6 0x138e12f825489b7) (w 0x9522c5c02d0189 0x1ec2c4458d815e 0x163e09982c28b13 0x95a26cc4d90619))) (q (q (w 0x4dc16245918166 0x16560cb82528b27 0x902076c12701d9 0x128402a412780fe) (w 0x884109805a8943 0x27c227824a8427 0x27404d853a8b2f 0x166e117823e8b33)) (q (w 0x95c12a81f90ab5 0x1676117824c8ab7 0x9021fec3fd084d 0x1374186459f810a) (w 0x16861c4846489bb 0x96c2ac45a388ae 0x169620e83da8ab3 0x42a266c4f50999)))) (q (q (q (w 0x15f6157857d029a 0x7122d3c45108dd 0xe641a641c58802 0x15e412044018132) (w 0x16ae22884648b53 0x15122d6c42d0481 0x15e411f45af8af2 0x16c601d80708af3)) (q (w 0x16ce15b82b900b5 0x166a25ac2270969 0x5cc28345b582e6 0xa94151805a8b6f) (w 0x16ee0ca82528b73 0x95412980ad0ad1 0x16fe1bf85aa8b7b 0x10922e0c26105bd))) (q (q (w 0x10922e1c41b081a 0x110c28845c5881e 0x8bc2a145118882 0x129627884a48a87) (w 0x12ea25fc4f9097d 0x12ee02a849f09ee 0x171e1d183a10a99 0x9a22c4c58901a1)) (q (w 0x172e13a85c98386 0x11922e6c04101b1 0x2d412a45cf86fe 0xc8c00e8052816b) (w 0x14e01d85b101b2 0x105426b84f909d9 0x122c25b4323861a 0x9a2245c0dd000a)))))) (q (q (q (q (q (w 0x85402d44b78382 0xda41e04215844a 0x102a26bc3a90662 0xc3426a84f709d6) (w 0x121427b84bc861b 0x952242c00502f6 0x114423044bd8166 0x13560c481a488c3)) (q (w 0x1232244c4890009 0x13b611a823302ee 0xf6a252c4a500a9 0x11fc16e43db85e2) (w 0x7dc0e245d1854e 0x155e12d8556838b 0xe22bdc2370af5 0x9842a3403986e6))) (q (q (w 0x16f612f85bc8a8f 0x122bec2750af9 0x124c002448f891e 0x124e2518054800b) (w 0x15224fc49f00a9 0x13dc24f4055894e 0x127627c849c893f 0x1222251c4f90959)) (q (w 0x13d4268448989f2 0x123e278848e894f 0x152002c4e90009 0x132c259405589d2) (w 0x12ce26584b8895b 0xc42157c275055d 0x8bc12544b9881a 0xe2c22984d88997)))) (q (q (q (w 0x134623384630706 0x9a201ac03500e1 0x8d424644e98562 0xd7427d44f18466) (w 0xd8428d44f586be 0x13fa27ac4f509fe 0x13de27e851f06b6 0x95227cc5c90621)) (q (w 0x97416a8213015a 0x2e227dc29b04e2 0x92203dc12300f6 0x5b40d240b98892) (w 0xe6423c4123830a 0x13f610382c082db 0x1600284c50379 0x129c17741bd87f6))) (q (q (w 0x111c2b344c58926 0xcac24384de89ff 0xa3c14884928657 0x137e0b98244890f) (w 0x11ba28dc1730a1d 0xa5e22e839f052e 0x44e088811308dd 0xe7e10282830581)) (q (w 0x4bc2b3c2850585 0x68c00881a68ba7 0x175e08c80c08bab 0xb6a2ecc13b0589) (w 0x4bc16145db83fe 0x177e09c84928bbb 0x14a2248c4910719 0xb122f0c52508fa))))) (q (q (q (q (w 0xf722f1c20d0272 0xb020ccc3ed0332 0x11d22f2c205051e 0x10d41ea45e78836) (w 0x17ae0f483228bd3 0x169a086c10d04c9 0x43416145ed86ee 0x1044235410d850a)) (q (w 0x37425984dc8bdf 0x17c6131826507f2 0x111e223839b08d5 0x17122f9c3a90695) (w 0x1222112c225065e 0x86211cc2390476 0x39413542198456 0x122426782ec8457))) (q (q (w 0x46425880a68b8b 0x123e1268249091e 0xa2c258c1310585 0x17de17583d08beb) (w 0xd0a2fcc1370771 0x27c1ab85970872 0x17ee21a83d086af 0x17f622c845b0a99)) (q (w 0x13b612284ed0481 0x122427880810481 0x13c22ffc4a10926 0x1806122823f010e) (w 0xb12301c0850489 0x1532302c20d027a 0xb142fa8289027a 0x67411f46078582)))) (q (q (q (w 0xe0426c46098492 0x1194231831b0c17 0x183e22a84648c1b 0x182416046118702) (w 0x61429d4609845e 0x10241074185830e 0x119c22984550a9a 0x61e24f84c708ca)) (q (w 0x184e229840708c5 0xe041c284dd041e 0x125c24f84c7030e 0x8fa0c3c2890516) (w 0x1841dd420f82c2 0x11f423a406580ca 0x53c2e044c78752 0x185e04182408c2b))) (q (q (w 0xedc034811b0925 0x35a30cc1e7077a 0x6c230dc25f015a 0xe0c30741b184be) (w 0x187604285a88c1f 0xd9c1a7461f8712 0x2ac2aa434f815e 0x96605682588c43)) (q (w 0x89c10b85b900b6 0x5a2312c2610c47 0x16820b4c1f503f2 0x6406b41f588a2) (w 0x11406b401981a6 0x21c01280c481af 0x58c0f1853a804b 0x7e609e82bf04c6))))))) (q (q (q (q (q (q (w 0x11da15fc03f0369 0x104c23646278842 0x1232314c445051e 0x17a41a2462b82e2) (w 0x18b615884768bd3 0x422317c45108d5 0xd42318c27501ca 0x64c1ee40b38166)) (q (w 0x65415682528327 0x16e405a805a855b 0x17ee2fd8344816b 0x1c419280ff01d1) (w 0x74c0e881d504d6 0x12c00380230036 0xe3c1c983108037 0x12e0e1826e8047))) (q (q (w 0x9a2022c06d0089 0x8c42cf40ff837e 0x74e22585fa83a3 0x14aa0eac44f06ad) (w 0xec0674325889e 0x1064201435784c2 0x9aa295c1c3081a 0x624126459f84ea)) (q (w 0x4fa226c22f089a 0x5bc246413f8976 0x39c13544bb82ee 0x18ce0df81d88bf7) (w 0x118a31ac04f03bd 0x8c4133823f0396 0x77420784b88397 0x9d407385708973)))) (q (q (q (w 0x18de04484f08ae3 0x100a05cc2930171 0xaec0b481fd03ae 0x15cc1378125055e) (w 0x1440268311053e 0x5a60e0857104ea 0x12e20ebc22f0b2d 0x4940b48571042a)) (q (w 0x70413a826904de 0x7f6221860882d3 0x11ba10ac3170645 0x8dc05c42bb8802) (w 0x8ec04d824c8173 0x1006105854c8137 0x9322b8c20b030d 0x62405c460980ea))) (q (q (w 0x18d60bf86348c73 0x153231dc13d092d 0xc6c1bb811300ce 0x16ac16183f503d2) (w 0xf84237846d08e6 0x8fa089c451051a 0x2641a343e189e2 0x18de31b8244868f)) (q (w 0x14ea31ec38b08cd 0xbac1a0453b82c2 0x20404384948c7f 0x190e25382ec8c83) (w 0xb0a322c2810581 0xc4c1dd4647850e 0x12bc0544649876e 0x1252257c07901ba))))) (q (q (q (q (w 0x10741ee44958102 0x60c13f825087bb 0x19360f385fe8c97 0x14a2327c1190185) (w 0x25c19d4651887a 0xfb42d2465385ca 0x1944220852105e2 0x17fa178c43f0a4e)) (q (w 0x8fc061816f0232 0xb1410682050586 0x16b4043851d005a 0x10b41af813b05e2) (w 0xbc628385190a4a 0xf022d2c4410a41 0x16941d483690b9e 0xda6215847d0662))) (q (q (w 0x131e17a841d098d 0x16941d483630696 0xbc6178865106d2 0xbc423f841d0ac1) (w 0x149c32884430a2a 0xfac28e42f1887e 0x15861fc826686d3 0xf722d6c31705f5)) (q (w 0xfbc2c143dd87de 0x1454328841d05e2 0xbc621f85270886 0x12ba2c1c43f0a4d) (w 0xfd42f54115822a 0x17ae01e805a895f 0x16f20fcc13103f1 0x86429745b38b66)))) (q (q (q (w 0x195e03b84aa8cab 0x19660ac814700b5 0x1402312c1970c49 0x158428b465b85e2) (w 0x12ac2be830d00ee 0x5bc1bf8381070a 0x118c232851b02ee 0x24c120823f0a8a)) (q (w 0x3bc178842b085a 0xbc42d0850485e3 0x110c28a85250856 0x2bc1a642f18cb6) (w 0x145432885a50752 0xbc6178865b0886 0x169417883670cb5 0x7e603b81f885e3))) (q (q (w 0x1942178c2f10a0d 0x1454178819707ba 0x992178c5830886 0xf7622e8231050e) (w 0x1532215c0ab0aed 0x8fa216c381070a 0xa44258451b8c6e 0x153611a86168963)) (q (w 0x124a2b0c4bb0a35 0x121a096c12d026a 0x4b416282c3041a 0x15f600986568aef) (w 0xb122c1c45108d9 0x18409f45a58416 0x15a62b4825080c3 0x185e01d814d019d)))))) (q (q (q (q (q (w 0x99432381f90581 0x4c118828708ba 0x7e61188241047e 0x10d4237864b07a9) (w 0x15f21eac3410862 0x9942a0826302c6 0x117414382310a72 0x1224260818c8afb)) (q (w 0x19c101813e831b 0x6b2244c2c30582 0x1d41a244c1832a 0x1a41dd43398672) (w 0x34c036855a8777 0x140a036c0af01aa 0x17942bb450383ea 0x15862a685608ab7))) (q (q (w 0x1584249455b8ab6 0x4641a14577841a 0xbac1a383d48bcb 0x254005434787ca) (w 0x2521eac555012b 0x4c42b34555811e 0x1b42b183d48acf 0xeea1eac25f015e)) (q (w 0x7c17343bb80ce 0x18de098863a803f 0x12e072804b0621 0x125a074c12501d1) (w 0x105419184f30652 0x9a4074826e8647 0xca615d84ca81d3 0x13ce2788171047d)))) (q (q (q (w 0x14ea319c2110c65 0xb1229dc1e500ce 0x14ec2ae45778aee 0x61229dc2c10586) (w 0x1d429d402b8056 0x181a0c2c0130996 0x14ee2fa86130802 0x17fa2aec6070406)) (q (w 0xc32303c0630022 0x184c200463b82e6 0xec06c44018406 0x86415f805a8c97) (w 0x38403e42bf87e2 0x6540d740b18162 0x3861f88219057e 0x177a0d3c02d034d))) (q (q (w 0x4d416242bf825e 0x177e11a8240826b 0x132a00fc321003d 0x5641ab432185e2) (w 0x12e13a804a86af 0x1672215c0910855 0x15c00d44cb85e2 0xca617883288037)) (q (w 0x6a0e5c4570395 0x17ac180401b861e 0xc3e1f2851c8603 0x12a2cec31b0be1) (w 0x2a2f5c3970722 0xaa2f8c091012e 0x5c429a4027804e 0x4d610681348057))))) (q (q (q (q (w 0x19461bb83370681 0xaee22e82bb0af5 0x13b232bc0970215 0x13b630084bb0102) (w 0xf461fa83c907a1 0x196e204840709b9 0x16ac309831b0921 0xe0432d465d88e6)) (q (w 0xc6c1bb84ae8cbf 0x1362257c4730b56 0xe1e245848d070e 0x12320eac39b03a9) (w 0x14402544f389e6 0x6e42c0404b8c62 0x102423341b9847a 0x153e1be854e847b))) (q (q (w 0x11ea2ebc1110bad 0x11f42894631883a 0x124c27685308cc3 0x135e23e84d68cc7) (w 0x15ce02d85730c4d 0x1ae084806b0209 0x4262cd81790bfd 0x4222f9c3630be5)) (q (w 0x13ca084c59b02e2 0x1192313c2410102 0x180421984d90702 0x13c43134665847e) (w 0x136422a860c89e3 0x199e04285368c4f 0xb1410581870a7d 0xe0401546698276)))) (q (q (q (w 0xedc33280870102 0x4ec08d85d70c92 0x13c404385408057 0x184c01584930532) (w 0xb1410582030a7e 0x131a015c35f0276 0x17cc2f3802309ae 0x80c16040238752)) (q (w 0xd0a1dbc2890237 0xe962188455074a 0x196c19b83770685 0x139c1d2846508c6) (w 0x14c219bc4a5092e 0xb0c03182890516 0x4221d2c0c3058a 0x82c10182c30516))) (q (q (w 0xedc08444a5858a 0x426252812f0272 0x129627881790c01 0xe92263c1090a29) (w 0xa2c0b085ff0272 0x75c126859b0512 0x27c1ad8241010e 0x131c284850b045e)) (q (w 0xeea011c0230a22 0x176413f818702da 0x5b6084850d0a7e 0xfc19782e3060d) (w 0xeb41d7805b0622 0x11dc23c841b0842 0xc8201fc3f104fe 0xfc05ec2c3017a)))))))) (q (q (q (q (q (q (q (w 0x2ec0b6835309ea 0x4e42d2403f8046 0x147c04f833682db 0xcde14585dc865f) (w 0xedc0b68669065d 0x110c05d84f7066e 0x27c09d83a4865f 0x13dc197850b0a1a)) (q (w 0x11a401f832f8176 0xac289403f8046 0x8c234803f0a12 0xd2431882f48047) (w 0xe641a6835106ca 0x9fc0c380990776 0xd7c162853f074a 0x42423e850d0276))) (q (q (w 0x11f4197403f8046 0xfe011803f08d2 0x1424234802b0cc1 0x193a011c023007e) (w 0x724298402b8222 0x98c08682c103c6 0x2da01fc45708c6 0x115c28b40b7823a)) (q (w 0x8a0e4c4650213 0x184c30640238336 0xd0405184c4865f 0x7b423643378686) (w 0x13620f6c29504c6 0xa563098467070a 0xc3207fc29d01fd 0x118c232831b07a2)))) (q (q (q (w 0x11b425782c0853b 0xd0e228843d0b4e 0x69a1a4c333084d 0x107431641a787d2) (w 0xaee14982ba86a3 0xc421d2c0130bfd 0x5840de43af85c6 0x2e42c0846d00ea)) (q (w 0x7b400982930af6 0x58c03b80048173 0x1604132846d07f6 0x29a0b0c1ed0026) (w 0x29e12682490232 0xa7a06bc01901ad 0x6f616f82d702b2 0xf52076c37d01d9))) (q (q (w 0x177a126c04106ce 0x8cc11f43d18102 0x181c06243d582de 0xa441478233048a) (w 0x2142c78241058a 0x7bc03043fb8266 0xb040d181a90222 0x119432f846280c3)) (q (w 0x12be2fd83108223 0x1672262c04f0cad 0x119403c837901e6 0x99408682c308c6) (w 0xa0411b84430496 0xa9425a40f388ae 0x1182263c2df05b2 0xbc40894461880a))))) (q (q (q (q (w 0x18c008864c8227 0x31416182c50232 0x8cc122813b0182 0x129419740c18482) (w 0x135e1188266865f 0x139e23f84c90b65 0xb7c16c8221053d 0x196406585588443)) (q (w 0xa0c21685648197 0x5c1214285850a 0x58200ac2e1002a 0x117405c401788ba) (w 0x242a7826a8173 0x5840e2826882c3 0x13520b0c47708f2 0x43c16141c5805a))) (q (q (w 0x90e2978526821f 0xbda170c3cd05e9 0x107429342f5879a 0xf361ef852685ef) (w 0x149a1efc3ed0a4d 0x65c29343ed87de 0xfbe20c8526832f 0x149a20cc41f0a4d)) (q (w 0x66429343038606 0x6c60d885268333 0x149a1edc3db0a4d 0x1954293441d8a56) (w 0x10b63128526883f 0x149a26ac5950a4d 0xd4429341938326 0xcbe228832e86a3)))) (q (q (q (w 0x46a181c3ed0605 0x9042e983a50506 0x46e118823f02e2 0x15940e583790cb5) (w 0x46a141c45708c6 0xe24233411b82da 0x7040b480e882db 0x51c10940e98012)) (q (w 0x15ea0dec221037a 0x43c0c243a5813e 0x616056805a821f 0x186162817300c1) (w 0x12d2278c25f09a9 0x96613082cb04b2 0xc4023849d0935 0xb7c11685b88063))) (q (q (w 0x1742023c25d05b2 0xa9c273422d84ba 0x126e2dc82dc8597 0x127626a803b0b71) (w 0x11c16b82a30cb1 0x139e14f826a8547 0x13d612682e1069d 0x1b227bc2f708e9)) (q (w 0x51c10d450986ce 0x2b406b41478546 0xa8e17b847681af 0x682285c1f3082d) (w 0x5417e41a183de 0xd1420984390b8e 0x5617582f103a6 0x197400a854d0149)))))) (q (q (q (q (q (w 0x133432d84ad0746 0x184c239840909b2 0x192a00ac3a107ca 0xa341a140a582b2) (w 0x904087824a82b3 0x43e11782f10b36 0x1ae035811f0209 0x90a07fc27101fd)) (q (w 0x136c2ac411f893a 0x6f2121c659032a 0x12c420041bd84e2 0xbf62d58381070a) (w 0xd1619383850779 0x182a1d0c0e70b3d 0x18fa1d1c619070a 0x4c0bd440186b2))) (q (q (w 0xb6a0bdc537047e 0xdbc29244138452 0x55e0ab852486df 0x149221cc4810a49) (w 0x120c292437186e2 0x5560aa85248903 0x14920a8c1510a49 0x11f42924395872a)) (q (w 0xe4e1c9852488fb 0x1492196c32d0a49 0xe9c29243a98752 0xeae1d58524874f) (w 0x14921dfc3bf0a49 0xcd429243318662 0xdd61ba8524866b 0x14921b5c36b0a49)))) (q (q (q (w 0xe3c292436386c6 0x52e0a58524871f 0x14920a4c1490a49 0x57c2924145828a) (w 0x56e0ad852482bf 0x14921e3c3c70a49 0xf1429243c18782 0xf0e1e18524878b)) (q (w 0x131a1d8c3b30761 0x98405243b384b6 0x51e12e8146814b 0x90a08fc261023d) (w 0xfa40e2424384c2 0xfa62258400838b 0xcda0f6c45d03d9 0x11141a34337889e))) (q (q (w 0x100622480b8868f 0x11161ba815d078d 0x16c10d8419084d 0x10a619884288833) (w 0xf02224c3a90bcd 0x34a241c32d0726 0x2642bd449d82ba 0xb7c15282128963)) (q (w 0x51c02342a585b2 0x51e19683c6808f 0x1062196c29304c9 0x1066240815f0296) (w 0x35a1d8c37d0761 0x39c035405780ae 0xc6c1fa830c80d7 0x1056277841481af))))) (q (q (q (q (w 0x88416b815f053d 0x1dc24544c784e2 0xfe426b8263022e 0x1de009816f0c76) (w 0x10a208ac33f0229 0x19c01f433f87e2 0x166201fc6450586 0x48c0ba82010412)) (q (w 0x62401681c5034e 0x5d619883048247 0x16a05ec28d0179 0x169a0a5c14b02be) (w 0xea41a541c5887a 0xae41d584788403 0x16e40af83b2851b 0xd641cd83468573))) (q (q (w 0xece1d384f6860b 0x17da214c15500b5 0x4c24644cd87ca 0xf440f18163057e) (w 0xb0416185390a82 0xb020f1c23104c6 0x181424982050512 0x5e427942058bea)) (q (w 0x185c058805a89b7 0xc1a046c0ab011a 0x2d2058c3f10662 0x133205ac5b90b76) (w 0xae2183c3f707ea 0x120416b42b98902 0xae612d82290572 0xfd6240815d05b9)))) (q (q (q (w 0x105210ac21505fd 0x11641a082ef094e 0xd5427f84710862 0x19410a42ef8736) (w 0xba41e683e305de 0xc8c1da81830822 0x7c42188341079e 0xc94051857f0492)) (q (w 0x13fc22d847108b2 0x1961cd844306aa 0x9c0178001031d 0x1264261831705fe) (w 0x127c02a83370bfa 0xc8c1f183b500ca 0x7c417483cf079a 0x104412483410306))) (q (q (w 0x284218845b08b2 0x13fc238857f0146 0xe6c1aa8443064a 0xdcc06c400183aa) (w 0x85c32c40278082 0x15611482d4805f 0xdd42e6406584c2 0x63e24084128143)) (q (w 0xdbc0eac331078d 0x856246812c83e3 0x15da0f2c1e50a61 0x43c144828b025a) (w 0x80c249412d8ac2 0x52402d42498416 0x5e429a414982b6 0xc5417d42ef8c26))))))) (q (q (q (q (q (q (w 0xd8c10042fb8632 0x90c01d849a8403 0x47a17fc25f035a 0xb1c271411f885a) (w 0xc66047800a862f 0x14a2191c5030a45 0x124191851d060a 0x8b421185b10016)) (q (w 0x6540c883f500b6 0x2b406681ad036a 0x47c06583170156 0x97c163858d059e) (w 0x7418c404986e6 0x93c21180cf0b62 0xec0d681b50322 0x97c11480650b72))) (q (q (w 0x16f2024c0490196 0x6b4032c03b0b72 0x34a065c25f04b2 0x196412f80a5030a) (w 0x742118034819b 0x12d402d800b036a 0x97c05580ad018e 0x65406686590322)) (q (w 0xc6200ec0490196 0x64412f801d0032 0x32c0ca80cd0cb2 0x10fc2f440198092) (w 0x761ac82eb07ca 0xd5a017c02f0485 0x6442dc824f0aaa 0x97c11482ff05ba)))) (q (q (q (w 0x33a00cc02f0032 0xbe12f85590cb2 0x36201ac0ab011e 0x1482024c15d06e2) (w 0xb841a7825f060a 0x1241658529023e 0x147400c825f0042 0x47c12f8304818f)) (q (w 0x14e02983c68197 0xfd424085b9066a 0x640d5825f02fa 0x124049800b02ba) (w 0xd412f80cb06e2 0xb841a7851d0a42 0x14a2024c0c7023e 0x1261f880490596))) (q (q (w 0x186c00584b50ad9 0x196412f83730072 0x13d417a80350aae 0xd40054039823e) (w 0x59c311856c806b 0x1472063c01904be 0x6cc0c18521003a 0xbc04c80ad096a)) (q (w 0x13d401c80350042 0x31c00c811f04be 0x150200cc0650092 0x130200bc539002e) (w 0x3c42a0401d8422 0x3aa010c64707ba 0x4941be83b10ade 0x2bc046807d0166))))) (q (q (q (q (w 0xbe12f806d06d6 0x97c01b836701a9 0xb840174035815e 0x1b40ca819706da) (w 0xd40058591097a 0xbe12f80af0ac6 0xbc04a8521011e 0x148412f80af0ac6)) (q (w 0x1041ba8174805f 0x14c08083c6806b 0x56c01d807101b2 0xd61f880348073) (w 0xb7416b815704f5 0x6b407080428093 0x47400380090302 0x94416e80b702be))) (q (q (w 0x52c16e400984b6 0xdc424e40438902 0x19623e82a280a7 0xb4106802b0531) (w 0x8cc107402b83ce 0xb02036c3d1031a 0x1c620b81f303d2 0x5a03ec5e30bfd)) (q (w 0xb6a00bc23105e2 0xf9c2a4408d8436 0xe641e140958886 0x2de11d86088167) (w 0x31e00780130349 0x32e229845509b1 0xc42066c4010a71 0xbec18640eb871e)))) (q (q (q (w 0x40606b846a81e3 0x33e06780990641 0x112208ec28b0495 0x3ac1e0411f88fa) (w 0x11f41d4811f0906 0x45c24540eb8662 0x6ec22f84d704c6 0x122a08bc2310616)) (q (w 0x8fc03c837b02f2 0x9940dc846f052e 0x117411782f10af6 0x8c422e832c80f3) (w 0x34c02280d4823f 0x3560a28428808b 0x13cc2198179047d 0xaea092c29508c6))) (q (q (w 0x121c20b414586c6 0xd8c1a5415b89de 0x59e0e8851682bf 0xb6416f82ab0969) (w 0xaa410b82d682eb 0x5d613081750cb2 0x9a20bec6430925 0xe242fc41818566)) (q (w 0x646138850e831b 0xfa20cac2230a1d 0xe1411e41a5886a 0x18441db853b0357) (w 0x196c31e84dc835b 0x184c24484970c1e 0x17920d9c2c10416 0xc7401841b5873a)))))) (q (q (q (q (q (w 0x360e681cf001a 0x124c1f0800f0489 0xb14098860502e6 0xfac006400f840e) (w 0x7bc0f581730346 0x176430282c10b26 0xa62006c00f040e 0x181416085870b6a)) (q (w 0x3e10382c50262 0xb6a018c3310889 0x15f2098c22304e2 0xa3c1a140218042) (w 0xb120d1c4510c52 0x114417e81110c6e 0xf7c1ed41118346 0x6ee112850e8373))) (q (q (w 0xfa03bc38500ed 0x106201fc2370502 0xb5a0e6c33107be 0x2dc24741cf8b72) (w 0x31c1e584aa83d3 0x11341208075012a 0x7ae117818907ce 0x69e0d385d50b89)) (q (w 0xddc100846b0a51 0xf24217830d0702 0x8240be41ef8636 0x69c0f381ef0246) (w 0xba423284630a42 0x10bc1e5809f013a 0x254296843707ae 0x6241f384430136)))) (q (q (q (w 0x16840f5409b8a02 0x254217809b0176 0x48e17583d6813b 0xe3c1c985c30621) (w 0xcc428c80310446 0x14a431c851682fb 0x14642a9817d0262 0x15da0bec09d0136)) (q (w 0xa2423281eb01ee 0x8bc04d80bb0482 0x1464240817c834f 0x46413f842f034e) (w 0x6242658543012a 0x48c28e409d813a 0x27422183e70312 0x2742da850e813b))) (q (q (w 0x14dc0bb81e8813b 0x2541e5822f047e 0x26c05d81890886 0x7642874095813a) (w 0x2760df850e8137 0x125203cc29300f1 0x1504141817102f2 0x196c09240bb847e)) (q (w 0x9040b880810c82 0x466117823f0c22 0x124205dc2310175 0x101c20481cb06f2) (w 0x48e22b853308ca 0x5f620484f30195 0x9f20c4c1c704f1 0x9d428741a7838e))))) (q (q (q (q (w 0x76613b850e837f 0x143a0f4c21f0a1d 0x103c287417f82fe 0x7be206850e83d7) (w 0x143a0f9c1c704f5 0x76c28741df83be 0x146028850e83b7 0x143a0eec1dd0a1d)) (q (w 0x7042874201843a 0x13e027850e8383 0x143a0e1c1c30a1d 0xabc287404d809a) (w 0x8362ba850e8413 0x143a107c5cb0a1d 0x13ec28742118b92 0x84e109850e842f))) (q (q (w 0x143a10ec4f90a1d 0x12dc287401b8036 0x88e25c850e843f 0x143a0b4c1690a1d) (w 0x17ac28742258c6a 0x8de319850e845b 0x143a011c1c70045 0x71c0b040ff81fe)) (q (w 0x886110850e82c3 0x143a11dc4c50a1d 0xa94287423d883a 0x92e1d0850e8487) (w 0x143a074c0e90a1d 0x12c28741bd837a 0x93e263850e8097 0x143a004c1c70011)))) (q (q (q (w 0x71c01c401d803a 0x1260e380488073 0x12a098c1310a1d 0x6ac2ae404b80d6) (w 0x28e051811c80d7 0x12ba08ec1730c05 0x14ca0b9c20f037e 0x14e42a0856500ee)) (q (w 0x184411881ab88ae 0x175c0148530838f 0xa60f3858b018a 0x115c2b280770a71) (w 0x183203bc2310a66 0x49430984f302fa 0x184c27983a2824b 0x83e0b2848482fb))) (q (q (w 0xcfa018c4810061 0x57410b425183d2 0x117414381e2842f 0x124a010c02103c7) (w 0x4fe09f8259894a 0xb14060808702f9 0xf4409d835f0586 0x124418985ac84c7)) (q (w 0xc04542658ca2 0xe7c2e9807c8007 0x1f629c817702de 0x11b40e2837701ad) (w 0x1412045c47308a2 0x7340ea415782ae 0xec0c2416f86de 0x5260a480d901a6))))))))) (q (q (q (q (q (q (q (q (w 0x13520bbc3950a09 0xec067418584fe 0x33e0ec85048077 0xcec049c0930a09) (w 0x14120e2c37f0712 0xfe4002415182a2 0x7361d98528800b 0x1120eac21b07e9)) (q (w 0xbac2f440458156 0x76614f826c8157 0x8da025c22d0095 0x6b428a422d82fe) (w 0x9c60a38310846f 0x141a0aec15d0b81 0xe9428a427587ce 0xf1a13bc5170a42))) (q (q (w 0x13ca0aac33502aa 0x9e61e88245010e 0x51205ac25b0169 0x3342a0427b8886) (w 0xe4428240cd845e 0xa0e228844684fb 0x10ac00585ef0331 0xe541b7865308a2)) (q (w 0x35c23942878a0a 0x42c282428f8c22 0x1ee03d80d08217 0x346294847f02e9) (w 0x429083670651 0x15430a827f0902 0x6428a82610452 0x6068814f08a2)))) (q (q (q (w 0x7d4114848102b9 0x606880010a0a 0x198a02ac3a90a51 0xc2c20540d184b2) (w 0x121c161415d8612 0x68c2f184ed057e 0x163c097813e82eb 0x10f423282c30116)) (q (w 0x4cc1c6408b88a2 0x138427582c502ba 0x121c24f80d1094a 0x119418d808b0522) (w 0x602045c45108c6 0x81c030412f813a 0x4fe0df850480c3 0x5c414480830429))) (q (q (w 0x18ac124415d8026 0x58615881608303 0x85604480830a69 0x1482124c5b70b35) (w 0xd841ad851d01d6 0xe0c06f425986a6 0x2fc07d80f90152 0x17c031808507a2)) (q (w 0x5d40e881e70a62 0x14a409982c30522 0x17840b0405f858a 0xfec28a85170a52) (w 0x69c04285370236 0x2a630f80ef057a 0xf4414881790301 0x14a416182c5048a))))) (q (q (q (q (w 0xd6c28e852101d6 0x187c054835306c2 0xca054c133010a 0x175c0cf801100c6) (w 0x79c12280c50052 0x187c12c82c50b1e 0x460548133010a 0x2f41ad813300bd)) (q (w 0x2a4008852907f6 0x8ec11680d48023 0x17c4025800b009e 0xa628b81bf02d2) (w 0x141c01481e30a51 0x44282839502ea 0x89400540298a52 0x11cc0258507080a))) (q (q (w 0x6fc0b485f102ea 0x7e4162851703fe 0x4428280290276 0x4bc06a40298a52) (w 0x45406140338476 0x18c1dd82670876 0x1214068816302ca 0x8c403e85390502)) (q (w 0x184400884570ace 0x4ec162853f03ce 0xd7c060808707a2 0x7ac188405f85e2) (w 0x6fc04d81df07fe 0xccc00d4063809e 0x82427481730a3a 0x166c28385150056)))) (q (q (q (w 0x2c031816b02fe 0x6fc0b4822b0496 0x9fc0ff805f0a2e 0x4ec1af853f058a) (w 0xa423480110a0a 0x12c019800a8037 0xe540df81690be2 0x37425984e48057)) (q (w 0x58c1338379071a 0x14cc04384850636 0x150403e85390aca 0x145c22b82310ba6) (w 0xa400d83d10056 0x46c00dc0110a0a 0xa340aa85728053 0x14a42f085150057))) (q (q (w 0x4e415f8487076e 0x14142528395058a 0xa428b801b0022 0x82c04540338582) (w 0x12e00d80330406 0x14a42f0802b0045 0xcc10385070096 0xe5401485170036)) (q (w 0x1192011c0110a0a 0x1334175842f04ca 0x75c28a402b861e 0xac032835104fe) (w 0x145c008847d00e2 0x14841b7851d0052 0x1294277861306c6 0xbc401183530036)))))) (q (q (q (q (q (w 0x82c0ad402388d2 0xddc16282c308d6 0x11442d5865d057e 0x184c01185290346) (w 0xbc400d8011094a 0x14a2008c01b04c6 0x70c136401b874e 0xa604780448047)) (q (w 0x882015c3610a39 0xd842c540338322 0x12e12f8148808b 0x133202fc44f0145) (w 0x110418340638896 0x1c622580aa80cb 0xd1a003c0070051 0xde41c3402986b2))) (q (q (w 0x186008806080fb 0xd32045c22f02f5 0x11fc294408f86ca 0x28e15885288137) (w 0x14a2054c2f70a51 0x108429440ab8836 0x2fe1538528817b 0x14a2060c2a10a51)) (q (w 0xadc29440c3875a 0x3461548528818b 0x14a206ac2ab0a51 0xacc29440dd856a) (w 0x3ae21c852881bf 0x14a207cc3ab0a51 0x11e429440fb88ee 0x46e23a8528822b)))) (q (q (q (w 0x1412097c47b0a51 0x3f428240e581ca 0x38e071850481fb 0x1412073c0e70a09) (w 0x1442824133872e 0x246048850480a3 0x141209cc2730a09 0x534282413b829e)) (q (w 0x5360a985048293 0x141204bc0970a09 0x134282404f809e 0x50e0a18504809b) (w 0x14120a0c1410a09 0x40c2824105820a 0x41e08385048207 0xeba077c0ef03e5))) (q (q (w 0x48400d821907fa 0xcc40f883f10782 0x53e05e80fa8243 0x9b20a9c0e70209) (w 0x39c137415581c6 0x56e09f81c101d2 0x58604981770675 0x41a0b2c0a301f5)) (q (w 0x1541a64107809a 0xf7c1a4416986c6 0x5d605f811482e7 0x5ee1f68197035d) (w 0xfc419884810aa1 0x354068805a82ff 0x35602a815e81a3 0x3ea0afc0550235))))) (q (q (q (q (w 0x16d428a419f818a 0xa7c19a80388347 0x42a01cc3f501de 0x9a20d3c161003e) (w 0x3ac16e41af813a 0x26c07d41bf817e 0x3cc28a41d18152 0x74606881d083bf)) (q (w 0x134c11c84ad014d 0x9fc07d40a7899e 0x17c2f081b303c7 0x4411783b7035a) (w 0x340d0800e80bf 0xc32006c4fd040e 0x6dc18d826706f2 0x1594118853308ae))) (q (q (w 0x8f40f785170806 0x32007c3ef07e6 0x13c42f085070b6e 0x145c28a81650146) (w 0x14040548231045e 0x1ac28a41a18022 0x1cc00580370362 0x442808611024a)) (q (w 0x17c290406b8c26 0x64c03585e102be 0x5ac2db83ed0152 0x68411f82410026) (w 0x14540cf804a80bf 0x1ac1b885e100be 0x5ac2db83ed0326 0x90411f807f0026)))) (q (q (q (w 0x4428080a90342 0xc440dd805a80bf 0x7340cf80f900d7 0x4962f0800f0236) (w 0x834071804d00b5 0x54409f81050216 0x13c4283855b0126 0xd0c2df851704fe)) (q (w 0x4428081250042 0x37406f806a824b 0x145c11e80fb039a 0x14540ac80f30bc2) (w 0x794160406b824a 0xa06ec1fd0abe 0x440c3808b0b26 0x128c29b859b0026))) (q (q (w 0x17d414484a1097e 0x39c09983108007 0x13c135812b0216 0x674007800b058a) (w 0x1d405b821f089a 0x145c13f813f00e6 0x3cc0fe85610976 0x1fc2cd82f1040a)) (q (w 0x6e4290400f8a6e 0xeec1ae83550a3a 0x1ce054812f0732 0x148417180c30439) (w 0xd5409f81c50a3a 0x6341dc835306ba 0x1a409e83990776 0x4fc071826a80eb))))))) (q (q (q (q (q (q (w 0xf6405382ec8117 0x10bc1ae83550316 0x20c23283bd090a 0x4c00882f10712) (w 0x16c04585370b36 0x1d40978411017a 0x4f4162806900e6 0x140413f800300ba)) (q (w 0x3c01f85170022 0x19c06e40038226 0x17d400182c10586 0x70c02781dc8007) (w 0x39c07283110016 0x37c0d7400f827e 0x1760518254807f 0x452033c0ab02c9))) (q (q (w 0x84c0e740738bc2 0x1d61218143029a 0x29e1f3816f06d1 0x91c28b827b04ed) (w 0x109c19a81d0816f 0x120428c40c38152 0x139c071805a81bb 0x13e027800a824b)) (q (w 0x14609980510215 0x23607181570119 0x25620880950151 0x166a097c01b0621) (w 0xb14087853702ba 0x20c0448180827b 0x43c29b859b0516 0x7c07681028107)))) (q (q (q (w 0x25c074800a81db 0x41c08580e701ca 0x22c1094159809a 0x5dc0ac829f05b6) (w 0x22e28c8157019e 0x33c068854b020d 0x41e13f84570462 0x69a0aec19505b5)) (q (w 0x57e0bb83710126 0x14040eb81450a41 0x33c17881f102be 0x145c0bb810704fe) (w 0x51628c81570116 0x16e402681270215 0x8c406781450a2a 0x55c045851702ee))) (q (q (w 0x33c0ab815d0a32 0x394027408b8a32 0x13e09f81050216 0x3cc28b40e582b6) (w 0x5440bb809301ca 0x3ce04580110a02 0x13403785890205 0x54400d80c500b6)) (q (w 0x3cc28a80210252 0x39428b83c5078e 0x5440bb809306e2 0x1be04580110a02) (w 0x6c18880ab01f5 0x39428b806f0042 0x5841e283c7063e 0x5440bb83710126))))) (q (q (q (q (w 0x1be04580110a02 0x22e0678159053d 0x39206ec0dd00dd 0x25c00540e58126) (w 0xb52027c04f0122 0x392079c20104b6 0x44280815102ee 0x192c2de40e581ba)) (q (w 0x1784037412984be 0x2841ac851c80df 0x1ba050c02f04be 0x37407285170042) (w 0xc4407180228043 0x13c13e81330426 0x8e28c80cf05b6 0x50c01fc03f00b5))) (q (q (w 0x30410f8023029a 0x41a037c519019e 0x146428b84570b9e 0x1bc28c80cf02ba) (w 0x160b1800481bb 0x10140ed81f701f5 0x33c11f816b0a66 0x34403785170462)) (q (w 0x5340a1805b0426 0x146404d851901ba 0x84c0e0815480df 0x146406782db0046) (w 0x70c23081dc8047 0x9f40998311009a 0x22c14f82c906fe 0x146406780330046)))) (q (q (q (w 0x2e429c402380de 0x8c417880470a2a 0x1bc28c80cf0482 0x1413340338462) (w 0x7b4239810501b6 0xdfc03f8081010e 0x140411f85ab0482 0x8c28b82310066)) (q (w 0x114428c80cf05e2 0x3fc02d400580de 0x1464002814d0286 0x96c03b8506800b) (w 0x184405c851500ea 0x145c118823f0482 0x33c01082f1000a 0x762002c06f0a32))) (q (q (w 0x3a40ee800f009a 0x33c18881c303de 0x9f40a9400f832a 0x14640678051001e) (w 0x25c0ad800a801f 0x88a007c00f0122 0x27413680e701fa 0xb4c0a6814300b6)) (q (w 0x1464067800f059a 0x6ac283400f800a 0x47c28a85b901e6 0x42c082804d01b6) (w 0xe041bf8231019e 0x1bc00785170b56 0x8c409380210a32 0xf4a011c00f0a2e)))))) (q (q (q (q (q (w 0x35c0bd80e1061e 0x1454283806d041e 0x2e404080770a66 0x904308816b0026) (w 0x16c0f0823f08ca 0xb4c0a681430a02 0x8c4011813b05a2 0xbc4002800f0a2e)) (q (w 0x1bc22885190042 0x3e0518210800b 0x1452009c27f021d 0xc4400780038006) (w 0x24c027805104fa 0x1400885010042 0xfa007c15b027e 0x4fc00781490282))) (q (q (w 0x3e00280110a02 0x77c12f81c70a0d 0x1400885010042 0x1482011c00f0a2e) (w 0x19418640338a12 0x9c0bd85330a3a 0x5ac283838503d2 0x14e40e384650c22)) (q (w 0x115c00885010126 0x3c28b81df0046 0x77c01980050042 0x4428080930046) (w 0xce0078517000a 0x141c2b480c90039 0x31429c81c702d6 0x84007851703be)))) (q (q (q (w 0xcc0a4814100b6 0x8c00280110a02 0xa0c1478464801f 0x184406b401d88a2) (w 0xe64239862f0b56 0x14841b380af069a 0x3c0898515003a 0x44280802105e2)) (q (w 0x34407d4005800a 0x9fc01d80d0801f 0x141c130822905ba 0x1409d809b0b6a) (w 0xdc03d401d8126 0x7c17380550206 0x17840f88147078a 0x5dc0b081a30a0e))) (q (q (w 0x24c002815106e2 0x1400e8519046e 0x3ac061401d8a2a 0x30409c818e803f) (w 0xc3c00f402182ae 0xfb400f402387c6 0x142c0e9401f8452 0xce04f859705d6)) (q (w 0xb8401980d50a41 0x13cc08b801f09de 0x166c0bc817107a2 0xac01085170046) (w 0x92411481f10a3a 0x14075815702ee 0x14040088519045e 0x1400e85010232))))) (q (q (q (q (w 0x92428a401d8a2a 0x860898518803f 0x145c04984b100a5 0x8413080010272) (w 0x7428a8005003e 0x9fc2f684908047 0x11cc0c7831b080e 0x55c05b81390b56)) (q (w 0x14040088519003e 0x145400282f10046 0x1e428b4023803a 0x92401080010272) (w 0x1428a801d0046 0x7408c8500803b 0x760118515000a 0x6c18880670311))) (q (q (w 0x7c41e2814702be 0x5440bb83710bc2 0x1428c80110a02 0x2342c24023803a) (w 0x2fc2c385170272 0x14283802301d6 0x3e408a4023803a 0x2fc12d82dd096a)) (q (w 0x4a2019c0eb02ae 0x24c1b8804b018a 0x1464008850102a2 0x8e00e80230066) (w 0x142db8507001a 0x4e429c8516801b 0x742db80470067 0x3428c80050136)))) (q (q (q (w 0x9e43098626801b 0x3428085af070a 0x8c00285070b6e 0xab41428516801b) (w 0xb14161805b0416 0x97c09581490282 0x7400885010c26 0x140118519001a)) (q (w 0x2640c18070806f 0xee051805d04a6 0xce40bc817100f9 0x4342a085390396) (w 0x145c0e4823108ae 0x147418782eb0076 0x184c02f8037004e 0xbc12f809306aa))) (q (q (w 0xbc428c80110a02 0x34011801d000a 0x53411382d48047 0x145c1568139024a) (w 0x6412d85010176 0x140068023017e 0x2cc143400d803a 0x1841b482750662)) (q (w 0x140428b815106e2 0x1464008858702ee 0x3400e800505e2 0x1c07640238a0e) (w 0x24c0b083c50272 0xdc4023817703e2 0x12040ab801d04ba 0xa6c2ed81a8800f)))))))) (q (q (q (q (q (q (w 0x161c01685170272 0x5dc0f880a70a3a 0x55c24080070a02 0x16dc283801d0046) (w 0x44428c4007800a 0x8e003800d000a 0x914063818304a5 0x101c28b85350536)) (q (w 0x8cc11a86110812 0xda42a284730462 0x7412e85b70a0e 0x3400280070046) (w 0x16e401982d4805b 0x364056803d0436 0x24c016837301a6 0x16dc00e813b04ba))) (q (q (w 0x1402011c0050046 0x1c011802d865e 0xa2003c00d000a 0xbcc28e8303002a) (w 0x24c050833d004e 0x14040a8802f04be 0x91c00285190022 0x560068007003a)) (q (w 0xae409c81230a2d 0x1c00e8005002a 0x340888004802b 0x640164023802a) (w 0x1c00a80230a32 0x1600e8005001a 0x141c002812d0a29 0x2a403540078a32)))) (q (q (q (w 0x19417580f0801b 0xb8406a852106b2 0x1584268860f001a 0x56002851d06d2) (w 0xc0200ec0af02d1 0x2ac07c801b075e 0x28c0b28115017a 0x124a011c33106ea)) (q (w 0x8c422b810d073e 0x7417a80230a2e 0x140400681350ac2 0x5400285e10022) (w 0x137c07b8578802b 0x542db8207058a 0x141c0028519000e 0x10941df811a802b))) (q (q (w 0xcd4007401d8952 0x654075801d078e 0xaf42a98371012a 0x151428a8507002a) (w 0x8bc00286670a02 0xf02007c5150a0e 0x12a40f781eb025e 0x760758195084a)) (q (w 0x4c2011c25d07e9 0x14740b380450256 0x9c2013c005010a 0x2ac0a583110726) (w 0x1cc00e801b017a 0x1404013836f0662 0x2fc07581950046 0x6e2838015001e))))) (q (q (q (q (w 0x75407780ad0ad5 0x140200ec25d008e 0x6c00e8023823a 0x54075800f017e) (w 0x18a007c0050a0e 0x10440548521034a 0x45407d839900aa 0x2c2009c51d0026)) (q (w 0x94402084a90242 0x14041b8800f0026 0x20c09e40138022 0x4e2f080050026) (w 0xdc416e80a501a1 0x21428082610aa6 0x3ac007800500fe 0x3c11485370a32))) (q (q (w 0x4e28a80130a32 0xbac01d81090539 0x183c12f800d061e 0xbc178851d06b2) (w 0x4c00280110a02 0x3d40e5400d801e 0xec28b81c90a82 0xd64006805f061e)) (q (w 0x44280802f04be 0x1474009800f000a 0x8041278166801b 0x140400280eb04b6) (w 0x3c00685190032 0xab402440158026 0x2fc00a82290086 0x3428c825b01d6)))) (q (q (q (w 0x2a006c013001e 0xbd417280a90332 0xcf431080350162 0xbc12f804106ea) (w 0x4c00780110a02 0x16ec0a5400b801a 0x5d2006c0bf04b6 0x340df84b501f2)) (q (w 0x2c28c825b01d6 0x160a005c00f0026 0x145c06b813104fe 0x154c06685ab0c1e) (w 0x118c33385010902 0xaf4228800505e2 0x3600585150042 0x32007c6670a01))) (q (q (w 0xdc401c4013803e 0x4c11482610002 0x2c010800d0902 0x140078515000a) (w 0x9fc00b400d8a2a 0x85c28b819507ea 0x156c28c800d04ba 0x3e002800b0a0e)) (q (w 0x120428b829b004d 0x140404282410462 0x156c28c800d001e 0x3e002800b0a0e) (w 0x3bc02b829b03a9 0x154c240804706e2 0x156c28c800d04ba 0x3c002800b0a0e)))))) (q (q (q (q (q (w 0x14283800f0046 0x160c0328184801f 0x146a009c0d7061a 0x4c30984d909b6) (w 0x15341c5838308e6 0x1404017825f0b56 0x2c00282f10022 0x4e007851d001a)) (q (w 0x1214079812b0049 0xbbc14d819b0322 0x8c41198517048a 0x1534120838b0706) (w 0x1404042802b0b56 0x3c00985190032 0x3400580050a3a 0x142ad8518801f))) (q (q (w 0x16fc01840138016 0x3c28380130016 0x18741c18100802b 0x16fc1e0839908e6) (w 0x4c240845105e2 0x54280836f0662 0x3c002800b0a0e 0x141c00a8501023a)) (q (w 0x2b412b400b800a 0xd417a8197083e 0x140412f8041049a 0x3c00685190022) (w 0xab40a540138016 0x96c14d819101e6 0x14040b38004802b 0x3400580130032)))) (q (q (q (w 0x16405a8008802f 0x12040bf804303f6 0x5c14d80150452 0x2c009801904b6) (w 0x852004c00d001e 0x16a41de8453064e 0xd742d0861107aa 0x1409b83890a3a)) (q (w 0xc54195400b8012 0x184423283bd08a6 0xe240b683550c0a 0xc54065400d826e) (w 0x119c2b08465031a 0x1c057808f0732 0x148400885010712 0x146400582f9001a))) (q (q (w 0x1e00280090a0e 0x64416d812b0689 0x65422982150182 0x11942d483d50a2e) (w 0xd742d185af0c22 0x26c00483890a3a 0x2e00380050a0e 0x3604d817303a1)) (q (w 0x65400681e30a85 0x141c04d80950b6a 0x145a005c00b000e 0x26c0de800d8b46) (w 0x1404005851504ba 0x1c00480050c3e 0x1400483890b5e 0x1400481f50a0e))))) (q (q (q (w 0x2e06f814e800f 0xe28c80030011 0xc2c985710a79 0x14003819b0a2a) (w 0x14c2001c5190012 0x1a40be81e7036a 0xb1429e84310112 0x153423285a9077a)) (q (w 0x1404001802f06aa 0xbc428c8011026e 0x66c00280090712 0x6440064003800e) (w 0x2430f85010002 0x16a006c005000e 0x30426485470016 0x400680ef0136))) (w 0x24002861f0a02 0x240fa8003000e 0xa 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076677 : (runProg 5 (evenMask 217) (s2076677,get4 s2076677 0) p2076677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h50 h56 h58 h60 h62 h64 h106 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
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
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u120 := (R (R (R Z4154 u50 50) u56 56) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076677 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1183,(R u101 Z2742 101),(R u1 Z6 1)⟩,⟨(R u26 Z443 26),Z1554,Z3300,(R u26 Z443 26)⟩,⟨Z696,Z1866,(R (R Z3954 u50 50) u114 114),Z696⟩,⟨(R (R Z915 u90 90) u114 114),(R u62 Z2332 62),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z1222,(R u120 Z2841 120),(R u65 Z69 65)⟩,⟨Z509,Z1583,Z3384,Z509⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),(R (R Z4141 u50 50) u114 114),(R u71 Z740 71)⟩,⟨(R (R Z991 u28 28) u148 148),Z2394,(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z187,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u60 (R u57 Z3002 57) 60),Z187⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3500,(R (R Z569 u28 28) u140 140)⟩,⟨Z785,(R Z2191 u171 171),Z785,Z785⟩,⟨Z1054,Z2482,Z1054,Z1054⟩⟩,⟨⟨(R u7 Z339 7),Z1437,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u7 Z339 7)⟩,⟨Z626,(R (R (R Z1737 u33 33) u42 42) u50 50),Z3742,Z626⟩,⟨(R u1 Z814 1),(R u60 Z2243 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1129,(R (R Z2644 u113 113) u123 123),Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1194,(R u62 Z2773 62),(R u65 Z31 65)⟩,⟨(R u26 Z457 26),Z1558,Z3319,(R u26 Z457 26)⟩,⟨Z703,(R u37 Z1875 37),Z4000,Z703⟩,⟨Z926,(R u62 Z2345 62),Z926,Z926⟩⟩,⟨⟨Z159,(R u120 Z1226 120),(R u120 Z2911 120),Z159⟩,⟨(R Z519 u3 3),Z1588,Z3390,(R Z519 u3 3)⟩,⟨(R u71 Z751 71),Z2026,(R (R Z4157 u50 50) u114 114),(R u71 Z751 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2414,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z284,(R (R Z1363 u28 28) u155 155),(R u57 Z3012 57),Z284⟩,⟨Z577,Z1637,Z3610,Z577⟩,⟨Z791,Z2201,Z791,Z791⟩,⟨Z1080,(R u57 Z2499 57),Z1080,Z1080⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1495 u89 89) u125 125),Z3211,(R u7 Z344 7)⟩,⟨(R Z647 u69 69),Z1765,Z3756,(R Z647 u69 69)⟩,⟨(R (R Z859 u89 89) u113 113),Z2254,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1139 7),Z2657,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2806,(R u1 Z38 1)⟩,⟨(R u106 Z473 106),Z1563,Z3324,(R u106 Z473 106)⟩,⟨(R u7 Z713 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4042,(R u7 Z713 7)⟩,⟨Z945,(R u106 Z2362 106),Z945,Z945⟩⟩,⟨⟨(R Z163 u3 3),(R u57 (R u26 Z1242 26) 57),(R u57 Z2924 57),(R Z163 u3 3)⟩,⟨Z531,Z1592,Z3427,Z531⟩,⟨Z768,(R u120 Z2054 120),Z768,Z768⟩,⟨Z1020,(R Z2432 u103 103),Z1020,Z1020⟩⟩,⟨⟨Z293,(R Z1388 u89 89),(R u62 (R u57 Z3106 57) 62),Z293⟩,⟨Z594,Z1651,Z3645,Z594⟩,⟨Z797,(R (R Z2222 u105 105) u123 123),Z797,Z797⟩,⟨Z1103,(R Z2615 u179 179),Z1103,Z1103⟩⟩,⟨⟨Z386,Z1528,(R (R Z3235 u64 64) u191 191),Z386⟩,⟨Z653,Z1799,Z3823,Z653⟩,⟨(R u26 Z869 26),(R u106 Z2262 106),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1148 7),(R u120 Z2692 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1215 120),(R u120 Z2833 120),(R u65 Z63 65)⟩,⟨Z493,Z1579,Z3351,Z493⟩,⟨(R u7 Z722 7),(R u37 Z1911 37),(R (R Z4073 u50 50) u114 114),(R u7 Z722 7)⟩,⟨Z958,Z2382,Z958,Z958⟩⟩,⟨⟨Z182,(R u57 Z1250 57),(R u57 Z2928 57),Z182⟩,⟨(R Z545 u67 67),Z1598,Z3449,(R Z545 u67 67)⟩,⟨Z775,(R u57 Z2080 57),Z775,Z775⟩,⟨Z1028,(R (R Z2459 u64 64) u176 176),Z1028,Z1028⟩⟩,⟨⟨(R u71 Z321 71),(R Z1392 u123 123),(R u57 Z3116 57),(R u71 Z321 71)⟩,⟨Z598,Z1655,Z3665,Z598⟩,⟨Z801,(R u60 Z2231 60),Z801,Z801⟩,⟨Z1123,(R Z2620 u179 179),Z1123,Z1123⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1548 u90 90) u126 126),(R (R Z3260 u123 123) u125 125),(R u1 Z398 1)⟩,⟨(R (R Z673 u30 30) u142 142),Z1818,Z3868,(R (R Z673 u30 30) u142 142)⟩,⟨(R u26 Z881 26),(R u37 Z2285 37),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u71 Z1172 71),(R u37 Z2710 37),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1184,(R (R Z2748 u113 113) u125 125),(R u1 Z15 1)⟩,⟨(R u26 Z446 26),Z1555,(R u120 Z3310 120),(R u26 Z446 26)⟩,⟨Z700,Z1868,Z3972,Z700⟩,⟨Z917,(R u62 Z2339 62),Z917,Z917⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1223 120),(R u120 Z2902 120),(R u65 Z71 65)⟩,⟨Z512,Z1584,Z3385,Z512⟩,⟨(R u71 Z742 71),(R u101 Z1940 101),Z4146,(R u71 Z742 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2401,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u60 (R u57 Z3003 57) 60),(R Z189 u67 67)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3505,(R (R Z571 u28 28) u140 140)⟩,⟨Z787,(R Z2193 u171 171),Z787,Z787⟩,⟨Z1058,Z2483,Z1058,Z1058⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1469 u30 30) u157 157),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R u7 Z340 7)⟩,⟨Z628,(R u106 Z1749 106),Z3746,Z628⟩,⟨(R u1 Z817 1),(R u106 Z2250 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1132 7),Z2647,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1196,(R (R Z2776 u50 50) u56 56),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z462 u42 42),Z1559,Z3321,(R Z462 u42 42)⟩,⟨Z704,(R u37 Z1885 37),Z4009,Z704⟩,⟨Z932,(R u62 Z2349 62),Z932,Z932⟩⟩,⟨⟨Z160,(R u120 Z1227 120),(R u57 Z2919 57),Z160⟩,⟨Z522,Z1589,Z3412,Z522⟩,⟨Z758,(R (R Z2034 u39 39) u56 56),Z758,Z758⟩,⟨Z1009,Z2418,Z1009,Z1009⟩⟩,⟨⟨Z285,(R (R Z1364 u28 28) u155 155),(R u57 Z3013 57),Z285⟩,⟨Z579,Z1641,Z3613,Z579⟩,⟨Z794,(R (R Z2217 u105 105) u123 123),Z794,Z794⟩,⟨Z1083,(R u57 Z2503 57),Z1083,Z1083⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1496 u89 89) u125 125),(R (R Z3232 u64 64) u191 191),(R u71 Z362 71)⟩,⟨(R Z649 u69 69),Z1773,Z3810,(R Z649 u69 69)⟩,⟨Z864,Z2256,Z864,Z864⟩,⟨(R u7 Z1143 7),(R u60 Z2667 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1210,Z2824,(R u1 Z43 1)⟩,⟨(R u106 Z479 106),Z1566,Z3325,(R u106 Z479 106)⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),Z4043,(R u7 Z714 7)⟩,⟨Z947,(R u106 Z2366 106),Z947,Z947⟩⟩,⟨⟨(R Z164 u3 3),(R u57 (R u26 Z1244 26) 57),(R u57 Z2925 57),(R Z164 u3 3)⟩,⟨Z535,Z1594,Z3430,Z535⟩,⟨Z770,(R u120 Z2056 120),Z770,Z770⟩,⟨Z1021,Z2435,Z1021,Z1021⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),(R u62 (R u57 Z3110 57) 62),(R Z298 u69 69)⟩,⟨Z595,Z1652,Z3651,Z595⟩,⟨Z798,Z2223,Z798,Z798⟩,⟨Z1107,(R Z2616 u179 179),Z1107,Z1107⟩⟩,⟨⟨Z387,Z1529,(R (R Z3236 u64 64) u191 191),Z387⟩,⟨Z656,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3825,Z656⟩,⟨(R u26 Z875 26),(R u106 Z2264 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1149 7),Z2700,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1217 120),(R u120 Z2834 120),(R u65 Z64 65)⟩,⟨Z496,Z1580,Z3352,Z496⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z4107,(R u7 Z725 7)⟩,⟨Z970,Z2388,Z970,Z970⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R (R (R u57 Z2929 57) u58 58) u185 185),Z184⟩,⟨Z546,Z1604,Z3469,Z546⟩,⟨Z777,(R u106 (R Z2165 u105 105) 106),Z777,Z777⟩,⟨Z1032,(R (R Z2460 u64 64) u176 176),Z1032,Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1425,(R u57 Z3117 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z599,Z1656,Z3666,Z599⟩,⟨Z802,(R u60 Z2233 60),Z802,Z802⟩,⟨Z1124,(R (R Z2641 u113 113) u123 123),Z1124,Z1124⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1551 u90 90) u126 126),(R (R Z3263 u123 123) u125 125),(R u65 Z424 65)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1839 u164 164),Z3948,(R (R Z678 u30 30) u142 142)⟩,⟨(R Z887 u50 50),(R u37 Z2291 37),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u71 Z1174 71),(R u37 Z2716 37),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1187,Z2753,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u26 Z452 26),Z1556,Z3317,(R u26 Z452 26)⟩,⟨Z701,Z1869,(R (R Z3974 u50 50) u114 114),Z701⟩,⟨Z919,(R u62 Z2343 62),Z919,Z919⟩⟩,⟨⟨Z156,(R u120 Z1224 120),(R u120 Z2909 120),Z156⟩,⟨(R Z514 u3 3),Z1585,Z3386,(R Z514 u3 3)⟩,⟨(R u71 Z745 71),Z1957,(R (R Z4147 u50 50) u114 114),(R u71 Z745 71)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2406 u39 39),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3010 57),(R Z190 u67 67)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3524,(R (R Z572 u28 28) u140 140)⟩,⟨Z788,(R Z2194 u171 171),Z788,Z788⟩,⟨(R Z1072 u69 69),Z2484,(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1470 u30 30) u157 157),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R u7 Z341 7)⟩,⟨Z631,(R u106 Z1753 106),Z3749,Z631⟩,⟨(R u1 Z821 1),(R u106 Z2251 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1135 7),(R u60 Z2655 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1199,(R u120 Z2783 120),(R u1 Z36 1)⟩,⟨Z467,Z1560,Z3322,Z467⟩,⟨(R u7 Z707 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z4010,(R u7 Z707 7)⟩,⟨(R Z938 u3 3),(R Z2351 u42 42),(R Z938 u3 3),(R Z938 u3 3)⟩⟩,⟨⟨Z161,(R u120 Z1228 120),(R u57 Z2922 57),Z161⟩,⟨Z525,Z1590,Z3413,Z525⟩,⟨Z761,(R u120 Z2051 120),Z761,Z761⟩,⟨Z1017,Z2420,Z1017,Z1017⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u155 155),(R u57 Z3014 57),Z287⟩,⟨Z581,Z1642,Z3635,Z581⟩,⟨Z795,(R (R Z2219 u105 105) u123 123),Z795,Z795⟩,⟨(R (R Z1097 u30 30) u150 150),Z2594,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1497 u125 125),(R (R Z3233 u64 64) u191 191),(R u71 Z365 71)⟩,⟨(R Z651 u69 69),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3820,(R Z651 u69 69)⟩,⟨Z865,Z2258,Z865,Z865⟩,⟨(R u7 Z1145 7),(R u120 Z2679 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1212 120),(R (R Z2829 u39 39) u56 56),(R u1 Z44 1)⟩,⟨(R u106 Z481 106),Z1568,Z3327,(R u106 Z481 106)⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R (R Z4044 u50 50) u114 114),(R u7 Z716 7)⟩,⟨Z948,(R u106 Z2368 106),Z948,Z948⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1245 26) 57),(R u57 Z2926 57),Z179⟩,⟨Z538,Z1595,Z3443,Z538⟩,⟨Z772,(R u120 Z2057 120),Z772,Z772⟩,⟨Z1022,(R (R Z2456 u64 64) u176 176),Z1022,Z1022⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1390 u89 89) u123 123),(R u62 (R u57 Z3111 57) 62),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z596,Z1653,Z3661,Z596⟩,⟨Z799,(R u60 Z2229 60),Z799,Z799⟩,⟨Z1109,(R Z2618 u179 179),Z1109,Z1109⟩⟩,⟨⟨(R u1 Z389 1),Z1534,(R (R Z3258 u123 123) u125 125),(R u1 Z389 1)⟩,⟨Z659,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3854,Z659⟩,⟨Z876,Z2267,Z876,Z876⟩,⟨(R u71 Z1169 71),(R u37 Z2703 37),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1219,(R u120 Z2837 120),(R u65 Z66 65)⟩,⟨Z499,Z1581,Z3373,Z499⟩,⟨(R u71 Z736 71),(R u37 Z1915 37),(R (R Z4108 u50 50) u114 114),(R u71 Z736 71)⟩,⟨Z971,Z2389,Z971,Z971⟩⟩,⟨⟨Z185,(R u57 Z1253 57),(R u60 (R u57 Z3000 57) 60),Z185⟩,⟨Z553,Z1606,Z3488,Z553⟩,⟨Z778,Z2170,Z778,Z778⟩,⟨(R Z1046 u5 5),(R (R Z2461 u64 64) u176 176),(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩,⟨⟨Z334,Z1426,(R u57 Z3118 57),Z334⟩,⟨(R Z621 u5 5),Z1657,Z3670,(R Z621 u5 5)⟩,⟨Z803,(R u60 Z2240 60),Z803,Z803⟩,⟨Z1126,(R (R Z2642 u113 113) u123 123),Z1126,Z1126⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1552 u90 90) u126 126),(R u120 Z3298 120),(R (R Z436 u89 89) u105 105)⟩,⟨Z680,(R Z1842 u164 164),Z3952,Z680⟩,⟨Z891,(R u101 Z2317 101),Z891,Z891⟩,⟨(R u71 Z1175 71),(R u101 Z2729 101),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,(R u62 Z2762 62),(R u65 Z21 65)⟩,⟨(R u26 Z454 26),Z1557,Z3318,(R u26 Z454 26)⟩,⟨Z702,Z1870,(R (R Z3993 u50 50) u114 114),Z702⟩,⟨Z922,Z2344,Z922,Z922⟩⟩,⟨⟨Z157,Z1225,(R u120 Z2910 120),Z157⟩,⟨(R Z515 u3 3),Z1586,Z3388,(R Z515 u3 3)⟩,⟨(R u71 Z746 71),Z2022,(R (R Z4153 u50 50) u114 114),(R u71 Z746 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2411,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R Z269 u5 5),Z1341,(R u57 Z3011 57),(R Z269 u5 5)⟩,⟨Z574,Z1636,Z3545,Z574⟩,⟨Z790,(R Z2195 u171 171),Z790,Z790⟩,⟨Z1076,Z2487,Z1076,Z1076⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1472 u30 30) u157 157),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R u7 Z342 7)⟩,⟨Z635,(R (R Z1761 u97 97) u114 114),Z3754,Z635⟩,⟨(R u65 Z840 65),(R u106 Z2253 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),(R u60 Z2656 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1205 u56 56),(R u120 Z2795 120),(R u1 Z37 1)⟩,⟨(R u106 Z470 106),Z1562,Z3323,(R u106 Z470 106)⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),(R (R Z4011 u50 50) u114 114),(R u7 Z710 7)⟩,⟨(R Z940 u3 3),(R u106 Z2356 106),(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨(R Z162 u3 3),(R u57 (R u26 Z1239 26) 57),(R u57 Z2923 57),(R Z162 u3 3)⟩,⟨Z529,Z1591,Z3424,Z529⟩,⟨Z764,(R u120 Z2053 120),Z764,Z764⟩,⟨Z1018,Z2427,Z1018,Z1018⟩⟩,⟨⟨Z290,Z1384,(R u57 Z3015 57),Z290⟩,⟨Z593,Z1647,Z3644,Z593⟩,⟨Z796,(R (R Z2220 u105 105) u123 123),Z796,Z796⟩,⟨(R (R Z1098 u30 30) u150 150),Z2613,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1498 u89 89) u125 125),(R (R Z3234 u64 64) u191 191),(R u71 Z367 71)⟩,⟨Z652,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3821,Z652⟩,⟨(R u26 Z866 26),(R u106 Z2260 106),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1146 7),(R u120 Z2680 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,(R (R Z2830 u39 39) u56 56),(R u1 Z45 1)⟩,⟨(R u106 Z484 106),Z1569,Z3328,(R u106 Z484 106)⟩,⟨(R u7 Z719 7),(R u37 Z1910 37),(R (R Z4059 u50 50) u114 114),(R u7 Z719 7)⟩,⟨Z952,(R u106 Z2373 106),Z952,Z952⟩⟩,⟨⟨Z181,(R u57 Z1248 57),(R u57 Z2927 57),Z181⟩,⟨(R Z541 u67 67),Z1597,Z3445,(R Z541 u67 67)⟩,⟨Z774,(R u57 Z2076 57),Z774,Z774⟩,⟨Z1023,(R (R Z2458 u64 64) u176 176),Z1023,Z1023⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1391 u89 89) u123 123),(R u62 (R u57 Z3112 57) 62),(R u71 Z320 71)⟩,⟨Z597,Z1654,Z3663,Z597⟩,⟨Z800,Z2230,Z800,Z800⟩,⟨Z1121,(R Z2619 u179 179),Z1121,Z1121⟩⟩,⟨⟨(R u1 Z392 1),Z1540,(R (R Z3259 u123 123) u125 125),(R u1 Z392 1)⟩,⟨Z665,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3866,Z665⟩,⟨(R u26 Z878 26),(R u37 Z2278 37),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u71 Z1171 71),(R u37 Z2706 37),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1221 120),(R u120 Z2839 120),(R u65 Z68 65)⟩,⟨Z503,Z1582,Z3382,Z503⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),Z4140,(R u71 Z739 71)⟩,⟨Z982,Z2392,Z982,Z982⟩⟩,⟨⟨Z186,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u60 (R u57 Z3001 57) 60),Z186⟩,⟨(R (R Z567 u28 28) u140 140),Z1614,Z3489,(R (R Z567 u28 28) u140 140)⟩,⟨Z780,Z2183,Z780,Z780⟩,⟨Z1051,Z2463,Z1051,Z1051⟩⟩,⟨⟨(R u7 Z337 7),Z1428,(R u57 Z3123 57),(R u7 Z337 7)⟩,⟨(R Z625 u5 5),Z1658,Z3689,(R Z625 u5 5)⟩,⟨Z804,(R u60 Z2242 60),Z804,Z804⟩,⟨Z1128,(R Z2643 u113 113),Z1128,Z1128⟩⟩,⟨⟨Z440,Z1553,(R u120 Z3299 120),Z440⟩,⟨Z682,(R Z1844 u164 164),Z3953,Z682⟩,⟨Z902,Z2329,Z902,Z902⟩,⟨Z1182,(R u101 Z2736 101),Z1182,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076677 ok2076677)
