import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551887888456) (lf 155653) (lf 155653)) (lf 1433647) (lf 6376104027) (lf 17114816731)) (node (lf 13825851536) (lf 12416622761) (lf 53332622835744) (lf 3227941)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 136904835899561) (lf 1474567)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 69826572574823) (lf 102266124582956))) (node (node (node (lf 13221568645) (lf 17047347326) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 53332555767885) (lf 572024230805094462)) (node (lf 369322658980069395) (lf 1126004372998078618) (lf 15369789603) (lf 3244349)) (node (lf 15100813469) (lf 12027736546106338197510) (lf 16846266603) (lf 12482723864)) (node (lf 22542605918217) (lf 62128917192721) (lf 62129856946257) (lf 13423247432))) (node (node (node (lf 40134926016521) (lf 136354743648356) (lf 40134926016521) (lf 40134926016521)) (lf 11879686313) (lf 139103053766813) (lf 1974497)) (node (lf 18143619751945) (lf 17114325179) (lf 130307497435301) (lf 3162443)) (node (lf 1351717) (lf 647245) (lf 68727060930637) (lf 12080873500)) (node (lf 32438613270563) (lf 1794259) (lf 811091) (lf 116560715481146))) (node (node (lf 95118293049477) (lf 12550824099) (lf 69825498701915) (lf 3211535)) (node (lf 18143888236565) (lf 581699) (lf 1071984270166999238) (lf 3318163)) (node (lf 99517413531813) (lf 1679437) (lf 132507057823949) (lf 12080971816)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 136904768684216) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 15033172047) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 16846135515) (lf 9372081034554964132026)) (node (lf 5435957257) (lf 1531963) (lf 15101305041) (lf 3227943)) (node (lf 423372451981025306) (lf 112713432342661) (lf 8855486620552901755048) (lf 1695751)) (node (lf 96218610196643) (lf 778319) (lf 69826438324271) (lf 13892943916))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (lf 62125695688749) (lf 53332555702301) (lf 17114816735)) (node (lf 46731190509587) (lf 8389091373) (lf 8634112179769926238370) (lf 3162431)) (node (lf 2617548835) (lf 44535120453701) (lf 15772442795) (lf 647192)) (node (lf 216195324652584968) (lf 123709085556937) (lf 62129789829200) (lf 15033860192))) (node (node (node (lf 110510650499205) (lf 136354877866086) (lf 110510650499205) (lf 110510650499205)) (lf 11879653521) (lf 139103322218701) (lf 3195139)) (node (lf 17593863929864) (lf 12819325103) (lf 1044961022799544484) (lf 3293515)) (node (lf 24741763391493) (lf 876623) (lf 68726792429613) (lf 109961632350236)) (node (lf 10994520702001000833058) (lf 50583239802948) (lf 2056419) (lf 131953878499386))) (node (node (lf 253969) (lf 828761849185206420) (lf 12913153249393756454942) (lf 3326223)) (node (lf 3394345040695296950284) (lf 1630403) (lf 132506789404901) (lf 3309933)) (node (lf 125906229469349) (lf 6241755205) (lf 132507057627309) (lf 109962437656616)) (node (lf 7315234853) (lf 1728711) (lf 8389615707) (lf 16107044931)))) (node (node (node (node (lf 1409359877) (lf 15436734566) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 14698569883) (lf 8389501021)) (node (lf 2951695242168969035784) (lf 3959840811) (lf 7181475939) (lf 3309867)) (node (lf 53328528793625) (lf 125908377247941) (lf 1925227) (lf 15435874311)) (node (lf 127005338443943) (lf 1827023) (lf 132507192090855) (lf 126455380754476))) (node (node (node (lf 73735) (lf 125359358771296) (lf 73735) (lf 73735)) (lf 62125695672337) (lf 68725718556701) (lf 2089209)) (node (lf 10182981046450943836164) (lf 173731159048220) (lf 55531981545509) (lf 3178821)) (node (lf 3615787041520735256611) (lf 43985364631560) (lf 68727060930667) (lf 15301640216)) (node (lf 128104447402149) (lf 123709085524113) (lf 16175194349) (lf 16644472952))) (node (node (node (lf 109960827576452) (lf 138554572243056) (lf 109960827576452) (lf 109960827576452)) (lf 8855234388183685070992) (lf 121510330736797) (lf 3293443)) (node (lf 32437673615379) (lf 1564849) (lf 61029808136231) (lf 3244369)) (node (lf 10773096719422698307588) (lf 1794253) (lf 110016824881924623630434348) (lf 123155772080156)) (node (lf 102816082665643) (lf 119311307530437) (lf 1859763) (lf 13422362691))) (node (node (lf 385031) (lf 1564839) (lf 1144037465621479630) (lf 3244315)) (node (lf 86322065875085) (lf 46734412161093) (lf 132506789404873) (lf 3342703)) (node (lf 125905692565637) (lf 14832771277) (lf 139104127393965) (lf 123156577386536)) (node (lf 95119232770189) (lf 14564368585) (lf 8523833403) (lf 16913031292)))) (node (node (node (node (lf 4630683653) (lf 16644694136) (lf 4630683653) (lf 4630683653)) (lf 11745452199) (lf 68725987057755) (lf 139105067180253)) (node (lf 7674638256168252833928) (lf 102816351084699) (lf 7181459491) (lf 3309873)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 7449960491) (lf 10469212184)) (node (lf 15503581351) (lf 62127843418129) (lf 8855513644349823500462) (lf 139649520484396))) (node (node (node (lf 22541666164741) (lf 138553498501216) (lf 22541666164741) (lf 22541666164741)) (lf 97318524526761) (lf 123709890978005) (lf 2072817)) (node (lf 117110136283269) (lf 1432179320012783646) (lf 55531914428452) (lf 3342661)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 68726792478765) (lf 16912449560)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 974947) (lf 13087752250))) (node (node (node (lf 9887797121271134789636) (lf 139654889193596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550840499) (lf 9298167940976811344028) (lf 3178765)) (node (lf 120409073885339) (lf 1450145) (lf 531485236082032678) (lf 3277149)) (node (lf 125905424130211) (lf 1794243) (lf 139104127639781) (lf 136349911810076)) (node (lf 129205167038635) (lf 990910679573217476) (lf 8121147495) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 16711622837) (lf 53332689952801) (lf 3211553)) (node (lf 990879889489084564) (lf 55531042086981) (lf 128108608430249) (lf 196615)) (node (lf 8412526037914533249156) (lf 13758931085) (lf 1957999) (lf 136350717116456)) (node (lf 1062946280693907620) (lf 16711885001) (lf 16980599019) (lf 116561655005256))))) (node (node (node (node (node (lf 286725) (lf 139651399532616) (lf 286725) (lf 286725)) (lf 3288719399) (lf 4501428942933745877018) (lf 17114816699)) (node (lf 1187857) (lf 16711622837) (lf 53332488618016) (lf 3309861)) (node (lf 6375612447) (lf 97926681115943859833552900) (lf 128108474212521) (lf 12482723847)) (node (lf 56628003266595) (lf 1695823) (lf 62129856897071) (lf 11543273516))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 68725987057749) (lf 572024230804963390)) (node (lf 1220629) (lf 1126004372998013082) (lf 15772475619) (lf 3277117)) (node (lf 15100813457) (lf 15503794375) (lf 15906726059) (lf 548888)) (node (lf 26940786663433) (lf 101553310987325458780586000) (lf 62129856946225) (lf 1474639))) (node (node (node (lf 40134926082057) (lf 138553766936676) (lf 40134926082057) (lf 40134926082057)) (lf 97318390276241) (lf 123709890928845) (lf 1144052860462170336)) (node (lf 2147688468) (lf 1564847) (lf 1062977070778040516) (lf 3195211)) (node (lf 24741763391523) (lf 745549) (lf 68727060930605) (lf 102265050841116)) (node (lf 58827831877675) (lf 1744981) (lf 811059) (lf 123157785346106))) (node (node (lf 112711552966797) (lf 101716973625493) (lf 53332690034719) (lf 3244303)) (node (lf 2214830101) (lf 680003) (lf 1071984270166999206) (lf 3342687)) (node (lf 95119098552453) (lf 5436448837) (lf 132507057823917) (lf 102265856147496)) (node (lf 1417261) (lf 1827033) (lf 2056315) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 15034081376) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 14832853147) (lf 2072701)) (node (lf 3288604689) (lf 4228341811) (lf 8302034753247350751392) (lf 3309863)) (node (lf 1318945) (lf 125908377215173) (lf 9150634525732254580904) (lf 14227767303)) (node (lf 11342766243) (lf 909391) (lf 69826438291503) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (lf 62125695688745) (lf 68725987057693) (lf 17114718399)) (node (lf 15944596496389) (lf 8389091357) (lf 1876069) (lf 3277119)) (node (lf 2885984291) (lf 44535120437257) (lf 9224444023324234498218) (lf 1695768)) (node (lf 22542538801160) (lf 132505178579145) (lf 62129789829168) (lf 15302295652))) (node (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (lf 16174686377) (lf 123709890863261) (lf 3227907)) (node (lf 1269787) (lf 17114325179) (lf 1062975421309026468) (lf 3342667)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 59930162339885) (lf 10469629980)) (node (lf 10994736874783114616866) (lf 50583239802900) (lf 2056403) (lf 136351925076026))) (node (node (lf 385041) (lf 99517749035156) (lf 12913288357382577569822) (lf 3277077)) (node (lf 88521223397525) (lf 1728707) (lf 136904835916005) (lf 3211631)) (node (lf 125905424130181) (lf 7315497029) (lf 139104127590605) (lf 11274936360)) (node (lf 3984712917445207425036) (lf 1827015) (lf 8389615675) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 16107044943) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431853606) (lf 16846119067) (lf 68727664902236)) (node (lf 11879456905) (lf 4501284809600976371738) (lf 6778806307) (lf 3326251)) (node (lf 18143888220177) (lf 125907840311429) (lf 7449976939) (lf 16107044871)) (node (lf 15503532199) (lf 1958095) (lf 140203907735783) (lf 131952938975276))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 105180088500219139439820828) (lf 2089201)) (node (lf 99516339626117) (lf 1564735) (lf 59930162274341) (lf 3195205)) (node (lf 11208532131) (lf 43985364615176) (lf 62129722712109) (lf 15435874328)) (node (lf 128105521160357) (lf 132505178546321) (lf 16175177961) (lf 16912908412))) (node (node (node (lf 1155085) (lf 139654083887216) (lf 1155085) (lf 1155085)) (lf 3959840803) (lf 139103053717661) (lf 3326211)) (node (lf 50031738740763) (lf 1564833) (lf 531485236082262086) (lf 3342673)) (node (lf 10773348923200854310916) (lf 1925325) (lf 110016824868412175078228012) (lf 125354795368476)) (node (lf 129204361732267) (lf 121510599237781) (lf 1728691) (lf 13423370312))) (node (node (lf 385055) (lf 104465954128038) (lf 1843297) (lf 3277083)) (node (lf 121506572230805) (lf 55530505183301) (lf 132506789404841) (lf 3252619)) (node (lf 125906229436549) (lf 15906513101) (lf 9298240007368016167116) (lf 125355600674856)) (node (lf 130303739125925) (lf 16711885013) (lf 8255266875) (lf 17046683715)))) (node (node (node (node (lf 4630814725) (lf 16912449615) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 53332555816989) (lf 139105000063196)) (node (lf 1812111379) (lf 138001260044443) (lf 106993846205060452603936802) (lf 3326257)) (node (lf 10625473221738958618640) (lf 8412670172895966150788) (lf 4501501009324950700074) (lf 11274616856)) (node (lf 1035923583082487970) (lf 62128917192777) (lf 9372026984762365821102) (lf 12483723322))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 11879702701) (lf 123709890977949) (lf 2072801)) (node (lf 98966516703364) (lf 1432213954964602910) (lf 59380406452260) (lf 3211591)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 68727060930661) (lf 17046683672)) (node (lf 8560118009301034123400) (lf 12470404363979179180050) (lf 974931) (lf 109963645616186))) (node (node (lf 95117487743109) (lf 12148170915) (lf 9298167940976811278492) (lf 3244301)) (node (lf 14631010459) (lf 104465954111648) (lf 128108608643239) (lf 3162463)) (node (lf 99517413499043) (lf 1925315) (lf 130307900350637) (lf 138548935098396)) (node (lf 129205167055019) (lf 990910679573217428) (lf 8523800679) (lf 14228676692))) (node (node (lf 1433745) (lf 1515689) (lf 53332555735073) (lf 3293473)) (node (lf 990879889489084556) (lf 46734412128261) (lf 132506789388489) (lf 10469212167)) (node (lf 1368103) (lf 15906611405) (lf 62129856929895) (lf 138549740404776)) (node (lf 1062946280693907596) (lf 123709622493385) (lf 16980599003) (lf 123158724870216))))) (node (node (node (node (node (lf 286739) (lf 14227767375) (lf 286739) (lf 286739)) (lf 4228259887) (lf 14967087323) (lf 16846250171)) (node (lf 2214731785) (lf 136901614280873) (lf 15101321425) (lf 3326245)) (node (lf 6375596059) (lf 117111747322053) (lf 132506789159081) (lf 1597447)) (node (lf 10846892702916925472774) (lf 663631) (lf 69826572574767) (lf 13087637548))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 53332555767837) (lf 572024230268092478)) (node (lf 15944596496403) (lf 1126002723126591642) (lf 15504007331) (lf 3309885)) (node (lf 123156108116112) (lf 1035941177416278210) (lf 16846282987) (lf 1597464)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 62129856716849) (lf 1695924))) (node (node (node (lf 79791760533807327459983364) (lf 139653278580836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686289) (lf 139103322218709) (lf 3162371)) (node (lf 1677885448) (lf 2089151) (lf 1062977070778040484) (lf 3244363)) (node (lf 55528088969251) (lf 876621) (lf 62129722466349) (lf 10469531676)) (node (lf 32438747488291) (lf 46734814781461) (lf 679987) (lf 125356808634426))) (node (node (lf 918828891648401540) (lf 101167217918116) (lf 69825498701855) (lf 3260687)) (node (lf 6241394717) (lf 811075) (lf 1044962122311188646) (lf 3228003)) (node (lf 125905692598437) (lf 6241787981) (lf 139104396091597) (lf 11274838056)) (node (lf 3288703013) (lf 1777863) (lf 8523849851) (lf 15435874371)))) (node (node (node (node (lf 1597603) (lf 15301640271) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 16846151899) (lf 8389615725)) (node (lf 5436088337) (lf 4228341803) (lf 1859683) (lf 3326247)) (node (lf 18144022470681) (lf 117111478853765) (lf 9150666052579047833768) (lf 15033171975)) (node (lf 127004935774371) (lf 1712335) (lf 110620845065368920025317422) (lf 123156845821996))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 26941055115281) (lf 68725718556749) (lf 1148555359906676926)) (node (lf 46731190542357) (lf 8388976669) (lf 59930162520133) (lf 3309887)) (node (lf 3422855203) (lf 43985364631620) (lf 1941613) (lf 14227767320)) (node (lf 26391030841352) (lf 114912724066449) (lf 62129789599792) (lf 15436513382))) (node (node (node (lf 110512261177481) (lf 139653412798566) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 139103322218653) (lf 3252619)) (node (lf 32437673631771) (lf 140200551866543) (lf 1062977070777794724) (lf 3178833)) (node (lf 55528088969221) (lf 1695949) (lf 68726792233005) (lf 13892812828)) (node (lf 10994736881380318601250) (lf 46734747664404) (lf 2056371) (lf 138550948364346))) (node (node (lf 647185) (lf 101167217803412) (lf 17114603743) (lf 3162395)) (node (lf 88521223397517) (lf 1859779) (lf 128108608659657) (lf 3285391)) (node (lf 99517413499013) (lf 5167947789) (lf 139104127590573) (lf 13892911144)) (node (lf 97318390292645) (lf 122060287918278) (lf 8523833451) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 16107823216) (lf 4630585349) (lf 4630585349)) (lf 11879702699) (lf 1810525) (lf 16980599021)) (node (lf 14026940553) (lf 105015911211163) (lf 7181492323) (lf 3178801)) (node (lf 53328528777241) (lf 125908377182341) (lf 7315742819) (lf 16912449543)) (node (lf 11745419427) (lf 1712209) (lf 132507192058031) (lf 136350985551916))) (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 11215841098488869093392) (lf 105181121531399715726917660) (lf 2089185)) (node (lf 117108525670533) (lf 69823216705583) (lf 59380406698052) (lf 3227973)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 68726792478821) (lf 16107044888)) (node (lf 6789194545579406164104) (lf 1728595) (lf 8892402629997261095088) (lf 17047126142))) (node (node (node (lf 9887797112474236461060) (lf 138555109113976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959840787) (lf 139103053652125) (lf 3350935)) (node (lf 10404224882845128286226) (lf 1515697) (lf 531485236082262054) (lf 3342675)) (node (lf 95119098552483) (lf 1794255) (lf 132507057873125) (lf 126454307012636)) (node (lf 102815948431523) (lf 119311307415701) (lf 137454121795762) (lf 1695811))) (node (node (lf 647199) (lf 1515701) (lf 53332690051153) (lf 3326235)) (node (lf 88521223348365) (lf 55531042054213) (lf 136904835915977) (lf 3187075)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 8855504637150434525356) (lf 126455112319016)) (node (lf 97318390243469) (lf 15101272265) (lf 8255135803) (lf 17047249022)))) (node (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 68725718605909) (lf 2089087)) (node (lf 3422724115) (lf 855786745484361882) (lf 15504023779) (lf 3178813)) (node (lf 10625756950164884652048) (lf 1630279) (lf 16040960235) (lf 11543085080)) (node (lf 1384489) (lf 53331750363153) (lf 9372026984762097385646) (lf 1474627))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 11879702697) (lf 139103053766869) (lf 2040049)) (node (lf 116558702747780) (lf 1564859) (lf 128108474425541) (lf 3227975)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 62129722662989) (lf 92369446043676)) (node (lf 8560118009301034107016) (lf 1745107) (lf 1007715) (lf 12482895930))) (node (node (lf 95118293082253) (lf 1532083) (lf 9298167940976408625308) (lf 3326221)) (node (lf 14631256219) (lf 1597507) (lf 131407277777063) (lf 3211615)) (node (lf 125905692565667) (lf 1925339) (lf 139104127639725) (lf 139648446742556)) (node (lf 129205167022243) (lf 972894631594852500) (lf 2039929) (lf 15033172035))) (node (node (lf 1695889) (lf 2039993) (lf 53332622934096) (lf 3326241)) (node (lf 990879889489035404) (lf 55531042021381) (lf 132506789388457) (lf 11274616839)) (node (lf 25841275035683) (lf 14832738445) (lf 69826572574827) (lf 139649252048936)) (node (lf 1062944631225090188) (lf 1117015867454554312) (lf 16980598971) (lf 131954818023496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228774996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 14832853203) (lf 16846119099)) (node (lf 3288473609) (lf 16711622825) (lf 15101305049) (lf 3211559)) (node (lf 6375858207) (lf 125907840344261) (lf 136904835670185) (lf 13422362631)) (node (lf 10847144907794593103878) (lf 647239) (lf 69826438324327) (lf 109962706092076))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 26941189365801) (lf 68725987057741) (lf 572022031244836926)) (node (lf 46730922074131) (lf 3959791645) (lf 15772442787) (lf 3326269)) (node (lf 1335331) (lf 1646665) (lf 16040943787) (lf 13422362648)) (node (lf 26391030841380) (lf 101553901350691461298487312) (lf 62129722499121) (lf 14228553812))) (node (node (node (lf 92918464454789) (lf 131956831289446) (lf 92918464454789) (lf 92918464454789)) (lf 16174686381) (lf 123709890928797) (lf 3187075)) (node (lf 2147688456) (lf 17114325167) (lf 8707908163813707907236) (lf 3260747)) (node (lf 55528357404707) (lf 745551) (lf 68726792429645) (lf 13087506460)) (node (lf 58827831861283) (lf 51132995510293) (lf 549504032302579762) (lf 126456320278586))) (node (node (lf 139271) (lf 101167217918100) (lf 69825364451359) (lf 3293455)) (node (lf 6241361941) (lf 1614019) (lf 1071983720075411622) (lf 3178861)) (node (lf 99517145063557) (lf 7315529805) (lf 139104396091565) (lf 13087604776)) (node (lf 7315267629) (lf 1827027) (lf 8389615723) (lf 15436636262)))) (node (node (node (node (lf 13020446852) (lf 15302516836) (lf 13020446852) (lf 13020446852)) (lf 7449468967) (lf 14967070875) (lf 8389615709)) (node (lf 5436219409) (lf 4228341787) (lf 6913040483) (lf 3260715)) (node (lf 53328528793629) (lf 125907571875973) (lf 9150666052578913616040) (lf 15301640199)) (node (lf 11745435815) (lf 1695943) (lf 110621361574202983892762670) (lf 125355869110316))) (node (node (node (lf 7231862348606289805445) (lf 139652204838996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695672361) (lf 51132995575837) (lf 2089213)) (node (lf 46730922074117) (lf 173726729863196) (lf 59930162520101) (lf 3350935)) (node (lf 6644080675) (lf 40136872591368) (lf 62129722712165) (lf 15033171992)) (node (lf 26391030824968) (lf 132506252353737) (lf 62129655382064) (lf 16107602032))) (node (node (node (lf 92368641532036) (lf 136355548954736) (lf 92368641532036) (lf 92368641532036)) (lf 16174686353) (lf 139103053717709) (lf 3285391)) (node (lf 50031738724379) (lf 1564857) (lf 1892455) (lf 3211601)) (node (lf 55528357404677) (lf 1679555) (lf 110016382146554406048989228) (lf 116558702215196)) (node (lf 96218878664867) (lf 50583239688212) (lf 1859795) (lf 139650460008506))) (node (node (lf 253959) (lf 1515687) (lf 17114587355) (lf 3195163)) (node (lf 121506840682651) (lf 1613893) (lf 128108608659625) (lf 3309935)) (node (lf 125906229502117) (lf 7315628109) (lf 130307497500845) (lf 116559507521576)) (node (lf 130304007577771) (lf 15101272277) (lf 8523833435) (lf 16912449603)))) (node (node (node (node (lf 2483200005) (lf 16643981391) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 53332555817045) (lf 16980599005)) (node (lf 11879587985) (lf 138001528610971) (lf 6913024035) (lf 3211569)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 7449960547) (lf 17046683655)) (node (lf 15503515811) (lf 62128917192781) (lf 140203773485231) (lf 138550008840236))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 11216124826914795126800) (lf 105181121517887267174711324) (lf 2072825)) (node (lf 117110136348821) (lf 69823216705567) (lf 59380406698020) (lf 3293509)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 59930565189677) (lf 16643981336)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 1007735) (lf 12482797626))) (node (node (node (lf 9887797121270329483268) (lf 139654620758136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482931) (lf 9298167940976811344076) (lf 3227913)) (node (lf 10404368998033204142098) (lf 1515681) (lf 531481387455791142) (lf 3178845)) (node (lf 99517145063587) (lf 1925327) (lf 132507057873069) (lf 131951865233436)) (node (lf 129204227498147) (lf 121510330671253) (lf 8523817079) (lf 1695939))) (node (node (lf 647215) (lf 12416622761) (lf 53332690051105) (lf 3178785)) (node (lf 720662262378037388) (lf 46734143692805) (lf 136904835915945) (lf 3219847)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 9298240007368015970476) (lf 131952670539816)) (node (lf 792728653582860428) (lf 16711950553) (lf 17114833147) (lf 13893173320)))) (node (node (node (node (lf 11074084997) (lf 17046683727) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 51133398294557) (lf 572024230805094494)) (node (lf 5570207763) (lf 1126004372998078634) (lf 15772459235) (lf 3195197)) (node (lf 10805813393) (lf 12027628456416746422278) (lf 15906726115) (lf 1474584)) (node (lf 26940786663461) (lf 62127843385361) (lf 1974385) (lf 1597620))) (node (node (node (lf 40133852274697) (lf 131956697071716) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 121510733455517) (lf 2040033)) (node (lf 116560313360516) (lf 12819325103) (lf 130307766132901) (lf 3342663)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 62129722662957) (lf 94568469331996)) (node (lf 32438747504683) (lf 14698586323) (lf 1007699) (lf 13893058618))) (node (node (lf 112710479126669) (lf 1466531) (lf 1826911) (lf 3162383)) (node (lf 1286173) (lf 565315) (lf 131407143526567) (lf 3277151)) (node (lf 125906229436579) (lf 1053962173398220994) (lf 139104396091621) (lf 94569274638376)) (node (lf 1053937981860438178) (lf 990909030104334484) (lf 16712016089) (lf 15033983072))) (node (node (lf 1695919) (lf 16711622825) (lf 53332622934048) (lf 3178789)) (node (lf 2214846491) (lf 97926090784102505085681668) (lf 136904835899593) (lf 11543085063)) (node (lf 56627600613411) (lf 15906480269) (lf 62129856929839) (lf 12081004588)) (node (lf 1062946280693858444) (lf 1794139) (lf 17114816747) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234612e88d08d870e2c361495185ca25424b6c50512d9131e27784c6834300c40d042c984ba0b22457c25b115d229613d88a4830f00cc0c34185806606121ddc2e30775126e172849a874b0e141d2430185be0c022c6c38b0b19163e1c5858e88d70e242354469871211a2181c2df06050bfe16f82fe808b00c40224321806a0c8218fc035063d0e8e1c283a2874f0e141d349bf859626fa456c25b11590c5e17383168b330e4c2cc4471872211c218cc2e70631166e1c9859a8b3b0e4c2ce44a985da12a2192c2e9064925c610e8970938f16044e2c48f09a9270e19184e09383144c30f42a3854601e24dfc6030c5926ee31085ab045626ea4dec3b90b8d26ee30f85ab020e08cc332c665057126e620780dc936f0ce43fb46498c92001a4dac047036926ce2f282169363028c07c49af811206ba4d6c5a90b5e15f41198882842f108c3094097812e085a4d5c4a1027d26a601480be934f0dcc04c49a583aa0a7a4d1c605053d26860eb813e8d870d2c2c686c30dee1baa4cfc10b018526761bd837d03f5266e2e682729333097430281d9053d265e2f28612932b08e412180809327158c2664991930a0f22376c6ed00f1263e03c811b0ddb197c37a86768d57191c35846658d5601e2151c6ed0cc90a7615185cd053921ae123811f10d526361bd84569317102420582a093130d341aa845690d70ecc435431b85ce0c6a4c3c037067926162e083c50971131e0b2849d098d260e0c7827293030acc4bfc5790c41101e203840507d925f6360873091fb175c47e497b85860202451c249114525e62df83c892ef092404049758a92150c41f497386ba115a470c39b0b5d117627d84c288b311741a884588097012c47049718a4e077a4b7c2f5121905560aa81d503ed25b6126896b809a06ea4b4c5e50c45191637a8645000d1ad637986b48caf1bcc32b4967803a013a4b2c3bd07bd258e140826c8d971b2c1a5496184b209aa4afc52d0c3525761f888be92b70ef41f883da92b30e74198495787ba174c1354955831e254e15e827292a3125424b8860929f108c1e5494d8b7e0f2a48bc2f5122d252e021894987360cca4a3c17f09ad1a5616d823b848a08ec0404235846a1a5403c4945822a120a45cc63b107521f605188ec8c2b18542fb88210fea23dc41788b90b920c44265887d0f69250e1f983da8cc3198403c4941891e134a49fc0b704cd24f6177832e9277037407d493980c607f249bc92b04cd24d603c86cd0dea197a283c50712670fe42f0493184ee24be0c9827291ff058448d48f791fe17342fb88f70efa217614087f510b923de47f85cd11ee24b613a826491ef23fc13a88ff0bee23dc3fa85cd04ce00a431c8853045e1e64456800e925700a405e48f78bee050447f85cd0bfa1fd441088b9034e09d41338617005205ec1e185fb04e6037416182d311ee02f2494c5cd124f05a448d492582de09aa491c4e9098924860568904923f09e4132491d8736120a362c6c50695246e13b8264923305041324917891e12d248ac2f50975244e0bd81a692231094484490f891e14fc25b490d897217041e6490b822a030a484c2f5079d241e1598272920b0454480490385de0f3a480c043019123fe2fb87b491fb176442648fb80c603f247cc0dd01f123de040805f80be03ea47ac18b04e523ce18884ca829305240d746c78db2193e1a5864f0d8d23c603181fe91df172c18283f107b1078610c813b03c123b602180c491d70c3c26448e991ae05ac0dc84c509920ddc010831691cf0e6c19846c1893a0c8c27684e480ab0e5c1d0834b00aa1b0437a865891bb10f446e48e584ba0af415048e384b20992355c6650dda1aaa470c16b0371237e18883d891bb0efc1ef48db893a0c2c46cc4ed0991235e0b58315099108fe11f80808aab155424f84c28c8f191c360834a91ab123c25b48d3874216ba0d0c1a102520612313c32f01120cb2312c6270b6e1892461c2411185234604082c983a20b22455c2811155233e18584c2919b16042d448cb8b92186a464c6c306950b26164829e918f17f43018642918b0c8c3d648c382aa06d2460c1d5054922fe22983bd07b522f62fe860310b122ee15f808091670a8445982a4917317e42fd835e858f0b1c04048b78846120a45ac1d503f122ce10d80809163127426148af82b609aa456c15b04c922ae1208161037922a618584c8914f123c25c4217842e0202452c23d031e06ea451c23d010122860ab8264913f0ab444ec2a70f99226e12d826491330c8c2724897884a0f3a337c6f70cdd22561208161050206d2449c24104961e4a448c1610f1d1f6e3ed800e8f731ee4007468f8dda1a3a447c7ab09f61eba446c7b3111718dc3d8488984ae0992443c25704d5221625084c8910701e41a586610dee1b0a1e8c5cf07a2132242ec85d04c922062fe85d490ff127427784e290fb057c0b9800e90f7117c30f4879877a175243bc4530c3521d61f985e090e70ef41f64871816e09aa437c05d03fd19a635f865580f21954334486d80ba0202435c05d013121a608f808090cf0bbc1e648658ac605bc26248638146099a326c1ff03f604d40f0464b800e19343254861800e0d2c32586f30d891a5632f86f50d29217e0b08264852b0a540fd485d82ae059c007435b86b6003a214c3970852120a42dc30b07b1) (ReplayFast.packedGroup 6 0x20d217dc0c30bae28dc5288a71145217c452c811514fe0ad4311862108ee162c1058589040e0f3c1e585c50772279c06b86710ce6198c327869d05f60db41b582b10c96050c0f54a7f8bae29445388a290be229643308a7f0b8a094c12a83cb079a192421082f705fa29ea53fc5d714e217c452c8a290cc2294453f83b9018a00e431c8649024e095c13a826504ce2a06014800e94ff28dc5288a590796171c21084770d52145c30f49c19382030c2eb8a710be229645148a4f0ca619dc53a811c819f0edc067841f14d6100a53eca6b08d129d606f892b84ae09d4133892b04c927064e080c294a30b8c16f83cc938304542eb8a2914e217c452c8a4f0ca61a7451b866113820b8c52882b0938328dc52c83cb079a108423d847705be26b44e086a8946728cc53a4a7b9452194c358830114f300e40624a778c5e18e44294a758c5e1ed252ec56d0c35295e52b8a2911da2972539c6dd08d129c62f88a6f94b6030a536c1270ded274615189d094d70edc20083ca94d300f4533c119018d298652480a7015e294c3244a49946e2922519c05f0bae17c452c87010c7618e43d487af08ba293c53080a3015a029c057874101fa014c519866114ab046452a4a338be21ea405180f9019629943ce870114b219245288a530efe28cc3d54a65876e105c230840294c7050c1584a618bae293c3d4845d0f3a1c042f88a59146e27e43308a490f5629443bf8a3312161d02519c56d145e186c2fd8a3313dd297e01e80c494bb194c33086b10c920ee41e583cd06d20c0252dc1010206188a376c6ed023929661c583890c3d295e17182e50b8d295601e823307420242529c25314a511762f8846508b9294e0a28493130a171a528c22f140614cc2a286a8940716bc2d583971405293e2f882b50b0a1882524ca490b8a094c12a83cd05fa1922524ca4d147229244864a4d828a053432483b90b8e12c41e64a4b947212ec524c2f90d51232e46584ca80bf017c3bd86370ef127fe3b689fe948f02cc0b6826c948b14f436249ff8016003436d405f80be21544ff8a3f8c7a21424ffc7cd0f6620b44ff8a3e94871e5c0b6815b0e8d27fe4ff8a43108527fe39c863f107227fc400804305ea25224ffc27907f2178427a884b0b02176c24789ff02f613524ffc27904ae09cc15989fe948728340b98a4182be1d1a4ffca0f13fd28fe318885893ff0fe44ff884a80bf18dc02f87b0947b16042ed861e947712042d28624947314bc24884b6946f0edc20b83ca946b15f429785aa88bb0adc3114223860e117202fc2570f96206413a862f0c72099c1328857109e00a42f882230bf217ec4e7805f01790fa618384ed0985017e13a8257103227ac099827312f6037402f422384ae0994133861b005202f412b89eb027204cc2ea82730566088c1f484e713fa2122519c063127528c601b80c8945f17e42ac861a945b05cc0af870493a7002c4e94a2b8222030a4ebc00b13ad28a601880c4944f0e94366c6470d990e9e1d3862b0da528962b5855913df1e944f74a23829612da510c257035e05041348a1f8146031250ec16d04c9286e1cd85ac943311c41f64a17815a10941e54a15893a13ac2624a1382e623aa508c2790bc1283e2f889fc926713fc4994a0d84f22222505c16f04c9282627084e50442166a503c22f0a7e2382502c2f50971280e2be86a894030fe44ffc4f50bc127f62ed85810c41276600589d8939f002c4e749fb88c2119444149f9807a27de08c80c893eb010c0d741c18382125c09849f3807206aa4efc00b13bd27c61dc83ca93df003400586f693db04540888119056219b433049eb81661c124d8c0cb136127a629f891493cf17c43108293041614644f2c0790dde16324f1c25b0e8d27861cb888293bf003436a49dd8a5a16ba4edc00d0e49276600687b893af003437949d58086239a4e9c00d0fb5274636f8468939f003438249cd85ee0f3a4e5c22f0b5d0e1e1c386690641243e0a5890e93930a0c13348c98b960f6a3fac1d5134600323f8c49f0ba91fb613083588fd7036430388e48fcf0dec1bb83de8fc709743efc2cb0c060a7a3ebc4910b8d1f4e24985c68f3f098415247858ba60f7a2d8c2e707bd0d7e0e881d50d7a02020bcc1fb03ee155c2b1800d001605e2111c2230b610c961c7832486430e1c190431f870e0c7a190c2e106410c7e170831e801b00341af400b80160d7a007c7eb001d1d9e3ef800e8e8f1fc400747258e4a003a382c7ed001d1bde3cf800e8deb1f9c00746f38e8e003a372c7e3001d1b863fa800e8db71d9c00746d58f0a003a364c7d3001d1af63eb800e8d5f1c14007435986b2003a174c2e9001d0b7616e800e85d70bac007434f869e003a173c2e7001d0bb6176800e8c571abc31546a78d5e1a9a34dc6af0d351a4e35786928d1b1abc34646858d5e1a1233ec6af0cf919d635786748cbb1abc32e434b8dc20d2a03cc6e100f1001e37080068d6f1b8435b467b8dc219ea24dc6f309351a2637986888d031bcc34046b38de61af2354c6f71191192637b86488d3f1bdc359466d8dee1a7a329c6f50ca5199e37a86a88cc71bd4336465f8dea1b6a24dc6e509350eee36a83ba86971b241a540798cce01e2329c65f00f119463318078800f1944003462b8ca6001a2d8c62b0a3a16c42cd4055870a0152474c00b11d1)) (q (ReplayFast.packedGroup 6 0x192a029c59f103a177423986430936044411d8ab702822ae40ff875b00a603360568425019a03a255fc0a701852af651c85ab11aa292c55dc6eb0b1d2ae640e823b028207fc02e82c71551126e24d8ab7834e05ec55ac25704ea0b14139449b90361fbc38a814d028a2acc2d783a110361fbc38a85ab0b5e0e5c51983b9014e126c1e54ab38a7a14bc25986cb0c560ee405383cc93db095432549358b5616bc10786ad926a0e8a21ac9f5034e06bc01e84350a7a1aa4367866107461ab221ac5ab1496083c33043658b5616bc1b2843513e228ca2b3c81d001a002c3a342fb80be0bec39687a70f8218bc2b389ed156318e441449ed8c3617e42fd89d306c2173441787c10c76208c4f688251562232c0b9815f0fb52ac6177830712961fe24f6c5d7149e17c440287d90e162a8c4f68a39044a08cc4fd8623155b0acc55449ed949e17c440287d90e1628d40d381af02f600f44fd862304ea241a2b3c62f105e175c40287d90e1614b42b38825145e15b42af856b0f1620a44e9822f07fe18ec4118a4f08ba280a2b3c52d0c5e20bc2eb88050e16159c3c5814b156212ec31d8639104620a422e822f0b5e27d428a839707420bfc35a86508acf18bc41785d70a5a20143ec870b03c6159c2b8855d1052293c31d882308ba274c1ff8a03046619545518a3909761b2c1b4839713da120a4e9c80713a519de2fd85f90e56002c33b4565955a1592116c22d035d044e01e811301912ac62f882b5044e188410781a6955b157c2b58aab902a0034005800e8acb20fc4078565001a002c3724a3b8f5e157c3d54a2b8bf217ec4f749db807a06ba4afca7d0c45246651486550da6198452885f10b5e16ac1b283a30afa240435480cf0dd90bee02f82fb1232028c258879a92331c843cd863b0f8618bc3e785d7146e27e431c87c90f7a1c0c4ed895f045628ac30d89190cc211940888a3a94571ef43db87030f7e2aaa48cc22f0f021ef43db852d0ada1f1412b82751232292a4afc5d7146e27e44af858514562ab2557c145096d257e31085ab0bc6257a556c7bd0f6e1c0c3df8a030a5a186c555c5e30bf217ec310862313b215f41b089fa93b718ec3e189f9056628ac4ed8225155309d416d49db93b60834553c1a715470504524c2571259276e3de87030cc9169605987b885f7017c17d85a491f3037c05e45a58b4a2a3438f46778e5617e42fd89da8b4b2a8438f863b0e5e175c31c8735146e117452785f10e521be439185a5112e10941778677045e08cc38e866114921cc40b7856d119519de22e8a4f0be21ca437c8723140614b41b5861b0b9a19dc31186210afa16844fd8117822e120a33bc2b304ea09cc132817b0c4f05040d345a58c761cbc2eb86390e6a117452785f10e521be43918719154a188c3108a0f0afa189c50182330b4a194c4fd86770842046c24146278a5a186c2fd8627153e23e2313c52d0c3617ec2fc87330c721cd431d872f0e561ca437c8723094a00341b086c513f61acc1908aa30e3a14fc398815f11960fa417786270e4d2a8e45682d51545280e2d78a0307421982552c2b304ae09d42588265153e04cc1394aa382b623c40064aa18c5e1cea009c1a7002606b254fc0b30e4928ce324864b0cc215fc36242fb94662a3417d4a9d82da003a54dc16d0ecd2a663c6816f10612a5e1038620952b010c0d54a93882e11fa548c5f114b2094c4f3849709ad2a3e01880c6950b1d743cc8a8501f92a3605184b09517057c3704a85915e22e603086e08963095c13a826688c7118c23f42fb9466017c17d84b113f222e2258c4b1117318bc45c4a79870a0e2c2d646d98b5e0d961b28363079d10d621a86d9054615fc32744b1857628ac2584a7785d60bb42ea44b194f216ec3398a17079a0f2c2ec8a770962145417e82f7045629ea258c8f7150a2a2411584b0951328a432983870d3a1ac454489d506012a2651c814b05612a1e0d280c4950b28a451b8a510d52191c33086b114ae0c0424d822b0b5a16bc10784b3034d29e65158a7895071b2c323862b0d6229fe12987d3060129e651b8a5111ee0aec53b81c7045612c400086a914c70e5c21085af0a2f0dac1e7400194ae00042df851694af08ac02189c1873606b4356c20f0b59145e11583cb0a2e126c2d64517946e294433986470d620f34115851506020f2c10781a7096616bc24dc47b0185000636e822b145228dc00083b908d603144e88039093512c62bf895f0b55126e51b8a510d96191c35886a714a218ac0be81ad034e010c0a28301112e298a000c22b145228dc52883cd0ce6000428a849b0b8e094c32586450d8a1ac42bf85ad0b560e6c2978300893708ac258849a8a2b00e400d81ae896305f409781a6800308ac002800104aa171c24dc49b0a2e14542d5449b8456191c36286b1093616b42d5839b095a0c0224dc22b0b06083c24d84b1034d0aee317881e838f28a451b8a510cc2071c2df85f30ce61aa20e3ca2905461b7c33080790d5a194c358869d14a229244e081c70b8a094c1e68a170c92006c01c81af045e0ac20e3ca2914a2292451b846b13a21aa453c866f145228dc5288649038e0aec4908301112d0aee06b82bb052527461cb842108f92706002800104aa295a339c3cb06d20f32338ca6b13a10bee52f82fa8cc71a1c0c342fb93820bec1b6c63b0c72) (q (ReplayFast.packedGroup 6 0x220c11585ae94af28e4061847b150e16ba356c75101661d9a0fac26d03ea0b6a2bfc76b13f215fc08886ac81430aa44af80a0949b10b4520c5410c2527b6119808d0b5d257e13a825712770994481c17302de20360af86d48d5b1dac1718a29079e28dc356476b870a0e2423e46ad9106191c1158a570d620692355c2e3079624ec2dd83b70d62191c4048a590c6a207a171c2e305be0f222bfca51146e1aac49d40ff8b5e27d41d140a1855617ac35680a101fe1504298861113da1c3c3f0880d0d961a342bf88310c6a21142eb8a4f14b61bb401e8233011a06b40d785ad0252170e2c081868aff1f8440686470d62044408c876b0456295c0d28a8d079d069628a830081ff1c3c3f0880d0bd6184c211841d085a20c431a88450bae293c52d86ed011a26b2050c2ab0bd614ec3098423083a10b448c8a8d0cf228a4528857f045608cc37680ff11da031401c81a5096e28e425d85c30b7217040508a828d5b240c35685410a6218444af89ed876e274654683ca92bf1f8440686470d622a3449dc90101920f3c01c83008d5b240c3f0880d0bd6184c211841d085a20c431a8845151a175c5278a8f1202032402b803d0d5a26b2481c5eb0a76184c20e842d120624661c2838b0b51240e33c8a8f0186029c05783c7096a0b9424888608cf3124c557457f8b5e16ac046857f01fe23b406283a3007219e247dc52d0c22240c26546798da2192c12a83b9014115fe08e86ed0cf215fc35448d9893a13b4262488994522944441476b901a1f8438788828ce3057c36d405f80021d8c02f876f0ef618e438d877b0eee18bc31d877d0ee219c405184b10ec119c633887608db311e406146718ce219ce08c80c28ce328dc2eb845d149e1bf43b586610186045439e87650ed609d412b84b104ca02cc0a086db00d2057c3b9465f8af6134a0a4c0390291054e33f81528cb7128417645f5863e135a21ac4a109950bee01c814d035d0a8e08a80e9815a030a029c1af025206b2000c05f05f620b43e6800110a2014c3208633107221642eb845c819f069406340578bae29c2029c7b30e72014c5468851054603a41128851146e27e402b863310b217c40678aad152d014e02980e99086095c13a84b104ca00a4520405390a21ce407482a30e72014c53480af014e028c40d87ef0e2a10d431988590be20ad43108275041e189c13644358caa19443258493028a294c25c85f30bea0be4365437f830e06b2074c85101d20a8e320883881d3214451b89f900ae18cc42c85f1019e0ad4310820f154d033e2f8881b0fde1c5432a86510cc203a40a680ce81d317c440d87ef121a0be43658491096e14dc28987970c42091c55640cf828a27b4526405790a2014e2eb863310b1000617d87b300be0bec39c882d0f9a014c3cb837f151a1c543f7881b086a08bc2cf85dd0546000442c86430bae17c45278a5f08e6194c32a89190d6214cc36583b7019e0f34376851512020c02000c22f05461c543f7881b086a210c30e86351072015c51b8a57100203a40008533093715fc2d540e98bb203a4425814112261b0221ac22f0a7e052c2d589f5034e06bc25b84bb041e00f42dc85bd05f219845308934873305040d742a38a8a1b62029c05f05f61ce4029882c838f030424140538b3e1f3440d87150bba0dfc029884302de0e640e388590c86175c2f88a4f14be11cc15186df12be2ab416a8888838f206c38a861d0c6a20e451b80570456071a1ccc0a3015a09ac3ad825b01fa01843a341c78c3a210c40d87ef0e2a015c52b880101d2298c0e380018d5200020e3ca6314ae18740e3875b112e109408a8515060211fc358865f08d5071e100881d0afe16ac296823b10de0202074c5bb0bb20f3442582ef093a236202bc9f9038e16ec2ec8673079a29ec1c389d480a71f341bf859f10361fbc38a85dd00a614440748225045608cc15186510cc21b7c02b88590c86175c2f88aad08e610d202bc37f10361fbc30e86351072015c354846b13a10dfe1bf88590bae0e621bfc63506fe20e2074c59f10361fbc38a85dd09362164321847301d22a341db85d7149e17c452f867112320f3403c861f096612b43458581034e171c1298186893718d441c849b00af2a3451b40538f9a206c3f7871500a60894115823300ae20e431a88590bae17c41cc82a30ca21b7c556843592be029c0578a530c95015e119822b10361fbc38a837f0caa1944330805706c223ec36580690be614bc248814d028a298425a864b0b7617640538a171511015e40d87ef0e2a159c1ff805686ff0444066ca8d0185015e119822b0cc2015c034ca39149614f43544057845608cc328814d028a069432580a70189014e3e6843500a620e431a88590bae0e642f8881b0fde1c540748057015a033a02bc7150fde206c07483b70bae293c2f8875b00c603f405180b314be0f34338874700f2246430f81270d1612cc2c08187034d014e1b0835103c6167c3e6881b0fde1c542ee84730c86187447d8053093614b41bf807300d2044455e8abf029a0514325865b00ae24ec066875a91f70edc51b8a17014623ec3ad44358956167c40d87ef0e2a159c2b983ff00a620e431a88590bae03a41ccca8d14e103a651a8435146a175c527814d028a2acc2d78399123202b4074439994be0e641b2c0a710c103a63288365014e) (ReplayFast.packedGroup 6 0x1b14359831e820b179c2f484b50796006417c836481af169407e80610f71015e252819709c5004e02f80570e5a004c38f40d18e62282c38e40cb85fa0534486406b830e06a2009c72b0bd6004c39a86410c661cbc39d84230bae184c15482ab051e1c7438c806b15121c7439587290df21c8c1e783cb06d60ee42a786cb05fa18ac0938a9f154d01ae29a895f0e61004e15482ab0e3a1c64009852d0c2214ec398816f00d6132c17780cb01460f3a065c0fd04d6018412d872480d717442508a9f04d5004e03582ab0e320aa438e85eb0e56184c211872f0c6a1cec0688a890e521c8c2f58a4d0c26107436586930bae293c0e5868d0d521be4065862b01ae1ca437c8723135a19840478089073e16ac00981af0e4e16040bd814d12fa1cca06bca4f056e188c5078105030e0a4c2e283cd003600540d540cb8bd62934309841d0d961a4c2eb8a4f03961aa436e868d0846032c4d6866108d2023c044861f0b8606b2068c127153e03f403087248197095415b80d1052501ae15587190bd614c430984230e5e18d439d85d70afa2a94310405780be01ac02b87a6814318ac1dd405780ae17ac15482ab0efe1ebc380879d0f461d043208633048e1ea43da84230bae1174309828f0142035c1b58367079e0f2424180a3014e02bc2e28119018203e4065811d056a18842c589e6823b198403c86490d3208dc02940d78bae153c36580d7014e02bc16740d78d521aec36586750bae11741e583cf13f224241dc82fd11120c7c06b862b056a05f454840a18a5a175c22e842305561d043d287a305521dfc2f583450a6a16243d580a1014603f402e80610dee02040ae81cf03f102861e789f914f5015e2f58a4d0c160aa4155877f0e021e743d187410142047429d8611058e1ea431a87b50bae293c02b80a3014e02bc07e80f900c2032c23586bf0d721b2c1db84030792119c1808043093208cc1cf85ad0662160419044998dda031a235c79d0e0211aa02bc3cb079e015c35583b70772222404586cb007a1454029862a858f1e942cf85dd08e615fc32180a301fa03e402e806100c6032c163849907fe0edc20189ef08be17fc3168597010112662bf80af014e1e8c3ce87010d9611ae536862a823b028415587410f461e7438082a90efe17ac5268613084610743d486c50c6a1ed408e80a3014e02bc07e864b00c229b208ec5eb0c2610742118a4d023a27b406140a18f461e7438082ab0bd614c430984230f5218d43da85d7149e15f42d5861f0c4208cc083828d0ca22a1c28d80a7015e1264325406b80be028403588290c8218cc411882f0bae11ac41488070bd60aa4155878b0e9e091c3638aad0c4621ac54489f890d720a43c582470a261d3c29688050fb21c2c43589fb0a8e2982435c807041e081c0d3814103fe09d402e8a988d8f1b1c310446b8bae20a440288070fb217ac30982a90556109c20c878b0e9e11ac3658a89048e117440288070e1627e432a82b50c4611dc064803700861fe44358275153325ec16d446b8e9e1e2c403846b1513028c553446b8bae162422e88050e1627e403c86530d321ac411b8a61092212d417d88ed05fd0b3e529862a80d72a242f582a90556184454c806b155e17ac54482a90556184454c806b015e029c05182e30ed611ac5648ac10c662b1455b845d051e153c1b384830232030456382cf04da05040d581af0066083c03c8a858d3208da2a7c54f06961ba2235c0a30c220b8c15582a90bd6151c2358633156e294c542828f0d371b2c34d862b006200cc0338071046e06b2147c5eb08c229941478968956f175c542446b81462ada035c2e314520f2c1e785c50b760edc1dc836b00d61dac4fc86cb069619d4374854f08d60bf422e862b1106035c15a81c505252a66544861105560aa42f585130a6a2b240518ab9158619044188a990d5a128447d4ac9958218cc56285d70c420acc563cac712be1e3a563c24715512b163ae88450f3203f40b7806104d6096c3704ac18eae1e4c41f80fd02de0184135825b001d2ae61a2834907960f3c4fc85bb158618cc55c845d0b1229ee4768a7a9573257c4224a898bd6184c15482ab084610742168a8900d6028c05380af15721c3440487dd0ea21e34362864b01fa049c33ec0610ecd01ae5148a511582190431a881310a61aa436285d7023a01ac01e80c90116014c0d6867d1587257c41f4ac194a228a440488350d521b14319883b0bae0474035803d0192022c02981ad0cfa2af64af883095132a24557c0a3155e2ae63208ab7902a1d5c5538792955f202c3a8878d154f07d407e4a89869228a455386410c6a2a244294aa794520d2441a863310762a2652f8a88952f0edc1e4446b946e27e448486a90d9e1b741d2848308fa0444235467d85f6192c12a83b90b8e123c331411d8d9619f402b811d01852a2602b85d7150e162615a85890c412a1e37680c294c71c5c3f9888288671c4c3f488828143017c05082a905561d3c21980a301fa201c3c5874f014607d602e827512f607d2219c2a9086629864af882494af15f4310443385521e2c15588050fb217ac29d8a57104618d441785d7132e29843638623080210cc1b48aa309751b1e40382b304ea1a52219c6c708652986248857d0a360a343104a578a7620143ec870b0bd627e430984270832295c061811108f6)))) (q (q (ReplayFast.packedGroup 6 0x24d208ec2e10239298e30185ff0c02273a519c2df150526ee52c89ba926b29e449a49ed871628ca143c28713d918361c5860c925b0e1449649fb871227ea44cc27b113104761c4811c92ef09ec4bb49d785be2a7a3a5c81f14c510ce409843281af1d2c06b4001833a00023fac2610fe923a602588e8936b13bc4eb407b84f601ea313c22b0c4d070612981c08487090c4da4ac384fe2b0a491c49d124529962f78a6487d312741f442238ac2088a1c3c035070d277e31f8acc859f02dc16749d98f12277a4e7c7bf13b11f2e40c89ce843f181410f45018a021f2a35fc8b901f90fae410800b07d5197e1db83b90c56197a0cdc13b0335197e35f86cb063e197a027c095009d0fae410800d0dc10e0602d802d003e07b40f982a101320e0407780da87c70fac1f18336960309245654ae185ea0f32465c2bd119526d60b189b49197097413948999146064c27c88cb11310476230811c8097140c02548cb8ba2064c27c8ae0914b14fc11485aa90cf0c5426588cb093e10f4227800a8f6f13bc3db423d891a170443384c880f722940c7823d00f6007c0db48fb893a138450483530a3a23ea03dc07b00a222920dccac700a206e24aac25d12a92bfe05a86f695fb09cc2e983ec808f092402381bc95f702b44884af982ce1d9a502c48f14092bde2f2861e95eb1d4c05986e4838715ec0e1851a804300840da4af382ae2bc60b3874695df02e43924aed82ae059c1754aeb84e218b2574c3dd07b60dd418c4ae782ae059c00741bb836e007c0dd4ae584be23d2571c7b305521dfa570c273037601344bd497784ba0af4139818f12ee2b6a56fc5810a7616aa56ec5e513f9228612d88a095b721a416d4ad98c7a18dc42848478c7a211a56bc63710592b5631b883895a714ec46a4ad188ca188a567c53b132d271e2ed89c6959b18f441a4acb809a06f2564c25f05d12b1e0db809303712b1606d82a493af12740b5815905d213923a6c74d13ad2b0e27b85e0843f17f430385668437086c10f813e9583057c44d4957861a255a55cc94d0c252ade1e685c109692abe20d846108fd2ab61cd847c81ff124407f4aa78b021352552c0e301ce120a54fc6450d620bfa54cc6890ca12a46103820309a90eee27483ba9513092c14081b68b23164425184e28113021c04485ae950f0224042848092870ef44a1487b882a21ea53dc535028a2182536c0a7015e1922530c0a50c95292e159810b05b5291627585e093c3278425a4a15882a0f2a4e8c25704cd21ee17783de8c4f160c2d6460d8b0a15f4441450987362332280c5010c7a1f22280c5010c1a1f02280c6370f9a18c43e7863f0f8609f41f985e10c4e1eec1cd85090a0213dc3e287c70a762332284c63f0f8618c43e7827d07e6178431386370f9a179428484eb0f8e0c942c085db10f621ca284c3bd0f9a1f3c2f2859f0f8a142429d8613082a10ac1ec83db0e8602d418c86930f720d441a984a50c121752313c6370f9a09f449984f50f8a1f1c29d848f13a1183631f87c30c6e1f3421186310f9e1794306863f0f8618dc3e684230c621f3c2f286130c6e1f3429685430f02189c3cd49ed8a0209040b281bd06ca1334010805093cf176c2c0894093c316f430949d1896e0504524879a93930e6c24048fb942a23ec26149a58bda26924dec52f148926c61de83d8935b16044fe86250bda27ea4d2c5ef110525f621e83da926f17bc30f492d8742278247dc02d062d21be29f85aa90d7010c0634865845e27d2406c3f110b51f4e12b89c88f7b05740b8835a8f6f127427247298ba60f6a381c3f107b91bee1f988728dbb1aec18f4487890e1162126c21904991b1e13089a4849b04ec0ef423f849a08fa355c2570d3324dc506466989aa134c0c08669063d02ae01c80ab01910d1629b83448d27097c1734675861613242e783dc8c4f0a0c505816f04da174412d84cb00561ee2307c53b09360bd42de84b48c1b1f142e1c53b0c2516fe2a48a228b4b12d42e083c88b2f05cc40645898c7e1e322bfc75501661bd22a7c3a1023222da24dc53b042d12663d084f50f5911ae506840382da056c00743bb893a21921b2c24510dd0d162488a22859f02cc3ed42c784a61f4a147c2551379072e1078207034d071e24884b482a719140a9417d8456126a082c253028a124c0be81c5026103fe36284930c95035e37d87451105004e009879b00261c843e0805f01fe18440e587c90c8218cc3e187cf051e1f14082854d06d61e041e7816f01ad041630887bd0f6e041429c81e703d206bc01c8043007a071c51b8461018211fa0e3c6c50d521ad43678301074a071c1e7428f8c2218343de87b70a9214d42a3828f015a248408a8113146e289c241428f8f7a1edc3a182af0d46193c51b89b114c9072e29d8543020b1f143c0816f01ae23ec2e8892c81af028c056826b0e86096c06b40ff820a03fc3e441058c8218cc3e189b30f9d03fe07f86130b7e274207fc1050f8a1ef43db8423083a10b43e186350f9e257c11785ab0afa16042c286cb0d521a3436781cb028603fc02941cb84ea095c0c3862704c904163de87b70e0619e40e586130b7a16fc08241cb8cf21ef43db84310846183c20e842d0f8618d43e781cb045e052c52581af0d9e03fe01e80fe83970abc351868f0c9e07262488a350afa08ac0e4851a823b) (q (ReplayFast.packedGroup 6 0xb9a410c3bd07e22c3240ec44f087a0faa40cc00b001a1d9a40ac10b10d520460058174874b0e9423e4311862a0c4434dc00d05cd0d961b2869a901b180c406480f801a1b22406c25d0ba9202e41889171065201e318863f10751f5631b88588f7f00341754097877a2032032c065012d1e960328898852f019414b478980ca2b6a3b6c06510cd1cae03289768e130194434423f80ca08fa34ac0650d2907d603281f480170194005400d80ca0032366c06512f51af603288b28d370194468468380ca22ea040c0650101102e24e8563119d0e4e07b80fd081603721c8c06303ee267401480fc871f15bc0b88313099906e627781b880570f6401583da87070194451435f86ea14020dcc49d136a23a40dc4357893a28bc50443558ad6186a1a6c637100109460148704847709f42f041fd80ca08ea08bc02b0d2503c612b892680ff097414f407d8742045a032c7a512360192003c0070d060542032c76d0f4a0e4c1c8807d137e20840328251149101f603285cd071e182c1aa8357069a1efc30482c505561d343d282750962292413980b302661af2032c065071e23943df82a90f4a1e245898a4880cb0d5406e87a505121cac1c78065069a096415e807d0b92178c531829b104201fc128887104d6201c05980f10d7a04fc0bd835f035a010c01e83830a5a150c0fe878887070e3c0328a4d0faa0e0c4cb82170b5616bc20e83a30afa1b321afc065044a08bc0fb878884a30e3c032814116261e241178543034e16ac0bd8581163a204203fc35501b501f61aa80db04b20a7c032819d0b3e01fc03e869b110e02cc075835f04a22aa234dc07f06ae04d458981de81c7039c071847e871f1cac40e862f10420d541ab834d0f4a12c4051838f0e9a242c31d880a871f207452484b10052028c0a08065071e206434d87bf0bae293c3ea8709070618ec4ca880b100e1af422e89f902be198451b8069101d1a6e40e87a5057a17f412e829f00fe01f41ab8a49096204d4014835f03bd174e54c8186871f0e3c3d245b38bfa186a1eac15f02e60baa1c7c637103a17740ce8a0d096200a458a878916220aa40bb83770a010e3617a83c885b3124c0984065902a18f458d881d07260e342d988150d3616d440c8b191016091c03282d50ba50196405881d06aa01f41ab834d0f12092c16c82d50c661db441087a50bca0ab43a6838f100e2624009821704b215244078ac1118e0194133438f8e561db41c7835500fa0d5c1c6834d04ae099c4ca80a307aa259c3a68905136d174e1c7839110e60fb440385d3076a253c05182670f491fde0b789608d37205434d876d09fa13cc282880f10221fdc3208639101620743b68b1f100e25643d249ed82c6008c0ff4959850227b4450895893db0a044b188a113d92c860b08962963f108c17a8909114e028c0a089630f491a6e34d8818963b0e3c1c985c909cd265605b84b08d371cac58c880b102a2c7440387a504ea095c58f8789141618cc40786391042032c40e85d7132a085c2a385350d36028c589826c8d37205431c881d084627c43ea8383146e24244a7869b0d521fdc2e086bb09e20c7c4a38810963f2a344038b1b103a108c55c85491622203a58ec38f072221cc1f887f711da028c25887a4963718e440a4b198c82205249cca4b08fd16ce40a85b312712c5e0a588d4927314b41c783931622203c58b88111272138424684b6962f2c5c49cc14112712c5e46a880e96231e9413a84b114922b045884b15941a2c4e0b6815b0d7926561aa835707220d341c985eb0bca26544e74b1180521af248dc2571182246c4f6c1670d7926564df882092b302e435e493994921e92463c0fd01661af213fc27f036d230614088a0850b0a1445044338b0e10ca436c14d05fa2c3a3fac0a315711e7e02181ac82f310744f64097812e21b40ea8009118208ec0fb815b02f20af43fa80bf133a03f20bcc1d5047621b40fb815b012e09843ef817902421ea40fd852d0f4e26cc3da437782660dd613e88ca82f3002446081d510da08ec0fd81f702b61e7c3d941558642256204bc00911820af43fa8063012e26540aa40f383f607dc2968141096d025e0ea829d001223043fa80630d8e172c04b826106ea08ec0fd8179118e0ddc1f780f291e705742b788f2812f0ef41f98096852f156c14b486d80122304031805d001a1814468479f8ae21574006417983f615a40bc437582b621c214bc56f0019025e00488c104c2025c586800d094e18142ea421b8f5e27f43d640f387b203cc1ee409783aa002446082611622025c0ae84a104360a5c188800d0ab621b40fe4297894205741ec84cb08a2156c00640979622075400488c115d2025c1ec845101e61e7c006409783aa0984004831906ee0dd41bc893903f604e404b80fb052e1752588c1d5001223043fa845100c60f641bb823b03f52c3e29d84ba961b0c1422883d89617130c584c02d05cd2566020895892e70d4c4b94b0784b2099a582c5fb0c35230606c86070fda2302065c0af019527c605389f0960708cc11589fa8b4317bc230861f0b4211f2331c2d700250afe324866283d70afc14e405580aa07aa4d7c08f135d2b3617a8ab680cb008c0324a9f88460f3a541c6230422187a0edc605057e076c14f479f8c0a1e7a4d1c1d103ed148e29189a294f3173c26149358066) (ReplayFast.packedGroup 6 0x2f406f8bd3114222b45608141026e1dd43c8883d05660b14366884d11fa020c48685f105f2030c1a286230c42296c535860d03961b0a355c4b101721bd44ca875504ea095c13288ad17a915fe318884d0c7e20cc5e8882704f2095c1338637108e212c2f286ab0afe2b0424d883c8d57037c3558bd184f2095c1328267005224fc3aa8bd10dea2f563c8813311960a9c3e34bd384da099412d857e97a305b40ad86f491eb09ec47a4bcf83d603ea5e6ca2f062a23740054297852e10d25e5c25b02ae21c25e4c01906012c9e0f381e913e921ee08c803d0906023c0d74703897621ec4cb437986161c0a18dc503164d009e01383790635011e0b58046914713cc451892e978f00340058bc585ce0bac1ec46b7830e0bfc35b868a89b3160c0c084d8978708cc0d64a67807e299a5e0c0cb12f625bc0538b86939b02bc4e64bbf846608ac4414bbd8bce14d43094bbb8d6a1b425dcc2cf0e9d2ede5608aee96572cac43c4959887a25625becb7d0e312ed62a48612976707640fe81fa83d71c240e881ea9763114c04b41dd83ba0a7a5d7c35106ba15d25c7c22f171d2bf64e389e713fa28f40bd831d0566117c57e49a58c3e189410289a4813b02742e34bad8c6e1e525d5cb4b14912ea646d815f02e60ba20dec16909fa06f209bc133026e09ca5d3c25704ea09ca5d2c029004a03da5d1c101018d2e8656d8264973f14ec4124b7786222dda5cec8bb04d12e6e0ac81b6973302cc36a4b978f0223fc3b144a984ba12a25c3c421082e0f1c5c34b4d86422d325cac8ed10012cce30989518b7a12da11fc3b3047d09463d882510ef114662108b32837f06fc109413192a2135428c813097270514324485d84ee2cfc4508b448b33095c42e45278c9a0174040421d8a4e08742cc4b91876e0f2a5c7c14b034d050e0a1817f03812e363ad844b10712e1608080c291a323443ca423f847e2e125c5c0b30dc12e26293824c91e723cc41b4a5994b2179440d4b8781fe12e25c2c04d01312b2e13b8aca9707059c4b14a7b94e603fc25c8a7b09692dfe2e48223043d0c5e1bc8316966b2cd430f4a97860e2dfa539c41d152d22fe52c86a914e625da34dc3f1117d0c1601583d9060a1a6a5c0c00f02b61e4a574c5cb0bf217ec5744b7f8ac213325bec25910e12dee051896496f302e43824b778ac2130a50cc0b90ecd10161de86fb14321014349c40d136200ac3494b758c0e17525b9c17b138d2dc618c83e096df02e43a34b6d81721bca5b5c3d900560b9a5b4c259127d2d7e05c800e969b12cc1974b4184da099412d82ce88d711ac3c944bd87b212f42ea4b2b8b9618143038ae986220f624c4c269077a2ba2378c0350066135a346c68d0de114a62a384b485cb0b7c17284b90fc112a613b826504ce22845a0413d8a5204f425445338016003453b438d8a760e342168b5e87030d441c041c38a66070a32fc15d13110e963b583a48b7716ec32f4b2596562c92331c19d0cc503fe17280fe8d7f019435f41c38be6070a009c19d002523ce12b8b4c881713a42054899894223ca222c44511310c661bc831896cf16ac2d6836707452a7654e826c96cb10b42a3861296c715bc2ad89ee96c305a45064b5f85ea2adc25a80a7015e03fa407c00b101d0dfe029837e92c32d2c5a1896096bb0b7c17284b496b709941338ac11501094612b82509597141411f8acb031e06da565c505047e2b2c0404b59831606da5abc16d02b61c125aac15f02e6003a5a9c2e105ca134a5a8c1411659220644088e3160e00a4175496792ce1de25a7c73d02ce1bca338c1690ce12d2e5a5816182c2055c0b386d496971d7c0b68b4a969b09e450687d304e600a40998766969322844f5cb490eb50c5e01383168eb327ac3ac4b4b82b61b6a371c0af0dc52d260598746968f087432646ab84f21aaa1aac45506a92ca64568b288e8b1d1405982dc968b02cc0074b438e7a1d7c03280b30db52d060148a76967f095c13b8266967b096414f48ff84ae23fa59dc17f14d9185e30b8000967305cc39243a58caa27ec36983a4966f083426a4b358af216d2543ca87018d1b8e01c80c888d31b8c2344b3385f20f3a598c5710c350dbe2f784610c450da61b4836f09752cbe1ea83dc9167127c459497d877e25f2578c26d11422bc2596c0a304d92cae1c583890c492ca63568a9b04d92c9e18784cc964b18344d286209647189431185ef0c192c7e299892c916b056c45a4b19829a2c6244cc43d11312c7624a84d48633009c18c4b1b82fe069a440c25911012c460458b1093cb0e2c4f24b1985fa12e2338c1730ce12ba6574802d07b92c5624785be96270c2c27d83349623023c2404a9388c22a4a586c18f03692be60ab8af895b7055c0b387da8b630bac2d84aa990622a660b9815f0ecd298e12e829f136f09cc0cdc219033526262b6843492f70bd44c8890892ef2a0c361861e91f713ac47d496782ae059c38242519142099c1288264918f129446348bf816e22fa45dc0b914ed1ede2e8819311761eda4acc44f0016003439245d38066174a4a7c55b0995246e18a88e982e2132a468c56f0ab61f2a463c19709c91fc63f88310917713bc47448b38ab2132a451c5d1032613940dd8ac890cf13bc24e88d710cd2266227881890d3036440c48678baa1ede0c98ac90f6d1a4e34985d50942))) (q (ReplayFast.packedGroup 6 0x18407a826d02b61d9a0f0c257008a03cc0f082728a4f0db41e880450bea091c3a88b9b0ee2182c009841512e61ea44cb852d04ea0b6c161852687a301142fa82470ea20db4305806507a21ea435685690cfa03dc07e80d908ad19f602280650cf91fee02280f7176621a22b4c04500ca15a454d88f08beb17d4361c633107517d61b687a904c620dc41184310bca175c361861306da2e6c3b88431008a078c40487dd0e1a1cbc05683cf06d62af41e585c1129e0f3c5de82f505321aa40bf86bb0be91b0e1b687a904c620dc2eb85e5104610c42cf80450fba0eec4188b65177a1cbc056894f12ee22fc08380730d851e3627b887487a301143e381eb0ad2155c434418984f60b6a022c7a904ea1e341b6804505521f0a022c0450fe21ea43c6836d1196065c15686ac808b1fc405187a907a2208c022836d0f1a221414088391062152424782ad159a12dc35687fb028214145808a890312020241cc7a9110a0a04022824b0fe206f4493801d107122163d4878d0ee20db458a88310fe20ab4356880782be29223f8c4b10f510f463d483d1132a1d423efc157031a13cc5444703832e2ad2022c78d06da0ab43a887a9008a265441144f586c60bfc5dd83a2808b13d43d48af90ee22aa43d48263106e20d41b6878d0a8613d4381814110121f741178b17008a184c2d5841d03960d140348aba8e07050454c8951106113d63c6836d055a13d43d486ad110e1ea233ac57909cd13d63d4825b06da098c41b88350f1a150c27a814115322be409a88310ee20aa415687c30ea21f7c41d8045104602dc1de870289eb29243d444058502238a1e8c36d055a1e32004c19304f6092c4b686cd00110e36185867507a20f7a131c72f04c620c41418ac109622f445244263880a098c411836d071a13d42f289df121e14ec3c687f10ea210c430947f1850622b406f8a9b123d13d641d85dd058a23ca1c6c36d04c6208c14189df100e0e344e587fa880b1dc42028b61106110163b8863104c60a0c283883b10460db43fd863d071a20d2131c40504c620c414189df09ea243c3c6825704ce22b450c44f585061dc41428b9e880b09e427a878d04ae22b420244f584ae0db4156893f0ea110161f985e109ea098c50c898884c70fcc3f88283136e098c19284048fe31fc42758a109073096c3b347f1877a098c19286fb08de095c31485d50fe2128450c83dc84c70ef449984ff06160f7413188851431195e0a589e886db0db456a883686db20e41b68ba90f5224ac32b8b9b0ee22ea441188390f52037c13a84b10c5e1ab441d8ac1008a20c232bc78d0cae09d43d4465797521ea453a8b28808b052c29f84bb05f208bc2d7814b0e1a1f742eb8915034e06bc51184bb0cf202242de82fd126a0e8c52d86d10cae192c55f804497a300a43b34ba98f5229243d484b110722ea43d485fd0f8602dc50c82630ea222b4153878c97531ea425887a91432096c524813910f12e7e3b38af90c2d2e6e3d48af914911116222830496e7166c273493d925e2dcc1394827894a209a0f4c31d127907960f481e50b552b160cb805713032604139438d8bca0e3248fc283123d0e3629d8613083a0bd438687dd101212d42e0838c923f09b448f825b0d5910161f98404958706ac0f281ac950f07540328ac4913707f40fb438184b2247a14dc0b3168a0a0c5c0889a8533032c4a789f110c10a565cf882881df0dc41bd806101de07f41c881ff052a074414d829907020202535c46514b611fa500c63d0bbe2802451c3f107d9133e11785aa817b133c05e413d899e04f210ec4cf04390026451800894c72ea4004493192620022497c92f001129162678a6291f723ec004487f90fe00223dbc7b70011202e267880a90cf219c00448c7918e00220cdc4cf03350d5e1ab800894132b0c004440b881600220dcc1b900111e963d280088437133c10d49b5936a00221ddc3bb0011270e4e180089403282400448b1916200224e5ca01001116462c880089247248c00449b7948a00221f4c3e90011236646c800880af015c00444c7898e002246dc8db00111b063608008833306640044191832200220c6c18d0011065e0cb800886470c8c00445958b2a002226ec4dd0011129625280088327064c00444eb89d60022279c4f3001113be277800889ef13dc00444f989f20022285c4cf0a1513d627a800889db13b400444f189e20022273c4e70011138e271800889cb139400444e189c200222c9c59300111676267859c89bf137c00444db89b60022251c4a30011127624e8008864b133c19244e989d20022286c4cf0a19253e20e8b9091fb1a8c1574087834e021c0d548f582de127c4a7484d82322a1a425c11909051a36346858e80ff0af403f4849874208cc2d748478a762ae241ec38305b5043e212810e81d703ac0f548338942209e12f85d48f5b098415e88f4801300243d641558d6605523f2c18b17351f1e38481eb03a203b40fd479189f6233a3bac5e90832184a3aac54313951cce11781488e23007c04c46f58a92052c59946c38d861882355c431159d185e05c826c821f043c23f457f884a2512254c60b0c2d07b60f6821503bd02f612b85fd053e12a44db4009896209d400487c7057a238c01481370de90026524800900521bd2004c0a30afe212439986ab104e09d43f287110012) (q (ReplayFast.packedGroup 6 0x1ec418881b30f4e01042fe85e30b9a1c7c18982a30e810c4e38f87010f3a0d842ed819d0c161154331805f0c720b4c38487af04e608042c08a3d02f629a458e89fa836701041888341062617f40d983e90f421c7c40a84a883670d045154041869201020d8c19310fd010618980410c2a17ec2fc85e30b9a172400689ff1612130c27784fd036206cc555890713f90d26020834902d605641a7435793fa1e4a1a4c76106830104338804102de057c0b986d506ae0d041ab804102be05cc1a480430e490d261ab8327069201040af817302d205042fb85f90b9218e428681a902f62e9c17482c316e50d061178341082318e439a43418082057c0b98141069e0d021abc349008219c4020815f02e618541ab84fb0d910d5e0b7815f02e605045aa835709da1b221abc5e313fa0acc36a8ba7045e244a1a4c04102be0c4c2e48b0a866f05ec5d343138bf217ec25585650c2a010425f85f70c32157c2b5800b001a0ba41ab85810ada27642968a25099e19c2020ca49111629242fd85f913de172451284cb060e131430a831309d213bc3d785fd0f36175c3d0876105de0e14527845d07360cb40208332862729242fd85f913de172451284cb060e185426283130bc618e42ee821b0a1a0acc13d8336808301041c3433795ca0d3a188c5fb0bf217241888337099629245124337869217e42fd83110ad210442098761082217e42fd83110ad20d3c2fc85fb062215a420884130c721ebc0a083370cbe1dfc11789f50e3d104e0af834e882317e42fd8141066e0d244ff89ef02de276433b83418bf617e431c886515550cde1a485f90bf60c442fb85cb0b920cdc26184c9068215ac2af86190ad2057c17486c906ae104c22243378bf217ec18885c90822132c2b483370d92104419b85c90bf217ec18884cb02be1e8219bc5f90bf60c442e484cb0ad20d241e184ed0aae057c19b45698bf617e42e580290016113c1ef45578bf6172c2fc844509f613b42e4831109960d3c209c6150bb60d242fd85f90bfa178c4e789ff15561abc16e858113de05bc4ec822f147a293c22e85ab0b5a118458f44118bf617e42b58619001a002c57483f10d910d262fc85fb062217241a484cb125228921a4c16b02b205a437b40bb81be02ea1a3c67712b223ba1a0c5fb0bf2172426184c90ad615b419dc00d10210cde2fd85f913de1e9c2278ae90bbe18e404b850c866b0ec419b429980da108c4a68bbd16ca0a6214dc95f0f1e18dc31e879709360a6a160c41108261752131c169112107be2c182290b5907860a0826c81af09dc0ab818b15ca1b341c1804d036901de19183f5066901b60f7806d00ee0f440f0406d83de206c036880504c6035c40b85d707a2207a0f0ca59103d035e2ee81e100ef07bc40d806d058101d613c89ca80db0cec1a48347068201dc03a806d0f46265406b81ef103610ac3b5433b83c20f4440f85d703de2962027c4ed0716298c18588db06760cd40b48173009d149e276849d119d0e2619188a28577175c30f41ef83de0e1415d84150ed50aee15d85d70c72204c48c852d0712186a098c005026112b63188a0089170d445bb444587161112239c4730c850ff623983fc824b11cc092445b88e6116a22bc47308ad11c6239847088b311cc22c40238916008a091c123004510ee21d8022887310e401143ef87de008a1fac3f500451226244802287630ec401143af875e008a242c485004511b623680228887110c011444b8896008a224c44900450ea61d48022888f111c011444d889a008a1fdc64100450fde31f802287a318d401141218242008a1c5c3fb00450e261c4838b0bc617dc30f881e87770c8c27243858c76008a1b6c3f700450d96021833085832014131c389070a07d6211847c83df18dc40b41e1804618fc40b41d9970a2b42011c0230fe1011604680c680471ea401180451432056c52441d383b2181403f40f5863a1392011c1d30f86078441d8603008a0b04363876706da208c0f787510862074c3e1804501ea20d40fa87a902da098c55c852d0a7607fc41880230fed098e056872e83eb07f402241ef83a61f0c0f0883b0c060114131836503a61f0c02281e11076180c16086c70ece0184131889b03a20764148836d0c1607bc0fa87eb13190a4638481fd1345098e0e987c303c220ec301804505821b1c3b3826303e61f8a131c045005207f403087c701fa2e9407787fa83c3078441b82630f5107d6022806101fa2f3c00e80d90102269c40c41e181ea0db430e860b0bba190a0e9c0f503a60db430587a904c6190a0e9c7a9008a078c131883703a62af41b685eb01ea20d44118b9b0ee229342ec88090fba1c34255853b091e21b440586790c260a3c25a85bb083a171c51982910af6146a0e9c04501ea20d41b685eb04ea095c162870314162e9c41881990a760aac3a886ad0c261c2420a81f501f903d62cf81d307a21f0c07a80450bea208c39787510b3e0db45cd877110121f7438681e102161c24100863310761b8c06184ad0f520eec41844ad8bae17ac5b280a714a629b453d86eb078e0f144cb8bbd095a16342e3828b0c41078629386c281eb167c07a81d393be20da07ac7a90c6620ec1e885f50ea2149c384804503c6091c4af8831091e07842ab81d303f603d425841e1808a078c4af883104ea1d4438482c303c2) (ReplayFast.packedGroup 6 0x6f62f385e90621023e2e083b9009b14a431d402d8b56023c2d4401f803e09d43bf4027885a145a00fc77f004e007c3c384f902820d7c016875f07f60e1413187930f2e0bd4587402d847e00b43cc85d70f160acc15e87810be20d7c00f87870c421c7401382c30d8613e40a083c3002627d420a838507f61e5c3c985a3132d00b61e8802789f2009c3cc82c50059009e27c804d026e007c3c3814106be1bfc013875f0e3a190436a877f02e61e3a026c23f0bae007c3c384f902820d7c3c186ff05660af43668781010617c4013875f009a049c310845d0e3a23b453681cb0681009e27c819d004d013600f878706be1d7c2c489210e39007e00f878a805b04dc36a802909621dfa013cb4b0efd007e16982c50f320af43c085f1047e0d5c2eb86cd056613e41af83c3003e06f44fe879307661dfc19f826302d200b4026850512da123c013833902f6202219fc2c50f320af43c082b30be208fc1af89fd0f2618e438e82d105a61b341e1875f06fa004c04c8487006e287c1c941bd8e3a0b143cc82bd0f0217c411f85d70d9a020c159814106be0f0c3c186ff07061d7c00984150efe1884311845d13e211842cb878f0196072c0d980790682192c37780690b1a19e200fc2d3058a1e6415e87810be20d5c11f835f0786007c1c185cf0ebd007e169801f05a20b143cc82bd0f0217c436682b306ae0d7c1e189fd0f2618e41d980990efe0df40de8505004e0cfa1bec4f9004a0b143cc82bd0f021dfc1af879708461c742f8823f07861e0c37f875f00260df436a859708ae049c3c783ff13e22d940658675977a18d200fc71d058a1e6415e87810be208fc1ab85d70d9a020c15984f902820d7c1e187830dfe007c026875f002610543bf85970daa1e3c093862108ba27c4065864b039606ca2e7c3230bae0acc00986c508e20fb431082710b9e19d21abc4f902821e2c1c283fb0f2e1e4c3bf8357082a165c356878e8f171dfc27c81370daa1cfe01484b086af08fc1af83c305660b1416182bd0f321b0c3c080130be21d7c1c183fb06ad13e6524877e843301fc12e87090432254a1afc77f06be2e9c3c5877f09622924099880a86bf1dfc1628799057a1e042f8823f0bae0acc3c585dd0c4215e4258835f1492202c2cb8139026613e43cb86390f2627f42b9c0570ae6139a27cc77f0f16265439f82bd05561e021c1c19309f20e0a14dc3f1053520561b583670665023e0478234902705ec4e281928653123c2c089e7096a0ca42d4420f89a6135c1078184843b087414f4811832e129427883ba8f2b0fc41f0469989421ea21afc2771142202c59f429b864611c4439423f8efe2eb43cb879506be1e2c31887990bca08fc3e9829b04ae1e541af827d0d310d7e5d687970f2a1dfc13c825704ca1f4c49f880b0e7e04cc155835e8f1308943c4480b81721b522c4c77f0e7e2e64258423f8b121e520cfc19f0b5500b636682d3047d00860168020870709ec366838312d509463bc827b04a1202618e84d6847308e4586480586b60d641a7845b178d1fee1fd884e871b140c1c647f796fa1cb23f8c6b306211fb612582da8fc71d8c39e8b690edd1b7e05c8bcc8d7f18e43d746bd85021c6a046c08d08fd1636289858c87d702e439288c10e350236046847c835b06b45618236872302e41a74291915a0a42062c28900250216061808501890dce22286de85231bcc0b6861683e309ec0c988ca83d72b045c586e102e609b20e9cbbd0cf2184c2de84b516320be431a40ef848a016c0ff40eb83a603bc0fe81eb01d607c41f5860701b22f3c02e80610fda1af20f8c06500c61b840148391003a07fc0e88373013202020f5c0ef00ca1afc0f580ed05221b840b687b481df03bc1bd87eb07d503be07781fd0fc503be15e80ef053a07c43f840ef81b203bc1f547f183fa1f1c3f840ef80ca03bc37047f180ca03dc01486e08fc7019445c81fe8fbb05344f9416f82de01042b6876d0c36207447a83d7115e1b823e1c03d17851ea628188a88f471b344c180808ee314ec55b41e183c22cca3b3c54b0a6e1d9a3b5c2f5096a2b3425d81c70b82124c00b80a9079218ac20f842f06c11d9e0a386348ea30ab441642cf84ea12c456082ce8e5f1054009470d8c86120a376c27704ae2e8227acadb16810cae29f814b045e06bc25d85af0112005419584f48daf2d1c0fd46698cd212da365c281168115ce191850e86a30d441ae85728d8b0c8c20346c382460202356c53b166510de21b84a90dad1aa62a488d48cfb181430389d28cef1b340408199174d10e61df843910b519a6246866584ae17521c4c3bd0711198e17f86618d6a0c4232fc69f05fd19562a189968ca7192c0d94085810a157a020c6370081174e153871880db01b42e9465180da26f2327c06d177d191e03689a48c8701b4513464180da2f02098c06d026118fe0368b868c7701b453d463580da218207fc06d01fd186603686648c2b01b44c745bb80da16ea11ac06d046917d603689ac8bbf01b4334456980da2aca2b2c06d1405157e03686ec8aaf01b444144c580da28ca034c06d00d112fe0368888869701b41a544a980da191a222c06d0c9d0fa603686a886c301b4365434980da19521a0c06d0cc101e60368078862701b4329431180da1b120d9c06d0ca101062fd85f9068227bc1c286150682))))) (q (q (q (ReplayFast.packedGroup 6 0x7d2184c5d70e760344137871f0bee0f9c33240d18bae1cec16285d70e7603444df862d0e4217dc39c871f0bb2175c39d82a90e060ce400f40d18e3e095c2ec89310e3609c439385d70e7615e4184839b0c5e09d4068873886731c940b68a4881a316a43aa853b01a10c262eb83d10e7509be38f85d70e7617641378ab50b92137c575426f8dbe17641e985d70e7611b42ec81930e3609c4393849d0e621c7c12b8a07003e09bc50e42718bae1cec2ec83230dde1b7c0cc82710b92128c26f84db15d611bc040800b00920c2419c42718bb21bcc1c485d70e761bbc36f862904e21cb438f85b70dfe1cc424d862f0e7109c60cc832307ea09c4040862d00920ec426e833c8de718a42ec86ef0e3e175c39d82570b6e11b443c872d0de61ce424d87310dff05cc27688ea8de7175c55046298bb21bbc36f85d70e76172c2fb87390de6270c27687310c52176419185b707120fb4396849b07e91bce2ff860100160c240cc832309ba02040248339875a0ce2377c7250bb21c7c2eb87030e751b7e38f85d7156a1cea36ec2f912f22d9236ac49d0cc90d1e2fc83468d9722b400f46c594ba007a2dec3bd10cd158e2b1801e89a7238c39042078b5e081c2d444958bb225021d0c58107360e5c1aa83a10c3e16f42f684d307d21b721d0c58107360e841cb84650bbe12544fd811d09b1112621d8448849f093c2da46b7960e14020aec15d003d1166006800b05d10f4e25282ec82cb059400f434f850622b41fb845907a605b41a78359132a116a1e9c3c304da2d041e94459915a1164523869a87a702e41e988048d370d3c1ac84568d332d1454e44498d3211245c646998ace11343a646938a8616aa323c92d0b51070e24a81c28c4b1edc49741b18362064c3db8980820314f429785d70736010c19984b313ea168c58182331392189408086468b4310642d087748c83109c5204373929e0dcc53e45cf950602341a042f7892e05fc55341e983d218f43d742879326007a11dc8e9003d07a61fb871f0bba223417b87610c621ed434985f10c821d040f487a704760c9c211860f0f560a1c30941b9832606e2143c52d0a860a1c00f42f78c621ed434985f103d21e9c11d839b0b3e0c9c3ce87010086173c30787ab13aa0c7447d833305e20bdc211839b08fa118423289f10c2614c4327863502fe1e7a349c5dd0a021a4c3b085dd0c821d040f487a7047609f415e88cb0fd605ec446860f0f561e7c112822f05b6007c5b187c68d27190439587408c8307a43d3823b073615fa0f4c23b0c620e6c19383f3077a07a413e89b7064a1bec22f847d08e210543494617815e029c07f459785ea032c04783c887f314ec4704247848e007a11dc7a107f208ea0f4c3f704761eac2e7871f0c621ed43ce87010c7a1ebc29d860f0f4e165c5678419084e105413e8a090ec2010c0f489c9022204643068625077a250c4d882b316d6045c0cb827283d3105411d845f0df607a44d8412b825605422e7c5dd1119165e3d78509047508fe11f85aa8b1f2bfc3a0423b8c7a08ea27fc08d15060e920e9c6130bd2074a24cc42313e21dd40e9423b8f5e1e8411d849909fe1eac13e86370f6618c43da85e515f916362f2858988462ed22bac3dd084602b45c8887b0c8514a647f801e8583067445082c08a2f0aa400f42c1969e185c379424d8c5e08662cc87b4827b09ec12e82bd0bfa01fc139813d0a2e093424f8218827b17f403f81f1027a086612e85fd11ca086416080da8a2f297412e82bd11ca08644c580da89f30b7c3308302808b00fc022833089eb0fbc439435588c224da19fc41707910b3e1e483b9076e18d20c6c211166d05560c68155059e26543d042cf867e0b3c0c6835512b9130611888d286ab2ec45158639016a21dc2ba851f06b6097c43c415982b21a6219fc69b03190b3e410818d9562055400f818d104a14fc16788d5162e05043d386cb0edd0b3e317882f070a14fc19f876f045e052c5c786790b5616bc0d784bb0b0a0e5c00a86b6831b0b3c3d34155803e06343ec870b067e1dbc1aa882b098201043178639070a20bc414839b0bae08bc50d85af0afa16142c0852d0a8a186c20a85a1155a0c440aa89fa89831dbc4128639070a281c41443e5845e14fc2d7435584fa063400f833f0ede1e9c5a08639028220a4432872c867f1e9c14084f4843309ec10c82bd107906d60f887c0831b18dc31c862f070a007c0c6804110ee14b40c887b50f5e0e6c2d785090b5208bc2bc81b10ec10646020887708a60d5405b86df0a2e1304438825b0b6106360da818d132a064216bc14110c9064638f87ab0ec2052c432418d836a0e6c317832708a60cfc3da871f0f621eac2eb853f0a1216a42d785790b0a0894118818d05de0c6419984bb065a12d401b81410b7a064407e80a303b20e1a0c8c70905ae06420c6c453031a2bfc4b2418d894a063427383e5136106d631c81b4867f0cfc27c41b5932a1eba0c8c1910369145e2298bcd145e23743df83de89f302dc1ef878515da21c21cfc39f0b5d121e51b863483bb181413081dc88c7045448e43dd88562512186c30d01720f7221cc3bd07de0f6a1c9c38b0871032617f8019002a03221bec11108c50d7e23b85570b0e2bda1abcbbd0c26151c1b0433f816e2f2c584896284c7039c07280c2847f12d40e3848f0b1d) (q (ReplayFast.packedGroup 6 0x1ed236bc16d0dc11b4e13a81ea8d8f0294061469f869e07a20ebc85905b60b0c36682bd0f9e0aac3ae87b5132a20bc21182a90c260174296846f03f60d4c1ae81d708ae2e2c07e452b854e1dda253c4a703ae14aa334c257077a209c33488bb0282258a054c3b901520f2a34ac9030866132a1a7c279069e1b2c34a8a490d3305b43ed46958c6e0d3c31e84030d9618c41fb8257149224ec0b687470d2a1b9429d860f1366200a34ac1410dca2b4c4e5463f920605843b944b9947212ec48684b90a7a18fc24982ce8ceb0bf4057890c8c9b1e1431483de869f18dc506815b0c9a0d3c1f98b6a8cdf02e40b689568c9b05b40ad82ea8c53145c135816d05d502f61e180650685007e05e801e869f0d3c00f462596c6007a11cc239003d03ae075801e83c7078c57145f79662007a148c291003d17be36b801e8bdb246c00f40ef81de007a0b7c16f003d178e543801e8677078c19d44c7898e007a205c40b003d0e7e1cf801e8ba7078c5c445b396ae007a2cbcb21003d1636492801e8aef27b400f438f871e007a079c0f3003d15d6363801e8487090c00f45739132007a2b8c7bd003d15be34a801e83fb07f400f456d933a007a2aec1e312e1156e4cc801e85930b2400f45539186007a28bc8af003d137e455801e89bb225400f405d80ba007a02dc05b003d073e0e7801e83af075c00f44db83c615da252c55d003d128e2ad801e80c3018400f41d583aa007a120c241003d05de0f1817682eb078c0ba41df83c6077a237c64d003d07ee0fd801e80c7018c00f446d8ade007a235c571003d07e60fc801e83ff07fc00f44338ada007a0b1c163003d056e0ad801e82db05b400f417182e2007a122c245003d100e032882910a20fac20188530866213c141846b0a020a0c12b8a0b0a2d10ce4278433107d11ae15e88e3160e04dc54044338b1a11aa208c5e5084625d4309440380ca18c442743eb80ca0fdc42742998fea0782113c42313222a7a032c73510520194428829907d6089c24782a70eee17643898a49096218bc0a080a310a612dc25c8a050a5a0dac30d8385082a21ec51b894d03b2177c0e5843287d70a9c3bb88290532176403288510fd21c4c2f185fd11ee01043e4883f091e032c1478a49096224ac0a080a300522d1452f8b81024e06fc325838503b206ca14cc06510a20a64414422d807a08b214cc275149212c431781410146214c2eb8a81094a057c0998137107e232c15987c90be2214c4b787fd064608de4bf84e680cb0a9c3bb882904ea095c11b8299003e282c41f87e90e26032c0328757015a10c41f585970806242c1e8440385f210c415387770fd2214c1558997177a1f2425982bd119615d434a81990d8501961538777105209d412b82370532007c505883f0196182c2ee87e90e26100c42984730bca2d9420880a3168a01944a7812713e219d2208c01f04ea09b40ad8698880709d43818698853309d41538777055a0aa414c87570f9220fc15e88cb029605ec0cc8789034d08de1538777046e2c54113c299107d06fe0e58227030206340df429984ae09d45ad4237803e100c414827504ae007c505883f054e1ddc2ec841111aa151c29a80cb091e1fa4596894f14be0fa434b829902fe13540d381cb046d0a664148275165a253c1368257141620fc15387770fd21c4c14c863500ca27c2208c2a70eee20a413a8257141620fc06587e90e2605040a28b2d04da0a641f584b31572019641482a70eee10542188757168a0484032801287d7023c1e643e780862b0a1d8c281160d0a9e3d782a705022b9c4714347916a007a153c2a704ae1eba153c27b0f920d1c3ab82a7003e217c3d7439f894e26821a3c85d0f5d0d0e4288637109d07460e8801e83ef07dc00f40e182aa1ce206ac3b708c217bc1a185d70c3e16145328a6b0b9e28dc19f8aad011a11fc0d9869f0cde0064070809b0c9629fc06a433d8bae160430f433989521b9c2a942978bda295a138c297003d07ce296856d03e616aa03cc079150909361a486d283e708bc00f415581a218dc39b40d1870a1be439180d102aa1cb431c873504e209ec09e872103e60934317873b0be2293c22e81b10e620ce415986cd06de020c03483408673064c5d3871e849b09c412686390e6a0e14138813d0e42034437c87230be2293c22e8581147a0d5419c81c3125a191c2d68545046227ea19cc01f11fe1c7a138c2710e3e292413a8ac116710c26117886e817b0af42fe86c7149209d405e888102da0f4a138c6390bba1c7c52484b104ea00a4317873b04e222b439241f382820e7a0aac15506721cc20aac1f30612186c1a381548613104429684ab067a167c5d7833d003e0c2438d838502aa2c5c550829b8c3a0a6a0f9c33d003e0c2438d8155087a0e1431786390e6a243c14d415586121c6c1c2872706721cc40aa87210bfa01fc15e841107360f9400f899912b216cc0f9839f94921c7a0aac3c3067a007c0aa85d2867b1c7c2588275115a2bba19cc3390e3e2edc258433984ea1c7a184c71f033a0fac25842718e3609d439b87310e6a175c00f8177121e0f4c0cb8ba711960acc39085f10c4215e42b9426f870618920fac231073d03462eb873b01a218cc39a40d18bae1cec38f82710e4e09bc068845f08da0c2439c81f50e5a26541de8719101a0aac39041f58736) (ReplayFast.packedGroup 6 0x3f2325c74702ae2d62316c19512b50bb60058459001a0bb427346018b9218042ff845909c1187617a814b1219185606c88e48bc70efc30a413f83aa04fc15240fb80ba03ea2aac14b0bae08b4065853f13d208bc5c783e512a219e42aa83a3126a1b4452d8abf0c9500662eb845d0a7e08bc52780d50ac9004600c80111291116e05a82ea843b18a410e845a854b07542f180d9054913e615482ad016e1ada22dc6030c5203aa01dc4f90aae00ec00c89f6827f172409f412580c607fa06fc0df0249070606f845a81b7037c06d40f781ee070207dc0fb038103e607c81c0889b11340e0444b8896070221dc43b0381017602e81c080c301840e040b5816a0702059c0b30381047e08f81c088a7114c0e0406380c60702228c4510381115622a81c081b303640e040ed81da0702239c61d08e5182630e860888e31874238459d8c3a16722cdc61d0b3503ae31680ea87a30f4407542cd859a03aa162c2c501d5164e2c980ea8c6718cc075462f8c5e03aa318c63101d5180630080ea8bff17fc07546038c0603aa163c2c70abd0dce52883728b9f29ac2e745bb8b8216ea167c2e3059d021651480848dbb097c56245df8de2177a1d0c5db0741198e21686dc89ab176426a43b785be198a17bc5db05ed0cfe1db833e8e571794310419182ba06422f1c2610bc51bfe24e86fe8dd3127c374471d89f62a5a2d9c34f0b651c6605c8b82863705ac18d471784ae24c20f6c13503d91c261c887e68e0701943d742cb859603aa2fbc44f0bed072e2f885d703960ad4310448b8ef2259c4b1435386a6122a24bc49709a91bce120805b02c607fa165c2cb0ab518a616580ea8aab0d8c1b384ba87830f0430a43af87260e2c18583af09f60ef458985550886116220bc3f109e20e24191845f0902031c1ca898681ab105c06a454d885a153430943db87b61ca431440fd81fa0702250c4a102be22a2377c99503811ba625185ec8dcf1274111830b0aaa236c19d86e1877e0aa430a879a8dbf0fec3d746d7870a21421d9c6bf0f65093e1d9824e8da70fec03246c5817205da220c44103811a361df85fb0cc9112622481c08c2b09745ba443f887e07021e9c5d107a6099c01482648be709ec3d144438886237a2f3c19909c5166619283ec84770c3c11d45378fd60702289c0ad0f4d09ce13981990101053e0a78766898b0bd417c82fd098912362488537096d08560f487b083bf08540ef444981be1122223cbab0ec102de05b81c086ef09e41a785dd06ee140431b844686ef2c1c1c080290db60ddc1c0444785521dea1bcc3bd06f1106e185839304e10b060c68107005909be02086c483d709ec1374195888e07020c8c195039e26aa0b7c22f0a862382082c90b070903ae3da810510b207ac13a848d01d5041639d8385020a05bc15181c082df1b4c0f541058b321df439d810510a60e140f584ab105e05bc0c8822f0382052408a84290582200c021891d0736286c4a4841b0b5e144c27c42c183d60c2c160881d0dce22ca160c09703d5089e4a48384811f108c11383c9029a023a0f5c84503d616643be873b020a0b0442941eb84ea292436586d683a702a40e9412182420702075c1eb0b321df413a80eb105e1b8425841eb8e7607ac1fb885683d7215c1a781eb055a1f520f5c85705060d3c2cc877d0c7a214c3f98717038207ac422853f0bce02dc4178637093221622f3c7d310ad16fe156834e81d7216413a825701d6211449d848d958212c40f582ad0b7d03ae0758853020a1cea075c85904ea12341e1859f0a7603ac0e08431053103ae42c85dd01d611cc3e781210bd61cbc309448d8fe6052c2a483450dea0ab425d82a9084610b420e81c105ea1f3c09083e907f60af446582db0d9e214c0bd82250b5e06a60d4808907450b06117853f029623542d581d78a7e052c5c781cb068a19e4346818683a714ec21881d2838307043a7874103ae179c3a985f30eae14fc0e0874105821cf45c7832b121e0c241f28a2302f615e41cd848d09ce0c8c3a445f38e8217cc0e081d70e9d17ce2f987430bce1d0416082bd04ea292425881370beb00a40bb45f38be618e43ad42c183820b043a745f38e8207043a782a903ad179e3a084b1100e16fe0e08b6d0e9d104e5978886858309dc160417382e6104a2dcc563124516de2eb8a4e878f028c1e3826d02822c3a2a8c91516a22b321eac5e70a62085a163c38713aa1852148c5f30fad09be13781b884a712740208a4907aa199210cc2af0d4e0d820f2c58103ca2b4a0e0c741078624aa098c48f16320b1c529867904a605fc0a283b7121a0dac0e081310aa20d2c37441a38bb216044e383a106aa06042d688cd0466068c297853d0bea2e8c2ab4203873a2a544fa820300f1075e13a8290835f2c4403c41058dbe0fec08a875d020a211436987b4820b041410c877c820b1b7c1fd863910b2042c3da81050b6e16e42df8275048e075a082c63910b20fec36f8111023204543ae87b50fe61c5c08285e90eea152407587cf0dde20bc4a78a730182294c25981ab14da06bc10183408ddf04544ca875c820b1ed43f98717020a152424c86ee820b1fcc38b80eb0f9e17ac4ca882f0846032c4f88b65177a0d5c31581050e951bbe4ca882e84e3057413846e782e62a2a2c6c0b90bda17442c646e181721b2c37046df819a))) (q (ReplayFast.packedGroup 6 0x36e02f80d903ae008435e871b02c20aac26940d987a2017c0eb8021004a036406d84230dde1cb206dc7230a761ab40a082190fee184c2f5872081b318cc39a40cf85ea023a039cb5d0431012605b85968043009402f83d10e3e1e74010842b022a012405582a10c661ebc29d891d06c5012602f80210ec218cc02482ab0f350126301825d03e2239410e840f01b500861e8805f0e3e00940eb829d0a7600843ba88490092252c1cd83f913aa0bcc10385a900e6044443540738f3a1c04327857b070d012614e87010f3a14ec24c87a70f4201cc3cd860304ba0364165829f13de0a94122805d023e0122039c53b0eea12642f586410c26105404d8111019201cc0e382ef0186028c3ca4073829a01cc1f483b70dd6033c11f409b8a7617ac309864110921dd433c8499090e053423d848d045605f42d586350416084412a82930136030a23dc11908f6081c246c5570682197c0e3402183ae1c7c3b08241058a09ec24b81890216047c040818f0186031c01086f6890f14ec3ba80c9090e28e408c82070aad0a7631987ae81db03b414e41d38856074a02fc1d707a20094246862f0a7215b413a825700be045443180c280bf017c2c1c6ef1059017e1628ba704ea18cc4288741078605ec3ee819d0fde1c5405189eb0a3223b40618127059a065c2dd810b142a017a2b6c62f0e7114e60eb848d0c5e14a43bd4497858a2b9201bc17f092e168c0d34021814600dc010448d8c5e1eca109c44113a5075e2468213045e00940a581d7058a244c5d3448d83ae123428e863300ca147e15686ee8a3b18cc3178850891b18cc318884e853328fc42a421383ae084c1e880250c5e12343bd854904ea0a643b782c5174e12c452481970d89123610981d7058a1c5a0ebc1d70c5e0ab43d941d78426009431787b3091a18cc3d7854903ad123631787b30ec20aa407b879a890f2ccc23d80c883af075c2674213804a18bc109814b0c661aa448788508427009431782130c6614ac24382ad0a7e1dec14088d50282238c44f448787a20094109862f0c6614ac29f84870d520aa40a0848d04ea0a643f1448d8502258c14c80b701ee1f0214cc4230531121e29f877b050223540a08963016e27ac416855101ae20021bbc0b306b5084e012862f0f661aa415682a902961e6c3b080f78c5209ec07b40a9884a02b40548486838b0ddc3bc418d85ea0cfc2d284210631060e17a839b067e2524196803f06420e1c3598651040d058e0c68583030607145488212805f0be42d2402180c2058c010802e882311ac2084489829602b448682f9084a248408a8113146e123438640d98c5203621b1c77509062ef41b189e081931dd459984bb096e109c248866101910a86215811509062ef405689210912198c4a781130c85036606c82a089e326e407d4489886212221a8c6031679037606e835103fd124e37986f6853f0a7c0404489815a211a22bc53b0ee2185c25a4411894a27fa1edc4f109c50e66314857487070e1439c431985ea2b3425d84b5038e005c24984a90cfe0542166c60302050a9630181030ded01362e083b91632013210cc9e10c262ef417c85e90bd60862124c27b057a06244aa86c281ef2554040811f04920b6a02dc05d01fa03dc06c84570ada016c0ea869a831309040c44025804a1eaa130c453077a256c14d80b50bf6209c1ac425b8566283c1c140cd80ba047c22a80cd005203f2092c51f0a3a270a081c26105490336235812480db01740404025804a210c1c282cd10820334081883f06321dcc25882751492028c57a86cb028204cc3988127045e27e40d3825b119604dc3e282c50b6e175c22e806c858f247408c82c68633230457a8b830dc9096e41f822f004a210c31787e10e1e16040abc3a10b59040e01286391085033639880b1822a0332012c73104ea009204cc5e50832118427f4005816e0f6c0ca864d07160c62001c003000a02c2042ca6f010900960ab83fb107e009404c8825086202b429c854305561f1415e899f0add026601284b104b600a437282ad02b5009601286ef10490096166884102ae009420882d10d9a0f441fd883f0bca0acc4fe805d057a0f0c09085d70e5625a414b80990ee618fc2cb81930e96028c26e81031461026600984150912265c04c852d0b4600dc1cc81fe882300940ab81210add00960ab812107f620fc1e8841105b608943a48717174e065c57a802504d91d262c0869288230af4208453982ae265c1e8436b87061c5a0abca49096200a40ab815b0dc9055e25880a30fc21c3c1b5812702ae1dcc15680b7029220921b5c2ad15e905262118a9f129e27c455c836b03ce14e40a48634804b05dc32a80250e911d3e2a78557067e2f244a7474d823e02023a5c26d04b6028c4128a4d06e5096e13682650172096c372441185521f12166c3f7059a1bbc41286310c6e210c31e8411069d0b3631b85bf10850a7e30182cd053d1d2620a80fc8e870efc4f744ff94d613fa388c36508fa0c8423087f088f30e5423c8b3486e3174450989e280b7016c1bd83710e2207fa1d6c17108da03ba024c049075a02623a0ca4304d90a7e0e8829e8e7b22845b746b780ba018434186b68e7706541f7812116e203f21b1c363076d1cde30d85f908dd1cbe22980b712b518b605b862c87b702dc0ca83da8d6f15d43a343198632) (q (ReplayFast.packedGroup 6 0x17c012853f055202442a881b4805f0064058851f0162008402f859f004a14fc03a801900ae00bc3b7871b04ea1bf44cb842d083a115c177805505521d8c15681210ed20fd419188cb057a066416d808101260cd2058c76100320aa43cd805503e1015e30585dd08e501560108019004a079402f401980be009402a80190296219450383828033006402b877b15e6292202bc38500aa0c9c00c805f00ea167c01285dd0a7e0e6c04885a90af202c42878a490962015c2fa40b1804a017c29f805500320a04460839b0b5215e404880b107a61a3425881930cd20e442fc82ec8163009402f853f00aa006414085510dd900ae02f802100560092048c05f0042009429f832880ab017c0108075004a14fc0488055029608bc1c1832b034e2d7404dc0330aa9024600c805f004201d42ee859f00aa11cc012807500be00840a5819d0bae14fc13a8a490962034401480a302ee254409b82b307ca1b6431140558032017c01080750bae009429f802f0ed209d452484b1028200a436d8139026623544a8813706460acc11b402f80be009429f8a4902ce050446088d50f4a1b22015c5851149006600c87b3070a1e74380805f004201d42eb80250a7e0e6c28484c107ca081c2d785a90ec208942be81f104f61e6c22e802b05e60e1c196402b93f62c8c525848080331ecc1c2805f00420094048890f0e021e743d987a100321e9c13083bd05360fc421e897d005602ea00cc05f045e00940a5802100ea14fc06a802f003219e41a284bb0696133c26083e505fa1a442c2860d13f60734087805481231e8402f802100ea175c012853f0e021d843d9813d0f36117452784c103661a240488147030a271c3d2409180be009429f88d50f4901d604882150506026c02f802500ea243c0ce82a90a020e041ba8b070052065c0bb407581220fdc02f80250136281c04880750699026e04883f701360854048828309f2026c10a81c50122017c01280b10c1e1c2c06484f70e2e064c1688adb04fd032602f80210bca00942c085db15be187c11482310552119430c89fc8163017c010809b0bca01d4012853f042e1fe204dc09107ee08540e280910506026c3c6802100ea08540e2809b0162017c012853f0a1102c646087190d91026e10a81c5012201d456b809b118228340b386c8813708540e280910506009431b873915f60a140584091813602441548501042a09d42588a49119604cc5bc409b80ea1ffc02f80251056195c128409180ea1ffc02f802510aa0944503838480eb024402f809b00ea009204dc0d90123026c156802110aa08540648385012209d41e9868d0535032604d8a750429026e06483f701350326064805f004a038403ac90f00ea0852070c0c901b3085414185070389032606486ef0429032602f80c900421794012853f042e20aa06bc9c3024a0eec110859a8193017c10a809b019207141418025121e272a064c2831142032204dc02500be085404d890f04ea12c43ac83d3032e0c8c27385790611032631b80b193d62bc204dc1c5050222843ac848a8123009402f890f04a1017e05882ad0136017c04886ef07d502c604886d701370fec048c05f0122026c39a80b10415026e04d82ad0192026c04880e1022a035c06d814301b218e40a7886b1001053e08a841681b300940a581150042175c24786f1155e02ac45382df01b1050e31c877a81b718e441640d9868a2c5c453854b06220edc54a890502fe298206bc05f0192026c31c882d113a0a0439e8b068193026c15680c90136009406c86390fde035a06cc02501360324056891101b218e4004880081b302440648021004a026c08a8425015a175c48883c30bba017c01782e3142e28dc2bf847f076a117c06c83fd0b31036614082570be60084012808312da190c2c3881281af12243bd40c981360ab4070409b80be032404d80d70962017c01280b701661dbc3ed814b0d520aa43e08275032e232a06bc05f0502274402f809b019202dc05987db05521eb43e0409b8042026c064c05f019218e42c140c981ae032431c802500be028c4f587df0ef6187440888008193032406bc4b100bd032631c87ef0122009401085d7091e0384378805f014627ac51b80c902961dec06b8801122e2b841dc814e8193017c4f5802501220084247867504ea1fbc2eb86f114922304099877b045a032446587cc819317c40a1845d037e0a3c329409181920ab404883428193017c04883430c161bbc201409181220ab431e805f01921bbc41540c98042024404dc5e50b120092048c6390531017e02f82ad0765017e36f871f042a00841d985e5004a15243ce85d7042e265c20c842700be052c58b834512ee0c4423b84750d660324190836480bf0ecc154879b0f5e1d8415e827b00bd00fe08c803f073a0242039c5870a3500be210854b005d017e4aa874d0fd900861e8802101b202c406c83d101b6009402f81d70042074c29d8073013614ec3ba82c504ea2e9c0f0826d02f6109c0a087dd161e28e454a83b6813714ec0398b5d014602dc0598a290fb60b343e088ed0186044404d4073884601ca0e9c1d3004218cc105c6ef00c9074e0eb802102fb16cc52440db83ae2eac01040d983ae0084012805f07a2036421580db0e461be415587210c0618a412c85750c661cd429d81d316661cb40a08aef04d5) (ReplayFast.packedGroup 6 0x540be4005803a00140428121004200540498385105a0fec14a8997082a1e9c04e8bb900c102763d3815b03aa040c33e88e300c60b540fb40938126007400280850242008405d882d0026105404e899681770484226801281270214002876f0176024a030c0fd00c21f6a049c005010a1e9c00280850ede03841c2882d003a048401083fb132e105404940e1810a00141c2882d013b0fec14a404d829a12bc259804d0c7602741e640d3833216541ed40d182da02cc1354085810a0014062c3fb0e05021606880210bca00940428b65003a0484002853b132e2d7433c8415083a031400a88fd002a0084012868f03921112068c38501c200740908085000a0054069800101a211343f740d382420af405882750add03460128021010a0e0c065801d0242175c0028001082a113422489f10e2a1ecc3e685110be2293c07380d10cf2169415f86490c560be43e1836106820adc52d846701a60422073c2750e2a005407380f981461d02073c0250a7a00842eb8a4f14e20f3c5c884bf0c9e12cc4ed40c980c6032206ec5fd0591021602a802101ba0214012853b132e10742168761004a037429d8b5d004200740908015010a0624124879b04b60c643d040dd81620216042805481270054120816103121b3402e80dd01f5021601080e70bca009400a801d0a76265c20e842d01f20abc13a8551078e021438d86f90e4e024c1b540858042175c52785e5003a021207cc02516ba005401086a10d461a0422284911472071c2be851b003604aa073c015003a0e143bd859705022d2200ec01d000a1e9c00e8005070a20b41fd882900420aac3e08259052a03e40688997082a005413a80d901cd03e600e8005070a20b400a876f055609243e0401d800a043436980f90039039e2b7812304e5036615e82d30025007608680050da603641c180ad021a039c4a683cf07960bbc1da8275070a00540028021004a0fd457e83230e8223e41f6801d090a0f8a073c10d022e09d40734117885e107c01080d9064e0e0c0568025024e29440898a290196045a073c41500420e0c0568025024e001452880cb002a04342978257026615bc217841f015a044c51486c302460804139855705ee039a099c2bd05a6000206cc383015a00940938a51022628a406580d905ea010c4b78909159a2b841998815028a04cc1dc83a682670e0c0568025024e294451480cb083e03644b7876b028a15a2093c127070a0154010802502660054086877b0502095c12487cd04b624f2099c0d9004a0e0c0568015021a00145148a510ed614b41c2877b0b2e09042bb88f8821b0434058412781f2015208bc67901ce18342d485ab074608ac126410d8dbe03e601086ab0049039e05685d7021a2e1455f82970c6903962eb82b50b161caa06dc87d087100160028023802a005e10a834f096209d43658b78800b001400a86df096209d41fd86cb16bd001601081170bca005c01285d7002a14ec06d838b01ca065409080050e3e008c3cd85b701a2021405180f913720e22068c0250042160446a819f138d008e15e80d10ab6008c2c740e5804a14ec0108015132e105407282630e3d039613a866f0d962f1206dc01701ca001438f87a101b623b2072c117004a14ec0108015132e039407380c3024b1c7c25882750d962bba08bc015021e02c2002c01502420012087ca49070a290a070c3fb10a1008e011810281b7028c39d40d9870a2002068c8c90206034200bc017002a111a011c5cb0c0e0c1200bc01500aa005c5d5827b0045034607e83e100c20b9a00bc01501620e1400b40c9843e1ada05dc015049102c61c287b28137005429440958e52045c4d84023804a008429d85e5002a09244cb879b082a0aac090818905661b344fe805d09e2064c07e83ef0b1e008c04a85528127009401085d70a76179400a848f0b022b741608a3c81230acc0c4405587f614aa00bc59705021cf2004c015088e14ac00a824700ae108c01085e5004a002417a897b042e050429681ff05c6242419f80a3002e0d5c2cb86850e3e054457d812700c21bda004c05500ae14ac00a80090a521e82004c015048e14140488009084600842f285d7004a123c10b852d0a6a151c37882e309fe047424a85790b1616d44fd83951095024638f81611595015e295805701b501d6203806b88e20fb202bc52b028614ac00a8025112601ac19386390e721ecc02b8afb0b2e058429689eb016607fc0fc813b00ba014426e406b802a224c295863910021ecc28285970502137c00e864a80bf18e42954057804a00545ae818c80ab094400a834f042900be15e895500571d340c4401988aa084a00ac02500be00bc02a83c3065601541e1802100ea175c012802f00be00ac00c86f502960da458783450a7e19e45ae890f045e281c2d083b707d20054343806a80ab0094017814b0032017c01080750b3e14fc02b80910e5a245402a4091804a017c29f8075004200bc5ae822f02960cac04d81a680ab008402f859f004a14fc03a801900ae00bc01587550dea052c1b4867916ba243c117872d083a01a434386cf030e06a2017c0210032017c012853f005e02c402a82a9132e0ab404882750fc5024637e82f5083a10b422b871a80ab02c4010801900be009429f828100aa265c20a82ad114202dc5c185b080ab02c4140802f0032)))) (q (q (ReplayFast.packedGroup 6 0x114c30d85fb0bf218e44ff806311de143c0fe861b0bf217242f785e70e6d012613d892e8067001401085d705661b341b78032807f000c00a8086801302dc2c7400380060024003801500731a7c41540098046000e0038003105a1bbc3d940038042175c02b80050006001c01c876f0bba1c2c2f280150f4e09d423982470092184c004852d00ce00fc230893906dd00fe01280210bae00142f286130a8e29ac5de803e80cf00540108201039602040a0805d03fd012600387a704ae09d401085d700ae001438584150832109c033801301b21f0408f845d010209cc1008071007f29a42ab4039800e000c04d87a68037017423740038006005437780210bae015c0128005033a17942ee870100de068c3d782470036184c5de80090a5a151c072803909fe11fc23e83270a1611e201cc701000a008423089fb0232012200dc0150dde015c00280210bae0094380806f034617940038419084e006c254865900e625a4541803900b201f41db80431746155c588803e80fb00942478611096900e60128005002a00e417d8ba3035d01ce00284770091006e00284270832009424780210bae179429a858700e201cc395820900350126254834b0d621a2c024886b00420014012848f0bae001c08e82ff09ae229c0c081a1018d01be38080210bae009400285e500fa00743098bbd14d6151c03782bb150602344f2406f8e0200840128005002a117c230806f0622010c38886b3169a080a03ec7010042175c01280050bca001c20c842700fa14d42488679096e053404189691506006c22e828b0522024c050809f11d9024e0128005000e29a4246401b802a0abc34e801b0cce010c5d182b88107001422f847710d601ba03ec005084e106438080210bae179400a844506220fa435186b300fa2a0c4bb803d08ba0aba03ec00508be11d4190836500df0e243d040498072031a001c015175600842f280050bae00942ee80490ec211cc037802f0f361174072807100fa265c2a38003000a0054010846106de11fc159810b031101f601085d7000a1d8400a802f0f3601c4072845d0832109c0014071804a123c01085e50bae14d42c38073051a1caa001c025091e00842eb8057000a001c2ab844506960464335868b0186299c4268003023a083a017c27b005d01be00a827b048200842eb819309e61b740dd86f680931bf402487008037001c01286a10d461ad42228491038e12dc00d82fe80d3001c01280ff13ae12d2033c0070f4e005404e825901a21f6a030c11f03fa1a0c04081d101da07ea02bc05700c202dc38f406189621c7a02bc0070e590136002839b004a0cc44a4832105e61fc201ac60b000e2b5c41540098042179400285d7002a00944cb8bbd055e151c351866d01261112003c009000e00d43f786390fd100d6002804d00ae00d4151871e80af001402682a300c101360048007009a1c5431c8712809b02ec1e18007009a18e4381404d804202ec2eb8025000a0f0c004800700ae1ce406587b304ae09d403387cd0be21174037848f02620a3c31580690a3228dc4fc88ed009a0d82037c0050786002400380570e721ecc428801500d22e5413a881113d61d02034c00904ea005407c4067802a001c0048851048e009400283c300ae067415e80c911960b6c08f8273091e066c0794035800e002431c80bc800f005403480070eca14a43ce400780d2019c0108025000a001c01a806f0dfa279c3d281830e0d001e03380210176175c012800501aa001c2128115015a285c44b807d129a10a42e282fd14d601c430686210c3208341028209146a16ac05484b305b1001e034801517560094002801500d2020c0438067000e14643398071804202ec2eb8025000a117452780d500d2005411a8a350aad001e0348761004202ec2eb8025000a0054041808708ba019c05780a700e2001c09489c703061e943d0407180ce029c05780210be2001405d802501aa175c0384087810e02645cb40838b3e020a04cc09916860584202409987622582034c067011e01a45148a8d0e01023e3ce8aa305c901a600280670b3e005403480830546007e0438a49003e056c0b687b8810f1e6c15e80dd0bfa156c2ba8615010207f437b80cd13dd020e05d85dd000a11cc0104069804202ec2eb8025000a019c0d180d50196293c22e803d00d2020c0a285690772029c12a88490522146425f403d8d0e0d0401e823306fd020e5c9806880e328e44c284c50971019e0aa806180121ce2026c5870bbd00ce0418b24801300240028423004a02ec171803305420014010842300660aac00a80e1048e265c296871f0e420d1c13a82bd05b6037c392816d01dd00ce0028423004a008400482e3132e151c29a85e50936018402680310066019c03881ab035a12cc34b833f07d1013600480050846009401085d705c6265c2a385350bca126c00a80cf009a026427f887b06ae27ec35381cb055d01860108005084600942eb800905c61be42f2849b132e151c29a80cf011e12cc5358061002a1c7c15781cb074a020c04386cd066d038600280210bca009424d83c30e0502ee00a817d0429024e23085ce801300842f283c3000a009424d8008810b001401080e3154a11844d7864280c3001421180210d461a94222867b08c22a4c046811a803b00842f285c3004900160028215000a) (q (ReplayFast.packedGroup 6 0x20040cdc7390333010c510419181f2045c06bc0f101ad062600b86ef0312200439c83fb031b010c0c5c115018d06260708167024a1d1a0c3c25704ea0ab4095418584ae007408b812505d605dc38485ff09b5006600c8006830703e427284e1033214942cd40018cb600020bfc371000105f61d6800082ef1b54000404b80960002002c0050e9d05ce38e800082e3110c000416d8dd200020b5c3af000105a611d800082cf128400041658b1a00020b0c5bd0001057e129800082bb104c000415b86f200020acc41b0001054e34a800082a30644000414f82e200020a6c1650001052e2b88000828f07cc0004145886600020a1c903000104fe46880008277131c00041398bda000209bc005067104ce0ae8000826309bc000412b92760002094c00502a5049e0dc8000824b1bfc00041238362000208ec6250001046e41980008233056400041178a4e0002020c041000104361c9800082131ea40004103871a0002080c791000103fe0b9800081f713bc00040f9893a000207ac8b1000103ce46c800081e313b400040ed91b60002073c6c10001038e3f2800081c313a400040df84e2000206ec4eb0001036e18d8000808f011c00040d981e2000206ac435000103465bf8000819f12f400040cd945a0002065c8b30001025e04b800081930e3c00040bd8ae6000205dca79000102de11e800081571db400040a995820002052c9b5000102864998000813f088c000409d800a069204dca25000102664af80008127001451d408f850e0002046c9270001022646b8000810f0014447408589460002041c559000101f6264800080e705ac000407182be0002037c4fb000101a6187800080cf0014180405f800a0c0a02bc5610001013e2368000809b15ac0004049862a000201fc4c3000100ee2658000807313340004035893e0002019c563000100c627e8000804b05a40004023860e000200fc30b0001006e28180008033000412b82750a3e24ea00bca49002b19c400040078f66000424e8007002a0aa43cd825d0031005600080070042008c3d78761093a00543cd83d100021c7c24e82ab002e1e844a582ef003621f44b2401b800210fc228862513de15c4265401780020c2c29388db0c4a05741df843f00120f7a00ac0010c06178c1cc8016800f008401187af0ec2001c11782a90caa1a4c3cd84150af2097400d87a102de0052003c71f00421d8400f80070f4200943cd80db05560652012c001093a0af42ad8001077a0f041f7844313dd007e00282150bae179438f802100461ebc3b0870107861684320801f0f42252c1cd83dd004a1e6c22e8a4f007615f429885a8804b000438f80210ec21e844a582ef093a097415e855b004a163c0ae8197027d00961de83c107be11444f7402380420004274849d06a61c7c3b08023004a1e841f3817b0b221b844f7402d85521e6a012c00109d21b9a011c00109d21c7c24e840b0ac616e43d088b10282010c1778a95065e05ec07a402183d6000200fc001093a149c276840b01ad0076000849d09d2164c1a9860110f1006e000849d11b613b40a0891309c500663018878802f18942f686f6802b000424e83ef1655001e00083930a4e013c31240058956000600a8007000200e40118001811e0002001c275096202e436582dc8003001c00a80010f4e09d452486cb0d31000600a8003000a049400081150042009454780170032292425882750c721b2c0b680a307222d7c1ad8359120a068c14d880e803300140128021000204540558aaf151e18e43d784290346006433c801b1392020c48e401b800a000408a8a8f0d8e01a200cc025004200140008115151e068c29681010f42001401088c5077a0fc414d80751609005e0028015024a000408a8021004a2abc54780030bae2eac3b0863904f604f4295879b085211742db80330312005c4e3858102f600b44cd852d0a5e186c49684150905005e13d8001000a00540c98ae50dee090c06f4003802a049400c8003002d006600a87b314862922001c02500420014000842b07ba265c5de83670005005e0108005000200545d587b30ec210ac155827b132e1e6c465852d04ba062c24985f28007009400280210002175c215801d0bca005408a890b0156120c5478aaf14d6029431a814504060212000c00700021f64377879c800300540018001002e00d2000c00300ae001c0028021004a006c38580310002068c55840018062001c00d80030c16005400f82890f4e00f452484b10002056c1bb8018807b047c33b4031800e006c00a876f0a521e9a00dc057000a008401280030dde18e400d87010062068c3d74031803e1bbc001863900ae006c380860b0f5e00842eb80050b6e117400a803d0cda0ac200fc003002a007a00dc0210bae009402b800500060054305800700be00fc2f885b708ba006c2478581092a0cf43788355005a14f4297811d13f610dc08c891c803700842eb80050006005401f845d00be16dc14485dd003614b401886fd082200b41ff82610afa15943b4823501120132018c003002a177401f828900361294235852d0042175c02b800508ba017c2db819300920e1c033803104c2239c3834067800a0054010802d046a15e42b283ff05d9012608c8089018d006e0018453002a186c2e685f900ce090402482c300361b32033c003002a) (ReplayFast.packedGroup 6 0x1bdc034803880470af407b827b12aa1d343f68472800f00841e18007057a14dc2ad813f0f960184011800b0b9205a406f8704800f00841e182bd0a6e156c01780070ace018400588bd01a211ca017c0030bb2108c15e855b005e14dc14483c3064e1c0438f876100ee04744f785e514d60184011800b055e1724350803f013e1acc043821b063e153c26c8618804300840278275096202a45dc404f8f4e008637787b30042013c01682bd0a6e07744f78451012d01ee296854302021eba027c01f01be10fc04b40218012056a006c5c90ba200d429940058232007c08183df00e60baa001c0050c6e013c00280dd001a0a0c2f0836d0c7a000c201834f00421d4421285bf0e72118c400405b8856118a010c00d000a0374508827901f2283425880a90e7e0ddc010404f800a00f613e80a080430ba42564005801a001400ec0cd14910036002821480170b2402d8080800b002c0af8004801700140aa80030016144c002810502a9002e002801d00160e1431c802101f2021409c400b870a18e4010813108821154005825f0019002e37b814f0016032c1778142803b0014317801d032e039a00ec005004200f4078863901f2013c034801c809f05d4173807c807b03c40a280f502ce03ca002c03d000a01ec0018187105a1ce43bd80ad172a061c09280e7032e1d1a01ec04f000a000c13a803d058a292425880a905b61cfc1bb83d103da005434d83510025013e027800480f7064c07380ec809f095c13a803d04ce099405480b302820ddc00a835914ee182415e88cb05b605ec11281a6803b013c01f40058f66001400e83d10e3e0454001851301850076002801d00f5016e122817d017e016a03dc07b0e3e1e843b083d100061e9c21180430e0218cc3d7891d02220b1c11589c080ef097429b82cb053e27bc0be82a4803b001406983d10f4a18cc07883270f3a1c7c3b087af008a00743cd85eb042e14b4078813a803b14dc00e40458846150c39987550c260e5c0de80930135007608e80c905490016002801d00f6000c38f87a10ec2144c476401d800a1ecc00187a70862045c4cb4005800a007402281210bae000c3d3879d0e021ecc38f879b0f42179406087610086004c20a843b0896265c15489f1139a27bc1fd85110f5e16dc03b80a513ea169c2d1823306ca188415b8386814b04a4096812f0b8e0f14476408b8bae27d4435808b14b6157a03bc81506660b3c2d38052808b000c0f887a70512175c3ce87010f661c7c3b087a10bca010c03183e70a9a23b406380a7015e296c02280e10f5e150c1178655137607d40298178808b296c0bd80f909ca138c18e8579008a1884106855e80c714dc15e8121023a156c4f7844b00c607f407e89a903fd007600281210f4a007407880030f661d843cd8013082a265c1548160803b14dc15e825d01e203bc29189ef00460ea403b40058006001400e801900f7064c07d807b04f60294040401d800a02d400e40c184f6048a05ac00503e2034c3d982890006175c2f2842314d60b8c10b87010e3e1d843d08b270086062415787030d42030435981410642080c198401d81a600743d940a5814a2b1a00ec0030bae17942118a6b05c600b400e87010e3e1d843cd87a103121c0c060814113ea072c43d8078800b000c00280f1016a1e9c3d985e5042e00b40b0c52d0277032407888c5118e1bda064c069029e00e205ac0f101f20af4069813b016a270c07383230ba601fc0688182816b03c4003855b0ace008c06480b5007104ee2f28217022f14b4077c0f101f2231446386f700d200fa069c0030f4d001600180050f4e1ecc155879b0bca181c15e82ad042e15d429682c906b202040a780ee800b14dc3d9802d00060ffc29b87a706ba0c9c21185e501a6085c298854105c612a4358871f08460b8c2eb85e514d61c043cd85b70009034e2f282170a5a000c07c870301a6091c036846e81af1b2443287248183000c0708247009b00cc026401d932e14b400e40bd8876112c4f7409b884625e410b40938d6a019a047c3cf0182089a042c14501261c7c3d0876105ae061200ec003029a090400e813a809f03e406b404d811e007618b81fe80331e9c38f87a112421d82003c04f010a159a001c0030c5e000c00387230f3a0b7c1708257003a00643e880ed024e1d92006c19702660e7c0064003809a1e740bb800281070b7c17081270fa1000e026879d0006147c3f7404d800e01340af8214809b001c1c28007017a010407c8117009a020c0b0809b04ae1a34299409b8a5a175c3808093013608bc1ff85e30f36293c22e856482c3020c026804102c203e43b0868d13fd045e05e804102c2045c09c417780820ef40bb413982aa03e40af86390ec21e840a187af05de21940a0803a817b03e40a98041027202f412f819702660e7c3a18826827303e40a2813902a61bda05ac1330e8d012602480b512c906261cd89970a8214c4388416782662c220a9c1450272059c0a9418582861e843d7876105de08bc1cd89dd0075059e0a280410c360b9c1eb851682871d8438f87a112961eba093c043065d00c601882a681db09dc0934019822e03b40788167024a050c17581770e12148426d4007800e006412b8275025606241628ba7032e06144008017003a2144117819a8313005c12b827502560624428822f0322))) (q (ReplayFast.packedGroup 6 0x41c200834908d1001e1c287b30bca04840018761012227f2002c0050c5e001a005c003058a002a003c007000200343d987a100b61c7a006c003000e000400c859f0a1a001419287010f661e8438f8761028600541cd862705de01dc3cd85eb0c82004400683c30846085c1fe847d0a5a117c05d83ec801b010c02f86b90d6a197402c8a55001a06ca008c01111d90066003800104f6001416287b30f421c7c1cd83dd00461e6c154814d04820b6c085811f0e9a247445b8239082a1e9c0248050802b000c38f80010f420e6c380879d0a8607bc01685a909821dd431486030af215ec075845f139211f408884270aad003608880c68017180c5224007853a001600380050016000c2ed858106aa2d4c00087a1073614242d6871f0a5a00043d0839b0e020104305857f0c36105422a8441155a120c00a89ef08ca023c28882f10aae08a409b400b8d7e001610a801f000e00043d987a10e3e108c4cb8005055a0aa4593879b00461d82002c003000e00043d0871f0f66108c2ed8015139a27c42f28a6b132e14b4380879d07860ff400280190ec2002c021879b01ca003200ac39d109500361a0807900a61922005c00300020c9415e85370ab6018403589ef0b96002a002c001054e092c0024007800e1e9a004c6390ff9001e001800100120054020879d0e021e8438f87610d7e167c2c0894b001a14340a382ef026200fc2fb8006802b000c02080010f4200541cd83bd0236233429686f700e602aa00ac639054d00263d3801f002a000c00082150f3a1c043d987a10e3e1d843d785e5008600241f381810042105401282ef16f6000c21384190bca176c4fc890103b20d7a012c0030086049c19984d108ea0aea010cb27132d002638f818b048e00cc004825f0266054403681fe80130024228843f13de05b41ad4009801201242d84015803e00543d3401f8b3e11ca00ac03104f60a9c12580e30dee011c04485d10be500160a682a700620132000c0050c6e0002006c0030b020082000c005070a003400e80050c5e003400a8a75001a00540028639000209d4258801701522bbc5af801b845e000c2c085d9022a2d4c5478156800305140a981650001005600180050c721cbc032858104ea12c400b809901521d14059822f0d5e055a006c0050c5e085400281550036007c00a859f001a000c2ed858116a61c0401280210ec1009600187010bb616041aa800504f604f43cd825b08ba16dc0e18ae50c8e1bdc29680da80430e8411785ac801b000c0028041028a04c42208455001a05a437b89ef04be05442ce84a6803f1afc002401b800a007c02083bd012e056c1f8843d089e01d400684590baa032c0148ac8800f10f40064005800e0fdc00383d1000600e401587390fde1c540038005064e008441680ad00361dec13a82570256044c01b84030b0208bc17b87330b562d9c2a286d10b761ad404e83cc8037000c01588550e7200844168005015a00e4003801b004a0a041fd82a702fe09a42c080b709aa05ec02588f88043000c01c802b000e007c0b5838b004221443bd8581021e057411780b90e8e01c406a852d0b5500e601587b2806f001c1fd402b8056061c0024035800610c42f289fd067a265c08385310a8202b41b9402b800e0f4401b80350056001c00280030bca2b744cb85310a8228f4083871f0f4e144c1b94037800e1fec0158007018900d6015800508621e9a010c281004100ae003838b021a00141de817107a2061c04b8415003e27bc4cb80350a5a01ec0a5803a8043009408c80210b9217445ce4007800a001c39c81150f6600ac074882c800f00140c380068057007c1de809702b60fc418680010cca10240e0839106f603fc06a4021804a0422003c005000e1c7c00ac2a30f4d001e002815b0146242c38f4005807a001c002801d005e000c00b862d01320fec0108702800b08543d98007000a005436f8003004308bc3a483d0802b0c9c00a83fb02421e74380871f0f4e1ebc03180130f36105405e85eb0a2229341e8800313e20cf44fe82f7020e0dcc057862b008a0b3a00ac01f071606540ac83e108b60f62002c003000e1e743808761002a00143d383d10bca0fec29585430e920cf44fe8997046208a40838619083a10b40e18556800b06540028119001100560158760800f00840038015005f09d4013c4b1015227aa00ac0030846026413a8a49096202a40a0873f01461d1400a87250d5e2ae40f38b1b0291001e013800703c61e6a013c7b1000e00843d980030bb2108c01583c3064e1c0438f87610f3617ac10b852d006e1c0c017814110f618cc072845d007201e41a48a9f004e1454022c6b900cd00e600184230bb221ec17180e508ba01e41a08b3b034d00de00185d90bd6085c21189f105c6153c5268039067e28dc1be80af00ce1ac41898645006e04bc0b1403987aa108c17184a907d21ac435d803900ce027437181110c9d00e600184230bb20b8c54f83c9015e0c7c2e089470b7500be123806f03f207fc064805d0102073c37b402b803609040a6827b036e2c040c786cd0055001e10a80070042008c3d9853707860c9c3ce871f0ec201143818087005e00e419d80570756013c03f81350aba077c2da404f8b92027a01cc2bd04ba077430281db0a4601fc040855d049d00be29b82bd04ba05cc4f781dd0a46) (q (ReplayFast.packedGroup 4 0x1c1fd8007000a1bbc1f58003000a095c13a812b0e9208bc00b4007800e18c40048007000218bc28e87391002002c006c0150ef5002e002825704ea04ac11781988013003c0038633000a095c13a812b00120ab4002825704ea04ac377801702de1c0a004c007000a095c13a812b00020aa4046800b0f75001e001800d0012001413a8001064a18dc1a68ad90e720e6c0038ad70afe00bc00240098012003e00e80048013003400a80110012003c0098738802b03640024013831a1dea004c00f000a095c13a812b00021da4393801b001100460028a490e7e09d40548257008229da007c00504ae09d40958001002e292401380a902821cfc31c80d7001d0036002825704ea04ac2f282ad000a095c13a812b00021bbc00b8a49015212c439f8bb90e4a1b245938216801300040048800800b07a400240078df60ef41f9887500d601d42068095019d001610a800507a200140588003000e179400a8a3d08be2b7400082f70032182c00283250e021e8438f800d002213d409087a700c61e6c00982b5082a27344f88129011500660418722802b001436f400d8e0200343d94007800a001c02a8011800600141c287b30bca0004192871f067a00d422f84f50f4d001e02a8701070a1ecc003800d8006150c2f2874913fa0cf44cb82290462) (ReplayFast.packedGroup 1 0xc0038383070a0024428800d0002000c00588008007001c1e8800504ae09d409582ad0005002600383fa8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u96 Z1431 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u7 Z713 7),Z1735,Z2688,(R Z3903 u26 26)⟩,⟨Z924,Z1957,Z2811,Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2340,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z410 u11 11) u137 137),(R Z1496 u94 94),(R u121 Z2523 121),Z3601⟩,⟨(R u96 Z800 96),(R Z1791 u43 43),(R u101 Z2734 101),(R Z3944 u76 76)⟩,⟨Z973,Z2031,Z2862,(R Z4022 u26 26)⟩⟩,⟨⟨⟨Z160,Z4155,Z160,Z160⟩,(R u96 Z1219 96),Z2365,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z557,(R u96 Z1583 96),Z2586,Z3661⟩,⟨Z864,(R u37 Z1873 37),Z2767,(R Z3962 u26 26)⟩,⟨Z1028,(R u121 (R u107 Z2102 107) 121),(R u57 Z2926 57),Z4056⟩⟩,⟨⟨Z290,(R u121 Z1279 121),Z2385,Z3384⟩,⟨Z653,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z3756⟩,⟨Z901,Z1905,Z2791,(R Z3981 u26 26)⟩,⟨(R Z1075 u69 69),(R Z2169 u122 122),(R (R Z3102 u122 122) u123 123),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1143 7),(R u101 Z2310 101),Z3155⟩,⟨(R u7 Z341 7),Z1447,(R u128 Z2475 128),Z3501⟩,⟨(R (R Z728 u11 11) u143 143),Z1751,Z2696,Z3918⟩,⟨Z944,(R u37 (R u7 Z1973 7) 37),Z2821,Z4007⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4136,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1186,Z2344,(R u128 Z3240 128)⟩,⟨Z447,(R u30 Z1509 30),Z2537,Z3606⟩,⟨(R u1 Z814 1),Z1819,(R u101 Z2745 101),(R Z3949 u76 76)⟩,⟨(R (R Z993 u52 52) u148 148),Z2048,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4027 u26 26)⟩⟩,⟨⟨⟨Z180,Z4159,Z180,Z180⟩,(R u96 Z1225 96),Z2369,Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u91 Z1590 91),(R Z2591 u122 122),Z3668⟩,⟨Z876,(R u37 Z1880 37),Z2771,Z3968⟩,⟨(R Z1044 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2939 121),Z4061⟩⟩,⟨⟨(R u7 Z304 7),(R Z1338 u122 122),(R Z2404 u43 43),Z3390⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1698 65) 101),Z2674,Z3816⟩,⟨Z905,(R u37 Z1910 37),Z2795,Z3987⟩,⟨(R u30 Z1094 30),(R u107 (R u75 Z2211 75) 107),(R u57 Z3111 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),(R u101 Z2320 101),(R u30 Z3178 30)⟩,⟨(R Z360 u136 136),(R u30 Z1452 30),(R u57 Z2493 57),Z3524⟩,⟨Z765,Z1755,Z2700,Z3929⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z2833,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1198,Z2348,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R Z465 u26 26),(R (R u30 (R Z1526 u26 26) 30) u32 32),Z2551,Z3632⟩,⟨(R Z833 u145 145),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2755,(R Z3954 u76 76)⟩,⟨Z1000,Z2055,(R u128 Z2887 128),(R Z4031 u26 26)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4163,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1231,Z2373,Z3325⟩,⟨Z611,(R u128 (R u96 Z1641 96) 128),Z2613,Z3691⟩,⟨(R Z885 u26 26),(R u101 Z1891 101),Z2777,Z3973⟩,⟨Z1051,Z2145,(R u121 Z2943 121),Z4079⟩⟩,⟨⟨(R u7 Z312 7),(R u91 (R u75 Z1384 75) 91),(R Z2432 u79 79),Z3445⟩,⟨Z683,Z1723,Z2679,Z3825⟩,⟨Z909,(R u101 Z1933 101),Z2799,Z3992⟩,⟨Z1108,(R u107 Z2251 107),(R u57 Z3118 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1167 71),Z2332,Z3192⟩,⟨Z386,Z1490,(R u57 Z2506 57),Z3550⟩,⟨Z776,Z1761,(R u37 Z2716 37),(R Z3939 u76 76)⟩,⟨(R u91 Z961 91),Z2027,Z2855,Z4016⟩⟩,⟨⟨⟨Z155,Z4151,Z155,Z155⟩,Z1209,Z2356,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z486,(R (R Z1574 u27 27) u32 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩,⟨(R u65 Z847 65),Z1867,Z2762,(R Z3958 u76 76)⟩,⟨Z1020,(R u57 Z2074 57),(R u57 Z2920 57),Z4052⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4167,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1268 121),Z2378,Z3372⟩,⟨Z635,(R u128 (R u96 Z1652 96) 128),(R (R Z2619 u52 52) u179 179),Z3746⟩,⟨Z894,(R u101 Z1898 101),Z2784,Z3977⟩,⟨Z1058,(R Z2164 u122 122),(R u57 Z3001 57),Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1424 91),Z2444,Z3470⟩,⟨(R Z701 u94 94),Z1729,Z2683,(R Z3895 u76 76)⟩,⟨Z914,(R u101 Z1938 101),Z2806,Z3996⟩,⟨(R Z1124 u94 94),(R u107 Z2257 107),(R u121 Z3136 121),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4113,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1135 7),(R Z2299 u173 173),(R u121 Z3144 121)⟩,⟨Z334,(R u96 Z1433 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u7 Z714 7),Z1737,Z2689,Z3907⟩,⟨Z930,Z1958,Z2813,Z4003⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),Z2341,(R (R Z3234 u64 64) u191 191)⟩,⟨Z440,(R Z1497 u94 94),(R u121 Z2525 121),Z3602⟩,⟨(R u96 Z804 96),(R u107 Z1799 107),(R u101 Z2736 101),(R Z3946 u76 76)⟩,⟨Z976,Z2033,Z2863,(R Z4023 u26 26)⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,Z1220,Z2366,(R u128 Z3311 128)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u96 (R u91 Z1584 91) 96),(R Z2588 u122 122),Z3663⟩,⟨Z865,(R u37 Z1875 37),Z2768,Z3964⟩,⟨Z1032,Z2117,(R u57 Z2927 57),Z4058⟩⟩,⟨⟨Z293,Z1328,Z2386,Z3385⟩,⟨(R u30 Z664 30),(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123),Z3757⟩,⟨Z902,(R u37 Z1906 37),Z2792,Z3983⟩,⟨Z1076,(R u107 (R u75 Z2203 75) 107),Z3105,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1145 7),(R u101 Z2311 101),Z3158⟩,⟨(R u7 Z342 7),(R u30 Z1448 30),Z2483,Z3505⟩,⟨Z758,Z1752,Z2697,Z3921⟩,⟨(R u91 Z945 91),(R u37 (R u7 Z1974 7) 37),Z2824,Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4137,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1189,Z2345,(R u128 Z3246 128)⟩,⟨Z451,(R u30 Z1510 30),Z2541,Z3610⟩,⟨(R u1 Z817 1),Z1831,Z2748,(R Z3950 u76 76)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2049,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4028 u26 26)⟩⟩,⟨⟨⟨Z183,Z4160,Z183,Z183⟩,(R u96 Z1226 96),Z2370,Z3321⟩,⟨Z599,(R u91 Z1592 91),(R Z2592 u122 122),Z3670⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),Z2772,Z3969⟩,⟨(R Z1046 u5 5),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2940 121),Z4062⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1339 u94 94) u122 122),(R Z2408 u43 43),Z3417⟩,⟨Z679,(R u101 (R u65 Z1703 65) 101),Z2675,Z3820⟩,⟨Z906,(R u37 Z1911 37),Z2796,Z3988⟩,⟨(R Z1099 u150 150),(R u107 (R u75 Z2214 75) 107),(R u57 Z3112 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1151 u151 151),(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R Z1473 u157 157),(R u57 Z2497 57),Z3525⟩,⟨Z769,Z1757,(R u37 Z2703 37),Z3931⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z2000 71) 101),Z2837,Z4013⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,Z2351,(R u128 (R u96 Z3299 96) 128)⟩,⟨Z483,Z1553,Z2560,Z3633⟩,⟨(R u65 Z840 65),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2757,(R Z3955 u76 76)⟩,⟨Z1011,Z2056,(R u128 Z2896 128),(R Z4032 u26 26)⟩⟩,⟨⟨⟨Z247,Z4164,Z247,Z247⟩,(R u57 Z1253 57),Z2374,Z3327⟩,⟨Z615,(R u128 (R u96 Z1642 96) 128),(R (R Z2615 u52 52) u179 179),Z3696⟩,⟨(R Z889 u26 26),(R u101 Z1892 101),Z2778,Z3974⟩,⟨Z1053,Z2156,(R u121 Z2944 121),Z4080⟩⟩,⟨⟨(R u7 Z314 7),(R (R u91 Z1389 91) u123 123),Z2435,Z3446⟩,⟨Z685,Z1724,Z2680,Z3854⟩,⟨Z910,(R u101 Z1934 101),Z2800,Z3993⟩,⟨Z1109,(R u107 Z2252 107),(R u57 Z3123 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),Z2333,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z392 1),Z1493,Z2511,Z3551⟩,⟨(R Z779 u32 32),Z1763,(R Z2722 u181 181),(R Z3940 u76 76)⟩,⟨(R Z966 u67 67),Z2028,Z2856,(R Z4018 u26 26)⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R u96 Z1210 96),Z2359,(R u128 (R u96 Z3306 96) 128)⟩,⟨(R (R Z487 u73 73) u76 76),(R (R Z1578 u27 27) u32 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩,⟨(R u65 Z849 65),Z1868,Z2764,(R Z3959 u76 76)⟩,⟨Z1021,(R Z2086 u43 43),(R u57 Z2921 57),Z4053⟩⟩,⟨⟨Z285,(R u121 Z1270 121),Z2379,Z3375⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u96 (R Z1653 u94 94) 96),Z2624,Z3750⟩,⟨Z895,(R u101 Z1899 101),Z2786,Z3978⟩,⟨Z1064,(R Z2166 u122 122),(R u57 Z3010 57),Z4086⟩⟩,⟨⟨(R u71 Z321 71),(R u96 (R u91 Z1425 91) 96),Z2450,Z3473⟩,⟨(R Z702 u94 94),Z1730,Z2685,Z3897⟩,⟨Z917,(R u101 Z1939 101),Z2807,Z3997⟩,⟨(R Z1126 u94 94),Z2260,(R u121 Z3137 121),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1137 7),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨(R u7 Z339 7),Z1435,(R u128 Z2469 128),Z3496⟩,⟨(R u7 Z720 7),Z1749,Z2692,Z3912⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1962 7) 37),Z2815,Z4004⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,Z2342,(R (R Z3235 u64 64) u191 191)⟩,⟨Z441,(R Z1498 u94 94),(R u121 Z2529 121),Z3603⟩,⟨(R (R Z806 u76 76) u79 79),(R Z1814 u67 67),(R u101 Z2740 101),(R Z3947 u76 76)⟩,⟨Z982,Z2034,Z2869,(R Z4024 u26 26)⟩⟩,⟨⟨⟨Z163,Z4157,Z163,Z163⟩,(R u96 Z1222 96),Z2367,Z3317⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R u96 (R u91 Z1586 91) 96),(R Z2589 u122 122),Z3665⟩,⟨Z868,(R u37 Z1876 37),Z2769,Z3966⟩,⟨Z1034,Z2126,(R u57 Z2928 57),Z4059⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1336 u94 94) u122 122),Z2392,Z3386⟩,⟨(R u30 Z668 30),(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123),Z3769⟩,⟨Z903,(R u37 Z1907 37),Z2793,Z3985⟩,⟨(R u30 Z1087 30),(R u107 (R u75 Z2205 75) 107),(R u57 Z3106 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R u101 Z2316 101),(R u30 Z3167 30)⟩,⟨(R u7 Z343 7),(R u30 Z1449 30),Z2488,Z3506⟩,⟨Z759,Z1753,Z2698,Z3925⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2829,Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1194,Z2346,(R Z3263 u123 123)⟩,⟨Z453,(R u30 Z1520 30),Z2547,Z3611⟩,⟨(R u1 Z819 1),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,(R Z3951 u76 76)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2050,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4029 u26 26)⟩⟩,⟨⟨⟨Z186,Z4161,Z186,Z186⟩,Z1227,Z2371,Z3322⟩,⟨Z602,Z1594,(R Z2593 u122 122),Z3689⟩,⟨Z880,(R u101 Z1889 101),Z2773,Z3970⟩,⟨(R Z1049 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2941 121),Z4063⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1340 u94 94) u122 122),(R u107 Z2414 107),Z3441⟩,⟨Z680,(R u101 (R u65 Z1704 65) 101),Z2676,Z3823⟩,⟨Z907,(R u37 Z1912 37),Z2797,Z3989⟩,⟨Z1103,(R (R u107 Z2217 107) u123 123),(R u57 Z3116 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1158 71),Z2329,(R u128 Z3186 128)⟩,⟨(R u71 Z367 71),Z1487,(R u57 Z2499 57),Z3545⟩,⟨Z771,Z1758,(R u37 Z2706 37),Z3935⟩,⟨(R u91 Z954 91),Z2011,Z2839,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4149,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1203 u32 32),Z2353,(R u128 (R u96 Z3300 96) 128)⟩,⟨Z484,Z1568,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3635⟩,⟨(R u65 Z843 65),Z1865,Z2758,(R Z3956 u76 76)⟩,⟨Z1017,Z2064,Z2908,(R Z4033 u26 26)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4165,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1254 57),Z2375,Z3328⟩,⟨(R Z620 u5 5),(R u128 (R u96 Z1650 96) 128),(R (R Z2616 u52 52) u179 179),Z3706⟩,⟨Z891,(R u101 Z1895 101),Z2780,Z3975⟩,⟨Z1054,Z2158,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4082⟩⟩,⟨⟨(R u7 Z315 7),(R u96 (R u91 Z1421 91) 96),Z2437,Z3449⟩,⟨Z689,Z1726,Z2681,Z3866⟩,⟨Z911,(R u101 Z1936 101),Z2802,Z3994⟩,⟨Z1114,(R u107 Z2254 107),(R u57 Z3124 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),Z2335,Z3211⟩,⟨(R u1 Z395 1),(R Z1494 u94 94),(R u121 Z2516 121),Z3598⟩,⟨(R Z782 u32 32),Z1765,(R u101 Z2729 101),(R Z3941 u76 76)⟩,⟨Z970,Z2029,Z2857,(R Z4020 u26 26)⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,(R u96 Z1213 96),Z2361,(R u128 (R u96 Z3308 96) 128)⟩,⟨(R (R Z488 u73 73) u76 76),(R u96 (R u91 Z1580 91) 96),Z2570,Z3645⟩,⟨(R u65 Z856 65),Z1869,Z2765,Z3960⟩,⟨Z1022,(R u121 (R u107 Z2093 107) 121),(R u57 Z2923 57),Z4054⟩⟩,⟨⟨Z287,(R u121 (R u91 Z1274 91) 121),Z2381,Z3380⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1659,Z2627,Z3752⟩,⟨Z897,(R u101 Z1901 101),Z2788,Z3979⟩,⟨Z1067,(R Z2167 u122 122),Z3052,Z4089⟩⟩,⟨⟨(R u71 Z322 71),(R u96 (R u91 Z1427 91) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩,⟨(R Z704 u94 94),Z1732,Z2686,Z3899⟩,⟨Z918,(R u101 Z1940 101),Z2808,Z3998⟩,⟨(R Z1127 u94 94),(R Z2275 u76 76),(R u121 Z3138 121),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨(R u7 Z340 7),(R u96 Z1438 96),(R u128 Z2473 128),Z3500⟩,⟨(R u7 Z725 7),Z1750,Z2693,Z3915⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1971 7) 37),Z2817,Z4005⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1183,Z2343,(R (R Z3236 u64 64) u191 191)⟩,⟨Z444,(R u30 Z1508 30),(R u121 Z2532 121),Z3604⟩,⟨Z811,Z1818,(R u101 Z2742 101),(R Z3948 u76 76)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2035,Z2875,(R Z4025 u26 26)⟩⟩,⟨⟨⟨Z179,Z4158,Z179,Z179⟩,(R u96 Z1223 96),Z2368,Z3318⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R u96 Z1588 96),Z2590,Z3666⟩,⟨Z871,(R u37 Z1879 37),Z2770,Z3967⟩,⟨Z1041,Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4060⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1337 u94 94) u122 122),Z2398,Z3388⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3810⟩,⟨Z904,(R u37 Z1908 37),Z2794,Z3986⟩,⟨(R u30 Z1091 30),(R u107 (R u75 Z2209 75) 107),(R u57 Z3110 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4121,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u7 Z1148 7),(R u101 Z2317 101),(R u30 Z3168 30)⟩,⟨(R u7 Z344 7),(R u30 Z1450 30),(R u57 Z2490 57),Z3522⟩,⟨Z762,Z1754,Z2699,Z3927⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1997 71) 101),Z2832,Z4011⟩⟩,⟨⟨⟨Z87,Z4139,Z87,Z87⟩,Z1195,Z2347,(R u128 (R u96 Z3294 96) 128)⟩,⟨Z455,(R (R u30 (R Z1521 u26 26) 30) u32 32),Z2548,Z3613⟩,⟨(R u1 Z821 1),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2754,(R Z3953 u76 76)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2054,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4030 u26 26)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4162,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u96 Z1228 96),Z2372,Z3324⟩,⟨Z609,(R u128 (R u96 Z1639 96) 128),Z2594,Z3690⟩,⟨Z883,(R u101 Z1890 101),Z2776,Z3971⟩,⟨Z1050,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2942 121),Z4064⟩⟩,⟨⟨(R u7 Z311 7),(R u91 (R u75 Z1375 75) 91),(R u107 Z2420 107),Z3443⟩,⟨Z682,Z1712,Z2677,Z3824⟩,⟨Z908,(R u37 Z1913 37),Z2798,Z3990⟩,⟨Z1106,(R u107 Z2250 107),(R u57 Z3117 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),Z2330,(R u128 Z3187 128)⟩,⟨(R u71 Z368 71),Z1489,(R u57 Z2503 57),Z3546⟩,⟨Z773,Z1760,(R u37 Z2712 37),Z3937⟩,⟨(R u91 Z958 91),Z2025,Z2847,Z4015⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,(R Z1206 u32 32),Z2354,(R u128 (R u96 Z3303 96) 128)⟩,⟨Z485,Z1569,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩,⟨(R u65 Z845 65),Z1866,Z2760,(R Z3957 u76 76)⟩,⟨Z1018,(R u57 Z2070 57),(R u57 Z2919 57),Z4051⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4166,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 (R u91 Z1265 91) 121),Z2376,Z3353⟩,⟨(R Z621 u5 5),(R u128 (R u96 Z1651 96) 128),(R (R Z2618 u52 52) u179 179),Z3742⟩,⟨Z892,(R u101 Z1896 101),Z2783,Z3976⟩,⟨Z1056,Z2161,(R u57 Z3000 57),Z4084⟩⟩,⟨⟨(R u7 Z316 7),(R u91 Z1422 91),Z2439,Z3469⟩,⟨(R Z699 u94 94),Z1727,Z2682,Z3868⟩,⟨Z913,(R u101 Z1937 101),Z2803,Z3995⟩,⟨(R Z1123 u94 94),(R u107 Z2255 107),(R u121 Z3132 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),Z2336,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R Z1495 u94 94),(R u121 Z2519 121),Z3599⟩,⟨(R u96 Z798 96),(R Z1787 u43 43),(R u101 Z2732 101),(R (R Z3942 u26 26) u76 76)⟩,⟨Z971,Z2030,Z2859,(R Z4021 u26 26)⟩⟩,⟨⟨⟨Z159,Z4154,Z159,Z159⟩,Z1215,Z2362,(R u128 (R u96 Z3309 96) 128)⟩,⟨(R (R Z490 u73 73) u76 76),(R u96 Z1581 96),Z2580,Z3651⟩,⟨Z859,Z1870,Z2766,Z3961⟩,⟨Z1025,(R u121 Z2096 121),(R u57 Z2924 57),Z4055⟩⟩,⟨⟨Z288,(R u121 (R u91 Z1276 91) 121),Z2382,Z3382⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),Z2633,Z3754⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z2790,Z3980⟩,⟨(R Z1072 u69 69),(R Z2168 u122 122),(R u128 Z3095 128),Z4090⟩⟩,⟨⟨(R u71 Z332 71),(R u91 Z1429 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u7 Z707 7),Z1734,Z2687,Z3901⟩,⟨Z921,(R u101 Z1941 101),Z2810,(R Z3999 u26 26)⟩,⟨(R Z1128 u94 94),Z2276,(R u121 Z3142 121),Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446505 ok2446505)
