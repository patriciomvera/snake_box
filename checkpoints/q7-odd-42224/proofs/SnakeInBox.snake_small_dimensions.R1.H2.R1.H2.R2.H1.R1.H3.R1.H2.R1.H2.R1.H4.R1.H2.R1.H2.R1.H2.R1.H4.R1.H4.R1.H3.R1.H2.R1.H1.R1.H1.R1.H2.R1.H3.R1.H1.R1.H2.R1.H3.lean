import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (lf 286725) (lf 26940786663433) (lf 5973401625) (lf 2056419)) (node (lf 14027071633) (lf 91882494582086001678942224) (lf 1144037465621446814) (lf 140204578693311)) (node (lf 1270064574955216914) (lf 69823350956079) (lf 9076870067985174806694) (lf 3227973)) (node (lf 106113677861009) (lf 6241787981) (lf 139104127590605) (lf 139649252048936))) (node (node (lf 13221568645) (lf 8560118009301034107016) (lf 14967087323) (lf 8523800663)) (node (lf 1946329107) (lf 132503030800529) (lf 9445746396616225063072) (lf 141304224555201)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 132506789404841) (lf 3195229)) (node (lf 1351717) (lf 1513262256791060496) (lf 13503584176538450182190) (lf 131953610063926))) (node (node (lf 10268844169) (lf 6936768500368374268044) (lf 15101305051) (lf 17114833147)) (node (lf 47830836387863) (lf 3355738132) (lf 59930162520101) (lf 3211529)) (node (lf 12819095707) (lf 9445602263833815416992) (lf 15906726059) (lf 3187075)) (node (lf 6778298373) (lf 1522266157846519826) (lf 508967238280806448) (lf 139650862661696))) (node (node (lf 1302673) (lf 16040583343) (lf 69825498701915) (lf 139104127525053)) (node (lf 48930482233367) (lf 9076653868811560468630) (lf 61029808136231) (lf 3244315)) (node (lf 35736342700049) (lf 14027382981) (lf 68726792429613) (lf 123155772080156)) (node (lf 56628540153895) (lf 1098999269451923604) (lf 1007715) (lf 138553901154406)))) (node (node (node (lf 1335429) (lf 468396903785332744) (lf 14564384921) (lf 1859763)) (node (lf 1812111379) (lf 132503030849709) (lf 436900847076180000) (lf 9445881521099733975230)) (node (lf 86871888846994) (lf 11732417495893667069982) (lf 57731273498665) (lf 3342663)) (node (lf 7084274890716363292816) (lf 7315628109) (lf 9298240007368016167116) (lf 117659287601196))) (node (node (lf 13221798021) (lf 95669055742114) (lf 16846119067) (lf 17114783975)) (node (lf 10182728842672787832836) (lf 450611) (lf 6778806307) (lf 1157564759124213952)) (node (lf 4228128799) (lf 106115691421881) (lf 16175145129) (lf 3244383)) (node (lf 3020202019) (lf 16174948557) (lf 132507192058031) (lf 1753174))) (node (node (lf 42334217805837) (lf 4228259887) (lf 14832853149) (lf 17114816731)) (node (lf 10256632915856673923090) (lf 34638307581975) (lf 486445941139456036) (lf 3244301)) (node (lf 14966841503) (lf 15369609413) (lf 62129722712165) (lf 100065759117336)) (node (lf 125905692565667) (lf 14698602707) (lf 132507192107217) (lf 131955757547606))) (node (node (lf 1187857) (lf 35737416622121) (lf 69825364451415) (lf 9445872513899808129212)) (node (lf 396334361072549908) (lf 106115288604825) (lf 4353927054535982366758) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 14564335815) (lf 132507057873125) (lf 138548935098396)) (node (lf 10847144907794660253730) (lf 52232641372183) (lf 811059) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 101716168335497) (lf 1843417) (lf 2072821)) (node (lf 10134659219) (lf 106114751766697) (lf 123710025179297) (lf 141304359002353)) (node (lf 51129505521685) (lf 106115691372703) (lf 7584161893) (lf 3293515)) (node (lf 1335331) (lf 15906513101) (lf 69826572574827) (lf 138550008840236))) (node (node (lf 22541666230281) (lf 1417261) (lf 53332555816989) (lf 16577781943)) (node (lf 86321931657349) (lf 3691405331) (lf 15504023779) (lf 3195139)) (node (lf 4228112407) (lf 141300197744801) (lf 7315742763) (lf 3195245)) (node (lf 24741763391493) (lf 16175079633) (lf 1080995317913796782) (lf 1966192))) (node (node (lf 112710479126669) (lf 7449468967) (lf 139103322218701) (lf 8389607532)) (node (lf 100615985504407) (lf 100617327796375) (lf 9003074085041039229092) (lf 3260687)) (node (lf 35736342749209) (lf 15369543813) (lf 68726792478765) (lf 131951596797976)) (node (lf 125905692565637) (lf 14564352149) (lf 9445818464107210014896) (lf 126458870415456))) (node (node (lf 5435957257) (lf 62125695672361) (lf 123710025195735) (lf 69827243663423)) (node (lf 101715094462613) (lf 139101174472861) (lf 131407143526567) (lf 3244337)) (node (lf 123705863954585) (lf 1044953874094915720) (lf 130307900350637) (lf 1376296)) (node (lf 100617059377319) (lf 122610110881991) (lf 2056437) (lf 100617059377319)))) (node (node (node (lf 4630683653) (lf 8560118009301034123428) (lf 6376104027) (lf 974951)) (node (lf 12013723795) (lf 132504104607917) (lf 9445746397716005191888) (lf 141304358904001)) (node (lf 414348759850450956) (lf 140200551833775) (lf 132506789404901) (lf 3342673)) (node (lf 11208532131) (lf 1712209) (lf 69826438324327) (lf 117659958689846))) (node (node (lf 92919001325701) (lf 486415151055323172) (lf 68725987057693) (lf 8389615723)) (node (lf 702645114753925252) (lf 3422855189) (lf 15504007331) (lf 3285391)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 4501501009324950700074) (lf 3285391)) (node (lf 55528088969221) (lf 1080987069898653840) (lf 62129856716849) (lf 125357211287616))) (node (node (lf 918828892453707908) (lf 11745452199) (lf 14832738461) (lf 139105067180221)) (node (lf 118209782210711) (lf 9076653869361651925158) (lf 9003074085041038983332) (lf 3326229)) (node (lf 53328528777241) (lf 21878194247) (lf 68727060930637) (lf 100066027552796)) (node (lf 1368103) (lf 1098999269854691524) (lf 9445818463007429755056) (lf 131956697071716))) (node (node (lf 10805715081) (lf 62126769446953) (lf 140202699612375) (lf 572024230804963390)) (node (lf 7969822190145161576596) (lf 1564735) (lf 9076870068535266394278) (lf 3277119)) (node (lf 123705863938201) (lf 181426532859980) (lf 132507057823917) (lf 125355600674856)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 2056439) (lf 127005875364007))))) (node (node (node (node (lf 286739) (lf 26940786647049) (lf 6510288921) (lf 2056403)) (node (lf 7674638256168252833928) (lf 91882494649641645491191824) (lf 1843297) (lf 140203773386943)) (node (lf 87421711769747) (lf 69823350956063) (lf 1908841) (lf 3211591)) (node (lf 123705863905425) (lf 7315529805) (lf 139104127590573) (lf 100067101294636))) (node (node (lf 10000375941) (lf 1342130966160048171) (lf 16846135515) (lf 8523800631)) (node (lf 1946361877) (lf 132504104607889) (lf 1859683) (lf 141303419248833)) (node (lf 8117414157133615939724) (lf 4362584112) (lf 15638257833) (lf 3244381)) (node (lf 24741763391523) (lf 1513271052884082704) (lf 132507192090855) (lf 138550679928886))) (node (node (lf 11342585993) (lf 8707709976289488486540) (lf 139103322218715) (lf 16980599019)) (node (lf 47832447000599) (lf 294932) (lf 59930430971941) (lf 3227913)) (node (lf 14966579355) (lf 1613893) (lf 16846282987) (lf 3219847)) (node (lf 88255274378863047984037892) (lf 1761491) (lf 508967238012370992) (lf 123159664394326))) (node (node (lf 1433745) (lf 8781505959783715651750) (lf 69825498701911) (lf 9445872513900345131228)) (node (lf 18143619751945) (lf 106115288719529) (lf 4353927054535982596166) (lf 3178785)) (node (lf 53328528744465) (lf 14564253893) (lf 68726792233005) (lf 125354795368476)) (node (lf 56628540137507) (lf 1098999269854576788) (lf 1007699) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 468400752277372936) (lf 15101272279) (lf 1728691)) (node (lf 5570207763) (lf 106114751783081) (lf 436900846807679008) (lf 9445881521099197104318)) (node (lf 119857237680274) (lf 11732696719620923834398) (lf 7584161895) (lf 3195211)) (node (lf 8264866511433774596240) (lf 7315496973) (lf 9298240007368015970476) (lf 125355869110316))) (node (node (lf 7231862348606289805445) (lf 128654538801323) (lf 9224371956933029675162) (lf 17114783959)) (node (lf 86321931657363) (lf 417827) (lf 7181492323) (lf 1157564758318907584)) (node (lf 6375612447) (lf 106115691421873) (lf 1925227) (lf 3277151)) (node (lf 55528357404707) (lf 132506252353741) (lf 140203907735727) (lf 1835104))) (node (node (lf 9887797112474236461060) (lf 7449485359) (lf 15101305037) (lf 2072701)) (node (lf 10256777031044749778962) (lf 531458844581576742) (lf 468429893160960036) (lf 3162383)) (node (lf 8191210140627843104918) (lf 13758931077) (lf 68727060930667) (lf 1245208)) (node (lf 95119098552453) (lf 14430134419) (lf 132507192107185) (lf 138552827412566))) (node (node (lf 3288473613) (lf 62125695688745) (lf 69825364418591) (lf 9335178535360133824700)) (node (lf 396330512580509704) (lf 101717040758936) (lf 4353927053985891008550) (lf 3326247)) (node (lf 106113677910173) (lf 1044953874766020804) (lf 139104396091627) (lf 139648446742556)) (node (lf 10847144912193109418018) (lf 4353854988144777773126) (lf 679987) (lf 10847144912193109418018)))) (node (node (node (lf 2483101701) (lf 128104984289445) (lf 15101272217) (lf 2007269)) (node (lf 10403094675) (lf 97318390276241) (lf 123710025113761) (lf 141304359002337)) (node (lf 144131132739452940) (lf 140200686117047) (lf 62129454227497) (lf 3342667)) (node (lf 2617548835) (lf 14832738501) (lf 69826572574823) (lf 139649520484396))) (node (node (lf 1188963496839159812) (lf 26941055082509) (lf 68725718605853) (lf 16577650871)) (node (lf 10537345173) (lf 12282388643) (lf 15772459235) (lf 3227907)) (node (lf 6375596055) (lf 106115557171361) (lf 7449960547) (lf 3309933)) (node (lf 55528357437477) (lf 15101206673) (lf 1974385) (lf 2064508))) (node (node (lf 95118293049477) (lf 7449600047) (lf 123709890863261) (lf 8389607516)) (node (lf 118209782161559) (lf 105015642742935) (lf 8707908163813707907236) (lf 3293455)) (node (lf 53328528793625) (lf 15369609413) (lf 68727060930661) (lf 138548666662936)) (node (lf 774711505958748292) (lf 14832787653) (lf 8892402629997261095088) (lf 138553498501216))) (node (node (lf 3288604689) (lf 35737416605713) (lf 140202833862875) (lf 69826438225983)) (node (lf 88520954929289) (lf 139100905906333) (lf 135805726941383) (lf 3309873)) (node (lf 123708011454623) (lf 1044953874766020744) (lf 139104127639725) (lf 105564391079976)) (node (lf 127005338443943) (lf 9076798002144061571270) (lf 2007267) (lf 127005338443943)))) (node (node (node (lf 4630814725) (lf 8560081976655523119240) (lf 6241869907) (lf 974935)) (node (lf 7748434236364146507923) (lf 132503030833297) (lf 9445746397716005191840) (lf 141304358772929)) (node (lf 103914654638229) (lf 140200551833759) (lf 15638257893) (lf 3195219)) (node (lf 11476967587) (lf 62128917192781) (lf 69826438291503) (lf 123157516910646))) (node (node (lf 10268778629) (lf 486413501586505740) (lf 68725718491165) (lf 8389615707)) (node (lf 1237015) (lf 3355738132) (lf 1876069) (lf 3326211)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 16040960235) (lf 3309935)) (node (lf 3020201989) (lf 1728595) (lf 62129722499121) (lf 126456722931776))) (node (node (lf 253969) (lf 12819226795) (lf 16980353181) (lf 141304224522429)) (node (lf 819742003801809042) (lf 9076653869361651925142) (lf 1892455) (lf 3211543)) (node (lf 35736342732817) (lf 21878325319) (lf 68727060930605) (lf 1277980)) (node (lf 30239321546787) (lf 990910679371776148) (lf 1007735) (lf 138553766936676))) (node (node (lf 11879456905) (lf 62125695639569) (lf 140202699579551) (lf 572024230268092478)) (node (lf 7969822186296669536392) (lf 35738356211759) (lf 8781695141208057757862) (lf 3350935)) (node (lf 106113677893777) (lf 1794253) (lf 139104396091597) (lf 126455112319016)) (node (lf 819750800968704162) (lf 1777753) (lf 2023651) (lf 819750800968704162))))) (node (node (node (node (lf 141839281831940) (lf 216195324652584968) (lf 15101272279) (lf 2056371)) (node (lf 1204243) (lf 97318524526761) (lf 53332555735073) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 69823216672815) (lf 62129454243941) (lf 3227975)) (node (lf 123708011454617) (lf 6241755205) (lf 130307497500845) (lf 1409068))) (node (node (lf 11074183301) (lf 1342130966160039970) (lf 14967070931) (lf 7986798647)) (node (lf 1677893637) (lf 8855234388183685070992) (lf 6913040483) (lf 1157564759124345056)) (node (lf 8117414157133615890572) (lf 4362584096) (lf 16175145189) (lf 3277149)) (node (lf 2751766563) (lf 1513271053890756624) (lf 140203907735787) (lf 139650191573046))) (node (node (lf 11342651529) (lf 8707709976289488437388) (lf 123709890977949) (lf 16980599003)) (node (lf 47832446984211) (lf 1499191) (lf 59930162274341) (lf 3326217)) (node (lf 12819095703) (lf 178125984538628) (lf 9224444023324234498218) (lf 92369177608216)) (node (lf 95119098552483) (lf 1794259) (lf 508966138500743216) (lf 125358687682646))) (node (node (lf 1433759) (lf 1450033) (lf 53332690001951) (lf 9445872513900345131196)) (node (lf 48930482233365) (lf 106115288719513) (lf 4353927054535982596134) (lf 3178789)) (node (lf 53330676293657) (lf 15637995717) (lf 110016382146554406048989228) (lf 126454307012636)) (node (lf 56628540203047) (lf 1761367) (lf 1007667) (lf 138554572243056)))) (node (node (node (lf 10872832132) (lf 468400752277356552) (lf 123709622509721) (lf 9224480056518695862450)) (node (lf 3422740499) (lf 132503030849705) (lf 436899747296051232) (lf 9445881518900173848766)) (node (lf 119857371898002) (lf 11732696719070564040734) (lf 62129454243881) (lf 3244363)) (node (lf 8265006124671624773776) (lf 14027432133) (lf 1957999) (lf 126455380754476))) (node (node (lf 1122313) (lf 128654404575394) (lf 1810525) (lf 17114783927)) (node (lf 10268876947) (lf 417811) (lf 6913024035) (lf 1157563658807279808)) (node (lf 2080595991) (lf 106115691389089) (lf 7449976939) (lf 3318163)) (node (lf 6778298403) (lf 123709085556881) (lf 140203773485287) (lf 1867876))) (node (node (lf 86321394720901) (lf 4228243499) (lf 16980386013) (lf 68727732019293)) (node (lf 10256777044239291965458) (lf 531458844581576726) (lf 486445941139210276) (lf 3211535)) (node (lf 1318945) (lf 1876165) (lf 62129722712109) (lf 117657945423896)) (node (lf 125905692598437) (lf 14698569875) (lf 141303419117745) (lf 139652339056726))) (node (node (lf 2214731785) (lf 62126769446959) (lf 12913153249393756520478) (lf 9445872510601273245884)) (node (lf 396334361072549896) (lf 106115557073053) (lf 128108608413863) (lf 3195179)) (node (lf 123705863954589) (lf 972891882010476680) (lf 132507057873069) (lf 94569274638376)) (node (lf 100616656707747) (lf 4353854988144777773078) (lf 549504032302579762) (lf 100616656707747)))) (node (node (node (lf 4630585349) (lf 101716168319113) (lf 1777817) (lf 2023543)) (node (lf 12013707411) (lf 132503030833321) (lf 123709890961617) (lf 141304359002305)) (node (lf 414348759850500116) (lf 140200686117039) (lf 7047258153) (lf 3178833)) (node (lf 6644080675) (lf 15906611405) (lf 62129856897071) (lf 1490998))) (node (node (lf 1188972292932182020) (lf 59926672416805) (lf 68725987057741) (lf 2056315)) (node (lf 10268876933) (lf 12282388627) (lf 15369789603) (lf 3252619)) (node (lf 6375858207) (lf 141300197695649) (lf 8255299691) (lf 3211631)) (node (lf 2751766533) (lf 16174948497) (lf 62129856946257) (lf 2080894))) (node (node (lf 112711552966797) (lf 12819243183) (lf 139103322218653) (lf 8389492828)) (node (lf 100615985488019) (lf 135801968320663) (lf 9003056068993060733092) (lf 3326223)) (node (lf 53330676293663) (lf 15369543813) (lf 62129722662989) (lf 139648178307096)) (node (lf 1026913085091496068) (lf 14564237461) (lf 9445818464107209818288) (lf 139653010145376))) (node (node (lf 5436088337) (lf 62126769446957) (lf 140202833862871) (lf 572024230805094494)) (node (lf 6789122479188201341064) (lf 105565801250972) (lf 131407143297191) (lf 3326257)) (node (lf 88521223381137) (lf 1044953874766004360) (lf 139104396091621) (lf 117659019165736)) (node (lf 127005875314855) (lf 9076798002144061571222) (lf 2007251) (lf 127005875314855)))) (node (node (node (lf 10000343173) (lf 8560118005452542083208) (lf 6241869851) (lf 974903)) (node (lf 1220629) (lf 106114751733905) (lf 9445746397716005126304) (lf 141304224686305)) (node (lf 6936696433977169445004) (lf 1144019871287591070) (lf 128108608659625) (lf 3227987)) (node (lf 11476983971) (lf 53331750395921) (lf 13503521126143666995246) (lf 125356540198966))) (node (node (lf 11342520453) (lf 486415151055273996) (lf 12839366271999406604316) (lf 8523833451)) (node (lf 30238247673875) (lf 409636) (lf 59930430972003) (lf 3350935)) (node (lf 14966595743) (lf 9445602264933595480224) (lf 15906726115) (lf 3342703)) (node (lf 6778363941) (lf 6107619411) (lf 508967238281003088) (lf 131954281152576))) (node (node (lf 385041) (lf 16040452267) (lf 1826911) (lf 139104664527037)) (node (lf 963857191877664914) (lf 9076626847213796245654) (lf 61029942616135) (lf 3277079)) (node (lf 53328528777233) (lf 15503909063) (lf 62129722466349) (lf 105563585773596)) (node (lf 56627600613411) (lf 1098999269854691476) (lf 974947) (lf 139653278580836))) (node (node (lf 14026940553) (lf 62126769446929) (lf 1008928926708973726) (lf 572022031244836926)) (node (lf 7969822190145161576584) (lf 35738356211743) (lf 9076843046387410583718) (lf 3178821)) (node (lf 123705863938193) (lf 1925339) (lf 139104396091565) (lf 131952670539816)) (node (lf 1384489) (lf 6510288983) (lf 2023635) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 468400752277372964) (lf 1777879) (lf 1859795)) (node (lf 1543675923) (lf 106114751783085) (lf 436900847076180048) (lf 9445881521099734106302)) (node (lf 120407194820755) (lf 69823216672799) (lf 7047274597) (lf 3260743)) (node (lf 123708011454609) (lf 7315497029) (lf 139104127393965) (lf 105564659515436))) (node (node (lf 13221666949) (lf 129204227498147) (lf 14967070875) (lf 7986667575)) (node (lf 1946329093) (lf 1466419) (lf 7181475939) (lf 1157564759124345024)) (node (lf 2214846487) (lf 4362469408) (lf 15638241449) (lf 3211615)) (node (lf 55528088969251) (lf 15101206733) (lf 140203907735783) (lf 1572928))) (node (node (lf 756688309946753156) (lf 3288719399) (lf 16980353243) (lf 17114816747)) (node (lf 47832447049751) (lf 34638307680279) (lf 486445941139456068) (lf 3178765)) (node (lf 14966579351) (lf 1679557) (lf 1941613) (lf 94568200896536)) (node (lf 125905424130211) (lf 1728659) (lf 132507192107241) (lf 126458199326806))) (node (node (lf 11678236816) (lf 35737416622125) (lf 69825498701855) (lf 9445872513900345000124)) (node (lf 144128933447761928) (lf 101717107875993) (lf 4353900032388126785574) (lf 3211559)) (node (lf 53330676293649) (lf 13356277897) (lf 110016824868412175078228012) (lf 131951865233436)) (node (lf 10846928735012546469922) (lf 47834326425623) (lf 811091) (lf 139654083887216)))) (node (node (node (lf 872488965) (lf 97318121824393) (lf 14564384921) (lf 16980549861)) (node (lf 5570224147) (lf 132504104607919) (lf 123710025212113) (lf 9408965512754617893054)) (node (lf 1286173) (lf 106115691372719) (lf 7047274537) (lf 3260747)) (node (lf 8265006124671624741008) (lf 14832771277) (lf 62129856929895) (lf 131952938975276))) (node (node (lf 22541666164741) (lf 128654538793122) (lf 68725987057755) (lf 16577781975)) (node (lf 10537312403) (lf 3691405347) (lf 13060772241828668530722) (lf 3162371)) (node (lf 6375596059) (lf 141300197744817) (lf 7315742819) (lf 3195235)) (node (lf 3020234789) (lf 132505178579089) (lf 140203773452463) (lf 1884262))) (node (node (lf 95118293082253) (lf 4228243495) (lf 15101304989) (lf 68727664902236)) (node (lf 100615582834835) (lf 531454995955236886) (lf 9003074085041039229124) (lf 3244303)) (node (lf 35736342749213) (lf 1613957) (lf 68726792478821) (lf 125354526933016)) (node (lf 125905424130181) (lf 14564352197) (lf 9445818464107210014928) (lf 125359358771296))) (node (node (lf 3288473609) (lf 35737416605737) (lf 12913288357382577635358) (lf 2089087)) (node (lf 396334361072533512) (lf 139101174472877) (lf 131407143526599) (lf 3178801)) (node (lf 106113677910169) (lf 1044949476048404616) (lf 139104127639781) (lf 100066832859176)) (node (lf 127004935774371) (lf 4353854988144777674774) (lf 2023669) (lf 127004935774371)))) (node (node (node (lf 2483200005) (lf 6789194545579406164104) (lf 1794139) (lf 1040503)) (node (lf 10403111059) (lf 106114751766673) (lf 141302345474257) (lf 141304358904033)) (node (lf 414348759850500108) (lf 140200686117023) (lf 7584161833) (lf 3244369)) (node (lf 3615787041520735256611) (lf 8707854109071898083468) (lf 69826572574767) (lf 105565330604086))) (node (node (lf 92918464454789) (lf 216197523944275980) (lf 53332555702301) (lf 8523849851)) (node (lf 10537312389) (lf 100067571941522) (lf 15772475619) (lf 3260675)) (node (lf 3468267126628559306774) (lf 7121298999747529801888) (lf 7449960491) (lf 3244399)) (node (lf 6778331173) (lf 132506252353681) (lf 62129856946225) (lf 117660629778496))) (node (node (lf 774704907479523460) (lf 16040468655) (lf 16980353229) (lf 141304224768237)) (node (lf 118209782145171) (lf 7010591510958326464662) (lf 9003074083391570215076) (lf 3178773)) (node (lf 35736342732825) (lf 1630279) (lf 62129722662957) (lf 92369446043676)) (node (lf 1026915284114751620) (lf 14832672917) (lf 9445818464106941382832) (lf 126459138850916))) (node (node (lf 5436219409) (lf 35737416572945) (lf 140202833862815) (lf 572024230805094462)) (node (lf 7969714099905612644488) (lf 138551150084252) (lf 9076870068535266394310) (lf 3244351)) (node (lf 106113677893785) (lf 876621) (lf 132507057823949) (lf 123156577386536)) (node (lf 127005875298467) (lf 9076770979996205891734) (lf 2007219) (lf 127005875298467)))) (node (node (node (lf 11074084997) (lf 8560118009301034123400) (lf 6376087579) (lf 8523800679)) (node (lf 1677893651) (lf 132504104607913) (lf 9445746397715736690848) (lf 141304224686273)) (node (lf 8117288054694580748428) (lf 1581121) (lf 16175145191) (lf 3277139)) (node (lf 8338730055520019054755) (lf 62128917192721) (lf 13503584177088541573166) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 103915728511117) (lf 12839492372788972978204) (lf 8523833435)) (node (lf 30238650343447) (lf 409620) (lf 59930162520133) (lf 3178761)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 16846266603) (lf 3252619)) (node (lf 55528357404677) (lf 5839151123) (lf 508967238281003056) (lf 138551351017536))) (node (node (lf 148437157003280) (lf 12819226791) (lf 53332690034775) (lf 139104664395965)) (node (lf 1253401) (lf 9076653869361651826838) (lf 61029808365639) (lf 3326231)) (node (lf 53330676293661) (lf 15436792007) (lf 68726792429645) (lf 117658213859356)) (node (lf 56628003282983) (lf 1098997070428668052) (lf 974899) (lf 131956831289446))) (node (node (lf 11879587985) (lf 91880723694654925561987088) (lf 1144037465621479582) (lf 141304358985951)) (node (lf 7969822190145161560200) (lf 69823350956087) (lf 9076870068535266164902) (lf 3195205)) (node (lf 123708011454621) (lf 15705260236) (lf 132507057627309) (lf 138549740404776)) (node (lf 26940786663461) (lf 53332287348761) (lf 2023603) (lf 26940786663461))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c2108688933f181416c499d86260b7a4cdc1b70fb126662bc84d29327264c166446988d611a442446e3813a03da0b4c05f02d21b2c3a086e2932f0a5c3d4499583c2164c2744993817603e24c8c02d01ed263e135827b06170c2c37cc6f900bd1b4639c86d08f4b185c3d2498d836e1e2a4c5c2a91041262630d861d0f31261e3d587b508c61ea24c2c1a112c1260e2bf85d4930310b44aa497f8a3e169c2eb497d85d20d024bdc2a9103925e60d0892a92ef154c32a49758a8e25ce216865492e310b44ac496f85b60b64068888892db175c2ec839512d714ec1bf47e38c2e1f8a4b4c60b07e9259e188830f00cd25960de81af0ef1218615487948e9f24ac3ca468d835e24aa345c29d10c10c6e18c831b00cd17e60de874e89b31a342fc868a89a713642f984d292c707cc2d784f892c322b415e495f915a209a4aec55b0ca9256e2ef82be92b318dc3294957896225124aac8ad057d254e05d845d07e92546150894f8086087a22fc3bd08be0faa4a6c6370cf1252e3a086af00091c0639f8700929306dc2644947808a087a361c73f0d85251631485a709ed250e2bd866290d70b8c43549418872194a389c71306f124fe0db8513041924f62a386549277076417049398a8e19aa49bc2a9059d24d62fe83d891371844203889a9267116c1ee48678786101c1ee43e3888e10aa12fc2dd05b6097c43343db87b617d41f149318bf20b62497c04506e124b625584ad101524ae15482bc925302fc05e8812924f06dc4064847836e1f723fec1ed108d0a5e061862705990a1e14b828700cd09fe13f87fd00bd249613a83268d9b1b3402f42bb836e0aea491c2751221248625284e2923f09bc193491d900a0f8248dc1b71233028c16049178c0617c4250838d07b1050e0a1810c922b0e8c02f87150e821b2a47ec58711f9244e0fa82d89223057c193490f8a321342486c0d705b91e9630e87a48e1b1c341bc490b82ae0c92484c4a5098d241e016820c91f3025c47c47e38c321f8a482c14d064d240e32087b481e703cc10b48c59126190c30185f11189008e1a58023072d240630c861d0fc61e94069887a91ff07b416c470f8e4a1ae61bc86b90e1d23f602a824491f7180c2f88347080e0f6247cc13f021923de2f084c8830705c40c148218c4a208247ac4c90bc21942479c50903c2081a459c8b30cca0e4c44948e9888e23a2478c181053a0ba419f48ef80be0c3437cc6d10e721be2476c5530ca123ae09e807f00cd1b5e00280a90d5e1d0436b48e9878a0f82473c4b1069a146c26a48e58c26073c1aa84d491c715ac2d185ce91c315ac2e748df88e223761e483f291b7034403348d9829a0c9246bc2a905992356154882491a70f141ec48d1885a194a146c28d00cd233e17f8324919b18dc32748cb8ad2232625984ce918f02d41ef403b80760d3c1b848c5901e231243ec64110f923161a383d891870a8c147806691830ed403348bf80fe095c03348bd8b26118c33d48bb894a132245cc7430d6122de291835e916b18dc32848b38cd2199c2b5857b112119f61ae887b0c0e13f233dc67d0bb619ea458c5df0bca19e2451c5ab051a175a43bc291114519b60c288768cd319a42f8866c9137116c44d48af8b3219d2456c5e50ca522ae1a684ce9153164c2de48418d2a2102453c70b06f1229623a862b0d11228e0e28216914301bc193489f8166227622d861111370f0c1ee489988c619e2298c237047a14c411248978c0e0f7244ac3a70941224e32188918c8a0dfa447c611111b116c17886668333087c0cc8220911707b416e488983e2019a443c1c70439221630c861b0ef60d743ba48838afa17620c4c499094204f40c4488183ea087243fc6410cc521f62d386868e0f1ce4383487b86ba18bc1fb48798c6e158432848778d420d0243ac613069a1352439c1ed05660b72438c3130c5a1a1a437c61d10db0aa4165486b83e22196432830f0bff17fc16f486983da0acc16b425584aa219e09d806690cb0c3c16b4863851607c410f48618516019a0ebc221043e06640eb485f878a0f7242ec6130c0e12d442683de90b70ec435185d890b318ac1fa485786ba13f242ac60f0b061992429c415015a03ea376c7430dd9214625285070995213e1d884a0909b02b4006484b853e175a2c7c5950b1e212602f83790d9a1d0c385484785b20b740a280dc879f181c1e784d4908b113c1ee484388b6199a420c6410cc920fe22683dc907b0f0c1fb483b82ae0c9a41cc3c307e920de22d866a906b0784272483387860fca418c0ad078e0f720c1c18300cd20be0b78066905b0a7c0b7833e9057189427285e9059d1b5638486bd80be1af436a482983420af2413c1af057920960de82bc904705cc0c380669043078416547f78c4a1fda40fc57909a120760db82bc90370914121819b045d20660b28324902f057c1924815894a06cc2644813800a017c35887430d991ad600286b38d6a1aca408c2a9057d203e223845706fd203615482c0901700141bc86b30e7e1c32404c44d0cc5201e07a8805813a0afa401c5470ca120061db82a10bad1aee00286bd0d751ffe02f82810ffb1b2c3a086ee8ff7191c324837e8ff314840fa821e8fef078427285e905951fd60f2859509c91fce218845f09111fc61fe84030e991fbe1fd87ed869a0f623f5c2750645) (ReplayFast.packedGroup 6 0x26fc2178435150a1c4c14085518c72154432849bf8d961bbc32986550c7218ec4df88490ac60a02558c2a9052d2abe13e89bf8ab226fa556c15301d92a5615f8a950ca52aae17f862310d92aa605983da954f17f41ef4aa5885e2a8e31d86529543194c3288389085e1c321c9c3930ff52a7e17c814d066d2a76191832714a20bec0b38848953709dc0b38326953317842634a9781460b0a54ac09d085a0f72549c2c3057a2a460528738951f1b3435b86b10e72027c15f49ad935a0af24d0c139027a2682546c54f0e192a2e0db84cc951306841614a87813a0b0a541c301060621222a5c54b15052a1613689bf10922a0e31c865095030d342694a7f8b2e164442449b3858626cc15f421d803a009410e4a7d8a8208ba53dc2610639295e52b878494f310b404e89529377021c06445058a0a26ea4d0c9a105b529de159863103ee0b82363c3f707e6051c04880da80971b2c363804a94e318f45384a7583b207d43ca862305fe22c416549f38a9227ca539c3c307b129c631f884894df02d41ef802101f529b622383dc94d718fc33a4a69869e231a4e5c39f1395299e2f583ec93cf06dc4f34a6586ae0fba52dc645088e199a4e3c9c70f09296652c856b0af6203c52d837e94c7178c51b4a61853a0d0252fc0b51099297652c89c70ae6203a52dc6450ccd296633286690c86203a52bc1c903a20032507c56f141d29564818a1294a710541ef4a5185fa293e0aa8324949b0b3c165800502621b740654a4b8e060d62524c1c10581291e3118a46851b0a841464a4785520bfc1664a4586b21c1438646d589ca138c0ef86d492a703a44a984888dab1b541ac4a438fe61c32520c44108e6126a1c9c71f0726270251fc2e512ce0b6416d81f911b5260e31980d310791bfe15982b500190abe15782b10d610ebe1a286ff0d810a6e14d83af13051356309834d1476135251ec475106528ee2f9860707bd28e60f0820a946f18842318674946b035c1e5887a946709e441d4a318a6617b22c7c5c50b7e0e7c1cd858e8da719d42f684630da528be17c84d8945b0d744a24a2b824e04cc2444a2984961c2a513c5a50c8e1a12512c26906020c8a511c51f0e6718c425c81f709f115962b283790e65288613b816182c20c9a50fc153017e03b221ec70f0879069e25481a6943b0c4c4524a1b82c21ada50cc4b509ad0e2e11c82370716012a017c02f0372083250bc15901d1285605182be9427183c2ba8662939f283c4e74a1186fe15ec3de4a0f8b020dfa4e7c9cf0fb127ee2be89fa8f1f1e3c2ba878a8f0f271c3c34a0d82ca0c9a505c307060a1b324d4c1b71351069e0d384c89413054c503c13101d124ee17c893a940b0594501c279064d280613c832293ff081c009820a93fb038c10649fb8b061f624fcc9f90f821a443de49f98d2a1a7c3f349f78b0627d6307866a88db1c9c23648b991720332095c129025619e24f9c5550e1927c62c9861f0ce927be2a484a709910d261a4851b099d047e086811e93db0d0419d8311050d26360d7898c93bf277c1fb49eb835e0b0a4f4c30106061ada4f3c4a50a1213224f2c0bb01d5278e29d85b093c3024406e49df81b211fc1f949dd8686132a12bc2570b6122663108898935f187c4d749db8d6e1c141ad49d9873217124ebc2ef138d05060a0814908552756177857d0cd1274e2308467109127460178208939f15ec1bf49cd8b0e15cc1bf49cb873621224e4c26f0645271e33386690c8619142c3837e8347076c0d18208938b151c26442a580c20a924e1c6290b5a13da4e0c5f10c060f724dfc26d0a962122108c1d9059e02ec07b821101f124062d684b70a89225e2f988968dc70aa446b82bf01761b8a453c293050a019a3f6c29105d20cda3abc613096618323a1c041076a020a3a0c6130fd91cfe1a383a708960e5a39cc2ab055a1ad2398c7e303ee0032397c46108c61c4c35c86d30d7612a42f6472d8c26135a390c6550ca210cc21d86390e191c7e2f8860307bd1b962fb860b07c113fe3ab81b70ec513ee27d85fb09fd070e4a586b50dca1c342af81c28df7103c48043e38c8a0f8a37ac6fb0de91bae37d86ea8dbf1bec36f46d98df61b62362c6fb0d890de6396837880bf1cb402f40058e7200121e0c73f07811ba639f86e88e0b1cfc38244af8e8612ba367c7430d9d1c763a188a68d631d0c358471b8e861cc2388c7430e411bfe3a186fe8d971d0436544af8e5e12ba1e0c71d07811b4e38f83c08d9f1c6c1e043798e220de202fc6d300bd1b2e365805e8d6f1b3c02f40058d6e00124c7c279131d25be173896e9203185c48048158a12205248bc44b122d19f6317867c8feb18943fa482d85d220b24a8c52912a1258e314896287c70f141f1403b882a00ea45dc5071175218e171886291cf184c47348e98c2223a24dec3130d320cfa4ddc5931373129427249b78d3611d424d49b58c5e0d7427b492f86ba24ba368c6d100bd22e600288b90db526ce15682ab036a1ad237cc6f9061126c606182ce8d631ac40024037806e085a4d7c5930ced095628a85170fb101fe03f8254935b17a426449ab81ae0b6a357c00503861abc3a086e4935313244d3c5e905810a2614d828900cd089e113819e8d67001435986e0934b117433c470b86f2167438587430e69268e31980d905b5268630286888847)) (q (ReplayFast.packedGroup 6 0x1ecc25280450dc61e14177829113421a5434f87b50f62164c27281d9042e21dc0e5800d14eb033c42946e3837a22ec42882bd0dc60b0a4cec0d30c66102441e418b91c601ac3d382e9027228243d982a9057a06840de878505de0a444d086950d3e1ed43d8818b094a164c27281d905bf011410b418b8f5e01142918220827328243d9866d11c601ac3d3810f0a06141c28887af0f621a7c09c87950552285453a874a82730a7c17181f50c621fe44a8804512ce0cfc16f813903151ace30a86190c36185c3d787a90f6a07d4069899c82031acc0804aa388722a36051895494eb0a7c174804504421fe451fc1a10e9d28f614e828b12ce019c0688a4310d203e401c820f001a025416b40e78c52039a336c66d0f66282651e81ad0382282415f80a10d6a1c842af854f0e1a10ce2198aa2941317944568739141128f616182bd0142029c2f282ab115a1ad4504c651086610ec54649c5837a15844d3c2bd10b71794328466d91c601ac3d386a10cda140c28385110f5e1ec41d8829f1576216c2d185a90af60dfc411844308221282336c66d134e1d2a336c06b0f4e1a84471866d0f0a06f415e82c30bd2027426485470826184422689c10cc519b617482ef052219b24d3c06b0f4e1a8405182c3037a1e1417789a091c71bf43b848d9938a1682440c631147d21f61ec83dd068602744d384ca8dfb14540db846b05860af426484cb0dc7028405382ab070f0e1c370c94b0dfa0d121d2c43912c10e4e2a988b4842302744ee83da8313155c3c240e78b5e0c54343406b90fa06840db81ad03821dc403587af0a46039c3a58415008a238c0c4879505520afc04e80a10d6a0e943d5815f03121e545288325064e0be417f82fb04ca1ed435b821b0c5201a413e81f30422019c3d8813d0b4e0e4c34743a590fa06b40e081a1036e1dc403587af0a46039c3a5804503121e540de878511c6105450488d90dc50626173888082270d7451e40e781460afc43e81b70ee201ac3d78157064a0c9c13282f90146148c0d082a705521e540fa863105c2086c05d802d01cd01ae43e81bd0f0a06dc3b881c1035a06840c486190a0e044c3d583a514121d2c0518157057e0c9c1568739047e1ac437086c100d600d4547813101cd0e961d28322941301142088a090f2a0b9c53a8217050a229c0c18a4294eb0b9c0f881ed0306297c07f4a09808a0aa417e82ff05f60afc3da809d01421ad435b815b064e099413e87b1076214a434b821b1146060c10841138a0e186443e81bd0f0a06dc3b881c1035a06840c4815f064a0c9c17c824904ca28243a5804502260ff43d48a750f2a0aa452882bf01421ad400286b70dba09f406587b1059e14a40ec821a94eb011420a82e701a603ec429886914b302d40064113808a057c1938265064a092430c8a5914ea044c3ca82e7042e076427285290f62164c2dc88ef026a122a089c15f064e0c94124811294eb088417387950227294415481130d6d2966022826502be186413e80770f62123429484390442086c3d982e703b215f43ca84e505fe16343da86910ba12826124815f0146100c50480ef00de2a3a521c2e701a203f2471c4150c3618743d489830f29220e07f813901f521f60c482bd05860a9c15482ab055a028c053879512961d2c37e887d0a06145428385110ee21ebc3d882e703ea011431882dd043e0344146487d899613241c3834490132a1c1ee473f849212342448077026a1ada20ec6e90d6d044e15f80a10d6901ae02d815b00d6044c08c841d020116863088808874b1864192814f02b608fc35b86b50e722b3a11fc24b048e13920c4c4a50f5e0624291846b0ee106261d287b3094a1ebc2f481890f6208fc3d5815f08d61dc41928327057e0af417c8265014606843a5804504420b9c3ca82ff0f6a12f6348862910f911ae2f4881c847f06243d883b1047d06260c484a50f5e129c2f484a30a222b3415f82bd0e6e028c0d081b709821d2c3b885bd0b8a01142c6824b04ca09f44da86b70b42086c3d4846b14e908fe1d287b3094a1ebc34e84bd047e238c1bf423f874a1ecc34e831f021e15ec22885d90cd20bd411f873e897b0e943d9869d0bd2191422184bd0afa12fe3088662897b20943c24227808a0dca0c4c399074a1ecc25287af094e17a42518acd057e0af438b809d014606840db81bd03121d2c3b887850c221054291804506ea0dcc1a3834f06ba1ea411383dd089a1eac0af839b07fa290a113c60b078e0f14006837f03de089a1d2c5e10ca212f425f8ad083131ec425287af0a3e12a42f4831f021e06240af82bf064e028405380770d6a0c9415e86f104922b1a0c4c7ab082218441cc87b10f560e9434e844d00d2128452c818902e20bd4144888295a317a415e84c115312b3e05082be959b17a425482bf0142029c35a4acb857a17a42654ac7836e2b1a564c1ad0d692b1e0de8280958b14642588ac38c1e133a117c245048215b41174ac18b4612dc4da4abf8b4612dc27c4abd8c22296255dc6a30762175a460c97f0292230252ec06f00e217124d0c61114b922fe189862d06760ce44d088be92af14644ab4a99953219424c1c35d13052ae623a86970d0922ae30988aa8293169c314868502921a1a036c07100da122a55bc2a914292ad614a85d09567064c15e49bf85f60bf435e86cb0dde) (ReplayFast.packedGroup 6 0x1f125adc4bb0a3612c4455891f169d211e30b87810c2e2de430d87cd0bbe0f0c2028b5b0fd22a5415e8613108d2d6e30b861b0f9a10141e187e30f4a1854308844d107e009c04e89030dfe18345ad84b1108d2de65bc86170c36101c3e64b798c2e186c3e687e306ba1f543d285db0c2a0f0c41989df08421d043ee81b716be184454887e896ef0c6c344868708f616ac03348bf917e21c25bac5df10392dce481884296e304c40764b6f85f20c925b6c249151d2da60d08b68820b0414215498d85e621523b6c1b70eda13fc4c687da952b176c2ef8a94931b190417988428edb25944c6876c96d7123420c846e96d3151c2684b678bbe0af4502899a96cb280c3f24b118c02073426885471621207e0e684b1103d2d8e2278a2b87862d721a5c4b10af222aa01ec03d069628aa5b0c1b70aa61322013c3d9004e0f725afc5df07ba02741604b5d880e1d0215dc5df05752d6e2ef82c096b3144c2644b5787ba009c37f4b558f1e1e442bc87e496a7176c4764b51869a0f6a5a7c7c50b061e225a6c4890702122a5a5cadb0ed12d2625c860706ba101c43d883313be108456b4b4782ca24920b0c27d02c12d1603885c29687059c5a0c27d064d2cfe0bb87ec8d77027c05286ba955f10bc5574b3d8326204a57dc55915f513361a184cc8877156421d865486130c2435a4b0d82b2122220ecb0d058507ae20e81ea9677178c4f84b39878e00320cbc4a9032d07ee0ce81fa966f00cc36186b6966b0be440c4b33836e2a42598c3e709cd2cbe0d78206953f118c44c8a9f09112cb60db88f4965706dc1044b29810e0b3a593c1bd11752c9615880bd059d252628a8948964706dc3eb40f18c6207dc53b80f105b12c8603d8046963f154c466499b93361df258ec92b0edd2c6e50087c0963315c42c2837e962f154c2664b15869e02dc1ef4b138cca0e543334b118bb61942587c3c7015e2b6c1f04b0d814e1ce22cbc5b50b2e1234243816313a52c2e2eb83910ba12c262a388b4960f06f41614b058cf2094c33a4b038c021a224c0c09d13012c062b5837e95ff06dc0e14afd8abe2bee21a865495230b0c15e8a9115c12be60a282d9033e096c18e4af7836a069435a4af58c5213ec27b8601097221c407381fa95e715dc578c56906fd0b6e17282da881b11d4206849a93cf0aa431281e1059d241e28484a5036e279c2658547068617641ba8265120d2bbe2bf856d06fd2bb63098a3b099d2b96455834d082a28ea56cc611088e198a56bc5f315ad20fe1e1883e950b09f45424ad1839e2b4242bc2e310ad2b5e3038ae493bf18cc4ef42938c262b5a01bc293006d232630988c88443149c110483f8c2220fa562c62d15b12ae63158ab8921f12c4487434989620d22398c7310f491ace31986b29583147c56049fb8aea2b123c7c9fb0f1d2406323890093ab1a7c4ea49c3896e270a575c0110dad01f603e804695d30d341ef4ae78ae6199256ac0c307fe285a569c44b06fd2b46293835115aa2b4426949a1853a268201bc1cb006d215e291863103ea0d7442b84fd053a0a2c573485783ea148c5698856948b118c2308a4495a718242fd81f50a462b4a464c34d0a4e2322573c6091347259c4d1806695cb0f641ee802701220032571c4b903de13e23fec00b0ff92b8609c8aa0828b0b740a282d895bf18dc33a4add856a037256bc8e506aa2b5c2598adb88b211241bf4ad983e20c6416c421f8432007c10f47fd85661ff247fc2b311fd2b5e47280b70c0e0f8256ac03d06a20dba486c55b1169025e04b890c95a70b6410f804312cd166e30f83010b3619da110c03d039e0882568c39107712b3631b89ae8b8316342e04abb8e2a0e8a51ec7b704ea1e22515c35d06e127e623386788a0b187c28240d5856a259c03380d505b5275e02282209343010c11048b38c1e15d445986650c02135a486c13f01b920fe202883e91c711cc3248688909f0acc0fb82dc908303e400e80fc8f070acc00646e3800e002c0ea46d38c6e2502359c2b5121919b60e785ff838e003216bc5ff05ad14e62c18840879b0f34049842a894f1e0c0d7876e88631044427441f836e0ab4184c09f058104e631c854f0ca104062b0806b837a14444d6400591c601ac3d3841f0e960ba4002861d0d661e52002ca090f6619b43d581010c2210dc218842d00d61e9c09c82bf057a028405381bd035a001435a87850e1a275c25386950d3e1ed43d885910c7a1b4a09cc139083e1d2c50487b30cda1eac0808611086e10c4216806b0bca17a418482c30992132c04e80a70a8e0d0c39c83db07c21c34204860313de14b43d48663146e27e2184c2a90bd2179450487b30cda1eac3088437086210b403587a7037a07043c2873913ae1bdc38686950d3e1ed43d885910a9219dc33a8539049a04d4184441f94121ecc33687ab0202184421688e300d61e9c05181590806045409c8a150bd20aa43ca82e3058603bc0d081bd005a1e1414889d7042e1a5434f81d903ea1ed43d887af0317164c27241158146256a080c8e300d61e9c08085df0c3a1e5417186b3142a1d2a080c66d0f56062c3a580a302b2100c50a82c301d2045424482ab055a0704515841f0201062e03587a711c6062c3ca86e310ef1ebc0fa82e90a46011420a8863043e0a744178a3c8dc701ac3d388e305d2062c3ca81391412))) (q (q (ReplayFast.packedGroup 6 0x29043ab8ad280a30f1c1e8806700a2047a1d6c44b09420eb403341158896104444a402780fa009c30b81150ed6185c30d87cd080a17c430188450e6302744ad402780fa1cc430b861b0f9a1f8c25887a50c2a184c1e184050c1a0ad4159800d06aa2604013473180fa007c30a87310eda1a6c30c861b0c3a22143d187e10f960c4c23a88a511c6136432385af06fe208c2028916910b037c071861b0f8a06dc28a86410d36177446c476d803e01f439886170fd21f7430d81b70f9a113430883c3080a2d7a398c0df0eda1cc2438c69b0c36186430a89890f8e0c4c43888e30b5a0dfa423c60f08a22d223b6c61b0eda17c430186410c8e19243e5837f0f9e101422583d88edb1a6c30e861b0eda1e8c50e87ca8edb038c34d861513122d6c2d083130ade238c1bf47318c36185c30a87a50fc61f343f484b11206183c27fc44d078610143068b5714e50b4627f87e080fb18643b6807d16ea1f5a03ec76d0e6201f444286030be2246c42382d09237186c2ef8b78908f186c28b884717021f12442c76d0e6201f43208a2c8edb18643d7873100fa190450887b289ff1f44551876480fb13fc30c85df110a13fc398861d00fa1e5400f85df0eda246a168c01f0bbe0b4448dc99b057921f630d89890eda1f2203ec07d09fe145c42387ac8f9f0d4c1bf44ff80fa184c30d861909fe2e0c3e344ff942201f6398807d09fe28b23b6c6990b4e21c23b0c5df057913fe00f85df0c22223427f876112361f3a27fc01f0c22223430c84ff0fae277c3b244ff803e1844446861516c20f0c203835d05a221ec4198255017611e400f8611111a2d841e184030d2a187427f815916661db43b1845710f92d8630d875f0f8a277e05182ba80fb1cc400f85df00fa277c50a876893bf187430d8619003e18545b0840313bd2d8634a8b5b0fa21f0c3cd831310e21a242d6847906fd2d6e30984571693160443f4b3386fe1d6455cc5ad10e1277e30d861913be2ae257ac34d0962146c4fd88ab0f92283c1e1844716b92ae63e887c307862d742238b7a93bf186c30c861513be1f1c3b283c3080e2d740518159085a254a4efc34d0bbe12c4473851b034222ac160856f0b020274475c8e906fd01f6309861b0c32037c44687e100fa1f2a446c69511191cc630b85df0faa1cc448188eb0c2e1fa4551876b0c361f343f180df00f923ae40e87dc8e63185c47587e70faa1df43f48aa30ed6186c3e683c301be1f8c3d286151692101c1ae807d0a3e28d44ef87dd09fa112415d8731013a2dfa475c6170faa1df43f48aa30ed6186c3e680df0fc6145c423807d0fb9211e2ee8b608efb185c30d87cd0fc61e9430a861107862d24203835d0c1a28d44ef82b3088e009c006477b896a1832218c3530b0a134a168c69906ba169c28f8af4803f0b44423861b003e1dd423a861d0ede18643bd840511d61df434b85a715721364323864906360dfc1db843091d7007c16888470c361dd420280df01c61dfc1e185db11da2c843bc401f85a2211c00f861b0f6e11d430c87bb0c2a10141ae88328863112c24c40e38d2623aa00fc2d1108e037c071801f08612c863098a94803f186c30c85db0c2a2c8434b83b1003e11d420588d10931007e30a86190c362c8434b85df003e2de2590c7c902261f7a218c0e305a2211c06f8b210c36186430a84310fc21f2c089c411022510c621888eb8c222cca218c61b0c3226243e387c90822113425e83b108620c644bf88eb09312cce320847507861014226883f10b2009c333849b0122046c05c401f8f92104400f4b218d261a5c3f240e38c3a18642ef82790a2e280419382bf14420af409480e3034a082c12781ea803f184c1a683b10a4a0dd41b5801f06be0f0c23a8b6307be216400e80910171007e473897f003e2c822e7c5a70a3e173a168c2d10ee12c8e15f80a5013e20265488ac915c10b462ef8b5b05a220743dc42d196b60b442ef8809103a1f3a516c5df103a1f6a4a2c0bb01d920262ed8619128a202442349458fc22c8c54887d69013059430d85db101217cc5168b3306ba2d9c28f8944945b2d943e5851f1459202630d85db10122ccc5c1c3c31703101c54a4b3396661f12404c1650c361f6c5b287cb036e0aec56083c3080e028c5a5880896ff0d3c1ed4b5b85a21eac5ad87a680fb0f0c309834d0a36101c1ae837106d62c5403e4b5b82ca184c30d8619069a2d6c3f087c70786101c5becb5d130326041ef4b5b8976146c25888ab14220c9c13c826f16a928462ed851b0962200c455488596460af23bbc2f313ed0fde3de856b14210b46423861505a21dcc3bb86190c36221420181650ef61dd41e1840707ee0fcc05d847916f61de427f85030a22270c3be837f0d22169c4eec57b0752173a168c61116b60f0c203861905a21eec3e8840313ba1f5c5918b5f0576116c051876493bb059420383c30c2218541a68b5d14f20f7a168c61d108e2d6c20383c30c22177c30a835d10f620cc05d847916f627741688b7d0f9e06dc5af845b12321d82168c6110c8218543dc8797036e2d7c22b837f0b5a12dc28082d10c192df6201816509fd2776281851504aa1e7425e85a705a613ea27fc3c30c221774074809d014622741ef876309fe27725bdc35d07862d7428d845713860dfa5adc5df0c32186c3e387b70f8605945ad8b79903a) (ReplayFast.packedGroup 6 0xb5c16c847715b9036e202817f089e26da01ec1f506260b8c4cf8688804f009c30c861d0f3e00843f1810308ea007c30a840507860fd406c803d0d2e14a41d8828d093211044b6403d804e00843f181030c32037c07187e1007a1f5c5a987de807b009c30c861d0f3e00843f1810308ea007c06f8615080a0f0c30983f501ae0d345b1852716ba0f7c225844101720dfc25988e4804f009c3d280210c2a044c4c44027823e184c2f980db004e007c0fa8615007a186c00f85db0c2a1f2c3e281490b4e23b43e441498a0222dc27c411f81b6009c00f81f50042047c20283c3152a00842ef82bf0786101404e80a3108a1da208fc61b0f96186c50887c5023e169c5a987c8823f148c30d8a110f8a185427c860116a61f2434b83b102922004451806681b7185c30d87cd003e07d40108615080a148c1ae867d09fa237c25b84b906fe112c56b4027804e036c17c861b00421a4c320864b003e037c2ef80e3089a18443db811f0cce1f2415f80a30ebe1fac179878881b7186c01086930c82185425e88a50d0e238c3e4858d0b5a0dfc42387c50a2216842a38587147a16fa013c6170c361f340108731107d0086013801f0bb6177c06d80210c3218743cf831305c607bc3eb82110fc20b4447687df0d320a7c19c82ed033d084630c85df0c82184410841ef8042186406d8103004e0eb40f787e0875b184c2ef864104232234108421f8ade135a081c6190c361f1a010c027003e1854081861d004200f43cd40218c3a040c06d8027003e037c2ed8615043e2a8c0108759075a1e7447687a10a42169c1e843ad8a3a12c41a9c6130527176c2ef82bd16d21942010c01f0bb6177c30a81f506260b8c16b82d901b21a2c15f82bd0ca602740d0842d042e1b9401086fe843f187406d80270bbe087c3d186410c22223412eca150eb1087e30a801f004e00f4081410583ea087c37f410381b6009c00f80df0bb6185430d898903ea0c4c17182d905ae17dc302860b056a064443e80dd0f8a051c344869511da1f2a06dc027003e185430c861b0c3a036c3dd87b7007a1e5a06dc1030c96186408287d105a2097430d86190f8e18743cf801f03de1f5c4ad809d014a027c06d425d8c3618643e385db11da1f5c0f7c6130786101c1a68b7c820b040c30e8027003e176c30a825d075a0d4c3cd8aa30eb2256c04e80a5013e20243ce86130b4e14841e184b112ae207c149896309f207bc006849115b62c3c1ee87cf07e2192408244918ad208a448043d18786101c560835d136a1b1c56d8896875b040c30e85db06a61e844768a110f390d4e12e8027003e0a8630a803d83ea0f0c2038a3506ba148c1f984fd138611e425c800d007a0dfa12ec1030c36009c00f85db0c2a26243e181f515461d7c50887c511da1f244ad85210b4e027455f84fb09f217cc3038adb04570f741b183e08207040c30d87b70f7e177c15f809d0146226c3ae41918a3a12c447286ff0c19040e30c80270c2e177c08181910fc21844348822b14aa21fc3eb857d033d08ae30c85df08b6084650a8764833f20943c64191804e18740c8879b0f462cd425e4191803e009c08f83c30a42169c30a81f5157e13e427d85f30c0206443e9816512b602740518115064a0f7417c83f10d1d06463488b770d0a0a8423c8b0b06fd047e30d89890f96190434884bd02920c6414688c082071864081811f0fc218642ef8407057e0274051889d0ec9047e30e8027003e037c30a811f0f4618441e1840706ba148c36383dd1386203a08fc027003e07d41e18615080e0d74291887b09fa270c25c8ad712b6028c08ac80f1695040e30d80270f861f2c3e486410c22059430d86190f8e007c2ee852312b60274051875f08b6040c3e28511124a1e24179866b0a8e161c2b984c706fe0d0c474410389620d3445588e9141d036e20383c302ca07f42ed8615141a0c94328865315c204e417c824907121584216842f0d6a1c4c1ee83db03221bd42fb834f001a0a0406b809b00d20b840818888804f185c3d28027003e1f8c30d807d90ae1f32013c6170faa01f430b80270fba176c2ef8b2280fb185c3f489030ef901461e5860c804f185c3f184b10c2a007c3d281f50a3a1f040b288e50dfe009c5b782e0804f185c30d87cd078618543f184b10c261e9400f81f50a3a239437f860d12061fa427c854301ae2c44006866d033e0974115401f8ee2007c30a807d004e014434d80db0c32187408a831313121e7c23a844115a6191c2d68684822b1a6c30a88e3022a22943238ad281b7007c03e80510d36036c1898315131211d441184050935036e00f807d00a2009c34d861511c60454452864701b60dfa08ac61b0c321a6c30a88e313121f1c3e2809906fe0aec051875f02fe045206dc4750d36101406d40998c8e2ae2028c02700fa185c2ef87dd036e014422789190ed5014630b861b0f9a101428a81b70bbe0b042ee8210804f009c02886490c8e01f41bf844b004e014432486470c0617c42ef87cf1239014600f807d004e037c30a80510132112c4384051803e01f401380df0c2a0144189898901330f0c04c40518c36186434d8615114a238c34486870f8e21c423b85af06a6184c08f849112b6027405183e100a21d7a08fc8230759036e1d384988133101423a88590d3622941898317062a036c4118099136e)) (q (ReplayFast.packedGroup 6 0x6bc48f807d0a8705344c845018b2618cc27184e90bc207644d7867505f211744b482e088d31cd42cf431d838a229c10b419f88d227c209dc13b033e0c7227fc1f1042d00ae1a8802b15a20a3411044fd8d621b9c0f344ed860201dc53888af109112f645882be894f00fc0ba80f48923222416b447b80da083215dc23d0542289415d41ef85e607bc42144238586083415582ad15d5060e0c18666883b09cc193440d8b062862202c7b30f0a0fc643c87ac87a300143d643558c220bcc5b942db88c607d431888990cea0be42c682d90c120522046c08d0db61b7438886d1160a18dc31f843e834b17ac1df82bf057a06d40d286d685770aec193832504ee27a215dc14f02b61ada150caf7043908f61568ace81930c0c527408d9376032404682be843b107415e41f78cce07be33581838afa1aaa081c631109d0146582870b0ce9009e25c81ee80430b9c0698409008a214c07d80b50dfe222c006401f8c321ebc30e80510c2a009c4c4801f0e9200843b7840f06ba0114291892f13860dcc1c6837f08f22372071c0d3081e03f201bc78500ce00dc006409981a61024537800c80f7182407186fe80a302641aa801f004e00843a2861b05421d32010c0210c3a177c028807b0f460f444c48409047901ee0288103004e185418982e50132034c16d82bb00f5039e3c882ed0ed1026630d87a880f7034c20488410dfd008630e85df0306008403d83d1004e1904081869503fa18742ef82bd094e0bbc42a407b804e040c34a864101ce177c30a831301a60b9414e807b100d0086081801f0bbe008417788270e8d00860c1802702061a54320861d003e18543a48313013200841bf86111625060e01381030d2a190430d801f0bbe26243a682e5117e0bbc41387888207060c081840900a1060e081861b003e10543a64103804e187430d80510206060c3db83f10f2d060e08180510c3a177c0c1821d07a2009c0fb83f188ea034c1e18858843b1874028818303ee08743d1823d87862c8210ec615004e08f40fbc61b0f96186c2ef8a1116f1060e0818051004e1854320869303ee11d434285ad0b5e060c206844308a20dfa0fbc103004e1a4c320861b0bba16842a381f712921f120fbc103004e190434985a10c36211c0fb85830ade0dfc3e48a3d120a2902081c21d0206014430e85df06aa0f4640e879c86ab0d744ce421d9236040e02880270c3a186c30a81030f6e08f43cb41038206014430e8615004e08f430983c3043a2a543d1421d8c3a1854013823d0f36227c3ac83530f42169c10e435384f2244211ec3c306a6184c25880d307ea1bfc30686470cfe1a0411e8a7710990d4e30983548207186c0818af506a5040e30d805102060d4e50887ca820709e430d87c30c360d3410889110ebd014600f874a804f186c30b801f0c2a1e943aa87cd01a6009c0a682bb0f8201443c082e703ea0a4c08186b305ba01fc3f382b3001a00e4492821703961e4a028c6170f4a007c3aa861b0f9a034c013805105770b9414e81f910c9014630b87c1004e053402882bb14061f9a028c617004e053402887e70c2e280c3e040278c2e007c3aa861b0f9a10243d28617003e1d5430d87cd004e034c172873101f1009e30b861b0f9a007c3aa87a50c2a009c3f3810306a61e02081c0d305ce07d4290810307e10d4e30b835307a10aee30b801f0eaa186c3e687a501a61854202878105ce07d429082ba880b185c1e8cb750fb90d4e30b80270fce007c3aa861b0f9a1e9406986150a320d4c028878086a70b9c0fa82bb82060f42028c6170a3212c430d87cd0f4a177c30a83530aea183c028890f03920aea1a9c61706a61fa2028c4b10aea27ec3078903121e00a400686ff00a1009e30b861b0f9a007c3aa8409004d0fc6359878305b9009e01382f90c2e007c3aa861b0f9a1e94069861507e21e0417381f510820f421f8c61716350f4637f82dc804f185c00f87550c361f343d280d305261e0420480268577209c3c9429385ce07d416b40278c2e1f0413c80270fba185c00f87550c361f343d280d30576027407b802d127d009e3d28617003e1d5430d87cd0c2a009c3ea8761034206bc3c984b101a60f0c4ce861307ea11c414984ed05c21bfc1aac355118d0a4e309843109a215c41bf40278962009c30b87c107a21fa425886170c361f3400f87550df6146c2fa829287a309e430b85df12062444413876b131a1e4a013c6170b66186c3e687a50c2a1aac01386a680431924010423d8c260f7c1ee84230f9d01ee19f868900f611ec03340498aba012411e43ad85461762168c35503a21cb214ec181105d09762908ab4843b12c428c89b48423116c55441f792ae15d44fd83610b9d07be0fb84fc809b07b4443402b839e0134015419f80c60632020c0410225047e0208066822705d407f410380720b9c0fa82d705ba041410e807f01e9038e28e88e481b700e442080fb00fe009410b407d864624ec102403d8a5a28a2013c60f089a13fc53986430c8a1f3a010c4790d11007e30a801f0042009c30c861d00fa1a6c01e81030f3e11d418982e30d1213643028647022500f630e8615003e009c03e80210d36037c0718475007a177c06d825c81c71a6c30a80e3131101f630d8027003e185c3d2807d0fc5044e56289a30b62208c14e89bc81c707d418982e3007a) (q (ReplayFast.packedGroup 6 0xa342fe41978446065a20ec9e907ea10722fec043010517de01689448beb06ec16145f383521ad22f8c5290bad11b638e846d00a1177e1a3837e8bbb2d3455d848a807b22d44ac8389083200f22edc52d0956138a2dcca9315ee027c4d9450583b214122d8c0b702491666057800c8b2f09b41fa4569869a149c10fc875043e135205ac0b516fd14e6014800c87ff15ec580412f939a19aa096c12f025a22c416640c187fe03020c8c6130321060e312818280fb072403e44cd8c1e1332284c5910b2d03060608aac80f3187c03c41918c62064204cc3c30131060e2848182804318cc0104501803e24da276c41514d1069602181a4879f184c1e7434b8a320d2a266c2ef0a71132e00f88d681af18cc06b42118c1e0842013c631004d12f625d8b5483f709640fd44a7855a0afa235c517041510362df85c307060e8213ec27d080b056c19342af855e0b3207bc0bb01ed0fd60a88a1a879700fc07f43678c62244a06bc3cb01ae0fd21b2c24f09c90c76362871885b701b407642d58e020d12150c4b309a10a4e2c3866a84c301bc0098a8e84bf18fc2308678805700ac3da421d802e235c043821c843f02d442e421d86460c9410e886c805700ac3d5421d848e01cc59e42118966087a06dc611078a29b2015c7a70056037c17f82a9057e2aac52388171256021c06d41d782be044c19241cb8a0e24820d4c73903520af20c6c9cb0b3a1c2c39e839d0d7901e62c98078830707844dc4175841605264ff8032805700ac3ca414580e616c209dc5ed0ce21392089c2ff0f29036e00b81930dad02c628a80ab836e11ac15e82c30996132415582ad00320e1a015c02b0f6901f6307840c80f313942f089f0809b07b418e402b80561eaa020cb3b07d900ae3d3807d082a00ac06d80b10c620b9c03c80bb00820ff43d4404182761ea2015c04100fa1054026802b01560ff42cc40ab808a1664231856906020c0c17380ab017603441f685eb0bc60afc51b809d01fe05340c6832709162d3403485b9122902ae17380fb016a02b42b482f910d20032015c041009a01f420a802b008a17f42f780b306be0b9c05580fb11060b540f78b15001a0c74202402b808201f420a804500f2034406780b305ce03fc0ba806703e200ac202831d050a085c0e5800c80f302cc17380fb01f2129c01c86ff04bd013603e82e7082a18cc069807910e60114026404180821e9a026c85314b101060268113008104ee23183ed0bc60b6a089c41500fa036c058c7a907fa118c20a807d05ce036c0fa82db0bca178c15f83ed013a02ec05880f8809b105403e804101b60134173863101b607d42f985f70292051453d82d8809b07d431882e70166116c02688970c1605240a282d904c2019c01f811281b707d431882e701a61acc149887301b60032020c6110422075c02086330bfa01f420a813b07fa118c1af81830eca057c2458b4d01920c9c192807706020d9c4f486cb14e208743778a370b222b1a0c1c46307fa0b9c2768045054202ec06780d107da178c4f887670a520a3401d818285430114173885314de03ec006809d10d20be425e413b8276010212dc04503dd08460eb80410c660d7c03e8415008a0a840f7c34d0a4e0dc20ebc0410bfa1054026413b8c661ea2026c0b31265010602680410276075a0d2c5290349075e2ed80050ec9060e0cc800c827707bc03e40b182760b5a020c07d008a013425d82e7082a02ac059845b0422060c020888301fe0f744e08897069e0d1c033860b078a00340f8896f06fe2be403f825b04c206840eb85450a06151c2668210809b01f420a80b103de0d7c02682a18fae1d8c27687c4809b01141738527009a0dcc1b88351001a1bfc06780fd0102097a0f7c04505ce034c43980d30786214c04c40b180fa10543d6802b85ce01140558527009a00340f780b106be220c01540ab819e02ac07d41ef80f202c4055800c834b0ed41b9407d8f5601f43d341838c2202cc179845b0a0227040c140f182620fb2046c06d041501f603e82a1016602d405686ff001a023440b875a811b0be407887ae80fb1dc403e815f064e03245128277047a1ada03ec2c501be1d6c1b2807d0f6603244ac8435130e1ea41fe81a5153602341f6407d86ca10540f7861108b6209c1ee89870f520a9c2fe83fd00f90d96150841513061eba03ec07d104e02ec53342a186ca1eaa11ec23d05410d9e5a687f3109101e61b385f700f116861a6852506d516663e586d30ebd01e631980d301f603e403c825e86cb0d943d3454388c60fb2280c61108b60bcc4e0866a86cf034c1b344238a4a2b921b2c3650ee2027405985a10eb50d9621186a90ee2105428080d306c914063d985990f510d962878633107a0d9c1ab86130a021ecc4ac842d07b61eb43d8836506c2241a211c4150a86034c3b8850f0bb6037c087842303dd150e3b884150a1e150c30881ef06ce176e3ad84ed0f510d9e319883d07860fd41ee83df08420d9c23f813d01ed07be308845b0f0a27040f745cf88722552276c15f08c60ff419380c9064a122c5a687f309d9166631b846307fa256421a842f0b362b7c06485991092059c19385b180ee122a2d7c61315d116860af832505860afc156891104ee2bdc4f4442384de06bc21188268ad32534192815f0ed1150e13781af123e150c106407d84de) (ReplayFast.packedGroup 6 0x1eaa227c44f0f5505e60bc87aa82fb05f43d5445588aa1eaa26dc6a30f55104e20987aa889b11343d5446f8d3a1eaa20ec6930f55104634d87aa82ff05fc3d543798d421eaa1a3c4110f55090e2d188e080571a4434e802a83ef15bc45541a98c1e16041a4411182220afa0cdc29f10f1063e2018165064e20640c786550ca6123439f884f0c760e0c2dd86a70ac9063e0b28403003e1f0c05284a7064e20641248435085e018c35986b906f2202c49686a715261cac379873b03260a042cf805b00de051427580ed07d211ba031c403168610bc21a8165064e20643e186b3150a029436187d6805700ac3d34013894e100c00f88530146056415f80ef058620442f282ab0026018c45c8463113201b4064cb050df1018e2fe89f880571eac36784030056018c3b580a30f85018e3d586cf080600ac130875a8057136c3d987b50f561b3c0b280c908b6184400f802b0f0a0bcc4e381f70d56190c322865706fe015403185cd068e0e5a031c05505e6116c47e82431036066c0318065031e16c42cc81248193032440c8327049210740b28403064e09cc3e180a503522a3a367c01f00561d2a297c4b30ec1136e00f802b0e961eac20187a702ca007c2538327103209243e180a5110e1ed431b895905fe0c0c26d88b50f0610bc21a867d0aca0514037852f08c603b445c80cd05561b6c36785ec910f1eac3d387b502ca0c9c40c895906062abc45a47d18fa215921efc36906c20f7a442c34d082a21722f7c5ef154d144e2a98513165903ce14e81f101e621aa093c2a9003e24ac15f81270599220e14a88818a52275a370c5110aa61c6432881c1035a178426384a7109e0e1437047218a4a21d216ac5110ca2178426384c908761c8400d82d4879706041e5487d83ea0b8c14f895112ce1da243dc2530b3d15a61748177067d096e1a686130ad2096c0e381cf06be00341e180ad07bd21e6174894689ab184c1a684d5079e0f82439c5a70d09201e203880690e3190c25b85a30a8917fe20a85fe90db1a7c4a14869897218c4159860c8ff30274474406b8aae01aa082c1f50c6204143fc82dd005a2792432c967067d2166307856f10fd0cbe1388b2e843b0ba4197868b01a20b5a093c1270439215e10c81f300cd21560f082a9003e0b3c4c5813111e62cac124806f166d185604e86148257119c095848887e7101c1f948538146285a427c139094e271445686530caa0af4400863b0f5f06b457f46fb84e216fa33fc529076a19fa26dc6370df5095e26d82568eab1d543d747698ed21eba423c4db13c5211657187ae86cf0d9c3d7410382061eba03dc07b0f5d041608287ae84bb09743d7419183221eba013c0270f5d0d2e1a587ae90872b043d7483f957e1eba41ec90f0f5d20de44087ae905f28d43d7434986921eba411ca230f5d1cce39987ae903f25fc3d7480991ce1eba403c87b0f5d07e60fc87ae83e707cc3d744f589ea1eba1aec35d0f5d16a62d487ae8b5b16b43d745a38b461eba277c4ef0f5d12e625c87ae83eb07d43d746298c521eba317c62f0f5d148629087ae8a3b14743d745238a461eba318c6310f5d146e28d87ae8a3f147c3d744fb89f61eba27cc4f90f5d13de27b87ae8b4f169c3d744f389e61eba278c4f10f5d12de25b87ae896312c43d7435f89b60d7a3fcc7f90f5d146628c87ae824f049c19242db82c60b6a400c0a514911fce04383ec8287024c0a140e38866152c0714789835e2a5a071c43b0f11034e02280d301c621ac14e454387fa150a3f1c1d109ad1f861778ae68f8f0bcc3e347df8d821f5e01a86c68fab180c449834707c11f4e21c865484b7105412d47d18d1e1c323e6c1e910dd1f2620a8a428df71a9c37d45f5814a17d210fc34d082a087a39ec2ef0e791f1e30888368f870afc15582c302ca03a40778325064e04c4037801316d91eee29288aa8f4b18ec217864e8f43151c466479f8bf62c0a3cec34106760c44345479b8a0621d23c6c5150f1916c602985b08703156c2a586510caa171431d848507011e4658c8a188f1b15840d988f48f1308f4386426182ae028c48582bf064e0c0c18082ab0586098407747838c6e2b843478a908f032284077477d8d1e2a4a2cbc9e9064a165c191403182c600c4246807704191db60d7876c894f027c253476d8ab6269a23cc41b0bd90f2600f83c907e6237c23c802a8287109c0a147698a4204141b3476784d609ec368476585de1992065c2cf059604c406544058a9610cc21d8849150a10123b1c5ef126917fe2b4852711ca17fa3b0c34d1512135a020c62100811d7e2ca81df09d11d760518ad48eb318e42a7864e8b6f0ed42eb403d8c6e185c4a68677064622d42db803c8eab12c4473874111ca071c59c474788c60fba2edc6510ca60e242ed85648e7b1a7c45947358aa2195421a870c8e63144458b47198aa6144447a470b87da0fac06389da8df7154455046f582ca100c2448135091a195432983830c722122372c8510f5904ce09984ca8d8f04a45b840e1864a038426546a78d4e06ec54942a18ae20a82362c2b51355162e1ca858a8d671c3431d8aa08d4f1ce43534381870210f2353c2bf013e17ca347c1c115911a0650789cf0ad61f6233fc04306dd19f635b85b90ffd19e628584e48c4b218415f4615854e0afa305c1b3040d17f60948a068447))))) (q (q (q (ReplayFast.packedGroup 6 0x5a4244413b82761d2a0bac52d0ca104ee30e83fd08c605d456f813b031905d630e83fd001e0634231875301860fb42f18a370277118c06182db07de118c1638305060e276c26f84dd09c204ea0aec28b0539023621687a0801f003c3b8818d05fe1e9c0c682f90ad2179c046874b0f6214844bc8194811b0ff430e808d0bce15a40c68305060e0bfc17c846302ea21cc088839f085a122c2e2815d0f4e076c0d1874a83b7003c3b841a38a8e1d6c1788b3f0f0a155c3d6860113e9023600785e70ad2063417f82f90a0602340d087710e961e9c0ca87b10a22087c3d6419585d21a7c14f882d11e2215a088c879091102360c6861d07fa118c16382bc801f179c2b4864b031a0c1418382ff08c60ff430e82c7001e145c0468a0b0d96017c4ed86230e221c5439d845f0bc628dc2ce83770bd60e8c243811109150236007861d07fa15a40c682ff08c621cc036808d146e178c31f863d07da0fac164835b040a1c0c0d1871c811b18741fe846300da21cc00785150a06063416385690b1a19c40ed8205032a0ef4046419587d617b41ad81950a6612bc381408d88c60ff403688730c3a06342b485030b1a076c10282ff011a068e1ce81a3090d023623183fd00da21cc30e818d0ad2140c2c681db040a0bfc04680750912068e21681a283b707641648a6509f5068e0d081af0a2e1454281878f034612c430784d08347145412a87b913aa1e2a046c3bf08c60ff403688730ad2192c0c681a30e461c141ad85fd05922bdc102400f8c3a0ff42f385690c960634182830705fe118c0078175011a09ec1cf82c90b86121c2e283ed0a5a0e241de86b90e4a068a0bac46313b6188c22f8a630b2229fc4e58b4d090e10dc0b4400f87fa118c2b4818d060a0c1c0ba847b001e017c39d81b1146e178c31141b18a5a16720bac3fd08c618742f38569031a05d404682c903b60fb41f783bf03621c0c1ad41b1836a1ac20d1c4870916057421f4175860e0c1436586ef0d7e282c17f846313b6188c2fe83bf059205d410182830362068c358400f87fa118c0c685e70ad20c1418382ff08f61b2c02f86bf0dde1cec4458209040e0a0c31180330bc6003c51b859d0a6e08ea445c18d060a0c1c1fe84630c3a11ec2b482c913b60fba23dc46307fa21cc23d45eb82d210fc24445e788c6030c30e83fd07de06342b48305060e0b6c4ed4569831a118c1fe861d0ad2030c16383ed07de0b3c2f184e1146d15a60c6846307fa18742b481e10a1e137c09d82c78bd60b1c1f6413b82760b3a26fc4630bce137c1f5413b966204ea26fc5e109be28da2b4c18d05fe0be423183fd0ad2010428582c900f115a623183fd0ee21d2c3d387b105d20a7c34f8569067e1d6c0a6800509121eb421687069113011420a80fe910f1a7c383418d88c60ff430e88990cf622c42f182cb07d60944270862308c618741fe88990cf622c416582510bc60fac27081d90b1a0d5c27d8503031921e603a8486831b016c23183fd113219ec43985e30c7e18f41f5818d06b6121c38187050e3a1cdc1c485c50b390236231808d10e7118c0a2485385fe049a427c27714711d56171829f0eaa136c19c475589b61d5241fc1b5014a20320dcc1b913a11f5e015859e8f9f149c43a47ab8a520ec41ba479d8a4207d441f44698e3a11a200dc01b00320b0a3c1c611089a198a134ca5115361adc13482fb06451dae34783f516821ada18dc687076e0c6a3afc5a5144e11dc144438187020c8a228c4510cc51d564b381870b991d1e1bd837d0b111cae30b894c85130a242ea470f82e6061c033470b8aa6193c2f08b588e0f180450940e185fe0382380c70f087d0e36294838c8de7007c34784c1055a17b404582be8acb0e2429685648d530f14220874088e30d3451588cb0d510fce1e1862f06ba0fcc28f84708d9f1c1c39546ad8c5221ca312c09d0c49126631783c309311aae21a8345868a1c0438643af875e00d2202c4eb04ca0a241918477145d0e0619381290ab616fc1c0825308091aa6225844106fd1a961a187f88d47001c00581d2854b019415240b9821e02e2350c2f9135d18063228a0f0c8619143e7860f0c06203c1f0809d0c02183c3b0469d87660db2214c42902191a6e1d98187093d11c61d8834708e20d7442185df06d51a5e0c280f8884b108421283d88bb3146c25888aa89330d741f940818936020424c438d876217621b8c37306e20e341bf4693889a199a313c413030a128216ac55305a9041629081048c47189c385412d8c4604b2079c2e901e5096e20a825a8caf14743aa46218a1a1d7a2fec6210e8d088e0308222833714a40cd43cb85d20f2a069c2e501a51736171879c8b770d1c46240b5882a02d2015c69f0055120e24186a48b63120c354459f89061aaa2ccc4830d590ee624183b888ff120c23f447d890611f2240c4830901127e24f87aa893b12743d5449b89361eaa24cc4990f55128625087aa830f061c3d5416d82da1eaa0b8c1710f5505ce0b987aa88e311c43d54445888a1eaa221c4430f55110622087aa830b06143d5440b88161eaa24bc4970f55125624a87aa876f0edc3d5449389261eaa1d9c3b30f550ec61d887aa891f123c3d5447788ee1eaa239c4730f5511d623a87aa87570eac3d5444b88961eaa229c4530f55114622887aa874f0e9c3d544eb8d2e) (ReplayFast.packedGroup 6 0x31c0f0850f105604c4104852d01be01b413d826b0d961afc1018033002e203213dc2090b7e170c2ac83a1063a04da104c27b1689021e296850f03c2037c1c180c70c3a20ac09882df0bd2082c3b386dd010e143c0f083830416031613580c7105604c413d86b70412031457b438386be0e0a0dac0df03c2187416f84ad05520af440881b50a450e0e1c1806d0a5a104c1d885a10a650e0e0c187d900da0d341c383828947184c30384ed11090e0e16f868d1256128c3c281a116321cb2134c1b7002e2152096c7910f0901b60f0850f105601b41fe82df0bd2187429680df09d20d6438486df010d031e28787f680e328ac3e5406d83c2143c30e882b05be13a43fb8131095a031c17d8071018a0fa4036827904ee0c8436585dc80db27fc10586b500da1ada038c50f0fee031c16f84ad0bd20784415861d09d214b406f82fb05fe04c40f0850f0c3a04b403886d10dba021a096c61d025a27fc13482bf05621ad2038c84f00e2032c367835881972dac24540878196021c40840c78a660b7c25584ad0bc217a425181e10a1e1fdc0c1861d0a5a037c40882bd0562005c57b86b11542187440882b10db6032c00782bd0342209c3c280c7097a0e0c3dd87e5099a1ef21c1c7e90f821cf43f340c78c3a0e0c12480c68a1b151c2c1850d0b7d0e0e10585bf0b8601c41c181370ace1c6c360453383061eb2296c74b0a5a078428780c3105514b63a581e10a1e187459282df09d212b41ac8703107e1ac2291c2b11499143613887848a0b2ce415a860c80f7259c19c407580ea01ea280c275124a1fac0a682f9093a13641cc85c082bb18440ae43b98a0e0ee214dc29b0f0913fe27584750d59139e31b859b060200f2271c3470e8113864fb878483130f1c59c866d031113762bc8784839718640e544d58a1a164c1cf839b07da135403c867b0cea077c2f085e30c7a29c4271871d01e2292a26ac50d0b260e7c1cd846308ce1b5425589d3148a1882268c3b10c4d07260e48784895f16bc5a883c5092f0e541bf4487897200320e6c1cd0f0911ee2ad85be88cb272c2de407b80f60d9a078c46501e1077658281110d99062e25681dd031511ae4cc878488ab1f8c3c2429985321e1218dc5a50636115222fc45710d911562b6875e85df0bbc3c2443f8f0a184433387e1101d10de17787b28843224c3c143ef881620ca0cbc1970e390fae1f5848c87db118453543eb8832122a1e5c15502ce1b321b2c25306c90f0612781e6877f180422a877683771cd432885f30bca06ec15e43bd8c221f520e3c1c7031104ee09d874c877306f400d43b3801e1e52183c6330565060630e8180817f054c18380be874718dc45a854f0abe0af44ac86f3098211e4386439d8aa6144454c438f8786102c1ee4387868e1aa213fc50b0b1d065e29a8a3082930aa4280886f02621b3435b86ed0d621a3c0cb4137829211aa096c321024d02fe05f812d08ce04da125c5bd049609fa1adc7590c9e157c389432b8bda106c3294305883a2d6a17ac02b0e0d0b2631c863b0e19005e008801704110ac61588b2883ff16fc16485bc818f1b6c13d81ff0d9a032c06382ce85bf1874287883480eb07d4291807485b7145400d42d389b60e32164c07704fd0ace159877a858f0de40d1428b86ce141416c4285885a087a111c60f083a115443f421d8a22129c4d681610ed607040d681510d621f7c192421789d6207a109c25304960c8a107c4a50a0e100400f8851038206b425386b10e061b9c0f6c359038b138c273825103cd067e25384fd05562aca00dc2bd159626b415582ad00360e1a0c4c4b50f9d0606286899482bb111c46940fd88261a5a07cc08f01860f0207ac4db0e1e0cfa079c3b50445034e19f833902fe0bda03ac2e30622259c345894e804300843d4403f850a13fa01dc5930fd609d418083030b860c9c2df838300ea1534538819e80530114014887700420d7c0798863053a0b9c20a803b148600343458198805321dc01f82e70a06084c06985290a4e0d7c014841514ea03d41b6839901f203f40ae800d007e068443b81c503020be40f687ad0f62155c3c986190b2606220f6c8bb0fba22a43ec418183020b9c478833711fe120c32d876282bb259c1dc800d071e1d8c47f40f990ee034c1af841506da0b9c53a81850766259c0f684970ec603e207ec2e7062618b407cc8ff001903d6293834310ee00fc0d086e480530d7c0148025082a02d407a83cb06da0e3c1dc40f5830a104c07f40f3819e02b4173886b053a03d201fc0f301f20b9c0ae8217067e259c169803f01f9057607c80f30b9a0b9c345832b01a20b5c10787c881e7057407941ed85ce0cfc521868a81f3105410e81f101f20a740f682e705162104426428b882a08740f880f903da033c52c40f9853a0b9c1e588db01f10876173821d05bd0a0e210847c81fb105407e4267800a1d6a0c4c677031223da10bc2e7042e03cc01f886484ab2a6c48f8827139206bc4f5820d040e055415582ad0022093c409423b8ff20b0a10fc52709a90816225874083b708c417a41a38c221a4a0cac27304ce1ada0c6c347076212820b4c6110ccd022e209844d1061003e30e83fd08c6063417f8307060a0aa409d80df001e2b7c3698169086a10bc15e82bf116a005c29687130db202a404587f2801f003c3d941698222)) (q (ReplayFast.packedGroup 6 0x100c3e1420f8c22115c14940a7883a1ed2050c0a70142202a025c6cd0dda14c4107804b06ee0892107c239046e15740254195857a0aac39c86b10d920654193832302ce0f2c126838a838712b433c41b18596091c1e541398c6e185c274865281cb20ec3ad40e189ce28842dc83f513d20c9201dc50b007502a627587b480e7134433e401b803e10c403980e10aa61ec4054854f0abe129c3be82c3057a006c456873705921c34072850702721064193867504ca085c3da40e18862038437087b081c3038403984010ca218d431b87b509fe1ea209cc2130b39038632885e5057e027c3be823e815316cc0db81bd00e6100400f855f0a9e130426284a701521dd41f9877d0fa2083c16482a9065502a600f84c3094e13042a7855f0a8e01cc1d885b3035a07040db81bd080204cc29484690ba613ac2c687b50c6e139c070867712b219d418184fd08321394236407380e60afc1c2855080e704e44e285e5115a23b432887b10a8e157c03982c3014610f420b841903621ed405484eb0c52169c1f485d507561fec1bf823110c106c600f865111da19d427384a70efa1cdc05481b080e7179432888ad055604e44e284a7036e070415c877d0386105c20c80730f6a139c39584ed13d101ce2f286510a8e23b43d882a90272271433784eb00e618a42d3831b07d217541d5837e870b007c09c89c5094e043c15e880108f2178431b863b0f6a1ebc32a843d070a131c1ce85070a6a1ec41f4821688f304e432986510abe130423c843c85e719bc20e82f288eb11d43da43b58c0a24c20eac1d500da29f41044125824a1d6a1d6c3b5075915e622382f48a8b09ac16841fb83f615122bbc68115e61f92237c7cb001e1e8a12cc28f04b2174c1b084fa88ab18dc51b444988921d6a0e9c02503a5110e216844f151a1d6a1a8c35108a9108630987410792181c1e382d100190e3e04e80a30aae0e3a1bdc40108061eb43d48387145610b4226844f08961ecc3ad837f02ae12cc49e87bb11921ec4501877084c716a42e8420b8416098a0c8c46f0aee110c38386450236223c0c8411b868e11bc2bb84430c8a0dec30884210346217c0cb818d0236076a2bbc46f07fe16ec3c145738a0e143c3bc457190c2259415e456d835e20322b4c18512f9159e49587a2881f0f0c20385ae87930d341c3812c842f0ec410b437180d61ec21aec40f008a14a4421862f06ba0f241b84563938a1eca0bcc1790eb504d61b2813503fd00e601c800c8ab310b421c83db016702cc3ad40f981f21d6a077c16314ba03ba270c60109c11476309834d0bfe02b41e38a5283230f443ad41898a3a12c40c888e50311155e227875a8aa3028c3ad453784d2180422d84e0809309c40d7804882ff05fc3ad45358a0e14442d387b0858f0bbc1638379089a224c1168668818f031c2df8247049221ba299c3790f0514b625385f50375148e379801a8a030d1426344ed87ea1e02274c8b50c6e19dc39584190ac90e0628582750701134635386b6899b10743c144bd89ba20f202fc6370c2e139c4ac83031506017c20c873b0b3a19d2238c3c3100d11a6099838c886f151c23985008293136c2684111803e100c095843704be11841f6825303ba044402f86b10df21cec0a481e30b3910de3868739003e100c095871d0e5e0772064c25f08c20322096c1c90259041614f82e3020906ee0dd85510be6032c5504349868e0ec43098525069a16841c3843711960dfc1af8577069110de30984708863129c3be840595c22bf416443c189ba11ac2678aed004a217211fc507094a131c32a8651070a0b22039c1b7035a07042528507003e0ab439c86b10de21cdc37383c106460c9411f8073158d0f0643d83c109c90c6e2d286470d0e08c417c81270f2908c618d878481a708c4069403f807e1e121fec8830f090efe1df878485130a243c2429385261e12168c2d10f090fa62028784854b08c415243a18f8e1e121c1c9ed0f090d5611886a286970d2c3c2425d84ba1e1218ec2310b150136026878485ef2c643c2412f825e1e12150c2a10f090bce1aa878480fb01f43c242ed88621e1216fcaef0f0908be1178784852b1fb43c24287850e1e12148c9d50f09013e027878480b308c402c427b8ae61e12135c5710f09014e029878484d30bcc3c2425185221e120e9c23103a5015e1188056845308c4114424590361e1202ac0550f0909062c28784845b161c3c2420b846208b2104c2450f09079611882f683a315b43c241b58afe1e120cbc57d0f09060e2c18784830307443c24133852a1e1207cc2ed0f09032e2b185f30591031e128825310dd031609a8132818702a40e08507094a04e40618655098e1e9435540c3803e100c0548139038206b415483fd0aa6157c36b83a30d660ac438286f303ca0d6431d8469039502a6283801a810f1b64054407983c209a4493406d84821e1200bc593002d00ce06180cb091a0fac3948727086a03e40cb40178a5a005c1f281b4802f01b400b81830706143c0f08079041609c413c80c5006501e61c1806d0a5a037c0f0850f00f2082409b831d081901e61c182790f4e0e0c1388785002e10dc296806d030a005c0c1838304f209c40198265018e0be40f0850f067a0de420887e90302279c1f4807880671e143e587c50f6e2d3c307860106f21d9200bc383010e) (ReplayFast.packedGroup 6 0xe2c178806f0b46008c2bd86590cba172c004805901220dfc27984ef06c60f1447486150c1902461bf80db02ba0f141a780b9079a024404a847105a601840a0813d008e0cfc1b982eb09e613d417040598012008c2e5838b0af616a4037888705e20bbc05a829d00b21d0c1c7857080130e2c011865d0cb215ec03782f10a3e00240cd8415044d066e43e806f110e0e2c17882ef00af218415f874f014617e2004c87d0b460dfc27984f509de0f140cd822b0c1a025405c8009056d008e2d1806f07160bc4177851f0d3e0eb430886630c8a0ef42ef837f072e008c02b406f8716147c34f8661033a01bc121880e833b0a3c131406f888e115c1c582ef033a08a4037837e833b096422384570a3e12e41bf85a300de208c0ce84fb09f20da431285ee84b3111c1c5865f0cc20bbc28f869f0bbe0f5c1e985a300de090c12c83df0452067427d438f8dfe20da146c471051a12621c5c69f15790e163088a5a8703147c2db437b85c60a7c3b44097812e0f8c0a382d286ef1ef40c887be8407085c23a82028247013c091434b809e0492195c0b716710c6e05780b700190c5e224885e851b051c179416d8b1a0ae2040c49b010205b4033417d82fa0c5c24e4289851a17c20edc1d10511043e08781da83cb043c0f24059821e016202bc10f00ad042608781088217043c085411d823a1d6a091c1230eb50486090875a84d309a43ad416d82da1d6a0bec17d0eb50c66229875a862f11143ad416b82d61d6a027c04f0eb5014e029875a816f02dc3ad417b82f61d6a0bbc1770eb50c5622d875a85e30bc43ad40af815e1d6a02ac0550eb50c4e22c875a861b19bc2cf43058cde120a17ec66f0b610bce337847e85a719bc24042cb8d0a1ed2164c6890f690ae634387b4852713643da428588ee1ed2140c4110f6909de2d687b484db0c5c3da4267862a1ed2130c3190f69094e18987b4849f16ac3da424d8b4a1ed2124c5a70f6908fe34187b484731a643da42378d221ed2118c6950f69089631487b4844719243da421d8c8e1ed210bc62b0f69084e31687b48407101c41c41dd8256077209bc517026d080630b83a283ef184c3b041e78c3e13520ddc6170ce9004e00d8012833f006c3d341958c260f020c9c5170df5063e30f84de8317186433c41758c3e062a0b2c2ef087d058630d8542802b00541d7415185321ec20a2c79b0ae504e630983c88237184422f407585c601d2073c29f05a5038625981f6819b12cc2a240c1897615da045c611011501ce318879c80df15ac43840638c661b1201dc2ef01cd00d6251851c8037038401a87b100360c7c08d806f05ea0594216845b064e1d6c051811904660b0a01ac01b006a018c01d851704f228cc501875b01c20efc4f581af13f9018e031801b0fd601ca01dc0350036184c06081570eb603340708139071e1dc400d86010f5205143da8113007606220a2c035089e006c20e83050446216421b837e8273006c00f80c101c2180406685f502a2058415f85e9055621843b88a8f0312094c127867881c3018c3d940cd80c601cc00d40c180c6006c49280738f6601be06f860100b900d601a87c3006a206417c8165140a2d1c2d9806300360c7c04e80a30eb6085c29b85990efe0734142848908ba1e7c3e74063832a20645528a0d049201bc0b0854b140a018c37a406f832a00d42538aa50f8602940dd801b0f621374039850300de0684540406f80e603042878195006a129c0b28aa50f8602940dd8a0d1032092400d84bb152624ac15e86f10dee1cfc2f282ab05021944358805b00de159436d830d01da115406640c18036065401a84a7154a1f0c05281bb06961ec2039c01b032a00d42538aa50f8602940dd87b10696007c01a84a7032a05943e180a500e60af415586b10dce1aec384801b09762a940dd8819141a2a4c39f85e50ca215942f486f7125609242ed84e503ce0384100830d01820d62039c7b1032a00d42538aa50f8602940dd801b0c26068425e80730bc212b425586b5154101ce0ca801f006a129c0b28aa50f8602940dd801b0c261ec40d084bd141a206425d807304ee01dc0a286af091a064c27285650ce6194431c818e80e7065400f8035094e2a943e180a50376006c30987b1034212f45068819049212ec039813905fa1b1c101819f031e139431c8174832f11cc3da41958886006c30983470e822d44303809d0ec2039615f854710b500d600d83fb080610041a487b1032e039401a855b0eda25cc51587750702195a072c3870c2611343a08b510c0e02745078760806b100c00d83490f620fec200819704ea01c422780e48037084c3d6801b063e01ac3d8803502361eca01ac2130f5a100c41282ab160e02940b284a7064a0c9c1378273037a0f440ca894b0d8e1afc01a42138f5a006c10e82130f6508763d6801b0f660f443d6801b042e037c2dd805c842f1d6c18f87b30c22116c13487d7138d084e06f864100b904e607084e702720c0c3ff41978c260e1c17b8421089e112c3ad837f014614ba02ec74b00ba084c10b82250426065c3d885470a2226b40db832704da08c4201821c84630bcc133422582ca055c179875a80bb1d2c10981970f62151c3da82250a2226b4253868f0b2e017402d876a844b1d2c109821783061eb2109c3a10eb6084c26687b504ce0dec13042138146))) (q (q (ReplayFast.packedGroup 6 0x9c04587ad05aa1444140807f04ca094434582850526163423d407f820207aa036c1d70286022c02c8187004e09b434582810f5a01b408087b1076e01fc24e817d049a0c641bf406d8286022c02c8187004e09b4345826704a60a0407c804f036601b41db8091093a0224122406d81160a04013825304da016413381430366085c07c813f009e061c34587ad0f6214442a9808100da0e6424a85bd024604942c6809308520b2a036c04f093a020c18c8215041201b42a085888103020424f842d0732193c2de863502e506ce07c868b0ad2061c17c81b3076e155c24e41b3809e03e434587ad0f62154c3a581f30c9e10b40918125012604341be87470489050e0458059004e0a040a1813f036607940df41f38bca265c3ca41bf836608fc0cb808b0f5a06fc1368059050207ca0ebca090f5906ce04580590502009c0a1813f0f5a03e42b081010f620636593819c8287022c1298027031a050c4308a1482871eb4045832904a601640c3814311aa1e520a1c557009e048c0a18124831b0ba43a54057849e015a013c0270f6502ee05d8202804f022c14087ad031a15840eb81b30ede094c0de87190f62009c14988bb0491009e14288c3135a140c283802683af075c0c6c18d0ee107ce1db8206831b022c0c6815101160a04105825303e61eb2105c1f90f59081e14d81db06fd07e60db874e83e71bf40f5c17f01f20cf20ebc78d0f590746112821d04ee0ae20a5c281030a0b9412981e5067502a6142814a814f0b9403d408b8f5a1e9c0548903014e06443c187b10a8e0744045827503ae20ec3a541d783221ec4226841304ea1444492814d13b21282045c90300ba240c04541d183221ec448180a7034601ac13440a98f4e006c3a587b308261eb40e887b1141202a20e8c39d11da25dc1a185e5085a20141ed4119842604620dfc2d50f6106ce46a87ac823307c408c41ab92f61eb2048c21d049a0242058c0b10f59063628987ac82f3155c0c640db81b61ec2054c55702f202a40c641738b1a024206ec25305020b8c014821302e61c3c0f8886b05b20ed415a804708ea03720d3c605043a095c1b3419d853e1484013c281004d05c619d826d050d042612882e3066d022e053844d0826022c3c1827b045a0dfc1e281970856126c0b8810883370c54059820f0cd609ec1bf8415062d02de18a86110786219c14680b70c8a21a400641618c8a2b620abc197008d01fe24e807f0ba9051e19e84930ba9015618980550249050630e89b0804f09242eb8b0b076e009a03dc38302d605ec143807a827f061c530413d8a760b2c15c826d0505046613082d8822f0874164411384a6084c15c40fb89660724168850514ad009e1128059004e03ea037c0a908ea01bc14983570b1a072c124410784920ae207dc24904720ae2073c25305020cfa05ac21f0f9e12cc08a40218f6600840c887b1016a036e03587ac816b1eb42dd844d068e0174002809b8c2202cc13480db025d0086010809780361d2a010c7ad004202c43b84021882a1844022809700420b9c002831501660f7407d83bb0176058204bc795012e184400781d70166219c3d440978226205c18a4095902e0c8c0c882750f6102360738089885a06442d98547072a0184220807f01820dfc16f87db012a1efc2ab808d0efe025c3a58157011201cc46787a2811322ec1928327035606fc180830304e608cc35b81170232022435a409780fe06442a3806108820b7c2d980c10fb602543df8557011a1dfc294834707620e541bf804506ea0d0c04b85071211025e0c8807311aa1e8a046c515036609bc45d832702b6053c51289c9040e069c046409580fe06441ca844106fe14ec02b877f05be16cc06087db03660b6a046c2ff03d501fe0468061888201842e585c7076202a44b64061888202541d880a9092e025c2eb80610546230c02c8285052501860e881910a8e01fc04d897500c1026e1d880a90bae099429e81d10a7e089427c82b903b20be404d851513921ee204dc1d1032225d430587da80ff0ec405485d70a8e10b40c883b10152026c1448285052601fc1a3849e812f125c0e88191012a151c216851f0a52025c04dc6550efd025e32a8060812b0e54578409188ea085c165406f88ea085c1f74061902a1f6a02cc26d04ce019a02bc5290762136c42540478426094c1644027844608741bf40238012089434f890304920ae413688c304ce0e0403340098d3e147c037800913ba008c1ff837f0c8612fa011c00900de221c1c582ef0a3e1a7c1be802711860e042eb8067008e008c27d81f30ae1011e0fc8823061e082a013c027028e04fc1f14027878a191403781410c22015c01380470455015e34f882d0335009e01380090a3e01bc443838b05de15c431884f70c120164023809a804f147c308806f020e015c05a8415001a0f74013862480af0164037888707160bc4177863100ad0166004851f09ee121c1a788e9008f0274037888707160bbc4b282c280470d841b4815c801301bc34f80090b920ea42d186111122198a004c5a300de221c1c582f105de147c0c8869f004615ec32c865d0b96002402c8091080e025409e804700ae18c40138b3907c2177c37f80970c1a13c4170832905b9011e20383d501720dbc1bf83cd008e0184169413d869e0dfc1b7801d11d1025634f81910a3e) (ReplayFast.packedGroup 6 0x1401c817705ca00a4059830505320cdc18789670622013c092811d089223e408681030dc608ba044c74b00bb00240598315082a0ef404d40198e9602243ca8005003e003c00c805d0ee90066004817701f202cc00f80190009022e0028b1f0f5902263a581770112002407c801f000a06ac3cc80b30031022600f83b3000901b600480050f5a12942c987f503fd007e058801e808b1eb404e89270f29008e05680cf01f9007e00f87ad008a008c00f87ad008a01b2043c8b5000901b600482c70f6501161c98004806f1eb400286170a22154c31b8009094a164c566813513e100ce1718631021207d43fe830f0622259c01b804f015e049200fc771008a007c00288530f29007e022801f00fe00ca022c06d082600243d8813305ce14a402283fd14ea021c3d5407f800a1eb403f879680db007c0cf874a803f1ec4019806d09b60ba400480050266061419f82f9003e104c31b8653085a269424d406d80661ec43a5800900da02243ca406d800a185c26d8009156e155c036817f05f22534558845d0936102c3d440338f620644002802106ee1dfc019808d029100ce0c887530322022c3d18ab70065022e00480898eaa0f4407c4083800a1eb403fc2a904010176174805c80d71b3435b86b10dd207a45924067854a0cfa004c7ad00d6002202dc407105e02da01fc7030e121c7435e863d08ce27c2019c4db02fe05e2004c3d10011004e0098752804f004c3a54009800a0fc40044019851a006424c4009804e1ec4002802300121eca013c7ad0f6206f401188bb0a8e1ecc178869f062a19a2011c00500421e9a00cc449084e048200ac15302c612140454005803200140448aa3004d001600c87ad0112008c0028027006600540db871901061ec200ac0830f620054129840301f21dc40848719029a05ac0bd81a100ce12442fb803e802b020c00a87b08067009c04480190f5a008c00280970a26001405d87ad004e022400c80050046025c00ac31f003e100c2a985110f2a21840638801135a06b4019805b018a054c50f8b4d002a0e72019c1ff00fe058c1cf8a5d006603b203fc92900fd025e06f809703fa0bac053814d02d605ec19a80670f62094c201824f0526044c22e8223043a122423e837f085a23ea053c15104a603e4061833c812f100c3d88239012e05340b5817b065a019c127829308ba122c1cc80a701770b8c3b840a782f605ac033824f0472037c14482ea812f0a6411c80f9067a01643b8804f01e500660448023000a009c3d680a7017606dc1d280190e95020e07c82390532020a00cc1b70a2a025c2a9870b0e6227bc3d284c9086a17a416080190689025e07c8097018708e43d840bb81761d2a05ec1e110420b3c098898f04fd02ee3d680a7000a0b940fc40798a2a01e2053c3d1000a029c3a5877100bb05dc02e40a78e9600141748770812f020c0bb8170811302243d9409581d202f449486b501de0e7c1f589f28127089425b827709f1024617c826d04ce132c08f80f68113008c00280778462240c0b2403981f2029a011c03900ee001401180da80df240c11882f100dd020e19c834102f6016203fc30b055e1b3203bc3b90f5901be18a816880bb02cc44440058f5a0014035802700de1eb402e800500ee1efc3d8806f00ba00144818237021e020a03bc5610fa501be02e8005004e1eb449185630f621eb402e8005046e240c04a82f9077201fa02ec7a7012e00143d6837100ba184418a80b3120608dc331857b0ad623ac0598415062e177a02ec0050073158c3d640058f5a00143d3803900de240c02e406f8c2209a4481819a80731e9c00d87b30f4e01bc01387ad012201dc3a5803908721f4c45684c3057900e63d885070a0604cc01c84c312560af4456879505ce022201cc0390ca2179415e81a1012500e600f8133125606840e081ad10221b5c1128249108a021415881d90072086a03bc74b0f62282405d80770c9a148c2024077915a0af40d0807701271e5417383fc80ef02ec2af854f03fa007c45682bd035a07044aa8aa5080a1c7436b8127153a1ba415882fb137e024c0f480770186123205dc8f50caa19440e08435085e178431c850081270c840d84091804e1eb42a98977073a1c643288435085e070431c83448117092c2e24089882a0114294888114ea1564043c1990a71020e3088665070a0fda040c51515161a944d4407f844a041a037c0b10ee1018628a81b711ea153c2af881d05862b2c55282ad115a00643898439010d015e16c8add05ad009e013808b0f5a015c00282f080af009c04582811206068a01dc7ad0a221ec2013c08b0502009c01d825305c60374073829f0d160a1414981a7008d00ee3d680570f46235401d808b004e0a0412883d103d500ee3d6808b004e015c03083d10502016409f87a311aa00ea030c0570f461eb4045802705d21d4c0308ab705022354036c25103d5018604582f900ae009c15482e90ea6187414b87cb01760b3202bc06d004e022c140807f0f620a7c02b80f5067e019412782930926034c140829f0baa0a4c0cb81db00c1015e3d6808b004e01fc3d8806d0102022c14f828100ae1c3c199824f0526051c0cb82de80c306d41bf40578f5a01bc045829f0502015c1c683b100c2127202bc08b00ae0a140458067068e06741af81a4810315840c6407f80da)) (q (ReplayFast.packedGroup 6 0xdfc1c288e905e2009405c40bb880602dc00781110cc600262168b0c800f1d2c00d87a70116047c0828253000e0484004828103a202ec0438003068e0d541bf831d010a0e4401280b902fe1282090c08b01261eca045c105023e02ec318800f0116021c06c80ed1672013401d812104460dfa090c60d056a015a08fc08d014d044605b800f062a0bc433540a78176151c45a87b2811b00640448087011a029c0d08110823b01141bf411184760dfa087c13b0e910436495874882131a343a24093954a14b201bc0eb0116003c03f80370bbe087413b81fb0125041e027804d06fd04163ca82a91052021a05acb09009d000605a800081f703ec0004103840a0002066c0cd000104062bc800081fb0c1c00040f786a20002060c0c1000103d60c4800081e7065400040f1881e0002077c139000103b60c0800081d7073400040e989460002070c50d0001037e0c1800081bb0b4400040db85da000206cc1c90001034e257800080e301c400040cf89c60002064c4e10001031e2d78000818b0bd400040c38566000205fc1c7000102ee2ec8000816f180400040b1870e0002057c7cf000102ae10f8000814f0384000409b84b6000204bc8cb000102563dd8000811f1c84000408d83520002045c4b10001022628d8000810f2024000408596a20002041c12d00010206561800080ff0bdc000407d83ee000203dca19000101e6150800080eb07bc000407388460002036c211000101ae03e800080d30f3c00040619456000202fc8c90001017643a800080b70884000405794ae0002029c46b000101463ab8000809f1cb4000404d84d60002022c56f000100fe0e78000807b1494000403b8482000201cc581000100de2678000806b135c000403389a60002018c4b5000100be259800080571fbc00040218aea000200fc60f000100661a68000802b149c000400f8c260002005c0010a32184c1a685d9082a232c25740098502088c0ab400780ea0002002c0350001000e1a4800187a2000400f8009000a0054000800b0002001c00187ad0032006c3a5800f0a0e1eb426186310f5a007c00d80610abe153c2a98005007a0be402f82bd12b201a4153896f009d006600087a68007000400f8009000a000c00ac64b04d20c5430880210f0e00ac1864003802a000400387ad0006141c007c00f0009000e00f80010006001c3d680610002067a001c003002b0004005c087000d000e0008007000a000c3a5800b001f01444ac400b800e1eb42a987b10a8e130c58e8007000a007c17e800904ba163422a892b06ba1e62003c00500421efa001c001003601fa000c0030f5a00040048315052200ec0554003800e0014004800f003e000400586170f5a100c18a82910076184407c831f000612942c981cb002a118c45e8041146e0f9c07883650c6a24e40ff4015800a185c00f859307da0024148803b0f5a12940c581cb0f5218cc00a8547115216fc1ac839b073e091c01f40158c221eb4002866b0ee2181431a82e30d420a2a001c0010c22002407c8315138e003c00380df0c6200541f2877104a20b8c0fa80330662000a00ac001001e001400f805b0f51003e3d6800f0a2a000400480f9062a184400a8081008a2a2c1a183e10c0604ba00ac00100120c54308800f01f2151c33580450779003e000800b001e005400286170f5a001c00f8511063e006401781ad0382058c0a98795018e01b40354015800a185c3d68007003e100c0008611062a002407c85470aaa1524335850910c218d40dd8801094e1cba007c7ad000e007c000800b0a220c7c004800f002a00be00287ad000e007c000800b0a220c7c00c8795017e01b43d681c1035a001430b801f0806144400480bf018e025403581ff013e0e7c358848b0dce19cc3e64019935a1eb2007c0010c220c5400286170f5a001c00f84030016192c00480f90a8e0e242a4866b0e0218d4230841b07da2c142da83eb02c6054c43086b7100217b425484c10611002e00487b1062a0a42001c33702d6015a000c7b3000a18dc003801f0806185c3d6800f058a0c7c0008515036e107c38c80030c9e1d6409580310016157c0648849005e091c0dc40038f5a14540db80511359000600780390ee21eb4002801f000e18dc18f82c500ba193c2af85470eb2002425286170a0e00dc3d88299080603e41718019153e0d6c386871d0f521bac38281dd078618cc22e800100161ce40428003013e17b416081c5011e06841ab80eb04120fe4016805301b201340064001894a00040f6405d8f5a001428386370ca2014600f8435085e001431b87ad0a9e148c3864039800e003c028808b0f621dc401c8073062611241bf4051800a001c007842d007222d4027c01f086a10bc00286370c2e1eb42a9854f00a2007c002845d08c612643ba4039800a007c201800901f20b8c03d830506f604144b38331013a0d2a00cc01f00120014230825f09120be40a68108801f1ecc041879480171eb4002801f0c6e002446687590abe0442003c0890e96003c00480f9003e001401c817705ca00a4059830505320cdc18789670622013c092811d08920434003800b03a9003e3a5805d0e960064002861f001203e400f8177016601e43ca800f01060aa43bf87cb05d20a5420482f9132501e600c87ad00f21e5200cc08900321d2c00480f9003e) (q (ReplayFast.packedGroup 6 0x1c006800101361dfa000c001000a000c0038009140605545a18aa515f6152c13c86b310921b0c0ef8136800b003400287708003006c0098001000e143c3d3826f04a9006e00a80130036250448885e5057a08d43e9401b801a00c43d84013801a004c3d840158002001c006809b0ee500363a580098036000e3d38001801a002400080b7004600a417280030b660054118807704a6011c0158001003e006420a8425004e11f2015c16f00cd009e17280b7003e0f0c01580fd0131005600180090046000400c8415002a009c01680070b26142c30c83ed02ea27ac02481930a9a0282016c0290ee1009e000802581d2006400f80df00d603dc59c8a5f14a5000e00187b0804700240008019082a03a40ae8023013a01f401c811c8047000400c841502ba0f6c22b837f147e01b200ac0b3062a0f6a004c009001b00041bc8087016e02c408e853280131d2c000800d00de000c3d88019046202dc00483e5002a044c023845d000e1634201850b016e007c586842d0cc600e402280e1108e23ac03289e110d61dc200ac00900020034037875d0f290026000800d00de08c405b8015008e11743d484030012018200ac40302b2005455b8798802b0f0c03080f1042e101c53c400d8002003400187b1004e001c2858593022203843b840038032000401e8002801b000401380bf062a0c6c0464003816e1a7c010811b0102058401d40018f660054012800d000202c4001818505ca094c011814b0116039a001c001001a104c00187b10502061407180070c32026c00c876f102210ec2a58433013a028438f85ef0122078c0b681c2804b00540748019004a003448680ef016a2564076842d1672033a012c00d003b000c3d84015800e00b41af800d068e000c058801900020054019801d085a112c01a8024802f00bc00b40358eda25544b0809d034228ec08340258ea20dfc051802f0f120b0c03f81a1009d00760068281068e02c400c8001019e1d8c04286070c060f1c05c801d004a1a741b6804f00b20e9c4b582b8802b001c016835f001a00040198035085a00545468744802b00342258281068e02c400c801500ea0dac021848f00b20a4c1bf853b00bd00d61a38019019e021430383c7013a02e401280e5009d00ce00680010c6e234431b83470032033c0428607078e02e40128803009d00b600680a7068e0f0c08180b1050211d410b869b06fe016408b400d801a1eca009c4150032004a006c00d000203a400c84390caa151c4c2804e802700f4079400d8f660004006801908722a8c3a2803701c625843a881a1007a014a006c007017e006400a80010872004c1af802d05c601744ae87b1053e19fc02d800d056a1b4c109811901a900b600c843915461d2415482bd0caa06842a38032802700b4030842d080e0f0c00087530146056400982170806254a016c00101e202742e7402b801e018c06b831104a6109417940018f660004016802b035e0d1c2ab8a87010900b6000802b0ee2000c3d8855b0ca219542f2842d057e0274046402b801e00641a3855701de0f6c19583d8800300040038177006a026c20a80b300621dfc3f2850f005606bc138832f041a078401687a305ca03fa01ac02b003210540188559011100c601e800f003210540598073012e034a015c17701f2003c00c8415016603a40638055062e0f1c00bc057020d000600080170f6600d405580070062006400780d90106023c0278145078a11242a3802b0f621dc401f82130446030a01fc00703ce22a201ac0ab006900de4af89550caa194c3a2809f014a032a01ac31b0032003c01b842d062611244ac821300760dfc026821d01f600d200bc0070002006400780170ea61e8c3bf82a903c205043e5807101e2112404e831b0ada020a00bc001002e024c0848748802f001c30c80010032003c01f80310f2a0364041807b0552023c20b85470f621dc400b80bc807f1d2c18d800701e21e543b888610f5207840a0403b805e0dfa01bc00f07c2181c1e28b3901ba033401d837e8003001c05f80370c3202a4034831b01e2000404687cb007e04542248b39001a14ac02f853f01820ad42a3850b00a2084c0c784630b2622f41b2804107da04c423240698156017617180bf002a0944075805b043201744d0800d03e217ec06a4037806e17ec05781a10ace01e401b85fb015e0684049810c806f01e405f8069015a0c6c078808d006e045402f853f027902b603c80ab81261d2a046c0bf0032003c0464069817e01a418d87a312f20002054c7f1063603c2034c079002a02a411c87b10ab6006400786510caa179421682bf057a247404e81a100d20212054c037014f25c4030408d81560f8401f8b3880f302fc00a800f01d6036c03c837f08920c6c055408b850e042c06880a8811319542ad87b0810f02dc00f803908a100de087809308dd001e046800680170c5413480c8800f029c01b808b000e02ec3d880890f65001e05d80070492147c399808703a6002a044c76d0ee100de01b88610176209c3b84037814e001c20a8089010e00dc06c80ed078a003405680c681770014003c105023e001c3a5801b0f4e02ec00d87a70462094c0e880b70f06055c01c837e8177041408f80070e9602dc318825304620b2422e80bb0072047c0038231020a094c0e88077016e03d400c808706aa) (ReplayFast.packedGroup 3 0x680070c32000c000809d01660014287800904f20afc40883270bd2053c0ad8a0106ca0aec4774001800e001428780030002002413c80130aae09f41938323025208f438b86b70b2a1032004c01d0003000400f800906a6000a000c007003e0024287800304f20c9c0aa8167000206bc41389eb065e083415581df0022012a000c001001a002c059800f003210540098a53062e2d2c18983c7002d002600d801f002a057c4928009004a003200fc7b1003e0084062810108ae0dfc0178094803f00043d9401b801a02cc00483150027003420a80848013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h58 h60 h64 h90 h93 h100 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z976,(R u60 Z2233 60),(R u121 Z2939 121)⟩,⟨(R u71 Z369 71),Z1205,(R Z2433 u103 103),Z3253⟩,⟨(R (R Z625 u5 5) u29 29),Z1562,Z2646,Z3635⟩,⟨Z801,(R u37 Z1907 37),Z2796,Z3998⟩⟩,⟨⟨(R u65 Z65 65),Z1022,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨(R u26 Z446 26),Z1227,Z2487,Z3306⟩,⟨Z701,Z1614,Z2680,Z3743⟩,⟨Z864,(R (R Z2033 u36 36) u39 39),(R Z2832 u39 39),Z4046⟩⟩,⟨⟨(R u100 Z185 100),Z1123,(R u106 Z2356 106),(R u121 Z3132 121)⟩,⟨Z500,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2548,Z3352⟩,⟨(R u71 Z745 71),Z1658,(R u101 Z2736 101),Z3866⟩,⟨(R u26 Z884 26),(R (R Z2086 u33 33) u42 42),(R (R Z2883 u64 64) u184 184),Z4078⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1175 71),Z2385,Z3204⟩,⟨Z553,Z1393,Z2613,Z3445⟩,⟨Z775,(R u100 Z1845 100),Z2771,Z3973⟩,⟨Z926,(R u106 Z2168 106),(R u57 Z2923 57),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z994 u28 28) u148 148),(R u106 Z2253 106),(R u121 Z2943 121)⟩,⟨(R u1 Z392 1),Z1212,(R (R Z2458 u64 64) u176 176),Z3260⟩,⟨(R (R Z646 u69 69) u93 93),(R Z1574 u29 29),Z2651,Z3651⟩,⟨Z805,(R u37 Z1913 37),Z2800,Z4009⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1070 u69 69) u93 93),(R u101 Z2322 101),(R u121 Z3036 121)⟩,⟨(R Z462 u42 42),(R u57 (R u26 Z1239 26) 57),(R u57 Z2497 57),(R Z3313 u124 124)⟩,⟨(R u7 Z713 7),Z1633,(R u100 Z2692 100),Z3753⟩,⟨(R u26 Z869 26),(R u100 Z2049 100),Z2839,(R (R Z4057 u29 29) u93 93)⟩⟩,⟨⟨Z267,(R u7 Z1137 7),(R u106 Z2362 106),(R u121 Z3143 121)⟩,⟨(R Z514 u3 3),Z1358,(R (R Z2563 u58 58) u178 178),Z3375⟩,⟨(R u71 Z751 71),(R u100 Z1750 100),Z2754,Z3943⟩,⟨Z897,(R u121 Z2102 121),Z2888,Z4143⟩⟩,⟨⟨Z334,Z1187,Z2394,Z3208⟩,⟨(R (R Z569 u28 28) u140 140),Z1437,(R Z2619 u179 179),Z3501⟩,⟨Z779,(R u100 Z1849 100),Z2780,Z3978⟩,⟨(R Z940 u3 3),Z2188,(R u57 Z2927 57),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1004,(R u106 (R u100 Z2260 100) 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u65 Z415 65),Z1219,Z2468,Z3292⟩,⟨Z665,Z1585,(R u60 Z2658 60),Z3668⟩,⟨Z811,(R u101 Z1934 101),Z2808,Z4015⟩⟩,⟨⟨Z158,Z1076,Z2333,(R u121 Z3040 121)⟩,⟨Z477,(R u57 Z1251 57),(R u121 Z2516 121),Z3319⟩,⟨(R u7 Z722 7),Z1642,(R u37 Z2710 37),Z3811⟩,⟨Z876,(R u100 Z2054 100),(R Z2855 u103 103),(R (R Z4061 u29 29) u93 93)⟩⟩,⟨⟨Z288,(R u7 Z1148 7),Z2369,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z525,Z1381,Z2589,Z3386⟩,⟨Z764,(R u100 Z1754 100),Z2762,Z3956⟩,⟨Z909,(R u106 Z2147 106),Z2907,Z4148⟩⟩,⟨⟨(R u7 Z341 7),Z1195,Z2409,Z3226⟩,⟨Z575,Z1542,Z2633,Z3547⟩,⟨Z791,(R u100 Z1868 100),Z2786,(R (R Z3983 u29 29) u93 93)⟩,⟨Z948,Z2201,(R u121 Z2931 121),Z948⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1018,(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z427 65),Z1223,Z2482,Z3299⟩,⟨(R (R Z678 u30 30) u142 142),Z1597,Z2674,Z3696⟩,⟨(R u65 Z840 65),Z2011,Z2817,Z4042⟩⟩,⟨⟨Z181,(R (R Z1098 u30 30) u150 150),Z2345,(R u57 Z3110 57)⟩,⟨(R Z487 u90 90),(R u26 Z1296 26),(R u121 Z2529 121),Z3324⟩,⟨(R u71 Z736 71),Z1654,(R Z2722 u181 181),Z3823⟩,⟨Z880,(R Z2061 u103 103),Z2869,Z4073⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1167 71),(R u106 Z2373 106),Z3193⟩,⟨Z538,Z1389,Z2593,Z3420⟩,⟨Z771,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2767,Z3963⟩,⟨Z917,(R u106 Z2164 106),Z2911,Z4154⟩⟩,⟨⟨(R u71 Z365 71),Z1200,Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z595,Z1553,Z2642,Z3610⟩,⟨Z797,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2792,Z3993⟩,⟨Z961,Z2222,(R u121 Z2935 121),Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z982,(R u60 Z2242 60),(R u121 Z2940 121)⟩,⟨Z386,Z1206,Z2435,Z3257⟩,⟨Z626,Z1563,Z2647,Z3644⟩,⟨Z802,(R u37 Z1908 37),Z2797,Z4000⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1047 u5 5) u29 29),(R u101 Z2310 101),(R u57 Z3012 57)⟩,⟨(R u26 Z452 26),Z1228,Z2488,Z3310⟩,⟨Z702,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u100 Z2683 100),Z3745⟩,⟨Z865,(R (R Z2034 u36 36) u39 39),Z2833,Z4048⟩⟩,⟨⟨(R u100 Z186 100),Z1126,Z2358,(R u121 Z3136 121)⟩,⟨Z503,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2554,Z3353⟩,⟨(R u71 Z746 71),Z1712,(R u101 Z2740 101),Z3868⟩,⟨Z887,(R u121 (R u106 Z2093 106) 121),(R (R Z2884 u64 64) u184 184),Z4140⟩⟩,⟨⟨(R u71 Z321 71),Z1177,Z2388,Z3205⟩,⟨Z557,Z1425,(R Z2615 u179 179),Z3469⟩,⟨Z776,(R u100 Z1846 100),Z2773,Z3974⟩,⟨Z932,(R u106 Z2169 106),(R u57 Z2924 57),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z995 u28 28) u148 148),(R u100 Z2254 100),(R u121 Z2944 121)⟩,⟨(R u1 Z396 1),Z1213,(R (R Z2460 u64 64) u176 176),Z3261⟩,⟨(R (R Z650 u69 69) u93 93),(R Z1577 u29 29),(R u60 Z2652 60),Z3663⟩,⟨Z806,(R u37 Z1915 37),Z2803,Z4011⟩⟩,⟨⟨Z87,(R (R Z1073 u69 69) u93 93),Z2325,(R u121 Z3037 121)⟩,⟨Z467,(R u57 (R u26 Z1244 26) 57),(R u57 Z2499 57),(R Z3315 u124 124)⟩,⟨(R u7 Z714 7),Z1634,Z2700,Z3754⟩,⟨Z871,Z2051,Z2841,(R (R Z4058 u29 29) u93 93)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1139 7),(R u106 Z2366 106),Z3158⟩,⟨(R Z515 u3 3),(R (R Z1363 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3382⟩,⟨Z754,(R u100 Z1751 100),Z2755,(R (R Z3944 u29 29) u93 93)⟩,⟨Z902,(R u121 Z2106 121),Z2889,Z4145⟩⟩,⟨⟨(R u7 Z337 7),Z1189,Z2401,Z3209⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1444 u90 90) u124 124),(R Z2620 u179 179),Z3506⟩,⟨Z787,(R u100 Z1865 100),Z2781,Z3979⟩,⟨(R Z943 u3 3),(R Z2191 u171 171),(R u57 Z2928 57),(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1009,(R u106 Z2262 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R u65 Z418 65),Z1220,Z2470,Z3293⟩,⟨(R (R Z673 u30 30) u142 142),Z1586,Z2660,Z3670⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2811,Z4016⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1088,Z2339,(R u121 Z3041 121)⟩,⟨(R u106 Z479 106),(R u121 Z1276 121),(R u121 Z2519 121),Z3321⟩,⟨(R u7 Z723 7),Z1644,(R u37 Z2712 37),Z3816⟩,⟨Z877,(R u100 Z2055 100),Z2859,(R (R Z4063 u29 29) u93 93)⟩⟩,⟨⟨Z290,(R u7 Z1149 7),Z2370,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z529,Z1384,Z2590,Z3388⟩,⟨Z765,(R u106 Z1755 106),Z2764,Z3958⟩,⟨(R Z911 u90 90),(R u106 Z2148 106),Z2908,Z4151⟩⟩,⟨⟨(R u7 Z342 7),Z1196,Z2411,Z3231⟩,⟨Z577,Z1546,Z2637,Z3550⟩,⟨Z794,(R u100 Z1869 100),Z2788,Z3984⟩,⟨Z950,Z2217,(R u121 Z2932 121),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1019,(R u37 Z2281 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z436,Z1224,Z2484,Z3300⟩,⟨Z690,Z1598,(R u100 Z2676 100),Z3699⟩,⟨(R u65 Z843 65),Z2025,Z2824,Z4043⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1101 u30 30) u150 150),Z2349,(R u57 Z3111 57)⟩,⟨Z493,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2541,Z3327⟩,⟨(R u71 Z739 71),Z1655,(R u101 Z2729 101),Z3824⟩,⟨(R u26 Z881 26),Z2064,Z2875,Z4074⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1169 71),(R u106 Z2374 106),Z3200⟩,⟨(R Z540 u67 67),Z1390,Z2594,Z3424⟩,⟨Z772,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2768,(R (R Z3964 u29 29) u93 93)⟩,⟨Z919,(R u106 Z2165 106),(R u57 Z2919 57),Z4156⟩⟩,⟨⟨(R u71 Z366 71),Z1201,Z2427,(R (R Z3235 u64 64) u191 191)⟩,⟨Z596,Z1558,Z2643,Z3613⟩,⟨Z798,(R u101 Z1891 101),Z2793,Z3994⟩,⟨(R Z964 u67 67),Z2223,(R u121 Z2936 121),(R Z964 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z991 u28 28) u148 148),(R u106 Z2250 106),(R u121 Z2941 121)⟩,⟨Z387,Z1209,Z2450,Z3258⟩,⟨Z632,Z1571,Z2648,Z3645⟩,⟨Z803,(R u37 Z1910 37),Z2798,(R (R Z4001 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1049 u5 5) u29 29),(R u101 Z2313 101),(R u57 Z3014 57)⟩,⟨(R u26 Z454 26),Z1231,(R u57 Z2490 57),(R Z3311 u124 124)⟩,⟨Z704,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u100 Z2685 100),Z3746⟩,⟨(R u26 Z866 26),(R (R Z2036 u36 36) u39 39),Z2834,Z4049⟩⟩,⟨⟨(R u100 Z187 100),Z1128,Z2359,(R u121 Z3137 121)⟩,⟨Z509,Z1341,Z2560,Z3359⟩,⟨(R u71 Z748 71),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2748,Z3940⟩,⟨Z891,(R u121 (R u106 Z2096 106) 121),(R (R Z2885 u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u71 Z330 71),Z1182,Z2389,Z3206⟩,⟨Z559,Z1426,(R Z2616 u179 179),Z3488⟩,⟨Z777,(R u100 Z1847 100),Z2776,Z3975⟩,⟨Z935,Z2170,(R u57 Z2925 57),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z996 u28 28) u148 148),Z2256,(R u121 Z2945 121)⟩,⟨(R u1 Z401 1),Z1215,(R (R Z2461 u64 64) u176 176),Z3262⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1579 u29 29),Z2654,Z3665⟩,⟨Z808,(R u101 Z1932 101),Z2806,Z4012⟩⟩,⟨⟨Z141,(R (R Z1074 u69 69) u93 93),Z2329,(R u121 Z3038 121)⟩,⟨(R u106 Z470 106),(R u57 (R u26 Z1245 26) 57),(R u57 Z2503 57),(R Z3316 u124 124)⟩,⟨(R u7 Z716 7),Z1638,(R u37 Z2703 37),Z3756⟩,⟨(R u26 Z873 26),Z2052,Z2843,(R (R Z4059 u29 29) u93 93)⟩⟩,⟨⟨Z284,(R u7 Z1143 7),(R u106 Z2367 106),Z3166⟩,⟨(R Z519 u3 3),(R (R Z1364 u28 28) u155 155),(R (R Z2567 u58 58) u178 178),Z3384⟩,⟨Z758,(R u106 (R u100 Z1752 100) 106),Z2757,Z3952⟩,⟨Z903,(R u121 Z2109 121),Z2905,Z4146⟩⟩,⟨⟨(R u7 Z339 7),Z1191,(R Z2404 u39 39),Z3210⟩,⟨(R (R Z571 u28 28) u140 140),Z1540,Z2630,Z3519⟩,⟨Z788,(R u100 Z1866 100),Z2783,Z3980⟩,⟨Z945,(R Z2193 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185),Z945⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1010,(R u106 (R u100 Z2264 100) 106),Z2999⟩,⟨(R u65 Z421 65),Z1221,Z2472,Z3294⟩,⟨(R (R Z675 u30 30) u142 142),Z1588,(R u60 Z2662 60),Z3689⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),Z2813,(R (R Z4034 u29 29) u93 93)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1089,Z2343,Z3105⟩,⟨(R u106 Z481 106),(R u121 Z1277 121),(R u121 Z2523 121),Z3322⟩,⟨(R u7 Z725 7),Z1651,(R u37 Z2714 37),Z3820⟩,⟨(R u26 Z878 26),(R u100 Z2056 100),Z2862,(R (R Z4064 u29 29) u93 93)⟩⟩,⟨⟨Z293,(R u71 Z1163 71),Z2371,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z531,Z1387,Z2591,Z3390⟩,⟨Z768,(R u106 Z1758 106),Z2765,Z3959⟩,⟨(R Z914 u90 90),(R u106 Z2158 106),Z2909,Z4152⟩⟩,⟨⟨(R u7 Z343 7),Z1197,Z2414,(R (R Z3232 u64 64) u191 191)⟩,⟨Z593,(R (R Z1547 u90 90) u93 93),Z2639,Z3551⟩,⟨Z795,(R u100 Z1870 100),Z2790,Z3991⟩,⟨Z952,Z2219,(R u121 Z2933 121),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1020,(R u37 Z2285 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z440,Z1225,Z2485,Z3304⟩,⟨Z699,(R Z1603 u93 93),Z2677,Z3701⟩,⟨(R u65 Z849 65),Z2026,(R Z2829 u39 39),Z4044⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1102 u30 30) u150 150),(R Z2351 u42 42),(R u57 Z3116 57)⟩,⟨Z496,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2542,Z3328⟩,⟨(R u71 Z740 71),Z1656,(R u101 Z2732 101),Z3825⟩,⟨(R u26 Z882 26),(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184),Z4075⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1171 71),Z2382,Z3202⟩,⟨(R Z541 u67 67),Z1391,Z2600,Z3427⟩,⟨Z773,(R u100 Z1799 100),Z2769,Z3965⟩,⟨Z921,(R u106 Z2166 106),(R u57 Z2920 57),Z4157⟩⟩,⟨⟨(R u71 Z367 71),Z1202,(R Z2430 u103 103),(R (R Z3236 u64 64) u191 191)⟩,⟨Z597,Z1559,Z2644,Z3632⟩,⟨Z799,(R u101 Z1901 101),Z2794,Z3995⟩,⟨Z970,(R u60 Z2229 60),(R u121 Z2937 121),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z992 u28 28) u148 148),(R u106 (R u100 Z2251 100) 106),(R u121 Z2942 121)⟩,⟨(R u1 Z389 1),Z1210,(R (R Z2456 u64 64) u176 176),Z3259⟩,⟨Z638,Z1572,(R u60 Z2649 60),Z3647⟩,⟨Z804,(R u37 Z1911 37),Z2799,Z4002⟩⟩,⟨⟨(R u65 Z70 65),Z1056,(R u101 Z2317 101),(R u57 Z3015 57)⟩,⟨(R u26 Z457 26),Z1235,(R u57 Z2493 57),(R Z3312 u124 124)⟩,⟨(R u7 Z710 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u100 Z2689 100),Z3752⟩,⟨Z868,(R u100 Z2048 100),Z2837,(R (R Z4050 u29 29) u93 93)⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1135 7),(R u106 Z2361 106),(R u121 Z3142 121)⟩,⟨Z512,Z1353,(R (R Z2562 u58 58) u178 178),Z3372⟩,⟨(R u71 Z749 71),(R u106 (R u100 Z1749 100) 106),Z2753,Z3941⟩,⟨Z894,(R u121 (R u106 Z2100 106) 121),Z2886,Z4142⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1184,Z2392,Z3207⟩,⟨(R (R Z567 u28 28) u140 140),Z1428,(R Z2618 u179 179),Z3500⟩,⟨Z778,(R u100 Z1848 100),Z2778,Z3976⟩,⟨(R Z938 u3 3),Z2185,(R u57 Z2926 57),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1002,(R u100 Z2258 100),(R u121 Z2977 121)⟩,⟨(R u1 Z402 1),Z1217,Z2463,Z3263⟩,⟨Z652,Z1584,(R u60 Z2656 60),Z3666⟩,⟨Z809,(R u101 Z1933 101),Z2807,Z4013⟩⟩,⟨⟨Z155,(R (R Z1075 u69 69) u93 93),Z2332,(R u121 Z3039 121)⟩,⟨(R u106 Z473 106),(R u57 Z1250 57),(R Z2511 u33 33),Z3317⟩,⟨(R u7 Z720 7),Z1641,(R u37 Z2706 37),Z3767⟩,⟨(R u26 Z875 26),Z2053,Z2850,(R (R Z4060 u29 29) u93 93)⟩⟩,⟨⟨Z287,(R u7 Z1146 7),(R u106 Z2368 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z522,(R (R Z1365 u28 28) u155 155),Z2588,Z3385⟩,⟨Z761,(R u106 (R u100 Z1753 100) 106),Z2758,Z3954⟩,⟨Z906,(R u106 Z2145 106),Z2906,Z4147⟩⟩,⟨⟨(R u7 Z340 7),Z1193,(R Z2408 u39 39),Z3211⟩,⟨(R (R Z572 u28 28) u140 140),Z1541,Z2632,Z3545⟩,⟨Z790,(R u100 Z1867 100),Z2784,Z3982⟩,⟨Z947,(R Z2195 u171 171),(R u121 Z2930 121),Z947⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1017,Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z424 65),Z1222,Z2475,Z3298⟩,⟨(R (R Z676 u30 30) u142 142),Z1589,(R u60 Z2665 60),Z3691⟩,⟨(R Z833 u145 145),Z1957,Z2815,Z4035⟩⟩,⟨⟨Z179,(R (R Z1097 u30 30) u150 150),Z2344,(R u57 Z3106 57)⟩,⟨(R u106 Z484 106),(R (R Z1282 u90 90) u93 93),(R u121 Z2525 121),Z3323⟩,⟨(R Z728 u143 143),Z1653,(R u37 Z2716 37),Z3821⟩,⟨(R u26 Z879 26),Z2057,Z2863,Z4071⟩⟩,⟨⟨(R Z294 u69 69),(R u71 Z1165 71),(R u106 Z2372 106),Z3186⟩,⟨Z535,Z1388,Z2592,Z3412⟩,⟨Z770,Z1765,Z2766,Z3960⟩,⟨(R Z915 u90 90),(R u106 Z2161 106),Z2910,Z4153⟩⟩,⟨⟨(R u7 Z344 7),Z1199,Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨Z594,(R (R Z1551 u90 90) u93 93),Z2641,Z3609⟩,⟨Z796,(R u37 Z1876 37),Z2791,Z3992⟩,⟨Z958,Z2220,(R u121 Z2934 121),Z958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1021,(R u37 Z2291 37),(R u57 Z3010 57)⟩,⟨(R u26 Z443 26),Z1226,Z2486,Z3305⟩,⟨Z700,Z1606,(R u100 Z2679 100),Z3703⟩,⟨Z859,Z2031,(R Z2830 u39 39),Z4045⟩⟩,⟨⟨Z184,Z1116,(R Z2354 u42 42),(R u57 Z3117 57)⟩,⟨Z499,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2547,Z3351⟩,⟨(R u71 Z742 71),Z1657,(R u101 Z2734 101),Z3854⟩,⟨Z883,(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184),Z4077⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1172 71),Z2383,Z3203⟩,⟨Z546,Z1392,Z2606,Z3430⟩,⟨Z774,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2770,Z3972⟩,⟨Z924,(R u106 Z2167 106),(R u57 Z2922 57),Z4158⟩⟩,⟨⟨(R u71 Z368 71),Z1203,(R Z2432 u103 103),Z3240⟩,⟨Z598,Z1560,Z2645,Z3633⟩,⟨Z800,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2795,Z3997⟩,⟨Z971,Z2230,(R u121 Z2938 121),Z971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
