import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 100616656707747) (lf 14967070875) (lf 3211543)) (node (lf 385055) (lf 97318390276241) (lf 9445746397716005191840) (lf 12214919222)) (node (lf 118209782145171) (lf 12953526449) (lf 139104127639725) (lf 15033794656)) (node (lf 53328528793625) (lf 14832738501) (lf 974951) (lf 16912449615))) (node (node (lf 2483101701) (lf 128105521160357) (lf 68725718491165) (lf 3195197)) (node (lf 10805715081) (lf 30239925518358) (lf 4353927054535982596134) (lf 17046683655)) (node (lf 119307280507017) (lf 125907840344261) (lf 69826438324327) (lf 15436513382)) (node (lf 123705863954589) (lf 62128917192781) (lf 68727664902236) (lf 17047519358))) (node (node (lf 319495) (lf 1062946280693907620) (lf 69825498701911) (lf 3178833)) (node (lf 15944596496389) (lf 101716973658265) (lf 57731273269289) (lf 109961632350236)) (node (lf 14698111123) (lf 44535120453701) (lf 62129856716849) (lf 117660629778496)) (node (lf 6644080675) (lf 679955) (lf 141304359002353) (lf 6644080675))) (node (node (lf 92918464454789) (lf 1958063) (lf 9371950412022486253726) (lf 3285391)) (node (lf 1237015) (lf 12953510047) (lf 1925227) (lf 109962437656616)) (node (lf 6375612447) (lf 12175328519692063703106) (lf 1007735) (lf 15436636262)) (node (lf 125905424130181) (lf 118761685827734) (lf 3260675) (lf 125905424130181)))) (node (node (node (lf 1106053) (lf 127005875298467) (lf 68725987057755) (lf 3326235)) (node (lf 927837191354318982) (lf 132503030833297) (lf 7181492323) (lf 1695879)) (node (lf 1253401) (lf 17248559265) (lf 139104396091597) (lf 16912842876)) (node (lf 53328528777241) (lf 14832738445) (lf 8523800663) (lf 15302574166))) (node (node (lf 4630683653) (lf 8560118005452542083208) (lf 139103053766813) (lf 3350935)) (node (lf 14027202705) (lf 64874877337622) (lf 130857454854342) (lf 12080840728)) (node (lf 119309428072601) (lf 1026930679425286276) (lf 132507192090855) (lf 105565330604086)) (node (lf 88521223381137) (lf 62127843385361) (lf 141304224653533) (lf 138554572243056))) (node (node (lf 1368199) (lf 1062946280693858444) (lf 69825364451359) (lf 3277149)) (node (lf 10182728842672787832836) (lf 833265998702641304) (lf 132506789404901) (lf 123155772080156)) (node (lf 33537319477269) (lf 468418346611163144) (lf 508966138500743216) (lf 138551351017536)) (node (lf 1351717) (lf 5503483924) (lf 141304358772929) (lf 1351717))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 53332689952801) (lf 3187075)) (node (lf 30238650343447) (lf 1499311) (lf 15906726059) (lf 15302197288)) (node (lf 423355959239458838) (lf 1794243) (lf 1007715) (lf 16913031292)) (node (lf 8412526040113757855906) (lf 123709622509721) (lf 3178761) (lf 8412526040113757855906)))) (node (node (node (lf 1204359) (lf 8486322024707362447494) (lf 6510321741) (lf 3309863)) (node (lf 3288473609) (lf 132504104607889) (lf 15906709733) (lf 15033491552)) (node (lf 17593863946260) (lf 680003) (lf 130307497500845) (lf 1474627)) (node (lf 53328528744465) (lf 778319) (lf 7986667575) (lf 139652339056726))) (node (node (lf 13221568645) (lf 11745468587) (lf 139103053652125) (lf 3260743)) (node (lf 3422724115) (lf 106115288719541) (lf 1071984270166769830) (lf 138548666662936)) (node (lf 7969822190145161576596) (lf 98530627489893313900199942) (lf 132507192058031) (lf 117659958689846)) (node (lf 123705863938193) (lf 123709085556881) (lf 69827243663455) (lf 123705863938193))) (node (node (lf 40134925950981) (lf 7449468967) (lf 105785658223678075989245982) (lf 3318163)) (node (lf 86321931657349) (lf 68723839311901) (lf 132506789404841) (lf 138548935098396)) (node (lf 86322065875085) (lf 128107668906183) (lf 132507192107185) (lf 1695939)) (node (lf 125905424130211) (lf 531476438915366982) (lf 1157564759124345056) (lf 125905424130211))) (node (node (lf 7379454317793297612932) (lf 62126769446929) (lf 53332622835744) (lf 10470088732)) (node (lf 84022336846697872777953286) (lf 2089119) (lf 68727060930667) (lf 139649252048936)) (node (lf 14966579355) (lf 5436448837) (lf 811059) (lf 15302459464)) (node (lf 30239321546787) (lf 119311374549144) (lf 3162383) (lf 30239321546787)))) (node (node (node (lf 1597603) (lf 468400752277372964) (lf 68725987057693) (lf 3260721)) (node (lf 2951695242168969035784) (lf 12416622757) (lf 1062977070777794724) (lf 15436144742)) (node (lf 84122774184073) (lf 1613893) (lf 69826572574827) (lf 1695924)) (node (lf 87046200935750735069642768) (lf 1958095) (lf 8523833451) (lf 139653010145376))) (node (node (lf 13221666949) (lf 15771984035) (lf 1135030266232406172) (lf 3244363)) (node (lf 84672462880915) (lf 106115288719513) (lf 62129454243913) (lf 100066027552796)) (node (lf 1270064574955216914) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 139650191573046)) (node (lf 123708011454617) (lf 132505178546321) (lf 69827176546398) (lf 123708011454617))) (node (node (lf 79790579942186610048679940) (lf 1433771) (lf 123710025162911) (lf 3178861)) (node (lf 702645114753925252) (lf 1581231) (lf 128108474212521) (lf 100066832859176)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 15033983072)) (node (lf 95119098552453) (lf 122609976533143) (lf 3187075) (lf 95119098552453))) (node (node (lf 95118293049477) (lf 106114751783085) (lf 141302345474265) (lf 1409159)) (node (lf 118207768879251) (lf 4362567728) (lf 132507057873125) (lf 1409091)) (node (lf 1318945) (lf 7315497029) (lf 2072757) (lf 1867855)) (node (lf 56628540137507) (lf 6107586587) (lf 3293455) (lf 56628540137507))))) (node (node (node (node (lf 286725) (lf 127004935774371) (lf 122060556427418) (lf 3227927)) (node (lf 9961593105864873607174) (lf 132503030833321) (lf 9445746397716005126304) (lf 12886007872)) (node (lf 6715326495144419672198) (lf 12953526433) (lf 139104396091621) (lf 1867948)) (node (lf 53330676293663) (lf 15906480325) (lf 974935) (lf 16913129596))) (node (node (lf 4630585349) (lf 6789194545579406164104) (lf 105181121531399715726917660) (lf 3244349)) (node (lf 11879456905) (lf 64874877435942) (lf 4353900032388126785574) (lf 17046757502)) (node (lf 119309428007063) (lf 125907571875973) (lf 69826438324271) (lf 16107602032)) (node (lf 106113677910169) (lf 53331750395921) (lf 68727664902204) (lf 131956831289446))) (node (node (lf 581639) (lf 8707655931444491223180) (lf 53332690001951) (lf 3211601)) (node (lf 1946361877) (lf 106115288604825) (lf 7584161865) (lf 10469629980)) (node (lf 981871590655615122) (lf 44535120437257) (lf 62129722499121) (lf 123158187999296)) (node (lf 11208532131) (lf 6241804309) (lf 141304359002337) (lf 11208532131))) (node (node (lf 92919001325701) (lf 1450033) (lf 1843297) (lf 3309935)) (node (lf 17044108140563) (lf 17114341559) (lf 7449976939) (lf 11274936360)) (node (lf 2080595991) (lf 1679555) (lf 974947) (lf 16107044931)) (node (lf 99517413499013) (lf 999917878962077846) (lf 3285391) (lf 99517413499013)))) (node (node (node (lf 1204357) (lf 127005875364007) (lf 53332555816989) (lf 3178785)) (node (lf 1187857) (lf 106114751733905) (lf 6913024035) (lf 14362001415)) (node (lf 18143619768341) (lf 1153027619828400288) (lf 139104396091565) (lf 17047060606)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 8523800631) (lf 126458199326806))) (node (node (lf 9463472261) (lf 8560118009301034123400) (lf 139103322218701) (lf 3178821)) (node (lf 7674638256168252833928) (lf 12416639143) (lf 130857454854310) (lf 105563317338136)) (node (lf 119309428007049) (lf 1026932878448541828) (lf 140203907735787) (lf 13087719478)) (node (lf 106113677893785) (lf 62128917192721) (lf 16980484317) (lf 139654889193596))) (node (node (lf 1630343) (lf 1433647) (lf 69825364418591) (lf 3162463)) (node (lf 86321931657363) (lf 864792845495894168) (lf 128108608659657) (lf 15302098972)) (node (lf 33537050976269) (lf 468418346611146760) (lf 132507192107241) (lf 139650862661696)) (node (lf 160531180961796) (lf 6174572564) (lf 141304224686305) (lf 160531180961796))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 53332555735073) (lf 3219847)) (node (lf 47832447000599) (lf 1499295) (lf 16040943787) (lf 126455112319016)) (node (lf 1319071) (lf 1925315) (lf 1007699) (lf 17046683715)) (node (lf 8412526037914533249156) (lf 119311441666201) (lf 3211529) (lf 8412526037914533249156)))) (node (node (node (lf 1335431) (lf 8486322024707295297670) (lf 8389402717) (lf 3309867)) (node (lf 5435957257) (lf 8855301943827497287824) (lf 130307766132933) (lf 1867783)) (node (lf 13745371906056) (lf 811075) (lf 139104127393965) (lf 1597620)) (node (lf 53330676293657) (lf 909391) (lf 8523849851) (lf 15302656096))) (node (node (lf 11074117765) (lf 11611234467) (lf 1135030266232520908) (lf 3342663)) (node (lf 10134659219) (lf 101717107974313) (lf 130857387475110) (lf 92369446043676)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 140203907735727) (lf 15302311990)) (node (lf 123708011454621) (lf 132505178579089) (lf 572024230805094494) (lf 123708011454621))) (node (node (lf 22541666230281) (lf 11879702695) (lf 123710025195735) (lf 3342687)) (node (lf 99516339658901) (lf 173727132655644) (lf 128108608430249) (lf 139648446742556)) (node (lf 121506572230805) (lf 128106595147913) (lf 132507192074417) (lf 14362001475)) (node (lf 99517413499043) (lf 531476438915366934) (lf 1157564759124345024) (lf 99517413499043))) (node (node (lf 86321394720901) (lf 11216124826914795094032) (lf 53332488618016) (lf 11274616839)) (node (lf 84023517438318590189256710) (lf 1144019870683611294) (lf 68727060930637) (lf 1474732)) (node (lf 1302679) (lf 6241787981) (lf 679987) (lf 126457259802696)) (node (lf 56627600613411) (lf 123159866572952) (lf 3211535) (lf 56627600613411)))) (node (node (node (lf 873787397950718084) (lf 468396903785332744) (lf 8389369933) (lf 3309873)) (node (lf 9731940489) (lf 101167217803412) (lf 1892455) (lf 16107233392)) (node (lf 101715094462613) (lf 5167980613) (lf 62129856929839) (lf 14362771542)) (node (lf 87046201075363972919820304) (lf 1712209) (lf 8523833435) (lf 15436906598))) (node (node (lf 7231862348606289805445) (lf 97318390243469) (lf 1826911) (lf 3260747)) (node (lf 1220629) (lf 101717107875993) (lf 62129454243881) (lf 105563585773596)) (node (lf 10671595675) (lf 8486430125394151096454) (lf 1974385) (lf 13087801408)) (node (lf 123708011454609) (lf 132506252353681) (lf 69826908110942) (lf 123708011454609))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 140202833862815) (lf 3309933)) (node (lf 810733705035423890) (lf 1581215) (lf 132506789159081) (lf 105564391079976)) (node (lf 990878240020267148) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 1867843)) (node (lf 125905692598437) (lf 122060287959238) (lf 3195139) (lf 125905692598437))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 123709890896033) (lf 1474567)) (node (lf 100615985504407) (lf 4362567712) (lf 139104396091627) (lf 1597612)) (node (lf 18144022470681) (lf 7315628109) (lf 1876149) (lf 1867983)) (node (lf 56628540203047) (lf 4501428942933745877018) (lf 3326223) (lf 56628540203047))))) (node (node (node (node (lf 286739) (lf 127005875314855) (lf 1810525) (lf 3277079)) (node (lf 1302673) (lf 106114751766673) (lf 9445746397715736690848) (lf 1597575)) (node (lf 7895918115861830975622) (lf 17248559289) (lf 132507057823949) (lf 15436447846)) (node (lf 18143888220177) (lf 13758931085) (lf 974903) (lf 17046683727))) (node (node (lf 1409392645) (lf 8560118009301034123428) (lf 139103322218715) (lf 3277117)) (node (lf 11879587985) (lf 64874877435926) (lf 131407277777095) (lf 85772107743256)) (node (lf 119307280490633) (lf 1026932878649893058) (lf 69826438291503) (lf 16912908412)) (node (lf 123705863954585) (lf 62128917192777) (lf 68727664771132) (lf 138553901154406))) (node (node (lf 1122439) (lf 1062946280693907596) (lf 69825498701855) (lf 3342673)) (node (lf 1677893637) (lf 864792845495992488) (lf 7584161833) (lf 13892812828)) (node (lf 1286173) (lf 468418346611163204) (lf 508967238281003056) (lf 15302393920)) (node (lf 11476983971) (lf 6174687300) (lf 141304358904033) (lf 11476983971))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 53332690051153) (lf 3342703)) (node (lf 30238247673875) (lf 17114341551) (lf 4501501009324950700074) (lf 117659019165736)) (node (lf 6375596059) (lf 1794253) (lf 974931) (lf 16107724912)) (node (lf 125906229502117) (lf 122060220711062) (lf 3326211) (lf 125906229502117)))) (node (node (node (lf 1335429) (lf 6715398561535624495238) (lf 8389369947) (lf 3178789)) (node (lf 1140957193) (lf 132504104607913) (lf 7181459491) (lf 14362402902)) (node (lf 13745439023113) (lf 565315) (lf 132507057627309) (lf 12215287862)) (node (lf 53330676293661) (lf 663631) (lf 7986798679) (lf 131955757547606))) (node (node (lf 10000343173) (lf 8560118009301034107016) (lf 123709890863261) (lf 3211591)) (node (lf 1204243) (lf 12416639127) (lf 1071984270166769830) (lf 13087473688)) (node (lf 6789122479188201341064) (lf 1630279) (lf 132507192090799) (lf 109963377180726)) (node (lf 123705863938201) (lf 101553901283135817486237712) (lf 140754468831452) (lf 123705863938201))) (node (node (lf 1122313) (lf 3288719399) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 99516071190675) (lf 1400987) (lf 128108608659625) (lf 126454307012636)) (node (lf 3394345040695296950284) (lf 128107132035271) (lf 141303419363565) (lf 13422362691)) (node (lf 95119098552483) (lf 1761367) (lf 141304224686273) (lf 95119098552483))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 53332622934096) (lf 10200743943)) (node (lf 47832446984211) (lf 2089143) (lf 130857723322538) (lf 131952670539816)) (node (lf 10671579287) (lf 1925339) (lf 1007667) (lf 17047249022)) (node (lf 8412526040113757855876) (lf 123709622395033) (lf 3227913) (lf 8412526040113757855876)))) (node (node (node (lf 1335443) (lf 1384489) (lf 6510321693) (lf 3178801)) (node (lf 3288604689) (lf 3691405347) (lf 15906676933) (lf 1867911)) (node (lf 17593863946248) (lf 1614019) (lf 9298240007368016167116) (lf 13423247432)) (node (lf 53330676293649) (lf 1695943) (lf 8389615723) (lf 126458870415456))) (node (node (lf 13221601413) (lf 129204227498147) (lf 1135030266232520860) (lf 3162443)) (node (lf 10403094675) (lf 101717107974297) (lf 1908841) (lf 11544002588)) (node (lf 7969822190145161576584) (lf 98531217821735768159698950) (lf 140203773485287) (lf 126456051843126)) (node (lf 106113677861009) (lf 132506252353737) (lf 69827176611950) (lf 106113677861009))) (node (node (lf 40134926016521) (lf 1450159) (lf 140202833862875) (lf 3228003)) (node (lf 99516071190661) (lf 173731159187484) (lf 132506789388489) (lf 11544100904)) (node (lf 720662262378037388) (lf 128107668971721) (lf 9445818464107210014928) (lf 14362894422)) (node (lf 125905692565667) (lf 531472590289027094) (lf 1157564759124213952) (lf 125905692565667))) (node (node (lf 95117487743109) (lf 11216124835161333678096) (lf 123710025212121) (lf 11275395112)) (node (lf 84023517546408279781031942) (lf 1581121) (lf 1639371844329750604) (lf 12215222326)) (node (lf 14966579351) (lf 7315529805) (lf 549504032302579762) (lf 138551887888456)) (node (lf 30239724216359) (lf 1794139) (lf 3244303) (lf 30239724216359)))) (node (node (node (lf 1089541) (lf 468400752277372936) (lf 6241755165) (lf 3326257)) (node (lf 10805715085) (lf 1499191) (lf 61029808136231) (lf 16912449543)) (node (lf 119307280507029) (lf 4899512325) (lf 69826572574823) (lf 15033860192)) (node (lf 88521357631641) (lf 53331750395977) (lf 2072701) (lf 16107995248))) (node (node (lf 73735) (lf 130303739076749) (lf 53332690034775) (lf 3293515)) (node (lf 1677893651) (lf 106115288703145) (lf 7047274569) (lf 10469531676)) (node (lf 10537361555) (lf 8486466157489704943750) (lf 62129856946257) (lf 109964048269376)) (node (lf 1335331) (lf 712787) (lf 17114718431) (lf 1335331))) (node (node (lf 79791760605864921497911300) (lf 1433767) (lf 122610245099679) (lf 3211631)) (node (lf 810733704834072708) (lf 2089153) (lf 1049465172316979368) (lf 11274838056)) (node (lf 990879889489035404) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 1867971)) (node (lf 99517145063557) (lf 999917878962077846) (lf 3227907) (lf 99517145063557))) (node (node (lf 918828891648401540) (lf 132503030849705) (lf 9445746397716005191888) (lf 1474695)) (node (lf 118208171548823) (lf 4362469408) (lf 132507057873069) (lf 1409103)) (node (lf 35736342749213) (lf 14027432133) (lf 16913301684) (lf 15435874383)) (node (lf 88859811084653856798556166) (lf 14967087323) (lf 3195157) (lf 88859811084653856798556166))))) (node (node (node (node (lf 9518817198302440767492) (lf 100617059360931) (lf 6510321755) (lf 3326231)) (node (lf 1433745) (lf 132504104607917) (lf 9445746396616225063072) (lf 13422878792)) (node (lf 7896026205551422750854) (lf 17248559281) (lf 132507057823917) (lf 16107536496)) (node (lf 35736342732825) (lf 15906611405) (lf 8523800679) (lf 123159664394326))) (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 123709890977949) (lf 3326269)) (node (lf 14027071633) (lf 531454995955236886) (lf 131407143297191) (lf 11543969816)) (node (lf 119309428007061) (lf 918844288368394372) (lf 110620845065368920025317422) (lf 17047126142)) (node (lf 123708011454623) (lf 53331750363153) (lf 68726725247036) (lf 139653412798566))) (node (node (lf 1237127) (lf 1062944631225090188) (lf 69825364451415) (lf 3178845)) (node (lf 1946329093) (lf 864792845495992472) (lf 7047028777) (lf 117658213859356)) (node (lf 33537051025429) (lf 468414498119122952) (lf 508967238012370992) (lf 126456722931776)) (node (lf 93469629776035) (lf 6174687252) (lf 141304358904001) (lf 93469629776035))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 53332690051105) (lf 3252619)) (node (lf 47830433718291) (lf 17114341535) (lf 16040960235) (lf 123156577386536)) (node (lf 6375596055) (lf 1925325) (lf 974899) (lf 16912449603)) (node (lf 125905692565637) (lf 123709622509769) (lf 3350935) (lf 125905692565637)))) (node (node (node (lf 1597573) (lf 8486285992611741450374) (lf 68725718605853) (lf 3211559)) (node (lf 2214731785) (lf 132503030800529) (lf 13060772241828601151522) (lf 15033171975)) (node (lf 18143619751945) (lf 581699) (lf 139104127590573) (lf 12886376512)) (node (lf 35736342700049) (lf 647239) (lf 7986798647) (lf 138552827412566))) (node (node (lf 11074084997) (lf 163830319898658) (lf 139103322218653) (lf 3227975)) (node (lf 1543675923) (lf 101167352037526) (lf 127558852591782) (lf 15302066200)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 140203907735783) (lf 13893025846)) (node (lf 106113677893777) (lf 132506252353741) (lf 2089087) (lf 106113677893777))) (node (node (lf 22541666164741) (lf 7449485359) (lf 105785658228184424664121374) (lf 3277151)) (node (lf 99516339626131) (lf 1392794) (lf 132506789404873) (lf 131951865233436)) (node (lf 88521223397525) (lf 114912455614601) (lf 132507192107217) (lf 13423370312)) (node (lf 99517145063587) (lf 52232641372183) (lf 141303419248833) (lf 99517145063587))) (node (node (lf 7379454313395251101828) (lf 62125695639569) (lf 53332622934048) (lf 10201653272)) (node (lf 47832447049751) (lf 2089135) (lf 1941613) (lf 138549740404776)) (node (lf 1302683) (lf 1053962173398220994) (lf 811091) (lf 123158724870216)) (node (lf 1368103) (lf 123159866687688) (lf 3326217) (lf 1368103)))) (node (node (node (lf 1597587) (lf 26940786663433) (lf 68725987057741) (lf 3211569)) (node (lf 5436219409) (lf 3691405331) (lf 15906676901) (lf 15435874311)) (node (lf 17593863929864) (lf 1630403) (lf 1957999) (lf 1474639)) (node (lf 87045020344130017658339344) (lf 1827023) (lf 8389615707) (lf 138553498501216))) (node (node (lf 11074183301) (lf 15772000427) (lf 1135028616763637916) (lf 3195211)) (node (lf 10403111059) (lf 106115288719529) (lf 7584161895) (lf 12080873500)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 9372026984762365821102) (lf 138550679928886)) (node (lf 123705863905425) (lf 123709085524113) (lf 69827176611934) (lf 123705863905425))) (node (node (lf 40134926082057) (lf 11745452199) (lf 140202833862871) (lf 3309923)) (node (lf 99516339626117) (lf 1581239) (lf 132506789388457) (lf 12080971816)) (node (lf 990879889489084564) (lf 128107668906121) (lf 9445818464107210014896) (lf 15033172035)) (node (lf 99517413531813) (lf 531476438915268630) (lf 3162371) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 97318524526761) (lf 123709890961617) (lf 1409031)) (node (lf 100615582834835) (lf 35738221944865) (lf 1639378441399517260) (lf 12886310976)) (node (lf 1826975) (lf 6241755205) (lf 2072805) (lf 15033172047)) (node (lf 56628540153895) (lf 6376104027) (lf 3260687) (lf 56628540153895)))) (node (node (node (lf 1409359877) (lf 468400752277356552) (lf 8389369885) (lf 3178813)) (node (lf 14026940557) (lf 30239992635415) (lf 4353927054535982596166) (lf 16912539772)) (node (lf 119307817394327) (lf 11953832472922519257092) (lf 69826572574767) (lf 1867956)) (node (lf 106113677910173) (lf 62127843418185) (lf 68726792364093) (lf 16913301628))) (node (node (lf 188423) (lf 792728653582860428) (lf 69825498701915) (lf 3342667)) (node (lf 1946329107) (lf 106115288703129) (lf 7047274537) (lf 13087506460)) (node (lf 14698127515) (lf 1646665) (lf 62129856946225) (lf 13893107776)) (node (lf 2617548835) (lf 745555) (lf 140754603065566) (lf 2617548835))) (node (node (lf 84122371432581) (lf 16040452263) (lf 9371954918371161129118) (lf 3244399)) (node (lf 810733705035423876) (lf 12953510063) (lf 1080992018976014504) (lf 13087604776)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 15435874371)) (node (lf 125906229469349) (lf 122060287959190) (lf 3252619) (lf 125906229469349))) (node (node (lf 253969) (lf 132504104607919) (lf 8302034753247350751392) (lf 12214255623)) (node (lf 118209782161559) (lf 35738154827808) (lf 130307900350637) (lf 14362706006)) (node (lf 35736342749209) (lf 14832771277) (lf 1040503) (lf 16107823216)) (node (lf 96218610196643) (lf 14832853147) (lf 3326229) (lf 96218610196643))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5e025831688bf012422f433d872a0cf219cc3950671054e1ca81528c531a243144335871e0cd2199c38f06650cc61c78330866b0c3c19a4333861e0cca198c30f06610dbe342836e803300641b7400f801e0dba00bc01706dd006e3b2801a8e571d6400d47138ed2006a356c6ad00351bee395801a8dbf1cec00d46bf8e26006a335c755003519a63b0801a8ccf1afc00d46618eba006a32bc76d0035195636f801a8ca31bec00d464b8e9e006a314c75100350da61b4801a862f0c5c00d436386c6006a18ac3150035179631485e48c4f18a4313461d8c521872304c6290c11181e31486068bff18a42ff45ef8c5217ba1b0c65106c1020e3288082800f198400345f58cce17d2301c6670c0518be333862e8c7b19ac40a45db8cd6176a310c66b0c4117f633585fc8be319a42f845f98cd2192a247c657091d17d632a848e86c318f41b040838bf2020a2f8c5f1010517862fa8082800f178400345e58bca001a3d7c03f108d18de2c887ae89130e4c31b4313862612221bec7f906f91f5601e87d4900b136c42f47e5899a22023e7c317103d14e626b88048a6f01b43f240f1807e03c20fec04103f9123e189848e875b0e341d6431f861a0c7a293c3930a4d11461c88450889b0e44226444f8722113a02ec03d00b9016e01e805a80b300f402c433580860cd2199c04306650cc6021833081eb00fc07a40f3807e03ca193c315064d01be022806e820b011c0824107808e041a081c0470205117e12b87ce84230124108420f8092083a106c0490419084e0248212872f0e5c22f4325862a0c92194c31506510e661cc853688c30e5c230433d862e0cf219cc31706710cee1cc853882a70c5c19d4071808a01c205ac153016905c61cb8170916721242d248b1883e219a457c3bd01d60f4a2fbc5f70105208600388210c0122b61e085748fc311341b087e10c99176e2ed80069157018411148a98b26228a453c51d0b692296262879c846b08d412048a3882616823fac0a50fe9228618c886e8fa30a2413d80888cbb01a43e8463786c2149c31b866b0cb90e261c383890489227e299855a913b164c2d0489b8a0e126244cc44b088e1f8a305c60b01050d06236834107a1225e2da8517096518663308618832f020c0cb860b8be219a430548958a0e2202449c5b50a2e155a448c2850fed223e2b783c687c70cdc1f145f78cc217da446c3cf0945222e27785a08e7315fc39c4889870e10ca443c5830b0a1cc23e8c3b90fa1221603b8154910714342ad432b862a0caa21bc145086d22060ed849890ff03fc1ef41ab835606e421a487d8a2e16d243dc173011118ee2bf863a90f303841e9487787020dfc1ac42df85c20b7c04448758092012c25847738ee6131c25e86ea8ee71dcc370487381fe04d2438c067015521be2d2886d8ad60f12435c3bd07a921a61b6843288730e942a4443588720d9421a48678b261692432c43b07bd218e0e68233047d218611981c690bf0a3c035822a90bb164c2db485980ee216242dc819103621660d4815c8baf19a42eb800690af03ac08945ed8cce17b242ac52f0951214e20c85a490a30af414d463f8c7e0d82427c3a706911fce157825d0fe51226244848b0f85213620983c690970cdc25448498ad60f1a423c0e901ca177a422c43b07c9210e0758591054909e61428279011121060c484728be717cc041483f80f6091a41ec585054520ee20a83c690730ef41e347a781861e9a41bc32d095120d608082ae8e73161439c46398c720d82419c3bd078920c607f83e0905f064c08847a78312015c08b463b8b021e9a2f1c3610bc618ea416c07b04911f5e0d287d690570cdc26584ae8f9b163c3e64829807e010415348278b1207b62c9881083d307a400681ec816b02d41ff814281fb03f41ef482582f20bea13ec27d011118d6148827f011117662ec863506c1208e28e84410ac1208633585da903f0cf426983388f6f164c2d145bb8b16147425d87b68803024404782fc82e305c4200845e8b730ef41e945618b7615842dc481d8ace15b42db481b80ee206617482eb0111205e09e80b8902b18dc1b047c185de1f02409c233059d1fde16c87f6902311042db4803859e05ac401480f84ee0222406c2e505ce0222405c22b038608b2404c41308e5201e1198240900b0a0c0ed822c90070964044422983a208a2400c1d7050608b23ffc205045118c6330863083ff07fc11347fd84020aba3fdc01b0ff30c5418b835c8fef0b6c04447f584aa1fce0b5808886fb0d7c1ae837d06551fc61de83c88fdf0b442d347ed866e12ba3f5c41507951fa60eb87028fcf0b04161870e8fcb136416081df04511f8e04183610be61f8633586368fbf10540c6846e8fbb133425547db887616ca04fc5070512092404f855e8fb3107c2d247d7836e02223b9c4bf0ee51f56041805d0be219a42f445fb8c66179e04185e70bf51f4e20c846e8fa301dc05547cf838a084a3e6c1f705451f2e2c787b68f93064c17d47c78776120a3e2c0770491177e00380830bb619ac2f945dd800e177c2ee47c3800e0d842ee86670c711f0617880888f7f020c13985f10cd218523dec2cd04891eee0d881a101111ee6268820504550dae1b5801a8f6f07dc3dac4a10f6715c415147b181d60f523d7c0ef08861eb61e98573054910f6205843d08dd) (ReplayFast.packedGroup 6 0x54a11ac1d5046926b60e2820e92cf014c02789669357096417949a981c205e409849a7846e0b3a4d2c39b08e523ce07588f289730e9425c83448b671dc42d9878889cb150c27249a38a0216b22a0c28b0a8122ae0ec88aa8fdb134c3f6433980960ce22d9c4b90a3a16ca4d0c10107c9267e1d3819508e5267609e815a93371104423856b07a126660b982ae932f05dc1f2499582e20f924c9c6cb01ae261a024c04700920aba4c8c28100c2076411643b987720d6a4c7c205055d26362c385250b69262e2c9881e925f104c22085930b4211b429e892e9313073c0ee8656930f198406786ca8c3b187431f49858b1617cc22285b68a8301ac11644e58eb21504272498389560d44259432b84120aba016c131005a04d2018c0310655260620f883892ff0db427582cf016e050a3a7c1e103a20c5c25746c58d8a1d3a2d9c32f0b12110424f85690b6512c62698337096125f612c825d038d25ee00b8019062e19ac22b83e507b60fa4081495f90921682205c40b087e11ba207c40f12bd1ffe15d87fe92f30aec07d8134905b0a0c4164977905624ac42549758a0e076c3f28249070b00d41c2832692e705e40884855899221524b8c4570b8a16fa4b7c093011e11c24b6c32f07a125ae06188388e2709c427987128323064408a45df83ea07c42ef49698326104c2374967926e17ca4b2c58f01d60cbc4354963817a03142ed49618812257e2cb85a492b713c44ad495d84d21c4c3f1895b8b2a168a4acc51f0a321f8a078c0af01e1255e1d28470816702cc0814955903e15a424f49538a821d642cc85b490bf0bf42b088470306065428f85190b361f8c42f875906f611b24a4c5991291254631985e70a3e15824a7c3bd07a1253640e82a2929709a417e49498b361f8a474c8e90be50f7607083dc928f166c2d9475987561d622b2c5730aca175a06fc19305f9036e06d800b01bd251620a883892870dd43f1494183ba0daa49fc1d503ce0daa06ec135026606a406e427d851e09f249ec62f0c71030602780c1022d24ee2b685b492730ad415742398472071a49bc295052e176a49ac0eb0551220e14483b3110524ce2c989318b1616da497c589088216ca45ac58907a222d42d9492d850e0c2a495c25f041924a620685a4924f0eac0c8880880fb01f40ae490d8eee2432492c41f1165248e03b815c8a5b14b42ad42cb85960a6a490c15f02ce11ba48fc24f0911146e133851a923b14ac2df491b818a177245ec457117924662098866918323043f1491781d2044248ac26505f1196e10484aa89eb13d41b0865a92270efc1e249118c860eb2487c5230b69243634787570fc5242e0c080e90229242628c85b4920f1b2406780d70d09241602b83489207106c480c4f30b4123fe188830d078919fe414867e91fb22dc46887e291f71de43ad86930fc522f61f38480891b12342ba46158af61c92306c2b1117a0c2a13ac61504e9175e151873b0549072e2eb821f0c1a072a47cc331094523de03c803a91eb15ec3cf41bf843e06fc10e48f3831204421c5c07b0715146e28d854491e3072410f40e3817a038c08847838f06006400780170d011dfe1d784828e0f142c289877f0032003c00b801a8a1f1c1c2d645038a06142c28748ef8b0616e2476c3b509051c1e28586f28a071c1c281870291d7161438648e98c420b5246ec05311b9062e0c5847290bf152442f83ab0be5108e46483c70c8e108a010c21900420872473c0cf01ae19ba472c5db0bba17cc28d863891c7093c2da48e1880e11ba46fc03f007a045246ec18f022d236e1b983710795143e287879c91af064c46b48d9809e045a46bc38d072211c246ac379079519261d0841108d9191e1e383770791108e2f186490845113646485f10bee191c327844d077a1fc41e383770845234e464844c91a30c4418683c8919f15dc3d048cd84d6063c17e48cb82fe059c08848c9877e0fdc1e348c38322230a410c82101e9231e0b085b68337182c0cd48c587260e442d948c380a609bc1d5809890bf15242a283a110bd230628f85b4917f078c14d48bd85c218d245dc4710a82158245cc3bf080e0f1a3b0c54708d2158239fc73f0ec11d3e007874e916f00fc01e8112916b0cb428b84a88ecb0eb42ec86408e5f1c643b24105855e05cc05981048cf31cbc00c800f002e19e2453c25d041d22061cd848290bf146431e48478b12204240fc587114d20562f0862f06651fe628585ac8f9f10fc22287e28edb014c0c881168ed30f041e347658032005c00786708ec3006400b800f0ce91d760fa82a28cc7020c33185268eb30e843f14755865a0f723a8c26d05f91d3e00c80170ccd1cee0fa81f10f5d17ee1c785fb0669041e0b680b7020d1cae03b823e8e2709a427887e28df7164c42e82fb05f216940b083f7089a0254329c5e70ca51b7e11981cd0402071a35fc2cd060e0912356c069077202aa31dc57f0c76082432b469b80c202aa0a0c14106d11a6628384fd00321982314c231046618a40444689848a08fc27e85070032003c0f546878b2222ba00dc69b00351a16348872a8d031a7c389466f8cde1ab233cc6810df519d634186de8ce319f435f466b8d1a19aa334c6990cd1199e33886668cc31a5433046578d46195a32ac6750ca9194633c86508c971a1c3254395872a1f3a1b7c68906dd)) (q (ReplayFast.packedGroup 6 0xcac338402b83d20fbc07f89f5005604ac42c41e987de03fc4fa82eb03d2049c06580d10656012411cc31706d20e5c1f241e98aee0ab40e681e904710ab607f8073009204b440c805f013605540b8813d062e0f92039c577055a19842bb8009103201cc4fb815d03d210a421885ab001e26bc11b89d1048a13b413185170ec21e7242cc85910d307343794859852619c400488190de601cc42c815510d20ffc39783810076079c38f49ff863a0f12105c18308dd00ae1f780ff009227cc157812d0416082401580890526017c338402b810a05bc01549fd8ffe134c1f7406f810a05ac096802f00dd27ee3c485b30d9527e637285b30d6527ce08f89f2852703dc40b42398412071c11c82cd052527de0d4805f00e6057401d843106490a4e149815693eb04a44f9c1a90fe5040608080b902e226824f8c70b13df074c0f1865693db034432849eb909a1e7a4f4c5770d5d279e2bb878893cb034402f81a9025d278e07f80368bf717ec1a449e1870210ca4efc1b50346022247bc0d111ed277613482f893b706a404449d9801e005c00c86609123003c44847b984fa1ee232ec28903521972114c20104511fd603487f4931f01a404447f5835204da01bc2bb131d00b6031802d02661fd401b822293af138c48f49d58b8616fa1cac4b3072a12aa4e9c011001219a2486c4d1121927463ce89cf89861dc24e6c3e70909272e0078017003219aa4e4c2e30e65271e2638770938b02ec08949c38a5e25c24dfc5770f2526d62bb874492f7070c106490d8a5e12aa154c90d0b1e0aa2486c7350b221e2a154c58d0e610a4e1548292847b0aa411e41cd85520732052c2a9014906f615481bc91cb0aa44e6460b8552182a344c2a90d111406154850091230aa44bd427d855209f2306c2a90c19003e154800e802f0aa400b4279855209e2431c2a911210066154801885bf0aa416f47f585521fd23e0c2a90f812036154880c8fa30aa43e847f385521fca42dc2a910b518d6154863490370aa440d47d785521f5a401c2a91005206615488188fef0aa43fb4089855202223ddc2a90f7521460b883de907b109c4a94813842e04521b9c46f06e611c2407c27105f90eae1d5818a8fc313cc2d3477b81ae01e40ad442189e610842d3402b82aa00ac0374719888216e234cc5990b360dd43f0463b92c611322d9c4410fbd07160e2820c8acf10bc2d642ad827a0ab405c44bb832a179a235c1f705410fde0ec89b48557075c42842a98e3215ec3bd4293886210a400c42538f3616cc3c9423d93320ba404441cd846608f40528203102626fc37480a5037a270a052c013046608f405281cd05d6094c3e8850d0489094e11e8233039a0bb42808813137e1e743d08593103e1e6a0e6c0a50026204c119823d137e0a4c15487f504a60734407824702762722154c8630dd10a4e10a8253846608f414981d3047e071c12982108527204c11989ca814b204c119823d137e271c4e18233047a204c00c84fd137e1e74409823d04660b3c09d880f137e029437440a981a60a6a052c1bd1026006411e8233059e04ec4078501137e1c7c27e84bb05ea13bc11982cf027616740e9823f038e0a4c4be80a50152022c10882ed0556174c14d80b504da003400a863b05fa15242a282a9090610ec42e87a0855313841548593113a16dc28f88c706e611ac1fb890c85531a643cc42a18552159c15046998b3a118c209886902ba02ec4af4293847e071c1298292837b27344e282030a0200344098233047a26fc00a871f0e66074c11f8247038e1a64129829301161e7411981d3038e07bc12384ef047e098c349875b037a20f42b3856d052e229415482fd00421684481854502be1034472483d8466074c0e381ef1079270e4e289c2939b204c1198209038e074c4e5c23d0a0216744df857c938b08cc11e8013102626fc44889c5047d27261c381588f630ef43d845638ae2158c15147618ec20bf24e3c9c5048d14064098233047a26fc28089c583a61c7a280c813046608f44df8501048d270e4098233047a26fc3a245018a021e7a101c20310c1203e00988630502203a1a6c34d09560cf24dfc1d5137e091a4e0c9c105f926fe27f89be9383064c354423d8466004c409807b00ee00643fb87c1059e05bc40c82f312fa098411e84ec8a03144c28080188d1309142868688937f144400c49bd8e46207c39044bb8dd21e6c25d879c909f0154427486986ce21a2409c13f10251da605e8768937713ec2d649b98e1a26de2bd8732936b01e412446f58536075c37a49b38e6e15dc39949b1846208fa43dc3250075182e022830b04aa028c43d41998c1606624d5c81d0f9921860e6886082ef0b3c0bb89aa935f08dc27e852909d9254e09f8402871b0e344a948c18b1623020c8c0530321108e468842292eb0a0c4ba485f8882217a4aec27112b9230646288c089cb0e34272444d87221132211c391084523961c988e492cf00f44b349778b12266a4acc39312b11d661c687588f5b16443d645df8082177a2b2c3110ac924d62c8893491330e4444c47cf87221f3a34cc50d0d311fce02487f28e9f13343a7482d8a1a20b2494c4cb12ed22ae2cb8928846b13fc11a4739850222aa2fdc0430bf518ee31d873891cf034c47347078a021c1a2e6c5cd0ff10e560258394867b012c19e41538096) (ReplayFast.packedGroup 6 0x1b3c18c84db0771083e22081790fe611bc045841508821af436188230b6e158417e83730b32166c292861d04e5006e157825d00920fac4f9812d01960344335866905d60224411801b0cba1942080c02b0242083c08080bb07de03fc0a9870b072e0f1a385c56b0f7112862da898d0a421f3a149c5690b621282080c12105760fbc07f82af040200ac0a98101041e19c4031812d02f20a4c1cbc41503d10a4e422846e841f0fbc07f81530576083c06580d100920abc100836907ca0bac1cb420f87de054c0b8c0ff0576012415789f304ba04b4033899701110486107874b0f3204840b88791077a15e43d5884d01760a4c369818d05a20bea149c2b505361c2c14989ee841f083c3a181210af21d242c981710fa5083e107802b024215e43cb883f10ce107c36480d3080a1a4442d8700907f1e5c38082d10d920294430420f910a00ac09082b5107e1bbc0b886e512320b44359820f0da9229e197899a82e304840158170910b00ac41f888508820f3414e810913361a2c47788270c661e92442c83f024200ac442891902e21e3a442c121056a00ac0b8878f05a21b1c37f80d3014a0a4c4f1829a82e303fc1f5893902a609744d68170907f15e4090481b8a0e20463e882488fb3229c157420f88820294174820f055e03842dc47d390221d023dcc8450b6d0486090871c8ea70be417d826b03310486090802b0e4e1c943a988270e351d4e39280ff07d6054c422885c86230c3c188875308820f423c2c99f08de11b42db856103060e742928948824304844da41eb833a0552090c71d0e4e048407f80e113e21c6a090c9bf119e04840f589f9024200ac084876a87af00fc02183d68ed71c6c345899b0e421104477829d0c670e3c18783bd0882208c42385610b32166c29286330e0f0e3c17e83730e0e099419784888c67060c0ca86ec83d704841f7833f00560a7408481eb014a1b54345893d0dfe211c4bb8441077a16642cd838f0ac223bc42f87070306065437685250c651bb64a485f70c8e181407841eb82420fbc01581eb0dd61b9436a88230dda197440c801100121952221c23709d907ae175812107de0cfc01581eb05d21bc449e876b0886110442389770ac215ac2cc859b00860e3c42f870702f2060c0ca812d0176032c06886470cd214943f1476b8dfe1dac220884712ee04b42cc859b00860e3c0bc885f0e0d1dae06589ec8e0f0bf41b9847104d61d92378c045131d07ae01582eb02420fbc09381290de60ba4350893d088625dc2208043071e158428b885f03d60b3411b815702aa10a4218836f103507ae17582cf027e15dc174870709da07ac044885b0cba10c4007801a83d700241b781eb107d1a86008813d110a0222221c78b097e1e2c500826d0a3a1d82104c0a50da9048609082af005609744d683eb02a605c64ca82ce824300ac1f58153024215dc1f286cb08761f7a090c12700560fac0a9812905d60f940b883970852055a015c02b056a012410482051272266407f80f702421ee41ca82610732110c0e789408887081449c812101fe27f2104c209005610f62bd87448473033406a86748413082411c86c90f321a8c01542ff85a21f6211cc239041200ac45886f10f221b4c0c687850ed61a8421e85790f560b4420c87d305fe16942d38473088609ac13285951285214e16888529307260c50482d113e21b1a504c91913071c643c748b18056082411c8579093622c2333c0cd01aa199c34082d10b5522c62698393127a0fbc2d5833f11620b443c784150df922c649e86d10d8e104c37e4239805603fc15a832b07d6082411c46a38af21e5c32bc2d1116108e62bc82388b570bec0c685aa84730ad407f893903de01241758239053615ec0e486e90af6271c10d804d025a05e417d88f505a21b2a11cc0cd01aa08e2104c02b0d46082432b886181a60ad414d82930d0a078c38046578d460824015886101a60ad414d82930cae078c38548618d4600ac4c18860940f038447748618412034c15a829b0526218407089e313e3110447749e38cd6078c37f49838d46082401580ff10c30ad44f980d3025a15e402488190526026c02f815d06c60da421946a3805615e449c80ff0d461e643cb85930b6a145c4c183ee8d4700ac351893901ee0ad406989f105351a8e015893901fe15e41f784d30a2e260a269c5b50ac2164c220878e805700ac15d84d30e961d0c4f186078e82110410286a289a7181c0158691057608144f1870107de0abc430881909a603dc4c88684940b034433846a3908e15ac43c82ae8c0f00ac15d82050c0e1a8c38582af10c2206407b87390cad181e01589e30576081424d829d02120fbc19f806d09a618cc1158277050212bc0258999011100ae387871d09360a74084802b067e0fac38887170e4e181c38d4a0388de0dcc203863c93f715dc4fd4815871e205242fc26d098a217a500c1cd0f1a197440c8011001219aa49ec30f12ee1d4a345c03f008621ac34546fd8882211c4bb883308da16642cd833306e224f2319c6ff0df21bf4303c441077a23bc1e883330c5a18cc3178607140211bc1b984070c7a16644234a01877a060c07888471172191c2cc8638805700ac156872713ef1c9435b89d18832216616888668b57246436842ad8aee1c7a0f4c5770d9500ae39383ef01fe00ac09380cb01a2))) (q (q (ReplayFast.packedGroup 6 0xda052c0e10dd900de3c488a70ee100b638e870f00e60aec00980a5009200b438d803701c21c62052c2ad13ee0ab411480730576004c02482bb0e361104390819d0e2a1bcc03682e9014a0d041ae8a0501f61fd4044435d85761ff41a08a05026508a60398013045227da1a7c205099a1d3c3ff402d840a0aec07f8831106a1ff4016831684530aec2d480cb069d04d603682bb09b208a41af835d06461fec07b8135014e1fca1a7c2bb01fe16a441887fd01a20c5a1a0c0f7019604ca0cec32f020101ce00980730e860d042bc8797033a195c364419d856a034c380829b03c6074c34280f703390d06039871c86570ad407f85a907c20cac08dc0cd00fb035418b407380e6004c03e87490b2616dc21d844110fe1d0203ec9b500e701f4009807302361bac1a782b5019a034c06a834113f10d3e36b811b80e601f4009811b056a033406980d50af20d3c1a0898301c20cac333434f8d9a27443d2434181fe0f841958316823701cc08d8261823e1adc06880cb10d219c208dc11b00e601f44fd80d1019609842bb80cb01a219840de870284c319a40528704823703fc009834f01fe1674039801301a2032c1f083170a02083a039c01300e6046c15a85a90dca15e40f686ee840f0ef41a0883282371b5c039c01300e60ad42d480a108820ad42bc81ed0b721a7c070811a814315ec3c4407380e6004c2d9871b01fe0982039c6b7040e01cc0f6872480e7083c03e83cd0a120c442208013140e0bac0398049014101ce2208073008a04bc0bc837302e20bf43a888470ac2166448f407391ca20640d4812f00d201ca284c2eb002618740708705014a0ba44e98819035227943508668840f1adc00982070e3507ae09d81ea840f0bac07f83e105d2012c04481a9025e026c428815480fb01f406ec65d0e3901f606e850900fa1d0438780bb01a6251435d407d8a12037403e849b002603fc1f0832d02a603fc05d86db097e1a0c24d82af0fb207bc10382eb01121bc409a81a90d76105444784a28a13037403e80130b521d0422085a90e8223bc070850882370bac05040dd8236186c05d807d0026037436780d3072e110436f43978f1e274436340dd893603fc1f08049055e1f64196815303de081c1758015001a0224378813501ba06a41cb86ef13a21aca1cbc4bf0af6128c2b789ea823715e4009849b00fa1b4c30d829d09360e5c08d89f8872f04241cb871a8da703fc1f080490fb20abc0a98015001a081c17580890de215e406e461b80fa004c30d85a90d9e16a424d86d30882266c2dc81ed0dbe0cbc070877502621fd43f946d385361bfc0f181d30fb203dc33546cf8e36209c392461b80fa004c2bc85a90e3611042dc87df01c21adc0cec133026201140ce80a1826604c417480a1011116a607f8509826604c405087f28413025c238407d856a01f4387411b81a2032c104865480fb0ad403e811b002604242d485090d6e098438d45a9856a126c06880cb0ce20294379420f8aee1c0a03ec07d056a1c3a015c02b0e7a229c3a0407d80fa11041de8879041d142622083cd09361f7c3b586b2841f01f44cd832f071e110447783d7079a0c441de8013053a042428486e105d60ba4378884710461584097852502f2186c10784708a13042414e83979336110447783d70c6501f615a871b056a004c07f807d069f1adc130c8650fbd01f61758013093600ac15a80ff0dae12fc1f0832d009604843918397025e01a41a986f1069e019412a82610aba15642ea85090b52142c03e4171887e2382090c51d12a900ae0a988308027004c01581210e9605c43c887990e4e0ef436780bb01a620ec36946cf8242004c39382bb0d9e03dc4c4829a8d9f048400982bb00561d2c0b883ef00da04b4009879902420aec015874b02e21c9c1f7806d0d9e1b4c20a833d0fe6029c2bc87ab05a21c2c450835a8e1713643d046cf85761b3a0b8c79901fe0fac0a9872702e21b4c42287de84a7094c3ce411d81aa1ff434240138026047432ec57b0f25047638e8013823a10f4009411d8026048432e80e101fe03dc08e86ed857627c4361c29b039e0774335465d80261b0c090865d0dda110403682bb0d9e1b1c20a857910b21e3a376c06d05761b3c2bc86df8fbe217436846cf81a627d409646c380260fbc32ec12100560fac0a98171108a19742db85930d7b15e43d2465d8af215841c9885d0ece1a743ba86d1082a1e120b8c0d302e1004e009870e820304041e8461b8b321bb4490815f0822280c4888470820315ac2db401b8c3609ca009c02b0e42006c08083eb13ee1c6c2208a07024201b415d80130022032c096819d072f06a432e401382420fac009806d05760ba41cb8a05025a134e0ce89da872f0ba410082eb01122014269885d0a3a1ea2009c009002619c2080c02b02a60fbc07f88450201047e4e887248203006c42e872480370484080801b008e03dc07d802b07d6038430e811f072d18764f8878a872f1874220806d05760ba404483970f1a12dc28e84410576207c3b0829304c61bfc0f782230dbe0764335461d8576187432ec2e90111187647783970f1a0ee628e8560872f01b426d827d0d5a202c11680330cd5083e04b82fc80370404090802b07d60cf403682bb042a0124157820104ba006c38d87210882083c09680bb0fbe0bac04488230fe2) (ReplayFast.packedGroup 6 0x34c14d86f303ba073c100865084a70b04379419d833a1c3406986f4833b0b043864135874608f40ce88ff026906760a1830d106504d604b820b054604d40c6840b05fa067423941438882050c4a64135854604d4152420b888a082a00dc2fd08e6093c00d419d849a006a0a1c3a3047a11041be819d0c6e266c2b08195065e09440a1828e812f065417e809708e50676220819d04f904d61d18253078e15ac09a85b50c0a09442fb4253874602bc07986010c0a17f42fb80c904a200a412943a387260e442b0438d84ee26c2000c00101b901ce25f80f700e504a609482ce86fb1104498856d0ad616642cd82a30c6e0f442b0847104a212741aec7590a4e122433283a30bcd0d0614b85de867b0c8c24c426192b225242da42078ac216dc2cd8958828715842db851f0c92252209ac3bd078203ca094c16f0285048e06a88be823f04f44d38016823b0cb41ee400180020d7208cc24d049e029649d82a28037025c041838d003501f60e98806800300040a2807d067a15e403ec001055a047a000c32b0026048c000807d0af2029203ec0010246046408483410af601f4220878880fb08f449e885d135620743c7875d0ac20e4c2db859b0b3204a442f8135040d0006091800100cb15ec37440018246046403e83410af604241e6811d04c210ec00080650f3500061e6811d138e1dc4222843b079a000415080e107bd098642e879e800307d413088ff00010d062bc812280cb0cdc1f180e100c900061c881f503e2098400042c583c61982130c46708ca0bf413582170bf5000611e899f000217cc15289370ae627fa091c6d70246046400982c500fa0ab438d8261088223bc4d48340826b104424441238dae0ab408c80130e3e04241e6811d02461bcc39081bd1251048e1e6810902461c54263813482471dcc09143738c0203ca032c2a1054a07bc2b68896805b01940164201819608021a0c4410ea224c42b585990b3624f41e887070ac101f61a0874300fa1b24351871c86830d041aec43d0e1d0d3e0c184ba868301f4114832b023e0cf62d582d111e90cae35b831b8af61b2a129c86d0b6908f601f8041054108a62bc82ac8233004c4dc40a58db21b9437784411265028609d815680fb0374052801300fa02841f786d701a61b5414d8201039a078c32a40a1867e0fac372822904f901f603e843d023101f60528013023201f41f5833f021204a4050407d80fa0fba100c0f9102d01f64db80d3053604242bd89c7079a01f43cd870303c6074c33080d30536078c2bd80f904790466387811904020fac19f849b04fa1c6a100c201098e1c52100c119055a15f409ac67b0e221c5c38a87250b26104c451885d0b6a267c21f84450a2e138c09384f50e460e7418d84c9106e0d12093c5931206256208cc0130212049c19f83eb02520462095c371078904a609a827c823304643c541278ee6004c38683ef079a0424091c07d0e4100064cf89210be617841008603000203ca052c0a50026048c0958129024e0b143808253039a205c34241c3895e12a40e1892a81ef07dc25f89ab08d6158c446407383ee1f344d5846b0f960a5414b81670a4a03cc300860500e6176a052c013058a029407b4209812a082207bc123025604a4093881701ee19d40e686f681ef094c37b40a5814a03dc374425383c615e412942998a2e07bc256427d879a24f44cd8847071e0ccc2cc859b0dfa18b4208863c814b029400982c50af609f2147c931103a15842cc867f0726198a13ec123025604a4093857905321c0c129823d837a08f2129c07902ba055401d83ff13c108f640b8660840323fc2ed893707820a9405783c6814b004c05283cd08820fbc19f82010d2e1d7c3be86eb0e8e1cd449886fd10be15b42cc859b0822158415181f50911080600982c5087a004c0528201045311040ce86d88403042409a419d926215b4151899b093a158209ac44107ae211c4bb881d0ad61f3431983d2814b004c16280a5026715ec3cd40a58026029408c873d07d61d0208cc10902320fac39886e5023b12fc03e41198e5a1b843b9807c814b004c05282c481ef004c2bd82c4814b10f42bd86e900260424260873300fb07dc3e6846b0f96158c2518297103a00fc1c98525061e111407986010c0a24dc039c5f704d60082009c013008b1c9c01bc57b0f4100b6191802b83ce23da009c0450e8601cc15d802d002600ac1958606805701143a1807300261d1c01b806d0055011603982bb00fa011403380a5040a08f2052c07300fa019c01682bb0026029406680f70fe604c2052c01300e601f40368153106200b42bd879300da019c031804502320aec0528669040208f2052c44105760674325811d014a1ff208cc063057619ac3fe81190d8501f60168073002600dc15d827d069e1e4c15d8205065624e4070827d069e1c643c44037806e004c03982bb005a09f4024807d067a04d411487930f1204cc22083b90f3908a609a82bb09b608a41be81dd045901f615d80ff0b5220c43fe807c82671e8c49786bc823b034c3ef86c0806f054c0098073057600b413e8831006e1e543b78787065e21ac070811d026500de00980730576054c4188049005a00dc2bd8252806f0aec13e8037045208b440581dd03be198213ec0cd01ee04ca114c2bb04fa0a3c07d87f312f100de26b879b09ae)) (q (ReplayFast.packedGroup 6 0x94e21d82b3042a268415780e1037e094c13e41bf830e030c088411b8e1209f40eb83d681cf0ef40c380c30fe2044408b864701ce0f3c0118313093d0406095872500ca04ac3d486b10036040439b811b0729047614d81d70e11046e28e84b7024216d42b0856d08760a941e7878f07d20472080c06502561ea4358801b072a0b0408d81bf0ac216d43c784b702020a4c19781ef0eea14dc3cf43958f4a1c240eb82c104060a6c06a80cd0d0106fe28b851d0f4a08141ca412b837e1c8c0df812a8817164c2da801b08c6102c17c824f0df5102e2c9885d0b6a0be417d844b081506fe2c98065037e231442e85b51206145c28c851f06a2108c06284430e2226f423381ef040a1c3415082a3052a1eba233c7dd0e3d110e03281bf0b26207c42e89030b6a146428f8351118a108c05d8443042a15ec2c988c510ba240c2da85190a3e0d4421180c5103e1ccc11e875b0b62103422485a10be614fc49b82fd02160a92226c57b0e05110e10a82b30536075c0e787050cee1be41028899106a1bfa211c8cb119223f21a8c18f101d094e0e783d6837f01940df801b0cae164c2da851704a61adc37981ad039a10f425d8405084e10b42d0872f09de110a129c657058215ec05441bf88461aa2050c0a104a506f62da85b70a3e1132032c065033323d4392406580ca05860958722824f05842db406580ca06642c985af05ea174c00d826d098a23143a885b50b6e0be40bc843b0bf6167c47f84670a3e063c0bf826d080e049c464810f037e258a0ccc19900cb019436b41998b2617542d782f50ba6006c1368199098a0bfc2da85b705fa145c21d81790bf613bc2bd86a90e421bcc35b81bd087a12ec213842d08861cba1a6c5ef097506662ea859305fe09b445288c50b5e0bd42e9801b08c616d42db82fd0a2e147c21d8179118e1a4c3cd8199080208740f784b30956137c1a88337069a12122fdc89d0a92101444044f78cb213da2eac5d50c2a17544c5857b0e4517be216872e8bab1e7c4c5879c8b73144427f872e823b048408e82a48b6314644ac863d01d2183c2d882a4880f05fc20345138856144c2d645b380be02aa2d8c2a1052a07f22d5c1b1100516a64ce807b023d15a616681548a1319f416886b7039a06b421e84bb084e10b41fc872f0ce208dc03c868902aa04ec3e840918da2033c04845018f76056225dc1cd02ba055c03c813d0ce1128609e83f902ad123602b821c88cf00f4020821c88cb01dc40143f9884e10b408f4161922a0bec0b08752820315a41fc8100887b032c50244118b2616d207dc3ed0fae04c409b80fb0de1046e1f480ff0b5210443fe811a88230fa441843f98b62127a054c6cb01521c0a0eec3bd12d904e61fc83c10271073e20881d7039e077432844118daa078c0e986548817025412787be880f063c2f943ef81c2205a00dc01b0e3a15ec00d87928123024436843e18af223d200dc5af05ea006a1eec6cb0e0607344c34391818a2362130c1e71035037e283855e8037000411483ef0036037a095c57b0f39024606b868080370854211819311be02442c984130b6e10fc1c888ff003502460c988df042a1d9c3c0812b05f61054208840707c2211c2db82fd04c211141ee8091022e045406280bd0786102c16a43a380ae131c10f40df800208a42ea83ef0846064c46f83a301be105442c812a87471bbc36e86e30b26104c2db843f0035037e21e80df04ca09ac13187c90326237c1d183e10b6a16dc28b84450bee189416a846708ca1d8a233c4130b6e16d406f826504d6064c46f88a309c61f3c1ba847288cb104c45184ef134a156a1f0c5930ece04ac20883e0887b064c46f843d0dde1b743718593114616dc279843f04c110f60c98750884715ec35743ef8d521c9433d87110e2e064c2c98413114606741f782150037082c00d43ef8d52064c392819d10ba164c388867b0dae11cc1ba8751012e16d44e084a113ad04d62b6856b04fa0a8c32381350ac10e5e08b839707950f761d183ee87431acc36a81cd019e035c32a4171926e175a095c19302e20e8c47f847302560e84130412b832605c41d188ff0256082c239809701861fac46d811706860f72095c19308e6082c04b82fd07460bec09585b5049e23a2095c8ff0ad604ac1f0440b8c46189430185dd0bc603d414a848c87df0f8447187be87c713542ac43e18b32166c16a86270c7d0f761d686430c8218f42f88599121d098617e827104c10e5e011837d879611cc08b809311b60d0c1d6805d0bde1912179c81905121f12130c94b05fa098422288ba8037006c2da427d8ad6166421142538d42057403c866e833b166c21f85b6800300040224013802621aa0a1c0550bbd004e31683328003004c0a1874300021e5c32b86c90e3a0b0406983b90e01050e00989be826b09444a440138452000400981350fce1c3c37b81d70536033406a867504660b3c4be816f05e504d60ce8135033a094c49e8143072e1c6c16080d30536075c37f4253833a094c13e82c106f9067639487370b26067442986b8826b0f7420a82150212195c09a87250ae60b040eb83d7078d0f7632b870887af02ec14d43b983ae0a6a054c1d701510df613e81d706370a6c147c0d3063509f610a81090e4a1adc20981350ae608040e683c50ce20c64031802b0e3d094e35a86f304a6) (ReplayFast.packedGroup 6 0x103420d824f09c6040447e4127803623d4004857f05f605fc17c80950b26219c3db85b5081a106c12784e30af623ea080c0bb01ef1adc067c4bb0de501c646285930f01006e107857f0036039c038857703d203ec3ce4071801201960c382fa801305dc2bc810100120b443cf400982ee15e400481010e05002600481010d9500262bf806502ee006c00484fd0a1a01c40e6869f01221e0c213813f00f501c628684fd020201c409f89d880e313bc44e8405039a05dc08080ce801315fc03280710afe006c1fc81cd02ee04040e281770afe006c07b80d700f209ac00440f78afe006c1fc81cd02021982038c1cd0afe01940bb810101ee01c4093813f027604f400481cf0caa20b414182410f8a08dc1b78628824f0734067c57f00361dec33080118022033c4ce8465094103de0e6869f012201ec09d813d00121a0203dc15b08ca055a038c59302ee04042bf801b021221742da843b0a2e01ec45b812700e2254c07b80cf0b5103de3bd81cd0cd226bc07b877b042a053c1678077039a0c5c1188819041a12ca0a7c1590362068431487d1048901c62bf85930b6a145c0e6801b027e04ec09e80090cd226bc03880f786de21d411184cf065101c609d8009027a04fc2bf85930b6a145c42e843b042a1f4407b814f02a2091431483bb0156156423f835700e101ee2bf885d0876254c05d81cd02ee0404102815b0ef601ec08f8660840b040409e81cd02ee071609d80090cc103de0e6813d0276002418b857f0b2616d428b885d08761f441b1836b038a091403b80891032097433c810309660f9433480f71395071611881c50c510026004807903c620420bbc57f0036039c0bb80c302ca1c8c37985cb0a16143c2898405084a1cbc424823710fa13b20bbc1010afe006c07381770a0608142e5879c840b159c3654177820215f2093c57f0b2616d442e898d0a420812080c57f003616bc17a857700ca15ec3798165024e034c36b81db02021ada0b2c2d10e49049e2bf857700ca15ec379801b0b5e0bd409385930d6e19ec0e6816502021c540bb84c90e42263442e85b50a42081405d82070ce201e408e813b04d706840aa42078cfa04f41fc85ab097508162bf8593118a006c23188dd119617dc211864f083620e4469417780ae131c283857f11360c641a5834707360cb42da85170ab2098c10e81ef093a12b43904101839a19f428384d511360c8c1908671023e04f41fc82f3020105962bb857b0de6049c35b81cd0e2219f42bf8593118a0194283801b0392079c338813d07f205942da851702ee1c5426380570746086c13582f70722045c08a80bb0e7612ec13e870c82ef0ed41f14165847609ec28041278aee1852069c6d70de6135c28381db050609241c2889a80e701042bd86a88083049c02086e90d5e02a438f40418afe1a4c3bc80410e661d6c039879b05321abc09386cb035a039c3ce871f01a61c0c0e689af0942198403c815d084e10b44ec41278cae05943cf410182ee254a07dc5cb040d02862bc87228093103448940418e3e15e410280a10afe040414c846300921c9438b867b0cfa1adc09386f3008214240e6842d07f20aec085867105d203ec03181d900f221ea024c0490141049e2c9857f01ce049c20540a18d520a4c35286b10b2615fc08082990d4e073447382e905d60c4c3e887bb0112028403b840502aa222c3de43138022002433742af80b6087a14cc57f0035012615a80488527195c35840418e4a0b4437986b7035a073402041f985460a940fd81f90f5d09f617487ba84c31104343425780f61402129c0770ad21caa111c3af0a1a0e2a0fac0eb03ea0a6415042078a16159a0a1c0510285012647a857b0092195c2bf801b0d96034c0d6829b040e1c0a024c6b1009215fc00d86570d4a1a9c0e688e70536078c175881905d219bc0d886a0840f073425082c4840b08142c9879e840b0bfc3cf41f58b1624ec42141dd87ce054a0e2c7bb124506f62bf806481cf15fc07341658af21c7a0b1c51f03ea029209ac16502c6207415240e78a76039a050c1cd014104ae1c9835c81ef162407b406f82e601ba054c2c1015104760048260823716340ee410f80862052085c0d30879041612b81c4808310f425d403d807a0104339826d098a0872073c22900cb04ac08087a90f021d9c34e80650e4a0d440738737023a046c062810501d6210c3d6856d126e112c2da851f0be5041634e87670f02047408d80c5026a0d4408280e90216252c47441058d3a1d9c3c08351020a047408d80c5042a0a8415281ef052a24dc087860f04d207f209ac2fb13ba101c0858121926e0a9208ec3510036118c0c380c3037e252c07580e90bee193c46985b7040e1074424411b86a2006c231811b02fe245a08dc1350379041628e84b7103e1ed42b6856b03f607e415287af01d20314323894881cf019409587a90202042415980e70f4a081415780e10236043c1e681050239043e17e817f0f4a0d443c087670d3a006c3c781210b6e158410389510ad6145c323833509621f740878775139e0e7c1a441218f1e1e943c0876708c61fb43ba84c3024216d42a286990a8d04863d285170fba1e7a08dc2630e12075c111829b009a2712073c065056604ac3d481010f021a7400d84630a3a12dc40f85610242166c149832d03de094c3c780e70235)))) (q (q (q (ReplayFast.packedGroup 6 0x2600880090e4e0024008803680370acc1dc401185da004401c801b030e07a200dc0390022018402e806505fa006c061870d00961c7200dc2fd04d20d4400d86b880cb017401c80610de6004439185c10a1615dc2d684050d96030c33e871d0f82022c08f839680bb0bd40848061058e00e4008857700ba1d4417e82630d96030c0df81170e1a1b5c07080eb009a1c6c22b81a113aa0f9425384a50455017603080110de6170c289859d0e46017428783cd12e210940d8404b84e209a43a88009027601c408880e901d6053a01cc0110072064c4df80110b8610bc2bb804b0e06144c4d189d880730184008859d05fa01941a882690de626cc0a280110036170c21785770a26268c02589d8803701c42c288df0b3a006c388871d05aa188c31285f701d2038c1528039105d019603087230022018403285c101f61fe4202843108521c74397846f08762472032c20f002101862bc801080730a5448d40118022066400d82d10655004600880390e3a018436b82ed02e1018600881730073004439286f3039a15f433e82ed0096018409386710dae01e401c81e702a608fc12387c10146125401d404b88aa20f2008c2ed002215ec226804b0f3e15ec17782f10e6607340a282f5021204ec03880650596078c03d8193082625a417e88ff012e11cc21d8091027a02e407082a1105e04540628217024102460c981090206073c18b839107ca0914335407b839a1b9c34283ef0d420a840bc881305f9019605d8907074221343b6819307221592025c44d039a00442bd81450036002410a81d705de0bc4025869f0e6e1e5c16a80910112064c312861f01160a043e2872b0c3217e427482cd00f60bf42028889070e11bc1fa85150a7609cc040824d126a1142025c57b0e660bc417781d7042a07342bd81450b0a04ec038818f038a064c209896905fa025c47f84730876098c0ad80c502420384075804b011201dc3e2872b09de0b344518065017215ac44483c506d20c64023404b80960f9434641c585e20bbc3ab86910112022c14087c50e5613bc27482cd00ca10141c3895f0b421454062856d03f20a8c3ca81ef1219063e05d89070326056c17e417f8ae60a8a008c17f089a0bb400881cd0af60bd4084818f058a0b2a0c7c57b028a035c1ee417f889a075c2bd817f05de0bc434a818e8343115c0ee418f81121eec140825282ff07342bd8145132505c60c987510e4a104c38887170cf604243868585138223341c8847304ca15940b883c50c8617cc1b883ad00ae242a08fc7170e1a0e4408f41738e3a0854392841303261bcc0e687110cfa19ec17a810905de0bb43e082c70e1a022c1408077138211cc0ad80bb018a048407088170ce2076402389910e720fdc395849304260e0c27484d10a2904862c282a1054a0484126856d0c2e228c2a1827282b7104c23983cb12be045c011854306f9054e33e8231046e1eec1a64039803a02ec01c87110e2e19ec00d870d0b0a23742eb856502e20a5c14a83c70c8e1794202840d0b3e18fc270872f04461c8c3a884c50a36101a093c1cd0cfa0184338807903b20e343dd87c103b201e414087c50d361cac27483b10e5d047e2b283c680cb056c04e815680c304f41fc811f05de095a023c06103b200ea00dc01b00121c9c00d8009006d006e176801b008e049c0a985790cf61c5c38880650e19054e34e87810ece1cdc032c0650419017609383bd110e0bd4084805d0af20b1c38680eb02a61c84297822f13a9054e075867d054211ac4b281ef0dae1c5440287c080bb17141de88870e6e03ac0a980c500ba1e94297822f0b7d0176075869f0ece1e0434e82a108d604844b281fb0bd6101c3e0805d0229054e07585c5021222bc21d8839080a25cc103410184520662023c01b110e1f24004806505f606840bf818f0af60be4455826b0f12006e00d8047055a1c92023c01b00ca0bb40d0401b85da15ec2bc879f008e15ec17d82f9115605fc0c7879d12b6006c13488fa808f15ec080857b1386019402341018f921e4a023c971008e20940e240478a66115c2e283cd02a60f94023817301120404365424f818626020eec3e503ba0f7a102c5910f6107162e283b508ae27320d0c24f034208140e241a185f605fc0d0424f8f921c72102c6b70e1a0bec0c7817f02f222ac17c85c508c600242c282050e36093c21688bc83430be4386823d0e2e1c440d08722838b118c00481c506721c6c12e8855110e0bec17c88ab02fe063c135c2050e6507160e286b684bb0aa438d87210e2a0cbc3d8870c838b171422b82fb02f20714127c457079a20f44b881b185e206c202ec08b00b9091607588430c6e0a840c88340802304f41fc8010845f10ec1e9420d81d623bc42182a105f60be414a824d02fe063c0c9863b080d081e47683f1090108161e6868b01d61ec434382a1071e113c1268652838b10b43bf41018f761f1c2138101036314ac44841a1803622ac4ae4177877e0f1a0a8c6d1085a1e5a0a7c0830c2617dc32785e10bda045c45c814f08a208bc4ab800300b9053e2fb864f1172045c468845108e2255c3ea8023079215ac2b784e482771a3c0c988de824f279c3c741018f7610b43e3407191ae1dda00dc41b0fc1002600d81270e4a049c004857f05f605fc0c3817905f2025400d80710b26219c3db85b5080a) (ReplayFast.packedGroup 6 0x10f446940f581ea099c302848b03e618c447c434591360942188c4f308150bae00486a8850f0a1c12842e984fa1a22165c43f128d06560c1819507d50aee1b58434854f0b2c12842938e1a000c38d4261881a0a9a0c0c18104c109d61c581b9026d04ae0d3839f072e0d8c095426181d204d42228168808300240204251889a1bca00fc01f004e086a11ec5850b6908e614b88ac83fb07f4204420986e20a4a0fec41b11a905ee1bc8375069505b62e382e5034e0e8207fc16d080500de26d803680cf0d741c883a0806f01b41c5835e803705ec15d80ff0ffa0b5c01b80670472006c37b4067806e0b5c38740378212019c2bd804105da00da033c2bb02120bb417482eb0112019c37987270082039c29c872282f70bb416b87410f2204240bd871a838b0de41ba8344834b06dc0d280888337104c1e2412b86de022208ac0cb05320bbc17881a90d4103be1b882708107066c08a407f86d6155202ec62f07c901661f482748007098422083cd0b0a08f418887ad108e158440e80ef01da15ac2cd85990a2e0a8c1e881ef04a20cb424e81c5025612d4236807f07d2020c02e84230bd218441bb834b0286016400181fc80ff11042c288470b3608f41e683110ac216643d680ef103a0a8c128856b07a21274095846d03de145c19681c5096a209c03f820912de0d2c1bb8489080e13dc2a4407f80fe11041e68311108e1584104856b0b3616641e8812b066611b4316862f07e6197c1bd85490a4d08262208208822704441ce8112887b0fe4327443586a20c9a048c0530121085e10b855885170a2c138415b866e24b2000c15b01fe00043f943c59156169443785a70b2a0de420443c3871a0f0a116c35d04590f0e1b5835707860b941e280dc88670ce40d0443186ca0db428a4173857e05ca217c57f10b910b613e855a834f069c0dd808886bf0dac1af442b80d6089a214c1bb04e10eee03482a8877306cc163403186d607a41c6821307720eec1cb835f10ee00c21dcc3370376069c1dc439d811e066a06fc39d01bd008e1ce802281f70e7407d4427873a1d92032c39d00c910961ce87c282870e740a14423873a25221a7c39d069d10761ce8752832f0e740cb4415873a259a207c39d130910361ce85de83370e740cd440b873a1f8a204c39d09e90d861ce8360880f0e742ec43f9873a178a1f9c39d0c790fbe1ce863e87db0e742f343eb873a17ca041c39d01050fa61ce85f087cf0e7439d43e5873a18e21f1c39d0bc10f5e1ce871287a70e743d743cf86a20e5a1e4c1bb05510a7e2b8829f0945077e0ef87e8878b069c04443c386de06ec06e439d873a1de21ddc213071a0d621cec57b0e2d029e1cf80a707390ee6044827304221572032c2d100c9008e0c4802280bb164402e41638b16058a09ac58b026900060438000876f135c44a43b588c617421d8c46307e50ebe2318432875b118c21a40dd890a03721d1c47f01b90e8624180dc873f120406e439d88fa03721cbc48701b906de0db80dc837706ec06e41a5834a03720d3c1a701b90e5622980dc8727109c06e4391884a03720dcc1b901b90e3e1f480dc871b0f9c06e438b87da03721c1c47b01b90df623b80dc86e30eec06e436f876e03721b5c3b501b90da622c80dc86c7116c06e435d88aa03721abc45701b90d461d780dc869b10b406e4343885603721a0c5c501b906b60d680dc867b10bc06e433b88ea037219bc5cf01b90ca623c80dc862b172c06e43138b9203720d9c1b301b90c3e10981b085e7131c48242df873a105c23942d5857e048a13bc28104ee0222123c23709fe091a116c18f0b7d068e43e822c82e7054c07181a304f104a600a8233039a04a20a9c17302a5024e0b98092800305cc00042cd82e6134a071c17301c50b2e0b9893e858f05cc306414182e6050213cc17304f10b160b98314856705cc1b442ad82e60d8a154c17305bd0a660b987c0852705cc406427d82e61f42139c1730c6909c60b987f6811305cc044426b8826169a133c03f1041097622288c708dd07d6004866e8023126c008413383ea04ca0e1c1c3026509664d781328407080c099425792ea04ca129c84b026509164948132845f22d4099422d8cb604ca115c7e50265088e4158132842f129c0994213866e04ca108c5310265083e29a8132841b14a40994207899a04ca0fdc49b09b907e6265813283d3133c09941dd8936117a0ecc49b0421075e24d8212839f12cc09941c5895a04ca0dfc4ab026506c62578132834312a4099418f8a5e04ca0c3c49b067505f6264813282ef10340bb417b8af601020b9c67d0af61a52098c60b026105c603682c30459056e1f5887282a7218c185409381260c2a0a7c2d7059104ce099872081bf0b4406f413b8b2e10242d0402f805e02aa093c40509de2272090c0e902f60442049c2db0c69008e20a85850186045c08887eb1172212423781210686024c074802306e20c7c31585f90be21764487845082431054420411f89f21414007403983ee158c01c410f878615d2081c4d9067903ee133826f0bed038e18581b50fed009601280af0bb9037e2108064812309bc10e407b84b213b2038c4c10919019620782f905f605f44ae4061818623ca02ec3d307a203bc087404b89ae037a000c1b713be000201cc583065e12f42514011861e0c343a684b90ebd)) (q (ReplayFast.packedGroup 6 0x6e00d871e803b0bbc022401b825e006c2bf822d11d5006e2ce800900360b4419586a9039a042c016867100f200a40f58043003a0fd4024813b063213bc0b78081037a011438f802b05de017c0444081839a042c03c81eb04620b3405880ce80871654451871f09e204740b0402d8d520cac10081150e3607b4022402980361c7c168832b00121aa40e6810b00f200b40f58715023a0b7c0b082f709e60b8a00ec01b05a20cac00486a9039a042c33d841311fe0fbc2ff80290ce201e40f5804304960074166815c808701e404b834f07da11cc17e820b0736098c02282ef059a16cc044401d80360b4419581cd0012104c47f83ef0bfe00a433883f30c9a17ac354810b0b3a02041258043016200740b080af08d900a6354832b015a0804014871a81630b3403c81eb02aa022413e813f076616ca057c0090826039c0228451107200a417680b1015e0eea00ec01b05ee0b4419580090d52073408582cd019e104c04b859d073611a42178045022a19c400e807903d60554044813f00be16cc1d7828905020e040b086d7007613141d281c9055d010e20988ff012e11cc17e826504d20584213833f01a500f6209886f06f223fc13684088037104c00485a512c209ac437856d0b2a22cc186837905f60be41f981830c020654078819b008619b433f886b003600f4204419b83060f5c0cd419590520a8c126819483bb07741214209868201120e3c357008905be13b83f6824715e416182d70246077c128866102de080a0ddc57f0b0a2724022416f82de04a414581b7886201f20b7c23305b207640e3416d82ba0caa071c2bf01c500c619b803082af055c1954151871a0e5406e414f866e0f24163412f8aee1c92009c337049e0cac1dc8013137104ae00180a50f1103f62bc879e814f04fc195406987821d22033c31500ce0e441e240678aee01a40338045010f01043a2407b897e1ba2034c07b010e0c5427d85790aee16b40958287014e0c2c0a789e900d20df41c5855b0abe07ec10640b5871e0da407e4069814e09c416d83710ab6157c10684eb12fe07ec1678069016a04ba0a7c109029d04ae146831509f616b4053830b01de156c2af84eb04420dea053c1a7070614b2043c315067a26ea03dc4410686102a033c39f0256029c04381b90af201ec18a806702de0c54053816d06c609cc2de855a825708240534087814e082404380a700f60c540db81a700ce110c0b6839706ae0fc2043c36b062a029c0db81a700ce0f0c4f4808702560cec205412b814e01ec2ce816d080a05444b58420810f0c54053836b036e021c09541b784fe227a095c089034e0dd2043c0a7062a0dac2bc807b010e06ec095806702df0d0c39740a7862a05bc1cf80a7068615dc1a883cf036e069415541b78a6609542ad40a780f611040b7831506ba0e44053829882df0e7c18a816f067616b20b7c07b062a06dc1a8837106fa15dc2df8533011205bc20189d8836f26d414c831500f600244f481b70742019c221c343088315e4397407b862a14ac2df84fb0a560c541b181db06c613ec1b8807b011110861c8834313950ba644e8748846308c4174422d85da01120ffc22d008906b60d6832a8117022c1384065884201920e8c1d103fd10060e6832a843b06c427641b383660caa0b8c28b02e103ce2ca84f11145016e0fb84bf004208743e689370c0217ac14b846b00120bf4200815f00b600e4079443d8b261f6a16ec2dd0089038e14380e287670ecc1d743c180121ac2007c019001d03d649080f4817f0f0405f83c683eb07940ef86e8801f005c00781f486f7154c2a5824085570dec3a24251855609420b8c17104a10ba61748250887316e41284115822a09420b9c17304a1091e12382508247048c12842d585aa0942094c12904a109de13b82508407080c128425984b209420a9c15304a1095e12b82508097012c1284047808e09421dbc3b704a110d64d3825087ef0fdc128411d823a0942016c02d04a100ae0158250839b07341284235846a094213cc27904a110b635f825087130e2412844239002094203ac07504a108ee11d825085130a24128427b84f6094220dc4ff04a101e603c8250846708cc12842438486094214fc51104a10906120825084930924128428589fa09420e9c1d304a1079e0f3825085030a04128428385060942102c28504a1013e3e6846b01c21d5414f401381d6210c4358295052e0ccc009862d10ae013c2ed4133840a0cb4099407d80fa0942115c22b04a101de03b8250846308c412842ab819a0aaa11fc23f04a1065e21f859b0afe16da04ac5991211023e0cb808f012a087213ec27d04a1105e1b584d50abd10360dc82bf02b7056c1284237897e1f2a0d8c23704a1029610981b104a607bc28b80a48817173412843e9910609420f1c1e304a1027e04f825087a3141c12840c986d603221e2c7f904a10eee152870c873f142c12841db885a0942069c0d30e3d05c626c81db02e107960f28250802703ac4b18012873b0ff406e41d583aa094218bc019001e005c18b437b80121aba1bbc1db04a10ab615682b3075d05461bb834302a10dde3c1833d0d890dd61b180dc85c7130c21c42b987160baa064c1a501b9000615c82e307760002014c839106600a4064435f882e2402133c3a507e6102c31683350692023c40441f382ee) (ReplayFast.packedGroup 6 0x4dc194823b02d9004e00686af051e00ec3a282bf002600ec3a2800d0d5e0a3c15f829b0006048c0378278802706e41c5813104e9003e0228396800700ec3a2800d0d5e1034007859300761d1400686af057e0b5c07182710e660c1c18480030f12228c277807d05aa198406680f9025a02e404d842c801f00ec3a2800d0d5e025c0ca82bf036a024a006c03b0e8a0b7401d8745001a0ac43998013057a003c03d86e9138e12d42c2812a802700ec3a2800d057a003c03d82b10e661ba426389c7114a16143ad86930062004c3c4400f804a013c00a803b0e8a003415887330b0a013c2c985b70876104428b802506060c0418280ef0742003c2ad404f80760b743a2402580761d1416e803b0e8a003415887330b0a0af4374875b0d26164c0c08411033a013c3ce809506be25641f2876d0322024446181f10049013e01d8745001a0ac439985850b2616dc21d84110a2e000c3c48301060a0af43748413114613bc271855b0aae0e6c0298355009e07a2029c6e90eb61dc40fd805702f60172025c11900b100f628b82370159005601d8745001a0af437482b10e661e743ad869300be164c481801501d600f200ac1630b0a012c05e80c500c2014c00a808280a7014c20a826080c3231c09a81690542025422481f10849012e02588c7022100f62c98585120603a401e885d012a020201ec0e901ca161402f81630b260314086801507d60f4c1f38621126e086c16981c1021e169200ac09104de07c40e5400d801a1ccc01d82d70e89003601e81d3007a003400a810905360364200403d807a1d6c3498061010e0a6a030c03d00c21d6c34980878176264c479802280c300f401d87450eb61a4c13880610276023201ec03b0e8a00f40d980870536074c046c03b0e8a078c138866100ee04740aa4087807a035c1ee403d80761d1401e80e7066e1e743ad869300bf164c20f80c3113a13c4279812102ee0f1c46083ef030a182408b8139011a053201ec03b0e8a0b7401d8745007a0b5c399403d807a00ec3a2800302a600ec3a2875b0d260b640b5802300b704ec044403d80761d140a9803b08521d1201dc2f50076021c116403b80b61e7417a808705560f8400e803d05a202c420080cf04fa022403b812f02aa05b4356811d0cc2078c02f803b005e0c9201ec3e105ea0aac01e86e903ea0b04054829b0176249201ec2f5010e0f8402d801d0e661e74004869305f20bec132803d01a611ac3e6815f0ada0bfc20e40d3841202b412c81ff13b2033c0a2405b85ea021c02d822d0e65016e1f0875b0d26037c20082f5055602a4374826d05fa0bd4043801d019e02241f082ab01521ba413680b10b3a1d6c349817900b601dc0b68155080a029c08e866103c6017c01d8319070220cc1d783250f120e2c0c740b1851e0aaa057c0d3043900f607e841303261abc0c680a90dd20bdc4b085a70b4a165401e401f897e07dc00f80af06621ecc25140af8c5a24dc151405d85e611b419a843f00b901d60d0815b067100be03a838706fe00bc12440a380f203440b640a1822a0b72030c061004501a603b827080cf04ec1384045808a03742ad83fd02060282007c127001d011600784ef080a019c44e806880830024039400f80ce082408d800f015e01141fe813f007e01040a783c08083082400780af023601141fe803f027e01041b5870f01460544202871b12d61aa2022c00f0082139c1c3872e801f08240228285001d028e05881a6801f003c1c389d8801f046c1b58209070e13e426a811f062e006400b855d058a0d641ad838b01460654007411b87a2046c020871e82371dc4104815b0f12049408d843b02e90496104838703fe0492022c3fd0089056e0e38044824b0a144ec4041824a01042778405113a0b72092c06700d30f443cf404180d2049416082b5008101a6273838709de1014033800f027e01a40a786ab0186257a0a7c4ef080a1fba092c125029e060c1e8806709ce0e1c277879f080a169c168813f13b104961e885510a9604940cf81a504be056a0cfc12507a213bc202819f02b7056c155419f8a2e019c108819f015d04962a8854b0a2e13bc2028067024a097c10880af034a067e44e819a824b15442a58125033e06960ef8224833f1034020c3d109de10140338517008202b437482370e65066e37782370e6d049620683d109de1014033812503b202b4020c04105d104960d2854f0a9a152c1c3806703be108c14d828f024a0e7421b415b834e056a0cac0c9016202220bac2090089003e007873e81ff05d407f415980ee05620c7c213038e0f6a03fc1e900fd061e053840283070f443a240ab823a10d2035c06b06de01dc055414587d2022206cc14501b105be0a283ac81b7051406d415582aa0caa0acc159065505761a6832a827f0e4c195413d833e0caa03bc077065501e603c832a81a3034419540d781ae0caa09dc1af065504be0d4832a8197032c195411d827a0caa08ac5af0769044e2d78186821716bc1cc41038b5e1182022c5bf008903c61b1804481cf0c4c02240d3841e0112067c2f100890326173804481630b9402240af8a660112056c18f008902862de8044812f171c022408191a207ca027c58f009d012e45b8112807f0e2c0644025807e0092023c2830095010e03a8046805b0784081402b80ce0282014c35d0089))) (q (q (ReplayFast.packedGroup 6 0x1c3c20f8013001a2274277802c801b19ec388870d01de005c354805f02c10016002801305ba00740d68009027e057407080af0e5d002620080f70146032c3384007815a082404b807e800b0034007800511d61c3c38687250e2a1b5c00481bd0b26131c06689310b6a145c0038027079a10ca013c67b0e2206fc0f782a305420a5c49b816706e5001e0668069065a0682002c00f001a23ac009870d0e4a1c5436b85930cf61c4417a805b0e46001401382d30c4a015c01b806b000e03b415240378b26240c18e8049012a0fe2013c5931206168c4ad88ab06c20fbc01380570bca123c11c4027898e0c7402887f10696009c2a1821e800b131c2c9806105a6188c317833500d201740028239006e17d2030c4c70b26240c0b185a312b622ac1f283ef0c5e0cd411e80690a7a0d2402a893307da059c152829700c101ae14a8297000d01a618e807a80b7033419b8287012e224a007c013001e1c3c3868725057200740de8593035a0dac12c893108760e8c014c13f02ba1cba007c00d002600a40078724802f0cdc1b58287012e157a007c5930dae19ec388870d071606cc17a833f11d6005c38d800f0e4613140b1890300b60b4c31186250c4e18bc199894f088e112c1f780fb09e214642a2405b8b26240c33d8711067e22ac4ad83e50c5e0ccc4a7808b1131003e00782708053003406b870d0d5204cc00b871a801b004c0068028806702b41048074805303c4067803304ee01dc12480e1005204fc0c3401d85d61c3a006c01d001a03240de870e801b004c00e800c806f146411e400d801a00b200ec013006e016c3878009003a1aa2033c28b00d6065201bc01300b60364387800900e606f4078809700da0dac01b8283042e089a02dc01300b60036070813f0019004e03e80130075010e043809a802f100406a401385ba08a4009807d0075004e03e8012802b035c0524013802a019c14983cd002a005c3928593005a0bd42bf870d0e2219ec38a86d70826228c12e8043017e004c391819709e2058c1d583108027131c01682f50afe14ec0668287016e07240e1832d109e012c0098218808715fc0ce804280cf13bc4548084805b03c414580d301cd005e09480d501e20a2c073802d0482021c16281b1002d00560338293002a02040d5816f07fe100403481550196034415940438afe1c9438687110cf61c5436b89190b26131c02182d30c461884313862f066a213c0e2840f00de0fba040c36d012202d41e683f50afe1c9438687110cf61b5c38a84130b262274263825d01121c8c1af808081130db404880b5019a0a1c05b82d901c603e44bd8141037e100c28b843c802b0054033c4ef0085005600a816f07fa019c149405b81e20a2c02d406780ce0db404882c9016a054c1d883df022a0a1c13882db016600ba021c8a90e49005614980fd012e04541b6808d013e02c416c800d002a042c06d83b1034206fc07f82790112010c164810502a6027411f40438406010c159814108060f6405c40fd81fa0a4a07fc45d01fe0f7a05bc0b701a70e1412440b581ae094c069825f016903f6048836d05b2003405a86a90e2a1e9c36b40b581ae094c10980d30216070c0828287048102461b680d901e20a2c073824904820e14129825b021603c41388091060a1502042c0a1016a1e0a007c085066e0dc4148800e8127024c0b0400383a2000a07cc1e7000503c61bb800281df05c400140eb854e000a074c1e50005039e115800281cb105c00140e383aa000a070c43900050376123800281b3081c00140d783f2000a06ac2450005034e1118002819b05f400140c984ae000a016c02d0005011e0238002818b0edc00140bd846a000a05bc345000502d620d80028163125c00140a989aa000a053c3230005028614f8002813f1254001409b8932000a04bc3d10005024e26b80028123027c001408d8922000a043c3210005020e26c80028103058c278826680fb15ec001407b80a20d1a037c5230821017602b85dc80b701a4124405783e20a54151405380f219c2027c51703b500ae0158724809b1504154404584b6044a00ac253002a0c3c12f810a807f04f402d403b80361c3a00ec1ad019e007413b808900ee0dbc4384033803a033c044403184f609f4078803e8007000c38f40258366039c012402f80ee05b40aa80a7023a0ebc1c4802f04660ab2012c30b019209e200ac4e704a50036033800c8027050c10f400d814e0564138400387c200ec3a2800d0d5e000c009859d014205ca009c013001a1abc00a841f01aa033433080bb000600ec3a2859d10721e2405a812904f206da00ac015009a000c00686af00761d1409186e9114a0afc14d81c9002606e43ce81bb043e098c18580e70b26104429f841f0b410056001800d0d5e00ec3a28123057e0a6c0dc81bb04ea04b409b877109be03841c7878906720ef41ea832f05ae070a009c03b0e8a003435781b900061e7415f81bb051e048c14d80130616039c2c9801504ea04b409b84df071e0ca440f816d02ae00cc08380b70346198200ac03b0e8a003435781b9057e004c18580e70006048c37488a5051e0a6c0e4879d0376013416b87330b76104410d851703de06fc0e7835309bd004e001800d0d5e00ec3a281230dd22294147826300260054026803b0e8a0afc478829a802b0a3c15f829b0372) (ReplayFast.packedGroup 5 0x1f4000801c801b1c3c000c07d00020b72003c15b0e3500060008007001a0014007802a801b001c0008011042a0032008c0050b2616043918017000a025c19b870d04e20b6c0088236801f085428e8229001d003616b800c802f025c19b82e1055216d4008c371009d001e00382290021001e00386d680030b741148001002300142c3851d08221c92000c0110e4a000438a810905ea001c16b80050dae161c2c98413097a097444e867b0e221c3411b81f70a4a148400b80bf003e0e9c0c5401f800a08dc29281f70b0e012c1f1802100b9005e00285870b26104c12e819d011e0b7c204401185ae00140008017002200142c3851d059619ec392870d0d52164c481892701e6060446040078002001c0b04017800205840038016803302f400c4007851a001a00bc00500020bd433d86d70e1a1c54354823703ee0604292807101160162003c0f102c2024c003400d801a0012000c22900fa0004392400f85ae066a006c6d70b761c32000c2dd0002262c00240018002005c0b0400180fa0b5c000829305b900060cc800f00fa00142c0800d01de00041e6833f0dae0b7400285810832164c2d087110cf61c342dd82370a42007c45c81fc801f01f4392800d001e1aa420c80c310721c6a007c00f05ae003435887670d3a0f340118736801f01f41e6800d067e003c14e8025000a106438886a90dae16040618189097e0304088876901e90096016800f801a0f34388867b0d52008c386400d804a003416b89b9001e005c012802f05ba00142dd8722805f03bc36b402580fa1c94007802f002e1c8c16b8005042a1c3416485bb0049005e0548016805f003c00286d7010606cc00b806713160582007c07d001d00b604180f1056e0132007c2d70e4a00142c0800f0e1a1b5c0fb82d904e200fc102802f017605fc426401581e2020c0508042801f0014041828b01e20b64138840103ae10aa002c22900fa00140078015004f1c9432b870e802b0054007870f007606f40d682590052002200ac015000b08b400240158082003c3874013814e03e404d400f85ae00161148004801b03a415f831a800b01f40024007812e02da002c00500261c4433d8725001a0b7438780df02c203340038032801b0014392841f0cf61c4438688eb0026164c32b870f001a1b5c007871510ce227405f80150e46058c27884f30b26107c01380c70292052c0a3805d07ca0efc1fd844907c6015413783a90131009e0bb83cb07ca0c7402e40158026016a007c0d7067e195c3878593083e1c4438688eb002e1c8c44e84f109e6005438d83bd106620e4063831f0c5608bc2238406801b001439280d90cae)) (q (ReplayFast.packedGroup 3 0x4e0078209012e00c40724007845a00040138400800b000c00b8671045a000400780f9004e0012001c2290006005c00980150dae1c340b08209012e00f4003836b0152155200ac00d0202195c2004013802603e433840138006005c0b080150ce2004c008c6d70e1a001e0b0803d04121c5400880068027025c0548012802b00040078017004e19c4002c1ad00f2028c06e80288007058404b809301e20a0c0628017003a0b1415d80470ab208240018005002a0062002c005070a0c9c12183670089000e002800f06ca0db4193811300da000a00ec00f000a03c4031803503ba089a00bc0010075004601c8004801f) (ReplayFast.packedGroup 2 0x3e82290002003c006801b035a002401480ab00050006392867b0e220034000816500c9000e075840100a60372000c229000a003400d8003000208b2002c003001a006c00081610026002c104800500360042002c0c50576011a000c001001e009c08e80ab035a032c0148156800708a400180070009)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h42 h44 h50 h58 h60 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z945,(R u101 Z2317 101),Z3424⟩,⟨(R u7 Z314 7),Z1220,Z2484,Z3906⟩,⟨Z535,(R u95 Z1637 95),Z2788,(R Z4010 u22 22)⟩,⟨Z765,(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),Z4128⟩⟩,⟨⟨(R u1 Z38 1),Z1011,Z2349,Z3599⟩,⟨(R u71 Z365 71),(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z2616 u179 179),Z3937⟩,⟨Z581,Z1750,Z2817,(R Z4029 u26 26)⟩,⟨Z788,Z2025,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4157 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1124 u94 94),Z2388,Z3689⟩,⟨Z451,Z1434,Z2657,Z3968⟩,⟨(R u93 Z644 93),Z1819,Z2869,Z4071⟩,⟨(R u1 Z821 1),(R u57 (R u42 Z2074 42) 57),Z3292,(R u1 Z821 1)⟩⟩,⟨⟨Z179,(R u95 (R u71 Z1175 71) 95),Z2434,Z3823⟩,⟨Z493,(R u95 Z1585 95),Z2700,Z3987⟩,⟨(R u7 Z714 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z4094⟩,⟨Z906,(R (R Z2220 u105 105) u123 123),Z3323,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z958,Z2332,Z3449⟩,⟨(R u71 (R Z333 u69 69) 71),Z1224,(R u57 Z2499 57),Z3920⟩,⟨Z546,(R u95 Z1642 95),Z2793,(R Z4015 u22 22)⟩,⟨Z771,(R u101 Z1940 101),(R u57 Z3011 57),(R Z4141 u50 50)⟩⟩,⟨⟨(R u1 Z44 1),Z1020,Z2365,Z3613⟩,⟨(R u71 Z370 71),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2641 u113 113) u123 123),(R Z3942 u26 26)⟩,⟨Z591,(R Z1762 u106 106),Z2833,Z4035⟩,⟨Z795,Z2030,Z3198,Z4163⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1128 u94 94),Z2398,Z3746⟩,⟨(R Z461 u26 26),(R Z1444 u124 124),Z2674,Z3973⟩,⟨Z664,(R (R Z1843 u44 44) u164 164),(R (R Z2885 u64 64) u184 184),Z4077⟩,⟨Z864,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3300,Z864⟩⟩,⟨⟨Z185,Z1191,Z2444,Z3866⟩,⟨Z499,(R u95 (R u93 Z1590 93) 95),(R u101 Z2736 101),(R Z3993 u50 50)⟩,⟨(R (R Z728 u31 31) u143 143),(R u101 Z1898 101),(R u57 Z2923 57),Z4100⟩,⟨Z912,Z2256,Z3351,Z912⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z968,(R u42 Z2340 42),Z3505⟩,⟨(R u7 Z340 7),Z1228,(R u122 Z2578 122),Z3926⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2798,(R Z4020 u26 26)⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57),Z4146⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1051 93),Z2375,Z3647⟩,⟨(R u1 Z395 1),Z1421,(R Z2645 u123 123),Z3958⟩,⟨Z595,Z1787,Z2839,Z4042⟩,⟨Z799,Z2052,Z3225,Z799⟩⟩,⟨⟨Z157,(R u7 Z1148 7),Z2408,Z3756⟩,⟨Z477,Z1516,Z2680,Z3978⟩,⟨Z683,Z1852,Z2889,Z4084⟩,⟨Z894,(R (R Z2191 u44 44) u171 171),(R Z3311 u124 124),Z894⟩⟩,⟨⟨Z191,Z1202,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩,⟨Z514,(R u95 (R u93 Z1595 93) 95),Z2755,Z3998⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),(R u57 Z2927 57),(R Z4108 u50 50)⟩,⟨Z919,(R (R Z2273 u106 106) u124 124),Z3382,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z992 u28 28) u148 148),Z2345,Z3548⟩,⟨(R Z360 u136 136),(R u122 Z1329 122),(R Z2590 u113 113),Z3930⟩,⟨Z574,Z1712,Z2808,(R Z4024 u26 26)⟩,⟨Z780,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),Z4152⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1067 93),(R Z2381 u106 106),Z3665⟩,⟨(R (R Z436 u89 89) u105 105),Z1426,Z2653,Z3963⟩,⟨(R (R Z625 u5 5) u29 29),Z1813,Z2858,Z4049⟩,⟨Z803,Z2056,(R (R (R Z3235 u31 31) u64 64) u191 191),Z803⟩⟩,⟨⟨Z162,(R u95 (R u71 Z1169 71) 95),Z2415,Z3810⟩,⟨(R Z488 u106 106),(R u95 (R u93 Z1581 93) 95),Z2689,Z3982⟩,⟨(R Z702 u94 94),Z1865,Z2908,Z4090⟩,⟨Z902,Z2214,Z3318,Z902⟩⟩,⟨⟨Z290,Z1210,Z2473,(R Z3902 u22 22)⟩,⟨Z523,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2780,(R Z4003 u22 22)⟩,⟨Z758,(R u37 Z1911 37),(R u122 (R u121 Z2979 121) 122),(R Z4120 u50 50)⟩,⟨Z932,(R u37 Z2294 37),Z3388,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z947,(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨(R u7 (R Z317 u5 5) 7),Z1221,Z2485,Z3910⟩,⟨Z540,(R u95 Z1638 95),Z2790,(R (R Z4011 u22 22) u50 50)⟩,⟨Z768,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),Z4129⟩⟩,⟨⟨(R u1 Z39 1),Z1017,Z2353,Z3601⟩,⟨(R u71 Z366 71),(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z2618 u179 179),Z3938⟩,⟨Z582,Z1754,Z2821,(R Z4030 u26 26)⟩,⟨Z790,Z2026,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4158⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1125,Z2389,Z3690⟩,⟨(R u42 Z453 42),Z1437,(R u60 Z2664 60),Z3969⟩,⟨(R Z647 u69 69),Z1831,Z2875,Z4072⟩,⟨(R u65 Z840 65),(R u42 Z2124 42),Z3293,(R u65 Z840 65)⟩⟩,⟨⟨Z181,Z1182,Z2435,Z3824⟩,⟨Z494,(R u95 Z1586 95),(R u37 Z2703 37),Z3988⟩,⟨(R u7 Z716 7),(R u101 Z1890 101),(R u57 Z2920 57),Z4095⟩,⟨Z907,(R Z2221 u123 123),Z3324,Z907⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z961,Z2333,Z3469⟩,⟨Z334,Z1225,(R u57 Z2503 57),Z3923⟩,⟨Z547,(R Z1658 u94 94),Z2794,(R Z4016 u22 22)⟩,⟨Z773,Z1957,(R u57 Z3012 57),Z4142⟩⟩,⟨⟨(R u65 Z62 65),Z1021,Z2369,Z3632⟩,⟨Z386,(R u95 Z1372 95),(R (R Z2642 u113 113) u123 123),Z3945⟩,⟨Z592,(R Z1763 u106 106),Z2834,Z4037⟩,⟨Z796,Z2031,(R u122 Z3201 122),Z4167⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1129,Z2401,Z3750⟩,⟨Z467,(R Z1445 u124 124),Z2676,(R Z3974 u50 50)⟩,⟨Z669,(R (R Z1844 u44 44) u164 164),Z2886,Z4078⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3304,(R (R (R Z889 u22 22) u26 26) u50 50)⟩⟩,⟨⟨Z186,Z1199,Z2450,Z3868⟩,⟨Z503,(R u95 (R u93 Z1591 93) 95),(R u101 Z2742 101),Z3994⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 Z1899 101),(R u57 Z2924 57),Z4101⟩,⟨Z914,Z2258,Z3352,Z914⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z969,(R u42 Z2341 42),Z3524⟩,⟨(R u7 Z341 7),Z1233,Z2579,(R Z3927 u50 50)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2799,(R Z4021 u26 26)⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),(R Z4147 u50 50)⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1054 93),(R Z2376 u106 106),Z3651⟩,⟨(R u65 Z415 65),Z1422,(R (R Z2646 u113 113) u123 123),Z3960⟩,⟨Z596,Z1788,Z2841,(R Z4044 u50 50)⟩,⟨Z800,Z2053,(R (R Z3232 u64 64) u191 191),Z800⟩⟩,⟨⟨Z158,(R u71 Z1161 71),Z2409,Z3757⟩,⟨Z478,(R (R (R Z1521 u22 22) u26 26) u29 29),Z2683,Z3979⟩,⟨Z685,Z1854,Z2892,Z4087⟩,⟨Z895,(R (R Z2193 u44 44) u171 171),(R Z3312 u124 124),Z895⟩⟩,⟨⟨Z284,(R Z1205 u22 22),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩,⟨Z515,(R u95 Z1604 95),Z2767,(R (R Z3999 u22 22) u26 26)⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 Z1907 37),(R u57 Z2928 57),Z4109⟩,⟨Z921,(R (R Z2275 u106 106) u124 124),Z3384,Z921⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z994 u28 28) u148 148),(R u42 Z2346 42),Z3550⟩,⟨(R u71 Z361 71),(R (R Z1335 u89 89) u94 94),Z2594,Z3932⟩,⟨Z575,(R u42 Z1723 42),Z2810,(R Z4026 u26 26)⟩,⟨Z782,Z2011,(R u57 Z3117 57),(R Z4153 u50 50)⟩⟩,⟨⟨Z87,Z1114,Z2382,Z3666⟩,⟨Z440,Z1428,Z2654,Z3965⟩,⟨(R u93 Z628 93),Z1814,Z2859,Z4066⟩,⟨Z804,Z2057,(R (R (R Z3236 u31 31) u64 64) u191 191),Z804⟩⟩,⟨⟨Z163,(R u71 Z1171 71),Z2418,Z3816⟩,⟨(R Z489 u106 106),(R u95 (R u93 Z1582 93) 95),Z2692,Z3984⟩,⟨(R Z703 u94 94),Z1867,Z2909,(R Z4091 u50 50)⟩,⟨Z903,(R (R Z2217 u105 105) u123 123),Z3319,Z903⟩⟩,⟨⟨Z293,Z1212,Z2476,(R Z3903 u26 26)⟩,⟨Z525,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2781,(R Z4004 u22 22)⟩,⟨Z759,(R u37 Z1913 37),(R u122 (R u121 Z2981 121) 122),(R Z4121 u50 50)⟩,⟨Z935,(R Z2299 u173 173),Z3390,Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z952,Z2329,Z3427⟩,⟨(R u71 Z320 71),Z1222,Z2486,Z3914⟩,⟨Z541,(R u95 Z1639 95),Z2791,(R Z4012 u22 22)⟩,⟨Z769,(R u101 Z1938 101),(R u60 (R u57 Z3003 57) 60),Z4130⟩⟩,⟨⟨(R u1 Z40 1),Z1018,Z2358,Z3602⟩,⟨(R u71 Z368 71),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2626,Z3939⟩,⟨Z587,(R Z1759 u106 106),Z2824,(R Z4032 u26 26)⟩,⟨Z791,Z2028,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1126 u94 94),Z2392,Z3696⟩,⟨(R u42 Z455 42),(R Z1442 u124 124),(R u60 Z2665 60),Z3970⟩,⟨Z652,(R (R Z1839 u44 44) u164 164),(R (R Z2881 u64 64) u184 184),(R Z4073 u50 50)⟩,⟨(R u65 Z849 65),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3298,(R u65 Z849 65)⟩⟩,⟨⟨Z182,Z1187,Z2437,Z3825⟩,⟨Z496,(R u95 Z1588 95),(R Z2722 u181 181),Z3991⟩,⟨(R u7 Z720 7),(R u101 Z1891 101),(R u57 Z2921 57),Z4096⟩,⟨Z908,(R (R Z2222 u105 105) u123 123),Z3327,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z964,(R u42 Z2335 42),Z3488⟩,⟨(R u7 Z335 7),Z1226,(R u57 Z2506 57),Z3924⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),Z2795,(R Z4017 u26 26)⟩,⟨Z774,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57),Z4143⟩⟩,⟨⟨(R u65 Z63 65),Z1022,Z2370,Z3644⟩,⟨Z387,(R u95 Z1373 95),(R Z2643 u113 113),Z3947⟩,⟨Z593,Z1765,Z2836,Z4038⟩,⟨Z797,Z2034,(R (R Z3208 u94 94) u125 125),Z797⟩⟩,⟨⟨Z141,(R u7 Z1135 7),Z2404,Z3752⟩,⟨Z469,(R u95 (R u93 Z1487 93) 95),Z2677,Z3975⟩,⟨(R Z674 u142 142),Z1850,Z2887,Z4079⟩,⟨Z891,Z2170,Z3305,Z891⟩⟩,⟨⟨Z187,Z1200,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3895⟩,⟨Z509,(R u95 (R u93 Z1592 93) 95),(R (R Z2748 u113 113) u125 125),Z3995⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u57 Z2925 57),Z4102⟩,⟨Z916,Z2267,Z3353,Z916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z970,(R u42 Z2342 42),Z3545⟩,⟨(R u7 Z342 7),(R u57 Z1250 57),(R u122 Z2584 122),(R Z3928 u50 50)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2800,(R Z4022 u26 26)⟩,⟨Z778,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57),Z4148⟩⟩,⟨⟨(R u65 Z68 65),Z1056,(R Z2378 u106 106),Z3661⟩,⟨(R u65 Z418 65),Z1423,Z2647,(R Z3961 u22 22)⟩,⟨Z597,Z1791,Z2843,Z4045⟩,⟨Z801,Z2054,(R (R (R Z3233 u31 31) u64 64) u191 191),Z801⟩⟩,⟨⟨Z160,(R u95 (R u71 Z1163 71) 95),Z2411,Z3769⟩,⟨Z480,(R (R (R Z1525 u22 22) u26 26) u29 29),Z2685,(R Z3980 u22 22)⟩,⟨(R Z699 u94 94),Z1861,Z2906,Z4088⟩,⟨Z897,(R (R Z2194 u44 44) u171 171),(R Z3313 u124 124),Z897⟩⟩,⟨⟨Z285,(R Z1206 u22 22),Z2462,Z3900⟩,⟨Z519,Z1606,(R (R Z2776 u22 22) u50 50),(R Z4000 u22 22)⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4112⟩,⟨Z922,Z2276,Z3385,Z922⟩⟩⟩,⟨⟨⟨Z35,(R (R Z995 u28 28) u148 148),(R u42 Z2347 42),Z3551⟩,⟨(R u71 Z362 71),Z1341,Z2613,Z3935⟩,⟨Z576,(R u42 Z1727 42),Z2811,(R Z4027 u26 26)⟩,⟨Z785,Z2022,Z3158,(R Z4154 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1121,Z2383,Z3668⟩,⟨(R u42 Z444 42),Z1431,(R u60 Z2655 60),Z3966⟩,⟨(R u93 Z631 93),Z1817,Z2862,Z4067⟩,⟨Z811,(R u57 (R u42 Z2067 42) 57),(R u95 Z3257 95),Z811⟩⟩,⟨⟨Z164,(R u95 (R u71 Z1172 71) 95),Z2421,Z3820⟩,⟨(R Z491 u106 106),(R u95 (R u93 Z1583 93) 95),(R Z2697 u124 124),Z3985⟩,⟨(R Z704 u94 94),Z1868,Z2910,(R Z4092 u50 50)⟩,⟨Z904,(R Z2218 u105 105),Z3321,Z904⟩⟩,⟨⟨(R Z296 u69 69),Z1215,Z2482,(R Z3904 u26 26)⟩,⟨Z526,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2783,(R Z4006 u22 22)⟩,⟨Z761,(R u101 Z1932 101),(R (R u122 (R Z2998 u106 106) 122) u124 124),Z4122⟩,⟨Z940,(R u101 Z2304 101),Z3413,Z940⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z954,(R u42 Z2330 42),Z3430⟩,⟨(R u71 Z321 71),Z1223,Z2487,Z3916⟩,⟨Z545,(R u95 Z1641 95),Z2792,(R Z4013 u22 22)⟩,⟨Z770,(R u101 Z1939 101),(R u57 Z3010 57),Z4140⟩⟩,⟨⟨(R u1 Z43 1),Z1019,Z2359,Z3604⟩,⟨(R u71 Z369 71),(R (R Z1365 u28 28) u155 155),Z2639,(R Z3941 u22 22)⟩,⟨Z588,(R Z1760 u106 106),Z2829,(R Z4033 u26 26)⟩,⟨Z794,Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1127 u94 94),Z2394,Z3742⟩,⟨(R u42 Z458 42),(R Z1443 u124 124),(R u60 Z2667 60),Z3972⟩,⟨Z658,(R (R Z1842 u44 44) u164 164),(R (R Z2884 u64 64) u184 184),Z4074⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3299,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z184,Z1189,Z2439,Z3854⟩,⟨Z497,(R u95 Z1589 95),(R u101 Z2729 101),Z3992⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),(R u57 Z2922 57),Z4099⟩,⟨Z909,Z2254,Z3328,Z909⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z966,Z2339,Z3500⟩,⟨(R u7 Z339 7),Z1227,(R Z2511 u50 50),Z3925⟩,⟨Z557,(R u37 (R u1 Z1672 1) 37),Z2797,(R Z4019 u26 26)⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57),Z4145⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1044 u5 5) u22 22) u29 29),Z2371,Z3645⟩,⟨(R u1 Z389 1),(R (R Z1391 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),(R Z3954 u50 50)⟩,⟨Z594,Z1773,Z2837,Z4040⟩,⟨Z798,Z2051,Z3211,Z798⟩⟩,⟨⟨Z155,(R u7 Z1139 7),Z2406,Z3754⟩,⟨Z472,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2679,Z3976⟩,⟨Z679,Z1851,Z2888,Z4080⟩,⟨Z892,Z2188,Z3310,Z892⟩⟩,⟨⟨Z190,Z1201,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3896⟩,⟨Z512,(R u95 (R u93 Z1594 93) 95),Z2753,Z3997⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4107⟩,⟨Z917,(R (R Z2270 u106 106) u124 124),Z3359,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z976,Z2343,Z3546⟩,⟨(R u7 Z344 7),(R u57 Z1251 57),(R u122 Z2585 122),Z3929⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2806,(R Z4023 u26 26)⟩,⟨Z779,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57),Z4151⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1058 93),(R Z2380 u106 106),Z3663⟩,⟨(R u65 Z424 65),Z1425,(R u60 Z2652 60),(R Z3962 u26 26)⟩,⟨Z598,Z1799,Z2856,Z4048⟩,⟨Z802,Z2055,(R (R (R Z3234 u31 31) u64 64) u191 191),Z802⟩⟩,⟨⟨Z161,(R u71 Z1167 71),Z2414,Z3773⟩,⟨Z483,(R u95 (R u93 Z1580 93) 95),Z2686,(R Z3981 u26 26)⟩,⟨(R Z701 u94 94),Z1864,Z2907,Z4089⟩,⟨Z901,(R (R Z2195 u44 44) u171 171),Z3317,Z901⟩⟩,⟨⟨Z287,Z1209,Z2472,(R Z3901 u22 22)⟩,⟨Z522,Z1620,(R (R Z2778 u22 22) u50 50),(R Z4002 u22 22)⟩,⟨(R u95 (R u71 Z751 71) 95),(R u37 Z1910 37),(R u122 (R u121 Z2977 121) 122),Z4118⟩,⟨Z926,(R u37 Z2278 37),Z3386,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z996 u28 28) u148 148),(R u42 Z2348 42),Z3598⟩,⟨(R u71 Z364 71),Z1355,(R Z2615 u179 179),Z3936⟩,⟨Z579,(R Z1735 u50 50),Z2815,(R (R Z4028 u26 26) u50 50)⟩,⟨Z787,Z2023,Z3178,(R Z4156 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1123 u94 94),Z2385,Z3670⟩,⟨(R u42 Z447 42),Z1432,(R u60 Z2656 60),Z3967⟩,⟨(R u93 Z635 93),Z1818,Z2863,Z4069⟩,⟨(R u1 Z814 1),(R u57 (R u42 Z2070 42) 57),(R (R Z3258 u123 123) u125 125),(R u1 Z814 1)⟩⟩,⟨⟨Z178,(R u71 Z1174 71),Z2432,Z3821⟩,⟨(R Z492 u106 106),(R u95 Z1584 95),(R Z2699 u124 124),Z3986⟩,⟨(R u7 Z710 7),Z1869,Z2911,Z4093⟩,⟨Z905,(R (R Z2219 u105 105) u123 123),Z3322,Z905⟩⟩,⟨⟨(R u7 Z304 7),Z1217,Z2483,Z3905⟩,⟨Z529,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2786,(R Z4009 u22 22)⟩,⟨Z764,(R u101 Z1933 101),(R u60 (R u57 Z3000 57) 60),Z4125⟩,⟨Z944,(R u101 Z2311 101),Z3420,Z944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
