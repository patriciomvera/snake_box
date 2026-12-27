import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1717780 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013887651) (lf 125908377182341) (lf 13208364209916567142438)) (node (node (lf 647215) (lf 12080701492) (lf 647215) (lf 647215)) (lf 10920940892388331913224) (lf 909391) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 53332287234073) (lf 139105067180253)) (node (node (lf 990879889489035404) (lf 123158724870216) (lf 990879889489035404) (lf 990879889489035404)) (lf 855786745484361882) (lf 6510338139) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 99135754527527676485877828) (lf 15638257833)) (node (node (lf 5436088337) (lf 15301640199) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 15101206673) (lf 130857723101360)) (node (node (lf 86871620378758) (lf 102266661453876) (lf 86871620378758) (lf 86871620378758)) (lf 11879686289) (lf 14832853203) (lf 3195139)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 516155) (lf 12986944727638820388896) (lf 3506485))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 125905424130181) (lf 745551) (lf 7449960547)) (node (node (lf 7748434236364146507923) (lf 13892780056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 119307817394313) (lf 12482895930) (lf 119307817394313) (lf 119307817394313)) (lf 12550840499) (lf 53332555702301) (lf 3162383)) (node (lf 53330676293649) (lf 175926222913568) (lf 6913024035) (lf 3473729))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 6912598055) (lf 6241787981) (lf 13429788191944845393964)) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 5570617367) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517749035156) (lf 123709890928797) (lf 3277083)) (node (lf 123708011454617) (lf 1613893) (lf 128108474179749) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 792726454291169416) (lf 1958095) (lf 7449960495)) (node (node (lf 7822122132367603810436) (lf 102266124582956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 14564368537) (lf 139105000063196)) (node (node (lf 4228128799) (lf 14227767375) (lf 4228128799) (lf 4228128799)) (lf 1126002723126591642) (lf 778331) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (lf 88255274378863047984037892) (lf 119311039013063) (lf 15638241481)) (node (node (lf 10805715081) (lf 16912449543) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 6107603027) (lf 1007699)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (lf 12953460881) (lf 9224371956933029675162) (lf 3285391)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 516127) (lf 123709890896033) (lf 3424567))) (node (node (node (lf 22541666164741) (lf 3539315) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 1695949) (lf 15906726059)) (node (node (lf 29139004465171) (lf 126454038577176) (lf 29139004465171) (lf 29139004465171)) (lf 792728653582860428) (lf 117112149942421) (lf 1126035161941164210)) (node (node (lf 972861642219094152) (lf 125356808634426) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550824083) (lf 68725718556701) (lf 3293455)) (node (lf 88521357631641) (lf 106115624206496) (lf 15772475619) (lf 3178821))) (node (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 783718705347707014) (lf 14027432133) (lf 139104127639781)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 1540279456575832086) (lf 8255135803)) (node (node (lf 51129505521691) (lf 14228676692) (lf 51129505521691) (lf 51129505521691)) (lf 170428463464486) (lf 139103053717709) (lf 3522845)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 1044961022799544484) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 55528357404707) (lf 8486430125394151096454) (lf 57731273498697)) (node (node (lf 1433759) (lf 13422362631) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 53331750363153) (lf 16040943791)) (node (node (lf 7822230220957885309060) (lf 109962706092076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 14564270233) (lf 7449862207)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 1843297) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 99517413499043) (lf 128107132035209) (lf 128108474212521)) (node (node (lf 14027071633) (lf 94568200896536) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 14698586323) (lf 679987)) (node (node (lf 10330320810210796666888) (lf 123157382692916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959857203) (lf 53332555816989) (lf 3449251)) (node (lf 35736342732825) (lf 105015844126878) (lf 1013431976714698912) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 1794255) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693858444) (lf 121510330671253) (lf 2015464)) (node (node (lf 32437673631771) (lf 13087801408) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856916) (lf 123709890978005) (lf 3375385)) (node (lf 123708011454623) (lf 565315) (lf 59930162520101) (lf 3408201))) (node (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (lf 22542605918217) (lf 15906480325) (lf 15906676941)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 5973385289) (lf 16846250171)) (node (node (lf 88521223397525) (lf 15302418532) (lf 88521223397525) (lf 88521223397525)) (lf 1396149972701069334) (lf 9298167940976811344076) (lf 3457315)) (node (lf 2886000675) (lf 55531042021381) (lf 61029942616103) (lf 3490133)))) (node (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 40136939708425) (lf 15638257893)) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (lf 58827831861283) (lf 15101206733) (lf 15906709681)) (node (node (lf 2080579607) (lf 123156845821996) (lf 2080579607) (lf 2080579607)) (lf 97318390276241) (lf 6376087635) (lf 210014103650366)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 4362592303) (lf 106389051217826615441096736) (lf 3375413))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (lf 95119098552453) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 1812127763) (lf 10201096216) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786243596) (lf 46734814781461) (lf 2023635)) (node (node (lf 10330573015638421438472) (lf 105565599039546) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 417827) (lf 53332555767885) (lf 3547567)) (node (lf 53330676293661) (lf 175926223028272) (lf 6913040483) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56627600613411) (lf 1925339) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 990909030104334484) (lf 2056315)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 121510733455517) (lf 3490073)) (node (lf 106113677893777) (lf 1614019) (lf 13134550210374361710628) (lf 3162443))) (node (node (node (lf 918828891648401540) (lf 11275395112) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929636) (lf 15906480269) (lf 15906480301)) (node (node (lf 99516071190661) (lf 11274936360) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 5973286937) (lf 208915598884972)) (node (node (lf 720662262378037388) (lf 16913031292) (lf 720662262378037388) (lf 720662262378037388)) (lf 11585104749883086422042) (lf 9298154428528259072156) (lf 3326247)) (node (lf 11476967587) (lf 117111478853765) (lf 61029808136231) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 7822338331541218279556) (lf 9076870068535266394310)) (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824421) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 26941055115281) (lf 15101272277) (lf 139105000063196)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 1126004372998078634) (lf 794719) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 99135754527523827993837576) (lf 15638257865)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 8265082710607389065360) (lf 130857454665904)) (node (node (lf 86871553228934) (lf 105565196386356) (lf 86871553228934) (lf 86871553228934)) (lf 106114751733905) (lf 16846135515) (lf 3227907)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 123710025212065) (lf 3522869))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 876623) (lf 7449960491)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 97318390243469) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 720660063086346376) (lf 13893058618) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 68725987057693) (lf 3211535)) (node (lf 87045020344130017658339344) (lf 106115624206496) (lf 15504023779) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 6241755205) (lf 15906726117)) (node (node (lf 83417800140907063963435012) (lf 123155772080156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 6375923735) (lf 1007723)) (node (node (lf 981886983952621714) (lf 13422362691) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148048020) (lf 139103322218701) (lf 3326235)) (node (lf 123708011454609) (lf 46734412161093) (lf 130307497435301) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 29139809902627) (lf 6912811079) (lf 9076870068535266164902)) (node (node (lf 1695889) (lf 1597447) (lf 1695889) (lf 1695889)) (lf 1044931881915957412) (lf 1712209) (lf 7449927727)) (node (node (lf 7822230220957885309074) (lf 105564659515436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318524526761) (lf 15101272265) (lf 16980476124)) (node (node (lf 6375612447) (lf 14228774996) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 6376087583) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 119311039013061) (lf 15638241449)) (node (node (lf 11879456905) (lf 16912539772) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 5704933395) (lf 1007667)) (node (node (lf 18143619768329) (lf 12080242740) (lf 18143619768329) (lf 18143619768329)) (lf 7084346957107568115856) (lf 1810525) (lf 3293443)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 123709622460577) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855906) (lf 1679555) (lf 16846282987)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907620) (lf 121510599237829) (lf 2023655)) (node (node (lf 972865490711134344) (lf 126456320278586) (lf 972865490711134344) (lf 972865490711134344)) (lf 1482805) (lf 68725718491165) (lf 3326223)) (node (lf 106113677910173) (lf 106115624206496) (lf 15504007331) (lf 3211591))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (lf 1035923583015338118) (lf 14832771277) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 94569274638376) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 1540282755513368598) (lf 16980599019)) (node (node (lf 51129505521685) (lf 15033172035) (lf 51129505521685) (lf 51129505521685)) (lf 170428463464470) (lf 121510330736797) (lf 3178785)) (node (lf 1335331) (lf 55530236715013) (lf 1062975421309026468) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 1035941177349128326) (lf 57731273498665)) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 12396576851988690042896) (lf 16040911023)) (node (node (lf 1237015) (lf 11543371820) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 1008925627771322520) (lf 210014909087838)) (node (node (lf 6375858207) (lf 15302516836) (lf 6375858207) (lf 6375858207)) (lf 4362592315) (lf 53332690051153) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 8560262142083443769540) (lf 1908937)) (node (node (lf 14027202705) (lf 98966247473176) (lf 14027202705) (lf 14027202705)) (lf 26941055131685) (lf 14295916691) (lf 1666398938913718322)) (node (node (lf 10330573015638421454868) (lf 125356405981236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3557187619) (lf 68725718605909) (lf 3482023)) (node (lf 53328528777241) (lf 1581121) (lf 1013431976446263456) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113757855876) (lf 1925327) (lf 59930565189677)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 990910679573217476) (lf 2015448)) (node (node (lf 32437539397651) (lf 109964048269376) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 139103322218715) (lf 3408153)) (node (lf 88521223381137) (lf 581699) (lf 59930430971973) (lf 3424585))) (node (node (node (lf 95118293049477) (lf 10469212167) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 13758931085) (lf 15906676909)) (node (node (lf 86321931657349) (lf 11274838056) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 5973385241) (lf 16846119099)) (node (node (lf 88521223397517) (lf 15435874371) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 8265136760400524181660) (lf 3178789)) (node (lf 6644097059) (lf 97926681079912863791333380) (lf 57731273252903) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 57729796874311) (lf 15638257893)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 14027432081) (lf 15638077617)) (node (node (lf 204823) (lf 125355869110316) (lf 204823) (lf 204823)) (lf 11879686313) (lf 6376087579) (lf 1720442135247568958)) (node (node (lf 14966595743) (lf 16913129596) (lf 14966595743) (lf 14966595743)) (lf 4362592287) (lf 12986944728738600517664) (lf 3391797))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 125905692598437) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 97318390292645) (lf 12544200349672429731908) (lf 2023603)) (node (node (lf 88520954912905) (lf 12482797626) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 68725987057749) (lf 3383707)) (node (lf 35736342700049) (lf 175926223028256) (lf 7181475939) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (lf 3154452519) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 29139004465157) (lf 109961632350236) (lf 29139004465157) (lf 29139004465157)) (lf 3154468903) (lf 990910679573102740) (lf 1024123)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 12148162724) (lf 139103053766813) (lf 3522841)) (node (lf 123708011454621) (lf 1630403) (lf 13134568224772871192612) (lf 3195211))) (node (node (node (lf 253969) (lf 11543085063) (lf 253969) (lf 253969)) (lf 89464347790445215167578120) (lf 663631) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 13892911144) (lf 117108257235077) (lf 117108257235077)) (lf 26941189365801) (lf 53332287332425) (lf 208915598884956)) (node (node (lf 990879889489084564) (lf 13422420040) (lf 990879889489084564) (lf 990879889489084564)) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 3375401)) (node (lf 12013838499) (lf 125907571875973) (lf 13208364209916567371846) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 9076870068535266394278)) (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (lf 97318121808009) (lf 1695943) (lf 1957999)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 123709622493337) (lf 16980590828)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (lf 1126004372998078618) (lf 6510338079) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 99135754527527676485877768) (lf 15638257833)) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (lf 129204227498147) (lf 1728595) (lf 129757943038128)) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (lf 12953460905) (lf 14832853147) (lf 3252619)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 123709890961617) (lf 3359031))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (lf 125906229502117) (lf 876635) (lf 16040960235)) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577765) (lf 119311307530437) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 116560715481146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 68725718556749) (lf 3244303)) (node (lf 87046200935750735069642768) (lf 12953567408) (lf 15772459235) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 5167947789) (lf 16980484331)) (node (node (lf 83418980732527781374738436) (lf 125354795368476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 1540282755513466950) (lf 1007707)) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (lf 4228276247) (lf 123709890863261) (lf 3391773)) (node (lf 7084274890716363292816) (lf 55530505183301) (lf 1062977070778040516) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 55528088969251) (lf 98531217785703672605851654) (lf 9076870067985174806694)) (node (node (lf 1302663) (lf 1105987) (lf 1302663) (lf 1302663)) (lf 1044928033423917192) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 7822230218758660702340) (lf 11543273516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783085) (lf 123709622395033) (lf 8255299679)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 4362592315) (lf 778271) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 128107132035269) (lf 15638241481)) (node (node (lf 14026940553) (lf 85772107743256) (lf 14026940553) (lf 14026940553)) (lf 1053944579064430763) (lf 745555) (lf 811091)) (node (node (lf 48930482233367) (lf 13893009460) (lf 48930482233367) (lf 48930482233367)) (lf 1466419) (lf 53332555817045) (lf 3326211)) (node (node (lf 53328528793625) (lf 138553766936676) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 1013431976714764496) (lf 3506487))) (node (node (node (lf 40134925950981) (lf 3449251) (lf 40134925950981) (lf 40134925950981)) (lf 8412490009117514285188) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907596) (lf 121510599237781) (lf 16577798361)) (node (node (lf 972865490711117960) (lf 138550948364346) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387137825643986964) (lf 105180088500219139439820828) (lf 3178773)) (node (lf 106113677910169) (lf 12953452704) (lf 15772442787) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 15906513101) (lf 139104127639725)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 1777753) (lf 16980599003)) (node (node (lf 10478164982626875818004) (lf 15033983072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 170427658059798) (lf 139103053717661) (lf 3359011)) (node (lf 2617548835) (lf 55531042086981) (lf 1062977070777794724) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 1646665) (lf 57731273269289)) (node (node (lf 1695919) (lf 1105999) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 12396644407632502292496) (lf 1076488969238724782)) (node (node (lf 1677910035) (lf 13892943916) (lf 1677910035) (lf 1677910035)) (lf 12953460911) (lf 1794139) (lf 210014909087806)) (node (node (lf 10805829787) (lf 15435874383) (lf 10805829787) (lf 10805829787)) (lf 4362592287) (lf 53332690051105) (lf 3522861))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 125906229436579) (lf 7969930299079227113608) (lf 1908905)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 14698569875) (lf 2056439)) (node (node (lf 10330573011789929414664) (lf 126455917625396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3557187603) (lf 51133398294557) (lf 3514795)) (node (lf 35736342732817) (lf 35738356162593) (lf 1013430876934635680) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 1794243) (lf 68726792478765)) (node (node (lf 29138736029701) (lf 105563585773596) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 990910679573217428) (lf 16510681304)) (node (node (lf 50031738724379) (lf 12885549120) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 123709890977949) (lf 3424537)) (node (lf 106113677893785) (lf 680003) (lf 13134568226422340206660) (lf 3457353))) (node (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128487) (lf 15906611405) (lf 16980484301)) (node (node (lf 99516339658901) (lf 13087604776) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 6510288969) (lf 2072701)) (node (node (lf 121506572230805) (lf 15436636262) (lf 121506572230805) (lf 121506572230805)) (lf 11585104751532957909034) (lf 9298167940976811344028) (lf 3227943)) (node (lf 87650737709102135901454371) (lf 125907840344261) (lf 61029808365639) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 5435957257) (lf 15033171975) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318609451) (lf 15101206729) (lf 130857723298000)) (node (node (lf 188435) (lf 126455380754476) (lf 188435) (lf 188435)) (lf 106114751766673) (lf 104576584825608357357961242) (lf 3162371)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 12986944728738600452128) (lf 3424565))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 99517145063557) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (lf 130304007577771) (lf 12544200349672429731860) (lf 2056419)) (node (node (lf 119307817394325) (lf 13087752250) (lf 119307817394325) (lf 119307817394325)) (lf 3959840803) (lf 53332555767837) (lf 3178761)) (node (lf 53328528744465) (lf 1441187619047604256) (lf 6778806307) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (lf 6912548903) (lf 1679437) (lf 68726792233005)) (node (node (lf 46731190509573) (lf 10469629980) (lf 46731190509573) (lf 46731190509573)) (lf 7449468971) (lf 5973368855) (lf 8389615723)) (node (node (lf 120409073885339) (lf 125357211287616) (lf 120409073885339) (lf 120409073885339)) (lf 12148162708) (lf 123709890928845) (lf 3195163)) (node (lf 106113677861009) (lf 1728707) (lf 13134568226422339960868) (lf 3244363))) (node (node (node (lf 647185) (lf 11543830572) (lf 647185) (lf 647185)) (lf 10920940888539839889416) (lf 647239) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 35737416622125) (lf 53332287332377) (lf 1711436586065690716)) (node (node (lf 990879889489084556) (lf 13893173320) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911211163) (lf 1826911) (lf 3408169)) (node (lf 15235063971) (lf 125908377247941) (lf 13208364209916567371814) (lf 3490135))))) (node (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 8412670172895966150788) (lf 8781695141208057757862)) (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 128104984289417) (lf 1827023) (lf 7449960551)) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416572945) (lf 14564368585) (lf 16980590812)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 1126004372998013082) (lf 6510338079) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 99135754527527676485861384) (lf 1908965)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (lf 129205167038635) (lf 696403) (lf 1007715)) (node (node (lf 18143619768341) (lf 13087703092) (lf 18143619768341) (lf 18143619768341)) (lf 11879653521) (lf 16846151899) (lf 3260675)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 516143) (lf 123709890961569) (lf 3408183))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 46730922074131) (lf 125354526933016) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 121510330785989) (lf 1728691)) (node (node (lf 972865490711134356) (lf 123157785346106) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550824099) (lf 51132995575837) (lf 3260687)) (node (lf 87046201075363972919820304) (lf 12953567392) (lf 15369789603) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005338443943) (lf 7315628109) (lf 15906726061)) (node (node (lf 86321931657363) (lf 126454307012636) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 1540282755513466902) (lf 1007675)) (node (node (lf 18143888236565) (lf 14227767363) (lf 18143888236565) (lf 18143888236565)) (lf 4228177943) (lf 139103322218653) (lf 3490077)) (node (lf 8264866511433774596240) (lf 55531042054213) (lf 1062977070778040484) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 927851487757353094) (lf 1908841)) (node (node (lf 1433735) (lf 1597575) (lf 1433735) (lf 1433735)) (lf 1044931881915957384) (lf 53331750395921) (lf 16040943847)) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702701) (lf 15101272217) (lf 8255299647)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 122610177917086) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 119311039013001) (lf 15638241449)) (node (node (lf 11879587985) (lf 92369177608216) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 679955) (lf 811059)) (node (node (lf 18143619751945) (lf 116560312827956) (lf 18143619751945) (lf 18143619751945)) (lf 434227) (lf 68725987057755) (lf 3350935)) (node (node (lf 53330676293663) (lf 138553901154406) (lf 53330676293663) (lf 53330676293663)) (lf 105565935485086) (lf 1013431976714764448) (lf 3522871))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 8412526037914533249156) (lf 1925325) (lf 1941613)) (node (node (lf 15944596496389) (lf 94568469331996) (lf 15944596496389) (lf 15944596496389)) (lf 1062944631225090188) (lf 119311307415701) (lf 16510681304)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 169328347856932) (lf 105181121531399715726917660) (lf 3277077)) (node (lf 123705863954585) (lf 1597507) (lf 1876069) (lf 3375433))) (node (node (node (lf 24740957888517) (lf 10200743943) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663461) (lf 14832738501) (lf 16980484325)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 6510288981) (lf 16980598971)) (node (node (lf 10478164982626875768844) (lf 15301640259) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 170428463366166) (lf 139103053652125) (lf 3391779)) (node (lf 2885984291) (lf 46734412128261) (lf 1892455) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 44535120453701) (lf 57731139051561)) (node (node (lf 927837191354318982) (lf 1695879) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 14027432137) (lf 15906709713)) (node (node (lf 2080579607) (lf 116559775957036) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 6376104027) (lf 210014908956734)) (node (node (lf 10805829783) (lf 15436734566) (lf 10805829783) (lf 10805829783)) (lf 532543) (lf 12986944728738600517712) (lf 3309873))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 99517413531813) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292772) (lf 1744981) (lf 2023651)) (node (node (lf 10330573015638421454856) (lf 138550545711156) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 483379) (lf 68725718605853) (lf 3522821)) (node (lf 53328528777233) (lf 1441187619047604256) (lf 1859683) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 2751782947) (lf 1925315) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 10469531676) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 972894631594852500) (lf 1900760)) (node (node (lf 10404368998033204142098) (lf 13893107776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347742228) (lf 139103053766869) (lf 3473689)) (node (lf 123705863938201) (lf 811075) (lf 13134568226422340206628) (lf 3490121))) (node (node (node (lf 918820095555379332) (lf 11274616839) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920688686960707141640) (lf 14832738445) (lf 16980484269)) (node (node (lf 117108525703317) (lf 109962437656616) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 6510288921) (lf 1711436586065690716)) (node (node (lf 121506840682645) (lf 16912449603) (lf 121506840682645) (lf 121506840682645)) (lf 11585104751532957909018) (lf 9298167940976811278492) (lf 3309863)) (node (lf 11208532131) (lf 125908377215173) (lf 61029808365607) (lf 3408215)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528088969221) (lf 44535120437257) (lf 1908967)) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 14027399313) (lf 130857723297968)) (node (node (lf 253975) (lf 138550008840236) (lf 253975) (lf 253975)) (lf 12953460909) (lf 14967087323) (lf 3187075)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 12986944728738332016672) (lf 3473717))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 125906229469349) (lf 647245) (lf 7315742763)) (node (node (lf 12013756563) (lf 10201194520) (lf 12013756563) (lf 12013756563)) (lf 95119232770189) (lf 12544182333624451366932) (lf 2056403)) (node (node (lf 119307280490633) (lf 109963645616186) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 68725987057741) (lf 3211529)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 7181492323) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 3539325) (lf 110511187370117) (lf 110511187370117)) (lf 6912532515) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 46732801187861) (lf 13892812828) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 6376022039) (lf 8389615707)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 99517749035156) (lf 139103322218709) (lf 3244315)) (node (lf 123705863905425) (lf 1859779) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 647199) (lf 12080021511) (lf 647199) (lf 647199)) (lf 10920940892388331929608) (lf 778319) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 48933972287513) (lf 208915598770268)) (node (node (lf 990878240020267148) (lf 116561655005256) (lf 990878240020267148) (lf 990878240020267148)) (lf 138001528610971) (lf 6510338139) (lf 3424553)) (node (lf 11476983971) (lf 117111747289221) (lf 13208337187768711561254) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p1717780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe426877e970b09141b04b838c32179a4eec9dd0efd1f763ee8446970306c41dd4a218f0220f43ab47eb94421faa5bfc5dd16fb205c3be4a7d8b72175241fc5b9094e12fc53e883f0fd12dee35a86d0907f218c41f4b798a221b525bbc59502652dd627e81bf02652dce06f8b718a7a2daa5b7c5d90d5a12fa5b5c4fb16d52db61f38a9296d70f9c2614b6583662d925b4c50b0c5a1b3a5b3c4ff16cb015409c4b638a1e1b4a5b0c0d9097d2d7e0ea870b08f206023efc8030e53111c39487de8eb320443ac49cd8d7a17144e6870296bb04cc5adc3b716b327743aa4b57854e0b3a5aac3311421077e59d8241051a179c2f48471004a100a0e7c1cf03bd2d4e12e836896a300e401d836c969f2b8c37d4b4d8bae1a9c37c4b4b8c26097413c4ae784ba185413e4ae595ca1c142378ae69693189c3684b478abe140c26d47f581b20d5a129c8630fe9092e125800704a52d1605d8b438a4a05825a0c1dd06460f2a59fc62f167b0904146474d815e025a072c00101ca1c74427874c9677090420085e896731a3c34e4b378d1e17243014b3583c216d2599c207069d2cc61cb83b8943b28743d8486190c2218c3cc4b2f93c6214a189c313012d2cb633185c50bc92cae07d84d68fb30ca418a80968e3f1c7c3ec84469653160c38c4b2786620d3a592c36b06d20474130825f13b12c8e36d86f896430cc41aa89ff0df12c7e426885895cb1c2c38386650cea2b9258ec4a709cd2c6e211809d08412c6606c84ff06a21ac425f4b178b7217f258ac6e706e92c4e355871696231a9c35585d9161f27541a74b0d83aa075c4ad4b0b8d6a1b52584c2f505d60a3a583c8590fdb21343f64b0587420daa581c0fd06c12c0635586fa95ff0fdc2f247678fb6111a39ac7350ecd2bf628386d495f719bc4ae4af985460e22397c72f0fc52a9e1d58aa695ef160c38b4af5832a2b661c2838903322b62579c30b012d2bc63dd8aef8dce2bb62c1873b10c21c5a575c63915052ba631986ce95cf1bac572c6ed08b5143624e850d0b692b8e51a885295c30a3c0fb829095bf286c25f4add85460b2a56dc313051d2b66177809695af170c2f24ad584620d82569c23106b51d9642b876495a30f04567ca8706ad2b3633785e69597193c295870295930c6c33b86a4958f08dc562c31b05212b0e238846f0e052b0628786d6957f0e341db4abd8db6196437c4abb93d217fa55cc6e10df52ade2768a92956b1b2c2094ab38d6e179a558c6b507092abe41e885a955b0784287814a955727542ec4aa985920b2c23c8076954f0eb404b4aa5903620f43f74aa385d2066404b4aa18e661e7a54fc483090a10ea3b4c7390ed11e4e41e8792953b0c4404b481790ae205a54dc22d06b52a661a1835a952f19dc38247318e62203254ac6db0e292a4e25384be9523152437e4a8f8bb216e44af475d90a21d723c7c8570f1d1e463ce884d0f2128ee51d87ea951b0d14074835c951719f43824a89876e0d34543c9bd0f791e1e4288786950b0d041ad4a838a221b5a540c50714ff18e436b496992d2005253ec4a70d6529ee24e843a94f3142c36b4a779136262c04b4a758966030240cc84d103124f649e8885002929ce192869e94e30c941474a6f864a1a8a2fbc5f70e2929b6365861b0d9d29ae31786d694d31c4c533ca351011299635a86d294c70d141ae4a6193c61dea52fc5c70bd1297607e8a5b8d760d7252cc3011221295e09987a58f4a218c3a84a558106111c3a188510fb5294e22c857694a31aec1af4a4f949e1e92262c6c3098a17a2527c73b149b1eec1dd4a4b8ac21352524c6270d9d290e2818a42948f1bbc522c56d0e0d290e2af84d494831b2c30d86d0901f20444074a3f8a121b5251ec59b10ab215451dc857101528e61a280f106b928965128860904b213441247af8e721eba51bc53d0372166a51ac86310c128ce0828362946320944268866945f1bbc3644a2d8b06166a515c8670f5321343d44a2990ce289e42687f8944b218c3dd40a78ce60c8416880a70d491e8e39c87a28be70db42f984e8944704d43cdc79b1443215c3a94a1f8d661bec41f8a1d90c6214a50dc7f10f4128662a486fa83bf077c04b4a17907e1aca39ec325039a0f2a02cc08300b21d04427873c942b040c1b04a1380e20b423a5c0830e5e1d2a508c215069d283e111834e941b07440f180969417193c37e4a078c4e281a504c673048a179a503c6730bcd2816061835c940708741a74a0186621bf41a889ff938a21623f8c7350fe127f6198835093f713b44fcc4a7097927de16882cd03f20aba4fac3bb13e71ef44f8c85710a927be28486d293db12d436449eb8b72086412e85d70bfa27a640a882190c620824f3c30104ba0edc1b489e58f76278e43187a493c30014007824c93bf18d436849dd909a1efa4edc16f02da01bc0a9815113b30004041872110a21d0a392c0010e471c9439149d78bae27563cf89d3907a206a4e8c32f06a11f1639c87c4939f215c3f549cd8aa6158c22d49cb81860d824e4c001088e1c8c42587dc938f157c38149c58e621e724e1c6e10df1270625083270d4526fe3d2836a937b215c3cd49bb86fa0b324dcc93f129225141f384ba88af115c00a49b78d5e0da24dac11b09ee13a22c2c11f0b0a0e544d9c4e70d620daa298c5310afe166a4d8c3f709a5) (ReplayFast.packedGroup 6 0x25ac4c6889d13b1243e18b83c28ebf0a8c3af801291eb0cbc431835111b326f43d345298de614a245dc349068e115244dc333066a1c92447c47508e21362186c30d063a223a44bc6bb1561224e1a48a74911f2a9c04b81590701057e29286f302be222e1a3838890f31b1c26c4863865e0daa42bc32f06d1057e379845502be0d241c446078c0e1adc305415f82be1152428c011108d1dce2c18bee8e3b0f6426c42298e3a1c943b987dd0cae08a2427c2cd0592199c33980130012093a426c0111081212e3708b209093023457a4015913e0052422c8ab1089210e438884290832224420483d910220f2423c89b12d120de4538836904f21d4413481191462042403c879100d200643e88008f9b224c3e6445b912e116a3dcc0350f710f3e44683ce87b712141ed4413890a104a207c485081d10462428410881b11f41e9840c88b7223c22d40138026116a004c00908b50046008845a802b25b400a484592f20052421c8bb002921064a88014907b249c00a483792ea0052413c8d9002920464b88014900f23d400a4801921e00523e6c96500291ee6445801488ab115400a43cf879e00521eec3dd0029112e225801487b30f6400a472d8f721cb23bcc7b90ef11d8e3dc8762888f201c2234083900e020a000c80700011c9e41b87268eeb212c3ba47c790961f323b3c8510ecd1c8642887208e6f213c39b401f8f8e007a3c2c7c70f091e563e387948edb21343b647d3909a1f4a3a4c8570e911d0642b87408f67215c3d947fd90221ff23ebc8110fad1d1641e87448fc320f441347d5907a1f5228ec8630a3907d643181f48d6721143594771908e1aca3b7c8490d651db642186b28e932104359451d90021472223c7e1088d07d63b681f48e8b1dc40fa47418ede07d2041c74901051cde3a080828e571d14041401f8e6e007a000c72b00011c9e39380008e5b1cb40004bfd89ea309a5efcbfb17f92ea601c8ba883bf00240ef4bb5863a30223c6c4810f192d7e1eb8bb495cb0f645724af581262bd24f5c61313d5016601b8058939b13cc62249bf8aba26fa1efc3df13992d5e2b78b5e960b19b45ab4ad586862b52569c3371609098e01d8262892711ec24943f387a20fca346c4810d19015e01b8056881b00f4206449588f6125255ac34315a50f6e1ed8ab488070f642014069807e01a2032c03f00c9019e01f80668947120c25141238082048a090c041024109a6021826884d7010c135440587b210122c7c4870b1d104e1ed8412881f0f6c207469589121a52208c3db08212d1601f8bde827700fc09d417582ea2d12622c4a70236139a1c3c38701052c7e2a48b1e9887046c1b647218e420002620c2930c9e0b2a61fc3e7084530f612e827c9877217c1bb87b78f8e1eda551c3770f321ec643187b0815f02bc5514a1790c6285a61cc321061e025a3edc25506d91d7e3788382854b0a94102472382ae0004391875e8f1b111c34687db10a220ca397c4470e5e1e3261bcaa106a130d623a8477059930ce4ff835697432e8437d4c31915e08744634c2f88d611d43504c2d8ce617b2615c58d0b122952614c4b909751dae3b58082984f165c20b84e48387020c0e1876b8e82213c3b54c258112021c1d84b1f81be2c7a611c487090616ca3a3c6db0df505160238144870f20dc3a34381870e1b041c04c21843a246a60fc32f16a5148e2918525070930762c18946983701c40bc4c198db6305e1978b1e982b19e43504c0983c60f325fecbfd1811101e1ec840698270d4c3c0c78104f130465a5878106a5303e17c86a089731ab425c85d8981b1a143514c0b8812300a290c52101811e7636d879c98131a8c35284750c8a116a603c1d503c215d2602c6850e29300e1f084329803088c10a890097ff0cbc5084bfd87b20f6c2194a9d86462a725fdc48909061a8a5fcc6fb0d5212ea5fbc4a709d12cf62e186028af718a42f245758af611342ba406180c22cf258fc3510f3b1e7458f86fa97eb09042f34bf384560a8c1644bf186620d522bfc4ad0afe13925f7c6db0e2d1c76427871d00012fb608d813497d710842728be984a61f3a5f3c11b0366139c3fcc59b0e631cc43fc452182f605e429084770ae12f9635a8be38cea1c0a09dc0a9004204ec0324be1862e0f125efc0a9004204ec0334bdd80460d8a5edc82110a52f66410877a97af0d445eaca1b09792f4e31a86d68fc71f8c2234bd18a0e0422098c3510f3604c25e7c34106c12f3609b8b5907812f2e2dc861316962df42eb4bc982721e6c1a84bc7865e0db25e2c6b909a52f0e2b684d4978312442124bbf97662c1e58386fa977b1b1c1b04bbb86be1b1c26b4bb99036175a5dbc4a709e20f9c25f8aa50ba92ed62df85c113912ece29d84bc97630e3419b83b713cb27945ce4baf8c6629e25d6c6a909792eae197834e9753045c08a89d8974f08745d2c32f06a529f61f38a7c95431ac425e478195421e025d1c6fd17432c1c25e4b9f8d6a277a5cec11b06d52e6e20585fe97330c741868096955f1bdc40dcaaf10352e5e35a8b658a061b4a3adc50116c91d5642687548e731ce43ad47438e86020a5cac79b02712e4e07e835c97230e2c1e54b8f82060d724dfc6bf0b6a11a4269473b8e76046c4df4b8d8c461b3a399c7330f012e2e24980830fca213c3a04b898d820d6a5c3c9dd0501)) (q (ReplayFast.packedGroup 6 0x9743098c6a96ef046c25384fd0f321e8412987590fe22dda63cc25d18d716e42ff4b77939a2ddc25e40bf81b20cdc1d080bf17392d5630b83e716dd02fe37387a70f5226f44338b5506a61c5448f821d0d0a0c7c4d686730c4e1a7a014c93718d6030c06988e9005202fa635c94d07421b9c19b8c6b190626a2635c3a10dce31ac2d7857d0e2e28a44e64c6b89da142c635407b80d601ec63c4c5d8012317264dcc5906a532663768706992f23641a9437b81060e1c3c587610536055c1bd4ba9809e06f409c484d8f5e2e7203dc06b175221341d0807a83eb0a5c2e081f492f3012413e434d860601b415c407b866e325c4bc8917042a01ec3d38b9c80f7262c1a589bd0f660d3403d80d111c125e64c5807912f1325e19b8c5918cd325648a867518ff002463f4c9380222042648c0d9191f046c47a4c8d895612f2426c3a115622132645c92d0e161c1c33286750dda32260098011001220f2426c84d190a256c4ac83370dce2e7448587a70f52205c43387170afa16bc28589530e16193c337895d04320f9c30b85dc990f004c00880091081321619b86e719072e7463dc7a910ce2bda426c84d125a1c2c38380790cda1a043768013002220f2426c70b0e0e1b0442683cd18bf0b141ad484d8e0e1bb438586810cda255c03c801310992bbe51587148f1f2bbc3cc407b8e161c1c36c86eb0dda0ddc0a7817b02fa009c23c8011021901ae035832f00f6268c465878f129901ee197807b128a22d4623890918ce0c044de87bd166101ee197838d0c1a31ec62f8c671132259c4c4891715ea08543dd834d13c61ec451a80d101aa01ea63dc8b118e72bd43de89bd1421319e06c835098bf0e3462cc73b0f311e3e06c83510f1e1e6262bc8c9187f1b2c640406b80d6253449b8c3f123e317c465407b95a60454633807b17cd20e604188390d1930fe1c68337119630fc62c88e8987f30fc05f80ed156a211205fc17b06ba02fc1a1884498931f543ab406b8c1a01aa623c94300f231ca61fc07301fe06024f2c34501da0d7243ac617187d183633b870a833f190c000c0010f160a6a03cc7070e161bac3768681001101ae03580790c1a067c490460d8c1a067c459460d98be241c0cfc0ff00530604014836280f301e44698909128a22d44f28c4718ad01e6035800300f222c446188ad0c1a31220b7c6cb171901e61c6833718be3164467406b82de01ac224808b012611444968079030205f4076816280d701ac48488b512420e5c18087070e161b6437586ed18ba11b423c818102fa03b40b1819f0b62251c0df83bf0f7628d460e871680d721d445888b910de0e3457a87bb146a1ec44f1833702ca1c1c38586d90c9e31ec569806b0172063410b8c669903187c3684875871a1c1c38586eb0dda21d44f187bb15ea19d463fc0110026200263ec6e715ed1e3e4f1887480d70c0463d83b9029e1ef40be878f00d60ae263dc30107720ddc3d987bc9397081c4e54af586020ee243ac337072e2e72438ca350e2905be57a816f10fa21d443884f318ad31de5a98a6104f12f9e1d0833717ce2b4a63ac0130022210a639c7070e161bac376868118bb004c008893c9897004c008882697cf1d941b449798e0e1c2c37586ed0d022146009885082df05bc47788cd120a317455888f082df25e457a816f123e22c45f38ab112152f9e46780d3121213b41c68c4b1702142c3df89190eaa046c5ba416f92f22bd40b788cb116a22b43068ba9956222da306c38d06020ee43e1880f09da183428588c514eb14f40dc8a2c8c1b0e3419b830107721eec4f18b5311921b2c20784a706d2095451a86e70e2a1a1430685b7142d05be57a89e502dd1d9612d8ba882df2f9c63c833709da23a445489771332034c53a850b135214f40d9811b02661d443a98c7313c61d941ce816f06d92f9e63c84ed18f629d42858c77094e31d429e858317cd31ee55888d498f324e4558894c94eb034c2768a7518d731ac4c34a7581a613b453a8c778d6a1c1a53aca750236254c02a8c6492db0e744b64c7592b629d63688a750e152ec60d88bb093cb0c0427689e50a16315c46988e3037e2ec24f2c30109da312c4f288d298cf0cdc3738b1506ee1c5c14b851b0e4525e657a8c7512f213cc633497992f2241263ac9791195319e6378c6698e70cdc3a8875313c61d941b4896d02df05bc12b806d13b531c614a89d89753095c5d44c6f8c661b5a636c219179531ae02a811b18c9319e6338c6992f22532633c979130e1b4c19b86cb135e0e845a9840b094e046c3d687fd09d1318e08d8c6298cb04d43a88c6393c62b4a623cc4709e622c2623c30109e6311c45a4c6189de231262fc30113cb0cdc1c689e5077131764578c5b866e0e3462cc9e51701315e0d880d306020f043df875518ab046c0994c538c36170c628c5e90bce313e2388402989b0a5c58a4c4b81a606c4625838d121224fc180805507822d6409c4c4b87761eec3df89e30eaa04cc09c804900aa013c4b1897b127e25b419b8ba904ae0da2624c8b1116a0c04623c337071a0ee43dd89e316a631164648c278d962c8630f86ce95eb251446188fd1346238448b897112b22ac6385870716f629d634c83cc92f32994383497584320a024b8c1b106022ec24b6c33704b60da24b4c8f911e627624b2c0710591254635f84d4924f) (ReplayFast.packedGroup 6 0x8fc317835f0d761b426edc9431bb61bb43758dd118ba37762b1870a9bb71c1c38285531ba137662af87069baf185c02a8dd58502288409b4dd3847a08b449e4dd1928619a433d8c5c9b8f0d7c5dd83450686371a6e7c8210bfd37362e18608970f2e1c1e04dcb983a13d42058397093537262b48c5c959b18ac5664dc788020f621cac395035e0eea6e2ca1b06a10c9e1f3861716d62a942ee42ed85da0c9a658c22706a5006e00c801b1961370e1a4815b070937065ce8dbf9ae627326dec0df1b790c9e0ff82aa86270c9c18944118d9e187c31984109b7b0e5c47a4dbb865e0e5c1b54b19937a273c58c4db9805a04223e0c3bf0fc21f025b0c21d16c21abc3568cb195be0d4a607cdb901a6183c30f86350c66189c4d78905130e26b427f805507ce09745f685b90ea21d4c3ab8821102e1ccc3ea85fd0baa09fc65886850c9e303a5b0c21d16c136e66da89a89b6f1fcc39c8c549b6b14f46d9c0d31b5f36bc6b64db1939e35b26d7c4fd0fe61ce40d98c549b5b127421e4dab8ac203dc26a4da984ba2d4c3008da78fc21eaa6d2c4d309aa368e01784049b43157424c85b49b3f012406781389b3b1aac38a4d9b895a12bc4e4458b89d213ac25787250b15366615482048b171f742c5872a982b0ce419d87208937185424d86af0d5a2d4c6b984e4893709742ff882b10521ebc3fe8b530d621392190c321093630526cbc3f70bd21b0c26b4d9589fa1fe44e64d938b5e16d42be848b09ca2fa42124d918c2a102c211842507c2122c2f2869d0b6e1a142fd4d8f942208543cf873315cd36366c3865910b7274c42d86f89997094c51a84e519961c4a6b1c5e50bce00c4201844f0932358a6c5c5130dad362618f83cc9b0f19646594d858d9618243018d8385ea09a26c0c4bf1aff1fac09a4d7d8baa1ab425d4d7b8b8e28226bcc49d0a1616d23b1c37701720dd41bb863f02ae1d8c3f14b6781a606c45b34d77895214cc6b086fa9aeb18b453c4d738ffa1eb2534ca690b2d35c61ae8363068a0d0c12282491001357e47380ff1abd2a4e2798a929adf03b41b04d6d89e627e2642c3a1190935ae3f688190bba175410386ad06c635a606184be9acf13f45d94d6593e21bea28ec1550a39358e352869d062a1a526b0c8590fda12ea69fc98d1a7d357e47380ed106d35762e18a0894270c745094d5b895612fa6aac1870322166a1c8c3911aaa0eea6acc0ff01da211a19fc33f09561d2213cc2e105b209e26abc6e1143135560c283769aa70b643c6439f866e045c1cf4d518d5a17fa6a7c7dd0b7a1c926a6c14f02f5352e17f8399077135263c387429a8f09141ad4b6f902e273c1f8821f16dd35161a28842905f197c223882e9a8712a425d4d418d121c5269fc89d12d6295269ec30703760f023efc1ad022e04da2a6c7df0a9934ee0c683769a73238c07680ff002933366668d0d14a934de4c8896f1142295267fccff0e1534d63768cf28ecb0da43b2836a9a6706ec3954cb1891612744c38055196100ce03980328cc30fb43304d3185be0db21cfc39f06d534be342864c9a5b266c009800900222112695c1bf077521464c5885098eb1bb437588c1001231d2694c66f0e05349e37586ed190d349637586ed192719bc6494d238cea321a649c9930cea004c0048c929a4319bc4994d1f8cde246a68ec6eb0dda322268dc6810cda322268cc3a9074e1d0a63ac8c10dd61bb463a480383720eea3e4c7c9097a118c4014d1781da03fc4214d158a5a166a689c039006e04da688c46108be130a687c47b08fe167a231c4bd08c612fa401c7291006153a686c3d507a212fa685c1ab07220eea1c7c2ff071e0ee23e4c4a90a2e12f228ec4a90a5a160428e43f38e6e1d0c3e48721095612f425f846307e534260c4818b0e2d071e3b581c69a0f120423f87129a0b0f541eb8a169a070cf468143a58dce161c1d24d03841a16f425c8a16805300a44828d018e161c1c67fc6eb0dda19d4679c8fb19e533f643487e10bf533ee3b6886699f303fc67bc24306c52dd608d858316e933d62c8851299e700240098011100d33c63738a1699df0e4c512ccb7144a0eea676c50b02dd33ae1988c6699d31ef41dc4ce78b061c4a2bdc4a70e910e961d2871687eb0fd42bd461d87ea18742f24ce58fc604643a54ce387262bd2428c00910a133861c98b8099bf19bc3854b618bb2207c40e87a30fe20d4c3588b6099bb193c3854ccf999e269a643c957190d336e5bd870699b313fc5aa4cd78fea1e6c5b34cd581b2334e4fe89bd0f7a33461c983ba999f129c6554c4b8012312a610c2151841333601c80370269332e20486850c0533263f0879e95a308545684cc787320e6c3954cc58816108a661c5b90c26175a660c4930e3e1f9265fc7ef13a6176265ec81f0bb1325633b8c94997719ec3348c8899731eec51a8cb78dce0e4c57b4cb58c9e32ca644c92d191132ce10c85d699630f9c2134caf837e06c44714b75894e13f45ba84e7195b094c3a84cab89fa034c29e84bc9707170c5c14ca9980a180a653c3e10bb132960668ca381c22722650c7131452139264fc3e70bb102fe396807b8a5a14e43f1406b840e0d6a014c06b00f6268c4b088cb129a02fc0144c9d82360cdc3cc87a113c6094c3ac8b9d06da13a409a839f073a097402a804f0f8f1cac3e3840c9907))) (q (q (ReplayFast.packedGroup 6 0x21645f44d658db61e9c3d489f110ce2fa637d859517dd2c8641189cf0975106612e8ae7083217fa0e7c8b5039e252c3658b211373143c284894509da26d4729894c910b0c1c0e083c089370fa41f18b5e861f214c3568dce839f073c4dc89390816185412e89b5129a1b6c6e5850f053e25242dc85ff1aca208a14fc6270dad073e4dc8939081626d44a6852b039e2514278853b0a92251c469850f03ae0e5c24d857d0b5d073e29589b5129a26e449c85090c2a10544a188850db6372c36b89ef0c4e1ae44a484d509a616e46c680eb01f610146c9847308e2242449e81cf061e0a7c16649b9882a26d44a68e7113722514709894717d2393460bc6b913dd2fa64dc8945182e105430a8e71137225147098947081626d44a68c1d0db627bc27a86b909ae0f845f481a714792fa60a68147008e044c2118be909d5384e13681e10dae27bc35c8d930a56154460b814d09ae00940348087015a163c2d94c17936a253436d80c301fa305c4904d938b6a135426980fb08d2189c20249b99ce2102c30a825d136a253425384f11c26251c0f089b90a5615246c985af11a6011c0a68aad01ce068c09149b98dae102c20a89b91c31384e27884a70816185412e8415136a25342c88e129ce313b428789470a12251425389b5129a185420a825d0816384e29d89b9129239c425d83e11cea1fec7094e758816185412e89b5129a1f842ff85b70d4e189c2f28c1d0c9e139437b8e7393e21fda727ce4f0b2d39c6253840b0fd2094c70949b98b9e16e44dc85ff1cdf1f843f74e6d81a206c45cacb9506ad39ae061852b09a939a61ab834f01aa226a574c50715d1399e2b085ae9ccb18bc3684e638ca21f725b0c3e716c1216e10e85dd1622216a730cadf06ad0e6e1cc839b14a9397e0df8a2c977f129c29d8bbe9cbb129c06c8bb2947b28f437d4e5b946a2fba5acc3bb16b204da42ac8550df53966010802d0519182e312860a9caf19445914c6998d2202a72ac71315c72b8c5914e53894e251c29d8c1d0db61bec429885910ba094c3f68e51901e2ff425d4e4f8e621392726c52b0a86135407b88d29c9718e427c893e9c932fbc51484ea9c8f150c3a34de78c66379a52fc62714bd3916591839713e937866f084ea9c871b2c3674e418b8e17a42f3867b0805295e52b8862980b28d46024dc99b9234aa70fc7ad0f521ff44338e1e9c7f08dc1ad4e159c2a179251dca3b097538de3718e369c7b129c2724e3b884217ec41087ce9c730fac44d4e378dca295271ac0f506b938ce2e486c89c6303ec26b8025029138be2ab84d49c5b0fe45954e2b823638a627b8b9d0d62139a713c947183a046c1cb8e2099af036466b4e258c4e179423482eb8d4a1a7417586949c4703443ad4cc3843a330a710c4f71a561eec1298a351c3f139c3548af69c3b18cc5414ca58a5a14e46524dcb9b96251a70dc6b50bca179c5618e158062100a709cc1d09c937ae30885b91c3d37561978e129ba31b2c31286d09b932a1c1a84a03865e280a5c6c6cb0a0e2e32623cc47121131a64e784bc98bb06fc1df4b898236375414081a70ef61df41e389e3102e0e2c2eb86af173926d66348947171222d427b8dd10c1e18d431386330c3e23bc4a4893f129601542058c5d128a129c1f384230f9e094c4da4c5d928637ac33286751b92326462e4b899ba238646e88e15171214244a28511127e0f9c70d88ef094e13b46e8860f081616e470e84e51c3f1fdc3fd88170faa1f842ec842304e217fa70ecc691839386e31a8dd09713374463486d30d761b2c60e894b171237da70bce170bf52e266e88b891c33189c4a44e17905220943fe886709ca1aa46734b8984ba37443078c69128e16e4319893f081613d42ff88231052205c3fe84e5094e25145c4864f1bd52e262eb8207043a0d6c490411197121c12085c10b000a0442191c1d906460f326fec6eb0e0937467048dfd12420cbc63489471ba22a0c45a86d70a0e2514709c0d916ee319a6e8c93f1bfa24846348b7b0dae30742058dd09bdf14f47084dd189da1c1c382852b1bde384c4a280df094e234c272855b0fee37444e789b89c2714242b688b501a2234a6f7c52b09da0cbc70889450a12155c6f788b51ba2242408d894904460d4c70784ea9c23129c25e8df109c937f663486d716f61b4427687070d761b2c295835d1296307406184cd128a129c25e87e904a6273427288b50816144449f4df1939e1fda6edc0d916ee2e9a634cc690dae1b442858e1098d3376c4a48c69128a384c285893f1be237f470ac61f1295384e3698baf1c231b2c4a58ddb129231a44a2893f1bfa37c63278df09c1f1ff43d04e0d8cea1c2a705c055026931a628186f50abe31a2704c94b1c0f1b2c3684e058fe21eb26fec6111bf9380e06c88f49bfb16e425384f11bfa0f9c2958e018baa37fe55284ba9bfb13c420584a70b720f9c5db85d5102a207412987d709d2139421084230afa122c09485ad0a1e22d25b0c0d916c137ee2d68df98336163a6fbc63511dd37d63f581329be7285c3cc49b9894e12dc49f84f1137137c64a187050e161bb4375856318b937be6f58c470cda37226f6c7bf166137ae382870b0dd637226f4c4e7195a04ca6f3c50b0d9d37264a185571b9137960d981329bc7102c24d4ae58cde1c1457286bd0bc937863fe88289bbf) (ReplayFast.packedGroup 6 0x101a76ec6850c0d3b167628864960f1b6c5834edb90ca3b664f886f69daf194432b87e29dab135426980f107b13b4e42c8abc9da300fc021828e9d9f1fa4129858313993b3625380d30a9219645d14a3d8db6160c51e4ecb9a321d0c2c3871698d331a42cd4ec995c209aa63dc11b074231ec7614ec78d4a1a8c17a86450d2928f62a181b314793b164f88abc9d870cdc1d0837098c3318427984f71339318663088c2876b112424184851d7610ca169c4ed0dad07be0e083b506ea07bc16989d89d8303540258138965f0cdc5a98b2f0df53afe034814a9d7b051c010814a9d7700942034eb991fa13bc47f4eb78a9235b25b0c4ff0c2e2d8275ac005001e093a759c28b01560a32758c0df01a2230a757c5830372312e36d85431479237e46f8c4a947728ec2cb4ead8d96189436a4eab904a219c41487fd09ca1aa43894e17881613d42c18e170d4e1ab4650474d832a1d32754c0550a0204e2753c6ef0de634b274fc2ef05e60812740c093012a0ec2739c2351531398e74f836c9c972eb437b4e27897e1ab42ea4d4f8b76353a6e7cbb9157914de29b8dce81930d5c1a780c901b61aac1998b010e4a1be429b854b1cc538260a681970291380e26a84d301860f8455583569bef03241a84ded869e1abc2ec4dd38c322b5a6c9c21d0bb9357630c8d5c9aff15bc5f14c4385a20b2433382ae940b07645024aa1864a0a2a502c1cb012d26d60ea83cc927f3544272493b8d562e72477c9e3139e2a841b542d78d521bf20e7c35f0042019a095c9b5129a1b6c16b8047140a23bc0e7893b12720e5c49f89e30c6a310c72286f90256217c1b787c504aa2cc417c828e9887281447789b5129a1b6c49d8939072e24fc51a87150c6a1a143278c4312921964484831b0d3d310e50288ef127624e431a86d7039e290436886b71c4e17942f385030a1600c460ec403089e389249fc93b12720e5c16b8047140a23bc0e787bb0fd22cc469583bb1bee0be44a38ea9025604bc36b82910a162a4c701893f12420f9c11f8948927728144778635127628144778dd105ae011c1478ae104d60bcc1e2493b940a0c9447748d38f32278c62148838dba195437c42d79afe073c16b84f91ce50b5e6bf81cf02360b5c60e8939179a374c09a8883128a140c06181b111a6292c35c83971bee3a02441c9b5129a307449c82d7039e220c49d8941018e035c1cb83b91b261eec39689e306722e726e9cc1d12720b5c3aa8dec9aff307449c82d7039e251c0df83c10f7e1d5408d84f7026d307650288ef064a30746bf81cf136a253471483cd11a6069c753894501a6152409c8db10ea535fe50288ef039e13b472586d685af0b5c17c81cf023613cc7048939144624846e98d7f1ba6129c0e789b5129a35b46b38549128e234c714c1db0799374e50288ef01860d8c1ae83451ba5288e279811b065e03645118c669c130b5c0e784f30236382450288ef110624ec4a083971c522ebc49f8dd112963a143ff87c50e721ebc1dd813506d60dbc0dd80c701ae0ce416a89d885af251416b8ea89bef28146fb4ea9928a251c753c503140a2f4c4774ea5865e1b6c08d8b9d11ea1e9c3d480d113e2219c59186fb17de1c5428b84670c7a153260ece2915030e2c1e242d7940a23bc5408591039e24fc08d8e09140a23bc4da894d110624ec4a08c1d1c520b5c7528dd112953a9636d84f7081613ac3ff87f7144e1ce44f88867026e1bec67381bd0a5e14fc3438a549c130be40e78e0909f213dc49f8baf128d382675286b1039e045c75381370ea2094c7044ea7839e069c0d583cd12713a960e783a9173a1ea443389b5129a16345f74ea3881613aa704c58d09cd2816502894b0c3e28147044ea184b6095c4ec4e9f84e204d274ec5611496076c26985b5020211a42024e6b86a239ac37d4e5d863e19cc2f285e70d4a091c2348402940b073c4da894d04ba3a7474f84ed0a16141c4a38945094e14ec08d8e0512423a841b6832d140a1fa41298e5c940b281425e4ea1839e3a7c2768e9d0a16141c4a2811b094e1eb43fe8e5d983a139a702c11b065e3974702836c9d3f31bc74ec25d039e24fc74dc6151d33046c27c840b1d2a13a435886ad06da3a5e6d385fe9d2b1ffc3fd87af0fc20db435785fe927b0d0c1a2893c9d271f143ff4e91837e13f429d859a9d1f30543a1443b8a161274219843b004a019405480ab1af216cc28f8bde9c5326d44a686db039e046c4a38c1d15ee21b443587af0ffa38a2746c1bf15ee04dc39c886c9d171ac42744a678e2e299c2cd4e898ca208344e44e878e2a28ac1b74e858236102c5fb4e838206292a740c1cf0daa0ee428187bf128e1d540df8e7f823604da73ec27f14c20dba73dc1351cf3031c06b87209cef30541b64e7584ba0e5c36d832f10ae35943d3885f10da26f437c86fb0e2a2fbc5018a1108ce1a1c28b882e9acb0cbc3e287a30f5e35941dc4aef8c12180c12a868515de215a0e7c1cf127e18cc45a81cf150624fa739cbaf127d26e628486d6839f22d40e789b911dd39c636f857f1ce61bea4dcc9b917a5394e12a8e4d840e0a2a70cc62f0da9384e35c84d69b9f1b7c37d4dcb8df61be4233852f0fb9364e3de89f10f7628d436d8bef0e2a2c8c37d85170c7a119c3f14d6586d209bc1a74be98db60cbc6b2836904de0d3c3cc89c5146a)) (q (ReplayFast.packedGroup 6 0x1d416381de863300345f9831915e510f651a8772886b10f421a8623082519ae119866b059d3a7e0ce80af05d2025c055814c8c9b0d1c151838307120674163800d000e057461c864c8cff0d1c50a82a3001a001c0ae867f03be0e0403a815918722fcc7b6467f9d3e003416380af0cfe067461c467f85460034003815d02fa222c2b580128cd719ac33f4f75934a23fc4988f6112b53dce1978b9c9d3f0b1c1a38a1505460034003815d0c9b3dcc7b642c785460034003815d068e01d40388013154e173444586f1033a0ebc74f82f7058e19327b9c2a3001a001c0ae834704562fcc4b28075002617344458e9f033a025a7b8c5831cb53dbe340866d00253db61668679109d392647f88f7120a240c45785830816046c7244a158462285233fc67f00253dae499899112de26ac73a895c9e6b0cbc79a8b529ed330e41664f679a963cfa7b2c3f90202135a7b1c511081d3d861dc8f5f950e280a7aec70508ea1c1a5e0c05317813d6e1d0836895f326f44f88b0106a1294e1a0835c9177113c52940db81b6226a0aec15d0de622ec57c49b18a0e26c27acc0d909792dbe06b8b6e9eaf0eac1c04f558b06299a721c6270bda2acc35286cf08d210ac251446d8d4611b434f44298c3e181c35187410852390a7a9c9c51da51c4e332870a85c71c5c17187129ea306f402781369afb19641f38d7c9e9f1e843f88d6c9e9b0c941e6488b8de2222a7a5c6590db61bf27a4c4d10bc93d1e15082c89e8b156c3834f438cca1c1272dcd2b1cb61eea7a0c65714a93cfe36d8e5716461bec32b852f14a91dae2a484a709e22e82105c21b04161c92338c6710cc634b20e2c76b03893cf64f28a9b1dca211279dc2310486211279cc5b904ba184c2ff882b104a1ebc4338f3796262d4a4bac61712e91e9609b87a506dd106610e85b9065e09741b687a70f56205c39987e108321762664c61319913cd63d7881e999316e412e8ba7199217fa77ac7f3103e3bd425f4f018cf2199c696468f854e199c347864c9dff14f406f84a709de2f5a712c50f17a514a60ae85289a1b1b0c2f247c99a1a1f226ccc6711c4931260288c4888230f6c2084ce78b9a36625fec4850912181a5c5c53b0db61bec4298a3519ce13bc12984a70b0621643f684bb10ba203c5fe8af705c62c740c784810072166c2cb80a108be2e2a1f9cd0d07e51f2623f87c88833185420c4e218b063882702c4f71c09363e1978d8e9d1f00dc7474c498a023122778c3d11e013a8627c8ef09d0b00ec750401b81c2006a615c47f1855390627c8efe98f71b9c63d4bbf89de2efa6d5c0071c81366e1ea8d9a92d309b4014475f90ee25a20efc3470ebd018603081de9aef13c4742443b8c6610ea208c04508211ba636f8d768a3b1ba428e41f5867a07d253ec61114f90ed61da8a9e8c171b2c3054d99868e366230ec5c30c390fd633883f49093021c42445058a0a36aa6e9c66f1ba535660818d589a2f03d468b4d1f8cee347a63fc91518fd3a9e3788ea6927b0d0449e43db808a0f6a209c04508253a3e02780491d1d325e19780d9192e0db2799cb9d1e631ebc3b7451f8b66147c2c74f2f87ce1ad438287070c9e14ac6ff8a7c9cdf16e4253840b09e20f9c2ff8e6f097d3cb608981a7028d3cae278840b094e16e430883e70bb2205440e82530fae1fc42748423097e30760898047018605225eac6b718a12cfe1248c1d0bc90b9e5ea83548523017459f829105ce09aa794ca1710293c9e07c823d06bd312624881bd084a312409b4e3180ba38c470481229e4b20846354f23854e0e22790c6b50d760e0a6f2c66d0e09354608d84f71bc92cbe1b68e950f5613a43f08d50949f293c42b438d8dc20e345974e9b84ba3a6a78fc0531e3b01344ec4f1b8246052a78cc3eb044e17626d5c6b91b553c5e2dc86110bad3c561d5838903f20aaa789c5831b813ace06c83e7097d18c65148ce680c318c40304ddf8dd619a4382440f808a103a146ceb300ce0a32627c56f0e150c461e283c706222812535c62f14d6399411f8ddf0d6e3c442f485e7099e313a788c0070042396401782910bd20b9c2e1826a9e1f034c5b84f0d8b6e09543044f0b8c4a1b2c28186d498d718446354f0984a613920e7ceb3039d327e30885b9193d3c1e248859e9e0b056c0bf4f038c2216e45cd4f0187ca0fac4e44eff8b7218441f38e851d2e176277ec58315ee3b1e35484e4839f073c14649c18db61c4a3a0c69f0d4611b405884a2852f0c9414b828b051e008c03380891382128434a86450d490a5e1928ec70b5612841e582f304d6001c0338ae084230cdc2dc825f052e08442ff874110453bee27487fd0ee13be6253854901a62e8a22cc44f08b13a5e3fe881c86e33a5c1b84ef18816046c6f085fa9afb1bf442c87ed103235f25fcc22306a92ef62598bbd045a08f41ee4b3b939e27c45fc45c59676100477885c50ad615640044ef789ae135423784049adf0d146b74ef593961762779c28b00460a3a778cb3b02021b0c26c4eef9aa213a20cac195078d3bb628386d687330e64345871498d306e429e8c689a8b0d8c1ae822d047a351253cc63914f13bae4f28ee5002a2a6e1a18a9a9dcb03fc7724ee9874231f222cc4590ae53b9e069854917413b9611e836299f71b9c65b833719f53b8e29587069dc3150c4564edf88e2) (ReplayFast.packedGroup 6 0x120e07c8362857b31743dd89e304a638aa04ac3e71525022e2438957057a263c04588c10a1e0252045c4890906022c34e863312fa187c4cb86351d3623ea30cc5b90cd50af630c84890906022c34e86330c6a23ec4be861f057a265a30cc08b0ce2266c30c86b50e091866244848301161a7430f89970c6625f431a88fb0c32264c4f786d3131613b432646718c32264c24484830116121c4ab869d0c3e265c2dc86a1063e245431a88fb0c1e19ae36d8d8c890f022c2418489090e18d434e464d87ce129c2c1840b1bd61392243c8fb0116120c244869d0c3e18cc4cb897d04ba19344c78397090e2d8c15e44878912120c045869d0c6625f430f89970d420be430c8993090e1b342d9840b034e1f04635464d8912120c045869d0c6625f430f8997072e160c27a8de28c33022c24184890c4e1a72242c3971cb5114e10a835688a3159c3854449868238d2176c245179d0ab615f8388850709741b742698b063a8a0ffc25f0e41079619b8f5a812b0784611408b85061144229808b1326324c33886270c32265c36b81e513162e2c4c78baf158202520f2c5090a0e02564608e9b12f9024e74984e481170a0c0ff864f08a611242e7808b0d06025434c861f132e024c48a81e506020f144ab40938c3e265c049838b1d0209a44968f35198509a637782ec83cb31b448a4095922a0864136864f0906122435182f9012a2f2c4cb4095890a025424486cb0c062ff42e5826881170a0c22886771e02022c61f89968117193c30985b903ca1aec12e82ad011625f474d840b118217fc411881719863c5c49682071605022e1368485090618cc283808b08662a7c1f080470baa207c3c283b5172624b21dac21d04f90ab62e7864f131618844be8633076a0ab4288850b125a2304702898e8c4316e42058abb14f90ab635d8483091218cc62f86a283cb09b4310895703ca25f43198b791bce23044c781bf0116262c29d85831b29022e242808b0906141c2198a9f07f201920f2c62112ae1b6c156898b081607944c78583072e3ce20f2c0930116120c2438b630a0616b4611856103c90ab63098a7d07ce0ab440e898f0fae2d8c460805509fe3312310c5b90c26114422984830892122418f86a30da618cc4be8621131e38a45b1850311be23044c580d3176d188636d82ad131627bc15ece9b11810ab629d8285955e29f2141c8fb05060c6c31a8bfa850723ec14289150c9e11442298635057a266c6498bfb0506277c6e886bb132e0ab433542bd88a6112437a82bc8c33121424486cb167910de197839706d10a1648a82851336114c22482bd8d0618ac5fd82f9057a255c32789f2850b18844cb81ff0c9e11442298c930c32250c19b89df0d761ad438386350dce2fec32686350cde12142418bd309da0d6c1ae8285047a030c266898b1dbe20fc21b83e712f91936156892c8c33193c04986ef055a24b4176c34107121c1c0ba835c855b16e411182ad0bae207c3d18baa855b088c24184890c1e1844537897d12ae2bac4608201865e2eac1cb8c5883ff114404a8453052607fc33b8c9519260ab415582ed040207e4327861911f608643268bfd132e1e4440f878517f60be45a5479190e223ea326c8fb0c9e183c30f89970c6625f432685b9102a208412e8b9a8c4318845fe46198c6a193c5fd82f9153624b41118bab0f220ada0ffc4530892266c0ff8683122a114c04a82ab0c32189c327895717f60be44f9cb3113e62c8a30cc64f057a23ec591885f0f4639cc5ff892c857b18ac1928bfa83ff0af45fd81ff0c32193c16086730c6a183c4c985b911f60974319897d0c9a20544108b9a8c9b330c542892c8c33265c30c845308921a0c15e861f17f5186622986730c320bb45fe41ff812a114c4a182af055a08040fc81ff057a2bf4326899695fb19cc33589930c9e0cc44458afd11f5275610e8cc313aa2c9a57ec6350515222e10e8b0f198521c6661866b86b624b2326c61f17f911d62b3870686470c8c553831086ff2bf4207430d8a16103a151c3b913e62af20aecc3f02b9077e0c7813282bb222c00682a303be0574186837e863321c440a415d9116003415181df0c9a19ac057815d04560c64167815908e90576006864d03be0a8c445815d0cd602bc17c838b11e230e433c8159059e05e411880c311da0ee457cca8713a119ae151837e8c9b222c00682a303be0e040ac8c3906fd0576151800d0c9a05747bf83808c9b222c15181df06ff19e4166415d91160a8c0ef815d0cf20b3a0aec00d015e0be41c5826d111607f4003815d0546077c33582070462193436c837f02fa05e4295856501863dd457c892312ba257c1978c1095f32be449a8f8112652be657c8ce89f032d2c576877a9eff056461c4f699d36254a445c00d000e057415181df0026222c0ac8f69001a001c0ae866700253df64d5821d12693dee3cf89c513a621645a64c0585c20b6413d4bf390ca1c52579cc350ae10b1e3cd813283fb077c151800d000e057457982c7059e0b3410381f703fa08c411582f9061a30e432681590d6a1b643778381126e24144b0838b015e2fcc0bc89af0186187c5d38605180a1e6223ac47502f92fce1cb8bf29ef312fc7bbca1b174d2fce5a58a61183d2bce7b78f00858f0034003815d0546077c33589ad0dde19dc3268231059d077e006800702ba)))) (q (q (q (ReplayFast.packedGroup 6 0x219442b86070e311d3e1f384a70b061c1c382852b0c9e394425d8af70fde1a9c4cd47278b863614304800703ee314a1b5c67d1f69028e04f80a281c7129c2c18cb719f621b4432886b0b76273c3fe8f9d081a1ebc07187cb0a723e7a156c15b018205e435f82ac81c7129c07183f10975038e1b4836b04ae047439087270f961d3c20680e31c213f961b4836b023a3a12303c68504aa181a7f1c3f10bb13f8648d83e71221370e0ad8dc31fbf1afc0604f3793c628d479b4fdd849208d44034fdb9dee00c426b43fb84460d5a123c593084100ce1fd824700653f660618b6c958b18d45624fd781f621025e1c0f717853ee61988fb893af1aac35389d6946f13bc51b4fd592c236344854fcb935a2644450896f1f9623926f0cf0309ea102c6f04fd387761eec3de8a35137a2c4c1a7470981ee1c227e8cb8b13593f3e11880149c6738cc26a8b9b8aae2e6a7e6c0f70ada25443834fcb9c8e217c3e287a30669328e10a8acf15e90f064d783c1194537de65b8920994b0e4c6524ca390be391a1e0c7a30f8a22944b98995066b082c06dc0db066a37da105cd4b04160eec65183c08a6311842988a549f9316e43098d868e1315b44a887088147028c2cf4ca586621f143d187b7194a0eea68ac5811a292a1e5438cd09f8f12bc05b84e88d671f8435943138c6a0c4c1474def81be37ba3fcc929125e23442c187f89f8b08b411e80149f870eec1dc809f05fa0712079c0f31f8507267dd81c881cb00740724fc381ce00527e0c22d047a21027dfc22d047a211a7deca3504a62fbc7de89868393072404b4fbd88163bf238ec3dd0e393eee03181d302851c36353870d0bf937fe2dc83e71bfe17623fcc40b037214f43fc8f9c97e716fc343874917e53dfe2a48f7e9f7337cc5934e4f952e19dc37586ed0e1615bc7024deb971624da37fc3e71bd51b7673884e51c9e1fdc24689f10df61bfc36e882e9f6f2e2c4d74fb58dde1c12677ccef02553ece28488e09f6330dc4058a2c986f26f44e78c369f070c047c14faf8dde2452171c2e30b36165c6848fad8142070a7d5c3b907760c1c0e243d387a60f542c184e49f5302640e24fa791ce102c46d4cc1877e11842cf83071981306e005815b1836025a0b1c163033a05e27d2c24300293e8e1dc83bb060206e44674f8b9f1624124fcc53d01be27e2783c0f3107935266a4829a998f02dc07241b7836e3c1a651c307198d082e0d481b50e55036e10580da86670ccc19a8ca29f43166c2308f9f8a5a1d9a7cec5831c791f1e23e87c69f3728d412983d31df9036e06d834e9f3308343924f9785c629527bdccb71299329659389fd0772086c7bd4b5587ce205c4e7821d16a907be0f783b896ab17646148b550b7616f46524c2987ce205c4e78c2916d53e560d7859a9f27160c63e8a291639206e40d85dc9f232e2c4c34f8f8db61daa730c21d07ce39827c6c8fd119a160c7b64f8b971623f24eec78d1a96277413c4f8990da21943d188171bd92a1e5438b269f0f2e2c4b04e51894e219443589cf0ffa39427c2c0e701e621127c1c3b90f761ef451a89bd162628427c0c393197332e44014f6d894e3db26a6ccb710da1f143db8cd106ee069c6a64ad186022b427bfc0df0db62c7c3588ba09a77085469d4f7b819a07ba69dcb27150e338a3b1cd3b0ec53dd61af823d1ded3dbe2ac856b191138ce3758e3280af108c58d80569edb037c6344f5b8ad23c5600480131e292cae2008b2a97732ee437c4f3583ba073404b414d829a135c0128ef6806703cc0194f158022210a780c0090022004c4084edf8c36373276ec4ef09ea25fa0f7c1af03dd3ace4f887469d4709542048edc9d3f35843a34e939cae354a5fdcbfb10bd3a06109872c9c3f15a4702417f82f605fc0cb80a503d138160088009002600521fec40107fa116c008801307b1368e0088013001220da1ffc56b07fd348e7bd834e99d3004c3e64cc58cca348a661c9ad16c2268a5e5ca7d154a2f2a62fc9a514fa269a62cc99d0ace238261cc98718472a5c4884c11930e2a2c4884bfd831e04da5fdc7a314212f2e27f8eb2973715a46434b998abe26c25bec52b09b52cf627c8984961f2c0c47b861112052c0e30b861313092bf62588cf28bbf300461088ea8647177c381408b81160c8a0aec08b02b92a760458a9c95cb022c7b74ad981163db255dc08b1d3d07f604581fc8cff022c33f474d81161d32188c08b0621171604585c4940b022c5024aa781162b92189c08b0625002604580088023022c0084079811601e254fc08b1731213e045884e8027022c00940af811602ba3ecc08b0fb10f7e04583de941b022c5064a9381162b62537c08b154d025e045809693af275c1a7416382f20604292816287ff04041ff84da947f134c01784d49363134c26a8ac31b45266e4e985d4932f1e8c633499389fa13fc4c0498f815a02cc147479d8f3a0d3a4c5ca1b18cd25f65be85d892af1d1c29589b08d1f347c339891e8b931bc44d7891f0b921a3a4a1c273026d11862cd84610b3d24b64d188e90ad615646964915952e245a487c6250d9628fa47dc5831c3d23060ea890e90e308f424147c18a0e365a3c8c40b09c91a760f689d88d0703fc039817e870b3c541c2467183aa0f0a06dc0db06ad19ae11a824909660f72244c4a70b0631a2243c341171d) (ReplayFast.packedGroup 6 0xe5c43688650f8a1ebc4f88af51aca24bc07a8449025635c41ca8d73133d00ce2c181d3072e02fc01981af194a1872601c59709763e742458c0a8c3b309c4d741af872e17bc12e8f370826024c3f488090256112449b853b09de129c30e8597097618cc2458c0281271b9c0f28a2b0e2d00ce1cb834b065e31cc7f489771152266448f8c69025613bc25381af135e172401989ad0c3a1054393809313db1e9c4de8a0281270cbc1cb8dbb10ae047408f825701251c9e07083f11ef1024e7f28721060e07043e583bf081a024a30ec4ef081e1c9a019c6cb02ba19cc7cf85c3006618744228ea71a5a0d244f641af89de0e5c6f18c1f1e6e1ea43dd87e91012219c0d74fe9872e35944368bee96ab13ec5aa4fe390da32da7e8cc2713413e0e3838f5d0e0a156c332885083a7160c0e94b79920e2a5c386cfef191512e610e832f04ba307c30985b90f4e1eac4de88170fc22e9c38684b90e91074e1cb80bf1f0604ac19b86e70e2e21b43d78ad316a6044c6b28fb301ea3e841b189e506ba05240e98343004601a435d88370c47188c5bc4fb3984e24d27d0c0f5028d3e0e3778f8308923e427cfc40f07a53e466bf87070e0a156c3328c889d47215c7ce8ea30e313e3e23e84811f3a28a438c4f83872e3e0c3778e1f8e0e1c142ad8d558cca3252660c34902b63c8c0084ca58a762fbc759886498d31b9c38b8ca510d92c5e12e8b168f2f09740f2430981061e5c1844add84622b7251bc8030f86203c2c18a36980b037c57ccaf907751a9e10f8fe288bf08d4124883680bf14e43c6403380be00ca04ec09d0b4106be38b87190d521b8c372868b198206bc22f40bf8a1202fa20bc5571c3d082e12e8f02817f02fc20b895b11c614444c088ff072e267444e896b131a1a9c4d4854913ea1d1c7c781b50352214c42f80dd0196278c3e28fe504160ce439246a789da0e5c2888f63133a129c353893111fe1d3c2888981072e097430a8aa7134a39bc78180c310560d743d7832d16a52a9e3138aa68d4f260447f899d01be27447308799134a278c1e98c1f134d107618381b5077d105e05f84ed082e23c44ac88d50a223d8c4a9858318d2248c20dcf910b0614f4443894f12aa39443538c7d15ee1c643f487f30fda24e41298785101a0d047ce8b1d0b2e06dc1ad8d55091a106c20e8207180a38da7c8c38b074224e47c6cf871dfb0d04377835d06b60e0c07480f903f22102634c95312b223c44fc80df1bde1fcc20587a312be2e9c1e9895c8d4f129c2c1853d1ca231f449c89f9097a1a9c4914417817e13b420b88fd119a0e5c29e81b91f1a23b42c18a75894e299c3738c6902561a9e0618a52882f02fc20b458589da3ecc47488db072e314a20bcf630a2213b47c88397037229d44b3898912fe160c6f189a107a6267c30b88030f761ef43e189e304a628d440b880f0b0a2bdc77e8b13036e167c7f286a7082e087c2ec4a7590061f0c4078a749f27037c4e84f918a2213b446d83970b06378c61f88e693eb27d43a34039807200ec1b740bf8a1202fa6b9c96d16620c1c79f42e38056101205fc0bf05c6256a640c0f513ca0d8c1ae8343002a090c1248919134a304618082a293371b2c30f8fea85c723fc1cb899b126203d4171835d0f760cb435d89e316a632044d3499b91fe3e843a7cc3f134d0b8e07a836313ca0d741a1801515ea090c48c41c388ce145c6a740bf8a2213b405f88f111fa0e5c61f80e391ee314c7f48904817f3d8c288816509da049405f8955129e221c4ac8953094e160c07189610db614ec6298e5105c6070c405895f139e0f4c25d83e712b9038e28880bf12a62564276812501c6248c07a89e506ba0d8c3608341068624e442083a104921d3c4ae40e392a62564443894f12aa05942768c3f12be070c6b940bf9ec61444276839701c6266c07a80bf13461dcc43687c51fe102fe7c883970b06314c6f189af07a626b41cb8c53133222a44bb84a70b0627941ae8341068604ac7bd88451f2633ec7288017023a16f42dd80be93371c9c7cf892e8e4f0e5c393892918a624da393c583072e0cbc5c58ff912ee26644c38d73135e0f4c7e8861f13350f4e365861b0e4d038e1cb851102ca13b40928c11069603d41ae832d0d820d040958ff31ff232dc436886b0f8a1ebc3fe8af516a60f4c7ce8d7108fa3fdc071898298230e5c2768c1112fe160c6f18c3f134130461cb85831ff6304436c8af71ffb35944364ffb89da24a46f18c23987e24d2608c39709da0cbc6398c1118460e5c1978c731fef2a5c7fb4ff9807223ec5a84ff789da246c3a7c6170e9d30461cb832f18e61bd461f8c11072e0cbc63985831bc63fd654b891c9f5b1bbc54b459b8b363eb42cb4ff39fe20d743dd8341146a32dc4a24ff193ca0d741b18343108e2bd412189169fdf15bc68e445f83821d2c71b807b0b2e117c25d4fed962a04aa7f5c32f072e1b6c5778d650b6e1dba7d0c39712d6263460f8e7513c626a43dd8af51e1b393c48c4d83866e1b9c0f28f0d0e9107de304860303ee360a0e1c3a70752160c12e840b0c2a3e743fd82530faa1f844048bc10c02070c68c86871f4135ce2058c1f1ae63e727f4c8f71206102c7ce8a2710ce2bdc36c8fe78e0e3d74382855b0cca33ca7cfc39713463594436877298a7160c29d8e510ee5266e30b8b550f4e)) (q (ReplayFast.packedGroup 6 0x3dc154854311a90c3e4ae858312c21b6c4a7895509aa135c29583f717f6254c15884f50c2a102c3a3830f0db90aa60618c1881932584197895f0db60e3c1d0893901922574154862701ee132446a8d0d0a860ffa064c3a112720e2c2528961065e1b6c4448887129e255410e86130b720f047ea879910a6172406488d4855312cc25886bf0d86257c4b086db1112189c27084c708020fdc1fe871d12a6198c15486151a5e385a270c4db1a1a14ac1ffc67317f50e3e3b98a2b183d00ae0198039017e0ffc015892301fa135c1c786d30dae1aec31984459fb60d7a1c7c8891b8e178436b402b87fe00e44788033017e0cbc1c783a1127211143658a2f005603ac7eb402b8dde1b2c51784e112ba135426b8e330aae15a40158c8689c32cac2e1884106921b22222c039017e00cc1c783a112720cbc478895f04ba111406180eb01f621042a08ba719921e644f183c109c20db22a0c6ef12ba171c57d86271e9234a2222c03911e2257c12e80bf00660ffc1c783a112720cbc26b83e1088a2574247c21d0c2616e42ec881513c620841e0836d09c231e2222c4d50aae15a464386691f690e3e4788c27088900ae1c7834900562102222c58312be097460f87ab0f5a1f843fe843d18de254a21ec4f50c2a102c49f43ff8d7202fc36943c18c2616e44108a170e1e2c5a015c21d07c238b4018802b12a62c1430b890b14221e7c4e98c27151d0e3e2e685f4854f1ae4369403980720e5c2478905054e106c46642a780720e5c2478905006612dc05f812502ca1dcc43687c50f461ebc0e0844902562b4c1dd8113034e3e820e0c87711e623b4197834f1b7610dc4e880e583da04740724039891e00cc05f803903820e5c15387bb146a1dcc30e85831e6d0a9e1cb82a71006234407e877314a621b409587af15a63cb41dd42a7926e23a465c80fd0437294c09541c18072123c05f83970382086c21e87ba843702fc247803900660e5c0e086db02ca2bd410d812b071e0ee41ca8307054e32345c742a7866e0e5c43f892b1bee160c3a1886d01261d743c387af0f6e095c569837506ee0474222421b8db61124483877310ca27c433f888101ee086c26a84d70a5615ac2ac8f6f0dee1bc4153864f19820f640398031059d086e33f80f70d8e1afc25884b30b920f741ff807300120a9c1c48abb13760b24327803116fa1bda0e0c9370c3a160c224825d012604aa01cc397091e07041978033096e02fc092859d0f761ef44f189bd007236ec21b8a0304ae307c7e58541043629b41e0459d9006167447441c1872e07022e4c67f0d8e1afc25884b307ba0e0c1ff82a7001107060198165091e12dc05f8125065e07043dd87bd13c626f401c8dbb086e095c2a0821b865e0d3c4e8821b198d15064bb86db1a090706197816515ea167445489990a82160c0958f7b0dce024c1c78cd107720e54436825704de07043d187af0f6e0d5c1c380831b760dd41bb80b70ec21e2c222c157088a0a6a2cec3b917d20eea2a0c5410cfe2bd407b8165069612dc45585830b3a135426b856b0ab224b47538cc107b23d944c384f51bc617222cec8ab0cfe03dc36386bf096212cc1ee83ff00e60024153838307122aec427454195ea0ee41dd8be9123d123e3848397006602fc24788ed18a604ac65c8fcd1199123e2c1839710ee23cc47c8bc3119a06e44018a4f0f761ef43e189e3146a26f44078dbb15ee1c6408e811f0dc61b941708bab13a207b400e87250ebe1f742a0848f0b392f0e197839701ee15b4523812b0dce3532532ca65152d1c2601980bf1816300c09583970e122f0c65c88d101fa2b541b18a390486209a5e1ccb7197221b446787c519c51c260958bc30d8e12c471a8df710da1f1467189071a361c22601cc530b060e5c6b98c030f763cdc7d94d7398a61bbc7c84c5381fa294a605c033017e302c09583971aca3f8a605ca471f5a302a0d7c383035e0e22605c32f072e31cc7d187bb0b063cdc613891c9807200c4684a2f8b9617d61a38a2e8b371a343c6883b091e1d2a20dc1b9181500ce019841b074224e41c5895918a600cc4ac8c0312c214ec36d841b074e0ea44438955024a0cbc58f858309de129c2cd880904a628d450b8f9d138216dc2fa895f0d96187c6654bfb92c2242c5fd86fa98a73e344914c038066106c1d08939071623c405f86ef1dfa248c1978c2712be2a9c382895d0c9e222a20dc03312b202fc20d89610a76160c27784a70ee6314c432886b12a6273c3fe880f0c66300a20dc03311e202fc6b98ea31246256436b863312a63b7420d4ea38b0635cc019895901be23c405f8c2712be3cdc3cc89d09ae700cc46a803311e202fc2c18c2712be097404989390dde1c1c382855b1989329647d886281c713bc4f18253146a3a8a019c03311fa0e5c07181b9180a23b42c188fd072e3ae453ac53d037229d2071c03301c63e2a3e9c7d31635323635d86d281c700cc07188cc98d3095421b40e3806602fc0718c271205038e01980bf01c5074e0668c8c81c723f407186b51fcd038e1cb85ef0d9e18cc47b84fb01c500ce05f81d30065302e1dd87bd146f27c472341d38b060e5c0e988030f763cdc7e841d3872e28da0d7c19d02c100ce2c1803311c202fc27781af184e239a0d7c3971bc631bc46d4033872e074c01989a30ee6268c4c489671132) (ReplayFast.packedGroup 6 0x214c60b8e6a89c31b6c1cb89e3146a161443184df17dd0a9e02f802b054e13822cec6c506bd0a460038290854f00ac02f895b01ca26a44ce889d12d6263413681250b3a129c2a682a68b3b0cbc36d8397113a25ac4c6826d024a13b42888f631302129c2a689a70c4a1b2c57785b70b86287c3b787710eda269429985450f461fc442c8e5707ce123c3f18bab087a3a022a6c6db065e2c7c1cb8bf30b0a1e643dd8853175627442a68b230e8e007406685330a8a08a45af81ed0ede1ebc21b4585865e0e5c4f18a35142e17dc21b454d872e0eec7e181871a1228ac6dd4521913e03f45de8345068638c400a41698c0e1c52072c0e500562f4c02f802b02d21386241893081bb3bec06e87a70fa2047c58d8b24897f278c6c14483953621c41c8ca8d00290d265fa840282d3017c4ad802b02d20d244a34169865e267425384ed072e1b9c1c888e301be30145eb835102d22a8a1c8c51102ca0e4478644098b721aca1c8c6e7065e0e5c44e898d024a0e445d58207044626943178c3f1b560a445ea8e64852318bc14843918f3227143d887bf07223f0a1a4c05f12b60cbc4ce84a70a2226042768397113a25ac4c6834911c6037c6de8c0517ae0d4408e811f036a151c3cc87a1138a278c3f887bf086e12fc1dc82d507d2249c71b81f3142d0d2602f830f8dde1c1c2ad856f1e863812156cf53141d017e02f80e581ca00aa0e4c4b11c5d051e5758146836f1e644298e6a828f0d7c11f8f7481cb14245e940e3872e329408f8583036d017e02f802b01c6120c49740e380be25641cb830f1346259c44c8125065e106c3b9886d0f461ebc4e8834f06d203946dd405f861e3e1c277802b061e038c1cb81471716017a0a3c1b91809017e1878999115225dc015805f072e23a42a6812b194a044c0a3891f09c2278c1298a35086e3e74594825508121a142fc860b1f6d051e45581fd1f0a05240a3805d03922114150834902b63f7c1c4405f80be06e41cb8c0501c72e2c071405f8a2216145c583971ec6144427680e30a9a329402f812b022607f47c28fbb055a2b147c2814100ba21141a4815b0a410ab60fe88ab047221141a4815b055a030435f8a9281c724dc54d8871151a211202fc91f0b0626644548977072e138402f8fbd0c5e038c7db453181860d8a187c02b061e13b45e9430f861e00ac5e98959090624bc1cb898912ce2264288897f0b06329408f859d11c206de0dc8803149e1eec3e18a35101e2bdc38c81b70dc60b8429841ef8f8a1e8c3db81ee8b3b277c35a8f828b3737444af430f8b3613b4187459b97a600aa187c30f005614444a984a70c6a30fc55386d112be25742b5c6111e5d15361cb832f1ff21532187c4ef072e00ac1878a9b151a21c42b5830b104d15ae71a85598d76277a187c39700560c3c0dc8c0517a6059428887f918450c3e0158bd3072e144418788d112523e4436c8af710d61ff47ce840b126a18945bd430f872e0cbc7fc830f025615362c184a7194a32dc7c78cfb023a21b41eb87c50f461edc4fe80e103dd0c3e7b185110dde15341cb8ca5023e04742c18f8f065e3fe4553805f0f320c3c5d5822312dd017e1cb8ca5023e160c7c784a7065e3fe44f18253146a3e6c21b8f9d15ee1c6412a86e30dca1a1417085f90c16166c4c289ab07ce017c51d454d952e0e5c2538911154e3f842ac89e318d215322acc7e91dc612ea2a6c58304a628d47ce871908161a14305891c8a8307b413144e18f321eec4e88395019a0c3a247c0e107e22b7c24744c98b0e3e520f7c6e719a207bc59344c781c20fc42478a1b0985123e0708cb089072a6c54688471f7e120a21ec0cd1ab510065938861196d0ffe240847f0e310c3e3cc87bb13a22eac1dc80e1041e0c1417e89d88617160c53a42658b0613bc7b6412384ca182206dce090246052205fc30b1e8d00ae187802b01b624c407e895b11fe02fc629894707fe246419b839719c61eec4f18b53054d0ffe56a836314723e9206dc30f096e00ac4ad88ff072e22744b5898d07fe26a436d8e751fd2359442f886d16461d1c38a863d08ce145c3ee854d01b627143df8d4b0f190ffe015895b11fe02fc1538397113a25ac4c68c1f0f4e278c4de87bb15ea2464727833511c50c3e015895b11fe02fc4ce830f07fe24c415389a9072e0974200843d0a920e344a3834106ba0d6c07480f91f9d10f664088e2880326a41cb891915ea1eec3de89e313e207943a389470a92112447143ff933a26a436d895b11fe0e5c4b5898d1aca39d4197885f10da31cc59187470e2a18f423385330e3e20b432f8d531ec10c3e015899d11fe02fc55389a5061e299448c430f854e08647958c6f13010a9e61389a68193238c01ccd3913ca3e941b1403382f205ec03a82bf02be15c2015c0bf184e00e40158961006623c405f895f0192248c07e82a709aa135c23783e1061e257430985b907fe1dcc43288170bb21b4c1038a5087ff0e2c1d0893908920d042918576861f03f44af82a709ae1354237888916560fdc6e3823512a6210427a861508160c3a1e0c86b10d20e3e3fe87e108790c3e2c1852b01fa09744b082a9074224e422485770a4a224c0898e9509d50aa62c187731e6e21b442987af16022d4a064c03911e2257c12e802b12c200cc05f832f01920e3c15484d707c2123c18742a992c2))) (q (q (ReplayFast.packedGroup 6 0x227c1d9804900be23141cb89a90e1e24640f7893102ca057469c834106c2090c00a815b0066069c63083b300be01ac46280d7072e12dc02489a90e1e24640ae81ef12620d040b28d3906c2090c00a80b505da269436d896b113a048408b83bf0f761ef43df89e3146a27c43bf8bef0e2a1bdc0948b4b0ca2195c346878d106a20cc28c8725182a16f43b641179232057400a815b016a0dcc4d483b300be23144b5889d113e263417c82ff060e045c4f886f70ca2065c0c183af01120bbc0f487b702f5065e44e898d0e8608a43c3829c822f1e9c20f8813022e1d0a090c3b300be01ac4628397096e01244d4870f02ba07bc498834102ca34e41b08243002a056c6e18381057e05e40cb8120883f1e9c3a9894306dd08a64b5889d131a1d0c7428927102630542de87450f5501ae1d9805f096e07bc03588b31716122449b41fd8e1a234204ec1150e4501ae035809d040e13241b140c9819223a2035c06b025607f404e82070766017c11443ff94822322114c35b06c60d0c68b822880d701ac04e41fd83fa0272185c80f1a1d07f61c9812b00d70d04035409d876612dc024841f013a241402f81ef0616232c79e88e9072e243a04ec3b300be12dc02481ef0616107c46581fd025602744748539123e0ffc2964539872e2bd43dd8a351ef514b61ad835d13ca00b4118884487ff27941a18cf9108907f61d984b7009207bc185841f00be232c1cb84fd037e26644bb88a90682173429e852d0a7223a44f2835b06ba00b40618845110207f448f830107fe31722e6c3b3096e012420f805f11960e5c37183b3096e012420f805f0b9a232a20fc3b3096e1acc20f853b1d66202a16cc2d505b23a1a3b2c6db0d461a94342864f1db61c52344ca2916250ffe27e87bb0f7e0ffc3aa86888dcb2e143628a088d13035c37243ff946a278c3b283ff0d560cec19c87150e4a1a22359c04900be1aca3dbc15f15e50c2e1cb830a883f160c748430b926e14ec36d805f116606fc27e8f54819303fc422404980be0c2c20f8049072e03221f7c9df11fd032606980c903620eec3df875517a613b462a40c991fe0fbc48c83010362034c06443ef81a606c40b280c9061f0be454b86770dde1bb4375870b05e315cc097cc3508ee30bc17889f68193318408d8b5c8093107c3db88e3072e3bac20f87b70616017c0648c6111fe0c04471889d12d6263437a8049034e06ec0d5812f061e251c01486e715ea0cdc295855b0ade1eec3de8e0513c61ec451a89cf0c7625b45f383770e2e130c3a5851b07de1f8a187c30f11c524fe3bd877d13c62dbc409492d97ee32b409a404992d626341df87bb0f7e278c3aa8e7f009e01245f3830f025503260648918825f035c063812f024e3a141b78a6104ed032655a80c8813b14f406983930139243e29e80d3013b06fc27e809c883f0c2c3db8397121d0276401809d083d243e0df890f144a04aa487ca530993030c5ba441f8f86203c0df84fd0992107a1ffc3ff0eca204c3558eca91273f9c4664881837e2ea41838b5a90c32bc4695484f919a23ac0ae80ed105b03fc403409d8f7e1f0c3aa880f013a04e22d0c8cd11d62a5c33b870b0dda1bac2b78cf28b0f2a6c1b1835d047a08dc1a288008993161c2648a671016273c5d6441f89fa168468a87bb0f7a1efc51a89cf0eaa13f468983ff0272130c68883d1083d04a612d827702520dba409cc150ec91fe629585f889271c1c3778c46883f107c24946e390261f14695449389261f9c3f287670e6e1b8c6a0448989fa1c3424447b7861607bc49884fd0f6e122646880d309111ede0f7870d8e1a3e42185c05f03de22cc46283970f1e22b4630830a8f1f182c3afcc750ebb15bc7064719845a08f4421426584ca351236ec3610d8a0d0c6c242659536345a114ccb91159088608a872c841f15bc2ad8c8683df07bc02f88b712b637544ac41ef80be07bc13288c3133a268c1cb86db1312259c44c8d2b1cb61eec3de8581146a26f44f8871516461d1c31e84670fc61f747348229041e088438c872c84531b743ee882f0426089c1148719913603146e446dd843a0854417426583de1b7413289a9072e03644e886db0f32271451a87bf10b21c541dd83b916461d1c16c81bb0356119c31e85331a7d1c3e4718caf0e1315244fa426583de1b741cb82648d131a243ee46e5809204e236ec05f118a1ace5c588ca81cb27440728baa83df017c0f788c3133a06fc677899d0d3a238406886ef154e2a5c4cf891704460d5c4e287bf072e34aa34ec6ef1f0519fe08d8ca48cd70c0410a8acf076d197e25484ab02ad07be02f81ef118a18961cb8c9083df07bc0df8cd502561bbc27e80d91dc63ec2132c1bf01b20eec6e487bb0d562bb20f7c39700be099445a81ef0f1e27f20f7c86f117222fc07080cd03de21b463e41ef866207ba132c05f0c4a099445646258dde182e6bf87070e0a156c3328f148bf304ac2fbc6ef0e0d17d606c8d6c8bc31aa437187c88b9b13f472f45cb81ea0d8a072c01d10c602dc07245c984920d8a290c3f7177619ac26b443d819a371421e42a795562eaa091c6250b96048a0a3c0531d0903961dc83bb10ae027c16a869c80bf00ac02f889f054e039449880fd177a142429081468b0b196472240e5854e017c07289a90db6256c015832f0a12243c4d384e10f32) (ReplayFast.packedGroup 6 0x1b6c25384f31dce0e5c09388a512e6261408d837b123a0c0457a89f30a721eec32e865513c6094c1b789b304b630aa1bdca091af61b146af8b84824f3a6c093418b8316032a18cc9351d3624a203ac5651e0a01d4341418b831626ac74d898283172c3c0c582cf930a049e4bd89631122049a0c5c4f3094e1b6c02a83e70dd23a6c452899512e6046c3208d810cae194406380d70fba353c39282570672083413e87850edd032e01984b70316032c3658b691f3d032e0c5803308260e5c176843b0db600cc2c888c910de22fc45e825d0c2a102c2788de30b12032c2e587bb13c620844db85fe8197102c50c82bf0ed6214c1f483e3019620845af85fe83170e5c019818b0d96187c167837b11650b3e30f86cb0db600cc5b18de70d9e231c45e840f09da0f9c15f861707ce0b3c45888ad117e22e443785ef0db600cc2c886e90dca2c8c72b86570e3e1f9418c88b50dc61eec3e783b90b960c1c049849504e6109a18cc5ef0682057468b8d8506c216dc10385d913ba0c620c5c39700660e3449a887f125624cc30984e307720eec0c582f9034e24a46bc8633093a14ac3b2418b8c26138c019859107ce1b6c0c5438d80662ebc1cb80330e1e143c5b186d70d76183c224812b1c6a153c47289ab0a920e322a7c6db006616443918549071a1c344c2444980661c3c5b186bb0a1e1b5c22486970a9d1126019870f0892143c36b860f16c61aec2c886970e47239c43988dd1f4e138c2e58f388d2f1b6c0198549143227d4429885f034e28d43e28bef07722bd42be82f90b661a5c3918a8d06ba2b7406180f90ed61f32391cfe1057e2442387c6db00661644464886f117e231c45e861309c60f9c0c5c40b07720eec6a582bf1e720c1c0c581c48e1b0f9c15f4709835634ca096c7ff0fe6129c27984e508c6162409640c991d203b40644641872e1b6c37c8e4513e6214c42c81ab03760bfc4f18a3510321d2c3a188130e2a20ec1f8821f0d1a19042ed46e590a6217c51a87c50b962fba371c3370db6278c3d88a3512da0ddc38a8bef0a361e3236ac37503e2098a359c84f179d153e499844911c909fe02a827e825b153c6b64127872e1b6c3718d4b077634f40d581270daa214c59186fb0a8a295431e871510da1ebc35941278a6612a437d885313c60a0c096812717411b8e3dd86d593c61ace08d82828bfb1ab42fe45658aaa1594341ccc10de200422e6c9e500920d6c1b183431059172e6a583bb03163eaa271c3970f76278c4108f370506138c63c45598682351a29cc1bb00a22f32298c1b10e1114b635186a50cca1a52112c06f044a012c00f8cbc8a33396414644c987ce16e43d9881709920dd228bc7030b621bb42c744c994fa0ad42ec42bf894e13c415f4129847e18bc70c81291e222942244c337107d107e55e865910b2206453e4129847e18bc09443498d6a1adc315866f077e2b0c1a443bf8c5619bc1ef85e4875f151461540e781ce3c1a1bdc50f0da90c3e0b584ba85db143c14f42cf957a196410c881a857f15246b08a18853b08b442242298c6e29ea110c6571855085e11b85ca8413129c2788790840719bc1ef8acc83d3025c17b86a2832f081c298417f8c2239ba094cbd51c31045e5d78928818308fc7ee406b8b72184c6594049809208dc116823d1001012647582430462201a019c06b006623fc1d984b703de24c406089a90092081c08b4121995e0eea08bc55906b503061cb806b006623fc1d984b703de24c402f88c51dd61c3a019c06b0066030410c89a50412085c1038117154e26a208bc301072e0ecc02f806b118a25ac44e898d077227cc3dd87bd0c9e195432e89e3146a27c45c18bef0e8e269c28b828304421f8a060c06b076612dc0f789310066081c542806b018226a448c83b300be23140958e4f096e238c1878bb0818301ac48c83b3096e07bc4988033040e0e5c02f88c5113a227c4c686db0e1e05946b781171a7200545e78073025603043a386f90a56193c3418181059e0b44172874c822f0ecc02f806b118a0e5c38781650db62464019820712d622744c6815d02560cdc060811680670ecc25b806b072e017c462896b131a01244d486db0e1e0594019812b02522bd43dd87bd13c61ec44f887470df215142998337024104a603583b3096e01244d480330256017c46283970e1e059436d81ef126225ac44e898d123205fc69c833701821d1c37c85450a6604a44b5889d131a342c6a58d3d14aa19444d286270dc9030642980c113c6095c0f2417f80d624641d984b7009226a4019812b00be23141cb870f02ca1b6c0f7893112d622744c681eb04620cdc06081178e8e1be42a28533022e04a63dd89e30f6204863b18ad2822f193c4b5889d131a0ee46858d4b1a7a0be452a82cb0ca2080c50389a481830cdc36d885310be278c3d88a350f8a2b4c4b6839f162a0ddc5f787151a7a02e4321851b06f500ce1d9805f00d623141cb84b7009226a436d896b131a00cc57a87bb0f7a278c51a89f10e2a1d1c44185450a661d9c419811b05060dbc12d868c80670ecc25b81ef00d624c41a0805f118a0e5c02489a90e1e059444f891902ba34e41b08243002a056c01981a7023604a4060852b022e0482060c15b02fe3c1406080750d7e12d466041298766017c25b8c6082432d74099841f11de1d4208bc4b700d6)) (q (ReplayFast.packedGroup 6 0x12dc19988db0ace11d438587130dda19d41374333861e0494184897102550c3e37a8c3912221bac37681c504df00440048ce8819700cc03a80cb126600cc137812b10fe24941878907152e071468e430f87261b9c1f3861700aa13fc0198591060208644ba877b0efa1e0c3bf89cf102e1f5c3df8cd90bba109c1db8d031cf2196c0dd87e7092909be1f3861709fe1bbc0eb88d101a62d9c3a989cf102e130c5658e26836b1bb464a40cb896e0494184812b01960cfc37586ed1926377478040cb866e0e4c02a861707ce032c137856708ea1c2c38981b484df0c3c4678a97038a09ba187c055060225d439d877a86131bbc1a081d7152e1c1c3828f5d0aa61994008800900260934084836084df1bac37688de838b158c340870a836b1bb43278c95060208645bf897481970e5c0d880d316ce1d443a9875513c6273c40b87bf03ca336413783b680a700cc03a80cb154e06d42878c2700a6260c4c281c3872e061e4f68c1e80a70d2c2c881c3114a26544b989ab1efa185c1f38a0316220e5c19782a70f321e843cf89c50d5a16f42dd89e30f621fc439989d30f7e36ec21b8d9304b6193c19a83e7060225d432d83b700a6061c0e28a5501be0cca0e1c397065e307c3d389bd1406274450880df1a3e114447241b580ea032c55388bd117e22e4437803300ea12dc4638c310c2e0f9c58881b50f321e843cf87f113a6364c2ec85b70d5e1ab42dc88c90d96309c30f84ed087a12ec24781c3199506d61ab8b271d620c2409540cb806601d425b81b50a1e032c313866f0d9e0f7c70d40cb80ea00cc2878c27019624d44c289ab16c60e5c35d86b51c6a239c7fa84f1094e0f9c30b830104321c1432785dd103e20743e287f1076e0c3c5b640cb80661bd4065898316c61ad461c8373860231b43278704819700cc0658b630d6a0cfe38287071eba19942a98f008197185412e839700660f9c2dc8373019619dc7da812b0dce0cdc0f287a70f561ecc40b8749067e1f841ba8a7d0bb21a9c1ea8c79162e0b7431f820d007a0002065c50f120e2d8c35d80ca8657129c2788f2e836b00cc03a84b7116606d4313866f07be3e7c59f85e6836b00cc03a83af116a1e3c456839911620c041cb88bd117e22e41d988c70c2e0f9c10c837311921b2c613861f061a129c19b84b5076e069c0da81a90656193c2ee8815103e278c3ca84b99fca01bc15c432b8656158c2a985a516723c52195c7030d7a31d430184990d26145c3528087065512d63dd84bf0f790ebe37787050e0e3d7433285531e290e6633b8a970e16158c63a43738b720c0410c897d16950cd67da812b06ea0ddc14d80b90f121c942788726866714d4260419194061e644f1843704b60e5c7b087170e2a0c1c0c888388613075c45643058d962d8a0a2c90706e61bbc7da84931eba19b40a241d78ace17da0a2c553191101d601981450632075c03a81451196241425b898719863e7c74d89ae83af00cc03a84a7028a232c4cc89771152241425b89370632261c27f8055081e0e5c74d811b135e1b2c30f8f9f135a185c1f38d81018e035c0eb87a5026e095439c86090b6e1b1477a41d7835606ec7428e7d05fe075c7cc870883af3a143a1893f04f905160198baf006601d448283050a1e129c4cc8977115216444c384f1072e0cbc18489ad0c4e29b44d78615183e09742058de30f4e1eac4f18da9165e26f44e787d50fc21eec3438113066a28443e488e90d1e030c0eb81451b210c2603a8033120a0c144c3850f0c3a0e5c27884b91bc50c1628789370da60bb435d86cb175e26b44d7898704ba032e79589cb02fd01d603a862501950b3e2278d98857f06ec18440cb819601d401988af0a1e309c01988f911e621dc2c889030547129c2a640cb81962ebc01940cb80ea032c61f82cf00aa288a070c4a70545032e0658074819b11fc7f440cb881e032c4bd8963094e39d44cd898481971b6c01984b7094e13c406586cb0c3e3e7c367850f0199032e36d84a709e20a8c070839701960f5c1978d650edd0a8e23e848108fe3282065c0cb1cea2292065c4f11efe1b6c01985910dca2c8c3a385450a66032c417863d1ffa1c52070c6db043a2c3c1f38f89072e1c5407083d7054d038636d821d07ce3e24683885b0ca2195c27886e91cea2772066c8bf117221bc61888c70c2e0f9c730885b0dd2038406686570ca2353c3ee85d911363ca2065cca318e6220c19940758db600cc06588ed057e0c6401986db057e22bc47c88f310ee12dc47b83970a6214e420784a70236027c48186cb1f3e05a448089cd0afa1634131807502560cdc5698f330f5216dc4338ca880eb233435980750092155425a852884c7046c1cb86db05462af416c830510a61cac4f18775173a0dbc19c8262813f0e5c36d8d770ffe1fdc51387c513e2219c1dc83bb16461d1c5f787150732027c31e83ae8a7300cc36d82bf115e23dc1cb8531119a187c31389031202107c2e64075919a23ac359884f00ea012215fcb6305da2ebc35d890111ee38d41f382bf1199032e61f80ca88931b6c3a48a1f0eda1ef4432854510b20ee4749871482d31ffc51387af10ce05a41b7438d8cae19446a9437b8e5a3b5a093c2e10f19032e06581250066049c18cc50b082210ea0c5c49d0a1618cc1dc83bb05f2069c5ef8d78824f032c0c583190c4e) (ReplayFast.packedGroup 6 0x30aa132c029118609941548bd3115d099615488af0a06231413288ad087a3e0445a443d950a294c07887188553315c15488cb086e1b4c36b86b50c4e231c1b98a97116110de281843d11890aa61cb88bf117221bc21b88c5055223243b9886d10ca1f144f88af51a960e5444288b11e7e357446342a9886e23141cb843d08921ae4154852b0a86135408188ac8893097457488bd0ee6160c1e0443d872e13b428388bd0b06378a21bc503188a140c36d839704ba2ebc14f86d7117a231c307840b1e063ce427188230afa0eec4f881a70df614ac2d7441f9c4a017a20cc10501e2210a20bc24906bd0a7611e829c877f00f401d85fe85c30cdc4f187b1146a079458a871505c2190c1df868d0ef220ea208c6570ba904360ad837d021a00b44b243ff91b22e9a1efc9e3146a36745ce43db834e25a21dfc3370dce1b540f24225819e08921dbc4fb18510a463088dfe8483090414843af89de27e21ccc4ef1f390e1e6488ea486ff185c5aa433f89ee3a32112c3eb04490cae27a8e50861f14bc73840938742024a186c3d71a9d0bfe2778dee85c7184431042d9948e1a72151c613162d0a3630a8418845300f43e340e781ea039a091c6cb0245080e2af8416839f0f6c1bf41278686285204fc30d082101d623982e2806700dc7d44029805218940934029806600a403a80dd013e290449a4127806600a403a8e2507fe027e03a8029006612dc2f7809f040619bc1df824107be049a04fc09f006600a41368e250c4a00cc2c888cb10de22e445f82a2813f17bc01480750c5e173c01984b701ba027c69083bf07be2fd4093c2cf175e100a04fc029006601d406e8117006600a403a80dd126e3894459887f124a027a06eca7914d50186317823f051a14642ce806080eb00a401984b700ea037409389ab1c4a231c209811b0452260c6bb87ff0f5e2b4c19a812a824f374401440dd80ea03740e7812705b2036413142d9806600a40938e2504c6037c15fc78f1159098e27889d114362db20e7c03300ea00a431a8e2501ba12dc2f78413039e08a431288bc845318d411441cf87ce073c58c87f71aed073e1f386110b720a9c20584f1044622c433b831b15921a7c24586851c75049e0198029039e189409341cf8a1e2bac7568984824f232467688bc81bb00cc03a802901ba049c7128bd313be374427686b5119211d408d88e70362034c6fa8b6c824f374453c898481bb00cc03a802901ba049c0e742298a1612741148de708661ad45618eba839f13cc5e989df0a161ad423a811b11b606c406981330ea6273c7718d6c824f184427f802913be129c79740dd8b7200cc03a802914f238945e9886f117222fc45988bd09da0ebc1cc839704ca129c30883e7081604ac45888ad0dce0cdc26480dd107d01d601980291c4a01d4463896f114226b46e88baf1356027c4c14075805201d40938dd1135d049e0198029024e129c71288cb0b2216e41cb832f05fe3cca093ce25119613cc31a89370da237445d786bb135e261c6bb8e410fee081c4e78fd906bd01d603a8625061d01d60e78033005201d449a86cb072e24ac43f8925061e1b6c31a826d1bce1b3c494840f09da046c1f38169139a16242c68263072e1b6c15f87bb0f7a278c51a89f116760dbc38a8e570a8a049a15fc3970db62cc41dd82d9057d01d618780290c6a09b43688dd10d76265445280751c7e247203ac65900e9073e187832b0d76073c014833f17a5073e18780290c6a00cc7128baf072e14c40e788db15363b944f287cc839f18447208e99040e09540e7433f90fe2494019850b013e24a2195c9df00510c3e01980291c4a0c3c45988bf117221bc36d863504da16441cb832f094e153446486cb1bce1b3c45e840f09da0f9c57786e90b6e1122187c6351c4a1b446e88baf0d76232445e841f1c7e22c217fc32f072e370419780d909e6046c5ce8dbd0f4e273c2f04299954a29f20dac32f18cd02562788b6c80eb39140d58262805301d45538029006601d44808299024a0bfc47680d9036a1e843f88319012a23da0dacceb0fea04ac0da85de85ff0a640928029120200cc03a84b706320c2447b812b09fe0f9c373830f119a034c17f8c270912240a17fc029006601d418788cd0532049418c88f705fe2402187c56719fe11d217fc3e709fe06c40698db7156d0a66014803300ea22bc2878901184e240c5d788f7161e143c19586d2836b1bbc7da81c50cda1c1c2a98cf2825b049418c40cb8e161bac0da40538b720cdc5a9857b0f4d00a60198baf00ea2a9c014803300ea032c02983b702560a641878033130608743fa87990f621b9c1c9833106ea0ddc3d1889112f6036437a85910cd60a540d581bb0e960e1c40287610cbe3ee42dc87c702590a6603a80cb00a600a44c1821d0fea1e643d883b702561b9c1c9833106ea0ddc3cf89d30f421fc43ac889112c625ec06c86f50362054c0aa8151067e2a2417f83070e961d0c4188437184e13b44fd8d9f0a8e1c8414c8ccc886f08744c28b0f0b7227542ec863f0cc10ede014803300ea014c37a86ef03ae236c0d88c39067f014c06580d915a100a6029803300ea032c06c805509fe2d8425b8aa7066a04ac1988bc9034e049437a81b10052239219ac6ef067d00a62b38028819701d455380ca866719ec63f40cb80a600cc03a80cb1252))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ec4b18891072e0cfc4c082a90ee501d619a80330322015413686db081e0c1403a84f9030a05a41038219043e083408a81c31262238c48c861f02060d8409386c51b0904564528995022a269a0c2c1c312d505a602a861704ea187c27c86db072e046c0e1818516b205a444e87bb10a606ac0dd8d4b0df2395c32b8d3f185612b42734275914a26544b98275134d01d618280550a060cfc59e893511ce040c2b083970236136c5ac8075034e0602182c05506e60cfc27c83051d5e25aa182ceaf113a046c4c6830486e725cc59e88a5132a046c182433f8a06309a19ac0330db60cd44b18891072e046c14187a713c61ea44f887bb10ce1be472b82219a7a352c1108bee866b3a6c0194307890211fc750430583621b6c5ac8bcd026e0c1c3a989f10df2395c29b8657073506460c88029134600a44b38989076607bc2c88033054f0e5c1c34191836e0a9c0c880330052268c4cf899d037e0e5c20d88e10b0a245c11b8264854f00cc0c8802912fe0a9c47e4115872e06fc5ac8e5b1c8a04542c0837a854f267402a89a30db6070a13ac397037e1b6c1548e5b1c8a2e1c38a8581071909961b1835b068635620e1c39702360cfa0e0ce9b12fd06460198191005218d4092892f12fe268c4cf8dd113be26842dc86111d3209540e08207046e06e448b41c18a3229420dcc6591b9d06460c88207006600a4497897f11fa06e41cb88fd00aa027c276811b1d36268430f81850ea204d406186dc832300cc014892f1312259c4bf89a3133e23f404f80550c2e0e5c6088917037213b40c882430462046c74d8847134202d4365861f03ee06142db87510ef6205409b827d0bb206ac0dd83eb1d0906e661381a99d3626820c8c39700aa027c276811b1d362684365861f030a1d443bd813504fa030c12a859d0c11061608d89e307be181c1b7403180620f6208bc3310255038e33b8450819b157c08b403381c60334019416787fa134a0a3c6af069d045e15f8a48819b0ecc072829e806706e41d980e301ca017c0668147135a00cc0c689008067051c07183b300be00cc18289aa8067099407181b9022e051c1d9805f019a26b419783970b22307c3d387b3066a04ac373837706ea00cc33b89c70d6a2d8a019cc1f0f561ccc3d389bd04ba0cbc4c8891b18420c044f3829506ae09dc0c281670065051e07181470766107a0c6c55f14f20514369414784ca038c0dc8117019a0ecc02f8191028e0c1448141478766039410e83b300be06a409583970dce0cc45938799138a278c3d887bf16a20ddc1ba8c27135e157c42b8863017206340a38b0304ea14340d38abe828f095c10e8b270f32278c4b68c27132a27143df879f0e660cc4682818b0b76070455f8281034e051c6bc898483830c041838d48828f01340a341a9843a0ecc02f84b7184e26bc4ca89730dde0b641cb832f1406271c47387990f3e193c33b89e30f262474431834d0602047c25c4191819a099407181b9022e0ecc02f81c3120a157c5cb870683173ee42528e02819b038c1d9805f1c4a099407183b301ca03340c58c271355062e48083b30bde3daa066c26501c606e408b83b301ca03346138903114a26540c840cd84ca038c0dc81170db60ecc25b80e50b7203341cb832f09c21e643dd885313a20eec3a38e6b02d6129479881c0819b16e410e80cd0c2639d41e882a6822f0ecc072893300be062c49b855f022e29e44f781458d721ad44d841178766017c0c5893701ca3ecc1d9805f11da09740a2892103ca1eac3f0820b022d05163778145138e0c043278c6c831738941d980e51f6623b41cb892b124a21fc30984e30772352c1dd8307034e27bc28288d103520dcc494850d0aa2062a1b9c6db0416102c4118f3913e2162437c8e571e8106e61d980e30372017c17680290766039402f899f06e60e5c0148a030f32278c60f8fd083231b6c1cb8a031aca1e6442f886d13c6395c0c88862837309940dbc029125d0396287805e81c709944598395115e03940db88cb037218bc01488c3117e22e44378437118a19bc52486b70d6a2bfc69488bd0ada13d407188ac886f18bc01488c30abe1b3c15fc6b51a5106e613288b3072a22bc07281b71196231c6228397057e23142c1878f115a06e47c08fd3116a088c7d688b0857f16e401488c30abe18d436786b90d6a290c269870301860f8432789d10f3e274c2ed82230cee22c20dbc8b301ca0e54457832f0db600a44618635184e1b3c46486b909c206da072c8b301ca232c43788b9117e13b401488c30a06231428388bd01c60afa072c0291186140c46284ed116622fc45c886f072e32943b9811f10da1f143d187af01c90e56459843708e2232c14f83970052230c46383950abe15b446288ad1ebe200a1cac029072a230a238c8b3086e22fc45c8e75188911260778101108510de01488c3187e10dc46444458b723cc45a9443d8cea31d21cac7070e161afc63a847109a50aa643688650f8a27c444283951ecd099613282a90766107602f850901fa0bb45b28baf0d761ae422242a9805209941d9805f05520dce71288fc85530ecc02f82a913462d8c35a86cb13420bb44cf837312290aa61d9805f0a1e3f4436d83b300be143c1cb896711320bb45d7899f12fe1b4c30984e30d7638d4105840b11c2208c79c841d13e2352c72b86fb0a96) (ReplayFast.packedGroup 6 0x4561cb8061006607dc09586e7038600a408a88f71252260c4bf821d08022604281855f067e2614587818a822b00a408a88fd0272218447f41398b22140c2af823f0dd61bb41008cf2822b070c09c8115037e32bc4988e4f1a76246208ac11519a21eec3de8a35137a0d1c65b89a4822b24c47c0811505f9080624c8dfb137d04e62c88055038600a437381f70402140c2af84f90272069c0d885af0afa1c5c43687c50f46338c17e83471a3e1c2a1a3c21d164d0bf65bc88d084031bd4092892f133e080410e8c5907b62a1a0e1c347038623dc17e830b990a260217ec55f05fa183452c42fd87262ec446d41c3868e1b9c1d983870386240447c887711e623fc0df8583196e299c436886b0a561f143fe880f0c1a167c23088eb09220ef417e8c3f12062c3c2058e170afe13ac3438ce483871b9c02a830b0ada2914389870b0dda19d40e18e04861701541c38caf06150ece1a383930766015419f81c9036213e409c41c99d36239a09cc6e70776157c28187bb0f7e28d43aa8717027215f406185ad168e07244a88499080a271c33280088767316c46643938a0611d435f8e82868f0dec1a38392873700a44ce4393805232144ce437b805225fa1a3c02911fa015427c834708ea159c1b9c6eb0dda1c2c33a8850868f23840d8830b82362d62184c0d1172907de0fb84b70dde37641c382d91eba1c143838caf0cca155c008800919e6004c64a87cd00aa046c180837283ef0c2401488fd125e07dc4bf4309824a00a447e897f1d3626841848513184d0c260928308860f1b5c26586b70bc90c16281818c83ef267c10e81f6847f23fc281855f138e26c433a866515f907de1d988fd03de015427c81d71cda238208ac8ed1266185c02a81148373197432a87e28353088c0dc411584320c1a03ac7370fca1252030c03300ea04540d481f7130e26a42808125072e19fc08d893711f6018412a836e83ef04544828033022a06a403a89a9081e261c02a8501037e06dc4d786cb0c36170c3048255072e046c3d241b79d36261a0d4c11500ea06a401489a300663c2c4d7898709f2102c01489a30a060e5c0b487bb0236037449b886307761eb40d381b10ffa23a40db84ea8353045401489a300660dec482411580ea00cc08a81a903ee0c140958393070e0c2c7b883930c5e25ac19b82a7173a24c44f1823f0f76338447185c5020635bc1af834300290c161c383470db60e5c08d8583060a2bda1a3c387061625ac1538931047e2a120fbc1a900ea00cc0fb8a6d068e0e1e27c84f7130107de0d481150db601d4019840f073604ac1c98275070e1b2c30d85c30c0607dc3428b830e2a193c571438787260e1a1cdc40f063613b41a3c125072e0e6c724431b8d96186c2e1860303ee36142f385e9098a0d1c18d439b872e0e1e7b8833593023a6c4d3431b8c8a1b2437983fc840306c40688cd2836f15f47334169823605a20d4c11500ea0646281829e82d3278c129833482533a6c4884115876604540f7811500ea00cc0b48029125e0494289812882d30454019802912fe267447e86db02d1045603a80330b220454014898912ce0a9a08ac11501ba06da08ac115024f00a447e41159f3e00a40d4897e80eb00cc03a8387022a0e6c4c34115870e049c03a89ad032200cc1008223123e0454095890507260ee44748561063504561c38075135a06441008223123e140c019839702290f4606888f4822b0cbc45583b911d215840ae8115096621140808073173a06044f181a714990ee60d880d115f108061008032824f01d41c389ad130e00cc0c881270735045608a84d4873726a428083970cfd049e28186170066015410e88ab09f239b4474856107360ee40ae81270d722d921dcc503043a04ac373833f135e062e2dc818a8737185c10e891f060225d43be89bd102e0d5c1a780c30d5e329c26d438780ea00cc1c3839b04c226021cdc6db09f20c2c1cb83b907350e1e36d839707720e1c683886d065e21321dcc3d507ae0cbc79943878b220e1a18dc5030c6a0c6c36786b909a628fc20284690cf21a92185c6db1a0e263443581bf06150e6e7b88386872b03bc0808014871b3cec48f407580ea0644019838d120a0e5c08d81bb1c4226a21c6c075130e00cc27c819100aa0e5c08d837b1352070c47d893a86f7261c74d833f135d0dce5ad8136860f0c045c3407580ea00cc0c88307120206ec1b0c26113490cd67458b9c860f260c01980550db60c1c0e189a4860f260c0198e9b067e26aa182c8fb145238aa154ca3f1da909ce0e188fb057a09cc1b7416980aa070a093c561149604562698a3f01de0f6203ac075032200cc08a812704ea06ac0b484ed184e2cf213ac8ff04c3160c2424127824e06ee2818bd2824f0cfc48141158066049c08a88f71252260427b8168822b00cc27c811502d206ae4988185872e046c7104169806605a41cb8f711dd6238a0b4c1b10c6a3abc1cb858502362d6448c8047158d045647f81bf0229049e281812717a623da093c5030c22049c0d381b102d223b446886350ac2368436786b91b4905a62818bd30a06233427c840b0206158474184db0b6a16bc25283e1091615f45f5412797a604562dc8611060e21dc47984f90236102c1cb8e451d322d641dd86570ca2097c130804b00a21eec129858a80eb064419a8075130a)) (q (ReplayFast.packedGroup 6 0x2574117820706be030c365895f1c4a2ebc478895304ba05fa117c6cb12be143c7958baf12a506b6365862282af160c2754131842a0cbc12e8781069d04b62ab8f5a820f0cc450740f185e60a2205cca0505423d5a04dc0d31aa1012e2058cc8805703c449181ad12ba00b4061820712aa253c02588f10496093c75a812d12c202e446a810700560d5c3cf89c50e66216429b87471cae152c3b3888712aa0cfc4af81870c262d2c12e8d1901360ed205cc96103d60ac447880c3110e25544a7816501ee057445b893917e21e644e287b1146a216409887471cae212c23380b88263256c2b08503067e0c644af8b0f0b72380c252812681731b6c1988169074a14bc39484470fc61d843c5829b0e960de402781bd02ae02e4098416987460dd416e8714825b0f7c02f8169020d012e20f804b0376256a025c1ad116e18d40788923005a081c025800f01de094446a812d12c20f6c54b84cd1615012e45b80f1124600b4103884103d607e40618ba50f321e844f182530eb20cbc061888712aa253c27b858302363dcc2738ad306da04cc09a838b05be0ea42578939037a3c843958ae90e4a012c4a941ad81e2248c01680c3040e06b41178841017603ac07788b711aa0d5c3cc89c513c6216455389611c8e256c2818a4902363dcc569838b112e24e20d6caa712c203c449180c3040e0d5c4e2885907ea254c0d682338a120a7a0d6c8f1116e06b4200895a835b030c0788923040e0d5c3d08759005a221c4aa894f0a023aa43ad8ba9035a235407788410466242c4e288590f3228d436d8b230e8e220c233852f0b2a3e5a1facaa712c2189c4ab83f70d8612c468683f50cc6321a1ebc0ef11a9057e385815f0e0d05a62b68a450e16057e3768ae4817b02ec05e816881e3081c1eb802d01e2210411a823106b207e40af890a82db06cc0d7415f92ba03c442081eb11e2040c46a80fd116e030c4438955129e10044ad81b302be05b449c83db12c206be2a1834c82db22dc4ad816d07b625820b6c8d50366150c0d786f30712053c0b6873510ba391a0d7c8d50a8619640d981af0db21bf442e880f00c9057e42081eb11e2030c444852b099a106c49c815f035e1b6437789610cb21bf442c881900d610ce613895e883714ac45b88d512b606cc478888712aa253c20d834d173625821a6c6590dc21bf442f87690f2a0d344ed829505f60ada20dc8bb082f19946fe440191e222dc19f83191ed2257a1efc55f07b71c2c38386ed19890f5e0788fc087ab1ae42af84d2877b140c2af89c70d7e134a1ddc0ef10810ee630b8d86876719645a64281843a0a020c4c18917f90e6e2ab8cf283e33c943e740018c7e07c416d8000872f2ae44ff89fc87271f7436f8dca85670acc1ba43618b723a82130c26113a10d1e179826a867b149c2c7430b8ea6273c182c0d31d6d0c063278ba285fb26944c08b6111fd0b863328c92824f1b8409342d9992224d2163cb531b4e320a15ec04906b50a9e2b18be4832712a425e418f8326063a0efc18903bd09d604a8df10411073e73c8c15039e1d220c7c189031e37a2139c0d9036a13cc130c11b058d088623e8e3c84033e7c16741f381fe105a0e7c1f306d906fe2318a548363341c36d899883570cf4626418b8dda00420c2c6f104010336066830d0bb23a242ea41698de23c8a0b3ce150bcd049e1988df313f904863758f00819b14cc6a1409d887a1c2a032c4f71459018608d84f7013900ce03080330a0e29fc032409d8b060272019c033019a06141cd406580c2019408ac50718dd01960198065024e04541cd80290b060e5c64282bd02560c047d74065822a04844d481850065008e283862d039e0fdc21c8433015a019401180211b2d04860908115006606ac1308166822b0454019412180c204842838c2700c2048428380cd0066049420981690066062c0c289a8831700cc13a836100660e5c08d8185113a25ac4d382830f4e278c3d489f10f76219c72b8221164505a631683f7087210cc01f80ad0a42041403241218066049409086db005223f41cb811b019a31841cd858304e5059e4b5898d054d04b672380d11865048601489a2822b04b403040cd975e018204ec8fb173a1a24715406182420bf41cb80610066103c04e80cd070e0454095818b035621840b3811b1a5206c42b688e2822b103c25b86ef031634a416c852b195e0e1c18583bb0f761f0c4078a2d134e102c0b440cd813a0bf40668060813b048417e811504da0e5c0308033060a0e4c09586e7070e0c2c1d98331068e05941dc81bf1a561eec3df89e30f6228d47cd875516a20ddc1d287171d82146c52782e115a6097c04e43b9934a393c5ce89190f4e088c4de8baa876732144984393870e12dc16c81ab068f046c33f81b111c50c2e1c389290cfe2602182c2fd022a0c1403041218066018408a82fd068e0e1c1cb8bd313be30fc35a839302560c2c64289a7081605a43dd8eeb02410e4e529837b899a1c1a1a3c0dd060906c60d880d114ad0bf617e8115006604942898bd285fb04541cb8061006637441bd8029134213e420589df02d21ad43dd847517022382100c649071107de4d2899d16c224c208ac061154e04520e1c6b51691062e31386cb184e374c59b84cb07fa1bb469441678d7a1bac37682cf1c0904e635f86eb0dda059a066c5030199) (ReplayFast.packedGroup 6 0xae447f40db934e26bc15c88e6800b3bdc26b800501b50bb67e482eb8cb22aba15cc773146e219213fc5830f560e3c3d64279983e23644e8414d81ee07540a64057865e16e42058f0306e2208c4148825023a205c3a487d710ce3c6426e84ad09be1c8438d873f0d0e3bc402b42699e0627a478b41ed95d60c9431a8e251da207b2131c46d0e821a8c1e58c250945094667e871a83db0f141e68f3505ee1d020cfc22308360d541f283eb0f32366c784416982d200741d08ad303ca2c5438a80b703da067a127cbdb0df9091e08d83d0844b116c009800900220f641ee84d2841f196c15c84650bb908062b681bf948a1c2c35f86ed0dd613644478009080906f613885408323348c4eb86af1771048e3f884c281cb160c08d84f90c2e01540d98dd7026e0c0c3a8875713c6094c3998e2b09ce09f41d486ad095e089474240e38b720f9c30b897d15cd037619782ac80a301440de81368057037401588b681bb107c06e402b8056248c19780e312a6037431a86d709da049408d80e512b2144c06c812303222d24200895c8323258425386cb0db6257c2058efb0b720ef44ae412392b200ac49180e312a603744ef834904c62572072c11b0056248c19780e312a6037431a86d709da140c6e8895b12be160c20584eb0ffe1fdc51387390f5e27c44338f7315a60db41d383a9127203944b08a4711aa04660688d5081cb221c4aa894f13821d1c2f886870a5e14fc6248a548057038c4a980dd0c6a1b5c276802b045e277c5358dd1116e29444ae895f040e046c2058e4112b2140c4ad81570ffe1ebc5698a531271038e06e86350dae00ac5d7850703de248c52d89de81bb046461f895f11e2254c06e86d70c4e257407188f11246087430a8e9b04ba082c45b80e51055037661f895301ba23c44af80e3845e038a06ec0dd0c4e257461f895f11e2248c09180e2831f18547818bd904f9048e205821d09da18544438955129e1424287895912b6129c1f386ff06fe0a4427287d1048d037661f895f01ba23c208ccc3f12be23c431980dc81cb0cbc3d187af0f0a2e941b68c1d04f9037606e8923045e22dc7b480e501ba248c11788b70dae141c285895912b604646da88d51f0e083c38341198bde2e2c4b08d270dda331424b82ea81cb0374491825d045e22dc36b80e50dd61bc4323864b12c224e434f83a103ca0be43d587a90e66219c08589530a161dcc4ad410b8c2a09fa072cf4301ba248c11788b70dae258474d89530a0e142c4ac8b8b12b5037636b80e501ba254c071ce9b116d037636b85070a1607ba04fc40b0c2a0974197834f0f321e7c4f188210e662d4c1b685ff15ce0ea41d3811d0b823c7a015c02b12a618cc04f86d681432034032409f8056254c28888b70a0e2564285895b09da030c76784a7176635b44b0852b07b500be65f80948057027c4ad80a112ba189c06e805f116e140436b802b12ba00bc2678a5f067e160c420896105da0f5a06ec09f00be027c050895d082a189c6c540a1813e256c06180dd124608bc45b85010746046c4ac810311aa35443a88253014223c46e8826912bd028611788b71d36028206ec0dd12be027c4ad84150186017c45b838713a2102c08d879904a6055a06ec0c3013e03744ad8415005e017c45b81ef13a21e8420787591aa2048c1dd88d481bb23c402580a1987e257a04fc0c3013e2574050822f1c4a143c49188f1009610ca050c0dd0142256404f83df12b903760508959013e257449180c304c50286281824e80eb102c27c8055043a18442dc8b9506ae1e643d0879f10421d643eb87330bf604d4211842502320f94050827900e9027e04f819112b1027e2c880c3110e255425b84a709e2027c06e8e25124622dc085811b02ca0cbc51189d104c232440288799031e278c69881c6813f12dc04f841511e2038c11788b707a60942071c8f109e2129c25b809f0c4e105401780c3110e25544a7892307a60cbc4af840b0c2a3a6c12e8b2f116e047c2878a49154e1adc5ea89610402081c36d8167174a304c33986630f321e844858c87142e1fc417d83030a2a16fc0df402f805a00bc071831912b90ef606e892306f306d47078d7681c7038c1fa892281c70084017837912b60ef44a980e312b2140c07d824e877b142c20e40e381c625841bc895b004200b406183bd0a1e22dc5b0809511e21fbc6e88ac513a6257c485865914f90ef65e988f1043a2d8445b8ac10c3e3cac4af40e386f2256c0178021005a030c19f83f712460cbc1de89590802309c4af85b901c610744a983e70c22106a20ec6331b59038e4918223043a242c47880e31c4a042a20dcaab06a91006285826312a50ef628183bd0abe33142588a3e87ef00b4017833f07eb0de44ad810512b22ebc4a983df81860e8e11788b709fe0f9c253811b012a36043f4805504a623c46bb859a86f3030c1bc822f020a03fc45b895911aa14f46d743798b22017c49185910746248c06183790f3627421d1c10103dd0de645b80c31aa2235219fc95d15f6189c2f643198c4e17a435b86d086170c2c04d41cf8a761b6c2c184a700c2046c6ca89cd07520e9c0de87ff0fee1d0c3d789cf1ace035c0e742ed8366312a15ac375056a2c8a16ec5c718a1094674d895e849f2f4c200422f845e10744ac40db804a036a117c05f05da017c28786d30d76))) (q (q (ReplayFast.packedGroup 6 0x1bb43758da282b30d045298a85075a05d40c28384827f26bc00781db03ae159c1e687070e160ba437686eb0762368c0ce847902f903d651c8205156a02ae1288362802f229c00788c9151a08b411f80ab134e056448e890304320e2c02b8e1d00d6261458784fb01ea02bc0ea815111ce252c29e86e7076e35f43fb880b135e005c36986bb0d6a0d7438280c30c9e0c9a00bc8a7001e02bc0a8894b0dce0cdc54680ab134e0754473853d034e05641f384fb132a229409e835d0d820d0c2c184a70e0e3d7441b8b1d0b3212ec2b98017023a12343f48515061a285a07ac159151a08fc70e8b0f130a229c007822d0156269c48e890304320e2c4b983cd05f21f6419483ad0342252c19b86e70422160c253813f0286030c07a809511ce1fa43f987ef0a3a1ec451a8a170f2a274c1ba820f0e3616ec14a878c827f01a409f8bdc81570784560850f079a0ba40558097034a1a6c2d940ab810e02ac78d423f953621c441b415993562a340ac423d8db62efa116ca8d156a081412541ed83da239a0d7c1eb134d003e453822d035e232400789a1078e229c1e28315140a239c0f5c591199e1fac04d41af878e229c79a816d862a0f12007c3c7114e28e40b8800f06c60d7422f82050d8e0d0c48e803109ae06bc2838985034e08f43c1875902da07aa11ec9ab120625d402a81eb8a1223220d7c2f9078905b6481898500aa13b473f400f82e2240c51c800f132a25cc45388a50186041408180fd106e239c46481eb068639cc55a835b135624740fc8383129606bc4d7816d045b09a44d341af8e0e1c147ae8557032b19946d1417194722a6c41b823d146505864d588e7047e279422f415988be39cc125400f878e003c4a583370d820e840b088c902b2239c5c781db13423c4c4d3415982ca0f14007894b02b226bc0b086eb0dda368c360835b06ba229c13488c907420cdc4d3817114723c4c4d04171805a04242b48e0c82c31ad4360835d027a1b4a0acc1a70d820d6c1ae802d0186081c4ca8973114a05644648a8d01ea078422f8205106e08b447389a7135624740f581af12050566360835b06ba00b406186d9114e056448187d9034e081c4ca8973114a072c0e888e7134e150c18589a11472117c1028837135624740f5834c82b300b406188a715362a7441b81d11472269c5df89a0801f1b041ae835b0de2056400780bb07020f1415d82e50555056637986c106b60d7401688a7106e07e41c0816102e205643ec83c282c306540b040a18fda0282134c3c5078e0c545064251820a20da0b6c21902d908b6793822d106d092e1b180f9106d08fe1b1835b0686357a102c243046220da0f6c9e5156a357c67b8836837b0ddc50e86f88107020c36b40fb8066257a02ec0b902f9016e3608e3480b318b43e040218d72229c019802b064a020c4d38025004201642848063028226841e58a6f1716098c4d782f70a5a1a5422784a280b300cc02c802a804b0c94570828f04d62c241798741079500860038021004a016c02e8ef30a2609ac26c82f501f61a8a041cac1052d016619288c900ce01840548b908033046c06c832f0fd21fcc4f182530f461ce47b9836d17ee0d4c09a813303be0b7c731801901320164041840b0eee06f20cfc33119e105461e683c503ba29ba0a6c6e706ee2c540a8815318e101ae0f6805711fa38744bf806b133e29043138b4913422b0435b899d059e09742c18167078219bc3b989a280d738744bf88fd033e24bc61f89a1040a01ac3698b63133a160c0a689a30ee609741e0414d9c3a25fc61f89a1078a0f340a681cd03ba04f407d8a7706c60bdc10386a104ba193c134406b987e268470e897f0d6a082c4118825102e219c1e681e1133a1dcc4d18a970e0a245c327806a840b0ca418a8a77039a060c046831f122e0be447e8e1d12fe0f1c53781a1128a0814108cebd1d7d0816373825d0b72086430b889912ce2624276850f133a09fc2c1840b04163b0c1288211105620a408e868b0f0a1f5c13d8bc11e39067e47e8e1d12fe0cbc102861f033e2682102c32f1c3a25fc0cf8e071341067e20582c6829b0dcc38340fb88d6128a075cec50ee5015e28489ef0dae1ae43138633000a03f402b40db85d60ee202bc50913de1ae436b86270c66001407580fb0186053435a86bb0d6e309c15c84d30a56015c4d58903106e24d45d3832f0f3227144f187b110b2215c43182550226036c54b85690aae092c009820519ce0a4c7f640db935626bc06d86db155a1bf40348659176a247202bc9ef0d72142461386b50dae189c319814d000a0ae426980eb01f6030c30786bb0d6e09e42dc8057107a24a4476840b0416208c41488170ffa067c18c893703c2361c6c48906833f07ac495887f0abe2a5c2b485571262241c00984f5043218ec0ab857f023a3bc42ec40578b720cbc02b8319152e15a42ab818710ee23e411f8cf3100e23dc475840b09ea160c31d81eb033d015e2958b990aba154402b89870096241202bc6db065e16e40c3887711f223cc679880711ee18ec0f5805704aa0a9420d83e507d6366c19f42a5840e0a942ef433f8db6287a13cc90104f224ca15cc0fb018610142688ac308d22cd406d8319135a239415c89a486330c644c38905009624da18cc33f0632233402588da867f24c449488ed041628c43b94319830e) (ReplayFast.packedGroup 6 0x3a0f6c61b001d07ae365800e83d317bc13541d78c0a003a0e2c609001d06ee2e1800e835f17bc20941a18c3e003a022ca41001d010e02280430d963b7a0c2c415008a09b474d83d3114d043e0ea810e80d30034001800b030a01a20cac60f008a010c30a8617114e228c3658dcc83270cbc17c831f10fa085460941858c6a010c01f8a7082fb156c2b7845a82eb14cc0c940e783aa00fc006804101ce050a0b6c0551879058635a8a968233030c06f814303aa209a059c00d0016000c034c0331081008600982ae801f003c019895f023200844d381e1114e0f341e382e900d2025c059851f0b6901a60f083c7079a2b0404381a5034216cc5568ebd050e10c40344119801e008428789a681f70bdc34a40e58a9230da007c8c9001e24d408c89af01f6240c07288e702da26842a481610fe605c63d181b482db00840dd89a681cb03ec481803312be00844d38a79114e022c4a580e51342140c5b286d70d7218bc74e40e59192003c0724161801e17d449a40fb81f600845d789a681f703ec00789351192261402a89d10f421d644648b3d17d903ee464800f126a03644d080c30042269c06888e70ac2140c26a86b901f629247be40fb81f62324007893501b226840618021134e034447385610a06135435c86cf094a136c0ed85b50b5e10b42be832f02362cf41a78e0f09cd046601089a71192003c49a81191342157c2fb894b02c21ae4521811b0742030c47a41618042269c08c8b651341046601089a7023229e448188c9001e24d406c8995114a13cc25380191ada14ac2fb894b193a274208cc985119213fc007893501b2265445280191ada14ac2fb894b01cb0e8416c40d5812a0cc44c540bf8a762ae2051c239017d01661e683c7063a29ba010c00f126a01640108903043a03944a583310146239c1a787a10eb203544c28e1d0232232206ac00f126a01640108903043a03944a583310146239c1a787a10fe21d64019895f1c462dcc46483a100d5028e05189af0eba05d406a87068147003c49a80e512960cc402c8021120608741a7879913c6028c4c28e1d11920e847b940a3801e24d402c802112060874072894b06620d3c4e288590f3e274c019895f02c2247418f89b5001e24d402c802112060874198834f0f421e7c4e288590c2e1ccc4078799146a26544b988a51192140402a828104fa0b541d28f3f0b06028a0b0c0590042240c30b800f126a08741d9413f81ea07645028a6f02d903d61e380f507990396019895f114e039409f8a6f02da00cc4af80e5114e04fc5378a05078d04fe19481d9079903d61948a6e81cb239c072800f126a00cc4af831f123a229c3ec83ad062a0be402c8021120608741e3874d1e6a0e04464829301a22e9c3cf8793056e193c32c8fb5135d0396473800f126a01640108903043a00cc4af88a7078a05441c588c9065e034464d40d58e0a156c0ca40a78c6e0c941e283cd014e2b841a3828e814f0664054842f03d1009619286350dae3d341e280a7033229bc04b82f305ee0c4c351842f04c5008631a86d7004a2bac01040258066257c1928591001e18d401283cb07161b5c46480d50a0e0b644d040d58c6a1b5c010c02113bd009636b84ed064a229c0d380a701aa039446480f5004a1d0403382f51de503d600789350a0e09cc4d040e58dae2bac0a0802481ab069c0078935114e281479a88e7119202ae0688260814f022404380a91d920c4a02cc9ab0156239c02c89a11f6e19bc62781750e0901664d58233135600cc4af85910c4e01643cc87a113c61d6477688c9001e24d44ca8973130a0394280890300aa046c3ef832f1ea204d41b680d5018a3a1202cc00f126a189c19789d1069e030c103805901ca240c508891d0ce60c7c0538e42815726ac05589850c52003c49a832f1dfe3bb44d040ab882a02ac48180e58c562d2401086d68157003c49a80e501562682072c00f126a189c19789b9119201540d980d1001e24d42808bc881570cbc77f400f801e03ea041c0890122079a00bc40d04521f2c12d8e76801f003c4d580831342058400b81af001e26ac07289af0db602ac5a440e58cde1c14385856302e902ae00b800f02c226ac04189a101a605f44d785490d6e268427986271aea129c1808d62810739cc51c845f0155003e00b80e50236269c07a891d001e229c5d78985167a020c4d0817116ca240c58786bb02fa086402a835d135e030c32c8c651712252c17c8c0914dd020e00b80e5134e2ebc59e898501ea24741f3813f135e19640c286bb06b60d7410380c3012a1fbc4e985dd0c1e020c587418587ce129c08d86d113be183c481821900aa2e246c082f901a638a4473413f802e03944d38baf167a261408d86f5027e239c06980950fe61ce40be89df1c16240a0bec6b5054e1c1c38285530329039600b817d135e039435a87070e0a3d743328da30ab6155c47381eb134103960be89af01ea247400b86d10da6277c3198903043226142c885cf024a26544b9851301ca239c081820082fb03d448e800f071603aa07ac0f5134207b40be89af0a92003c36d82b1002e0e2c4ca8973114e06bc5da811b094e0c1453787e90fda252c4f187b104a6216419b8ec3139a285c1ba86fd0b1216f42dd82db0536195c397417d802e03d44d081ed035e07140ba87070e0a154c3368da282eb)) (q (ReplayFast.packedGroup 6 0xe637c8020804f009c4d28139133a39cc092802116921aec630835d0db6129c7738d38804f00cc4ad812504f2246455a803901762a141ad8363029a009c6c4831f0106310a05dc03312b61d3c13c8919048605341ae8ab5002a02ec01c81251b120c7c04183c50332003c05883b1017a03ec19086a11c0a0b04379838880732ad40b2803884f309e43a780211f922064769427d827e04aa13cc8ff045200cc4ad802511fd09462a48d7c8273094409c88fe84a309f43a7850704d504e654d8138833f07ac368419386c6081c5c4414d86860d1400a402180420516019895a80431d3c4d48021126209e40a289a5090623fc0cf852b04a2064c36989ef09da14444ce814d1302129c48c82190521064e13c8145134a16e401089311352120c47f86130d761ad452e835d0e0a2674061864f176e064a13cc8c504f209f636981eb04fa2f4c47f427d98de09aa13cc9a9154e231413c827d050223fc4ce89a50c66067c295825111c6034c6b687e91042094c4f186d103d6046c4e682a30e220a0a140c0a7045109f613c851284f706941e34279833e26a4101c4170405067e0cf89a884a326a40cf89a90ade156c20b8e0482bf0734020414d88b219dc18f87051f6a1bb41784145804224c45468e73002a1724010893101f20e4209cca39002a3f1451940758d22003a014c1ab0299008603a899d005201d44d4899d0272256c0a288c50042260406c89a5113a2634630801902be35b447f852b0c72336a0afc4a701b22e9c00c8c9d0ff235b2010c0d9134a256c20a83e709fe0bf411485b90c22057c29584c30fde274c12885d90c9e081c1118fb512320c5c5f0870505a20b2c37686eb08ee0bbc010415f8bee04ac198870b0e0e193c3758a7d02be207c48c87a317f105160a2819f8e161c1c37686eb0cea38120a2c145032738744c04145934a14ac0a2891900b204ac25383e709e212ec3f4819f0b72096a0a2c4a7044638744c084f105221d3a09cc99d19be14ac09c812b0dde3ed41b58f5d0cd22464702855b11c6037c1978145118a064c4c0862d1505064e4ce84a7082a13c40c982e6828b037c7a78f928273267466f895b028a04e20e9cb490c5e2aca0a2c99d04f2129c02286e7066214ac44e898d028a260427881d3097a0d543f482070326285c48c85b70cfa2a2c2f586ed0dd611bc70242798186037c4718b570ab6377c70241d389e2129c37383310f321e841298a170fe2082425d81d30b12126a0c9c045040e085447f8e650c5e09045ea41458c5a2a0c09cc8c50742324203ac9a9082e080c0a28139118a064c7328023130234a435e86ed1c0a0ff433d8c4f0bca238c03a81ec8327105c10182bf028904e628489ef137204e41918bc4828b105c10189a5032623fc13c850913de2bac0a24279882e080c0af89190bee04ac4628107032b318c3cc4193882e080c2fb812b06621d3c66e888a82bf057c03c870b0e0e0054340818a80eb03445a489a507de22744c68074830b102c5fb8e9714f905f612988211ddd054612e811b192d0166001814b039a025a001c00300b104fe001813e81eb000c07a40a78006029a012c00300490176001805c8173000c05c4031800600c20a5c00302a1050e00182a88233000c38e410f80063cd2045c0030115039e0018a9c8167000c18840af8006281204bc003153d023e0018454811b000c22b408580060f72034c0030895010e00180ae8083000c3ec403f800629ba007c003012d00362b68a451a4a1c2a005c54901be002c1aa87a1138a1fc442c8e4a80171aac3588ba2800701a4001800d0016003c01f81150f9900fe006800b0006003c403803f0082010c42189ef0a1226e435d81eb0c4e05245c9840b1022030c664883c808700340058003100e00d674d825a801f02cc00680030016010c00a8085011e023453b8035108638743e68807007e010408c8811001e039c41e832f021e052c0a181d51dfe209a0a5c19504ba030c09e81930799043e01f80030082002c0a5810f0291039e00680030016010c00a834b01ce209c29e862708160034001800b0086005427d86d10d760d742c180c31c210466006800300160214047808d14ee38743e6811902fa20f208cc03f001a000c020800b02323ddc04a417d801a002c00184a707ce010c00a84fb0696039c413853d09761fa441081638416096a01ac00d0006002c0b187cd010a023c0468a77008600544468895006a061431686d10d6a36d40e78827108a1c14383866902f9061600680030016058c3e68085011e023453b8807008600544468895006a20446ed883d0c661b4435d86b5039e211454b824d06b5058e006800b000604944038043082a3a6c28982048087023c0468085001a000c005804309da140c285850f14ee1f34421811b0066129c4208069100e061402a881107ce2d846c0883d0186034c413836303b609341ae8e29078e0d041618162808701a40068003001602cc5d787cd008200fc5568843100e3a6c102400f9146010c00740fb8bde03ea053c5ef014d00962f78024835b06b4007426b8bde0cd20e4c5ef039109a618d800e84cf17bc296416f82de003a120c5ef0481098e7cf800e84b730fc00742518bde317a125c5ef161d08fe214800e84672b5c007422d971a003a114cdd1001d083e2f782ce840b309c007420184ce) (ReplayFast.packedGroup 6 0x14ac00d800d066217e200dc47f08f6165c2958799146a266400bcd070bee005a006c47f08f6165c687801b0042003446e401b8a56006a010c16b06a1006e2fb8941020e183448940178dce250200ac47d090217ea005c0330055001e10e83088003096c003800b0002005470e8022802b001c313800b000223fc13589b91189001e005800111fe269400a8981002e001c498821d04ba0a340898e9b031e231402385090291005e05580c3002a26044d28001009623fa00ac11500170054005805f11c6005c18f89b4802b26744628007002a24c40d38272802b005400b899d118a00cc4ad831f000223fc00381a112620f2401c80d9071626941ff810c802b002c4ce88c50066256c47180071262036400d80071262000447f825d13fa1e644f181e4801702ac4ce8015118a0084630800a80430004319862705f9002e027800b133a037c01080e51046005446280170066256c18f800111fe0094339869f065e097434285fd017900964ce80df0042000401288fe809f267406f8021002a2314019895b000223fc00b81a1007200964d2821d06ae1e843f883048017267406f802101ca1fdc3d38549002a2314019895b000223fc00b860f004a00e44d2821d06ae002c3d085d3024500e618f867303760a7c11986a508563972012c32f009d00560108f930f421fc406f8549000223fc4fd8e1d0dae26040d0862700962692000c001134a005c11d867303a500060038931002a238c0108025128e1b8400b82b112d6227419b83a10c6a1b5c01c84ed133a02f42a48f930956131c3cc89c513c61ec442c885706ea000454840399372091c462402581560054471803312b6005c18b832f004a231406889d10f32278c1e2838b17390096019895b002e0c5c0a54015802e00cc4ad831702ca00944a3801500720f0a00ac01702ba02bc05c815b02e6028c00a40258066256c059803312b6005c19b83170716001c4988067040e2c9c3cc89e306d209541e680af05ee0f34012823e80cf03cc019895b002e037418b82c900e601c41e680af05e60a2c144863900cd03ce019895b002e0c5c17780af0799037600b803312b6059418b8021161a085c4608931071600e44a386e10662037406180f313fa08ac3cc89c50f6221641ba8c411385037619880210dc20e2c00b82b112d6227406e8071027214ac0bd814f033a06f41bb800f0c9e1ed417789c50596081c593413986621b8455c83970f3a214c4f187b1146a05a206ec3310dc206040bc852b029e30ec55c4017802e02ae003893080bb16e47948f16802f246400b805c809f129c08d85f2802f008405588ff17fe1e7c4e98017009e189c0d08fc91349005e02f8016809f008400b832f13721b5c4ce84ed094e02f402788e2817b037c2a48bd68157005c31a86d70a12267425384ed065e008405e8bd70a9202aa05ec0170c6a1b5c284899d01be02ae47186350dae14240f7804f8742006e09f8946802f0e2c46280170c4e006c019895b07420c944a386d7079604fc27681a70156238a00dc5cf118a0cbc4c6889d11fe08545ff87990f421e7c4f187590fe21ccc05e899d01b2037420a8c610236129c51181df192e006c02782df04ae0fca06ec0d9006600845ff879f0e661e843f88759042a26344b5889d1302264c66b8055031205d409a836704ee0c0c17d874b038e06e400540bd91fe2314011898100aa2b9c0f581bb081e046c3ed81c4802f23141c5832f0042269432c8223141e1e7c39989d3017a23fc7e481eb0342005c11689810c2e0ee402a840f0b6e0ed412a81c4802f269419788c50042283c3cf89d30716196411180bd11fe3f243d087590f32094c4f1834b133a07dc10280d9065e25ac44e84ed03be046c2538bf704c2288c2478099002d02f6019863512b60c9436b83cb034e02f4139899c817b141c3a78f1713010176019895b0042246402e80bd01ba2692086cf73118902f61978857017a1e6451a810d11fe0cbc5a981ed10ae09540f581bb03ae1a1454a8020821b0cbc42b80bd138a21643cc8a350c5e008436d871516461a143278a72817b0954507834f1422269410388ff0c5e00cc550895a80bb051402e8947065e24643d389bd142223fc19783510116238c7c980d100d6231202ec02112320cbc3d389bd069e27c43d986e1056900e6471803f03b20eb41d5815d00e200e402e817918360df4292801512ca08e41218ad880bb00e429588e302ba008436d803f071634e40798931118a0cbc02e8a130c9e1bdc39d885280bb0cbc0618207193500e6471803f00e205740ec818100ba34e407983950219009e1f3883e800f009c462800706b60d8c07c814c800f009c46280bb133a120c47f8a8d0042081c01c814d002a38d41ae8e73156a238c06189a51232152432c80bd1302001c0d640bd87ce185c2ee881d10321fc442c82d7098100e601388c50176267401080f90492090c1ae89a512321aec1a0865902561b8436886d30c1e13b4288898107ce35ac42c803881772a3407e850906ba0d8c36383430062135a003c027118a387400380bb1339001e1a1800713de03f428486b906be08d477b40bb804e231470e8981000e008444e896b131a12dc05d89a50c4e08d416e40bb89e2097420586150b72082c37f82e302fe0f9c41186571f8e273c40b86a70199020e25384090415)))) (q (q (q (ReplayFast.packedGroup 6 0xf12083c25d065e234c22940f38716041a010c8c3004223f431a86d701e6008447e86350dae05b44708cf5037b01c47a6416d918602c47588c8e8043230c01086330dae03ce03080228043230c058897f01e6267c10e8021183d03ce31386d719ea0702058c0b10c6625fc31a88fd04b603cc1e2838b00d63a6c461410d84ba0cdc0b68a6106d103ce07989450162189c4cf863511fa183c12d82f9063e245c10c802481e702c4319897f0c6a23f4313892f04b62a141a0813f01ea0d74103802d018603cc18f804113c2073408440f3834e0f140a5803f118605347548a2102d902c607981c5021a251401f80f5065202c4351410d838a0e2c03580f30dae096c0de88fd064a1a8c7a680a719ea04320e2c0f30da21b5c27681c5128a0e8403588c3023606f447e832507961a8c56988fb021906f61d0806b11861b5c12d825d18f60702079c6d10dae096c34280f3020e23f40e28945074201ac0de88c2838b1ad435d80f5078a212402041c180ce008c0e088c2820f0c941e240f38d0a24bc36b825b071603ec03586451186046c0de88fd064a1a94079897f14d633d4205899f020e16e4308803f0bf6251441587af15a503ce03583251186018407941bd823613b474d828312fe1eb43d480230ffa219c2c184e70d521c6a0ddc6e1140106e6177800e81e718dc07941b189ee0982001c003078a053401f415b862e1a8c236816b01623d3204cc33106a21e644f1839f16ee2e741398a23073a02640ad41af894e13c425e400d801a0e4a014c00d0051027e006809e835b00340e74019801a0062066c00d0199067600689c883370034747418f801a3bc203dc00d00f506360068d9a82b700340e340ed801a3462072c00d14a90386006874a810300343a1407f801a2d7a03ec7a10fe20eba012c3370742097463b402194c205b200dc0ed01fe005c0198ab51081005e019890a801b006c4bd8017131213c400b8989001a266436d80e0803718cc00b8989094e00344cc847f090211f436b84ed0db6328200bc021125603942218441087e020403f807d08fe120423e801b12f6005c0f584f51d56385c0128615031d005e36889ef117e039400d897b09ea18d447c8017034103f607e85090009006e574800d13320084495801b117e03f4283847f09021ae426a86db138214ac5a7401b81ca13dc006847f08fa046c00d84ea81cb056c03986d7004224ac1028bd311f218cc0c689ef01fa03920c6c97b1d3622fa0adc073053d039635c80048097037405c815a802b02bc385400d954e012c00a863312f613d4006401585a6003612d804b01ca26442dc801510521ff40c68989001a24ac23f847d09ca13ac252811b117e142407e8c6f0009063623f847d09de38f2072c25b154e2644308861312f623e45e98033014e2552025c0e50066255402588bf0126048c36b80010d360f32025c25b001a24ac2218441087e020403f807d031a13b4011807312f6262400b804b031f23e45358d36831b096c006892b08fe11f436986bb0d6a0d7438380c30a56080c4c484f31c210396019895501ca1c1c19e819b04f503960a380e504f6163a079c0f30d490626101870682db18540b6406b824a01aa028c50100a105ee2c881e682f316442bb41758b2215ca0b9c5910ae105ae2c884a282d316442ba40018b6600020aec5b10001056e2d68000829f16d4000414d83c600020a4c1d10001051e2a98000828b154400041398b4e0002091c1e10001044e2d48000821b16ac000410789420002079c49d000103962d1800081bb126400040b98aba0002057c563000102ae2b080008147159c00040938a1e0002039c503000101c60ed800080730c940a54021801a07ac01086d08047142c0004021801a068200dca270071003623f8481001a008400d88f900e2264431789c11c3a26e4011886c80e3008400d88f91c4a000431a8e1d137225ec76e804b1311017e02c812a8037003402f897b0c2a120423e807110d21f8400d40718dea06c2033cac10001017e3198a830043008445f800d000211fc240847d138213dc08d886b0ffa055a010c8bf0042003423f847d09da140c285898912f600cc06c8209002e255470887ff11f215243d188dd13fa013e045812a8073219c0d84021917e11fc240802114f21b5c317897b0c1e0d844c84021917e06bc47c8e9b087625ea006c00d004225ec01c84f9117d00e601c8ac1007200844bd800d09da266402784f11311013e2af89ef0d721ad41ea8323136100e6010897b001a13d40004021801a13b4637400d933200344c4802111f200e457588bf14f237540004039801a262423f897b0096264401c88bf04420cbc4cb87fe8097120423e847b0b7218441f38e3a807326640068989004223e423f82210ffe008e3d18022804b16e43088014804718bc73282410d6e31441978b32804311fc240847d08f608843ff87fb0f461f543f0802112f618542128601002a09c40a3402188fe08843fd87e10fee273c3ff87a3094e008445f8f590a5617dc67589408043120423e8a830c1e006e12e8600802f11fc23e847b00aa185421287cf04a6208427286ad002900364cc800d0002157c281847f0bee2504049825d11f21b5c317818c801b26640068809146a005c006880904a614ac23f848108fa11ec7638a68801b266423f847b0b2e) (ReplayFast.packedGroup 6 0x205c7e48061000a0e8402f41299266044401989230da61ad40f58bd3152e01ac476800504323caa030c6d303d61b6c2dc86d70c1e0444492887f17a601ac47683e709e2129c795820b088a087c411833b00c10446637892881ff1ffc39c87af1ea203fa081c6130b0613dc08d825d06da0a0c0e987ff0e721e147a881c10203305407640ff84ba0db41418339074e0ea4076819b1cf501864e7881700c103de25584a9033903be37383770356054a009c1030222004c2b685f701de291466f870b02561ad432783310da6141c5cf88f71116260a077c22d01ee040407780ff0f99040e08881030da61ad452241038a0e040a009c013022300844ac4013882a004c081c56d1916040c07b40138026105407bc56d19be06fa009c56d0bee04ac66f870b148a1bac376801301ed03fe2b68a450e161bac37680138cea004a07bc331000a03bc08080f7089220440ca8a0e816f1bbc0e1894881671ae40a1406188220332018c0710799005e1e383c50292010200aca8d0579001600b891f002a0014019890b03ce321413e88ce803b040c4f28b8f04ca07ec0188878802f005c00a8005003a246c03089070166233c05b88eb04522a6c2c380ff122e0444488863905021b5a088cf0f0fde274c64f8a7d040e193c08840ff9472041440040b7816e03fc00280150166233c0d98061120e13dc094891702df14f40698db71ad904a6283810507f2384c36940ff816e04540308907000a049400e80b304da02dc07f87070a56233c00a8db3122d03fe36086b506ba0d6c36989e117a102de48880b3119e007448d8015000a096c05b87050e0e193c6aa8557122e0a6478740b780c2241c00286c10dde0d6c484820707420432059c061120e007448d801513ca02cc48880b70186040c07f891710020d0c1ad820704b6327c40e87f116d614ac065c0cb0e0d02de030890706ba1b0470f40b380de1ad470f406f8c661b42030c06f119e02dc059838b002a018400240b780de233c002801d123600544758ddb122e15b4642849280df00140688015036606c200ec01d119e070c00a80050e0e1c1405b85571b6a245a00ec1c30e0a1c1c2ad80b6802b0614022801d00e6245c27680150c9e005c0c2822911d600140b7891100aa246c7f0861716c201ba00ec1850409005600e891f002a04a20c4c0730da5061600e891f030a1c1400e891f030a005637586ed002a31fa0c2c64f031201cc48b8023122213b4002811b1d3635dc0c288eb0ffe246c53587a3036a241a0c4c0050da61ad408d81290c9e064c48d8189122e13cc0c28c6f1221062600e8189123d064e00e891f0da61ad409480b7028e1c1a094c01d0e0a247a05bc669066501be48384a70236360406180d3119e01c41e682f90325007600e88eb0c6a0554488806f04521b5c03989171aee0012037c635002e1b5c0398917000a1fdc4e78305037a233a01cc26d082a3a6c14f807304c5007612d801d000a1b5c74d80231221007600281a10c6604a2002c06f003a001445880390066242c05b81f7808a38740f740b7922e07dc27788eb04b6387405b41f78a5614f446781d5156101be4588093003a08140028917007223ac12e8e1d00de244432782e31a3d0076458801d0a22244448f8005122e024c29d84ed007223ac486887b04b609742058615016e03f41f083e907c607dc42986270da21adc36d8a0b0bc907de129882102fa15fc2ff811d00fd03f630a840b04ba129c25d87e90fde094c410817d0faa15fc2ff811d0842108c2e085bf091a01340ce40b7894e244448d8fe11642082a00ec91f000a245c458803911d6081412e890d10f6387436b89110c4e13c4205891b0dfe05fc1718f2b04122fdc00e80b70cae1944106858903390016458803911d614244dc82050c66189c488891b13de1ae400280fd0816030c664890680df3ed40378908807318d401c4067840626c201cc22900ce07dc0198aeb0dae242c48885090072102c48b84a703de24241cc891b066e1b9c3fe85b90ee107de48f806713722e2c48b416f804605ba037ce1d066e049413680330dce0e84485806b00ae129c037891f03de111448d41ef8cde2d2431386b7041e059a037ce1d12220e84019890b00d6129c3738337088a246c31386d7012614ec7748583065501b6037806d066e00a20f6c61104a106a630881a883cf13dc51e41e38d461a9432280fa83c313cc7664011815e051c00841df811a023c0348179044902162598084834b113406e815d034a163a0edc0dd08090766257811d09cd075e2fb8fb50a460b820e9c6b106ca139a0e8c6650735073e332812c838f1b6c37388cb151a241414e8a851299064655a8a39104e090c519400d832219444de881713e20d3c6f68e390019003e0b48149029a025c01f800f054230d41c085250af107161c18389075a2d0a0e0c21f12f106e6612817a82db080456d405980b20d2c05841558c72008c36b415382a605540ce40e7878a0f1c0a480e6814b0b4416580a5026306640dc410787423d52079c149029a003a02cc03312b1008612d802100d60e2c1e2802100d60e844a28059122e38744bf80f311fa185405882f9026103ce035838b1c3a0c9431a8b410e7a0f2c36b8067001e0504584846d02d61a8a010c0210716230c05880f311fa0e844a2813f11c23ac40838917063e)) (q (ReplayFast.packedGroup 6 0xc4073825b0b721b6c03980590126008c2538027142e22f446d87e9060902ce0c480730165039e019802b0252039c1ae8d7106c60d140b4881081cf04dc07380f11202260c0a488c71d3607ac0c4816281e304c40d686c50371009e019802b09da01640618163004e06bc07385cd119a24040cd8045120a35dc6f8830481cf05740738193079a03cc5a280f0835f030c0d7419b831617340bb8147015e33ca0c5c6eb03a505de03c870b0e0e04240bb819b031506be12d80a580b202543f789d314fa327c3278207030a04ec0528016804f04d445781c702ba08a4535835b118e0cb40134163825201640618035026a232c68b88ad0a9206bc3f487ed104221640b188c7037e355c095402f87ce00ba097c33707423c4a002c12f0009003e007800480270ac40094003800600120c8c1910009075e7d68004814b02940024159856205620e9cde5000905860b08004839f0ac44f041cd95aa00120dfc559000906e65038004836b2a5c00241b19cba00120d6cd47000901e603c8004812f025c00241ab858600120d1c2c50009066e336800483270c5c0024179856209320bbc681000905d6333800482e708c40024169848600120aec2370009056e3cc89e3178d03de370854909861fcc3f687a310b203dc5f8414d8dda3d1207bc0f70ba22a4207bc7ed10b21fa410982270dc20cc45488a170ca2195c07b4149824604ee6c48004821b04344a4412d821e0f2a077c6d1003e1c143838135152e1e3c34c83c5079a06640ac81b8803f1ad400f409d8e0e3d740ba406d813a073c382401f8dd6007c461812d0139007e09a875f115a14f409d80050dde22d419b83a118ea11740e188c70d8221bc45c89df115e086403788bd09f60f9c06f83270986194c3f487f30f6201b4077804d003d037e06180df06ba22ca09dc6ef18ea1bac097c681063e04bc3064091811202440bd4137804631ba09ac135013b02743834135826a19940578c750e0904d60a380af1e2904c6122800482532ad400241138ce60012088c7e9097904364d689330682075a075c3a101d5042e4828035022a261a06bc3250136232c25b804f130e18d42c1840b04121fdc3fd88170fc2035c4d689df14d6090435b8039041e0bfc20180ad11d22cb435180fb0ce1035e7818e53193d026e25b804f024a33d45e9404f8c722bac36b88cb09da141c08d89a30b062c743ff87390f5e026c569804f11d101de5c588c30c6a0c9412d8bd30a0e22f403b88b314d6231c3088e17019f1a14063c6a308da02b203bcb8b1186160c5e98507117a18d44ef86b704b60c9436d832f00ee231c10780ad0d4a1a8c32786851ca902b60b5898f011202b4045cae103d101de31a8611055a385c002868502b5017611788b6801f14ac6c480c700b2301c0458169001e05240a680f3022604e409580970da60f1435d81eb05de0d6c6a3835d0dce30d410382370486030c09d840700ee10d4166864f019e231c45e84a7066e0172067c0cf11ee240425384f30521033e3cb8db10f4d022e55a807113ca05dc1b182430115031e6c48ab5096e02ec51c80c700e2121c13280cf0255031e6c480d7078a0e2c51c80bb156a0ac408581050832133406386d70da6053400181eb02622aa409582070092043431987cc821728e455a836306ba090c35d8069011e05e40c440d7947202ec55a80970292072c063836306ba090c49e8a39156a031c1b180cf8486321442140c7820a13340ef408b80d2023c0b940398072096a02fc1f110e900e601c88b30222022c31a8e9b11d900e6045863511da00e449981110252017c28484ed0c9a24ba045c039126616e408886110066248c04588b30252017c4dc84ed125e160c20583e7094e0e645f587fb0dfe122c3f088ed0bf60c94606408b8066248c0888039126618440458e9b11da2f4c19280731d3224bc12a8e4d1c81022e0198923007224cc2dc81110c2210542c18e9b02363a844768de10d0a0c9412a86a308da263c0b54039822200cc491892510fe189c01c829f09da031c11483250816042c459811b02ae1ffc39c87af00a22b4c095808b11a206cc6a88137019e011c147825501ad042e01c80c70b0608a44ef86b7041e189c0888415137224bc0fb8167041224dc32787f70db614ec76c40c78072189c0888415018e22cc4dc825b03de37ac497410184ba1b9c19b83a10f2e04343d387ab040e1ecc3998c2d02160acc00240c7824a23b414f80390222105474d840f19ea09a464289208073189c36b8111012601cc459892f0072046c47682291aee1ffc06387af15a6248206bc36f02020db2063c0331246064c08884ff124a21fc3ff87f70e72273c0cd8937060a2344038808b11da015401c81351266035c063861702b9066e0888fb50bee051c0518cbb11a224cc06980948327249443f8583035a273449b87ff0e72026c0fe4111833624dc08889290a0e24bc25380230b06064c45989cd0fee273c65581fc833704444948507125e064c4598023124a21fc0d6419590aa165a0c9c9290a2204420aec3e7094e12ec2958545019a205440e82530fae139c213857d091605720c2c31f0009038e02a80e282a715a45f141298126017a030c087039a068c108405f840a00cc4918bd30dae23b402f893702520e840958fb50d32052a02fc9330066248c088820b1046) (ReplayFast.packedGroup 6 0x82009c25b001600e401a85cf0119002e01a85cf006600ac000800904b6004c0b2803d008218cc4488963001604ac309821904ba040c1d08025066e1e9c3d583030f661ccc0e0802880831b4436b86bb0d6a141c4c3837b06b900f6009803300560d2c6da80b0806f1fbc38289d31969004e019802b04b60d2c01a8013016200dc09f812f025500de43988d70206160c6df4013801209b401984b70216004c08a88da801709b41a08a8514a601e40e7802d0bee1bbc0bc81f90389000600580010c4e38744dc802104b61b5c36881ef09da024c35b820f02ce198c01b803d0082060c0218905130e22a44bb8d2d0c2a09742c1840b0a2a08243fd87d50fc22f04300868b0d0e0384072807b07c603f2021c0010c4e1b5c04989b91716008201ec0010c4e1b4435b8e1d04b6083c36b8093007a05ac044808703ba04b407a83b0807b00043138e1d04b61b4435b820f1372059c33186a301f60f1201bc325015a003c351810f02822c22000c0010c6a00cc0158e1d17a60c9401b8229012604b40878325007e003c031816b089e03ec236403780022f4c04983251c3a18d401b83cb028205b458480c6806f00045e98093064a387431a82f7018e067a000ce1d0002002c01b803d025601640218987120a0e84035803b04b5010e02d8039008606141e681d500ad016e075800880b326b41d08b8b00d5015e1d0806b017e217c42c87a30fda280c47b8b731199010e19b82ac807b002c021803d029500de0058125006e015c1c583a1008604aa01bc00b04b600040108edd006e260c450896f1202185412e8583081609fc10487fb0faa1f845e085ff0c0217042df868b00b2016c761811f023a0204070872100f60fa407e405b8072002437a812b016e04342fb81591f6901662c182ff03ca09f447240378016008412d8001049600dc01c832f00b201bc253805b025604fc77f88da80b70e84373844480b3092c47b85830816016417f8c010b4100de12d824b004200dc47b858304ea065c02c40378012008412d85b91dba00dc12e821900ba258c2c184a700b61c1c3828f5d0a56193c332826f0bae27ac7008515102a207434383f107da094c3f881d9097a067406181f50435016e36086d90dde016c1ae812b11b6030c19b853d142e044202ec00900ba096a000c00b0126048c36b83cd0246010434d80610001010e1e3815f029500f602180f4807713d43264037807a00dc01d805f112102364c1811b04ba056c501408b950a294c0e78db8810b01a44c140838b72184c1df840b1e0617ec12c863d031901d63138635120101be10e805880d33a6c463405d8432016664f881d0fae205412983e708163cac27884a70412024c210859305210126105882b0f46280a01fc08b051d009e10e8150803722f40a888f6802b22bc12388cc801f078c1e54009801e04a402e80f901d2002470e87cc8013012402c8009001e01740748129004e345c07c88270a7a13bc3dc83cf007e0f9c00d813d0da61aec0f580fd0029006e09d801a80bb00fc0078129004e345c024805901860024456805d10860d141ad820700d222f45b887ef13a6327c62b4069804e006c094805d10860d141ad815d115e081c02480590012003c68b88ad0a7a00fc06184ef094e12f43f487ef1042274c03781eb0b72184c15185d70d0a193c0c286330d3d0176007801b004e012402c80c3001205a41ad86bb01de01a201fc0270092002401f86bb0da61b4402e88c70c5a33d202ec01b007e1aec369800f027a04ea01fc0270252003c1ad81ad02d2231c0748810804f006c013800904b60614319805d078a05d407d86a3093e00fc057405d804e006c12d8185027618cc1e286a50d3e066424f807501f5009e00481250092017402480590012049400d8129001e030c67a86d702c204ec01381a70a76020a02eccf50da5006e02480590066002402e800f003623540d9853d0186020e0508d6c80d308f4465400f86c605a41ae8345039a02144228083108601244238009001e0c2c413400f80d202140078363011a06ac04b81cb0301023603481cd06ba0d141b181690106210c0248847065a00241e2838b1e2502161ae86c10369020e03481cd06c605a46b8835d068a20440478587100e1b041968a53025601240048083013a1c140ea81a30799020e42388450dc2096c70e80830f9901a601981cd06c605a45318840809301240b081b501961b4c36084cd06b9012600480b302d205cc042800b001e02ec51c804902860e340478069011a210c5c784ed0db6237c0d985430b06299c1c58185078902ce54284b7001204ac54c80b3001e0d6c1328a3901760d8c0c886c7020a10640d98143108a13b43738543020d02ce019800900ba02be642812a810b05a40b98084814b3b844654079836e232a026c8db039222b2024c34502d20d6408c40238c2e0f9c12e820b08160b8c0bf882300be1bfc32b8fc7139e205c02680cc801300246378022804f232c60780c88047002c00486d30d760d7406180e703d616e40948149030a05840018a81001e04ac05986e7066e01640528011917a129c799400980e6024c0118049004e008c049804901e204a44c3818b00221f3403c8147015e0022008c18b012601cc4f2801102ed0126094836306ba05a41a28049108600d43e640f180160614001812b066e))) (q (q (ReplayFast.packedGroup 6 0x105400086270dae33d45a486bb000a004c01c8b8f03ce0132009c215065e1e72005c0330056189c007861500060614089869f0d0a385a001c00f006600ac000800b004201cc12d86d70c4e000c0348074800700cc015800b0042003c20a818900e61b5c3138017015602e40a2852b0c1e2f4c12d8005000216e400c8009030a004c01c80030256006c32b8015009a08740688bf10836049c3cc83eb1042020a00aca810029006e44581bb01a2233200cc5b90db619641768f4b19e621dc42988590c7613e4205811b04a6208440c8c6b09d613a42ea825f0b1212bc0c740178d722f1451f8405089a03740258df9029d002e002800f0016006432c801704b50066007800b006600ac00481850072000c06c80d50255002e007800b00320de4022401980160064019802b1142239409f812b01b2026200cc01b001e13fc002801f11420064182401f800a003c27f84b70db610545a480450d6e007a005c00b006600ac00d80390da21aec35b825b096e003c20a8001004a01a4026820f02ce04fc095835b0bc60402012c00f082a00cc015802511ca06f4480402594d623344f280c106b5002e00d86d10d6e096c00784ff096e001436d8415004a007c0054025800a1b4435b825b001e13fc25b86db082a0004034801f841e059c3278ef88037003c00086270c6a068400d80691201006e0d086350c1e003c27f8005006600ac1f3801f16c203644798877004a061400d8003119a03dc095402581b216e41f382230cb2106c3588bca803f003c0d080050072002432c801794fa20541298d76801f00cc015800f18de141c010813717160012007c005001e000445e80330056079c46d8011827e02ba007c001117a00cc015800f027e04ac00889830c4e2d2436b86bb00e60e840108c91007227940f98e730f9900462e7800f006600ac03880110042062403980ab0d72053c5e28a3f03b5004612d85b9006600ac007813f0256001436d8001002e0e2c19b8010803700cc01581850061003e46d80050db6000445e80330056096c00784ed00e6008425380d30a92006c4c1862716921adc107830102cd006e00283050fd2129c2dc8a1703c2004e019802b0012061400181170071003e019802b04b600145e986d711ee183c31389830c3200240c28a81030e00e2002c0330056001409b801b130e007c46d81650036001409b898704b6000400785cf006600ac0128bd30da61ae435a806700260082012c01b000a04dc0008165130e096c0078033005601cc0108013064a2e7c1e681390e0d004e45e85cf11ee009c01c80090116004c095401f80e2028c0a680170e260694137401b800a04dc000801b17a61b5c0d0801f00f2241200fc0330056006c36b81a1001e173c0028137000204d436986b90d6a019c01084ff003d006e0078005006600ac00080730042006c0128029026a096c06980951be235da014c8cb120a034c04a87e904a635dc1144025801e185c00d80330056001403980210002009409a825b16c2034c2dc8039001208640174025800a04dc0008028803700cc015800500e6008409b800100360094014c07904b50096002800f000204d412d8b610072002410c80e28037096c019802b000a006c01288cd01463402012c005006600ac039802109da003c4ef801f894e15aa00dc8e9037a2412007c005026e00cc015800104b6003c31386d700e600840f788cb130e01e44828d7714d61ffc0b88038801f001409b898304b626b400d88e500160004034400b806600ac12d8001118e240403a8bd3064a055427680731306008408d8d770816034c3ff892d0e72011c099828f007e069c17983ca800b00cc0158001000a002c010800f154e231c27e801b11ca06cc0b7401b829a0b843828c4f0241003e019802b0016008412d8001119622a44bb84fd0236160c06b8b1d01fe2412005c0330056001412d80010016232c4d688a912ee189c5a484f70dae1adc283820f0236261c03c840b120a055c5358325015a1ffc01c800f0e721ebc43181a700a204cc5e380ed1d8203140ff400b800a096c000801f0016006c36b8c6f0c4e021200dc00500361c2c64c82e08037141c002801f0016096c00085690aae132c170801b169237f4780401b8d6e1b342f280848017240403a8b49038634a43378306800b002c002801b006600ac010801f004a15a46804025804a1bac69a40258e0e0744382401f806600ac12d80010c6a2f4c1928b9f0a0e29140a980ad001e0244133401b806600ac12d85b9003e002c4828635064a013c2c189870c22033c7504005803e002c019802b000a026c4824005896e00cc015800104b600140128bd2800b002c00f8005007212dc2e780011a0214ac00d8db31125006e00486c10dd61bb4380835d06b633cc0e7802d189e0422002c0330056006c0eb81b503162e7c376800519e5006e12d8223005212dc0008cf517a6390400d402984b600cc015863318de2dec01480a7112500a606c807d07f5007e00580330056000446588af04b62f4c00f84b7004b029c67a401f8002007a005c0330056000400588cb04b6009445e803b003f230c00f806c804b096c30985b9000200cc015801f0c1622b40da863318de1b4427685070d76230c25380df0a7a00dc25e40138dce0e84029400b801600e4019802b04b6004c6378507004e) (ReplayFast.packedGroup 4 0x21bc0114007806600ac0018001000a01dc5e980730042129c00381bd1159001e019802b00060014000807717a601cc01084ed0db6003c20a8007007200241148a6b03da231a003c4ed065e02f2001c011006600ac12d800f000a002c2dc8003002a00e40d481850c22140436d83cd078a069c1c5801300aa0874003887311ae160c3b98a6710ca14fc0064013806600ac12d800f000a002c2dc8003002a00e40d48185079a069c0088019119a150c0094019806600ac12d800f000a002c2dc8003002a00e40d48185079a000400883c5033205ec05480890c6a00fa00ac0330056005401080190a56007400280030032150c007800b04b6184436d84151c2e1a1400d801f119a18d4063401f801216e43088d8c8037001400180190a8600cc015825b001e10540008325009a233200cc0050016002432c825b001e000c36d86f710b2206478b8207150a03ac095401584b6001400580030db6003c29d80150072002432c8284802b14ec06c8b0716d5002e005825a80271404205811b00ca1cc40ab400b801601d400280030db6003c019802b0022079c2808415119a102c08d8325018e055c3428630802300cc01580110005002e0078055000a000c20a800100d2189c5a486d70d7633d400580130a8601345c78d8f0071004e0058003001e)) (q (ReplayFast.packedGroup 3 0x22e443786db0dea00cc015825d07821dcc77483a9025604fc0528195091a124418780e48013000c0008007115e001436d800f082a002c461818900e6096c36b8627118e005c2dc80490a5600e406d80088017000c0008007115e22e443780050db6003c20a8033005612dc12d840b0c2a002c463862716921adc35d81b1041e09740b3864f0cc63c5428a800d07c20f8c1f485e9040e027c01c8249046a210c05a89e500fe22b42ff8549049d003612e8615094e13c445c886f00221fa46b4800c8023102c25384f1104205f42ff86011d3e2c8c08f85bf0d16151442c87d301c900363cc8bff06ba00e2005c4f11172) (ReplayFast.packedGroup 0 0x12d800100060014004800f000e22bc30a8e170d0e1a2c20584f50b06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717780 : (runProg 6 (evenMask 217) (s1717780,get4 s1717780 0) p1717780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h27 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h120 h122 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717780 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z854 65),Z1758,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z316 7),Z3904,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),Z2799⟩,⟨⟨Z484,Z3993,Z484,Z484⟩,Z1193,Z2241,Z3192⟩,⟨⟨(R Z704 u94 94),Z4107,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1494 u94 94),(R u63 Z2385 63),Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,Z1839,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z343 7),Z3927,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,(R u120 Z2057 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4018,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u120 Z1224 120),(R u101 Z2307 101),Z3319⟩,⟨⟨(R u71 Z748 71),Z4135,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u63 (R u27 Z1566 27) 63),(R Z2461 u64 64),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z906,(R u37 Z1879 37),(R u37 Z2712 37)⟩,⟨⟨Z436,Z3950,Z436,Z436⟩,Z1109,(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,(R u121 Z1268 121),Z2344,Z3382⟩,⟨Z778,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2503 57),Z3617⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,(R u27 Z935 27),(R u37 Z1907 37),(R Z2777 u56 56)⟩,⟨⟨Z460,Z3971,Z460,Z460⟩,(R u7 Z1148 7),(R u43 Z2185 43),(R u57 Z3112 57)⟩,⟨⟨(R Z647 u69 69),Z4077,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1339 u94 94) u122 122),Z2368,Z3446⟩,⟨Z803,Z1712,Z2583,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,Z1765,Z2644⟩,⟨⟨(R u71 Z321 71),Z3910,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),(R u63 Z2821 63)⟩,⟨⟨Z488,Z4001,Z488,Z488⟩,(R Z1205 u56 56),(R u124 Z2265 124),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z713 7),Z4114,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1498 u94 94),(R u63 (R u43 Z2394 43) 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,Z887,Z1849,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z365 71),Z3935,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,(R u120 Z1228 120),Z2325,Z3324⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,(R u63 (R u27 Z1572 27) 63),Z2476,Z3575⟩⟩,⟨⟨⟨Z155,Z3841,Z155,Z155⟩,Z910,(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z446,Z3955,Z446,Z446⟩,(R Z1123 u94 94),Z2152,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z596 u92 92),Z4059,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1280 121),Z2348,Z3388⟩,⟨Z785,(R (R Z1656 u94 94) u128 128),(R u121 Z2525 121),Z3632⟩⟩,⟨⟨⟨Z190,Z3884,Z190,Z190⟩,(R Z964 u91 91),(R u101 Z1932 101),Z2784⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R u71 Z1163 71),(R (R u43 Z2194 43) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2372,Z3458⟩,⟨Z809,Z1727,(R Z2591 u122 122),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z871,Z1814,Z2650⟩,⟨⟨(R u71 Z330 71),Z3915,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),Z2029,(R u120 Z2836 120)⟩,⟨⟨Z492,Z4005,Z492,Z492⟩,Z1213,(R u124 Z2269 124),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,Z2435,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,Z895,Z1863,Z2689⟩,⟨⟨(R u71 Z369 71),Z3941,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨(R Z567 u28 28),Z4027,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1242 57),Z2333,Z3333⟩,⟨Z770,(R (R Z1605 u91 91) u127 127),(R Z2485 u128 128),Z3589⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z915,(R u101 Z1895 101),Z2758⟩,⟨⟨Z452,Z3962,Z452,Z452⟩,(R Z1128 u94 94),Z2161,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z602,Z4066,Z602,Z602⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2356,Z3432⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2548,Z3653⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,Z973,(R u101 Z1937 101),(R u120 Z2791 120)⟩,⟨⟨Z476,Z3984,Z476,Z476⟩,(R u71 Z1171 71),(R u43 Z2225 43),(R u121 Z3149 121)⟩,⟨⟨Z679,Z4092,Z679,Z679⟩,(R (R u27 Z1367 27) u59 59),Z2376,Z3483⟩,⟨(R u1 Z823 1),Z1732,Z2601,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,Z1822,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z339 7),Z3921,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1041,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨⟨(R u43 Z500 43),Z4010,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1220,(R u37 Z2287 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u63 Z1562 63),Z2457,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z902,Z1868,(R u124 Z2693 124)⟩,⟨⟨(R u1 Z398 1),Z3946,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1102 u30 30),Z2126,(R u121 Z2937 121)⟩,⟨⟨(R Z572 u28 28),Z4050,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 (R u27 Z1250 27) 57),Z2340,Z3339⟩,⟨Z774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,Z921,(R u101 Z1901 101),Z2771⟩,⟨⟨Z456,Z3967,Z456,Z456⟩,(R u7 Z1139 7),(R Z2168 u122 122),Z3105⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,Z1322,Z2362,Z3437⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),Z3661⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3900,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z992 u28 28),(R u101 Z1941 101),(R u120 Z2795 120)⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,Z1182,(R u43 Z2232 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z699 u94 94),Z4100,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1472 u30 30),Z2380,Z3506⟩,⟨(R u65 Z843 65),Z1753,Z2613,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),Z1760,Z2641⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3907,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z997,(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨Z485,Z3994,Z485,Z485⟩,Z1194,(R u124 Z2261 124),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z705,Z4108,Z705,Z705⟩,(R Z1495 u94 94),(R u63 (R u43 Z2388 43) 63),Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,Z1842,(R u124 Z2681 124)⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,Z2059,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4019,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1225,(R u101 Z2310 101),Z3321⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u63 Z1568 63),Z2465,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,(R u37 Z1880 37),(R u37 Z2716 37)⟩,⟨⟨Z440,Z3951,Z440,Z440⟩,Z1114,(R Z2143 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z593 u92 92),Z4055,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1270 121),Z2345,Z3384⟩,⟨Z779,(R (R Z1653 u92 92) u94 94),(R u121 Z2516 121),Z3618⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,Z940,(R u37 Z1910 37),(R u120 Z2780 120)⟩,⟨⟨Z461,Z3973,Z461,Z461⟩,(R u7 Z1149 7),(R u43 Z2188 43),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z651 u69 69),Z4079,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2369,Z3449⟩,⟨Z804,Z1723,Z2586,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,(R u43 Z1773 43),Z2645⟩,⟨⟨(R u71 Z322 71),Z3912,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1018 u92 92),Z2011,(R u63 Z2824 63)⟩,⟨⟨Z489,Z4002,Z489,Z489⟩,Z1209,(R u124 Z2266 124),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4115,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,(R u43 Z2395 43),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,Z1855,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z366 71),Z3936,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z551,Z4023,Z551,Z551⟩,Z1229,Z2329,Z3325⟩,⟨⟨Z764,Z4153,Z764,Z764⟩,Z1581,Z2479,Z3577⟩⟩,⟨⟨⟨Z156,Z3854,Z156,Z156⟩,Z912,(R u101 Z1890 101),(R u101 Z2740 101)⟩,⟨⟨Z447,Z3958,Z447,Z447⟩,(R Z1124 u94 94),Z2154,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z597 u92 92),Z4060,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1288,Z2349,Z3390⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),(R u121 Z2529 121),Z3644⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,(R Z969 u91 91),(R u101 Z1933 101),Z2786⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,(R u71 Z1165 71),(R (R u43 Z2195 43) u59 59),(R u121 Z3136 121)⟩,⟨⟨Z665,Z4089,Z665,Z665⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2373,Z3469⟩,⟨Z811,Z1728,(R Z2592 u122 122),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,(R Z1817 u107 107),Z2651⟩,⟨⟨(R u71 Z331 71),Z3916,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R Z2034 u56 56),(R u120 Z2839 120)⟩,⟨⟨Z493,Z4006,Z493,Z493⟩,(R u120 Z1215 120),(R Z2271 u107 107),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4121,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u63 Z1557 63),Z2437,Z3531⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z897,Z1865,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u71 Z370 71),Z3942,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1077,(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z569 u28 28),Z4028,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1244 57),Z2335,Z3335⟩,⟨Z771,Z1606,(R Z2486 u128 128),Z3591⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,Z916,(R u101 Z1896 101),Z2760⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,(R u7 Z1132 7),(R Z2164 u122 122),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,(R (R Z1312 u28 28) u58 58),Z2358,Z3433⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2553,Z3654⟩⟩,⟨⟨⟨Z290,Z3897,Z290,Z290⟩,Z976,(R u101 Z1938 101),(R u120 Z2792 120)⟩,⟨⟨Z477,Z3985,Z477,Z477⟩,(R u71 Z1172 71),(R u43 Z2227 43),(R u121 Z3150 121)⟩,⟨⟨Z680,Z4093,Z680,Z680⟩,Z1447,Z2377,Z3488⟩,⟨(R u1 Z827 1),Z1735,Z2604,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z878,Z1824,(R u124 Z2675 124)⟩,⟨⟨(R u7 Z340 7),Z3922,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u120 Z2053 120),(R u120 Z2904 120)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4011,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u120 Z1221 120),(R u37 Z2291 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u71 Z740 71),Z4129,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u63 Z1563 63),(R Z2458 u64 64),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z903,Z1869,Z2700⟩,⟨⟨(R u65 Z418 65),Z3947,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1103,(R Z2138 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z583,Z4051,Z583,Z583⟩,(R u57 (R u27 Z1251 27) 57),Z2341,Z3341⟩,⟨Z775,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2493 57),Z3614⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,(R u27 Z922 27),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨Z457,Z3968,Z457,Z457⟩,(R u7 Z1141 7),(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2365,Z3439⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R Z2566 u58 58),Z3663⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3901,(R u7 Z304 7),(R u7 Z304 7)⟩,Z993,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨Z481,Z3989,Z481,Z481⟩,Z1183,Z2234,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4103,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1473,Z2381,Z3508⟩,⟨(R u65 Z845 65),Z1754,(R Z2615 u59 59),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,Z1761,Z2642⟩,⟨⟨(R u71 Z319 71),Z3908,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1008,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,Z1196,Z2262,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4109,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1496 u94 94),(R u43 Z2389 43),Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1843,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z362 71),Z3929,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1056,Z2064,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,(R u120 Z1226 120),(R u101 Z2311 101),Z3322⟩,⟨⟨(R u71 Z751 71),Z4147,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u63 Z1569 63),Z2472,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z908,(R u37 Z1885 37),(R u101 Z2729 101)⟩,⟨⟨Z443,Z3953,Z443,Z443⟩,Z1115,Z2145,(R u121 Z2943 121)⟩,⟨⟨Z594,Z4056,Z594,Z594⟩,(R u121 Z1271 121),Z2346,Z3385⟩,⟨Z780,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2519 121),Z3619⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,Z947,(R u37 Z1912 37),(R u120 Z2781 120)⟩,⟨⟨Z462,Z3974,Z462,Z462⟩,(R u71 Z1158 71),(R (R u43 Z2191 43) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z652,Z4080,Z652,Z652⟩,(R u27 Z1353 27),Z2370,Z3452⟩,⟨Z805,Z1724,(R Z2588 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,Z1788,Z2646⟩,⟨⟨(R u71 Z327 71),Z3913,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u92 92),Z2022,(R Z2829 u56 56)⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,Z1210,Z2267,(R u63 Z3225 63)⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1554 27),(R u63 (R u43 Z2401 43) 63),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,Z1856,(R u124 Z2687 124)⟩,⟨⟨(R u71 Z367 71),Z3939,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1073 u69 69),(R u57 (R u43 Z2076 43) 57),(R u57 Z2926 57)⟩,⟨⟨Z553,Z4024,Z553,Z553⟩,Z1235,Z2330,Z3327⟩,⟨⟨Z765,Z4156,Z765,Z765⟩,Z1582,(R Z2482 u128 128),Z3578⟩⟩,⟨⟨⟨Z157,Z3861,Z157,Z157⟩,Z913,(R u101 Z1891 101),Z2748⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,(R Z1126 u94 94),Z2156,(R u124 Z3086 124)⟩,⟨⟨(R Z598 u92 92),Z4063,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1309 u28 28) u30 30),Z2351,Z3412⟩,⟨Z790,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,Z970,(R u101 Z1934 101),Z2788⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,(R u71 Z1167 71),Z2223,(R u121 Z3137 121)⟩,⟨⟨(R Z675 u30 30),Z4090,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2374,Z3477⟩,⟨(R u1 Z814 1),Z1729,(R Z2593 u122 122),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,Z1818,Z2657⟩,⟨⟨(R u71 Z332 71),Z3919,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,(R Z2035 u56 56),(R Z2858 u127 127)⟩,⟨⟨(R u27 Z496 27),Z4007,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u120 Z1217 120),Z2276,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4122,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u27 Z1559 27),Z2439,Z3534⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,Z899,Z1866,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z387,Z3944,Z387,Z387⟩,Z1083,(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨(R Z570 u28 28),Z4029,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1245 57),Z2336,Z3337⟩,⟨Z772,Z1614,(R Z2487 u128 128),Z3593⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,Z917,(R u101 Z1898 101),Z2762⟩,⟨⟨Z454,Z3965,Z454,Z454⟩,(R u7 Z1135 7),(R Z2166 u122 122),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,(R (R Z1313 u30 30) u58 58),Z2359,Z3434⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3656⟩⟩,⟨⟨⟨Z293,Z3898,Z293,Z293⟩,Z977,(R u101 Z1939 101),(R u120 Z2793 120)⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,(R u71 Z1174 71),(R u43 Z2228 43),Z3158⟩,⟨⟨Z685,Z4094,Z685,Z685⟩,(R Z1469 u30 30),Z2378,Z3501⟩,⟨Z833,Z1750,Z2606,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,Z879,Z1825,Z2676⟩,⟨⟨(R u7 Z341 7),Z3925,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1047 u5 5),(R u120 Z2054 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4012,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1222,Z2299,Z3317⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1564 27),(R Z2459 u64 64),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z904,Z1870,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z421 65),Z3948,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1106,(R Z2140 u58 58),(R u121 Z2939 121)⟩,⟨⟨Z585,Z4052,Z585,Z585⟩,(R u57 Z1253 57),Z2342,Z3351⟩,⟨Z776,(R (R Z1630 u30 30) u64 64),(R u57 Z2497 57),Z3615⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,(R u27 Z926 27),Z1905,Z2773⟩,⟨⟨Z458,Z3969,Z458,Z458⟩,(R u7 Z1145 7),(R u43 Z2174 43),(R u57 Z3110 57)⟩,⟨⟨Z635,Z4073,Z635,Z635⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2366,Z3443⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3665⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3902,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),Z2797⟩,⟨⟨Z482,Z3990,Z482,Z482⟩,Z1184,Z2236,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z702 u94 94),Z4104,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1487,Z2382,Z3509⟩,⟨(R u65 Z847 65),Z1755,(R Z2616 u59 59),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,Z1763,Z2643⟩,⟨⟨(R u71 Z320 71),Z3909,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1015,(R u101 (R u71 Z1999 71) 101),(R u63 Z2817 63)⟩,⟨⟨Z487,Z3999,Z487,Z487⟩,Z1199,(R u124 Z2263 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1497 u94 94),(R u63 Z2392 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,Z1844,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u71 Z364 71),Z3930,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1058,(R u57 (R u43 Z2067 43) 57),(R u57 Z2923 57)⟩,⟨⟨Z547,Z4021,Z547,Z547⟩,(R u120 Z1227 120),(R u101 Z2316 101),Z3323⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,(R u63 (R u27 Z1571 27) 63),Z2474,Z3574⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,Z909,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨Z444,Z3954,Z444,Z444⟩,Z1121,Z2148,(R u121 Z2944 121)⟩,⟨⟨(R Z595 u92 92),Z4058,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1279 121),Z2347,Z3386⟩,⟨Z782,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2523 121),Z3620⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,Z950,(R u37 Z1913 37),(R u120 Z2783 120)⟩,⟨⟨Z467,Z3975,Z467,Z467⟩,(R u71 Z1161 71),(R (R u43 Z2193 43) u59 59),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z653,Z4085,Z653,Z653⟩,(R u27 Z1358 27),Z2371,Z3456⟩,⟨Z806,Z1726,(R Z2589 u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,(R Z1813 u107 107),Z2647⟩,⟨⟨(R u71 Z328 71),Z3914,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u92 92),Z2026,(R u120 Z2833 120)⟩,⟨⟨Z491,Z4004,Z491,Z491⟩,(R u120 Z1212 120),(R u124 Z2268 124),(R u63 Z3226 63)⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,(R (R Z2434 u107 107) u127 127),Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1862,(R u124 Z2688 124)⟩,⟨⟨(R u71 Z368 71),Z3940,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),(R u57 (R u43 Z2080 43) 57),(R u57 Z2927 57)⟩,⟨⟨Z557,Z4025,Z557,Z557⟩,(R u57 (R u27 Z1239 27) 57),Z2332,Z3328⟩,⟨⟨Z768,Z4160,Z768,Z768⟩,(R (R Z1604 u91 91) u127 127),(R Z2484 u128 128),Z3579⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z914,(R u101 Z1892 101),Z2753⟩,⟨⟨Z451,Z3961,Z451,Z451⟩,(R Z1127 u94 94),Z2158,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2353,Z3417⟩,⟨Z791,Z1659,Z2541,Z3652⟩⟩,⟨⟨⟨Z264,Z3895,Z264,Z264⟩,Z971,(R u101 Z1936 101),(R u120 Z2790 120)⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,(R u71 Z1169 71),(R u43 Z2224 43),(R u121 Z3138 121)⟩,⟨⟨(R Z678 u30 30),Z4091,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2375,Z3479⟩,⟨(R u1 Z817 1),Z1730,Z2594,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,Z876,Z1819,Z2663⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3920,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨⟨(R u27 Z499 27),Z4008,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1219,(R u37 Z2278 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4123,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u63 (R u27 Z1560 27) 63),(R Z2456 u64 64),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z901,Z1867,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z389 1),Z3945,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1098 u30 30),Z2117,(R u121 Z2936 121)⟩,⟨⟨(R Z571 u28 28),Z4032,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 (R u27 Z1248 27) 57),Z2339,Z3338⟩,⟨Z773,(R (R Z1627 u28 28) u30 30),Z2488,Z3596⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,(R u27 Z919 27),(R u101 Z1899 101),Z2770⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4069,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2361,Z3436⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3658⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3899,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z991 u28 28),(R u101 Z1940 101),(R u120 Z2794 120)⟩,⟨⟨Z479,Z3987,Z479,Z479⟩,(R u71 Z1175 71),(R u43 Z2230 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z691,Z4099,Z691,Z691⟩,(R Z1470 u30 30),Z2379,Z3505⟩,⟨(R u65 Z840 65),Z1752,Z2607,Z3718⟩⟩⟩,⟨⟨⟨⟨Z61,Z3783,Z61,Z61⟩,Z880,Z1831,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u7 Z342 7),Z3926,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,(R u120 Z2056 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4015,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u120 Z1223 120),(R u101 Z2304 101),Z3318⟩,⟨⟨(R u71 Z746 71),Z4134,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u27 Z1565 27),(R Z2460 u64 64),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z905,(R u37 Z1873 37),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z430 65),Z3949,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1108,(R Z2141 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z587,Z4053,Z587,Z587⟩,(R u57 Z1254 57),Z2343,Z3352⟩,⟨Z777,(R (R Z1631 u28 28) u64 64),(R u57 Z2499 57),Z3616⟩⟩,⟨⟨⟨Z182,Z3879,Z182,Z182⟩,(R u27 Z932 27),(R u37 Z1906 37),(R Z2776 u56 56)⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,(R u7 Z1146 7),(R u43 Z2183 43),(R u57 Z3111 57)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,(R (R Z1338 u92 92) u122 122),Z2367,Z3445⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2579,Z3666⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3903,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),Z2798⟩,⟨⟨Z483,Z3992,Z483,Z483⟩,Z1187,Z2238,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z703 u94 94),Z4105,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1489,(R u43 Z2383 43),Z3510⟩,⟨(R u65 Z849 65),Z1756,(R Z2618 u59 59),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717780 ok1717780)
