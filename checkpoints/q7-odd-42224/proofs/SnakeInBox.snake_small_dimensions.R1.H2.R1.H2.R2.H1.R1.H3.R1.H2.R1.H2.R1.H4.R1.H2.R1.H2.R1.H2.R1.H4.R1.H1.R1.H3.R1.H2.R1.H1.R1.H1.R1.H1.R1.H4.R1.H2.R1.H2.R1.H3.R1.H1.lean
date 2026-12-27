import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 4362559541) (lf 69826371108926) (lf 17314234372)) (node (lf 17044108140563) (lf 40136872591368) (lf 3195211) (lf 17044108140563)) (node (lf 35736342732817) (lf 122060220711062) (lf 2031736) (lf 35736342732817)) (node (lf 62125695688745) (lf 557092) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 92919001391241) (lf 4362592287) (lf 139654084690112) (lf 92919001391241)) (node (lf 17593863946248) (lf 14027432133) (lf 3318163) (lf 17593863946248)) (node (lf 106113677861009) (lf 136904298930329) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030849709) (lf 62129722712109) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 5435957257) (lf 140200551866543) (lf 3162383) (lf 5435957257)) (node (lf 1286173) (lf 123709085524113) (lf 123155772080156) (lf 1286173)) (node (lf 26940786663461) (lf 51132995575837) (lf 26940786663461) (lf 26940786663461)) (node (lf 3557187621) (lf 69826572574767) (lf 3557187621) (lf 3557187621))) (node (node (lf 15944596496389) (lf 5704818693) (lf 3178801) (lf 15944596496389)) (node (lf 6375596055) (lf 120960776315076) (lf 123157382692916) (lf 6375596055)) (node (lf 11812577420) (lf 1144037465621479582) (lf 11812577420) (lf 11812577420)) (node (lf 136902151184565) (lf 679987) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 2483200005) (lf 3959857181) (lf 17114800353) (lf 2483200005)) (node (lf 5838675991) (lf 8560262142083443769480) (lf 3342667) (lf 5838675991)) (node (lf 53330676293657) (lf 119311441764505) (lf 53330676293657) (lf 53330676293657)) (node (lf 62125695672361) (lf 901190) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 112711552966797) (lf 4228341791) (lf 3195139) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 8707854109071898083468) (lf 3252619) (lf 7969714099905612644488)) (node (lf 24741763391493) (lf 6376104027) (lf 24741763391493) (lf 24741763391493)) (node (lf 97318390276241) (lf 62129722466349) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 11879456909) (lf 1144019871287591070) (lf 3293455) (lf 11879456909)) (node (lf 88521223397525) (lf 5704933395) (lf 105564391079976) (lf 88521223397525)) (node (lf 22542538801160) (lf 123709890928797) (lf 22542538801160) (lf 22542538801160)) (node (lf 1507509) (lf 8523735087) (lf 1507509) (lf 1507509))) (node (node (lf 46730922074117) (lf 14228717765) (lf 3178813) (lf 46730922074117)) (node (lf 14966595743) (lf 120960574849172) (lf 1523770) (lf 14966595743)) (node (lf 1433647) (lf 53332622934096) (lf 1433647) (lf 1433647)) (node (lf 106115288604825) (lf 136904768684216) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 22541666164741) (lf 3557138461) (lf 17114603713) (lf 22541666164741)) (node (lf 14362591383) (lf 1786060) (lf 3342673) (lf 14362591383)) (node (lf 106113677910173) (lf 136903762043033) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737416572945) (lf 136904835670185) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 148437157003280) (lf 8523341871) (lf 3260675) (lf 148437157003280)) (node (lf 1269787) (lf 62128917192777) (lf 92369177608216) (lf 1269787)) (node (lf 2751766533) (lf 122060556427418) (lf 2751766533) (lf 2751766533)) (node (lf 106114751733905) (lf 16108069068) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1812127763) (lf 12953575609) (lf 3227927) (lf 1812127763)) (node (lf 990879889489084556) (lf 51132995625029) (lf 105564659515436) (lf 990879889489084556)) (node (lf 127555161366664) (lf 69825498701911) (lf 127555161366664) (lf 127555161366664)) (node (lf 4228276247) (lf 62129856716849) (lf 4228276247) (lf 4228276247))) (node (node (lf 83417800140907063963435012) (lf 179226167279687) (lf 3277119) (lf 83417800140907063963435012)) (node (lf 1318945) (lf 51682885648454) (lf 131954281152576) (lf 1318945)) (node (lf 4228243495) (lf 53332488618016) (lf 4228243495) (lf 4228243495)) (node (lf 1116998273120665752) (lf 8255266875) (lf 1116998273120665752) (lf 1116998273120665752)))) (node (node (node (lf 40134926016521) (lf 4362592315) (lf 16175079617) (lf 40134926016521)) (node (lf 18143619768329) (lf 7315529805) (lf 3277149) (lf 18143619768329)) (node (lf 123705863938201) (lf 136903762026697) (lf 123705863938201) (lf 123705863938201)) (node (lf 91880723694654925561987088) (lf 7449960491) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 11678236816) (lf 106115691405471) (lf 3178761) (lf 11678236816)) (node (lf 102815008792731) (lf 12396716465226405969936) (lf 105563317338136) (lf 102815008792731)) (node (lf 3154452519) (lf 51133398294557) (lf 3154452519) (lf 3154452519)) (node (lf 483379) (lf 69826572574827) (lf 483379) (lf 483379))) (node (node (lf 29138736029715) (lf 5167980613) (lf 3326235) (lf 29138736029715)) (node (lf 6375612447) (lf 50583239802948) (lf 1409068) (lf 6375612447)) (node (lf 1342130966160048171) (lf 12913153249393756520478) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 3355754518) (lf 62129789599792) (lf 3355754518) (lf 3355754518))) (node (node (lf 117110136348821) (lf 44535120453701) (lf 3211591) (lf 117110136348821)) (node (lf 53330676293663) (lf 122060287959238) (lf 1736788) (lf 53330676293663)) (node (lf 1450033) (lf 7315431461) (lf 1450033) (lf 1450033)) (node (lf 1556667) (lf 69826438225983) (lf 1556667) (lf 1556667))))) (node (node (node (node (lf 1409359877) (lf 4362559533) (lf 17114587327) (lf 1409359877)) (node (lf 1677910035) (lf 43985364631560) (lf 3244363) (lf 1677910035)) (node (lf 53330676293661) (lf 123709622509781) (lf 2080894) (lf 53330676293661)) (node (lf 62126769446959) (lf 7248314404) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 110512261243017) (lf 8523358271) (lf 136355549806784) (lf 110512261243017)) (node (lf 17593863929864) (lf 14832738501) (lf 3342687) (lf 17593863929864)) (node (lf 123708011454617) (lf 136903761928345) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751783081) (lf 7315742765) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3288604689) (lf 140200551866527) (lf 3211535) (lf 3288604689)) (node (lf 2214830101) (lf 1080987069898653840) (lf 136349911810076) (lf 2214830101)) (node (lf 22542605918217) (lf 12839366271999406604316) (lf 22542605918217) (lf 22542605918217)) (node (lf 3557072917) (lf 8523735147) (lf 3557072917) (lf 3557072917))) (node (node (lf 29139004497941) (lf 11953868503918762827780) (lf 3211569) (lf 29139004497941)) (node (lf 6375858207) (lf 990910679573102740) (lf 136351522422836) (lf 6375858207)) (node (lf 15839133869) (lf 1144036915530088606) (lf 15839133869) (lf 15839133869)) (node (lf 101716973658265) (lf 8187953202) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 4630683653) (lf 4362510381) (lf 17114800321) (lf 4630683653)) (node (lf 10256777031044749778962) (lf 8560262142083443753096) (lf 3178833) (lf 10256777031044749778962)) (node (lf 53330676293649) (lf 123709622509769) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416605713) (lf 901158) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 112160656195725) (lf 8523341883) (lf 3219847) (lf 112160656195725)) (node (lf 7969822190145161576596) (lf 1712209) (lf 3187075) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 4501428942933745877018) (lf 3020234789) (lf 3020234789)) (node (lf 132503030833321) (lf 7315497005) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 14026940557) (lf 1581121) (lf 3326223) (lf 14026940557)) (node (lf 86322065875085) (lf 5839151123) (lf 136350717116456) (lf 86322065875085)) (node (lf 26391030841352) (lf 123709890863261) (lf 26391030841352) (lf 26391030841352)) (node (lf 12349513876) (lf 1974385) (lf 12349513876) (lf 12349513876))) (node (node (lf 46732801155093) (lf 14228750533) (lf 3244349) (lf 46732801155093)) (node (lf 12819095707) (lf 1761367) (lf 109964048269376) (lf 12819095707)) (node (lf 3288719399) (lf 436900847076114464) (lf 3288719399) (lf 3288719399)) (node (lf 136902151184553) (lf 8523833451) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 40133852209157) (lf 1423169371576303644) (lf 16712081633) (lf 40133852209157)) (node (lf 1253401) (lf 1679437) (lf 3277139) (lf 1253401)) (node (lf 123705863954589) (lf 123709622493385) (lf 123705863954589) (lf 123705863954589)) (node (lf 62126769446953) (lf 136355549880520) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1302673) (lf 8523341855) (lf 3285391) (lf 1302673)) (node (lf 50031738724379) (lf 53331750363153) (lf 94568200896536) (lf 50031738724379)) (node (lf 3557138469) (lf 1810525) (lf 3557138469) (lf 3557138469)) (node (lf 132504104607913) (lf 16108069036) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 3025491222364862709779) (lf 12953575585) (lf 3277079) (lf 3025491222364862709779)) (node (lf 990879889489035404) (lf 51132995624981) (lf 123156845821996) (lf 990879889489035404)) (node (lf 1044936280432255112) (lf 53332690001951) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 4228177943) (lf 62129722499121) (lf 4228177943) (lf 4228177943))) (node (node (lf 99516339658901) (lf 1638599) (lf 3350935) (lf 99516339658901)) (node (lf 18144022470681) (lf 51682885648406) (lf 136352327729216) (lf 18144022470681)) (node (lf 7449468967) (lf 15101321377) (lf 7449468967) (lf 7449468967)) (node (lf 1531963) (lf 8255135803) (lf 1531963) (lf 1531963)))) (node (node (node (lf 40134926082057) (lf 35738356244527) (lf 139654621692128) (lf 40134926082057)) (node (lf 18143619751945) (lf 6241755205) (lf 3211615) (lf 18143619751945)) (node (lf 106113677893777) (lf 119311307448473) (lf 106113677893777) (lf 106113677893777)) (node (lf 91882494582086001678942224) (lf 549499634927362090) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 1187857) (lf 140200686117051) (lf 3211529) (lf 1187857)) (node (lf 120409073885339) (lf 12396716473473078755344) (lf 116558433779736) (lf 120409073885339)) (node (lf 335911) (lf 53332555767885) (lf 335911) (lf 335911)) (node (lf 417811) (lf 62129856929839) (lf 417811) (lf 417811))) (node (node (lf 46730922074131) (lf 5704851525) (lf 3178785) (lf 46730922074131)) (node (lf 2080595991) (lf 50583239802900) (lf 102266661453876) (lf 2080595991)) (node (lf 1417261) (lf 12913288357382577635358) (lf 1417261) (lf 1417261)) (node (lf 4161060886) (lf 62129655382064) (lf 4161060886) (lf 4161060886))) (node (node (lf 98966516727957) (lf 40136939708425) (lf 3227975) (lf 98966516727957)) (node (lf 18143888220177) (lf 999917878962077846) (lf 1753174) (lf 18143888220177)) (node (lf 26941189365801) (lf 884804) (lf 26941189365801) (lf 26941189365801)) (node (lf 12752216218) (lf 69827176546398) (lf 12752216218) (lf 12752216218))))) (node (node (node (node (lf 2483101701) (lf 4362559517) (lf 140203706269886) (lf 2483101701)) (node (lf 47830433718291) (lf 43985364615176) (lf 3260747) (lf 47830433718291)) (node (lf 35736342700049) (lf 119311441764553) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416605737) (lf 7248314404) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 95118293082253) (lf 69823350956079) (lf 3162371) (lf 95118293082253)) (node (lf 88520954929301) (lf 13758931085) (lf 3309933) (lf 88520954929301)) (node (lf 8264866511433774596240) (lf 9150562459341049888920) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 132504104607919) (lf 7584194637) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 5436088337) (lf 1144019871287689390) (lf 3244303) (lf 5436088337)) (node (lf 6241394717) (lf 5839167571) (lf 1277980) (lf 6241394717)) (node (lf 26940786647049) (lf 123709890977949) (lf 26940786647049) (lf 26940786647049)) (node (lf 29140413874196) (lf 7449960495) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 46731190542357) (lf 117111747322053) (lf 3309873) (lf 46731190542357)) (node (lf 3468267126628559306774) (lf 120960776315028) (lf 1474612) (lf 3468267126628559306774)) (node (lf 15839109260) (lf 1843297) (lf 15839109260) (lf 15839109260)) (node (lf 136901614280873) (lf 2039929) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 4630814725) (lf 4362510365) (lf 17114734817) (lf 4630814725)) (node (lf 118208171548823) (lf 181426532859980) (lf 3211601) (lf 118208171548823)) (node (lf 87045020344130017658339344) (lf 123709622509721) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 62126769446957) (lf 573478) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 253969) (lf 69823216705583) (lf 3227907) (lf 253969)) (node (lf 7969822190145161576584) (lf 62128917192781) (lf 3219847) (lf 7969822190145161576584)) (node (lf 29139809902597) (lf 14967087323) (lf 29139809902597) (lf 29139809902597)) (node (lf 132504104607917) (lf 13429734148749316948012) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7674638256168252833928) (lf 4362477601) (lf 3195157) (lf 7674638256168252833928)) (node (lf 88521223348365) (lf 12470404365078758055954) (lf 1376296) (lf 88521223348365)) (node (lf 26391030824968) (lf 1826911) (lf 26391030824968) (lf 26391030824968)) (node (lf 12349513876) (lf 62129856946257) (lf 12349513876) (lf 12349513876))) (node (node (lf 46732801187861) (lf 1630279) (lf 3326269) (lf 46732801187861)) (node (lf 14966579355) (lf 47834326425623) (lf 117660629778496) (lf 14966579355)) (node (lf 4228259887) (lf 53332622934048) (lf 4228259887) (lf 4228259887)) (node (lf 136902151184537) (lf 8523833435) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 22541666230281) (lf 1423172670111186972) (lf 16712081601) (lf 22541666230281)) (node (lf 18143619768341) (lf 5436448837) (lf 3342675) (lf 18143619768341)) (node (lf 106113677910169) (lf 136904298930389) (lf 106113677910169) (lf 106113677910169)) (node (lf 62125695639569) (lf 7449976939) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1433745) (lf 96114251527134608856825886) (lf 3326211) (lf 1433745)) (node (lf 10404368998033204142098) (lf 62128917192721) (lf 98966247473176) (lf 10404368998033204142098)) (node (lf 3020201989) (lf 53332555817045) (lf 3020201989) (lf 3020201989)) (node (lf 434227) (lf 1957999) (lf 434227) (lf 434227))) (node (node (lf 1220629) (lf 869299194036617376) (lf 3326231) (lf 1220629)) (node (lf 2214846491) (lf 46734814781461) (lf 131952938975276) (lf 2214846491)) (node (lf 1044936280432255112) (lf 69825498701855) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 4161159206) (lf 62129789829200) (lf 4161159206) (lf 4161159206))) (node (node (lf 117108525703317) (lf 1753287) (lf 3178821) (lf 117108525703317)) (node (lf 35736342749209) (lf 47834259308566) (lf 1572928) (lf 35736342749209)) (node (lf 7449600047) (lf 15101272225) (lf 7449600047) (lf 7449600047)) (node (lf 8254873627) (lf 2089087) (lf 8254873627) (lf 8254873627)))) (node (node (node (lf 9740205143287027277828) (lf 35738356244511) (lf 139654621692096) (lf 9740205143287027277828)) (node (lf 17593863946260) (lf 7315497029) (lf 3244383) (lf 17593863946260)) (node (lf 123705863938193) (lf 136903762026649) (lf 123705863938193) (lf 123705863938193)) (node (lf 91882494649641645491191824) (lf 1941613) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 2214731785) (lf 140200686117039) (lf 3227913) (lf 2214731785)) (node (lf 119857371906203) (lf 123709085556881) (lf 1245208) (lf 119857371906203)) (node (lf 385063) (lf 53332555767837) (lf 385063) (lf 385063)) (node (lf 3959840787) (lf 8523751535) (lf 3959840787) (lf 3959840787))) (node (node (lf 46731190509587) (lf 4899512325) (lf 3244331) (lf 46731190509587)) (node (lf 6375596059) (lf 46734747664404) (lf 105565196386356) (lf 6375596059)) (node (lf 3288703013) (lf 140202833862871) (lf 3288703013) (lf 3288703013)) (node (lf 106115288703145) (lf 1007699) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 116558702772373) (lf 44535120437257) (lf 3342663) (lf 116558702772373)) (node (lf 35736342732825) (lf 122060287959190) (lf 1835104) (lf 35736342732825)) (node (lf 35737416622125) (lf 884772) (lf 35737416622125) (lf 35737416622125)) (node (lf 12752216218) (lf 69827176546366) (lf 12752216218) (lf 12752216218))))) (node (node (node (node (lf 4630585349) (lf 3959857197) (lf 17114800369) (lf 4630585349)) (node (lf 2080579607) (lf 8560262138234951729288) (lf 3293515) (lf 2080579607)) (node (lf 53328528744465) (lf 136903762043093) (lf 53328528744465) (lf 53328528744465)) (node (lf 26941055115281) (lf 7449665575) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 112710479126669) (lf 4228341807) (lf 3187075) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 3285391) (lf 6789122479188201341064)) (node (lf 8265006124671624741008) (lf 1794139) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106114751766697) (lf 7584194605) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 5436219409) (lf 1144019871287689374) (lf 3260687) (lf 5436219409)) (node (lf 6241361941) (lf 6107603027) (lf 98967321215016) (lf 6241361941)) (node (lf 26391030841380) (lf 121510733455517) (lf 26391030841380) (lf 26391030841380)) (node (lf 12349513876) (lf 69826438324271) (lf 12349513876) (lf 12349513876))) (node (node (lf 29138736029701) (lf 13691846853) (lf 3326257) (lf 29138736029701)) (node (lf 10805829783) (lf 118761551593620) (lf 123157785346106) (lf 10805829783)) (node (lf 129754184654988) (lf 53332555735073) (lf 129754184654988) (lf 129754184654988)) (node (lf 136901614280857) (lf 16711884985) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 1122313) (lf 4362444829) (lf 17114734785) (lf 1122313)) (node (lf 10604445847) (lf 1794253) (lf 3244369) (lf 10604445847)) (node (lf 87046201075363972919820304) (lf 136903762043081) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 62125695672337) (lf 132506789159081) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 385055) (lf 69823216705567) (lf 3252619) (lf 385055)) (node (lf 7969822190145161560200) (lf 62127843418129) (lf 85772107743256) (lf 7969822190145161560200)) (node (lf 3557105701) (lf 14832853147) (lf 3557105701) (lf 3557105701)) (node (lf 132503030833297) (lf 132507057627309) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1543675923) (lf 35738289045536) (lf 3211543) (lf 1543675923)) (node (lf 990879889489084564) (lf 1744981) (lf 98967589650476) (lf 990879889489084564)) (node (lf 101166882300040) (lf 69825498701915) (lf 101166882300040) (lf 101166882300040)) (node (lf 1482900) (lf 62129856946225) (lf 1482900) (lf 1482900))) (node (node (lf 46732801122309) (lf 5839069255) (lf 3211583) (lf 46732801122309)) (node (lf 14966579351) (lf 52232641372183) (lf 123158187999296) (lf 14966579351)) (node (lf 7449485359) (lf 53332622835744) (lf 7449485359) (lf 7449485359)) (node (lf 1116994424494424216) (lf 8523833403) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 40133852274697) (lf 1564735) (lf 16711950529) (lf 40133852274697)) (node (lf 13745439023113) (lf 6241787981) (lf 3178845) (lf 13745439023113)) (node (lf 106113677893785) (lf 123709622493337) (lf 106113677893785) (lf 106113677893785)) (node (lf 62126769446929) (lf 7315742763) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1433759) (lf 106115691405487) (lf 3350935) (lf 1433759)) (node (lf 10404369013426501156891) (lf 12396644407632368042000) (lf 102264782405656) (lf 10404369013426501156891)) (node (lf 3557072901) (lf 53332555816989) (lf 3557072901) (lf 3557072901)) (node (lf 3557187603) (lf 7584211051) (lf 3557187603) (lf 3557187603))) (node (node (lf 15944596496403) (lf 1613893) (lf 3277083) (lf 15944596496403)) (node (lf 4228128799) (lf 51132995510293) (lf 136350985551916) (lf 4228128799)) (node (lf 58827026571307) (lf 69825364418591) (lf 58827026571307) (lf 58827026571307)) (node (lf 4161159190) (lf 62129789829168) (lf 4161159190) (lf 4161159190))) (node (node (lf 117110136316053) (lf 1646665) (lf 3227973) (lf 117110136316053)) (node (lf 53328528793625) (lf 51682885550102) (lf 1638472) (lf 53328528793625)) (node (lf 130854635831471) (lf 8302034753247350751392) (lf 130854635831471) (lf 130854635831471)) (node (lf 4501284809600976371738) (lf 69827243663423) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 9740205152083120300036) (lf 69823350956091) (lf 139654621561024) (lf 9740205152083120300036)) (node (lf 13745371906056) (lf 7315628109) (lf 3277151) (lf 13745371906056)) (node (lf 123708011454621) (lf 123709622395033) (lf 123708011454621) (lf 123708011454621)) (node (lf 97318524526761) (lf 7584194667) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 3288473609) (lf 140200686117023) (lf 3326217) (lf 3288473609)) (node (lf 119859250970779) (lf 132506252353737) (lf 98966515908636) (lf 119859250970779)) (node (lf 1384489) (lf 53332555702301) (lf 1384489) (lf 1384489)) (node (lf 1482805) (lf 7584210991) (lf 1482805) (lf 1482805))) (node (node (lf 46732801122323) (lf 5704884293) (lf 3309867) (lf 46732801122323)) (node (lf 4228112407) (lf 50583239688212) (lf 117659824472116) (lf 4228112407)) (node (lf 7315267629) (lf 140202833862815) (lf 7315267629) (lf 7315267629)) (node (lf 106115288703129) (lf 1007667) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1237015) (lf 43985364631620) (lf 3162443) (lf 1237015)) (node (lf 53328528777241) (lf 118761685827734) (lf 1966192) (lf 53328528777241)) (node (lf 35737416622121) (lf 7248314404) (lf 35737416622121) (lf 35737416622121)) (node (lf 1532058) (lf 69827176415294) (lf 1532058) (lf 1532058))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x123422182b707b10d7e1eb838502e6110a1a1c1930262073c02a8621054e0e941cf8379084e0b7c24b8342854f0f5c1ed85df093217241dd40bf8baa0f941e5841d08460e741eb83b507620a3c15380d1017e0d7c07584048c4f005407d80a28c1b0ffc1fe85fd06b20ee4162860c89a310dc248844307de0f6c1eb85df056e0ee42af844d0166043a0c4c18903261342312c2330462110a311c0df0139188600a86108c3f030403e461d8bfa0b6c304c29b0c11186e0a3800502950eee285842d08860eec241461983720f8a30bc16f07f9185619a836c8c270ae41b84611820a028a307c21d01ea12b22efc297052a0b7a24cc3430932111c1dd842a82e306040b88175028e0de41eb44ab8bbe0ae2042c1090882111c218848b093e02141f08219095502162f2829b05720dbc1ad808508590f660b983d88c1b113414dc2db05360b72305c2c50a5a0b6c14d8609885612641a146078bfa11042238497093e0d64162852d05b60a6c1a1432b843e1804084832a8c0b005405180430b9e180c0a681b907de17cc24d86048657028c00885b4818b031416d40b3858e02cc19c85fd065518161f7822b0aea0ffc2fe83588c070fbc06c822f013918060c88105049d17fe07a80e1013917f6163832905b517ee0de85ae88b7116c2fac05b00d2142a22dc5e50be908be1f780e1045d036606b80d907fd043e22d810e8bf30fbc1aa822e8bef0fbc11683c107f917d62fa83e1037a0b74130850a8beb17cc2f8c5e70be20e022f9c1310b5e142a1c2c5e7070a17c612f844c8bab175426645ef874a120a2f6c137070117ae1de83fa8bd30dbc1e884008bcf0e7c1be45e5858e0cd416d45e387720e7c1eb422f845e0ffa254c4a90139178615c842709150aee15d85df886a12422eec065067a0b6a2edc3ef0bad176619a833b0911175e1de83fc8bab1714274850109ea102c2e9c5030b7b08ac2de445f8062111c22f845702b202d40fb45d1869e0d5429045cf802a041c05145cd803605322e5c0110291014e164808300a5172616482da8b3b06e4035859c8b7700442dd45c7840213a22e2c5bf09d1170e1d385688b83081426245bf843216f60dc85568b7701a405145b9855a148217dc34d04da0bea2dbc109049d16d611581b9095615220f8c1f10391163e08484ad8326093a255c4a703a912a62cb836c894f04e42bf44a1858a0d442c74495874e145a249c1a703d20952243c377057e1072240c1b708590cbe19781fe88e706d40eb446d88e611b2233c47308cd1166239845888ab11cc22a443f88e610fa146c4a1051900c625080308003129c00044518952114223dc4a908f511362568480889312b4226444189561102166c4950599111624982cc851b121c1464031889200c2220c441006110c62228030800310c400045ad83d216b22a4c1b90a9116ce162858e888f111c01845b1827210ba2d7c2c907c516b6010854a8b570d342024247836a07520d7c28f076106860d781a1007109161238037048916a616083768b4f01ac2bc41b183620b622d2c26d05fd116e22d8030821b00c4086845b888212ac22d45a3877a0e2a054c07f001e02a2238c23508e200c2223c4a7088d1686177838c83df07bc12a459f836a155a2cec12f038906c616a8380834706c40d1459b82660df22ccc3dd05b1165e03f834d05f9165612d8380884b12ac212800088ef12a423b459382d60f5a2c8c02302a510f6254843c8b1f0224179458d83ba071a244c4890519162e18282e48b130acc141458780aa028a2c2c06b0145160e12d82dc850f0c8c1c88023050d16061ee82da8aff021c041842e8afb04bc299457b84b60dea2bcc1c507c20b6a2bbc34d060115d604481d68ae709bc1c64461833211840184443888600c22b8c26f071115be01481648853028c04e8015085115b616282da8ad701942b0448389060a322b4c25b0709159e084809c8acb01b419e856384b60b7a2b0c0ff0abf006c051455d8052034a242c06b05b910ce094814c88570a34219848482cf00a40b344298372020c0438001085210ac22180310ab704e411381d48ab304ec1c64557827607522aac13b028d11fe09d814888e3111c2538470884f109c23f828c8aa70f8c168837a8aa30ef4284454f807e00f4127454d87be0ffa2a5c1a7029d152611581d68a8f0ef41ea4383872e0e0a240c4810519151610184e88a87078c0e542398482090c01c4237846e08e22a0c35107fd14fe0cf80388a7b078c29dc073039514e612081f88a1b0e4428645378416136229ac31907d114ce0da81c4847308e401c41a3834600e2298c1e306460a861c883e884d70a2414382a104d514be0f683e88a5b0b1416e44d589aa069c0d584f089ab13440d984d48a570ccc1704529867a0b7a293c1e3039114960ef81e309910a8e15182668a4708ac1ff452180620a3422184ad0901147e12b82e68a3b0d24172451b867a040c1b6433181760cc228cc031003e1104255843883f702e40fd444b80f2073a21bc031086e112a28bc12b06f910be0008031085212b4221442d800210bc216451580fe075a289c055039d1446000828d085a12a42414435800210dc21a450f8062066c230c4410956118208ec11d022600e2286c1e507d1142e21584290001142609d838a877f04f41df838a8a0f0ab4282c33f06e1) (ReplayFast.packedGroup 6 0x1946078809c852f0db414b836e872b0e541be464f84be0dea062c5b103b1030e06180c48bd70f742f5464d85ae0e0221ec01d087a10c2325c10b086d192609d81da85db0bb41c64647825e0522322c04f03b109261fa82488c7f06ec04181d88c7b06e431f462983ba07222cbc40909f914fe2cb83fe81df017c28540298c7a03bc014862909fd00a6014816481df19140fc8029048614fc10b80c10c8d029e07780a68c8f13340b2815b03e60e741be812f0262084c235842d0376155a322c02902c205e40148165073a140c1de83d68a7f05840d4c1a90a7d1906320824e8c8706d42ba4641821212f2014c63d00520a4231fc22b03a918f605d81fe86f301ac1e68379038918ee03582da8c73016c2e443fb87fe05d41fd4637825a10b231ac54d0aad09ee13d83808c530ebc14845f9802a17e2029c05b00a514d60f58534805b04fc0164167875e059a029c1bb00a517be16382c9086a11f4244810f84e2043a2f6c015002217ba234c08908d102460198021012202b212ec25d0bd90f4e1e98628878f0d441a783c68c670acc142463184b2097428842a385460b9a317c055039918b627a841509fd176e11585da8c571894221835507fd18a625283d10735050e0a181d88c3b04bc0db805903890de61bc8343058e0b72309c337069e0db2222c483088a0fac1f1459b874e166a063c0c3018e0dc223ac51f07011096212847504c518460b7816b0715059e0d581668c1f00fc02083da8c1b010401e836e8c170f7c2ba43e9860e0fa229ac5350c0b09cc0474603810e035c05045f9820e02820a1c143013d16960ec838d00fe16922fbc1e1039117ce044826f05ea0f840ec45f185fa04ec03f81da8bdf0d64221408f860e023a2eac5f5013d015e02b842c8ba301e428e457186b2076213dc13b08fe09ec1c64535872214d2196c3c107721482187c2b10a8d0a8618782a0850709bc14142e1877a15c2147c28f065a0b8217cc2b106dd03be03f8472811f0bfc17c80ef011d17361de83888b730f4425283eb07f916760cb824e8ab70fac2ad4225844a060c127456f873e17ba2aec3bd0bae10041f585d08ab70fb429044d187da0fea252c2b50b7112661f080b2892f04ec0ec4487877e15fa234c0ff01391176137855885470a8c172445b860e0be2219c1e503910f3609b81c484ff0f3413f4429841a13921ecc20d09e90f1e13883b188f6120a1cbc2fd09f50e16073808e85c3099c170406180220184051436787be0ff21afc3a30a2d0d660dd850a86af01dc0e7432b84460ffa193c35107f5089e114822708610b560b9816f028d0abe0dc855a852709b4180428d84c204c41c0422d851a129210ec0f7010e028210ac3b907f9080e01684cc837b153c308415981960582087c3b7071102fe2168011086502ce0ea84a703ad02c623d808584e20e32017c01102620532016c5d509f213a405984ff010a00b427a8419081e13f42fc8502805b12f404280bf00aa019426280cf005a00bc1f2824b043a03d410180b10a06107c1f7822f07fe02841a68357003613ec27b830b090d02c6058806900b613fc20684fd021e0f741f883f3085a123c241815906760b62087c06900b610b422e81b9021d056612f825b05ae184a087c1f702b20e5c1f182d506f502fe01684ff0c06140c206840f09fa13d407b85ff0102157c051836d06de004414b84aa810b12f405f84bd021e0214032805b00d206fc27f81bd09ea103c28183ef04560ff4216816f08d610c40c38214837b06440bf842e810b13fc04284fd0832103427a85030c4205fc1f78205043e181c1ff408589fe17942e7808509ea103c28183ef037a08ac30b40858b9e04242b3817f0656157c04280a2821f12f428984ff021e13f420c840d09ea140c102862107de087c1ff83fd0bfa181c0b983c70c16051c30e835907c217cc24d410f89fe17942e7810f09ea103c28183ef037a08b41fe81730c3616d20dec3ef086e10c42218293026206f2149c3ef0702097c244837d072a086e11583fc837b06f42f9410f8b9e04241958567049e157c051821b010b004404240b3897a13e427480b3017f167427240b38166125426c40b3897a13e405f84f509d202cc0c08195021e13f4208850307de0abc22384310886127c115860d00b601a4216410f832a06040df82a7086e110c0878293070a12241f8845a821f0a44193810e854f021c0dc822903ad043e0ca818102b61104218844308d217c4098842d042a0b242ee40b389ea13a41b3835f09fa104428182af07de0a9c08780650165043e15382c70bee131401480d300aa181416e810f04c210a21afc4e906be0e1616385e50bba01542ae84c486cf13d4148832706be13f42088503054e0abe1178548854f178c1c285e30bee04c41a183db055e134403282a6855f1814157805b0a210a9e21882a700b610b21afc35f01ee02041b385e7029a00441be83a50a21020602d808101390d9e016802f026206e4114857f03ad0d7e1b385e7028e053400a835f074a113409c844286cf04c41a183db056a0f5c1ed82ad07760b2402d82db06ce10a21a1c3a5073e0de424484350592016c16e40bf8baa12f427484f90326081426283e50796092c21183650c1e02fc1a183270ade0a420dec1bd08590d0e0c983430bce0e162e68147029a00541af83a5089a)) (q (ReplayFast.packedGroup 6 0x38607084bd03ee1334262820309b214f401483d8840713140ad853d0cbd07de26685270851028612f83ab06f5023e26184c480e307540eb813d0afd00be28081c1005e028424583190a1a1392017c071099a07dc049802f09f2023c136855883ef092c10181f709c9080e038820309fa13ec044822303ae0f7c1054203899a0284038841309160c6427f81930446093c07e85d10989014602c8051013908060dc85748143140405081c18402083410184e8814301c4049848b0c0a13940e0807109f613942458223014213f4305820a814313dc27d808900360c5405080f101fa131403c834901a60c8613382e28417088c2a0407180e211ac27185c700e211ac271820b041a12da038c46b08da122c272824b07ea01c4190820d098a01d428e448b805e13e2190c32100e111b623584af096911ae0e4850103ce12f206ec30b04e5036e06e80db0a9a075a20ec3cb02dd0d9e09c83c106cd03be16285ee80df01bc07743d98496135a152c1df0a75099e152826687130e94327438386b2075a1bfc0fd00ca0272169c5ff0bfa1482168c1050b3909a61f583ed04270f742ef42038cc613120cdc19b09b505be1fa802f0496107207ac587039d00be07a84ff005e092c26b802f049613942cd816f09b100be219802e83cb09a4154402f805e03d62098004805f133411184ff0326093c27f84cd03ca088c0c980fd01ea041410184e9005e16d2101c203005e17a2101c4c50256130a0f2c24b097a07940fbc1bf0a6e0f6401484d683cb192c272419b897e133a0cbc01b029505be01483d881cf09c41c440b582de143a002c4fd07ea092c167800500e202d407384b5032e088c084819a832f092c1fa8071059e001407384b5021216ec11184e1049d049e21c801e81cf073c1fa824b059e001405a8223024e039c02a819702120574127419b849e05740cb806500b601a40cd833b05a60dfc23586190425066e0cd848b06e1065e084860d049e028c2a781e5067a0cec1bf819707fe0d5423641e58b02066a0e0c1c903ca1332073c1270446039c05a4191801a0b7a093c24b07ea1852074c1d507c20b62073c109039e015405181450b6d02d61fa824b059e001420f84e501ce079411180b481cf0fd412582cf000a072427240b58c2a128427d841f07ce10842668615021201c430684ef09d206441998203016a00ec09380e901ce0bf205ac2a7040a0cec0dc83ef0b6e05fc223852108ae17ec1f180b505a20e0c0fb419182120f2c1b8865b0b6e06440bf81c089c306440bf84e089df042421083cb0c2e019419e865b0b9e0dc42db817f09dd185e2628029021219bc26c461580e212f225fc029097d182601484c483370ffc1a7865b033517a60a3814d016604e42f645df8c121602270c0b309c20f7c31544ef8bbe10dc248856b057113861ac80b282bf057c1be448b87ba18541bf446b885a11aa236c37f0c2e143a1bfc3ef07d60fb4109846d09110706220848b03620ae414a829906fd065e12781970381001600284f4887f0b7c1b880a30082177c13e82b9003e10fc248448184c21202260c33b09810eee15683ba82a3003c0a844c184be0b7a112c33b055a0dc20e0c225049e19a41aa85e8800b13e403884bd00d613f40848567014613840e0800504460754320854f0981138603585328337066c1fe44c182d615fa21ac3ed069e0ffa038c50300e213bc21a852709c110d603884c0859b10d4166407180e213bc2a185a189ca0eb61ec83ad0ca9150e03b854280e313e427784f500e2168433584e503c61972335c3ad07b1168632f85a10cbb14ec2624071841a0cf409f809300e213941f081e30c5e0b6a2d0c1e30cbd01c6111866b0cb61664038820f0446166432d81d500e2040c309824f0b420dc2038c1d500e2075a32dc3550cb9066e127837102de066a2d0c16b03351666085824f008e0dc2227c06f026e14ca224c06f079901c603882db07ba17241fe845302e6111a038c04f0116113c2298449088e01c40b9800b0b31067e0cf816089df196c27e44c1898213ba070c2230b42038232dc65b09e902f60fc80bd03fd19ae1a8822306560bc61ef83dd03aa19ac178466f830a093a336c2990459196e32d84cc8cd30cb42ad83fc8b930b14164808a81d7017c2e440bd81d602f22dcc16b02de0d9e1b381d48337011c01885b908ca066a333c10b0317062c127453f87de14fc2a4465b8446024c3348666875b00a432d422d845a0eb2325c1e7039104060c88101049d18d607c864a8b3316641fe461b861213ea30ac29505b1168609d86350b421922070c2230276155c31a86490a1206ec07083c90116113c229861b0a150fde021861487170f8c1fb838a8cd70e1c200466986a218d2333c2230276155c3248509037615341e483550116113c22983590c37111c0c8861a8bd717ac179466580ee0a8a331c20b0985134e0c384d28c2b011c1b7460d869e1852273c2610701134e306814c89830804273820d0982082c01484d28cc300a432fc53709c906c612d81b10ac5197607c836c89af196c27244c38052136225bc4d70052130a08ac121022a00e2135c02304d512ce1c88272895f08341058201095e12cc01484b68cb7171c27a465983f213a217dc07f05f502ee05d82908caf0dc4194835a8cab14dc27a43d987b21312329c3450661) (ReplayFast.packedGroup 6 0xa120e9c04708c107461de85cd06f609e41ea40d9869e0fb430683fb008a036408641a58c52132a0a7c28105fd02b60118245015904b6010814e81970b64096822309ea0744049823104660d440788117022a0db414b836f098a0cdc17684ff034a0bc426681e9037a13dc137857303a6032a176c351056a0c0c2ad832685b304b411184f503a2085c16c82f109fe13340d9c1e9036507460968351097a022417983dd064e0d4404482f706a207441c382ec836706cc12a42f1825a0d441784045808a0db2181c3b9065a129414b8369067e0432180c19d0252142a178c13b05da07461f081d105e50bb60ec82ed07150b6609683510bd6074c2d1421d80460c6c057412d86a20bc42a04045808a0da2033c12d00ce14ca058c089010e02c42184171843a16c206ec1310b95026e146809b028e18fc216830102b210c406e82c70bca0cd404b82d902e2076a06ec34307b60eec1eb409b860206040a285e701361794260816f01b9026e04b809b0c9a07640ed836d01c617b2180c159051a08740a5818105fb15fc2ea844282b300540ac40a9836a191c05481d885eb0eac1d1851085a717841b842cb827605fc0cb812902f6061c2bf426384c611dc241428384de0ac414182f505ee004c1658353085d0b4603581c481870b1406142c389ea001403984bc821f0d6c24e849b08f6043c22641ab871e06aa160c36508410afe1b2841a857b0d9420f412586ca0492154c36508450a8e1b282c285270d941b0429186ee13f2091c12309f90a0618184fc84fb0dd427e426d861a13f2122c31f09f9090615f84fc844b0dcc27e421f86ba13f210dc34909f9046608c84fc8433106427e4213862e13f2106c41709f907fe20884fc823f047c27e41fb862613f20fbc23703f106ae0d981aa83cb130c27441d586120a8a03dc0c100f506f61c78590817f02fc0a580150861034614a826301a20ada0d5c1e90b21030e061824e83430084056418b84620f042c9824681f7028c04f80fb0afd05a600b858881bf0c1c0b483e8807f04ec0da81d90b3e037c2aa864702da00fc21e4029805202f206cc35501b20db20c1c147007e05220bfc01b08fd05f61be800d06f505de03383cc82df021c07b809c82cf08c41b3415f87de148a0aec08701e60272070c00501c1022e0ec81d501be022a052c0a50709006600c8159832a052a0aac22b0a7d049e1f7821a823b018c2344113826613540aa41058112125a06ec19503021482068c477091d032e1a882f681770f3c2aa40b582561322026c57705f1009e09b842c800b009c0028502804f009c262806501fa035c02684cd095a13fc146862709321774034c40d09f9013601384c500ca03f406b813f009a13f419e824f06fe028c294859906e2021c003827d02ee10fa026c027098a0dfc03f808909f60d7406e4027804e07dc06b800509d206e406584fd02120a9c2ba81d7049e020c03480b5099a16ec02640b589d206e40ea816b054e110c27e815b027e143c2fa8225037207540b582a70862110c2ba85e5016a14841cc80ba80d3042406b824f000a16642a783f7066a028c1ad8069085a1272065c02709d206e406b857503ae13ec03f835d0196026408284e90372075c03f80d0820b0d7409340d184b60a4c14040cb804e07dc06b824f09d206e40ea816b06ca056c060840d09fe0b441538431088606e40eb80830bea02ec0ac83b707c60b1c22f40bb88f615d42fa811301cd013606b86010165012e0ae815e804f19840138029039e13f408480d7000a01541278567014617940bc803f010e003c02583e103aa05ac0fc81ff086e08e406580c909460134155836f01120d6a025c4fd0212035c127856701460b7400384d902fa15fa013c029020a05bc167816709f610340fc82390482047404983e50806012c160802706620a42013c02701a60154296825707660aa2025c32503060ddc02580bb01a1059e1ae818b0a7204740b3817e83170d74329840d03f208e41488183857a009c1d981e482df05bc105417f807208e40fd416f8a0205bc27f80d7081213f4219858f099905de0c1851882df101c280416989660bfa093c12709ed03760b480dd05f9044e08980a282d30c0403f837e82cf0c2c2d4415987e20fcc109412786160bf2089c017002601c206bc21704321962066c2c705b502d6223849f0bca028c1ad836f05f2146400382dd07ba0f4a01dc0d70c45001600284cd044600ea002c005041e019407e80a3083a04fc111824f0a9e02d41ee83eb07da0b7414d842704b6098409340b587fa02d41ff403b800a019407e80a3041e1074127814502fe0e0412f803b07d60fb4116837c80770e0412f862107fa0ffc1ca82d2800b1314002803b03ee05bc06681ab041605640e74005807613a41f7821f07fa0ed40fb816f000a092c06681ab022604741fa824502ed044e01d81f702de03340b384e907de087c1ff83fd000a0d941488345019e01542ff863d02e606f2066c03b03ee05bc1058005059e024c2668105005a044c0d08161019a073a082c34506960a4201dc4c5041a082c002836503fe02e426c81cf00aa09a4111832b0bfe00ec01c81690c0e04140c5403b86ca09a401d826d0c0d06f60de860684db0f241fe40b58bfe02d2106c02904160b3c049807d039d082e214865f0c120f620fbc54509b1))) (q (q (ReplayFast.packedGroup 6 0x59417140b5816a0eb426e40b5816a10cc26440b5809203bc09f80bf027602d40a3403d80c600f2060c0c1024900ae060802a819f033c262411182221312012c0250989032606484c48237046c2624117822e1312039c073098902e605c84c483df0fd415f41e787ea0af20f2c3f506c50786202850283b707fc28141d98486140a0e6c23f0a0506a611e8502834f08ec28141a1881e140a0cfc40b0a0502ee04680ba833b01240f84197846216e20c4c0490a01038607084f8830f079426241458bca07141c08481090503d60a280f480d301a4281417b843e140a069c0d3098905d61a384c482c302f427a410f87020dec09a82f481bf0e8c1be40bf830a043c278409181de13fa03cc0790989023620580ef09fe140c04680df04c9023628183e5005e13d40f68161011a05d4048817b072213dc158825b017e003c142409186460c44048417b87ca00bc29784f482eb140c2a884cc8233046426240df87ca00bc049826f041a01241d380df061e13da06fc0490a621254266409189ee0b8427d408d811a140c2a883e504e9023627c850307ca00bc27a84cd03da0c74106809109f60a8406f8175011a0a3a0bac29308b501d603a84c4807b057401e80fb0c1e14620b6c16f036a05dc0c58379007a05b42bf81738a32027a0b6c1070c1e16120b5c1070c1e028a0b2c21b0989058e03685e48293015403c855f01fa131208fc11f0989039625e84fb040213a205dc217047608dc1298473057e01fc05d403d807a0f5c0b5816d048d02ee10981e9034102c628480bb06f9004609d82d50292060c0a38011033a02c42b8846281bb039409d80dc82b70c1423a40ef879618b4203815a817b12f400284f880bb0b2402e82da80fb085c0fc4049809213e402481c903ce078403e81ce813309840774049809213d4205804902c617dc31683cb058101260ad826b02ca01e4203817303f202f411c81af008a012404c41738b8213a20b2c2e507ce07320b1c59702c101f6161807c82b70f940ad416187ca056c10684f482b700bc2814029805213620acc1a909b104a60cf84d8821f056c0c4410d89261362075c16109b1038e2d684d8817f152c26c4025804a1362054c1a709b102660b284d8810f0ebc26c4051827618fc2848051010e05240c182d5002202c432481d906b20262043c13b0c7e04a42858479010e076c1c6808904e1021e09d863f0252142c0ba809903b2021c2bf8187017d02660ba846f08f200140dc838d04e216cc1fc80e30469014609d801b02fe0b2c0cb81290c92061c0bd842d0c0610c2022c16309b100fe1308510801b01ac1ee83eb05ba0a6c0068050807b05cc0ba8246806304ec01f857c805b0fac10a40198372142409d85bf055e155c1148289005a024c2e980450062043405484c5054a1394075833506760b6409d81b90aae08a40ec863d055e0edc04c82870a420dbc01e8019021d03ae114803101d60dc420784ff07a20ad40a38637044d02a60168045021a131427c80a909ee117430d8158815301d409d82a5022e139418d80a882b313ec09d81b90b4904362df84f481330edc25240458b7e13d410484e5005a077c157813b0c7a06e40ec855704520a240498045067a18bc0214045805a0824272835709f1010e2b685e505b617242298451088e12741ad8044807b04ec0dc855704520764157838d076e0bbc1f1836f07e61292016c13b0c7a140c01684bc8063043401e8043029500b60dc8557042e14241da85ab051204ec31f82a30372155c114821703b20abc2df81f309ea103c01681b9051204ec0ec82af02b213fa016c4f50a1204ec0788107013200c4221814b029211941808179027e0f941e88369066600b4262844b03dd056609d815905f202c2151c5bf09ea0a240dc8557045204ec0ec82af0a12174c25e82a305b3103c27f42a381fe04ec1db81590a0e02c429082b105590a2609d863d0a0616fc0ff84f4850f0b1c2e48455091100fe0978003007d0a0e32b836e83eb10dc2484199877a17341df82d904e207d423e847b08ce15bc1ea83d7056a06620abc3c502ae0e6a13ac02f0c5909ae14184d884cb166c27241718bf205c2048c2eb04ea092c20a820d081618b428182e109ee0e4404884f904ca0c8c1354265894212f2048c4f705d6024417884bc81230c641c882870046099414482a302420242178c4f707220fa427d820d01120d442f5429389660fa2141c283052613a422585c085270cbc01442838bee13d2137c64b097105a613781690be6022409e8282835b06b426c428f851e0a4a077c25b04be03ba176c20909d10ab6156837085b30d3c26842ad86520dba085c0f90216110a0aac28102a907d61de827108fa11ec0fa854707ae011c1568437046615720fac3a107520f1c268848283170de42bd40d581fe0cf403581b50b4e036c2be81770bca18e421f8371068610b415a818b08610146288848900a611640fa805101aa02da122c3bd0bae0f7c2e681d705f6100206dc0f70466036a057c245024602ba0c8c0ff00c2039609d85590c7e09c428584788167142c059406f81d6142c03781910a65031e081824f0a9e011c06380a281b7021c06d835501c9004e03b81e30439002600980170afd000e0018009029106ee0dd864483a70f5c0e983d4853b06ec2d740b38c4a02ca13cc29d0532) (ReplayFast.packedGroup 6 0x22c266401d856a0a0a008c0050022139417681a703f1004602080050192007427284bd025e092c09f81cd02fe02c4008401d803a139406080c9097a01a40da8177000a068427f8041099a02a41f282cf04960efc015827702d20e4c27d80430386013c083857f02a2027a021c27704e60ac41df81b502ee0e0429985e700b2010c318842d00e20ab2021c07f012a0132015c3bf036a05dc021802b00b2009c037806d00e3041c07b8071018901be04a806c8057013c083857f005501b60da81770386013e04e80830afe10b40b582b5055a15ba021c1b502ee0df41c08533074a01642124031825e024c014c27b00610076020800500d200a427284f9009e12f40218069067a06d4224820101fe01b4294825b00de028c0ae81630039013e272804f008704bc021404f89ca133405481e9099a0cf4036852904b613dc16d8099037a13fa014c00500d2139427c81a109fe032425e804f005103260028041034213fc27280c9099a04bc05840c9822e043407181a8818707a40f684ca808300140618040818f18a426640c181820012038c1b9044e01c2062c4710706110a061c495034213fa039c24b00e503060cf8500817b024428040b5811a1402020c4cd0082022e31480048083010413284fe80830684002401f80ea0872002c00509e9007621d849b003e0d6c020836a800b007410780048113146417e402b82de05ca00ec4f5003a022405e401d803a001410184f4805301ac0b64005803a01a427a808b0382001427c84e5014a00a40e084e5021204fc06b824f039e0154308816f005500a61e5808b09ea0704272800509f200a400e409786ae1392045c4bd016a007203dc12b00ca0e0412f833d0ad603fc31385e501be0b4a027c12f0b4e01ac2f3833b0289010e036833d0af1007627a8043041e007427a81c109ca024c0ce4043803a13d40498096803b13d400e84bd06ae082a00ec5a109ea01a404582a9099a13e4034807b01820614095835f029a051c09c828d0086085c11081e1069a134c2208437087217640d8801c808704e40c28667049e03e431a810b0b6217641c1804f008503062e2806900f6023c19e81030a360dc41a680c1042e0782060c33d051a017408183cb0202093c06080c305320ae424683590aad030e1bd825f095503060d8825b028203a2045c0ef099a022c024406983b601a205cc12f00c614ca053c06d0af901a627a8069041e13d405c80898382029a034c4f50382139405c808900d200a6052820509d207e401481d9035e056402240b989ea02f404480b589ea149c105407380e614940e34089899a022427a80b501e210a205ac0b506ae168205ac4f509f2001425e84f909ea022403480b5040a13a40fc826d02f6085c2f840b589fe13ec0c980c3042e081432c4089811213d404bc097038213e4053c4e5014b01e40e74097859e0582045c49509fd02261d684e5010b01cc0e7407d816a13ca019c11902ca084c03a8032802b025c00a407b876a142200ac0150bda0312001c13b0376000c042847908fa0d6422a808a8073133401c801b02fe04bc09884e5094e052c0e780f501fe01e201cc08901b900de22385f90106000201ac4f9039201d42728035042202a201ac25500fa00d409081f6806b09540df803500f6046a01ac255006a00e408881bf00f500d601a8037018203240fe407d84aa089413e80a5072e015403e84bd0112194412a407d82460952010c3e503d214cc02a80af09ee01f408b8021021a09540d98207034613fc0f784e90172170c067816509f1008605784f70a6601540da81e9042e029c0eb802100fe08dc05584e902be049c06385950196186c27c40c7842609b410c84f909f613fc12d856905de09fa03ec53303d20824108806d09d202a427c807d00aa032c27d83810612147a057c53300aa07a41f28023015e06ac0f740bf804a07da03ec219024602ec12a407784ce0b9a025c06300aa06d413b82eb00ee189400b807d020e0acc31982ad009501f60b28281023e0c84069407785d606d412e827704e601c40eb801700fe053c21a86330097096422240098012082a019c033017d00ae084824f041e031c287400981c20d5c01584f700121334070824b097a012c03b80ed09f601f4078c20f033901f603c81650b1501de0fd819300ee03f4102824f00fa13a2076c4bd05d613dc266804b03f613fc1208223024a093c07880fd00f205940ba8291019e03b40f24125897a13340c281fb00ee03f40bc80f506fa021e1ce804480ef01e4092404b8446042427b86010b6e12b402584fb060a03d40ad838100aa095c29584a8809710d41a881f10a8100ae0708009099a00ac25e8149039d00ae13b802b03e60382015c0e100ee032c0ea84fa8013038401580090446093c0e480f103c612f408480fd00f20594174803384ce034a004c02b049a13dc0e481e3097a065c0e780550146002404e402b81c207240f182230066093c0bc802b09fe06340e78079040a13a402281af005100ae0bc802a806712f410d810900f2087a015c24b0096073c03c820509d201140758087005600d4019824903f1087e0fd8124843703c407e80130979085610c84f484030b1431d41ff8b7a13a20f9c2130cc9073628484cc835307340d4803883e30dbc14b83eb0bc105d60ba82e4824b059417240bf80ea)) (q (ReplayFast.packedGroup 6 0x10d40034013800602a40094011897a00740028003001a002c08b8075002200540658017036a133427d81e9021a0c2410b851501550046007801d00ea004400c81cf0035007600684f8802f01d426384df002e0752007c0b50979003600282cf01c213d4167800f0016003400e80050196007c2b58190803f002c167800f001a029c02684e4803b002c167800f001a00140ff800f000613fc0d680128037000c0cd400f8796002c00783e503de0012007c005059e0384280862d00160b3c01c801c8017001400780e1003e003c27c800b0049004e05f80ea8017012c0028551000a003c07084f500961334002800b023e000c009801b012613940f4810d036a085c0eb8021005a01fc0e180ad007613dc274825b0af6160c11782df053e0a1a00dc013097a008c00d837b04be09842728029058e18ea011c4bd09ca006c005800500d606d41348552803713940da83788027001406380228017002c00784f880170094025803d097a0194005828d0026017406683890065004e002803d097a019400583390682004c1cf802a80270d0419c8005003609dc01e84bd00ca002c313828d002500ae313816702ba148200dc03d097a01940058627051a13dc12d801b0ac615ec2c1828504f200ac16482ba805700f425e800b051a0ce427b8595068615ea005c4cd001600942c6803d001e187a005c03d097a002c032857d09c9004e009832d07aa0f5c15b818103e900a631c80270b4d002e005803d097a00fc13b84e5005200aa01fc025009600f425e806509ee160c1f0818b09c900f60128043007a029c272403d89ca000c0128123041213a4266803b83d202a4086812d046d009e00280270a1614442b783b9005a178c1ea80470c4900e62a8800480670014288850b005a178c0ca862480570df409b803c80530e941cf837907c206dc31d8485067200fa012c0050047003c029401380ca03cc01d8081005a1442007c02b009600142a884cd0016003c01280050052004c0118016805f00bc03e4025800a00a425e800b000a092c00781fb000618a427283bd077e009411981d3073a02a402240258c86091427d400f8056002c00780330a86008e272812300060f2c104810d017613a2007c0050012003c00fc07d041a1402007c4f5003e000c25e800f011e002c00180a9000a0f941e583930b46018c27b825d027a054407d400f801e0012005c4ff00160012006c4f9000a038400684cd09ea007e31484e4801b1334001800501c2135400e84ff001a021c2bd400d803e06d40028449019612f403580d505a213042f2800d0071007e00280e1003e07a427b8023071e044c027401f80a6001200ec4cd0a02001404880e1003a13e400184bd00fa02a400f82b1000a0ef41ea839d0006011200fc4f7000a07ac25082a109f5007626684f9003a0014070807d0006062427280c30a0202442b280030152045c12a801f09d208dc01280ea803f176c002401d899a13dc00280e100fa030c00e83910a010076011800501c201f400180a902a5005e0f48016801f13a4115815501c9000e0078003000a0e9c0e8400f8006125400740138246004a007c4cd00ae007400f800f003a014425e400f800a002400785270991007600e805480af18a40074055800a032c00481990005007e0028003074e0ef41be83d7003e0f52028c003000a0e9c1de817d077e0f5c1ea837b031e0a5415b8487011212341198382803f0dec09a818f01a1007624a8002802f045c00f400f89ca166c001c4ff000a000c005c0090429001e04182cc800713fc001801d00a2001c266812b01fe0014309806106be145c1c083ab0906098c02b8560800f002c31480050012000c00e80510016073c00280ff0c26032c27684f900aa02740518083001e043c003850b00b613ac318801707460fac0ab862a80b7095c13b838f060a0a2c21282ab0a0901661f7861880a3002c00184f906ae12f2001c003003a01ec028400380b2002c31484cd025602841af80050196000a02cc005059e014e07084f480a30194294826100b10076005805b0056014427c807900a6001406584fb0702095c1738305039613dc0bf801c80a704ac02f405180a6016c005802b00a2017e00e81ca80a7016c005802b00a604ac063405380aa179400280a101b6001406f84e70856144422b8053053a0fbc05b405b897a021400540038b2a156400182710bca0ec202cc0ff067a019421f400b89ca084400584e480730a74285851108f20f0c073400b800a002401c800b09ea012e10c84fe808306d403380b2801700c4005403989fe001400482150082002e0158005001204cc065837d0a660e041d5800b007212f427d84f900b210942858001085a012a01cc1b502660b4401c4041808202f2027c0050b2a02bc27b4041805600140998021099900e609980050702113c1be83a3075614cc02f82d701b21442015c0050053002427a401d83ba133200ac073096212ec03c858c802304bc01440058082001403480110056013c00a80ff003a13e401bc513027e173c01c809c803b03fc030833d00ca18e40ae85cf0b62068404d84fe802b068427f8015014a13e200ac187054e0abc0dc828d013600dc082849f00da016c00a81710b62025400e406d8b9e13042f285210afe050c2f3404f80220014026c4bd0087077c0e4402b8022) (q (ReplayFast.packedGroup 3 0xf94003800d0006032c26684fb015207a4184820909d200ec0f7811504a606f4094803500ed004604b8001802212f40058005000e03fc03181b5038a027430981770106000428380268003001c031800b01fe001404e8083036a05dc000800d0c260474166842d07c611141f58013067e0dec14a83708027002c00380ff000a184c001822d0cda0a7c1b840118016001c00684f9097a13d427280ff0c5200dc2664007800a001c0178007000a0f940f3800a800f0044002801d014a1394003812f0c3a010409d8182800f004400e80a509ca001400581b502ee032c2668007002613a2003c00d00160014115854900b2) (ReplayFast.packedGroup 2 0xd09f2000400184e5000a00bc004808d0016001c05c84bc80170014000802f001e0014000802f011a002c266853509f5002e005811d000d0026000850080070014000802f000601240d285bd09d2072412881f88003000400480048003003427c84f50022004c018800080270004008800b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 5 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h59 h62 h64 h66 h73 h113 h126 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u51 := (R (R (R Z4160 u62 62) u115 115) u126 126)
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u30 Z1501 30),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z494,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3663,Z494⟩,⟨Z772,(R (R Z2222 u105 105) u123 123),(R (R Z4165 u62 62) u126 126),Z772⟩,⟨Z1189,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z1189,Z1189⟩⟩,⟨⟨Z184,(R u27 Z1559 27),(R u128 (R Z3314 u126 126) 128),Z184⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3756,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z801,Z2268,Z801,Z801⟩,⟨Z1212,Z2757,Z1212,Z1212⟩⟩,⟨⟨(R u7 Z341 7),Z1594,Z3382,(R u7 Z341 7)⟩,⟨Z652,Z2055,Z3973,Z652⟩,⟨Z971,Z2347,Z971,Z971⟩,⟨(R u30 Z1293 30),Z2815,(R u30 Z1293 30),(R u30 Z1293 30)⟩⟩,⟨⟨Z451,(R u50 Z1732 50),Z3545,Z451⟩,⟨(R u7 Z723 7),(R (R Z2164 u105 105) u122 122),Z4027,(R u7 Z723 7)⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),(R Z2432 u103 103),(R (R (R Z1123 u82 82) u85 85) u94 94),(R (R (R Z1123 u82 82) u85 85) u94 94)⟩,⟨Z1433,(R u57 Z2928 57),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 Z1506 30),(R u128 Z3296 128),(R u1 Z43 1)⟩,⟨(R u27 Z503 27),Z1869,Z3670,(R u27 Z503 27)⟩,⟨Z777,Z2253,Z777,Z777⟩,⟨Z1195,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z1195,Z1195⟩⟩,⟨⟨Z293,(R u27 Z1565 27),Z3319,Z293⟩,⟨Z594,Z1957,Z3854,Z594⟩,⟨Z876,(R u37 Z2278 37),Z876,Z876⟩,⟨Z1220,Z2769,Z1220,Z1220⟩⟩,⟨⟨(R u71 Z363 71),(R Z1604 u91 91),Z3388,(R u71 Z363 71)⟩,⟨Z679,(R u57 Z2074 57),Z3984,Z679⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2368,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),(R u51 Z2824 51),(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z455,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3598,Z455⟩,⟨(R u71 Z740 71),(R (R Z2168 u105 105) u122 122),(R (R Z4063 u62 62) u126 126),(R u71 Z740 71)⟩,⟨Z1129,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1129,Z1129⟩,⟨Z1437,(R (R Z3102 u122 122) u123 123),Z1437,Z1437⟩⟩⟩,⟨⟨⟨Z155,(R u30 Z1517 30),(R u128 Z3300 128),Z155⟩,⟨(R (R (R Z545 u67 67) u73 73) u91 91),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3696,(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨Z787,Z2259,Z787,Z787⟩,⟨Z1199,Z2693,Z1199,Z1199⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u27 Z1571 27),Z3323,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,Z2028,Z3940,Z599⟩,⟨(R u50 Z880 50),(R (R Z2325 u105 105) u125 125),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨Z1225,(R (R (R Z2800 u114 114) u117 117) u126 126),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z398 1),(R u128 Z1639 128),Z3425,(R u1 Z398 1)⟩,⟨(R Z702 u94 94),Z2122,Z4002,(R Z702 u94 94)⟩,⟨(R (R Z1019 u82 82) u83 83),Z2388,(R (R Z1019 u82 82) u83 83),(R (R Z1019 u82 82) u83 83)⟩,⟨(R u27 Z1353 27),Z2869,(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩,⟨⟨Z461,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3610,Z461⟩,⟨Z758,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4075,Z758⟩,⟨(R u7 Z1146 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1445 u91 91),(R u57 Z3123 57),(R Z1445 u91 91),(R Z1445 u91 91)⟩⟩⟩,⟨⟨⟨Z160,(R u27 Z1554 27),(R u128 Z3310 128),Z160⟩,⟨Z551,(R u37 Z1908 37),Z3746,Z551⟩,⟨Z797,Z2263,Z797,Z797⟩,⟨Z1203,(R u37 Z2716 37),Z1203,Z1203⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1582,Z3351,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z628,(R Z2034 u39 39),Z3945,Z628⟩,⟨(R u27 Z922 27),Z2336,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2808,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z443,(R u50 Z1724 50),Z3449,Z443⟩,⟨(R u7 Z714 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4015 u62 62) u126 126),(R u7 Z714 7)⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2404 u39 39),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z485,Z1819,Z3644,Z485⟩,⟨Z768,(R (R Z2217 u105 105) u123 123),(R (R Z4138 u62 62) u126 126),Z768⟩,⟨Z1182,(R u50 Z2560 50),Z1182,Z1182⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z3231,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u30 Z1502 30),(R u128 Z3247 128),(R u1 Z37 1)⟩,⟨(R u27 Z496 27),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3665,(R u27 Z496 27)⟩,⟨Z774,Z2250,(R (R Z4167 u62 62) u126 126),Z774⟩,⟨Z1191,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z1191,Z1191⟩⟩,⟨⟨Z187,(R u27 Z1560 27),(R u128 (R Z3316 u126 126) 128),Z187⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z3757,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z803,Z2269,Z803,Z803⟩,⟨Z1213,(R u50 Z2760 50),Z1213,Z1213⟩⟩,⟨⟨(R u7 Z342 7),Z1595,Z3384,(R u7 Z342 7)⟩,⟨(R u30 Z664 30),(R Z2061 u103 103),Z3977,(R u30 Z664 30)⟩,⟨Z973,(R Z2353 u62 62),Z973,Z973⟩,⟨(R u30 Z1305 30),(R u51 Z2817 51),(R u30 Z1305 30),(R u30 Z1305 30)⟩⟩,⟨⟨Z452,(R Z1734 u33 33),Z3546,Z452⟩,⟨(R u7 Z725 7),(R Z2165 u105 105),Z4031,(R u7 Z725 7)⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),(R Z2434 u103 103),(R (R (R Z1124 u82 82) u85 85) u94 94),(R (R (R Z1124 u82 82) u85 85) u94 94)⟩,⟨Z1434,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 Z1511 30),(R u128 Z3297 128),(R u1 Z44 1)⟩,⟨(R Z515 u3 3),Z1870,Z3689,(R Z515 u3 3)⟩,⟨Z778,Z2254,Z778,Z778⟩,⟨Z1196,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z1196,Z1196⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u27 Z1566 27),Z3320,(R (R Z295 u66 66) u69 69)⟩,⟨Z595,Z2011,Z3866,Z595⟩,⟨(R u50 Z877 50),(R Z2299 u173 173),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1221,(R u50 Z2772 50),Z1221,Z1221⟩⟩,⟨⟨(R u71 Z364 71),Z1606,Z3390,(R u71 Z364 71)⟩,⟨Z683,(R u57 Z2080 57),Z3996,Z683⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2370,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z2859,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z456,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3601,Z456⟩,⟨(R u71 Z745 71),Z2170,Z4067,(R u71 Z745 71)⟩,⟨(R u7 Z1135 7),(R (R Z2457 u44 44) u176 176),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1438,(R u57 Z3116 57),Z1438,Z1438⟩⟩⟩,⟨⟨⟨Z156,(R (R u30 Z1525 30) u62 62),(R u128 Z3307 128),Z156⟩,⟨Z546,Z1905,Z3703,Z546⟩,⟨Z788,Z2260,Z788,Z788⟩,⟨Z1200,(R (R Z2694 u114 114) u115 115),Z1200,Z1200⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1572 27),Z3324,(R u71 Z320 71)⟩,⟨Z609,Z2029,Z3941,Z609⟩,⟨(R u50 Z882 50),Z2329,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1226,(R (R (R Z2801 u114 114) u117 117) u126 126),Z1226,Z1226⟩⟩,⟨⟨(R Z410 u137 137),(R u128 Z1642 128),Z3427,(R Z410 u137 137)⟩,⟨(R Z704 u94 94),Z2124,Z4010,(R Z704 u94 94)⟩,⟨(R Z1021 u83 83),Z2389,(R Z1021 u83 83),(R Z1021 u83 83)⟩,⟨(R u27 Z1358 27),Z2875,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨Z478,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3613,Z478⟩,⟨Z759,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4076,Z759⟩,⟨(R u7 Z1148 7),(R u128 Z2471 128),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1447,(R u57 Z3124 57),Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z161,Z1555,(R u128 (R Z3311 u126 126) 128),Z161⟩,⟨Z557,(R u37 Z1910 37),Z3752,Z557⟩,⟨Z798,Z2264,Z798,Z798⟩,⟨Z1205,(R (R Z2722 u49 49) u181 181),Z1205,Z1205⟩⟩,⟨⟨Z334,Z1583,Z3352,Z334⟩,⟨Z635,(R Z2035 u39 39),Z3951,Z635⟩,⟨(R u51 (R u27 Z926 27) 51),Z2340,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2810,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z444,(R u50 Z1726 50),Z3469,Z444⟩,⟨(R u7 Z716 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4018,(R u7 Z716 7)⟩,⟨Z1076,(R Z2408 u39 39),Z1076,Z1076⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z1822,Z3645,(R (R Z487 u66 66) u73 73)⟩,⟨Z769,(R Z2218 u105 105),(R (R Z4145 u62 62) u126 126),Z769⟩,⟨Z1183,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z1183,Z1183⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u30 Z1503 30),(R (R Z3263 u123 123) u125 125),(R u1 Z38 1)⟩,⟨Z497,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3666,Z497⟩,⟨Z775,Z2251,Z775,Z775⟩,⟨Z1193,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z1193,Z1193⟩⟩,⟨⟨Z287,Z1562,Z3317,Z287⟩,⟨Z573,(R u101 Z1938 101),Z3816,Z573⟩,⟨Z806,Z2273,Z806,Z806⟩,⟨Z1217,(R u50 Z2765 50),Z1217,Z1217⟩⟩,⟨⟨(R u7 Z343 7),(R Z1601 u91 91),Z3385,(R u7 Z343 7)⟩,⟨(R u30 Z668 30),(R u57 Z2067 57),(R (R Z3978 u62 62) u126 126),(R u30 Z668 30)⟩,⟨Z982,Z2359,Z982,Z982⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u51 Z2819 51),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z453,Z1749,Z3550,Z453⟩,⟨(R Z728 u143 143),(R (R Z2166 u105 105) u122 122),(R (R Z4032 u62 62) u126 126),(R Z728 u143 143)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),Z2435,(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨Z1435,Z3052,Z1435,Z1435⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1512 30),(R u128 Z3298 128),(R u1 Z45 1)⟩,⟨Z526,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3690,Z526⟩,⟨Z779,Z2256,Z779,Z779⟩,⟨Z1197,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z1197,Z1197⟩⟩,⟨⟨(R u7 Z304 7),Z1568,Z3321,(R u7 Z304 7)⟩,⟨Z597,Z2025,Z3868,Z597⟩,⟨Z878,(R u101 Z2304 101),Z878,Z878⟩,⟨Z1223,(R Z2777 u62 62),Z1223,Z1223⟩⟩,⟨⟨Z386,(R u30 Z1620 30),Z3413,Z386⟩,⟨Z689,(R Z2086 u33 33),(R (R Z3997 u62 62) u126 126),Z689⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2382,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2862,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z459,Z1765,Z3604,Z459⟩,⟨(R u71 Z746 71),Z2185,Z4071,(R u71 Z746 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1439,(R u57 Z3117 57),Z1439,Z1439⟩⟩⟩,⟨⟨⟨Z158,(R (R u30 Z1526 30) u62 62),(R u128 Z3308 128),Z158⟩,⟨Z547,(R u37 Z1906 37),Z3706,Z547⟩,⟨Z790,Z2261,Z790,Z790⟩,⟨Z1201,(R u37 Z2703 37),Z1201,Z1201⟩⟩,⟨⟨(R u71 Z321 71),Z1577,Z3327,(R u71 Z321 71)⟩,⟨(R Z621 u5 5),Z2031,Z3942,(R Z621 u5 5)⟩,⟨(R u50 Z883 50),Z2330,(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2806,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z440,(R Z1653 u94 94),Z3430,Z440⟩,⟨(R u7 Z707 7),Z2126,Z4013,(R u7 Z707 7)⟩,⟨(R Z1022 u82 82),Z2392,(R Z1022 u82 82),(R Z1022 u82 82)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z479,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3632,Z479⟩,⟨Z764,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z4077 u62 62) u126 126),Z764⟩,⟨(R u7 Z1149 7),(R u128 Z2480 128),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u30 Z1457 30),Z3211,(R u30 Z1457 30),(R u30 Z1457 30)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1556,(R u128 (R Z3312 u126 126) 128),(R Z163 u3 3)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3753,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z799,Z2265,Z799,Z799⟩,⟨Z1206,Z2753,Z1206,Z1206⟩⟩,⟨⟨(R u7 Z339 7),Z1588,Z3353,(R u7 Z339 7)⟩,⟨(R (R Z647 u69 69) u73 73),Z2052,(R (R Z3958 u62 62) u126 126),(R (R Z647 u69 69) u73 73)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2342,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R u57 Z1254 57),(R u51 Z2811 51),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z447,(R u50 Z1728 50),Z3521,Z447⟩,⟨(R u7 Z720 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4019,(R u7 Z720 7)⟩,⟨(R u30 Z1087 30),Z2414,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1431,(R u57 Z2924 57),Z1431,Z1431⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z1831,Z3651,(R (R Z488 u66 66) u73 73)⟩,⟨Z770,(R (R Z2219 u105 105) u123 123),(R (R Z4151 u62 62) u126 126),Z770⟩,⟨Z1184,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z1184,Z1184⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u30 Z1505 30),(R u128 Z3295 128),(R u1 Z39 1)⟩,⟨(R u27 Z499 27),Z1868,Z3668,(R u27 Z499 27)⟩,⟨Z776,Z2252,Z776,Z776⟩,⟨Z1194,(R u51 Z2613 51),Z1194,Z1194⟩⟩,⟨⟨Z288,(R u27 Z1564 27),Z3318,Z288⟩,⟨Z593,(R u101 Z1941 101),Z3823,Z593⟩,⟨Z809,Z2276,Z809,Z809⟩,⟨Z1219,(R u50 Z2766 50),Z1219,Z1219⟩⟩,⟨⟨(R u7 Z344 7),(R Z1602 u91 91),Z3386,(R u7 Z344 7)⟩,⟨(R u30 Z671 30),(R u57 Z2070 57),Z3981,(R u30 Z671 30)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2362,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u94 94),Z2821,(R (R (R Z1335 u82 82) u89 89) u94 94),(R (R (R Z1335 u82 82) u89 89) u94 94)⟩⟩,⟨⟨Z454,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3551,Z454⟩,⟨(R u71 Z736 71),(R (R Z2167 u105 105) u122 122),Z4058,(R u71 Z736 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2450,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1436,(R u128 Z3097 128),Z1436,Z1436⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z1514 30),(R u128 Z3299 128),Z141⟩,⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R u101 Z1891 101),Z3691,(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨Z782,Z2257,Z782,Z782⟩,⟨Z1198,Z2692,Z1198,Z1198⟩⟩,⟨⟨(R u7 Z314 7),Z1569,Z3322,(R u7 Z314 7)⟩,⟨Z598,Z2027,Z3939,Z598⟩,⟨(R u50 Z879 50),(R u101 Z2311 101),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1224,Z2795,Z1224,Z1224⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3424,(R u1 Z389 1)⟩,⟨(R Z701 u94 94),Z2117,Z3999,(R Z701 u94 94)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2385,(R (R Z1017 u82 82) u83 83),(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),Z2863,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z460,(R u51 Z1773 51),Z3608,Z460⟩,⟨(R u71 Z749 71),Z2188,Z4072,(R u71 Z749 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1444 u91 91),(R u57 Z3118 57),(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩⟩,⟨⟨⟨Z159,Z1553,(R u128 Z3309 128),Z159⟩,⟨Z548,(R u37 Z1907 37),Z3742,Z548⟩,⟨Z796,Z2262,Z796,Z796⟩,⟨Z1202,(R u37 Z2710 37),Z1202,Z1202⟩⟩,⟨⟨(R u71 Z330 71),Z1581,Z3328,(R u71 Z330 71)⟩,⟨(R Z623 u5 5),(R Z2033 u39 39),Z3944,(R Z623 u5 5)⟩,⟨(R u50 Z884 50),Z2333,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u57 Z1245 57),(R u51 Z2807 51),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z441,Z1712,Z3446,Z441⟩,⟨(R u7 Z713 7),Z2135,Z4014,(R u7 Z713 7)⟩,⟨Z1027,Z2401,Z1027,Z1027⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z482,Z1818,Z3635,Z482⟩,⟨Z765,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4112 u62 62) u126 126),Z765⟩,⟨(R (R Z1177 u83 83) u85 85),Z2483,(R (R Z1177 u83 83) u85 85),(R (R Z1177 u83 83) u85 85)⟩,⟨(R Z1473 u157 157),Z3226,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1557,(R u128 (R Z3313 u126 126) 128),(R Z164 u3 3)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3754,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z800,Z2267,Z800,Z800⟩,⟨Z1209,(R u50 Z2754 50),Z1209,Z1209⟩⟩,⟨⟨(R u7 Z340 7),Z1589,Z3359,(R u7 Z340 7)⟩,⟨(R (R Z651 u69 69) u73 73),Z2054,Z3962,(R (R Z651 u69 69) u73 73)⟩,⟨Z970,Z2344,Z970,Z970⟩,⟨Z1288,(R u51 Z2813 51),Z1288,Z1288⟩⟩,⟨⟨Z450,(R u50 Z1729 50),Z3524,Z450⟩,⟨(R u7 Z722 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4026,(R u7 Z722 7)⟩,⟨(R u30 Z1091 30),Z2418,(R u30 Z1091 30),(R u30 Z1091 30)⟩,⟨Z1432,(R u57 Z2925 57),Z1432,Z1432⟩⟩,⟨⟨Z493,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3661,Z493⟩,⟨Z771,(R (R Z2220 u105 105) u123 123),(R (R Z4163 u62 62) u126 126),Z771⟩,⟨Z1187,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z1187,Z1187⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2294978 ok2294978)
