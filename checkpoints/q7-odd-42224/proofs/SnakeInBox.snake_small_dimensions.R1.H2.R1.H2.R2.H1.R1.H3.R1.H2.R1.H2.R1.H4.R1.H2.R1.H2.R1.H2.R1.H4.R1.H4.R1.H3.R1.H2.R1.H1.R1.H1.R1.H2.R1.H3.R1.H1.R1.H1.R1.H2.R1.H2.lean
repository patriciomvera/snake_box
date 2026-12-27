import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2479355 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 17046896766) (lf 2113570) (lf 2113570)) (lf 1433647) (lf 132506252353681) (lf 139104127590605)) (node (node (lf 5435957257) (lf 138551351017536) (lf 5435957257) (lf 5435957257)) (lf 64874877337622) (lf 16846151899) (lf 2007267)) (node (lf 2214846491) (lf 4362469408) (lf 1013431976714698912) (lf 2089087)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 62129453998121) (lf 3227973))) (node (node (node (lf 1237127) (lf 94569274638376) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 761925) (lf 110621361574202983892762670)) (node (node (lf 945853788618670227) (lf 125357748158536) (lf 945853788618670227) (lf 945853788618670227)) (lf 105565532897448) (lf 123709890863261) (lf 1040503)) (node (lf 12819095707) (lf 1859779) (lf 7315693667) (lf 9408965512754617893054)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 1925227) (lf 3211615))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672337) (lf 9076798002144061472918) (lf 62129856716849)) (node (node (lf 7896026205551422750854) (lf 16913129596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362592311) (lf 105785658223678075989245982) (lf 2056315)) (node (lf 123708011454623) (lf 1468220762757857351) (lf 4353927054535982596134) (lf 3162383)) (node (lf 1044936280432255142) (lf 14832738445) (lf 15772442795) (lf 1245319))) (node (node (node (lf 385055) (lf 117659958689846) (lf 385055) (lf 385055)) (lf 106114751766673) (lf 123709622395033) (lf 132506789224625)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 106115691372719) (lf 53332689952801) (lf 68727732019293)) (node (lf 6644097059) (lf 3837319128084159954952) (lf 7047274597) (lf 3211553)) (node (lf 128654538793122) (lf 53331750395921) (lf 68726792233005) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 12886179904) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 1728595) (lf 9298240007368016167116)) (node (node (lf 2951695242168969035784) (lf 1695939) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 105015642742935) (lf 1810525) (lf 2023651)) (node (lf 2080595991) (lf 106115691389089) (lf 6913040483) (lf 572024230805094462)) (node (lf 56628540137507) (lf 876623) (lf 128108608659625) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 152837887868951) (lf 139651399532616) (lf 152837887868951) (lf 152837887868951)) (lf 8187789354) (lf 1008927827197264028) (lf 8523800679)) (node (lf 14966841503) (lf 6778593349) (lf 130307497681093) (lf 3219847)) (node (lf 1384489) (lf 7315529805) (lf 7315742763) (lf 3342687))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 5973401673) (lf 508967238281003056)) (node (node (lf 101715631349897) (lf 125358687682646) (lf 101715631349897) (lf 101715631349897)) (lf 35738356211759) (lf 140202833862871) (lf 1024123)) (node (lf 106113677893777) (lf 7896134315035445444742) (lf 128108608413863) (lf 3293455)) (node (lf 1044936280432255112) (lf 663631) (lf 68727060930667) (lf 12214919222))) (node (node (node (lf 1302673) (lf 131953610063926) (lf 1302673) (lf 1302673)) (lf 132504104607913) (lf 123159866572952) (lf 1085498367919390896)) (node (node (lf 119857371898002) (lf 139653412798566) (lf 119857371898002) (lf 119857371898002)) (lf 140200686117023) (lf 436900846807679008) (lf 68727664902236)) (node (lf 335907) (lf 119311039013063) (lf 62129454243913) (lf 3211559)) (node (lf 7315234859) (lf 62128917192721) (lf 132507057873125) (lf 12215058486)))) (node (node (node (node (lf 1597587) (lf 1695900) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 14698602707) (lf 69826572574827)) (node (node (lf 10805715081) (lf 15436636262) (lf 10805715081) (lf 10805715081)) (lf 9076653869361651925142) (lf 6510321741) (lf 2056403)) (node (lf 6375596055) (lf 869299194305118384) (lf 6913024035) (lf 140204578693311)) (node (lf 10847144912193109418018) (lf 1679555) (lf 132506789388489) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 4353854988144777674774) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 106115557073053) (lf 69825498701915) (lf 7986798647)) (node (lf 53330676293649) (lf 112713432342661) (lf 1062977070778040516) (lf 3285391)) (node (lf 468400752277372936) (lf 14027432133) (lf 7181459499) (lf 3211631))) (node (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783085) (lf 5973401673) (lf 508966138500743216)) (node (node (lf 972865490711134344) (lf 139652339056726) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956063) (lf 122610245099679) (lf 1007723)) (node (lf 123705863905425) (lf 44535120453701) (lf 9076870068535266394310) (lf 3227927)) (node (lf 7181017131) (lf 1712335) (lf 68727060930661) (lf 1105999))) (node (node (node (lf 1695903) (lf 109964048269376) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 8255152219) (lf 974947)) (node (lf 121508719763613) (lf 1144019871287591070) (lf 123710025212065) (lf 139104664395965)) (node (lf 368681) (lf 128106595147913) (lf 57731273269289) (lf 3195179)) (node (lf 130304007577741) (lf 123709085556937) (lf 130307900350637) (lf 1245263)))) (node (node (node (node (lf 13221568645) (lf 15436316774) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 6241804357) (lf 69826438324327)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 106115288719529) (lf 139103322218715) (lf 1728691)) (node (lf 10805829783) (lf 869298094524989600) (lf 15369789603) (lf 1148555360443678910)) (node (lf 127005338443943) (lf 1925327) (lf 1080992019110461640) (lf 3178833))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 26941055115281) (lf 9076798002144061571270) (lf 9372022478413690945710)) (node (node (lf 118209782145171) (lf 15436734566) (lf 118209782145171) (lf 118209782145171)) (lf 105565801250972) (lf 69825364451415) (lf 17114783927)) (node (lf 106113677910173) (lf 918844288368394372) (lf 1892455) (lf 3178761)) (node (lf 128104447402121) (lf 14832738501) (lf 16846266603) (lf 3342703))) (node (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607919) (lf 6510288969) (lf 132507192074417)) (node (node (lf 972878685320454280) (lf 138553498501216) (lf 972878685320454280) (lf 972878685320454280)) (lf 8523341871) (lf 9371954918371161129118) (lf 16980599003)) (node (lf 319523) (lf 3246987285079943315464) (lf 9076870068535266164902) (lf 3244315)) (node (lf 129204227498147) (lf 1712209) (lf 68727060930605) (lf 15301927012))) (node (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (lf 1499191) (lf 14832853203) (lf 811091)) (node (lf 8117414157133615939724) (lf 35738289045536) (lf 123709622460577) (lf 1139548161054572732)) (node (lf 1315106069726691362) (lf 7969930299079227113608) (lf 7047258153) (lf 3244337)) (node (lf 1062946280693907596) (lf 132505178579089) (lf 132507057823917) (lf 15302066276))))) (node (node (node (node (node (lf 1106053) (lf 11275567144) (lf 1106053) (lf 1106053)) (lf 3288719403) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 3288604689) (lf 139650862661696) (lf 3288604689) (lf 3288604689)) (lf 105015777091763) (lf 14967070875) (lf 2007251)) (node (lf 2214846487) (lf 106115691421881) (lf 1013431976446263456) (lf 69827243663423)) (node (lf 56628003282983) (lf 647245) (lf 7047028777) (lf 3342661))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 50583441129540) (lf 132507192090855)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 101717040758936) (lf 139103322218653) (lf 974951)) (node (lf 14966579355) (lf 1613893) (lf 6778806341) (lf 3162371)) (node (lf 6715398561535624495238) (lf 1679437) (lf 7449976939) (lf 3244383))) (node (node (node (lf 6198790635083801870468) (lf 109962706092076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416572945) (lf 9076798001593970114710) (lf 62129722695761)) (node (node (lf 88520954929289) (lf 17046683727) (lf 88520954929289) (lf 88520954929289)) (lf 4362592303) (lf 123710025195735) (lf 8523849851)) (node (lf 88521223381137) (lf 1468229558850879559) (lf 4353900032388126785574) (lf 3211535)) (node (lf 1044931881915957384) (lf 15906480269) (lf 9224444023324234498218) (lf 1278087))) (node (node (node (lf 647199) (lf 123157516910646) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 123159866687688) (lf 1085498367919587536)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372703) (lf 436900847076180048) (lf 68727664902236)) (node (lf 11476983971) (lf 114912455614661) (lf 57731273498697) (lf 3244321)) (node (lf 1417261) (lf 62128917192777) (lf 110016382146554406048989228) (lf 1278104)))) (node (node (node (node (lf 1204359) (lf 1597596) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 712787) (lf 8855504637150434525356)) (node (node (lf 10805715085) (lf 14362894422) (lf 10805715085) (lf 10805715085)) (lf 135801968320663) (lf 6510321755) (lf 2023635)) (node (lf 4228112411) (lf 106115557171361) (lf 7181475939) (lf 572024230804963390)) (node (lf 56628540203047) (lf 876635) (lf 132506789404873) (lf 3342663))) (node (node (node (lf 145138219352073) (lf 11274936360) (lf 145138219352073) (lf 145138219352073)) (lf 1450033) (lf 4353854988144777773126) (lf 132507192058031)) (node (node (lf 87421443301523) (lf 14362001487) (lf 87421443301523) (lf 87421443301523)) (lf 8187789338) (lf 1135028616763637916) (lf 8523800663)) (node (lf 8191210140627843104918) (lf 6778626117) (lf 130307766132933) (lf 3227907)) (node (lf 3288670247) (lf 6241755205) (lf 7449960547) (lf 3178861))) (node (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (lf 91880723694654925561987088) (lf 729175) (lf 4169459615997977296944)) (node (node (lf 119307817394313) (lf 126458199326806) (lf 119307817394313) (lf 119307817394313)) (lf 35738356211743) (lf 123710025162911) (lf 8523833451)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 127008828350631) (lf 3326223)) (node (lf 1400875) (lf 647239) (lf 62129722712109) (lf 12886007872))) (node (node (node (lf 1433745) (lf 138550679928886) (lf 1433745) (lf 1433745)) (lf 132503030800529) (lf 1794139) (lf 1085498367650955440)) (node (node (lf 103914654638235) (lf 138554572243056) (lf 103914654638235) (lf 103914654638235)) (lf 140200551833775) (lf 436899747296051232) (lf 8389492828)) (node (lf 368675) (lf 114912455614601) (lf 62129454243881) (lf 3227943)) (node (lf 7315267629) (lf 101553310987325458780586000) (lf 139104396091627) (lf 12886147136)))) (node (node (node (node (lf 1597603) (lf 14362574934) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 14430134419) (lf 69826572574823)) (node (node (lf 11879456905) (lf 16107724912) (lf 11879456905) (lf 11879456905)) (lf 9076626847213796245654) (lf 8389402717) (lf 2056371)) (node (lf 6375858207) (lf 869299194305118368) (lf 7181459491) (lf 140204310388927)) (node (lf 100616656707747) (lf 1794253) (lf 132506789388457) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 15301640271) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472877) (lf 69825498701911) (lf 7986667575)) (node (lf 1297071879269629968) (lf 125907571875973) (lf 1099005867797004484) (lf 3293443)) (node (lf 97318121824393) (lf 14832771277) (lf 4501501009324950700074) (lf 3244399))) (node (node (node (lf 112711552868493) (lf 138550008840236) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 6510288969) (lf 132507192107217)) (node (node (lf 972878685320454294) (lf 125359358771296) (lf 972878685320454294) (lf 972878685320454294)) (lf 4228309039) (lf 140202699612319) (lf 1007707)) (node (lf 123708011454617) (lf 44535120453641) (lf 9076870068535266394278) (lf 3277079)) (node (lf 10994736874783114616866) (lf 1695943) (lf 62129722662989) (lf 1695879))) (node (node (node (lf 1695919) (lf 12885549120) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 6241869851) (lf 974931)) (node (lf 846764701413228684) (lf 1144019320927797406) (lf 123710025179345) (lf 139104127525053)) (node (lf 6778363945) (lf 119311039013061) (lf 7584161893) (lf 3244331)) (node (lf 130304812884109) (lf 132505178579145) (lf 139104127639725) (lf 1695896)))) (node (node (node (node (lf 13221601413) (lf 16107405424) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 761939) (lf 69826438291503)) (node (node (lf 14027202705) (lf 13893173320) (lf 14027202705) (lf 14027202705)) (lf 106115288719513) (lf 123709890977949) (lf 9224480056518695862450)) (node (lf 12819112095) (lf 1614019) (lf 15772475619) (lf 1148555360443547838)) (node (lf 127005875314855) (lf 1794243) (lf 1049465172316979368) (lf 3211601))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672361) (lf 8191327264458147414166) (lf 1974385)) (node (node (lf 118209782210711) (lf 16107044943) (lf 118209782210711) (lf 118209782210711)) (lf 138551351550108) (lf 69825364418591) (lf 16577781975)) (node (lf 123705863954589) (lf 1026932878448541828) (lf 61029808365639) (lf 3211529)) (node (lf 128104984289417) (lf 15906480325) (lf 15906726059) (lf 3252619))) (node (node (node (lf 253969) (lf 109963377180726) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 123709622509769) (lf 132507191877809)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 9371950412022486253726) (lf 17114816747)) (node (lf 352291) (lf 3837283095438648967176) (lf 9076870067985174806694) (lf 3277083)) (node (lf 95669055742114) (lf 53331750395977) (lf 62129722466349) (lf 15436144742))) (node (node (node (lf 5435957261) (lf 125357211287616) (lf 5435957261) (lf 5435957261)) (lf 34638307581975) (lf 16846135515) (lf 67078128943186)) (node (lf 990895282651873420) (lf 4362584112) (lf 1013431976714764496) (lf 1139548160517701820)) (node (lf 1368103) (lf 8560226109437932765320) (lf 57731139051561) (lf 3350935)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 139104396091597) (lf 15436284006))))) (node (node (node (node (node (lf 1204357) (lf 11544002604) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 8855378520966094717072) (lf 130307497500845)) (node (node (lf 5436088337) (lf 13423370312) (lf 5436088337) (lf 5436088337)) (lf 105015777091751) (lf 14698569883) (lf 2007219)) (node (lf 4228128799) (lf 106115691421873) (lf 1013430876934635680) (lf 69826438225983)) (node (lf 56628540153895) (lf 745549) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 1761367) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 105565532782744) (lf 139103053652125) (lf 974935)) (node (lf 12819095703) (lf 5167980613) (lf 7315693637) (lf 3187075)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 7315742819) (lf 3277151))) (node (node (node (lf 7379382255801213173892) (lf 11543371820) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446953) (lf 1777753) (lf 62129722695729)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 4362592287) (lf 140202833862875) (lf 8389615723)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 4353927054535982366758) (lf 3244303)) (node (lf 1044936279962468488) (lf 8707854109071898083468) (lf 1941613) (lf 11275395112))) (node (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 123159866687640) (lf 1085498367919587504)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117047) (lf 3579091739248066953248) (lf 8389607532)) (node (lf 15235080355) (lf 128106595147973) (lf 57731273498665) (lf 3326241)) (node (lf 3288703019) (lf 53331750363153) (lf 110016824881924623630434348) (lf 11275534376)))) (node (node (node (node (lf 1335431) (lf 13423050824) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 745555) (lf 1957999)) (node (node (lf 11879456909) (lf 15033983072) (lf 11879456909) (lf 11879456909)) (lf 7010591510958326464662) (lf 68725987057755) (lf 2023603)) (node (lf 6375596059) (lf 106115557105825) (lf 6778806307) (lf 572024230268092478)) (node (lf 10846928735012546469922) (lf 1486246157188972620) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 145140366835721) (lf 13892911144) (lf 145140366835721) (lf 145140366835721)) (lf 35737416622125) (lf 4353854988144777773078) (lf 140203907735727)) (node (node (lf 100615582834835) (lf 14362992726) (lf 100615582834835) (lf 100615582834835)) (lf 8187625498) (lf 1826911) (lf 8523800631)) (node (lf 1318945) (lf 1459221259950293061) (lf 9003074085041039229124) (lf 3252619)) (node (lf 2751782921) (lf 7315497029) (lf 8255299691) (lf 3195245))) (node (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 91882494582086001678942224) (lf 53332287348809) (lf 508967238280806448)) (node (node (lf 119309428072601) (lf 131955757547606) (lf 119309428072601) (lf 119309428072601)) (lf 69823350956087) (lf 140202833862815) (lf 8523833435)) (node (lf 123708011454621) (lf 8486466157489704943750) (lf 131407143297191) (lf 3162391)) (node (lf 3154485291) (lf 778319) (lf 68726792478821) (lf 1597575))) (node (node (node (lf 1695889) (lf 139650191573046) (lf 1695889) (lf 1695889)) (lf 132504104607889) (lf 6376104027) (lf 1085497268139327664)) (node (node (lf 121506572230797) (lf 139654083887216) (lf 121506572230797) (lf 121506572230797)) (lf 140200551833759) (lf 123710025212121) (lf 139105067180221)) (node (lf 6778363939) (lf 128107668906183) (lf 7047274569) (lf 3309863)) (node (lf 486415151055323148) (lf 101553901283135817486237712) (lf 132507057873069) (lf 1597592)))) (node (node (node (node (lf 873787397950718084) (lf 15033663584) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 14698569875) (lf 62129856897071)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651826838) (lf 68725987057741) (lf 1859795)) (node (lf 3468267126628559306774) (lf 869299194305052832) (lf 15504023779) (lf 140203773386943)) (node (lf 127004935774371) (lf 1925325) (lf 128108474212521) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446959) (lf 122610110881943) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 15302516836) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472861) (lf 53332690001951) (lf 17114783975)) (node (lf 1297089471455674384) (lf 125907840311429) (lf 1099008066820260036) (lf 3326211)) (node (lf 128104984289447) (lf 15906513101) (lf 16040960235) (lf 3285391))) (node (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783081) (lf 794713) (lf 132507192107185)) (node (node (lf 972878684850667656) (lf 126458870415456) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228309023) (lf 140202699579551) (lf 17114833147)) (node (lf 123708011454609) (lf 57729796874309) (lf 8781695141208057757862) (lf 3326231)) (node (lf 96218878664867) (lf 1827023) (lf 62129722662957) (lf 14362402902))) (node (node (node (lf 927837191354318982) (lf 13893107776) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 6376087579) (lf 1007715)) (node (lf 990879889489084556) (lf 1581121) (lf 123710025179297) (lf 1139548161054703836)) (node (lf 827433) (lf 128107668906181) (lf 62129454227497) (lf 3309867)) (node (lf 846773498580123788) (lf 114912724066449) (lf 139104396091621) (lf 14362542166)))) (node (node (node (node (lf 107761535877253) (lf 16912711804) (lf 107761535877253) (lf 107761535877253)) (lf 16040468655) (lf 680005) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 117661166649416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107875993) (lf 139103053766813) (lf 16980549861)) (node (lf 14966595743) (lf 1630403) (lf 15504007331) (lf 1148555359906676926)) (node (lf 100617059360931) (lf 1925315) (lf 1080992019110232232) (lf 3244369))) (node (node (node (lf 110511187435657) (lf 100067101294636) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 9076798002144061571222) (lf 62129856946257)) (node (node (lf 6715326495144419672198) (lf 16107823216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 138551150084252) (lf 105784551419033653416149022) (lf 16577781943)) (node (lf 106113677910169) (lf 1630279) (lf 61029808136231) (lf 3227913)) (node (lf 128105521160329) (lf 13758931085) (lf 16846282987) (lf 3187075))) (node (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 97318390276241) (lf 123709622509721) (lf 132507057856721)) (node (node (lf 155037179559963) (lf 126459138850916) (lf 155037179559963) (lf 155037179559963)) (lf 69823216672815) (lf 1843297) (lf 17114816731)) (node (lf 811043) (lf 3837319124235667931144) (lf 1908841) (lf 3326235)) (node (lf 1053937981860438178) (lf 62127843418185) (lf 68726792429645) (lf 16107233392))) (node (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (lf 64875347238950) (lf 14832853147) (lf 2023669)) (node (lf 990895282853224588) (lf 4362584096) (lf 8302034753247350751392) (lf 9335178535360133824700)) (node (lf 30239321546787) (lf 8560262138234951729288) (lf 7584161865) (lf 3178821)) (node (lf 1062952877763674252) (lf 123709085524113) (lf 139104396091565) (lf 16107372656))))) (node (node (node (node (node (lf 1335429) (lf 12215091254) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 8855446076609906966672) (lf 139104127393965)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 100617327796375) (lf 9224371956933029675162) (lf 2056439)) (node (lf 6375612447) (lf 106115691421857) (lf 1859683) (lf 572024230805094494)) (node (lf 30239724199971) (lf 745551) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 152835740385303) (lf 138551887888456) (lf 152835740385303) (lf 152835740385303)) (lf 4161093658) (lf 1135030266232520908) (lf 974903)) (node (lf 14966579351) (lf 55530505183301) (lf 486445941139456068) (lf 3195139)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 8255283307) (lf 3318163))) (node (node (node (lf 7379454313395251101828) (lf 13892943916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695639569) (lf 6510288983) (lf 508967238281003088)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 8523358271) (lf 123710025195679) (lf 8389615707)) (node (lf 123705863938201) (lf 127008023060679) (lf 4353927053985891008550) (lf 3260687)) (node (lf 8560118009301034123400) (lf 1695823) (lf 62129722712165) (lf 11543830572))) (node (node (node (lf 1216014783430770704) (lf 126456051843126) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106114751733905) (lf 119311374549144) (lf 8892402629997261095088)) (node (node (lf 119857371906203) (lf 138553901154406) (lf 119857371906203) (lf 119857371906203)) (lf 140200686117039) (lf 436900847076180000) (lf 8389607516)) (node (lf 1017911383730471075) (lf 110514274869385) (lf 7584161895) (lf 3178789)) (node (lf 59926672416811) (lf 62127843385361) (lf 110016824868412175078228012) (lf 11543969836)))) (node (node (node (node (lf 1335443) (lf 1278031) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 6107619411) (lf 62129856929895)) (node (node (lf 14026940557) (lf 15302418532) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651925158) (lf 8389369947) (lf 2056419)) (node (lf 4228112407) (lf 7121298999747529801888) (lf 7181492323) (lf 572022031244836926)) (node (lf 10847144907794660253730) (lf 1695949) (lf 128108608430249) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 117659019165736) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688749) (lf 4353827965996922093590) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 15033172047) (lf 118207768879251) (lf 118207768879251)) (lf 67074370387994) (lf 53332690034775) (lf 7986798679)) (node (lf 53330676293663) (lf 125907840344261) (lf 1099008067021611234) (lf 3260675)) (node (lf 3288670217) (lf 7315628109) (lf 7449960491) (lf 3309933))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526761) (lf 6510288983) (lf 508967238012370992)) (node (node (lf 828750302635278472) (lf 138552827412566) (lf 828750302635278472) (lf 828750302635278472)) (lf 69823350956079) (lf 140202699612375) (lf 1040507)) (node (lf 106113677861009) (lf 1646665) (lf 135805189808295) (lf 3211543)) (node (lf 3020251171) (lf 909391) (lf 68726792478765) (lf 13422878792))) (node (node (node (lf 1433759) (lf 13087801408) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 6241869907) (lf 1007735)) (node (node (lf 121506840682637) (lf 139654889193596) (lf 121506840682637) (lf 121506840682637)) (lf 864796144030826654) (lf 123710025212113) (lf 139104664527069)) (node (lf 827427) (lf 119310502125705) (lf 7047274537) (lf 3326247)) (node (lf 103915728511147) (lf 101553901350691461298487312) (lf 139104127639781) (lf 13423018056)))) (node (node (node (node (lf 9463472261) (lf 15302099044) (lf 9463472261) (lf 9463472261)) (lf 11879702699) (lf 981902380672499858) (lf 69826572574767)) (node (node (lf 11879587985) (lf 17047249022) (lf 11879587985) (lf 11879587985)) (lf 9076653868811560468630) (lf 8389369933) (lf 1859763)) (node (lf 10805829787) (lf 869299194036617376) (lf 15772459235) (lf 1148555360443678942)) (node (lf 100617059377319) (lf 1794255) (lf 132506789159081) (lf 3342667))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605737) (lf 122609976533143) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 15435874383) (lf 100615985488019) (lf 100615985488019)) (lf 139100905906333) (lf 69825498701855) (lf 17114783959)) (node (lf 88521357631641) (lf 1026932878649893058) (lf 1099008067021611204) (lf 3350935)) (node (lf 101716168335497) (lf 14027432077) (lf 15906726115) (lf 3309935))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 729161) (lf 132507192074449)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523341879) (lf 8265145767599913156766) (lf 16980599019)) (node (lf 1335331) (lf 3837319128084159971396) (lf 9076843046387410583718) (lf 3195163)) (node (lf 129204361732267) (lf 1958095) (lf 68727060930637) (lf 15033491552))) (node (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 100067571941522) (lf 14967087323) (lf 1007699)) (node (lf 990895282853224602) (lf 35738356162593) (lf 123709890961617) (lf 1139548161054703804)) (node (lf 827437) (lf 8560262142083443769540) (lf 7047258185) (lf 3178801)) (node (lf 1062952877965025450) (lf 132506252353741) (lf 132507057823949) (lf 15033630816)))) (node (node (node (node (lf 1122439) (lf 17046929534) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 761945) (lf 110621361578709332567638062)) (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 106115288604825) (lf 139103322218701) (lf 2023543)) (node (lf 10671579287) (lf 1728707) (lf 1876069) (lf 1148553160883421374)) (node (lf 127005875298467) (lf 1925339) (lf 1080992018976014504) (lf 3342673))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 9076770979996205891734) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 16912449615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564735) (lf 105785658228184424664121374) (lf 16577650871)) (node (lf 123705863954585) (lf 56630687899719) (lf 4353927054535982596166) (lf 3326217)) (node (lf 828759099802173576) (lf 15906611405) (lf 16040943787) (lf 3219847))) (node (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 132503030833321) (lf 119311441666201) (lf 132507057660081)) (node (node (lf 87421711769747) (lf 131956697071716) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 53332690051105) (lf 2072701)) (node (lf 2886000675) (lf 3837319128084159971336) (lf 62129454243941) (lf 3178785)) (node (lf 128654538801323) (lf 62128917192781) (lf 68726792429613) (lf 16912539772))) (node (node (node (lf 3288473609) (lf 131954281152576) (lf 3288473609) (lf 3288473609)) (lf 64875347238934) (lf 14967070931) (lf 2056437)) (node (lf 1302559) (lf 35738289045536) (lf 1013431976714764448) (lf 1139544861982818492)) (node (lf 56627600613411) (lf 8560262142083443769480) (lf 7584161833) (lf 3195205)) (node (lf 1062952877965025420) (lf 132505178546321) (lf 132507057627309) (lf 16912679036))))))
set_option maxRecDepth 524288 in
private def p2479355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ee36782a8937318b412b866a936f05140a38878936b1ab416b827e9367054c18c46fb8df619fc37f49a388c2268a4d8c255061e08940e349af8c26191a4d6c68f0df926ae1a3844293531e3c1c649a789921adc38d49a585ae220a4d1c14701a12686259870a933f19f437c499d8dae266e36c83a093330fec2308504932f165c0e449958626264e17382e900e926460cb8074931f097c0e4498d8c0614ba4c5c25f0bfa19b24c4c6b905da0a424c3c3bb07721bd24c2c19b0389260e36a86f4930318a438c497f8daa1a7437a497d8ea61e263da878892f70d1c35d843e8bbf177c37249798d921b9a4bbc54d0e4125d60c98273052525ce17286b90e3125c600a831b063a0df24b7c6a704f925b60cb896592ca0b844b5c68d052925a610d8967823601d24b2c2e10519258e12a807492c317f437b495f8d6e10f24aec3470aad256e3a787578f7e1d5a4acc95904b6097c43f4959907e09a4428477183a61dc43b449578d3a180c37b47718f7e1dc24aac29f04b606fa4a9c87b02a6234a4a8c2690cc9253e41488a10b2622924a6c2690cd51d363be87bd0e99252e16b870a9293019c1c687430f7e1e3a4a3c6d50ded250616682fa9277036c15549378a2a16242a94729823e027c05e45e5830a15020b6c5e502da18a4451862d127621c44a489411052157431d89470e360afc3e7889b11321ca417d885b04560bb449b49478c52228c31d88990d72251a4a4c941105205b431686290bca24ec43888a30c76226414e894790b60b04394494582a201d2394c6b10e5209fc13e82fb05fa040c0c58189047a24c24a0c16d0c52179449ec56f114524ee2ae88a30f9e226c49d856f105124ee134829f127223fc49e8316924f102433d490f8cb2195429748ff84d204f418b474b8d620a0239bc78b0e5b019c39b874a8e531ac413f82fd0206243a2f2c5e5114e05b431488a3124e18b430688ff0e5a0afc42d863b0f9e226c49d82e900ea01dc358889904fe09f40c2818b0312000441487270b261ca445087430f0a1424033853f014a0d02396c16d11fe1964493885b0bca229c31488a30d6218b4306863b11321b24396887105821b9413f82a905fa040c0f4890e8e5b1f3c44d872d0fde04f449ec14f00e91cb636487cf1136226418b872d10520a7c3f7472d8d6206140b8816904fa0a042a0810f05a6028c28780010e4e1cac394872d0e861dcc03381d300ee0ab403a80db025524460b181a691ff249c42d85e5114e05b431488a30d621894316863b0d9223fc33e86890d6e24f443882c104fe0aa415586e5021207a4488493d913a1f3c44d8941127a250e0a0815500e9250644f893f89261b9a49ec89b110a102c406867b0a12228429785f70ca60e8424d850091ff1794453892710b605b431488a30d6218b431d871b057e24ec49e88ff105124f644d87cf0fde24e614f893892770afc364885b0d62226443882ef01fe243c15486e503ce0bea49cc2e904d224de03a803b039124d635888fe926709ac01d81c6924f1794453816d0c5a1ae438d82e510e21b2444d87cf05da01d415f82a90dca0bec0e581e5124d24a62008500924f17141158843101a013c0fc45e582da18b43e7889b125219f434e871b1142179442d82ed00ea249c0ba81771052210c406826b1243013c15b81fe8bcb24a433e871b0d3a22840b6862911461a8c15f86830f9e226c442834b0c76179444e8921088517962b086a30a120afc36f844b081609f433d81891266169c0bb85250002108c39183af0e4a1eac2f249339132149c19580010e561cb43c886d10da60e32498c00100ce1c9c3df8742925f0004496c72d0e5524a60b686251136221449386f511fa2032493c5fd0bea249c42149258822110a490c0a304fd24262fa852e82db05b4453890910861c5c35c871d0cfa2484492892910e20afc44d86f505f608ac33483b3080624ae034806b05dd24960b688a71212210c49289298bea249e0bb88a0924b1c5c33e816d114e248448486f70dea248e25182b892431c5c35a88a30d72216c38e82bf0d3e1f3c44d82e905ce01d413e827f030a028c41487ef123f0a7c0a789078076033a255c39f095505b638b871d057e1a2c3e7889b110a05b443882e905ce01d413686c905520aac37286e70396036c2e284890cd2241c24383f9074124762e286e4923708ac17d43ab880209ac335416d91321c5c38e82bf0d6a228c484884302da228417d822b046e20a42c989150cc905b62ef85090ac2149c37286eb02da1b1436383ab12330e343cb891780021cdc39a4909921217f445389158b8a244e36486e492131c5c35c885b03c61ad445186b7113a1c7415f869f0c76226448482e710e2243c052827e92131c5c35a88a30cfa1ae442d81e30e3a0afc35b869f0c761f3c44d890900ea03fc174887112232264487c27d05f60bf40c2818b121b020c485c067049a1dde3a087bd0eed242642d889d057e01a413286651216229c364890892171bdc15982ee921309f40c288290b262284284840b0cf5241e31285c30d121c5a482c5610af2228c0cd8828920716340cd81c692030ca4211439d873a005247fc18504f923f624e84a5074123ee0c586150a8123e605282cb04fd23de433856710d123d647a88dd0ace237a47ac5730ac22392479c8650ae621a2478c23f05f5) (ReplayFast.packedGroup 6 0x33a58fcb29163e2c8443c8b2d0fd52ca65948808966b14640b34b298d922c7c53d8b2910e62ccc4414b298f9621d45948a9896671a845958a7496631a3c2a94b2f81720a423decb21136e2022391c00102f21c8c3de8766965b2cb44bc88731657125c247841b16552cb634f86a10d4a1a8c441887710fa02d422e84c912be10ec34c869112ef25dc14b4b2b8d9219ec372815d0b4a2462594c2bf009e24ec07a4b1f90ae21cc395c6c90d4e25e420d872b0cf51e5e2498a748e6b099412980748e570574000872b0f761d6439a877b0f2e1b242478497163e0e3416a85b1164f03741564b25814605ec140441f883e25e2055c0ab082a0282591c1d902cd2c862498978963f1b2413f82a90556056c084892d81ba000449687588f1f0e3430e878f0f7e1ec258ec3b90a692c6e22587f496331afc05d8290962f1ae42668989162b1a4c38d447b88f611dc38d4b138042008c3f086b9052d2c462de871b032e2c3e349828e961b18b43344b0b816a10ea584c7e502ea1fe2583c17511bd2c1601a80ce93ff0cf44ff4b038c521992580c7210c1a191a3a0c74100cd2bfe271835108552bf628a86bb0ab52bee22b8455113d2be603381330e831d043de875e95ef1aec49b4af58bf214da579c06b00d20bca0dec1bd06f111063178718887710ec345844095e305ec13e4aef8d760d1c2204aed87aa0f442814aeb8146034a3a3c7b50e8d2ba61f482470c9d274e31489d314ad286e3508a1a95cf11543fb4ae582f6070a571c26315c30ac418a4adf88aa112c4634add8d4a1a9c4304adb853e072256cc5ff0cd10cee18d833a95af162c314866a95ab2084569c17510992b460968314959f18942f68668959b0a7c18c4acb8816112c2114ac98ba21baa563c12501412b1633b86e2958702bc21e4a5f82f6297a560c5c509121baa298c5150a612afe05189bc93230a4414780b113212af605a80d29577159c2be88a295730afc306870894231a845084ab78d3210f24b1c313063204944b14ab585c60b8403a4ab386460dda558c3d707aa217c41688b90e3a2abe15f8934955b05dc0b88832955705c44114aa982e220a2553c6910e2d24f649e85830ada20d249ec93d10512a963e285830f9d2a8e0b8882495430f5c1ea871c953f05c43f24a9d84ce258a2dec6b90e3a1c6c1eb86930b7a0a3c0cd863495370a240df4a9985d60bb403a4a9787fa140a54ac0b501ad2a4e02080d8952300ec06c4a8f88160cfc2174a8d8076027238fc1770ff11c7638f86870e3912ae1ca84aa951719f438b4a898042007c067493985ce24e2543c6e7150b19dc21145378a6e1a042984a83881610ba540c3e30ca129fe0cc86330aa529f62c8852c94f712244bc4a798082118a53bc039038929d636186e694e7145452b4a7184d20c5a537c0a3095a10f2536c5150a2e18e20eec5bf03b929ae1358a69807e071a533c40f095e10aa532c6c30e15298e027814301f929863de872300011e063dd878094bf0afc13e4a5d840a09f252dc041038d296619184228e7b1eec39e4a578d6a18a42a84a558ad20cfc1ab4a538d0e19f42fd86f492db0a644b64a51887e110420884d8949f096c1884a4d8f2e0e32525c699052129261f2835e92cf0a4c148822512cd291e33e868306df10f41b78442948b1a542ad4a4380820df2520c569147e150c29f81890c1e246251fc50f0a22246251dc027147528661948a18947b0f8c1b04a3b82f606c251cc33f0a8528de130825100e91dde214835e8497092c3bb8066946b08fc18047438e86019a519c5090a7d28c60ba883a945f08dc1804a2d824603a2515c05703f91bfe30086fe94530b0413e4a27842e077a512c19b051d288e1de8534944316142974a1f87c613aa50ec0b90525286e353886c8f231e441c64a198a12149a50bc6910d0e285605a843e942702d41484a118d4623a2502c68f0cfe26762ca852e91fb162429746ff865e14b2376c6d5112e23144ce86d90dae1a4c34786870cfe207c40088fd141e220c37686ff056e21545098a1111da08fc0b882fb107605dc15f82c111c621b429a829d077a0a4407a80ad14092846347867f02e2284441d4a138d1e19fc0968301046e08fc41d88ed142305dc47185930a5d1bb636a88970dae231447e899d0bf61bb41e1860711da03f442a823f025a0c02507c2b5028a1bec1e180fc941b09a433640c3818606fa3c9c193051d1cc61c687310f25282e02b81fe94130604169827c940f087c0b181e0940b047c0744a03866614ca500c1c50a5e14cc1dd80190671251609f894493ff16041f1835e93fb02d414949fb8a2a1aec1a385870aad27e62ec89129337266c37b83b9133927de0a78267053e0c5a4fac5d10dc927ce08e89f1812e01d24f7c0b3087927b634e85150bde14ba4f5c62513d317ac33149e78c46146c2a849e58986278e208843893c302c403a49df825a0bf24eec2cd0e15276e24486e693b3095c03a49d78d861b8a4eac6290336154a4e9c68f0e31260636a898093a309b412c8074939f0ffc03a478d812e087403a47258e4a1e341c649cd816a0d1c21f49cb8c2612cc38649c98f7e1c9a4e3c3e90ca127161a6858f0691270e36186e493371bec37c85eb0bf6266a4e0c5a30b56149a4dfc123090613624dec40b08591c3e1ae808106ad1c36387866f0e19)) (q (ReplayFast.packedGroup 6 0x2da65b4817118031f9c15b87e296d31fcc6008b6917fd2d9e36c86d70fe600245b34c018d3a2c225ffc1710fcd2ff634e85f50de92e065fc8b8097f717f43038bf697f317d43008bf7917a004c004801100292e0646f88b50bf6004c0048b8097c317f45f04bf58d4a26f25f9c8510bea21325f8c81b0bea205a5f7c23b048a20fa5f6c2df05ba1d0a5f5c24506012d9e3f986d70db22d9a5f4c2c717cf091417d4bdf848a2f7c5e98b9506012f7e162812f17bd2f9624584e697c70f241e7864e97c3180c46f4bdf848a0bfa5eec31f06421a6a5edc89106592f661ef849109c52f5e3938768973b1aec2c38b9c97ab0b1417e4bd384620b0c17d4bd190aa238c5e7c6030d3a1bf25dbc6cf02222eda5e6c105020e1c2a5e5c3cf079a1c1a5e4c6cf096e2eda5e3c6cf05b2185c38449ad935a14d25dfc82d177d2f1630685529787171437a45d38ba61e425e0c2c70e152efe004801300221ed25dec2c7173d2ebe1598bae97770afc1874bb98c261aa43834bb785b61c2a53ec32f14f92ed619785870a592ece36b85ef0df92ec607480f4975f0c6418982e3146d2eb6051829696ff21d45bf4b6580122d92569c17115a52eae19e860d0aa12ea616782d10e651e661f687250f312e9e36782c713412e962da863490b3217c0098009002221625d1c6cf13412e86464817310912e7e3678b38973b0d1c28a89fb0aa2089c31b85b50a5d2e6e10e86349733122c2488a4c972f0b1c17d4b9582622e4e0b4893087b70f941ed8b8497231454328864f0b8a1834296855106462e3e19e835693431aac4d04b398d522ce25c6c7330f0e0d0a5c5c2b3171317f437d4b878b8a1bea5c2c4b1096e2522522ca4508852e0e42388510bf62dbe0048b6e970300443df4b7f80260044004884096fb1ab40c0827c96e3019c3db861c96d32dc45b44b7b87be25225bcc43b087a0094208841300260c7a5bbc4ad067a10ea5bac5af16e700043ba81d296e31be437d86d70db2181c0044b6f8022004c3d6495b81ba256c0544b6d8d2a10e25b5c5c50ca12da637c86fb0dae1b643038b67802600443f64b65802600443e144bd8f4a12f25b1c4ad0e352d8623a892c96bf0f2c39b834496bb14cc29783bb06712d6e034827096b31ab413e4b578d6a18bc2a84b4d905624c204fc11f013e0302520c8af1261287e11a85c9129106de0bd8281014603440db80d28f531b0c53282fd05f61b9c083846d097a020c39687a893db1dec49849c584b60a7c18749a99162113c456491188b21fba44bc43b087a1aec1a5489580620272449c50b0cf52246286867a911f20cc2e88836911b05d440b45558aaa1a242ac488b8d622902444c58913d9221e22c8a1e802b1f7400a48858fae221a437c7df11091fb63e087ec90b31f2442c48418f9621ba413c7d51081202e3ed88268f871f0c40547bf8fb21efa3ddc7e10f751ed63e287b48f5b1f1c3d647a78f9e1e9a3e9c3d313890e863e983a08ef71f443bd431d804a0c723e6c02312210d361e9834c86930f4c1a4434b87a60d2a3cac7d30f290d161e5834486870f2c1a1434187960d021d0c7cd0741004e00983a0801300241d0401180220e8200ac8930029221e4468014910b225400a47ed8fda005242cc859002921be43780149083222c00a482791220052405c80b00291efe44780148f77225c00a47b5904e00523d6c84100291e9e44280148f2b222400a477b910e00521cdc39b00290c7618e8014863f0c7c00a43918722005218dc31b00290c8619080148edf1dec3b747658ef61d923aec77b0eb91d563bd87548e7f1dec39f438d8f4e0e32033c7a700cd00063d380008e5f1ed4397476b8f761daa3a8c7bb0ea11e1e3dd87868eff1efc4d447278f7e1c9a3a4c7bf0f591d163df877e871b1e541c640678e92019a399c74500cd000639980008e5f1cbc0004a41864a290257fc44d15fd258e010896293230a744c84a018012280258fc6b311f11e3e1e7878e93370c6c4cd4b1785da2c5a507c4a5141d23ee35888fa91ff0a7c47f4a6b8b2e29aa53fc6b514fd14c62c48530938b0c744e2498f8b26263a482c5771209187e1e7861e87db0f241f6461d879e1872310c3cf0c4113061e684c0897b0f3425e44bf879a12fa1f5c3c907d50fbe1e483ee94db0f5c536478d87ae1e324f9c3d513e50ce618d8338808f007c0234043803e010a022c01f008910161e8840488070f44201440787a2101a05fc021017d030601080c0817b008405e4911843e24420d2c023034918d61eb86348347008c0d141a78046069a26cc3d509b1105e18f8416866f0c6c19b463787ae18da26dc3d509b5135e1ea84d6869b0c741a64349863a0d2231cc3d70c710d2e18e834a83bb088c0ee49bf87aa26fa394c0210e511ef63de8b1f16992d561fe807496a714242a04b5185ca0c5a5a7c4c909fd2d36407872b1666201c40f82e5062e0a6c3f14b4b8d760d1c2a84a43868e290a3a3c74700cd2d2605489c9800227243a74b47810a193a5a2c6890cfa14d2393c72700012d0e2568a649683013c07e4b3f806206fa59ec6c316592cee2e281f69673184c3844b1f8f7a0ac458f83148af315e42bf88de966f07640fb4b2d89261b8a58fc7bd056229ec15f86c9127724ec07b496986520d5a3dec7bd0fd5025e04b89688f7b1ef458f4b298366) (ReplayFast.packedGroup 6 0x1a6414384429aa71a5c58c4d51832e09540e04349804a0d2258ccab5163201d2022cb65008a07126a7c2b51a9b129437d4d4b8d3210e2527c2b3149d3526188831304aa334a4f8c5690c2627c26a3c4130172110a6a2c3e5026213aa51cc5630a1228e26a1c4b3134219dc2154d41852604941474d3f8252110a69ec0a3150516ce30781d10b6534ee18c831105ce334a69cc2b7107d348e1ca8d22817f09d405f4d3790260ac44244d358042008c1494d33832e0bac1474d3184ba00c40e4479384e61e4a697c03906660dea696c16b125d34ae2ec89c29a33346414781c7007e2ad2694c6a9059e186c384474d884630dc196874d014d349e01c81c89a4b0ed42034d23873e12a2326c60d0c99348643b823f1091347e43e823f109d347613982751081346e16b8b9e9a33007c01181c69a2f0b9c68ac62d0e31344e3568bed0e8612dc3854d0f84ea2ad468780749a230f5c1ea87169a1f02dc1484d0d80820722685c03f0391342609882f70552056c101893093371a742fa899b0dee1a3c29a4d078aa60db42ad4d05898a1b7438d4d038a36188c2ad4d0184e6067c1494cff8a920d2a67ec0070349006600c833a99f709cc18e4b658382024c0e24a1d84ea28724b5c81116c90a364b5828c93e30cfc35584b30a7e19d438349dd8d42277208bc11713e1156635d858f068e156267cc221044a059a607c603128d2a9e36e86b7181d288e1e983d507ae1adc553844287870f0c5114cf5802633d267bcaab107933d60088009074209dc5ee4b378bda2cda679c6c50b9a1b92678c3e309c530be2858c2e852b0a7c1338255156a01d4058829499df1ad467749b3853e0acc12d89b293c3122437d49cf8d7a27824c0c6d5198e1ad44c089d105ce273a677c63305ce1c624c2c29d130933b614e80b101ad33ae14e890299d3036408c80d499cf0a740cd81c701b2035408c89d88ed71dac3994ce5841208142a04ce385261a644af435b86c20d6c228834499c31ad44c0424d82ea093266fc16f125d09360bb824c99bb161466dc51519b31a742964cd38292334a66bc6230a362d2a66ac6230a36154a669c13900e9334607b80f307820162667c51513f6312c5a54c6b8bf214c40ff83bd80360ef419c4ad78d3a31aa4e7cad7198e273a666c69d0df101fe03f80810ca1332e0a28acc962b0b9435c831306222c543c64a738b0a29ca664c4c90e2d331e31486b50e2e04a438c4cc5810201f42744c33986610aa661c0e1090d2c5e0588b16958b2b142114cc184be199265fc6c50b9e1b9265ec12d062d287e12485d7143d32ee3d084be997306040be8930996f10242114cb5859a2d62658ccb105f5123624686c70dcd32ce37386e5075e12343c84cb1835609f2657c2fb0602318c1648131129132b61218cab82620c02654c12d019d329e25a84af1291313e2568c4e962b046408e8b149917052409c8ab5191510d638d84350521329625c86ab0c261c1a651c56b1925327e2e48c9e994308d450f8949193f1b143724c9d8c2e18444a449af87c615a44d74c9b80aa07fc0fa85bb03c1326611482f0992f05ec2a24c95864a0d5a649c6150c9d32462b4833f06bd323e2d6867a962b2c541484c8d84e61af40cf8296991728dc1884c8987c613a2643cb390cea14fa642c43b087e294434c81291631320e19f854498ff1b2c63f45d3881610aa2e3c5c70ba532063098b390e1a1b2c5c24c7f8d9a2522193c32706ad31f6013835e98f719e429f4c798d9a1c1a5bdc3e916f531de19f853e98eb0f8c2c0864e98e717543244c71829231be133831898db08a431a4c6b8bea1bdc4cd868f0a59313e627871698d314542ab4c678dda2ff2484c59312113196364886a98c70b2c630c12f05f9317e140827d0e5e043c3a980a898bb0894113871898b71e141a043c587e60f1262cc6ad18b1276613589d898b30b3413f4c57868231563c387908e6f150429f81830e6e0d025aac4ff0a0a13345aa49e185362ad4147829103422782629c27304ea0c6a56cc26507f22b62318c6310e3131460c281b0989f183429f4c4d8d5612cc3834bab8d5610ac5d587069897089c0d1457b865215ec624c5270cf2108a623c2a9055616a406e875d1499311624786e69887212c1588814988302e4209897a987f16ac33d4c3d85ae2e8a61dc2d7126930e616a82d30e652cce341852c96571a7c35086a51422286c3f088c51152234428a83fb08b627ec1a3819f0aa20dfc4f283770c46006418d832f002124a615f871c83db22bc4a44049809207440f6472b96d21b243e087f10fe625e437281690926123c24b8b2b125e1fdc599872b0d4a1a8c3c888010fd21fd43fd85c912521ff261bc1030222139a080c2c505fa04041554c358a16149a619c6790a8530c631286db0e2d30be3c8850d125d24a63148928985b098c3de4c2b81b603da614c231059e0bea613c6bd0a3a067c2a94c25842a2522611c1690e4d1ebe16b87088bc7178c1c687ae984310342114c1f82ba19ea60ec6110e11306e08482aa9833125c2eb86e2982f0f241e684e2982b0f241e78646982714542c3852e982322cc4a44b6996d21f92607c4110d3526ae35d89aa981b164419c4929899224a454c871c9817015400e4c0982b206c2603c19103612da65b487fe980b0b5413f4c039182004c004801110dd))) (q (q (ReplayFast.packedGroup 6 0x313415f88b102a60c4a00bc279128221d446081a9072e0e641e883d5071e344446286a10d9e1fcc14d896b1b86051445889a91792005c45688bd0d42313430884b3078e102c5ec8bf50cf6029c0368755173101b635084b317ea102c5658aff0a461d3200bc3d3072e01c403683d519ba02d46f980e9019e117c0798017008d37c614d8145061d250646089411be2217c3b5c2bf1bde0b1c46241918ed606426f9c3d307aa2c2a6f8cbe7117937be1ea83d70daa1ae4390494184f223040d48941118a2ac636a8ab0928322f412289409bd7361c3c84de982c6068a218c0a30861378622a88b09ba702b41494dc9891203da6e3c6a31ba6354445c48bd9b92371c45e83d107ae198a6e7c6750a8137360c181b094271afc5094dc99bc2373446083d11b8e0f5c45e8669045637246e78b97118937261e88dc707ae22f4334822b10be372417d4dcf8d72373a655c23d195537366e68de9108d26a64d487f29bd322f40bb88b50b2605c44164dcd9bc225e46e68a231bd223144e183af0912078c45e83c7072e0e641e883d5071e123c4b587f3028e13f422e88ad1bd637b63c88cdf0bc537261ea83d7057e0b346ea4ab19b922ac26f5c55d0b4a168c2e688b50b22161444d8c77117137a66e388bd07a20f541eb86691b5e1c726f3c329150d37866e388bd07a20f5c43a8de1105a09a43344de5816a110a213c4270a85378e1e983d507ae24d413e827f117205ec0518a449bc321d445e83d11b8e0f5c33482631bb9377e33e86f69bbb05c44234dcd964222c24d4c3d307aa11144d44a2387a60f541eb869f0d421a8c35386a5118a22e442f88ad0e3a3734511868f0512156a6edc175116926a658589a895db054c5764dd38d461a9c6e94dc7917a371c1cb8bf9122a17fa6ecc23d1291374e45c819b10bd371e4238dd31b8d375e3bf822d047a1d0a6eac71d1189374e1cb83991ba305dc5c04dcf8daa34426e6c6b91a21372e0a685009b931ad46884a458d7629126e3c91511813716252849d0025370e0a68dc1894614026dfc84702ee22d26dec4930dd536ee2bc88369b5f08ac6d74db9857e2f9a6dbc17511b936d63b181349b6719c413e4a6f94de1c2a4e4c9c9014d36c61a28a489b5f0afc17d4b07960e20da6d6cbe7110536ae36189a08aeb17c42ba4da98c0e17cc00945758c0a004a2afc55f0aea23742b588de8aeb15942ba88e48abf20cc41b855f1069369e37b83bf0df1369633786e4949300a45244d9f8ae2061419f86b308a224d42a185450cf21c142154b5985ae2d626cbc2b70c061b6437e4d958ed2064259dcb3b028a1fa26c5c86b18ca24fa1dac66b076a199259dcd8b01ee036c6ca8b8b10d6319413182ad0dca072c59d4d959b2a362c07b8d9710d6319406d8da31079365e41e8d8b18ce365a6cacd9504da1c046cf4da3855a36860f486e49b3f2bcc18a4d9d8b8a270a6cdc05901c203e26cacd8b01ee036c3e4885f1b2a274418a82bf132621b46ccc6cf0555365e0bb88649b2b362c07b8121107a0c541348aaa9b2717ac37d4d9180aa07fa3dbc70b042a1c1a033c0670f6d363e347871a9b1729ec4358d8f0d3a21946c581771079362e4358d8f093a362c25288590d3a21943e4885f04c6364466980ef03ae07ea6c8c26306321fa414f81751045363e24e84a51b16363c37b4c0d8a6a14bc1dc8c0c9b1f1b5c42c4d8d8bd214ba6c5c3bf093a36262f58858958713242098ac29b0f05a44974d858bee17a46014d838e7e1e2a6c0c29b052135fe264845d09fd1d063a081349afb015c07c4d7b8db61c626bcc6b1030a0a026bbc62d0cc92f160bd8bc48bff17fc2f68c0296671a545994d758bfa05dc42a4d73853e241a255c06b095531ae12f8c6a939b1afc4e64d71804600942aa4d5187a60f5c2aa4ca184923282255c0250955339e2c68ce687b70f341ed4d438d56350a645c2b1191532761e78c9c96f70f245bd4ca7879a329a6a4c45317b12d565768b549a8f1aac3834b85879a2e1263dc6af18f5257614c895c98af0f3462b4d0f8016343a652c2991a91326e0038c9a94ef1b3465249679a6a259a500ca771401273622f89cc999f0a646a84ca38466328a4e9c6b513a531162c38cce967f1b1c62249ad8d3a26b250cc25d167d0a1e34682868ac7158c50c4d2f8b2a34ba693c5951a4d34ce35c8d3299931adc6644a158d7e2852510c5151441242634e8908976b14545da4a7d8bee29f25fac44b17e92e0e5fc8b82943b1afc50e4cdd8d7e351a66bc58b19ad2fee2fa8cdc97671a745d94bf98be62fea5f9c5ef17f12f865f08bf296af146c5ab4b6f908e2dba67fc02319fd1f4e01287d2869b00941a6434b804a0d2a6b7c6870d12088411485c29adb0bec18082c302621cca6b1c8c50012358a6b5c489084535a633e868916b9359e2f986f69acb0f8c2b483569ac7231400980110f7512ae31a834b07fa140c27d814b0955358615b85f30df511fe094847f09b1357e2b4833f18f731ec2174d5d8d1219f42974d5b8b2a0ccc6978d250a6d35660cd86bd18d1354e1338d0a9a33099c59f495d8b1e1af40cd834712ba155c13382551aa50db6221836d087925760cd858f1a32257262bc4b30962315a53bc59514ed346634b86890336163c68c4d499a9231c455a4c698b1231a26abc5ef0ded35561918356850f) (ReplayFast.packedGroup 6 0x18a42c68b308fa7156c3e985529c1b15f41ab4e0b93ea23342c686290aa92cc65988cc89c13162428a853296db116c2c7834716da155a58ac6d51629265615a899496ef028c5bb4e078bde14d2702c6a30d4a232a701c66f14f21b92700c19b038137fe6fe88df0aee22926fec57d0ae622826fdc19b19f631a26fcc19700e937de5d7829699f709d467d4df5868a0d5a6e0c6db1b8137ce4fd83fd034201d26f7c45b0a05379634e849f1b85378e00480110026209a6f0c0110012004c4424dcb8022004c4054dc78c5225ca6e2c011002600244054dc38c02260a6e0c62f12e536fe3148cc89b530d244658a73119906460d8821103213696314858b0cc535962c58a569aa3004c3d34d3b856e2f3a688c5830afe2292687c5fb07e6198a67ac175119110d633f86850869339e45c871b0e3213543168074962b2c544b94cd38042008c1464ca591b6128c40f4c8b914e255c4214c85893a17cc5df4be1891203d256acad511d12ebe15f82fc96f3028c58cc17b15db0afc1464ad786460d8256ac6af11a124962678924956b18a42a944ab804a13244d38717095622e2550c2b712ad2a765568ad4953313ac23684c094f317142974a518b8a369200bc0171b89257600b895c946f005c54e4a23802e36a22bac0170ae9276600b8d3a822f005c08b4295802e0a524cdc0171335274600b8cf4939f005c68749a9802e2c624cac0171949264e00b8c8a9323005c6424981802e339a4b3c01719a5258e00b8980928b005c56b4943802e273a4a0c01713b124e600b8bae8013005c0044011802e0042462c017146d230600b8b788027005c00948bd802e2ad204bc017012d22e600b8a98916b005c4c948b1802e258a456c01713211cd600b87349137005c4b34875802e294242fc01713a120b600b89449023005c4a147f3802e26523bbc017127101d600b80748ed719cc24989008eaf03cc07e847d01d11d364df843c8a47181429143f580660cc41fa83808a470cd429b40458b121454500804487af0cf41ae43d597c2214c2fc88ea87a719bc4fa43d19192180c42443a789ce0e9c27443c7858e0bf200bca23002d0e5e11f838f85820bea065c00703c101ce19f8d6480e30204327406d826209241804017802e21d445a88c100da217c3b58811116a23041e883d505f60bf409680711b8222c2038c8bd046a09241e3812f0e8634243ab87270da603740ad82a680db005c43a88bd05820bec12482351281005e45a88c1002e0e5c1c7806d057e01c446286d505ca344442f867d0d6e1fcc14f83d304fe028c03986f9095205140678a7901a501ce45a8dc7118101c603682bf002e22f403980710e02032c45682f3173e22e40cd8523016a1fca065c0cb07a722d43a688c0819701b415f8ba3116101b63f98aa1118a032c45a88c1002e0a7c03686bf0d7a22b445c83d713660f4c6df43d7917a184c2b388b1135212cc62686750cee1504216817b01460a321e9c017053e19f434488b511822bb40a9882d088a0c4c24486f30a6a102c52c406d90be22d446088bd07a20f540368d510d9e26d45cf817b0e16028c45c8523115a12cc4588dc31021032e3f988b511820f5c42f806d04fe371c0518017053e372c18988bd002e010444d857d004e028c1e983d5025a054c06588b11bc210ec1f18c890eee22b26eec1451389372e00b829f019e05144084d5180da09f21ebc8b51182005c45e8def053223141eb88b90ace184c6a886930d820a3c5dc817b1b9615126a8c8bd116a23046f788c5002e0a641eb88b90c26159c6a8817b0a82151433a8bb91b971fcc00b829907ae22e445a88c11bde23146e588ad09660cfc458889b08c22bb26e5c3d307aa02d41438d809aa322f445a88c11bde231400b829907ae22e43098567051e1a146a88dc7856a20426a8c8bd116a23046a8822b0c92171437b4d51802e0a6418843d7802e0f4c1eb819b051e1a5c2ad4ab18d9227d245ac81112f222d443a83d107aa12242498dcb1161291612d87bc905b0f441ea81530a01005e00b882c92530aac17d81010dce11cc65048b5917a1b2449489f5116924a649488b9002e20b41e983d70b1214546a88dc70aa205ec0cd86b510be2314166827c9253291436483d507ae1b9437389291561375619f842a95631b2445e8101078e0aac17d8473143d291645e8bbd118925061e382fd04fe09f4081884782b224c23cac5d70dd50e6600d81f8802f250400b88bd0d921e541cb8399071e1b9437385d90912211c49f88b112d6053415880f69283005c45e86c907a20f5443a8245127e22c418086e7025a1224280479581b6005c36488bd1b460ab41558c9f02b608345b9452387a60f541eb8a4480db0f541eb82bf05ae375200bc01710be1a9c4a0887511820e5c1cc83d107aa0e3c03688c505ae1b3c6f1870b115a12cc29188b080db005c46081a91561005e4a088751182005c1598ddc802f250443a88c1072e0e641c780170d261a4434386d5118a1fcc14d8de5115a37cc4588ba3057e0a4414780ad00da05c445c8847033e1e544b54df3918225043a688749bcb0f4c1ea8de49bb70a4457fc0a317e91e561cc807303c21e5402a81fd0c06376a00bc0170fe61ae446286bd11721afc456894110ea0a6c036474d872e0e641e883d5071e148e6e1896a80db22f430986cf173e)) (q (ReplayFast.packedGroup 6 0xd9c18e80ad134539ee0c8803307ae1a9c34f86d51cea132438b862f0c6639e401080b5105a35fc24c849f10b139e6264895f08761044012882d1afe127c00488c09ceb1a9467a83d70daa1a940b8884912ae0adc4094191832239d473bc17510f539d60c88e299c5239ce0ba88d29c5305d40b488b31c5139be0ba886493ff129400441918cde064443c89ff127e22024ffca1b032221e41eb80330d4e215c1fa88710daa27fc735c8091a7305c469c49ff8d4e215c05a89ff1cd321fc2c2894493ff115434e858307c6397437e8489110e138c09684ad01a210ec01389fe9cbb17143018bef0ca10646353819110c635c4720ce3310d535c622a851503520f5c35386730daa1a744038cf70c060adc5e7853514b3122452c41919436145401983d70cde1a7c05a819107ea397457d889f11b236542c188d70c5216145398e031ae20cf434181710dce1b9421e884b0842171426a87351c8139760c88e2b9c6605a445f8e29925e1c9c71543f5816a0d1c4e68c410b0e27ec5778b570822008c0d0819f09aa0c7c03a83f50011064605a83d70daa1a740c88d9511ae18a42a44d958d4e1a8c122857f17d604b4068802717ce308c60481b1042236520c8c69d07ae1b5436f80b50a2a147c35386a30ce611540c881711ad70f5451085351036214419182b71ad62f3a552c1a91a222a947144191848a15fc5f5812d025e04c4068802717ce2f8c6048190805f00bc723c14301a1286e3528877118e286c71988ce94370f5c3528a1b1b4a233250dc6a51156286a720c66719930f641ab45498bea3902019c1a916121a9c3f486a50fea06a415287eb07ae1a7c28a8e47099200cc3fe86290b0a33242a9871d05121c42019ce4709ba1a9c3f486a50fea1a8c2bf854900661fbc22b8df397d62f9c61181050f0a1d841a28135010a00a41af4033817602e401083470b0e27ec6f981a1033e0dfc03a80330fd9152635287f507ae391c26485150d4e1fa434f895f08761a6434182930a9215347078e030ffd391e28a86a50fea1fc41eb87f715ce2cac3fe86290b0a29cc5a5833d0fde160c5248e138cde0404708cbd317252cae3f88a1b8cde04045e9806d17250f5e35286a10d3e286c40087e111a202d41eb8b2b10760a740cd8e63143a0a4c04b82730f7635ce01a81be96571a847308a1b0d4220043f086a511a202d41eb8965165611746b988da92cb0a6c72281a112c92cae350880107ae2cac0a3881e96571a8444183d7025a38445958beb11d9384635088db07ae35ce0968e1311da1a845f5888287af1a8440086a511a2286c05a87e107ae384441d8e631ae622f2708c6a11cc21a8440086a511a2286c1eb829b1c22117c454845d11b638cc47784450a2a36b447685830d42236c40086a511a2286c05a83e31c8e05c419188551cba399e59088ee9cbb1a747124e1194361a8440086a511a20f5c5c3c0b50536034a1ebc6a10d4a23444008a1b0d3e2e1c4768e1110760f5c22e88db1cce36b47304e11816a1f8414e819b0b1a384473943d78d420f5c7304b2b8d42200435288d1143602d43f0869f1cde20ec14e819b0b1a384473543d78d422e1c47688010d4a234450d80b50fc21a7c28a85851cba20ec70988db1656160c6d688ef0d42200435288d1143602d433784571c061a0c06886e7142a009c21083d69cbb0a740cd8e111cd1384e7338dad8bea1a745104b878d42220c35288d1100219c472e82bf1b5a117c22e88a911b615f44788e6710aa39d447183291c26207c2938489056e2e1a73ac6a11cb71bb472d4e73943a0a4c738c2730f7539be3508e609b5b397415f86a110021a944688a1b016a36b441d8e6d853a034a734ce6918d136b63508dac9cd72644734ccfb0525397635088010d4a234450d80b51cc6397441d4e678d4238cc4774e6582e22152731c29d03360a3272ec6a11cba39860ba88e29cbb1a84461866f1cba23bc6c38e3e9cbb1a843768e5c9cbf2d7c1af4e5d82e2396e40f8aa110a93966348895e852b066c14a4e57809e1d5a72ac587068e0cbc1be49a98dba26a2220c6db0881394e6c383250f21394618b871b0126393e26a80749c9b09b43364e4b83360a540e34e498672015c1dc80fc9c8f0d8401380ce9c8b053c09e8074998316346604e438dba133c38b4e418a2a16145fd8b4b0cc619944c3809b0805263634e898c9c7f1b9c2478e229c7b00443f64e3b81a60364059803b00e938e6164823505f538de0a180749c6b002400880130f7d32164018c85104138ce337893e8e231a4c34882910e2210f2718c941120538be0cd829d1c4201d434b8e2d8c661f4a255c0b508ba132421d834b087a1a442558ce707f605442814e2b8cde2f4c0808743048635b254bc82d152d38a636a86290b0a17d46738e278cc6026c3324da594e617d45fd834906c63692712c6030a69388e3378c9f18321e42710cd35117222b270fc19303893876025801c9c3712b438e476b8fea1abc3fd445388a61daa684c12f1a11386601e807496cb2d9441c4e17848a31d270ac86510d60f4c4344e138ce60ca422984229c2300d414e819b051a380404b80ce940316245004ccf806a03525b2c17511c12b5656a86a90d56232a4d4c4cf0e35257614c819b12ba16240228ccf16ca1a144d44b0f83360b9414c8b0f0e35383e36a87169663) (ReplayFast.packedGroup 6 0x1fa401988230f921b541b1885719de0a7c7228ab505d228dc18c82b5100d2ad64fb89e39c9e1c6a1b1c0390d4e1a7c1eb8add0066208c58088690fd226a442d886306c62ad415f89e310c92c063e486d50c5216346638941076a390c6c48664956b15dc22c86a50d462d3a4f1c6d50a2a16244c6883d11e221a4314854886c71a9c34f83d715ba1fa401988231352216c22c86a50d4633841b1886910ca23cc5a749a988be0d1c020858f14862d5c1bf83b110b2133c4f1436399c221a428a85890d3a263441e823f06c6216c22c857d07c62e421b1c58908be0d1c0208e5516ae26a442c403987ae1b5401986a50d3e00e455a82e51b8e0a6c1b18cef19a60acc7228317052a09c4049882f016a033a55ac03900660f5c35286a30d3e2ccc05a8b0105da2c4c14e819b143a0a4c34b869904e627345f18ab517fe21e4420887110f611540018035065222e4718807710fe0f8c0284bff83360a741eb82ed057e308c5ff8c25000600d471888bb0ab130963bd85589847066c1eb888511a6000c45c8a1902ee212a55ac55d156a37fa5ffc66f02020aa417d806d0406056c1158d7313d92f8e3428697033628046fd4b1396020afc0198825105615644184b0180722ccc05a803307ae1a943518e6319c2209441b8831160220cc2b98b13105211645a7c3e300da0ca40284b13816a3234731803307ae1a8434f845f139a310457786990f6a13545898297006e068403a8e4710052c0601983d719c202d473188370daa1a94351869f0a2a1a7422a83f5105215f41f1806d00a20c8c210853509c617142568b0087eb117c1fa4b3380721a9433788771156231c4b282bf06b52cae020858f130925963528033105e066c14e83d70d3e398c669828f0f2602b405886970d0a209c7178a0114322324408c177109100e61eb80330d4a1fd43f280390fd60b9414c8cd3149e2574388c71f0fcd00e63fb87f100720afc2acc66f06b70bec68482fc807300cc3f2819b0fee1a943fa83d70d461a8434f8ce10ffa2b9c38887f90ae601b40bb816f0fce245c530878b0e7200ac01c87ef06520f8c1ad403983360d1c2ac858f0c66155c34b851d16260a5c05c80bb0fda01d401c825d03851c4628a85890d3a27ec4c687ef0fce15f41f1823f172101461ab8361068a360c01540338e22014401983d712ca1a9c56e87e910d611740a98a7b169d1c46028803307ae259435286a10d3e0b94408829b165602d44d3845d0e212cae01983d705ca1a84352896500a2204414d8153062605c469b481185ca06a43fa87ff0992269c38e86930c662c4c4088a7b0e552a9624c885892cb014435389651437390443149659436014401983d70d3e0b9414d8cd3154a02d46c0828d12ca1a4c34c817b1b8e2734688866f019e05c401381b104560c3c621893f1587214c158881c954b1a9402888cf1c66231a50dc0510ec31ffc71987f68a931a742a440518d4e39d402887611cde0f5c36a803303521a9c67b879b8566255a3b0c3d700661b54677869f05ca02d414d8cd31c8a39440674051806601441f7c2b317fd0d8e172829b19a62c52028ce7507ae00cc36a8cef0d4e1a8434f87e905ca370438d89a909aa06446d38685162601d43f18967094a014407e41918012004c71e403387ae1a94351866f006611140c8836309ba117422d87f10fd61fbc2c1876107de1ffa3b0c6d51b7e269c6dc87fc86c70d8c43c87611c6622023b0c3631cee0d8c0c880330fd6117c43884450b0621e435286a30a2a1a747358171184639a441f878507c6180c1a28d550a690d8e0d483630ec239cc7198b648ec30d8c0c88033088a1a94351866f0ec2117c50d88af11b2227c2c183ef98461b943738d870f0a1e6c1d7848f0842388c1a283570e1e0fba50dc3631c55268e5f58be700da385c64f812f18491d8628a819100660f5c3fb846916560d1c6b287fc86c738a435383631ae2218a1b1c69d0a2a147c1eb86d50dbe064401984450ce61a7c1b1845f154a05c46b5816902e21a7435286a317d62f9c08289a31096227c61186030f0a1d8429a8345026a0c8c38749a3848a2f8c34e806d14360f8c70b8e5d1345286e53087270e721d0c01682110361268e29a821506462d7c1ab43638d3a00cc0b887e70c06304c2344191806611141eb86a50d4621dc3fa819109ba118444e858302ea23246f98da883231a9450d8cf480670f5c35386a50d3e00cc0c8836310ee215c2648ac3016a257c21d86990d22104401289a312ee20b417688b901d229444408a7b09fa202404780f494a31324707862f1cf10d8e0c880330d4e39ec5288e6f07ae0d8c26481a9016a257c3488dbf1b2a2c1a528c69f0d4e0f5c0198e7b03220d8c0d486a50d4619bc52882a110d633dc0b48b3310b6160c22b8807028e036448b86e7004e1e2c210834506b92cce1a38c45166627942ba4b3389920d1c2c389e508722d5c599832f10b1294634f83d706c6132405a895f08761a6434880251b7e25dc15f88b900ee2f9c45d8e12934718cc175872086c71a944678cf50d4a19bc40988ab07ae1a8c0b8816910920d8c6d4892f1c7d0d8e56e86a513460d8c24d84a11bc50d8e56e89a30b0e14540a386a50d3e294460985370d060cbc1998de3098a13f41b18557033e19fc24380e3104d268e2c3862f16ae17c461385370666)))) (q (q (q (ReplayFast.packedGroup 6 0x309c50880550ef60f1c6148b911729309e60d8757052e01bc0d24c1b8eae0484079495d84521f4a3b0c4b317e90d6e3b0887911060d6c14e895d169b21dc3678b4c92bb0a740cd80b5143a398c5258841000600d40678097037d1d864ae88db0fae22bc1ad8b2b184e0d243b088d70d9e0b1c1e38bc71835309e14e819b016a28747318a4b057e2214612c2fd006a32a24aec35b1656118c05a895d1cc604bc5d74b4d8966066c35e89a10e0e0afc306828f0d2e1f4a4aec445053a066c29c8425016a117c50e8e6314960afc17d82fd045604b40988e01019e16340138035002a25743d3435b86b621e4441844510e614e413c8c2510e2117c43b84b316da2fd41a187850f161d540538103021e2d345c94c2586b621e444188250f2e220422288730a720d3c2c1817508c621ec212869d179205c441f81690c06361c48b8c250f1636c43994c25978e288443f435b86b6308e46d8831185222bc36782c7078e306e0808bff85f6020c3a04b9389ce0e9c245877e92fb0eb46f5435b86b625f45c6c8c310762e3418082fd048608c41628b92971b230c09781311c2125f62228b9108be0d3c29c8279171a20bc2598b6d17ea0d0c4be80a697230b446304b8d888a117c1a7853918520f1c0978131169e2db44558b9296db12cc2e94b4f87962e325a6c6cb13412cce25989a11a862b2c27186cb0d9a0d0c1d28c5496631e5c40e435b86b62c4e40f880f12c92c3e5d388ce93472e9c417435b888a0d6c5528ab5118620ec45488ef02ea268a55ac797117e2592552c2b71422399441d4a119422208436782c70552079417d4a1198521b3c1e38bc917962e521adc44506b6230c41d88a90b0605d44718a1111de268e49f8493150e1bac36286c702e20c944d185e294231bb434e8dad11da1bdc1f18e5c86b72844552835a954f286c17d82fd10561b3c6844aa58d3a286c4d44a9789b2110a525c6bd1a010d6e50889a906b61b7c2228a1b02e227342bd8c8a86b71b045e5835a943705d42acc6cf058e0f1c4598558942326a46148797117e0f1c5e48b94939b17d4510457b8df21bdc244849d0b8a15ec4e68be911bd27365f48bf2935320ac4b2c6cf06b70b1c1ad495d8afa0f8c11a8e5e8ec30a740cd86bd0b1a155c34b82931a82031c718474d8f6e1e3c3834435818a10d22accd0905f512ae00b80f688a7033421ac14311350f5e20980b9014226fc66e43639836311a078c275082602e43a680a0806700cc35180f111aa284434f87fb1c0a11743538867016a132421d8025069612ac26480b508ba10f4348843b004a383c4d38229152e22e2078c0331c0a1a8c35388670ff602d4508869f01e20b9414d8d8119a61a4c1b1896d156903c60198e050d461a9c43387fb116e284434f887d06c60a7407888dd0ec223941eb845f1146114c473855902ee1b5415f8819109e10d42fe82b70ded03c635180330d3e38143fd86a710ce0d8c50886a10ec2239440c80f11c66239a078c29d016a1b5434e85f50dee319c07880cf003e00ec67347618d4600cc34f8e050ff61a9c433836308aa21f405a829d035222dc35283d708be2aec1a588a30ab20f8c15f828d05220a1c03684ad00a219be21084e287af1a8c019869f1c0a1fec353886706c602d414e887d116e0f4c1a58559142a0afc52543d3808203521b1c0330d4620d46db80330d4620d43378363127e239a1b1c03314221a8c36a881902e200e6550884e80671a9c34f83d7006600e41b18add0fd2208c3e4867307a621a2339c45d099218a42c68dbf16620eac38e8691044a27bc03a43d38d4e0d8c34f83d715ba1fa401c84c90f9218ec1e98e151c1e18cc4168807094635fa1e9c6a706c61a7c1eb8add0fd200cc41189a910b615f401c845d09921f2433785150b1229fc41683d310d6115c70186830dce10e42448421067a332427e43d38992383c6f28d7f0c5e2a921b1c03907ae1a7c3b0819b06c613241e980b5053a117467143d38d3e0f5c01c876106c61324587819b16621ff43f5895d0ff219cc1e987fe8ce71a7c3b0819b00720d8c1eb84c916da1fbc339866f0daa269c15f8457065205dc3f382ab05fa108c3f182b701b604b46e4495d8d3e1d840cd803906c60f5c2648b6d0fde15f43f880330cde31a419e895d0ffe115c3738421091e0d743878e230e7a00aa4aec19b126e18bc28a84c916da1b5434e8e090e36379419c819114020a0c55343638ec200e41eb86a50d3e1fd44ae83631199257614e819b0c5216343e983ab0d2e38821b1c6a50fea1d840cd869f16560d2463488c906c60f4c46743638d4a1a7c3b0819b0fea0d8c15f803916560d2463488c90cde05dc4098849028e128c15582b718551d8601c803307ae1a94337869f0fca20bc05a84c908ba10ec4af80250d321a446df8977106e0afc17288b9104a01dc17d823502020aa40ad8b4c80731a9c3b0803914351d864b2803907ae19bc34f8b1303361d841728299051a334c14780b512ba1a4c3ff87f91b8e27d43fe47619626066c4b280390d3e1d8405a829d1cc62874149869904e62f8c4e68bff10f2220443d845310e11d8601c8760962700e4019866f107224fc4184b0186ba1c3c01549658d4a00cc417819b0072233c3fa83d70cde1a7c595834918d2382c46443638d4a25943fa40398d4e00e434f83d715ba) (ReplayFast.packedGroup 6 0x21fc255887a83e720fc15b845510e62ee45ca887f091205d443d869d1b2e33345d9868f14fa2dfa064c455174e03220eccb6d079612cc5fa879905a20b3c2bd81d903e6331450d41f38ade0f2c25981b10a7a1c1c3658b990eaa029a0ecc2d1048625f45d440c98a720324465882e82cb12c45f240c996260d941e380c50a720d6c4cb8037050607cc01e80c90d7e03c405a81d902c90a0e34c8cfb1429059629c86bf016a1e5c03780c506b600f401b829702f606940b2828306ce0dbc2af85590a1215842a1455f8a6e14cc2ba84d1148d0dbe1b78a9d08ff1a74299436f90a60a160b88838850714e41ad80b50d7e285450b843b0d06102420889bf08fe2a745b282b7144507663cb801f0d7e0a0c1428129024210f452386950812104418f816708fe2a740ec88c100ae306c15b8b6483e7031429c835b132e00dc06486bf01e202d443a8a1106d633ec18e819d052e086c1148cf90a0e1a5428c836f153a26fc26c847701ea03dc0f98667160e157c309853e932f031405a8cd301a111fe299852f06460cbc2ba842300b22f821b2c0c50a720d6c35f80b506ca0dc450a843b0d3212b423f829702f60f1c2ae85430cea2f021e3c3cb12c90d96062853906b61afc07880b501a204b409b814310ea009403a836519f60c740ce8df686cb1afc43a8365025a0f1c28f801d00aa2a721e3c6bf10ea0d9419e801d00aa0f1c4198a2f10990f1e2ae8591078e0f5e30986bf0a7e151433a817b16721c1c15f84ad156e0a5a1e3c837145e21421adc0b50d7e0d2c50a887508761a640378069026e11fc068829719fa011a145c1590a8503161e3888306b603141eb834d08c6207c02088830fc20a745d780ad0162265c1458bff0f76310442a8e1f1a531654680c17711c531060df824f04ba01d25ffc7e11a02238c5ff81c4932f220c0208baf016202b414e8c410f761e4c15f8d2910aa23c417d88ed0456265a694c193053a06fc12782f0988302c402087e1053a34044718bff02ee21546988075032e07125ffc37502ee302c42a4baf853a3384067812d026e2eba1ebc45f0696207c14e86bf016a25d43f083d719c21eec01a8cf7019e01bc0968baf975e315221ac197037d0f1e21a887906b623540628c41014602d44638bf5097621e445786cf058e0f1c6948bfe9a030ccc70e8d5b1282349a621c941037d3106621829d08c601046204ce399c2338a67ac2bf0e0a325c1464c4388be0d2c14e86bf12ea0f5c621888499a704b41e34435818a0d6c6458cd3095a12cc43b86bf016a117c1a584430d3210d44044cd39916334c05180b517ea21da669cc8b19a6202258cc42b0cee19e43858b190a85334e64580c5053a334c43b846300822e8c15f828d032e1f2c67a4cd3818a0a7435f8975188e0afc669828d0522065c13a8841101233de01a8cf599c2033c671c13700e9338601d8143019d332609b8e3687af09d41eb4c8b984e0f344b24c61843606fa62accd31bf20a32623c6cf0e15310e01a8c41858e277e4ef80ce9857000c01a80cf025a050c09b8075032e2ebc1464c278d9e2f0221ac0b50d7e0a7469a8291052610d41eb8193044a033c01a803b063e34fc03a4c23893a3782229c5f90e6a07fa062c0c508a6220c43c8c0d8f2e22025cac7b709ce138c5e68b0f810a2be2229c45318452a9e17d82fd04861d02229c0c508a620ec3cb883892fb1d440534453818a114c55388c311de234449f84930d8a1b1c565897d0dd52a9e3cb8b0e88a7117c062844508a6230c47788a9127e124c36286c71ca62a1a229cab5018b031440480c5088a0d6c22988770eaf21e4441887d08162db43678c4d0a7619ea229c8250d7e02d422f834b02ea21ec551883f056e1d5c34986910dae1b64229844316fe26fc2528d7c8eaf0adc5e7849d094a2dfc15b80cd8d3a355a062cc23018a2a9c40f40c5819a031405880ad00422a9c41d817110aa0adc3ab8b9500aa39c25cac75700aa013c0ba87bb00ea238c0ce81d5166927fe24e89fe954f033405a89a3019a02d455340cd819a308a5c8c07d0e812e3636783c717a604043a082c701060bea066c0cd17192c8e2528d62954b05c441d49cb867e20323ccc3cb0966272c4d0870d0d961b3430d8aa507960bfc1d3879904620cfc3c740cd819a268c553c35b174e232a552c12f0262286a465c8ab11961b3c5e483c71a522e5250dc7470ea6029a3ccc2ff074e13a412187989423007c70c457b982e0b442598bf509ce029c0988751175112ae2fa85910a5d03361ad86bf08be0d2c06684ab0d0a1a4c34c82730886284458982b70af60a340d2806f09b2127437c457b856e0afc09484d9093a2f3c55344ab96261afc066829306b60a4411281a502ca117c1a58a1105e22a9409484430d061a4451140cd888a0d6c22f834b0d7e033425586970d0a1a4c34c827504e6110c5088b13095a26fc15b80f701e6122424e805509c61ed43d383e30af6286c5fc8c0c895726a45898b91019a0d6c22f834b0d7e2a945088c2716461a043418443095a26fc07b84ab0dde07642e1860d058e1c32591c6bf184e2c8c14b81651445309e34886d7184d288e34d841114461bda591c6bf050a30ac17881290242110c2558695164530ae110821b19f207dc34a85b7184f110c4df84aa97232c4c1ad845f06960f5c06686bf154a)) (q (ReplayFast.packedGroup 6 0x2ebe2e28562975317143314ba78c022dba5d1c011001235425cec6d70db225aa5cbc60710b12e5625182b70df52e4e45583cf079a351a5c6c1070e812e266048c068c7f18fc17d4b7185522d960af818e969b040c4be4aa798520bf40838aa69667261c19d40b7816e037c0504b198b2e250468580749627021409a4b0f8d12170a55fc34b1616227255bc45d16152ad62058ab388923752512c6bd14492a765ac8bc50e1129f638082f5135129be2fc866c87830f040ff46fd894a1bf2525cd4118850d661ac83610ada0d12523cab3084526a606289a90fd528ce10885408f3f181c5bf46fd8c021bf239fc73f0f3d28be65f8dd8944705d40b885e2943712441ef84ea942f129424e819093bb145c29749bf894a181c37e49a9818a1fdc06289a38fe225924d0c16f0e9e1d1419649978d9a12c4385418798c6375c65740c5830e220c062886d11b6230c4c8cc63058225f24c0c5a50dc915ee0b5857a92fb0bec17e827d01060814423487585fa020c1048bcd0e810f963098c86830f03140c3886310f20b34457827f07ca32d22afc23f172d156628b8e0687cb0bec17e82050106040c3a043e18b1211fa167cab51819061e0c383e505ae0b3a1b7c56114650b3e22a88730ab206a413e827f059e12cc5b689a1014a1c3429e86cb0426157c5cc876f02b2063a167c27f04fa056422a887312f9061e1f2818709220b3417e812f0262137c4ee8cb512ba1c341098c7e830f061c166827d059a11544ae84b307c20dbc58f8b6d0e1a04c419f821310ea0b3a0c3c2cd08aa257465a8c59186e02a44be8753030e1d1c17fc13105fe021c275436f859a12cc1b78b6d0e1a14f413e497d922e1cbc39387530152018402d8c371a261b2c5cc495d879e0f3438643e5818a0f9442b457b8e4e32ac3a145598ab215ea2b8c44d0ae20cfc61948cb89661134678478f94de09fa1f0c44f09660b344ee86770d961b3413e8b1f08561c3427482130a7a2dec30e878f0f720f8439648c1866614da06ac61301a921d6386870b0c2e352463f4799881602a23abc2b717111d36059843a8aeb06145a945598aea20944048559181915d62ba89a88c331a743a645758aea1862168c03705a11d3628a84ab1739199e3468d4a8c3303141f2457b90f2031443188310aeb0b34658455f89ce2c3c27145599a7205d443d8171107e180c4ab86d90dae35345bf43e590ba25921ebc0850e8107ce04181f286df2db44d083cb06861b2c3668b330f0a12443bf42cf93ba1c3436583cf16e103c633d87030a81032629e864e818b0dbc06488db08aa031416786bd033603c446883e5004e0104454834918d2238c2bb832915960d84244849307c623bc4768d750dda0f5c37a43e581920dbc167881f018a0324441829d0fc2260406c8ce911da04b40a18075090a28d442a42cf8192236c22a881f06de0a743f088c3018a09e447482cf11a2102c2ac8027008222a42b6833f08562a0c1af84b501460f9405380d30ea6338c10087468ab30324062836f1106236c40f82cf11a2102c4748455053a1f845d780d919d2028c0968143085e01d419f81971152121442a8d29038e08ac1804485832e093c0df436f819220ec0b8881f1cc2215446d851f06de12144bc88ee890b1bb4550436f90aa122424988ef0dda0adc5e8435b825e2f52168c333181503562a086751771032606480c506b60354078836f05a221e21b7c19b0d7a1f5c14e80350076121405680b1110a01d41b78792890b1af4525829304ea22121e9c9f511ad035606480c5059e2b7c06280c9059e0d6c46388d501aa21e402082d1853a334c06c40d5818a03241ad887905a212ec205829d04f2227c2b6833f085e028c67a80d5004e0d7c17e80a7010a1d446da40d5853a0352168c29d05a226f444f80a307a50d6e064829d018a0d6c24280f11699121606480c510fa121443b88090966113c55f829d0966113c16888710082035c0a1813718aa0afc5d14485818a0b3a218c58913090dbe28e895c86b70314064836f01e20d6a1ebc29d0d7a03c40cd86810d0a1f4c6a08c99051d03c60cd86bd053a02d40788a1d12ea333c18e43c7803e03521b7c0c9018a0b3c1ad436780820a742ca8e1f06fe0df4199897118a602b406b809911350b3e14e82ce86cb02b406a42d18ada0cfc168435b974e22ac4b242d188622c620ecc3ff06fd03c605a8990819303240ec40e9821e10b2064cc8b104a0324404845502e220fc5e486cf181a21f435e887301d221dc259840b085631345ca87b70cf60cf430684910916141c2d5855b0aa21d344a4817b0aba091c66281b081d30adc22a86bd018a02d407884ad01d103c621e869112ae39da074c6bd018a03c405a86cf10e62e543858489057e3234420805501fa03ec09b89bf01d2121421e40c9819207664578831171a21e2064c1d910e6032429c80c504f20b3c43b84b30d9e11545e48bf5189a028c30c80d3014e04b45c9874e859f1afc05a899101220354167834a83b3032429c80c504f2115458982d11346076446542d18d7e02d41ad899101220354167c03719f5024635f80b501aa034c048889a83e7021c27440c9819207cc05180b50ec221da0f9c0c9104a1b3c0b88c0d101211544128539018a1d5c43b835b0d7e15bc0f984ad087a10ec34a868308120cf433d83d70a12) (ReplayFast.packedGroup 6 0x263416885171b9532be17d88b71c26138c657840d08460c8c29b4caf995e29343c887310eaa1e1c3d280a706862a0c2604e13916e122c16189489c0315f42b988b711ce327c49f87951c01382e31d88f50a32055c2ae887d116e26344278d1f146a04bc4978d6c9c1317a42fb80089c071b2437285d70405380624984550d8e1c94543877d065924c62c586230cc915c62c186a5030a0cfc2b8861f0a8a12d42888db3042a24c24ccc9991bee21e24ccc88102ea21cc0b881690d92266437285d70b9234a24ccca7b0fd613744db899910fa1b2401988730dce32ac6bec41b0cf5266641f887b10fe17e43648873144219fc4cc8d7d110629d424784970dca178c20d85a51be537ee2258cfc9bf301042c781c488df11bc33d4df79642220247ec51511f933de6968cbf19ee2cfc3c849e58066104421c89e5099e0312460c595118128b62418a2c9be700cc367867a9bdf0ad44cd4deb882602bc21f4931949224c26f4c2b30ded02a6140827d021e02a216cc2d913761c242d7815b16e5376e16c82d716b226ec384815916e906f60de83768c631b6c318479f8f3e20fa6ecc615030615126ebc029048e06c23d7c6cf0f5d372638c82210b85371e364867a9b8317146c8479f8be61e7a4a2c5911289024e049837a990b32144414db987fe19aa4d1c9a30fed322e0828b9085b71b9437383af1916178a086c2db055604343854d058c92194430a83d698db36e46368d0487df0fbc3f241eb83d6193a24accbf0dd612543c84c878c1e321a6dcc4c51c1d29ae35c828f14d622e26dac0330dda1b544d44b4f8442076a16cc2d90552083c384442d885a10ac0528b4e9b63064c6044a6f8b2629ba4eac6b90b1a27526d4c58d14ad0f1e01083c69b4706647164c99858224d2494c2371931242e36e848684071b2449441e78d921b94154810105f6080c0f3890a9b2f0b540888bc483b316440ec4d9582a23914062461f8d4a0cfc2b6854280cf0f3c033861e9b1b17dc3364d898be22772597c275165d3616035825d1935360e34b8517188535fe0518bc49afb29cc6df834899871b545fe4bf982b21c8a5c1c4d3198500c65fc8b830bd6214200ec0310039120624084da9aeb081417d4d7187b2191a6b5c86b0d3a21926b2c17711a5323620884cf1919357e5f98b810bd6237a6abc11b05dd355601f837a9aa3134c38d4d4d87f613246f74cab967e19d4284850f0dce32ac3724d4b8f4a12fa6a4c111097d2ebe5d788c899b717dc2c88662930f261c3008cda954f159c2a048f78582218a479c55d11ee2a9c4794d47858221aa152c2a51bb5350e2fd84a51305088e2df82230c69310e1d08c429a7f0cfc4534c438022310a69cc81d0942236269bc04d03f134d61e68d0a9a532cfc48c4d1391562522685c3cb0ba7174c4554ce79282339a67ec6a50ba533de24b85e10dd51e5624b879499eb2f2c36188be839f073c4dd4ce7807e0272671c5eb12d5334e2d2867a92bb257417d82fd010630cc52e8740996b149c1d784229843123c61048758b2e19aa1f6c6a1058e0fb426e895d05f61b3c43a87089963002c00187ec87db1a8453e43a789d20e9c1f64cab892e178a64cc23f106d323622187298e52121a2e7c5e10b9e2932645c5a3190f143c29f4a9d8d5a2a72642c0331351103e236840f0855316628b8d8c96e3184c2b4853e8f7317f45ca476f8ada1584450461d96b226ec38482130b5e2dc430e876f0f71311e46780b50ffd310e004801317b912ee35084ba98331a8460c4c4194220de2619c10304fd2dc63678b7116b130a6084827e983716245534c19858e29f426e82fb046a25746238b8d85fa0bec0418b8c94a31aec5284c0f8d7a303a358c6c91b4516ce2e585b28acb1ac42b246ab888e1aaa603c6b9180d290e2c78a4297ab1a745ea4bd18d3a2f423c7c0330f1d292e69a8a4a8ae31abc2b84a5188ba29424bbc6b912ed303e14c8e4a96fb0b745be43d787920f5a06ac6a901a90f9635483e4981b1ae467346738d6e19ca5b6c6af1abd16ce36885b28e5706a439544538006114a2bac00319ed15962b285748d571aac5b64c09801a3102603c29d1c410a5635e829497ff0efc6424be980623872521c45f1485280628a8a0097cb00cc14040b784ea02da4dfc2b7137d0f8628a83e0956b1abc55a44ab8d3a12aa51cc6af14712f8e36a86f897c31a345f14bd5893a365a5e8c2b3181d2f16019827e95cf137457345598d3a15625a6c6b71c85110635a844087ab147c1ea45ff8bfa17fa595c5f51b092af610f8de8954f14544c64a2f8afe1f92486c03b037d1bf634e86fc8c7f15fc0d843eb8c92193c1d483ea8177008405d8074897712ec475863f154d1ea61918bc48c7f0b1c45f863f10d631645a682fc8c7f22fc163863f11ce1ffc53e84dd053a0bec17e8b2b049208d409688a708ae1ea44678741020e040c4de47a988ba2af231fca7d09ba184c38682fb05fa041c12482350e8112ee31f88bb154e06a416386c30e1229f426e84bb05f608243d444bb94ea123c24b86c314ca1c2417d82fd09760824517890c8c7f0b1c36187090c7e1b92553caa711d62fa441c4aa7858e2f4445d88370d8629f426e8aa697a30b1c5f3882b0d8629d460c848f05f60bf45e68ca0978b12245654aa7954e1c2a5e0c4970bba1b8a4fec6bf13f9))) (q (q (ReplayFast.packedGroup 6 0x20622e0c03911aa0b1c43e88b70ff62b4442789b3056620d42e086fa91cf1b24372816901c50b1e16388b791ce1b2401988b70dca1b9c20d8c1f01c523a636486e502de038a472c2bf11e1219e3248651020a08541eb47b98ca20b2c1eb455f857e35fa163c2c70abe19f434387b907da23a435c8867072e248c472455f858e157c568869d0f7226461f686ec8f730b1c0f182f5007223543dc83ed11d1157e163803911aa2644472855f14762b446f28cb694770e7c636455f858e157c4744991858e248e2fa8ad08f73260c49186f6858f0b1c47486d50072235442787b9132217cc3038dc5093231b433e86f9056e20624c8c03911aa213c5ca88188f7300e446a884f0f72206246ec2531aed0b1e16388a38d9e00cc16c45c182e236dc301884e83e3010405a861d12da3912024c6b90daa0b9438d4039809220d43fd81f1091200e447284dd0066228c43e80c5048a25e41c788e70b82219a451c1f10912228c4bc88e69147228c46e8033009220d44c8886702e2213c5e888e913371b3c6ed49919146237401c88e5009220d42bf87fb133600cc3ed81e317a20acc47486cf05b20afc4c8899d85360c3c11588c50162033c51d828c9323051440c48a3809205d441a40498ff613740198b2111ce012446e881902ee213c45189910189228e427825b1b95014636782d880932c84473869d03e2206424e84a51b8a17bc28b8049133a228a024c1f11642239c244803911ca115440c849d094a37143fd804903520f8c4438d2506c22b2c03e8050941f01f41af4049807223940248aba935b0fa4123865093530acc6b3498d941e0ad464d86f89017051414f804108be03620f8c03911ca202c46e896711ce20640f8803309ba1c044d482b50ff6051407b80db11ba05dc6db884f106a377415f8d9892cf124c56441f18ff623a440588190fb6259c0a282b501fa1bec568884f14c607c445a831492cf202c4c687fb11d223740bb8966931b36dc41a49679322213a423c2b3179d202e26e80331032202c41a884710fa29f459088e70dda34ec4cd4847901620d440c8171109e347c15886030df5202e3fd803309ba26b4062887d10321f6c4b38867053a1ae437f8847006a00ec40588b90f25211e14e803309ba031443e87db108e04b46648301032e08ac0df48478072239426e88b7019e0364051884710ce1bfc05a84630b2a263470f880a908f01b40198c631c72211c14049ad903213743ed8145053e26b40678a950146219c5e282bf1a1203dc187811f146d26b640c81450072239422a8027008200d401d88a315760f8c1b083231a1203f456d88e7135a326c69d8058935b18044d64adb85ea22dc5228ada9a1322dc15a82b111ce2b6e67b884e952b2a540a287db019e03640588463146e16540e44a958fb61afc05a891f12ea25b472289cf019e00d440549e380822b6a4c9c2150c9d187622f8a94807300e441a81751a11177e35b88b513c500e62ef88e71326219c01c887d04d2342431d87fb0c3a0acc6cd461d853e06a401987db06220c640a788b511d21b3c30e4dcb856a332a2efc7fb103200e443e82691a12332c15886c90bbe213a30ec2d70c39264e01c887d053209a46848993063220640bb82b1109d264e01c887d1a12206414c87db1326366e0bb884e9b1f00d40e44d5b83260702684c8dd103200e443e8d091a3f2c844734d098bea1a746a782b519361bda4cdc171109d198613182b10cc12596159899a9203102c4804435995a384201cc8b712ca23a43fd8819116e10d4180812f1ada2c8466f892f11ce23740b586d5007110d640c845512ce219c45b822b1a3e2c8468488e70d8219dc6ad88dd1b6e05dc41a884f0dfe0adc21a4d5b8d3a2ff46a18489093a108c6e28d258646156268fc45512ce219c35c88b705fa0afc10382c51642239c36a871b095a139c0f984890e662ff466f88dc95a305dc46e4967916e19124a5c6cf1295198618a89670c5a1994334871d095a0f643308ad109d132de2f78dc493af17144eb4caf8d12363a64dc6d90dae37125f4c6b70e31277618c831305c628da2e0c6b90daa235440c88350fb636dc0b8869d109e26fc2e08bd51a76371424485590a2e0c8c629869b08aa32da2e0c835056e01546db869d17aa180c16886fd03fa167429785c11b89264643e88b70fb6206432282b710ce1ae414e86ff086a097412788b900ea1e4c0588575101510d614e88f51016326c01a843491eb0a741398193121a301a37fc29d015a09d46708c068c8b00cc4c84643820225f21d1c2d70555038e37383af006634a420d8cd2809318ec2ae857f106a13744c6869d01c601241d1868f0db21bfc6e243a38c8601043ed829f056a051437e8dc5093a07246a98d9b146d038e34e855d01c5012631d88f50aba380434e804901c717bc4ee404990fa1fec40c8e011c1618ec2ae88f5157615fc41a84dd131a202c60c88e90daa00cc3228455116e190c4278d1f146a23c4036812d025e0e8c6e2846b093a10540718049090e12b41618bd912912636020833317d223046928d5b0702117c1a64645865e180429b4049893a038c02480f48c871a744c643a380da18ec47a869d183223a436a84550afa2aec2ae87fb0b8a191432182fb060204141d18caf0b42172c427898d97aa26fc1688dca87470e8c2ed884f17aa) (ReplayFast.packedGroup 6 0x225e0018896917b000c45e40978006025a45cc003117122d600188b4915b000c456473580061cd23c6c0030f19217e001885e93e7000c4f9482d800620b23f9c0030fe51dde001877680eb000c03a45cf8432068a239c6c90dca25e435884730b9d2b4642b8807167621a2564c4b7179a139a54bc6bf142a02d422e8a96957f165c1ff8d5495770cfc2b6861316da028c57683e4956f16342e0819b0aad24c631682e70e3914e629c8b9a844714e41114039926200e254ecda900712a566d1803891fb23f401c4a899bf200e24eac9d5007129fe29c8ba4930f261c01c4a7395ee00e2532ca9d0071295e675803893cf279c01c4a25944a00e2528cd590071290e60d8038947714e455f43e187c200e24e6c9cd007110c621880388c33186401c4a219b5a00e214ac29500710fd61fa8038940314e470249fb9caa00e249bc937007127b65f080388a93152401c476b8a721daa4e9ca51007126ce6608038935714e456a498d9cc600e24bbc977007111062208038930b369401c46738ce600e24becdbf007125ee521803892c7303c01c4943940200e23e9c7d3007124f65778038808b011401c4923935600e2481cd07007123566348038916f340c01c488999de00e243ecc6b0071213e5a58038906b274c01c47e1988a00e23efccd700711f7666a80388fb7288401c47d997f600e23ebc98500711f5666380388fa3258c01c47cf975600e23e6c94300711f2e5da80388f93304c01c47c7960600e23e2cb5700711f0629c893c8d7b2bf401c46bb94fe00e2298c53100711ad652b80388d3f27ec01c4645911200e231cc97b007106860d080388333066401c454d8a9a00e20cac1950071067e0cf8038868f0d1c01c462b8c5600e2319c633007118be31780388c47188c01c451d8a3a00e20cdc19b0071153e2a780388c6b1ad401c46298d7600e22c6c58d007116262c480388b1f163c01c459b8a72166a2e0c6bd0071161e2c380388b17162c01c459d8a721f320d2c5390349166629c8634834f14e40d3455b8ab600e22aac5550071154e2a980388aaf155c01c45518aa200e22c2c6290071152e2a580388a37146c01c45158a2a00e21a6c539069912e629c8638878f14e42cc434b8a720d2a1dbc90300710e862c2803886c714e42ce40238bd2198a00fc2690b2619b2006c3150626096c151400b87ce193a001c00d0006002c01187cb003e1f0a011c3630d4e1f44160802192fa2f1408182fc803f008c0a6800d0016000c1b186a7003e1f4401087c1019e0a7c3e2817502e2239c3ec87ad13361f7c5e887ba86ab0c941ac4025876e1012011c3a1001a002c001887d078e221401287df09261f4449f8a87167e1bac67b86c5075a1eb43c880231b0e1f12012c3c70006002c00687c306aa1f5443e802508be000c25c829f0f8a05d43ec82b5028a37bc2e081710f8d170634e8e490c0614dc29a85150b3912e643e814515110d5625c83630d4e000c005800d10fa22141aa87d9004605d43e240238046007c4aa435586c62f441aa87e089731f1c001800b001a1f0c43e8145003e0084067829f02e21f121e3c363001a000c00588850fa2191442043558966252a0c3c6b7191900960068cb1003e008406883a106c600340058003110a1a9c13c8025003e1f44010812d078e12e427384eb095a0f643e1843b028a1f5442080c50542102c56584af06460e941bc87cf0652221c1aa83510fb21f742c98a7315ea00e43e38a3f0a7e323c0c344b9825a0d8c006800b00062214353848909261f0c3ef81451082031436a84b9198634ec3ee8a350f8d12e63ec8363001a000c005817702de0bf463187ad059227b43ab806d0fb90e8622283630d4e0094010844b08aa1f543eb843b095a13244a587e086c71f242e086b90fc20034005800306c60fb442043638f92170435c87e10d9e1afc3ea86bd00721a7c01187d100420e843ef87db11aa0a3415f8a650e1212e43728a75075e102c1b1867b0a762a0a3edc7c9001a000c00587ed053620d21d0c84f056a1f242e086b90fc21b3c35f87d50d3e1a1c33e800d0006002c37b86f91b4e128c24e8885074212cc2f587db0fb9213e001800b001a1f0a41ac7c90b821afc3ea800d0006002c49187ec8ff71a1c33e89608b831f2401085c1001a002c00188b7003e1f0406781450f8517060068003001621041f6800d0016000c42085c10f920084011828d057e213c3e045c18b820034001800b0f761b543e487c1053a1f14006800300161f0c0ba81710fb22a843d645c18fbe20d43e585c10f92008c01088d5051a0afc17287e10faa007c010887d019e0034001800b02a61fea491c01f0042111422780d702a61f5a46ac7c9116f003414d8cb0906b20d443ec00d1961213e00f802113bd20d63ef80230f920084364801f001a000c0058835110a213c3e2829d037e36bc146484f82021f4421a48358fbe1f2400f87d1001a000c010800b0f86051c47380cf053a1f122e0c7df0d921f24012800d0006002c2e088410f820fb43dd893f0fae20662648ab68b8300cc3e48025004600843e0829b05260a3434c82bf05ca170422147fb9b5622123edc025004600845dc870b0e0e1f6c15f860d0d7a156c34b82968b832d0c3f042c78026078201cc8b70072235416384a310310b1e163887d116e1fec2e0869d131a)) (q (ReplayFast.packedGroup 6 0x227a0dac8150fee212c0da8879056226dc6ee809f0d920afc42582b112f2122449d4021806600820dac09f0d921fdc4578033036a0a7443188f70c8506d604f86c90dca17144c783d311a600cc46b81ed10960974127807504561fdc17a80c517ba0e3c17d8863057e02c414681b50a3107b604f87f70d92263c1e988d311ae1b9c37283af0b8a22bc5f0858903da06fc01d839911ee080a0f6c6a311ae027c17a87f7018a1b241e988d3193e1b9c24486e5075e171442588af02f62fec0cb839900ee01a47018101058607b440a846b1676013c37f8bb087330bd435180c511ea1ae446b884b17ba301c45c86970d2609d438c8535110a088c1cc4bfb90c623dc13e4bdd813e22bc3428bdc97c3027c17a88af0382072401d85190d0a00cc0628bdd9c06301c47b45199aba23f429786a30d1e1a5c28c80c5180e31740d3498f813e1b243fb86e50b8a212c457825f102a2f3447488d3131e164c01a8af503820ce41ca805717692f362cb8d0c976b281c0fc4bab84ea374a1e9c3d3013d2e96306855a940716545014a91829e2a425cdc14f11692d560f482ac9097212c04f88af19ed2c4e20d86e895f7345c03a4a5b853e296a53ec6350b0a1c624cec5150d35261657d813d10bd25ce1a38dea82331b5408c48db8b0a1c5a46cc58d0aa9227e45a8d5100e91ebe36b851b0c46170a346c58d04d217ac311866486b322f445642d98a3a1704139869a852b1b5431a875e813f0a54418809f10f223646da881506b20b6455082b711a61a3437b42d990960b6434e8d648ebf16142c681f085b3212c40a803310f229f446d817711a61d7c16c88fc8ebf260c252849d1bc2152628b890886b3205414a8831013e21e446c8db506b2234c0bb884b056e1524346c68516a915262f982b70c0e1eba1acc7f70d3a2a842fa884b11ae08fc16c85890ebe15f444f8b1305f50b6646b869d006629f41ac88da852b236404f88151b6a39cc5508171109507c638c87170cca389c094821b11720bba08cc5850a92261205ec0bd024a046418a4117842e045a04fc8d90fee0b64418829f1736235c4ce8a3704aa027c431899503e20a5417180b1051a25cc34688da92e71b544b989890b3229fc3428d231305027e4ce8a37027a099c5cd829f05ea027c3f982b51029027e46b88db1a36027a57dcabb06220b8457e4adf917a0c5a0f8c29f15be07c457d4b9b84d226766e5881485b3236416c899d11ad2aee14d8313063209b445e499d82ea05c4469896510950b6617a88d902ea05c4469884b17a20b6446d49638d3a17bc4c147af98461be216cc7af10c621e446c817110960acc367857f00661fdc16c8815136e0afc4ce47af82e200cc5e386cf16b21ebc16b894b02fa18446cb895596e62d8415748c781620a32346c033053e1a34463890d113e0104309856711b205ec0cb854115fa19d459c82bf053e033c40a80b1056a28dc6f8490d8c26159c19f8c9715751a3614f81f1016a0d2c3678b9f17720afc2568a13050e0a321aec0330f5d027e43c8033013e1a34486886306ba255449b860d0f5d25560bd8b9a86bb0d740bd8b5886bb234c2b9868d0d2e21e414f835d0082163c4aa81c70aa6212c115860d18e50d76469857310f20a7c1ae495592aa21e2486c29f04e609d40cd82951ae6221204fcba512c6027c4698879053e24344318a8906bb227c57d832900662f1c0bb894b136a212c6cb825b037e009c1ae836108520f9c5af490d853e1f3414a890c813f21e414f869d0a2a162404f8ba512862d725d2c17b03362e6e5ac8862813f162404f49638aba15f42b9889f11a6027e43c804112c6290c14f8815136e0ad440580cf07c2354c04f833319a12c4e02087d711ed1d7e11f88f1060204140b8883102d623f453085c50ebe2c4c3284b95853a28925c8c29d03362a225aac03314fa236c3fb817510622d54520881496af15d45a5c0b100e9290614e86ff1a66301c59d80691cad0d661ac86b916a90d66019856714fa236c3fb88af1696212c11f88f106020afc08288151a0a17142e585db11ee05c416082c302d607a44188a4107ae2e4437f89190e4e0a7403b86d30f0a1d3c3c98c07055a029c442869708ea230429a8bf5113e2bec1918358969700cc53e86ed11b61fdc5a5883116aa205414e8603056e26fc69d8bd5091237842ac8d89064616545658339118e36446c280b5036a22e41464b55806622bc43188f700412d2e5a58245035200cc2b38a7d0dda1fdc4578b55016a2f9c5e98301102a0afc64589bf17aa06c46f0817b0ab2362414b8aed05a20d8a5aac279118e2b7c12280330ace22bc5f58be717a605a41628c8b0e4e0f5c0d8874f0c9e029c29e8a829697218c47b893495732ae414749dd84ce2a32001c00313b92656001899483e3000c0f8499d800626722efc0030bbd198600186609687000c6ca4b3b80063322535c00314d52c660018ce6962b000c58c436780060d9a581c00316290a56001829495fb000c7224af7800638ea577c003181919ce001867292c7000c4b14a37800628da4ecc00313b1045e00181168fa3000c3e84aed8006314a56dc00316a91f3600187cc9283000c4a04ad580062f7249cc0031271231600188c48637000c18d432180060c821cdc003073525c60018970873b000c1ce431f80060c7a1c8c0030721) (q (ReplayFast.packedGroup 6 0x2cc03a8a1106fe0ff4249845509c50fd606288bf09260fd21e7c8bb079e0f242e8855e920f100445a487389fe026427d40c58a8e0312415c6b7099230c23e2c3fb0cd903160628643823222622e9c45707960f2432540c58c8621cc1f686430fe20e2402f806500c60e0c1c388dd1a26117c314834713ca230c0628c110b0e174c3e28672818b03140ba882a91ef132458548dd879a0f2c6fd466f89921c5a321c0330cde190a46bc45b0359211623081530a0919be062882b00660f3c1e4857f0cde193c11d88450566255c0ba88b291a71ab44cd48af8d522432216c6b30859227e17a8c2c821b1b3c086489785ea2912442c105186521e63578ab290c71ab461440c3853e030a418c29b130920b63578dd4902b15ac6ec480f8b02375a3fbc06916311f663548b708faf0a7c54847d188be25ca0a7c14f13b91dee356894a80070a6400146bb87e6336a281c06b168513762c98af488c71374231446989ba11a2232c4dd08c912a626e84a8894f1374253440389ba100a203c4dd080d136626e84d889af137426b409f8a06027a27ec4fd013d1406280809e89ff13fc04f44fb89f6027a282c505013d05460a8809e82ab055404f413b8276027a09fc13f013d05060a0809e8987130c04f449b8936027a24cc499013d054e0a9809e89eb13d404f445d88ba027a22dc45b013d1186230809e89e713cc04f44f789ee027a27cc4f9013d1006200809e87fb0ff404f43fb87f6027a278c4f1013d13be277809e8997132c04f44cd899a027a263c4c7013d1316262809e8993132404f43f787ee027a250c4a1013d127e24f809e87e30fc404f4147828e027a0a5c14b013d128e251809e89db13b404f414d829a027a35ac62313d119be1e683cf0d821b5438388c2818b03142a38119113219bc2e986b50d7619cc36c869d0df20ad440746bb8d3a17bc36b86f48d6b151c08c88990cde174c34e86b50ce617bc3e446b5891212641fa809e8ba71a7430087ca87eb115460b40c58232226443985d3013e1fc402080c50daa151c31a866f0d3a163c1e683cb08aa33f4455834707ea117c4fd89e50f8a27422e9c5d307da230a2e9c66f0a8e174c28a81191132163c35d87f1105a2b6c251880e8ce7004c00880090ef5174e08c8899079a0f2c019844508b6174a337c547023222642c7866f10ba19cc43987f100820b041c7822b15ca25ba339c8b30a8e046444c858f02ee211412d89e30fe1190e45d87d10c86230a337c547023222642c787f100821f5a2afc5730c8d0eae31483470aad06b667e88aa823304642be81ad1056151c60a85c507960f2422b835706460ca429888b28233046404f81ad10560d3c2a388bb0b1a157c4618585075619bc1a486b50aaa1a3c0cc87d500e919be33987f08abf00cc32141198066190c22c83cb0792157c19181191c1a22ea08cc8c309ba151c3378577023222ca337c55f064611641e583c906ad046608c8831117d157e22c83cb0792157c459864b8aee25a22afc1ad1056151c2c48831117e14541e783c90fb2336445d85c50afa191a1afc819117d06b61a7858300660f241e587f108ae0d7c1ab83231a6a0ca445981ad013e0f3433741ad806606b42af86438d9e2f2a2afc5470c52230c37684c9134e383c15f822913a6028c05a8bc510b906b60198cf51186132422e8547006606bc0d6855f112e028c05a828110b9157e28a83cf07921a0c348853512fa171432588ba8a8f0f341e485470a1222cc32188c30abe027c40a889908b220c445f84e30912330c3fb88ba9063116440cc3cd0792206240ac55f013e0f341e48455102a22fc40cc49309c520562a3850911661fdc45d850709551fde2af809f08aa190c46185470a1222cc1e783c90ace305c3238489092617144bf88be8abf151c28488b30c86230c2af88bb0fee205442287f1103205c4415481590621fc23fbc5470a22017c1e783cb079200cc44c856d08ae15141af8727035a1cec015455f8a8e14244598511079e0f242b3855f10e61fdc327823f0e45157e3f88567079e0f2c019881510ba157c14f88628abf205442e81530c86230c31d85470a1222cc2af806f099a0ba438e83170a7229fc36d871b134e22ac43c83c9168a357419185951132114452a48798ace0f3c1e5803310c720ac0c285448abf218c2af86431186218c15f88b5126a241c4154863862e28dc4628863105520560a98643118618ec14d8b51102a20ac58b88c510c705c4422481585ca1ae458884cd146d190e01985470cea2f2a2a3c0330a8e22cc2b086428a8f00cc2a388bb0ace190a2a3c81510560f3c1e580330c86151c2b6817b11321fc42c9804110c621cc43c81c504560a741c7885c90f301040e1486384d2296a40cc59308c201041fd837f069a206446183ed10e6212e13489e290330fec4dc882d1a992056019856f0c851fde2b780330c861fc43fb88bb02e221142b783cb00660f3c2a2818510ba19d41e68707118619e440a809f10620d2c44c8ab3103222aa418c5f907f611842c8866d11ba1cd441684cd0a05205622a8c170912124c66188be8fef15bc1e783c9048a193a321c3cb079e14fa28ccded12250f4e0ba8838818b321401980c5134620020dac2d714c9027e04f81b5106222bc473439984ba093c03a40c395fa065c061896c8407345c2ef41ed8dba) (ReplayFast.packedGroup 6 0xfdc19c46f18bf226ca2dfc32b103114b631d86ed0de214b444182b50dee1a74471817502ee20ec4ac8dcb100114b637885bf0dda293437d86f70912128c34e845711c60ca40b784231a8a19dc206852c949b0adc42a8a4d0d3a3402526c2b710aa1bc437686f5148a05dc471851702e214bc2c9883a8de317d42fe8a648b7f16fc41d88a90de2251473045bf915229542cb86f1128a16fc47146f1856e215452686f114aa05dc471859118b12996680885494b70fec0a384610a0929565228a4d8eae21546338d00948b127459145bf8bd605dc42a82b704be07dc2df86648e1f0cfc2848329156a2a0c51c853f0ac61c3c1ab81110426270431e8066947f165c1fd83809457124c22a8a1e816f02b467080b700e9282e31d8a0b11de2cfc50f84970836226431d803314471b244898cd300bd287e59f86e7150e1bac36283ad1132230a505cca518cd28166318cad071208c416482fa93f709cc13a87ba93d3184c63d83e516f215124f2c56d18ed2776160802091af23c40b582c311ad14b6080892d0e4e0ab4155820d0791052e0a58074876314b41d8866293a714bc332822714d926e626288da9157217c18288aa936f086c10b8b0f0c6126ae27f83b3013d269e24f86f4934718b403a498f85da133438d4949899210e208dc5851365022e0ff81f70116046c4a449858e6a19a24bec14102aa01d24b9c0fb17f925b61fd837e92d3100404f494b880219a21c7c14d093614020f3c38f05fa020c0f34949844201d23e2c5970f8924ee35b84c90e351e460b487910b52042e15682a9021624b248cc03f038524364a0866a860f170418345d3875e168c2e948bb88c202d434f83470876068445d462780ea189c33247a58522284c05188d113562a3a3c4c7890f49008e311802291b718d446d48e98f020f0a473ca8b0ded23762f98b9691af24bc1c445198c1a154202fc05f0a31230e02f8dec917f017c473402180be0082459c05f11d1226602f8cf69117017c5ef40e380be038a239c05f08e510d602f84348ae3017c2b8485d80be34a224ac05f0929171e02f85c685b7017c16d483580be322a0f3c05f03cd20c602f8caa9033017c48c47f180be2e322bdc05f0af51e4602f8a228eff017c63f474780be30ba3a1c05f15f11d0602f87408497017c125473780be35b2399c05f17311cc602f8ca08e5b017c640472580be32ca338c05f1971192e02f87368c87017c61c45e380be2fb22e9c05f0bc5157e02f8948871b017c1c6454780be1c92240c05f0e610fd602f877e879f017c52643cd80be1cb21e5c05f0e8d0f2602f87428787017c3c8438980be1cca1c3c05f143d0e0e02f8a3e86bf017c445435996b226d461e817d16910cd61fb8504861b054c27f430b8b1206d2183c19b126d0a4e2be8828833f2f1c5e4811787c60d5c1b0802916bd03ee07d86ed0db21b5c347869d0a3e045c008801300120c6c29985351702180c5b7819f10b2346c2c4814e833f1b6436b896b132a053e0b88bbe822f1a3c34e86010a6a0cd41d883c301f61bb408b8d4f0d821a44349868f0fc6053c14986870d260d6208bc1170d3a1a3c3008535066a0cbc29780fb0dda1b5436c86d706be0ad43f183b10d421b0434386910d261a3c0cf8503060e0c2c1868afd0706201c3e6828f06c6089c334419f87720ec436086910d261a3c0cf82938706201a0cfc6930d1e0a6c14980b1016a02b4240831b0a02118c06c819f008e059c03581de833f067c144836310be0c5a149c29b0d0e1a4434982910526034c1718cff152e12042318500870726d416b8b5901460aac154817b01b6072c0b380a107210d7e347869d0c0214d41dc86fa866f01bc5ad41178d1e1a743008535077203ec15986fa81f71b6436b868f0d3a0cdc4c88b7f104a18041e18535077205c441f8809056e282c51580fb022e03f219bc99106be1a3c48486ed0db21b5c36086870d3a2dfc43f86010a6a281447e833510e20cdc22b8b39057e22bc3c98877165e0e421afc68f12121bb436c86d70d821a744c88b7f0c0223f419b829d0fd50cde43f885705ae2ce2117c831157506b61fe837882330c4c18c82e31189031630a822f0c9d024e260805f0f461e843c3877f0682321a02fc54700bd019622e8b0a80c70ff40aa809e80bf031445f83f511660f3c1fa8389070e0e0c032806300be024c222844b08aa115c6898899068e162c1fd855f06fe00641dc83bb09f61414331866d09961e32049c3f511660f2c1e480930c962262049c093018a22fc40c83fa812706b404981190fe22262049c337035a0fd445986710d42024c46188990b0a15dc1948ba90a4d06b61af81ad066f162c32141ad87ea0f341e585d3066e006446b83cd07960dfc1a381ac8ce7116c21c45d387ea22cc06288bf07720eec331866d0b0a18ac46186c31726174c44c845b0a0a27cc27d40938b160e241c3838300ca018c02f86a10d4a1a9c4618d1310ba16141a387df169a20d433988b907e6024c1da455f8b160e241c3838300ca018c02f844b08aa157c68947f186be0fec3f8435f818a0d7a3f8c58b079a1fc468548ab899a1c723f8c34708b60dda2afc34708b60fec1bb43f58c861fc41fa88dd11550fd62c383470d3e145442782270abe0fd445dc45f099601d450883fd06fd157e22f8347018a22fc1e683c9127a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301c12e8848912b0dec29b83d916d5077e50586b90082030c43b829d0b2a387c1998aed104e02b447282908097282c35c829d0096003c13981930f4e34cc6a08b351812292c0ef8849119a0e5400389f906721564467404b869229445058701018621dc025821d8372209a025c04b1416301c34988b9006a1ae414e88130b7a065c0df821d0e3116f614e8b56809700d414e806b10262cec67080d91026012c0358b3b006a282c0618877053a118c46b81c9112a164c2798a9b0b79235e03b826b04ba005442488d7146a04144784a279a4e026c6974a0b818621dc1f688d093d300ec03a48f788ba23da3d3c03500762a8441347a581860a7406c812d02a20c0403a84851a410aee14e881f0576234405a86bf12ea30ac3dd42bb8d4609e419f8451057605ac393874f156a2a0c08880a6857706a422886a30f4d06e602689890d4606a413a82bb180e06e440f87a511a211443d3c50302b21c3c39147a584ea0a744fe8413032e02da281c61f1472144439141b984ea0aec60380ad000a013414e817711c608b422b8a0b103e00540a388f1019e0afc3d281b905190aee056829d0076095c3518503019d095e0568275053a1ae414882bf13bd013602680c310e20fb445486ff1019013614e8257114a28ec4548adb009a1e9c139819311ea301c0e2825d078e210c59a8a27072a0ce44fc8559114d013651d88a915b6030c4388257114a262414e8a8b057601344f48842809b28ec4548adb053a121402649e9847e23c444c880d0602229c096810501f6033c06c80b508c6128c5e18d0485772a2c51d88a9053a1a1434e8d33114e013444c8842809b095c0618a8b147622a456d829d13d22aec05180b1113a2fd403a8399095a2864698804d05122b7c69b81f50a56180c60582ba95bf088c56f4a8b84ae28ec4548adb053a0f1c45081c50392065c5458399016227a256dc03500761e9c550c273180d28ee061887104ae2ef44524257818621c412b87a71542253e13988f504d6301a12bc0c310e218ec0d48257129e2a8414e803502ee210c12f81bf032e1a8c4c48a3b157622740bd85090a82183456d4adf8d721c8436d8a0695b7065c4f480a30512386c4de49e9853a27a255dc29d016a27a251dc4450896227451d845509912a861f688a884af095c450829d1542363c6ad87a69543097c545c1771085095e14e821704ad262614e855d0ace15b42b088a51142085c4c482578f4e363c4a08257016227a62ba880c931315b42b388a50ac2228414e855d13d2030c4388275015a0fb4454898914c725040e449e9807600d410b87a704ea301c45480c307da21c210bc29d04e6064c59a8d5b042e250412f8d410cfa31640ef41b38d4606ca2b4c2e3118d07963678c4c8367159c0f240c3818615a414e81b3019d07963098dcf167106ce0f280c3053a00ec0d98ade92ef010423080d68ad307940cb856883cb030c001829d03ca28dc18288c68ad302c414489f700e9030e54580c2837306e46b4451388ee135a25dc56900660cfc22889e883cb0a740df80c300762b7a09fc6e50b9a337c392405f82a204fc03a402f869a10c200ac1e511d622640f284bb11da277443486b911d61ff4590805f119a117426480b5087a1a443fe89dd10d2017c46680b503ca12ec47686b911d62c8422e84c9087a1a645858abb1036051c550801501a200bc01b88b9069625da02fc1e511d61b24019844b0816287c5318497091e19ec289805e95770794475881b097623b43fe86ff117e20da550c1e511d6055c531c6c912ff038c48941e593221ff41f688ed03ca206c4bf822d86b605ac497822d0e6d25fe42889dd15420adc4348a63006225fc37b4a6393ba21a442882b71542127437c897f8d0a290458341e591da298c55d81e5098a25fc40d82b702ee21424bfc8df1abe25fa0f2cabb14c623b40f2871b0d722b6a0f2c2bf05fa0bec096850113ba21a445c808f10360adc07a885101b607941534adb93ba21a215cc1e30571298e5318abb8946206a531c6f90d3a237c37d88ed0ffa206c0a38a6309fe13140bb803094c7206c37c869d11be1a0c33e86810df623b43fe8033088a118422e88a51bfe23343878177160e21440188a9514c62e0c03a4ab38cfa2a5e38b871b117208a46ab4a938992257445c893a92bb05441fe809e845b08f41168388832b14740ca83aa8e0705ec0518be4859b140427f83fb08cd07a61fd850481e303c43f1416188c22a4a078c0f1103a014635382d7122626ec0f4805081e303c44018c3d02c2206c1668153053e09a418c8b59056605ec40281770382164c40b42cd987a1a9c40482cd12b9058607886a70816346c5ac8df3178e05845eb818e81e30d7435387030ade061449a870501e219e429d844b08551c0e4468c3d0e0622fc40e47038a2a1c0c510881a94db0fec33147038d3a306440487030912127c24c8acb12d60c8c703470381f6211c53645ab884e1d0c273407b80f60d0c62687850d960fd203dc7030cf601ec2d54999933220222d5c5ab06862a463c383c286a3113c67e8acb06a2138a545c25515f9275e24489d6884f2a2c27340f181e20a0203dc4b30cf201ec21540f1884e03c203dc6750a76313203cc07900f613a2545c08509c529b60b8880494cb054c18b42438486314252aca37062112f624084bc949b) (ReplayFast.packedGroup 6 0x5a43ca885c8f9f1b1436383c2883b107433d40878c92021c32347ad8b2a01044bb8b2503891dde3a7824703560f2405480a5050117963bb826913ee23fc4d186648bab1a9c2b785e4828717540a1829b0fcd1e9e07d8ccc878f03ec1e3461d95fa284430e47a588c200f406c45d582861e9417285d48f4b1e940a188050fce0ad40618853117e20823d2c8050fce050c0a283128bab0afc45188548433066c2c782188a830eb41d48360810f021c1254447926225f428041438f4a12242a08851088e21340a189730ba91e962a08851088e21340a1883f0f4a210c2c887a710a60f5407d869d12e60fb442a86b903e218944028d43093a2dba3d3c83f0286111c42685410f4a210c3f383ed143e215422284550896212405a84c91cb22a4a3d2c457143e214c1ea83ed10aa20142ba86b386b610d22a0c143107e2fbc2bf854117ce06c41088beb020a111c42684d517d615fc09880850ca220142e283ed10aa15d42eac8bf10a515d634e84a31305150641f814317d601f45f3810517a613566c38388888f05d40a1426b82f62d4c0cd4143904220fc01983ed0fce215414e801d084a112c223826b108615dc66f870f100a1d8c0cd8091014206fc03b814319c208ac06c80a30602118c5fa8107026909ae3f3801d0896102c019804104d605bc5c88509122e19ec36986d1079e0cac65a444790421f9c00e8425107e0fb442a829d109a111c02085950862387c1a688050dfe07143d68197144e16f2223c84d10421f9c00e842510860d242238a5084d715cc2b08851012209ac52b444797f2140a0cac58f03290f1e34e899c877703ec15a86f70df212742f78ba6876f1acc53383830a850cee205844709661f3a15ec97d062d0aee1ff87f685131734143c5dd11850a0e18b8311029a0af2127c11f090d0876263850084330a6417188bd146e29a2025c5970095077e12f8bcc837318042f7801081cf131424c8500816f0cf469e40a180760104019801d053a22e4048828d009a028c2288a8e8123066c2e0801d084a0a7460388b90d2e0a3454a8b4a80d70fd465d404b808211844b6401d853a007405a86bf12ea01ac04882bf0142117c025834b03362874612831c8097007405b809104ea0a7450e8197009502de048801d016a1afc07384430252026c14e8975016e0e6c26c87c319c222e205bc01d016a0a7405b40e7803a1a6434184130d7e0a7405a89750d222b5405bc03501220afc4ef806a81430284048812d057e0bf403540a1803a02d4736409b8122007435f80b5053a117404d828313fa065c0cd80a1113601d44bb812906962c2a050c03b02a2035a04dc01d08ba02d414e8cce8123007435f80b5053a284c34c809108ba10f406984cb02a23152048c091003a02d44c685610a121a8c14e828d02f601ac2a08a130d32150c19e8a1508be013419489c1050e12b422283ed0d7e2cbc15d816f09aa245c62a8733007632a42734091803a02d44c6809b009a1164048409b803a02d414e828d032e284c34286970082187422f8b3b0506280c40b409180d6007405a898d053a0a340cb8a130d0a1a5c35f8b2f12ea01341a58287095a02442ba831b073a0e6c1c887bf1642300c1168e250f5902463e18817164200d440e8909019e00540968c8880d7007414e86bf016a25d4061806b108209d450e8b2f0122065c0cd845f0696012a035c0b5053a00d404d806b00de065c6308c548137030c05a829d0aea2022025c29d016a104c05b80a119ba048424180e6803b012c464801d032609cc10e8810803b012c4648177003a012c50586b9053a212404d82751756301c12e81b9000a0cea0dcc3950776014c5da409b90920074505829d0f4e0c6c04d81bf14320e6445c88c68137212450587a70136007414e84850096066c4098b3b0b7a03646988375078d026e00e801b0646012c4648a0b053a097c1db8bcd037e262428486a302f61504293860d0b8a204c12f81f9053a06fc24286b90aea0a246bd8a06803b026c10c88cd0b1a165c0ef88491416253c5058701018621dc14e81b90f4e209c409848500aa00742de421991ae282c35c829d0432066c5d5821d0d2e09cc54a8827143222e403a80b113190876505829d0d722eac3d38c071a8228646d888268433086402580c310ee18ec04d83c700820a742308ce90f49086631d809b00960f1c02088c91416259c40988cf056e1bfc10c8c0b104d08661398a408137282c38080c310ee0a7404d824f180e01a401d82190baa36c4698821c8bab08645058c07109200ec034889d0096232414e85d514c623322eac5d50ac508665058c070076012c464829d0431093e14e827504e6209c1278d3111af077c424424f84ea09cc413829d03be21246c7824f0b7a204a0efc04b02ee232204dc04b1192282c02081df119a026c60386850d262e441a6837d06f611844b3840702ee204c46789bf1091026e020804b11920a7404d82198336071c12e8810813701041a6837b013607220efca0b053a077c6038a6b157e0d340cd41df8082282c14e869704ea09cc4ea8827069a2afc40981c9038a08642de404b94160a7402580410b2a10c470f834d03be233446b8abf180e1a5c34282751406209a46bca0b053a0ccc5768c071a6601a458a41df94160a740208431069a16542b381c9045622541998aed03be)) (q (ReplayFast.packedGroup 6 0x20040bb88d280c727743f583050ffa0dd434e87f90ae61a0c33f867d0066195c38b871b04520afc4be827f01460a943fa806312be110c3f78445067a0d2c19483570c5e0f6451d8500854b27743f583750d3a1fe433e867f0cae1c6c0bb814305661c5c114897d116a1094152849901ce21cc1fe84668caf0dd434e87f913ba1fac262817702860acc152c7e30946358437d8607032109ae18287fd06ea1a743fc85730cfe19f434286570fd60fb440086590e3624ec13584ad054a1fd232cc17702860fb440088b905d61f8c15b84a302962d02135c0330e361c6449d84ad0c1a1fd45fa826b1759195e1ba869d078a2c22326c4a316d10f164ca87e2843308644ea437594c60f141ba83bb0df50dd61e2837507770ad43f1437594c60dd437c87f916ce181c1dd43c594c60f143f583ed0dda200437a89630be61c421e2c7eb07da1bb440083050ffa28ec37a86f90b8a0f140c884c5180208fc51a88f1025a0afc280871d07b219321e2c6010c0e1c421bac7a7019a28ea182c21b10020fb43f58a631716050c4b9871e84df05c40a1421b8e021b5410d826f147617ac41589eb03e21fd43b583fb09de1fbc61884490d1219f4297856d0e1e1fe2137c6d517fa1fe40bb81430eae1f8a10dc6d514c62ff410d85eb0c4a260c340867d0b8630c438c8221099a2c2403a89411295086e531863b043619f4526898284371b54531821b0e2e18b432b850102961f8a10dc6d514c62ff425684c9098a13343fa81910bf61bec205821b0b0a196458487c510f21fba10dc3f70e3219a44c28305012e086c4a0850504de119c1ba808d0789298e25187e2949b1ff42fa87f9149717f41dd41e78582079a4edc9db0e5528ee24c8a3a924317f445c826512421f8a2fbc33f06dd0ec62fb83b09477127c0c849e395b2050a4dfc58b109d218e1958a85178120565e78142846f08ac11b866d0bf317e40a147f78c4a285a3bfc2d312de082c153464b919205d441742098ca20824323456b967e1b9c3758a870d8a0eb43fb436f8d460dba29fc3fb137d0b7e2ca89e281ab15ac30983e307d20f7c42482df01aa1c3438381830cea19dc365877f0a7e0fd40748c5a85bf15ac30983e307d20f7c25984b70c96143c5c28c57102900a61a28b5f0f0a00a42a083f4822b12dc16f8c3710c6221408a4a39896e116452483cc9467126c5054a2787f621123eec6f70cfa1f72512c46109fd288e5ea81428b0320342c0881a943b004c00480110639285628e83209427124c453495781f6255a507c66b076a100c04a81c89417282c24f8d389417300c251896a93fb176432449ed96f6191a2d9c50f0b65277e3518dce93ab27b45124307860e17040cd89ed157103a625a80e8938f021450749c187f613ea4dfc05f013d10ae33f86810be6170c11082ee80f712cc62688490e1a19dc03d842a93770b5c4dd49a38f6e109c1e4499d95ea050a49cc939028501160cd804493030e541cf80cd12c60ad425449778d5e0cfc6278ab492eb12b41ec850092db0fe4336496784c6050a4a7c8b90e3524f610d871891630a7c4588afd05ce09541884909889e23fe205842291d30c4c18c8af3024a086c03a41dd83ba076c10f855291cb0acc0a14771902e1dc4558881c8ee3205c3b888c785660eea3b8c771102d22c6189831905d228da3b8c771103e1f8c14f81770286096c5278b9b06311dc63b888c7100e03c440982d70e0218ec3bd8b9f095a1f8c14f815308ba13fc189809f093e2bcc20288b112791dc6463880705ae03c436786a70352346c4da896f0ef62f245e3835d02ee12c4308895b055e057c3b88b64918f030c3f1485585ea06a40a1808704b63702429c2991606030c4004851925e02941c4484d87da1c3a424c4b118f104c609781310791210e245842284230854519418d8422063241fc6b90d6e21823eac625108630c20f8c7d50c6a1614332885f03e11d7e3ea86350b0a16343af8a370cc9208607d84a31a7512566968494829704ec0a5480587f6293203fc07f00550e8e36783a28fcf030c41447818482271a385c8010a5330f43fa41e58c260792066c6d70199116e36780330556073c3858bc916c1042e1c581d10da2042a0dac6cf03690f9e1f38650877705dc0a1430d8ace184c35383e504fe2ddc386414382862154186884908961e041dd430d90aa0c341ddc8530776116c41043bb90a220fc0ba884d0d3a0eec402445b90a220fc40287e7056a051414f852880c7116c264893b00c622d2186c851107e29ec3c088c7088a132418687e691af11840a980d88247120c09184d68bbb18ec4ac85970cc911be36189c30b9a177453a8cdf0a4211bc1e148c788aa1e022d6c5ad187d226e653842c907b23ec0c582c91b651fce016863e85ff115417f8c3707120564497452b9afe033a294cc710fe504fe364813e8287050c469883c8a33171429585290a32191a428c14313ba20f2421c7190252135a408c4ad10f11fde474832c8f03050c41e86a70fee208440886e7143e2a1c3758b3f0cea1b143ca83230b8a174440c83c3109a05643c087510a6e0cb4054861f0b112046408841b028620f424784970d4e288a408c48f092e106c0a1883d0d4e327c40c815d1b8d1fde3fb841b092e123c4088d870f9d20460a1883d0d4e19ec0b4898110311fde50f86e70d8a) (ReplayFast.packedGroup 6 0x80e22c8cf0835f184c03840938a8e1eac2f340818d963072033c071030a15bc3538c99141224d415f82d5046e019c0d783c504de11541018353028a05c40a183b70926122c248808115c623aa040c185126a0b541408b591412183c11c83a90abe13a4040880f01250ede16a82bf0c1a386c2d5435396422072101c0710c1a1b5438e8719095a19f42d5848904061be2137c23708aa06bc49a82bf00e2183470d823719322664404856f030a1a9c504893505aa0f1403885ab09d21224245823910fe1d5c13742398c1e2dea0d7c18516b2207c0c28b59117e23bc49a86a70ade08dc16a828114123264038852d078a23b4307845514360ea40d78081830a24d416a828114120edc307853b085219ec27486d316f5019e0c28b5910021a9c2b78185046e24d416a82bf14123264038860d0fd60f1411c845500ce1ffc36a871d17d21c6433e835280cf1a9c5ac8a090d92124c59684eb0b4618f40408066847315bc0c28c990d4e282413c893505aa0f143f187eb046e0a045ac8071036208e432183cd0ea211543cc85ad00ce1ccc32084ea847308ac0d4823902860ac415189d8878b1d0c03e808303610d4e0d4827907de1be41518513023a0c4a11bc1a9117e08dc3f1864d0ffd08de45f8185126a2d6464c80710c1a08dc1a988ef103e329415a87a71cc10d4e038860d193224d445f823702a60afc38e8171099a050c1a988c5103a080c18a4237857e08dc404888109461b5438e8719098a19f437a81710f3d0ea620687990eaa0f3a1a9c8c515c108de16089a4835f05a462f407180e210941d44071846e15bc0c283c5046e00f40c2856f0d4e06bc2a280710c9e0d4c3f9873f07d50f460a188cf119221dc1e8869d01f637a2038c24700e10f160d88233126a1d2c087824709a908de32b82368753061435385d50a22317a1bcc3fb0b2219b21b6c5f10c0a2fda159ca7b1012296c4384237869a00f41b681850ade1a9c15988cf11d6320c453846107f61594470859106fe0de40138881046e06c21bcc44b0816320c453846107f6289c2c88489148d0ace1598c3b11da00542b288df075209ba159c18516b20acc468803d030a15bc3538c831152159438588e285670acc1bc85fd028617d401e836d030a15bc3538c8302e622846af8461093213144e04379807a15941bc8575007a06142b786a70e16272c2a24379807a0db40c2856f0d4e151419f88a106f2296c40b43798946205a159c03d056605d4464857510250ace2fa85fd174100f60c2856f007a113c35384590a8a0d043c58755015100f601e85d50a2224bc5024263953213a201ec03d0baa143c28886750a0e06142b789350aca1a9c6c387270e9e02a42b887250d4e1d3c0548c3d02e2050c15f826307aa0acc1bc83a991d62f4443f437986f22204330881c86f325942558870856723bc441896511d9098e3538263040e1dda01ec565007a0f14470403d926a159401e82c110f500f638f85650dbe15bc49a82bf0d4e06142a2833d0baa143c3a580a306da080c01e817104c60afc1158315028a205a131cc7503621924327808107521fcc2f387490e7500f646f878f007a0acc18a826315a50ace36a8afd027a24c468b85130cfa2f8a101c2b304dd00f636a86b717d2117c49282030c4a10fc1ff803d1c6a1a0c1bc833116651e3e46f86d5035222842cd857111921adc5f48925040618946af826d12da38d238fc5651876238a385c0fb0d3a17d44b9859107f6198c24f84990cda243c3448d8286db0db43ff83c5878a195e2ea817110610f162ea8c9f0cea1444373849710b90db62b287f9126a05c416b8c99028620045e887ea864f1704183402987c60c9c1f18a49048e00a4328436982ee050c183806306d21ff43f486ad05ae1b3c384861117922f1c3bd87010e162f14051836d081222444aa436d8ef612b416b86cf16721e3c491846886d30acc18387e905ae1b3c03187010e160f142fe86f70d061e3c3bd84ad00c611a418387e905ae1b3c380870b0d5a26d438480a30c1a0db4491844318760da44a687e4878b0f140a180fb0e3d0f1636a83070fd220040f188d287770b5c61d834716b21c240bd8ba4860f195c3f587f70532018c1e287fd15ce00cc183856707762f1c5e4861303ca2e7c42487f5057e2cbc3c987ed1056050c15988550fc520ae2b387118b662dec0f589ec87770eec42943078532018c183880116060b9415989d50e210c1e41586cf060d20ae14c857d0ae61fbc10c87f8860f066c14c8033060e1fe40bb814304b607040df858f004e1fbc1948a3c8fef018c1e287fd15ce195c3f580330fca28bc584869d01f605c40b481430c062f4442388010912361c39387850fee14543e485350fde0c8c46583e31be91fde30980d51946193c27184eb048e041c1c4476b96f6193c2758737848e1d0a1e2c7371612195c1e287ea8e6f195c3f585f50d3a03ec1dd86f68cb3211c0a1432796be0f3419383ce8caf0fb440086d500c6195c34e87f90fc608b40a18cdf06ea1ff43ab89210fee1c6232bc3ed10021b540318ae70fc608b41ad8143086a0adc3f289610ffa01b41ba873d19be00ac3fc8d3b1486285c2b38d890ab216541918a3d0fdd0dd6036835b0e6e08d41c44305917a0c42135c3ed0fd5018e13580630fd10a9626184fe80c70dd434e87f900c6))) (q (q (ReplayFast.packedGroup 6 0x16c03b80a711722d8c5fa41838082055c0b5816f04ae205c3e18429118103a607188090fc6201c0d684550b920d3c0168803003a10941a6840b00820a74351874f01d204b40978131014e08045fa84df09c22b2c19180cf016201d455f881b0ace08d464940e986020bf410380e9079100b622a856f195a05a44978a610e4e1e7439c802d030608c409883c905fa044c1d34231846237320c1c24517d618fc0c181308b9306b440387e30b92175c00e88028baf038c35988088b9320342b681ad08aa038c40483ed103e201c35c841f103a2644351840b139621e44bb8a83096a17220d6c0e310120fb440f88070d72107c40e89910fc61a8c2f688030ade06b4406834b08ae23dc409840b1396175a0d6c0e31012107c40e899107da207c36387e308c22a4c409834d0896102c366863100ea28441fe81ad14b21412318c6b905d618c438d84c5141625ac1f885048d9b1ae4096805f17d60bac68a881a8d8f1ae44c745ed81c620241f6881f100e1ae43f1829d003a10941a685ed08c201041b3881702ee121402f8ced0f4a01d22f6c0e310121f8c403801d0816112c20f881d103e1ae44c886a3101a272c4c485d790f225dc54181110b9314444e4441f9226107c3f186a30bda287c37385d10bae172433a86c70ad61f3c40c8d870ea20564401861f0152007440345ed8dc2179624784970d460e0c6be41a797ea204a071c1a7103a1b243f1893f02a61794364891305aa038c0b488028bcb226440e41a78bca0f7c0d388068bcb0e1404543df8fc605c40618802834f022c1c2869d0a3e1f8c0b88803053e069c40d8bf10b2609a42f289d30381069e68d881f0ace18ec045838502d6298439c87e302e2200c14f810b0d460f7c0a986cd0f5a203422b81a712d611ac073881907b21014192836100ee00aa0d3c08b070a05c440187e30d460a7c0a987ad0d9a09e407d89630ab2122419183391596001c0d3893b10250f7e1c2817110061f8c458816b0216245c34e84550e66260421583df08d61034369867b0a0e17b46e1896a8bdb1a743798b1d09510f7e0858727125a20643bf83df1436176c1e480830ca1022e3ba881b102e22343f1880304d20a7c0bb844f11ca17b404583188eeb22343b8880285c30a6c472893915fa0b8412883108ee708a402f472582ba1d1c391449587421f1a1c6c495197e34b41c687248ebb0fdc6c647578632022c1884047800a011c06c4755803a21820bfc18902fe208a3a5c39f0db61f522d8c0330cf616c41564749802a20da126c0330ac2142417d82fd19ca020c126473f8b263162366c69d0c02127c4c1442b986e30121e6c6d70d99050e1e68142870b0e140a1436d86da050a0f1c42b028507760f181dc8507078c1414485890a050a0efc1df02851cee410814287830f040a146f18de2050a39ac8dd02851c7e4c281428237046c0a1408b8116050a19bc1e3066d1c2e520814287330e640a141198232050a366c9a902851afe44f81428d631fec0a1466f9366050a006c00d0285198669d81428caf38940a1464d90fa050a320c1e3169d18f60f18cd08c2f29bc0a1460f9b0a050a305c9610285181e6c4814289bb13740a1460591e6050a301c757028517fe521814288a7114c0a142d185a2050a291c523028517f62ff81428be728640a145f1966e050a2f6ca4f028517860f18ba08bab27140a145af918a050a2bacb8b028515c63de81428acb1cd40a1453b959e050a287c98b0285013e027814283af075c0a141d583aa050a0f7c1ef02850996132814284a7094c0a1425184a2050a274c5f3028513562f881428963078c305405580aa050a15bc2b70285096e12d814280b3078c02c427183c609c20edc1e303b507f60fe814283f307e40a141fb83f6050a02bc0570285014e0298142895718140a144738c0e050a0fbc1f7028507fe0ff814288b717b40a1444f8bfa050a214c6030285097612e814284bf097c0a1426184c2050a158c2b102850f6e35b866e878b115c6f3438d8bc234b43e743558a12279200ac0151035084e22e84fe834f22d417381a71a31074e1148598802b1ff400a829f076d047e05180b3178a28dc5dd4015802a21fc0a283c511d60ad408f84a31b960c4c07b8121146d047e1e288eb002a21fc15a88b111da030c434811f02bf0b5c22d411f802a21fc06188690d4e047c22283c511d60ad445888ed187a233440588a5028a050c6ee82bf0a562f144b78997004e1b3c1ae8bc90ef6084c4ad82af02be16bc1ed81d30ee61dd43c3835507190f1600a887f028a0fba035c7f1022601aa08fc3c511be005443f81450fae034c06c811f0d3a23ac1f7c89905ab225c0a1411f802a21fc01a80a3023e0ad415888eb05aa050a1f5c6c91b420aa216ac041002a21fc0618869006a2f144da82bf05aa23b41f58a65146e06ec2668caf16b90fae24684730d621d7406e411f802a21fc0618869014605145e282bf079a0c3c668811f146d0f361588ddc878b0f1406980a3079a21a406183b6879b005443f8177028625645e282b117750f160a283b7802a21fa1d9c09f09fe0ecc20243a992ae050a1c2c0fb0f350d4e14f806f027a2bda137c213042a25ba0fac1f5028508e635f8306846f215c00e88248407103425886cd070a1a8438386171592268c4218203084e0e243a28bdb125d) (ReplayFast.packedGroup 6 0x221464441f184b6239418c41d5856200a2013c0271001050e07d8814823f1ecc1c4862115d1009e08f88e3004e28c208fc143023e396c477414789320a920a1c0271549047e01388bf1075026e199897a804f009c12b809b11de050c1f788828137026c4ee811f11c60974441411f83aa10a42e2811f03520af43a4802703e20bc41f0801b0052026c0a380fd056a0e5c44142f1804e06a415e8749023e07542e2842903e2180404d83e106720e5c020888305bf0a7c46b41f1813607c444187a704ff0ad401441f18ace08fc0108301059634120eac11f0d3a03ec37a408b88be18a4045414393ba026a08fcca5004f06a459088ef05be2c84477802711c600a40ea8b2111de009c471809b03e20c8c01480fb04fe220c14f82b5028a050c37e8bb309122b2c468880b023e2c1419c41f18136009c4718b2111de00a40ea81f1110609fe6318e390af507c659088ef004e238c0ea855902872c84477802711c603ec15a86fd028a0a7c04d8279148a358c07b80fd01c228dc18782bf15e614ac01a8058804f026c01389dd1105009e01481a903e21d242b9827f11520ca40bb8183004e050a13fc029008205dc0a1c145053e026c0a182bf0a5509760bb825b046b372c01441f196420af4477409b8136399c400809b03e220ec43680c3110608d44718029045a075211ac1f1107621b40618883013600a4296874919be0dd204dc80110da07c441d825d046a1a7404d827e85bf1d2415ec52d005109fe14e85c10a2a066c2c48943005e2d7204dc86d03e220ec04d8425069a097414e827f1152118402085951c3e0df419983650f7509fe43681f11076026c12e844b081608d4019833f10f22a0c08889c9005205ac39d425d91c608d40f8883b10da00cc0bb880101860a7404d8883089600a4652852d056e051c07e874902c201542b988a913f621342e0819b172a2eac6a082f10f76285467c4235900221b40f8883b053a08d40b08257828e00a211ac1f1107623bc43688b311c61b2404d8425069229442f286e6805f026c2128461008200bc1b3423180be0364069803b169507c60b8817511c600a40f881d5005a23ba0eac2b7075106760ce81d5166907c601488ed0a5a22fc4774073889a01ca0f6c3dd0c9d073639d8028829b053401441ad84de1924102820712dd06ae0aa8968834f1a84237419f86462e3c28c418387c611641b040458daa011208dca8110cd03c63508bc68143096c16f408b8b1e01040ca87d112e100b659f8795193e361c1e14029805220740168b3f0f2a327c1e18d87005220740168795167e226401986c912f21c946be402d80522074016881b0116200c050880907da226440f8915023502462c6819b12660242050c02d1036022c401858d0052207413480f1103e16143e383b50cd6171405086c9116a2cb420040f18116200c014881d0fc603c40a983ee81e300a459840e38b1a038c074c6a10d8618343158709057e0af2071cd9d0cc9028653e84410dba25aa045c81b005a223428a83a102e217e4297867f0fc6206c2fc802d0742022c40483ed03e2207a045c029103a17e401682f512ce125440f879702a615c2030cc370ce10116227875e805300a40168061102e1a740228809057210a42ff880302d227343e48001103616043b6888b17d609145f389dd17a620d45c4404580c2205c34e80fb006600a401688e507be201c07481710fc6207c401816b0c6a22243228589125e01144c380a313a2247c0f640618052231c016880905720fb43f1881f02ea200c0b78cdf00021d643b6805b100e066c14e808b0121016e01982c104fa063c030877f0416037436982a8805300b401486850d3a205c019805b10120fb43f1881f02ea05dc401816f00021db40508807058209f46ba818e8143066c14e8c070117028412e81be80b700a434e808a80931b444494045805a222413f82bf0c861c6c03b84ad0bbe069a014c0e3101200a440d8049103e011402d880701d30b5c0168b591376073c0b881cd17ae2d9202dc0e3101200a440d83df008b15d44b3844f07822e7437b402981c62024014877501f61e9c0668da7093225aa014c049005a00a4403805b10060a6406187710432011202dc02d009200a44038455103e1a842bf8175102e03ec28a83df0cb210a424485350f920c8c4068acb033d00a622a881f0d9e1a8401682d701e2204c314805b0afe2df413e827f0ef62edc4cb835d010205ec05184ad0c1a03a440b8029101a248c34a83ba81d315fc4098455103e1a8401686190d7a203419e8a39033e0c941e7405b81e2204c31486cf10061dc428a830a809300b436a805b128e1be46d3881b0dbe012424c8a0b019a13a440b877102e6200a024c5c5005a1b5431a84a908ee11ec0248717057e201c30686a701d215fc13e81ab0c9103a640188b10fc5038e4c886f7005a26441f6881f00b6206c31a87e30dbe1be46d3848901c61c5c38d862f057e25ac24c847917ce200c07488071172066c14e82d900762eac3e18431096217ca074c6a704fa09fc71c82fe81c700b41f6881f0c6a0bd423b84a91416132426685b50882146c15f8be710061f4c54a819b05dd016e46d8be30dee369c23b8ce2805b038c40489dd01c620241f6881f100e1ae420f881d13221f8c0d685c9069e00b4401801d03061cbc393875301d2)) (q (ReplayFast.packedGroup 6 0x30c14f82b507521c04470831911d2096c0908028875300a415a83a911be09a466543a9818621944e185d911a50ad645880268243247c14f81451b960ad40678a37062600d4090863c871f05c40ea42b982e2234a101c48b040508d611a82b904fe238215cc7f90f2e08d40a982b881fb03f401442b180520ac407b435787fe39321aacabd0b850cd66af8b2b11d50be64bc8913167e125c3c842cd919e30f443542b991321afa14ac49d00510a2e5198028843b003c45341a18342154a109c5110515051e0eb85c280a7130c109400f80c6014c36c8499001e15d417a89730c76054c513814708ba0d2401482b50df61be41178ad1043a1714340867d053e03dc24180e1071e217c32e8653062a154415f8295126a20ca14ac1730ac620a210ec00f00a6126437d831910be197c10e414780a612644b9800f0aea054c513814709fe131c282840100ea12b41a4817711422324205817110f220cc315819911b1003e0078053093225cc01482950c05014e02983df12e50a5601381770469014e029800f004e08d40bb80290946180a11ec05f08ba2bda11ac3ed10f507462b0856f1065014e02981d10051086e2f587af157a22da100c45d0d0619f426589ee83df054c56641d189460ad46c9409784d21f12029c05301ce025a0d5c22b1979025e04b81ef12e615d40b98e34830f115c5d14097812e014c073cd4f0051025e5df8269046a018a046c5fb0012004c008831d064218ec5c0844f156e0742029c63b14962e02007c63b001e02342278053098a3742029c09700a6111c48381aa812f003c0b6408d801e1b7c0468097030d0236029821b02a6003c36f80e71416014c046821b0daa2ff42238a27099a217c03a86690cda161438a89f70b35061e0298401116a1b544c181ab0cfa133457d416d8dbe025a046c2591619014e36a8053011a05b424f83f714a60cd411e805f043505b60c386d5011a014c0078013001200440c8831b063a05b425684c9099a378c10089830cfa0ae45d18ab505290ae61fd823d18810a5600786d5011a061c1008bfd1c6a0a54153c175177d08f6316893d0cd10806007818703dd05b600781870dbe282c0b641ef8dbe282a0b6c08d00a61b540b64187811a014c36a84c5093205b627f88731566260a046c08d0d4605b452581868313004c004801103222efc18e804a82db17ec029800f02da06244e0849900260024008844b07521adc4134189899213142258de282db17ec007816d099213146f18451174505b636a806308ae05b20c3c5fb0bea014c00786d51c6a131424c89c109f613fc43981ab11420f640c38189152d023622785fb001e1b5431d88db098a2e04009800900220c8418e820080a7003c36a808d098a13b45fe80530bf607bc2274201953a07460b98bbe80a7086c04686d509da2ff40298295099a13cc2c28aad0e3d014e04684ed0daa2ff427984f5098a1334264800f03a223246f183c10c5a01d40ba817700a620bc2b28a8c83a31b54230808d09da2ff4256840b03a221e445041d1811a13b437d817701d70adc014408d888a003c36a88db011a0f641fb840107f613dc5fe818701d611740b68a010356062438b860d0ca618b44c180750d0604842438de306aa38d20c4c2bf0daa2ff446d800f0cfa1a2c389898307821714227856310ca15b419f81ef08d6242c06d827d054e0d5c0c481d1064a20620f7c1771c6906ae36a871b0e3a19f43298982830f1ae44a740eb8daa236c04683fb069613dc1fb800f0322061c04684f709f20b32046c00f0dbe03ac046871d0c5a052e0a58028811b023400786df00c60544075c50101ce282a046c00f0dbe023404bc4991415023636a88db011a018c22e8a0108c205b445c82bf001e1c045fe8501025a2a5c04b8d570e26294c33482010782113c205817710ca21e447c82f9047a38d41e5846b1a95023636a800f011a140454b867d0d16294c5f18b7f121603ac014408d8932127c5bf400f8daa18942f5800f0e2e19f44c1808d09ee07ba046c625001e1c7404681ab1169023636a800f11b618942f5871d0e2e0f046b786b91aae027c1fd821b02da0cfc22483d905de04942b68c7d01a1003e1ef86250bd60f3c33484cd0daa26dc03a808d13e6217c38f8d9313061a0433e85c30e32190415c800f145a03d21e7c4cd0bd61b542778401130601d4340867d1b9107be36a85eb0cd21c5c47386890cfa22ac2e1898303de128c15c43c18daa0f6c1e0889d083e0f721e0c6d507b60fec1e085eb13d619a42c88597105e0f3c26685e10e3d0f3e36a83db0e3a025c220809e87831b541ed83cf078211044e043c187f61b541ed84c51bc60f04220c4610fe9107e26284cd0daa0f6c22083cf1bc62ff42fd83f7083d110636a83db099a17ac1ef8bfd13061a0433e85c30e32088403a8401083f19a44a0864a87bb1b541ed88db0e2e19f41ee83df894600a21eec6d517fa2ebc4c143cf8932127c6f143c18bf6127c334833514a624f44f943bb91321ffa1d4c31f063a11142258949104d0e9e18d81750cae1efa108c64f13fa0e9a01ec115007a08443828934874f0f8c453439782ee2382108c5ab0f6e186c33a82110e190d9e2c7884e86cb29ec440436193322092185c857183221a217fc85f14c90bc64dc8026857b30f441742a582e21d2212ec0331b2e) (q (ReplayFast.packedGroup 6 0x22c03a80bd088604a408e8314811b18ac2c5822f156e02341ab88bd008601d41bd81390cb60c521bec08f0b16003c6f18c3d10b208bc55b846506ee0df41ff8042846b09a40e5408f944208d4047844f04fe05dc41982690847072c3fc408f86b2023a11ac08f144208d41acc27f052a1bea11ac1a9155a113a0e5c29f028a0c62047ca21011e1a340e588a102ea20a20e5ca21011e072c2f58235001e1a3441984590a7618ec17a87f9045e2b4408a835883971a840078459011e17ac29d820b03960ca41a884230cee2b240b7892d0559150e2c68a0c811f288431d808f1abe143e0738e34811f003c29f8175177e09fc2c6826902ee113c28781ff011e100a29fc5fb01cd14ee244852d84fe1bea28cc58b1b7113e643f800f110113d63a3852689e710d446c44ed809e03e209dc66d0a0204ec2b244df8b1629b20a1c143133221fc0ba8a2110f5050e0a1802d11020f7c26f44e1888a112c27f83a910ed050e2bf8455133205a448b878b02ea05c443d80eb028610a428a869d0f92122429a887106460f8c4848df489bf05d40b8887b01d6050a26dc2050c9d12c621f81270961134e25284d281b318342424037806e036204ec51b08f212742ad83a9069100fe01f83fd009e027226cc075073224620e9c49d03a61252269c29516fd133e25683a9156a21da266c67d0d0a22b41758074899319fc33e82ed0929131e27f8873027601d2262c02501f9130e4a088748973116c38f40f38c1a17dc21a402981e600a207cc0f9005103d607a802881ef03dc014413b827600a2250c4a10051126e24d8028826f04dc0144139827200a2027c04f005103be077802880ab01540144149829200a20a2c1450051015e02b8028894b129401440ed81da00a2070c0e10051037e06f802885e71c0417944b18e021362254c7010971128e3808636893f1c0426d40278e42009a24ec717004d125638d8026890f1c6401344858e3a009a23dc4cd004d11e6317802688df134c01342e985d2009a173c2e7004d0bae175802685db0bb4013444d899e009a224c633004d0b961728026888f18b401344418c4a009a21ac585004d10be38a8026884f18d4013441f8dba009a206c6db004d0f7635b802687b71ae401341158d5a045206ac6a901a90f06357884c875b1abc38743a78d421c1a16ec2dd14b90e9636885b0870f125c43143758d462a9a0c1c57d030508c614e823086db118429f435b853618721a8c40d10850cd62c388ba86431b0c38442198532086217ec9890f81085e2c9821685ef11844ae40238742008a168c25f0c2d0ade28f833484cb2394358424d8bf20db2116c0fb0cb1083e14d8568841717ac3d741df84162d920b6c8e51585057600a8dba804b023c01241318df21bdc274816c812300cc048412f803a29442128348812328a44fc8bf880db083c5ba4045898a009a015c063002f08b400b805b00da2644015802905ee115417a81df09ce109c271812f0262057421a883f1046099428f8cdf01221de41c483b7058609340224265856e21946b58a230dfa182c4e883b70c0e0f8c2ca885a8263115401984e7025e138c213826512de0b2409883890e8a1d4466f80a906a22b2c1d2832c84cb05643938131059235d20efc05b002e00a415b899105ea122440a860301220eda0c9c5ad0abd02460198375125e337c0ac8a2910c9005e02d8029045a01b417a80170c060eb41db40178056016c0488029045a01b44c8845505ea122427183d9002e064c1db83ad00d9064e35c853b0e9609945774017893a12944ff8011002e2efc19083a702ea1a7471a415d88aa138c5fa83511596029c4e483a5134102461ad822d00da1ae41838279132200a400e819317ea27240b7838680b708b4048863b05ee1ffc01580330052115435982fd06b620e402d802681230bdc17a83b70122222c41c409185ee00ac17a83b70ffe00cc1ba835b0ea224bc0ac8a2910d6029c5fa801c80570bdc015406d87da009a015c4ad006600a41f68027012218ec03681df13220eb41ba87870e7a08b4445892f19be0adc015815902ba28a44328d6b0c0a208c51185ff0dfa21642a185170ab20b44191818306810eb61d6892f06e90eb635c8307132200cc036802902ae05ac0b7815902d205741ba82b70f0e1cf4015838710661a742148a230cc21bf45df84890c0e15642ae832303062b2c41483410a861f221c3c2b70dfe0a7400e870b0d2e1a1416887bf006a183c1e042d18cc21ea432b41df812218ec1f6802700660d6c01487ff086a0dd41168839125e337c0ab815911c228a443586b90dfe0a7400e886f16221094168803505d6118c59d80d881230fb4013803308aa0d6c01482f5076e0e1c3ff8435045a20e402dc25f00b62384391859302ae0564514886b0dfe0a746c7886e80b720e40b78cdf00021d643bc876d012221ac160824d00b502463ff803304f20a7400e89c90122077c2058d3f085d0e1e0148991045a0adc22786030c16239c33e862d0c4a1c6c00b81e1057e246c0fb42fd8d42309a17bc45509261b9c2468dbd150e1b141d682fd07ea14942b58493145615f444383e305ee264c09842fd891a36f417e82fb025e0e1c51543cf8b3a07e21e5c033036d0f0624285bc83271ae414e8273032623d46a08398821304244ad43a98992009a090c2f512a6) (ReplayFast.packedGroup 6 0x120c2d784ed03460c5208ecc3d08960bd421585ab01fa12b408ac04f03461252084c59f069206d42a880450c1a35c4280403d87961fe4019814504fe00f4061829f039621941898267057e068c4cb8bc5187a04241d1403d8ff2051401e853b077e19f434083b90dae0bd4419811502e20b8208ac8330af2237c22a85a110ca0474306807108f22df410181150ed50476432883311be00cc2e18abd045e156c2a9833d0b3e240c1a38371023a2322117c1af04aa24d201ec4550a761fe41df867d07721b5c17a803300720fcc13f822f10ca08d44198071126a183415f803d090d0fce2ae81d110961dba0ebc9670d061a142f881f703fe075c07780ed009e015403a8315158e0e721e5c3df0a590efe1dc86d704fe1bda1dcc3590a1d0e5e02280e481830304282437f885e14021bec501001219a2182c60d00e210d208cc119027205242d7830486f7052403a437782aa31ba1abc05f12d201d21a9c2eb051d0cc637b86f91b4e13a414a8e34863f013c03a4255857e121a0ddc1530076068c18b8269146e09540dd847b090a29fc2cc8d5d081a125218ec3ff0cd10c1e17283db090d0bfe2138435034602f411242df88ba11ec3a642a7884e11e420683550ab509de2a8821b069108a6136831682c7035c0b14225886a121a0b1c14502c50886172831682c70a6c0b1417380aa03f20b1c16d0231035e0618284813720e445388e10b2a145406b83ab119e1a943ff80410896058c23081671102306421382570135047669e80d081af20e445387ff023a066c435819902f601045f280a301ae017c1e540d7802e22040a2829f01ad04760cd886b033205ec3ff8041023a118205bc0b70ffd0496341841314060c7a05bc57d114e15cc470857f1072159c04588cf08960104218886b0d4e049423081671102306421382570796026e06880b711a9022e04d808a82cf010416f41258afa229c2bf88390ace04943ff8163802e220414f8a88824b15f4453857f1072159c0bd8199033621ac3ff8041023b005c440829f15fa2f9405180ce815f23841f6888102ee096c3ff816d0395011e0a9814304d2030c14f8317008e007c2c9840109ee25440d18229024a0bca023c00f11c2050c04b88a70912011c222845d1202233a023c153053e09a418b8143012e02bc0928046815f0d4c00788e1018621ac3538153053e09a418b8143012e0474277840100ea068c1148225044219946b986cf0b1a14241a5867b0876199c20480af087221bc3448166823b0bfc42f81530286027c33483a904520bca023c15310be0c5c00780c1008e047443540c18286027c3348477093e10ba023c27902a610040b180d3008e03020b1c85f0286054c18b840100ea08a4332800f0632164c1cb816c824b04940694143801e126c004863b056e23840bb85fc8013275c004401182862092004c011088e087c004847706da003c00cca7b0ffd002600885b5001100461df801104361a4420f840d04ed004624d831d001200442dc801908b6003c560817280331714244800f0032058c1534019843e0fec1df85c509120d34183846100310c1e00786eb0ffd0046004845b001e0c7410f85c50912165c00882a78dd620e2008c6eb02e5002618e821f077e38d40048597054d0026009801100120c6c50e83fb060d0c7610f83fb077e17a42c88e09143a004c008831b060f0ddc230819084ef28741d483dd087211740c8421f843e18ec560849b056d087e00784890b8a29ec10f424f883e10345d1421f914e23842bb84570652312210dc3a907ba12720b9c17311c1082e22b87ee83bb20e4038886a83b708a425481c90076068e17482e700e9058e2c68427093a121c27781291219025605e82f1084e0252093c3db093904760a982e5117a0b8c200809f08ee2e1c24f40e587b60b9424a40bd884e1a3c20f840d012b28742a8403984fe00e421a84270dda121c174885f05ce01d428c82e5057e127404a8477089a15d437c83490d0215442ad858d02f602664b78aaa812b00e421a84270dda121c174885f05ce01d405e82e5012a002450e8011002628542a8855b0b1a068a04ac00f0072109c3768435090e0ba424e84d705ca217c173807504fe1a342f5821b0cd210cc21b809501320c6406882a2817b17ec1fc86688157049c127408f80220394055408d800e09da021caed0f9900e613f80390db2010c046808f00721b642c5863b05ea0a5456886f90d0206d2046c5c10119010e33e8042811b08bc183401986ee00641bf4043852a1be201cc08f0b1602f404680050072047400883f30bf6343c1ab86fb0a8618ac1dc837b008608bc0d181630dee1a3c343855682c71a0433e8556823b1b5c2f58ddf13cd00e605e808f0b1604742a6854f0a96343c50e85eb041600e40ee8966823b02f4046808f0b16087c29f8010817b023c2c5811d02c6087c05e41638b16058c2a6820b1a1e004a08ec11d0a3a023c2c581db0aaa15440b1867d0416369c00941db8c4602f208ec6d7017b14fc009408d811e162c046811d03b602f410fc6d70bd61f720edc58b063a0fcc00486230bd6082c332821f03b6259a18ec58b001e1ad400485fb0662150c33686630b9e1534117846506ed047604787df017b14fc004408d811e162c18f839d142a0c7418d839106fa18a44df83ab0c5602340d18abf04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc66f891700021e2c3b68343051e063c0ef81ad05a60aa436985c6851f1cbc3a9891717ca09f4054810f0f32299c02488190b8e1ccc144c32b189101fe22a857306520d440c1816f19be29842e3873900fd04c60988009000604fc4404287835a22143a1415d82ba03cc412420f88e610ea0f1c0eb0dee2ffc37c416d884e08920aec0f31ced04a6243849d0252078a018c0eb0dee1be414a803082831104243849d05da135a098c05b001103ce00b8008813f12bc2e3406380b60d82004c009013e018c1c38003118e0ddc0d180f2817f0a3c05f828c81e71bb41898141090a121c278899e80c7027c00480f3053e018a079c00901e60a6c031809e81e70a8c001800901e6054c0bb809f0dda002447283150b5e11ec24a867d026103ce2118009013e0c0c18480f303450556001857302b903ce1ef825481b3369c4e8409f800605dc04f80090182036204fc0030012036404f80f303460ddc0bb816c81e7027c00480d9053e1ffa060c25b0491027e00180d90182005404f8177001209a412440c1813e036400480030ae60304115825b146e11ec242860d13f903060bb8248813f000c0bb80f30012068c0aa80d905d228dc0ea804f013e1004280814303fd027e00480d905d2068c17380f3018207540278155146e000c00a85730ba2027c10784f701f9083e0278501094207fc0fa85bb0c11027e263809f09120f6437186470d820fca060c1d5146e07bc0278155057e083c20082bb08ce0302107c003002a174410740f38012068c06c80f306ee000c0bb81d481e7002406c800306060a7c21781a302aa1b244fa801502ee03ca0a0c313062205043c6420f8d920aac37480db09120ac20d2c0b1041e06941398d80849305340ea831481b3108c06c415185d2217c0a840d9800603641e94231884e103423c848681e7259c18a82e901e6068a0a8c15305d2068c2008151075203020c4c3fd108903ce20089e309720df4022819081b3002400181d5029a05d453d80d9062a259c558874881b307540a68370818f11ec06c402585360462004c00302ee0e1c0048063004a1bb4075825707be04c42418255099900960048063004a0f7422e83df08650096001838705120024007801515ba018c0638231004a1184075825707be1bec27f80450e69009600780eb04ae0f7c07e86fb004a1cd40228500818f2774430400988460a241c38003018e0ea40c484310492005412f80f3088a0024105424983120924001418980060e1c14480c7084a007417880c715620ea422e8257031213fc24483c482a305444b4400987f600243e24189802a109400e81a90312079c42d4249956210c2118c44b081615cc71c8b1f19be0e2412483310a4a171c290823111fd031e06384310fea112c55880f3943e123c24b8cf30811031e14382b3003a095c1d688a7018e15dc0798014875b095c14e8160818f007422585730d4a102c1a488a706520f04565848919be031c2e38521046311c433d40c783360a741ed85270a0e156c30684490c92191c118822b07b206fc28080c7085e2632159c1a9156200540c483490566158448284f28567007455880150896104c2e282b3075a0132241c47b09910a1e14382f193ba21aa0c4c25708c20622079c44b01e60f0433782f10bf90a1e5588cf3167e0a1c209435387b60d4a15ac3fb086a01bc261428988461fac1448881001e03ac1ef82570df60ad43cf4353832e0d4a23bca0703f111be35286a7046d0ace21a866e8513000c22d86df06ca1fac43f8257056613841948c2105120ca461083ff092e2b1222dcab1000510ee2748bbe85ef0f6c24e849505ee1124176807485d7111c1754437881a110410d42c58d22086a037c06f058910ce37683a9043613fc3b9849483d311840f44387870e2c22218c0630ffd0bae1758484870f0e1c211c17700050e1e1c3825707f220e400783df01d61bec2748473056a2efa153c51b068e0a9a04ec427081a02721c3c00302ee095c00183f9070e11840c4888f082506261fd809f0a0a11ec02284a102860624220871e882705bc37586e5092e1b1442e438787f2000c414832908ae0e1c61083ff0b9a102666f83c287ff0ca42bb84f487f305d400142f1883e0bc21f9c60d04350f2e2c58519076a0bfa004c00909f50efe224805e86db0a6c532425384a61594162c47b06d9044608889c885730ea458540038006238444c82b900062c8447042b98006238415c86c913ba219445f87f9000623840198833003a0b06205867b0dce123c24b8724857321ec0a6887b0006238416a88bf106502461608be70121000e001887b002e1fe400788df077e219415c85791bfa159c5c888328573000c43d83ed077e21941ed82b9001e237c11f86ed060223c415f82c3058a121c30683d70c9d0efe00189dd10f50cc6010830105921ee215cc00310f6005c075800310f60fb43fc800f04ae0f7c37d84e908e638d415ac04509fe04562808461098900f62db85b5109d000e01e827f022a219414c8003029204e445e8a54822b0ae415a815f02290ae613f803d04b6108a15ac7f9007a048613f82b4822b09fc01e81210ff100f641981710ff2239401e84e908e638d436c883305c2219415c82950662051411780fd0cfa04521dcc145089a12541b8c1a304ab013c07e42358932054c029422f88de) (ReplayFast.packedGroup 6 0x1e9c001439792e6000a10bc21700050e1e3d6800286fb0f1c00140cd819a000a07dc0fb00050dee1d8800286ef1bc40014335866a000a1b8c0af0ba5008e011800286df02bc39143699406000a1b3c94500050d662c48002866f29cc0014333926e000a197ca5100050cb647e80028657145400143298f92000a18ec8d500050c662c3800286271f8400143118d3e000a184c3a100050c0e1f0800285cf193400142e19c12000a16dc7db00050b4e3e5800283b3076400142d1815e0b6a15dc2d100050abe35d8002854f1374001428f8a5e000a139c453000509be23f800284cb0f5400142598a46000a11acd69000508be5f9800284472674001421d89aa000a107c5ef000507ce299800283e3164400141ef8666000a0bcc0af02f1078e05785e683bf02bc19641cb8956000a0e3c6010005069e29a800282eb14dc001416f8a2e000a098c5f9000504662c9800282131a7400140f3865e000a073c595000502fe20f8396815f147c0014009861e04e405f4003815e000c073800902ea0462004c0090d42000c05784550ae6080c66f816f0b8e142c365841d1869036637c829501b1039e07980af87f200240d38423015e00241f6888101d60f7c00184f9104a1a840e588570862095c00e840b1be61b3c5e380f701fa1424285850d16e6036c02a804f0b820abc68e82bf115902be057814d0846039c35f874881cf116c057c42303aa02bc3a4800f12ce20e40f78430815f053421181d50006002431d8573015e20e41ef86fb01ce171410786810cfa2da40e981c70262346c3bd8109095a2892057c009029a108c218829f03e202ba0ebc60d0e3d074e0a980c3053624e441c41c782a6208c435829f03e104c641c82350261069e0d38002831f091c1f3417f843a2292098c20f0df50476258843882331d2400483ed023220e441284230aea113c47280e7094a0a540eb8bbe823300241f684230396063c08e811902fd04760018329084604c42e281c7018604720e3c881046e03ac4f08908831f072c211800907da25643a481c7031d04660ea811d053204620e3c1c7053e030c5e6885a838f00240018423110221c442b8237089e01042cb829d0966177452b81c70c1a15840bd89df074d04c600185770261072e00486a10846266a0c7c17f0846002400187ff04ca0da20bfc26b0011039e1e681e30db2083c0738bbe82bb09cc3da4155866e0c5a01ec84f007a0eac11384a2823b21ac13f8ad0814b0fd42f1409f83aa077c13082590b5d01260ea896703bd00260248b210011021e0c7826f09b501b6213851b08f2154a024c42300da000c0248086811305140ea80c3053e175443582bf034600ec29540878ffe01e41e9407f886a259c1e54061857e068c4b78bc500ee0182012c1d5004901e60ea825b03950126001817500da108c00480030092027c01c81550fca2b9c0ea885300f2129414a86ed023a1a0401c8749084e1bb40c8823108f201fc174849d0fde0d9c28940798fd21bb408e868303aa1bec27484730b8a00e43a484270dda0bd40c881ad02621fbc15d87f50816021c256822f085a04b403c83e9198a07cc0444087835a127424a860d057e021c0528bc4813f0024024806d0846000c3f281d510a6027c31d8ae704b61bb408e867d02ba1224377817f095a139c096800d03a3068c0dec04f03fd05fe37681d5093a125411181a3009e07d20aec6ed0ac207544298509013e047433e863b0df6171423984e90ac6149c0e9832303aa096c0ef81910fde08bc2268149069a119420381bc823b07541e68da70df203be14a8190813f096c0ea8749089e15d40ff804f01de068c00640498dda01b421180090006048417081e3006619f404f80390e92055403f882900922ffc14a84a5051e2efa024c12100721d24170882300fe1bb40f1867d08aa05140ea86fb0b8a083c0d6822f0772125441781a3023a102c03b84910092226a04fc06d0242108c17088230dda078c33e800908aa0bd4001850903a205743a488fb00fe0a9c244809f093a12b421585aa813f115428488230e9223ec17a860d06ea0dbc0bf8727085624bc3c280870b56027c1a042a78dda04840f1867d028a075437d84e9041e08bc0e9415d80da04840a2842303aa113c4b380e706b20c540ae8bbe851f0a9c1188479051d05760d184411c4e05742cd42bb889a1ca409b42b382720dea158c4351072229c13483ca85531a4c3e6413f85ca04fa147c2e90a26127212cc1a302720c4a0efc311063205240d1417784b20c5a0aec2e90346217c18e414185360b941ed8afd0452069403a413f84fe0c4a036c00302ee01b2079c13f000501b6079806c826f109c208844d068e110a098c45506520d44624849107fd04a609b80e101ed01b6098815d001201b43f58015035204a442b8237084a0f6c22786ed01d61bec2698295028104a600a8279089e1bb407580310df619f42698441025101b6004800302ba06a43f5806d10ae08dc205807f10e2077c5c84289986e12d44de41df800606a423784550ae6142433d86d3009205be0b78cdf1032171c248828880db077c28487eb035211bc03f816f122e01b420580490cf61ccc36985bf159501b622a857302de245c3c58cdf0f46142447d834106de321c0368733085616ac26084750da60ab20efc1a90fd611bc22a857300fe)) (q (ReplayFast.packedGroup 6 0x41a78013007e018404582b5076e026c44c81a900fe3194160886080ff06a4048807b90ee1b2416040618fd21ffc0d487eb0122079a028c42706560ea41a380af0ce500fe000801300b2052c1a7807f1132096c060803f0345004e009802987da215c0288880802700040a681670026005404b85c5138610c2009c34f0352026c69582d4800f037c09540018002001c00980170022042400b8455084e00a40928871033e0eda014c3b9002e1fac0b5808b0606245c085887706461ccc56540138002005c6fb4001800e000407d8109084e09fc06680d88003362c0008033000e2c8441c8013114e05c401e88eb07c611542c182f500c2221c2718d9700f6102c56584af064a28243a18029048e024c2d18c7480f7160c043807b07160d143c484c080c300f447583e308aa160c24584910112102c504825d00c10226248848b007a23ac1f184550b06282412e81170832018601480930b4a169c33d4029935a064c3234013907200cc0b8883908aa02744758013119e1ffc05b838f06320bd4213814501562b2c144832300c2023450485ab095a022423c84490052055c3938175079217144d6402987c20cf454180a303c200a423e80ed07ce129c0fd82590722037c2d74029805204ac18f40898632109c01380890cfe072c16940ab8ffe0e3c18c8489011b051407b80fd0246015c02781a3011211e4224808d1805004e18c832b0626213c188847902f62f94051813707ce004c0798174813b0c6421a83cb055e09b417f408d825201d2044c427017a009a043c07b068a1e2c3c38765023e0174099407b94921d0c0c0823318ea085413e403d886a0c2409889670cc900060038059000221ac44c803c8003001c0008033084e01ec44c807f069e0d24231831d0ffe05140db407f83520ac404d801480f7016401e807a80b3109c224809c800306a4019842500b2075403f816b002a01a404d80b70e5e00041f187530eda021c054405980b20d640d4803300fe0054034809b016e0f8c04685c5011102360d687810c8e183419b817b04fa0a040878d2d0711022622a85db0b9634b41e1801906a101fe1ac843504d20ed405e833714be05b2034c5d91b79016602c82e7002a01a403dc0890ffd01a624982d5025a051444387ee80b30d640d4832b069e01fc42780150892026c01ec2b305a9001e003801710ae004461e811d10ed001e003803905ea115405585c5038e083c1e080b3007a21a442c846b00d22184046885b0afa0f8c328823b00b2208a034c4550d4212cc355876117b201a42be83e319121e0410481030e8501a603d83430c222a4202cc1090c52022c0cf885a807b0f0401c832b00b201a40708319007a05c415e40e187821714350845500720bd40dd8781050e059450d80e107c6097464e864681c32aa41e04069854a0f0202ccc3d0782083c0e385c508aa00e417a810906560d6400a827f023a378c235829500b222742be83e304ba1e040d686470e86069a02cc145053e0da402089b100b201a413382f3061d016602c807501c203e208ec32b06b218a40da40b38fd20f5400380ab07822a7c00380390156023461e83c10b8a115400a87ef0afa0f8c12e8203035a1e043238b5f192a3272055c007015602cc08e88228167057c47280b2823b0e3c059c0fb02121bda055c1090659001e00382ce80330c8c0ba400782fa001c0ec80b3031e001c08e801906b2096c14f83b1015607041de839508ed0476314845f068e0ca4341811c83b3171459e83e6831f1e5c3ff408184b60ffc1d8400782fa02042e28007031e2cf4166418f88d604c404685c505ea1a844e1886b04ca229c22a80b700f220e412e835d031e0a1c0d3ca1b19390206040817d8f2e057c4354081810202ce3cb82cc815702840554081800e0e7c1c98411016602ac00cc6290d420064149879710d620e4453845516b2097416b877b14121b3c0be808112a9006619583090032051435f40ab86b2096c14f80aa81670cac22f8319109e0d1c1888639044e02cc2518a1103b201d2055c3b11b1e0ce200cc1b510d5001e00c80070b8a270c3ff408d86560c6401e40078776023433f832903aa0cac00381a6811b0f5404681d50d0619f41cf83f9054607dc23480ab0b5e1d5a055c4d1015610f2003c39f07260ef419c81ff03fa001c12881e0880f088c1ffc3bd03fd07de1958319109e0c44113832b0632213c18884a3157a259c0fb43f9873e096c1d881ff03ee0ef45038310811b0f541c9832b0c52104434d832907f2001404643f986560ce40d342bd857a208a1f9c82313ba2092199c9f9050906664fc82a4813b0664199406d813a0c6403643e990d6277444043e78396087460143e18656155c6258550833f0f8c2be83590656067a1eac5290fd1046608c8014837734440dd8748833f0cb40cf81f28527234c43441bb9a220a4a001c1bb00050f4e53c8002824b288400140af824a000a045c08b0005026e057809a812302bc04841cd839a000a1e8c54900050ade15b8002825f04bc001401f803e000a0cfc19f00050f3639f8002878f1d74001402f805e000a0cec19d0005086610c80028143028400143c5815e0f421e0c42900050ee62ff8002870b0e1400143b18a62000a1bcc379000509361268002812702bc049422d845a000a0dcc1b900050eae44a80028743) (ReplayFast.packedGroup 6 0x8ec327408d8002022e35486131092159c5e480f10e2102261b3802381160234142800101161a8c0118089029a030c14f838710d5023604480a11072000401280428117022401188bf11320004045874908c2053417a80a10ae229ec2d780911a36208c14d80b101a5022e53d8a2681131ffc0118899029a0b5400940238042008c44c80d700462264142802100462264435814501ce0a7c02080cf0e060712028cd1b10d500e600082e50536030c0bb81408047000401080a10072008a021c06710d500e60128020806f0c3c12881a50b5d008e590886b00ce20e2010cb210ffd0046347869702de310a005c5b5051d00060058089007200040288043004203ec0848125076e06ec04683df0dea17140088929060205c4478811b1051002e01c800100a2010c01080fb02120cac18c80370022005c1f68461066a022c00582f7082e11ec16c8a1100ea008c1fe81ef0701023602880390002010c00b80108113008402ec3c101f6042407586f68073008401c800100a20a6c021803d028a04fc02e808903760a9422a86a104061b3c5e38bc91a5a1d641c480dd16aa1e02044c3850041017601e829b028a04fc02e81710632010c2e0832b0d9e0cec417807f88be2e1a02ec10907820ca2028c021064e000201bc1090b8209d41be8329082a06e2011c31b04dd008602880010042010c01b827900c6008c1db801100fe02dc41c8245060205a45f381051b0e1c9c3b18769026a017403e8b8880ff327c59f8795113200b42a384810ece1d6c0bc815b0d92040459340619bf63524541405180020084021803700c1010e5c8812e806f00040108145006e010c012819901ad010e172829b0b82089411482a8806f00dc01080010086058c0288199028a0a6c2e0832b061201fc1a4855101d20c242e0832b0aa209b432a87cd0d0a0b6a03fc29b016a11740694051917e0142021c0210002030c3cb883902e2009201bc021000200dc0b183190116027417281450536030c0218221004a08c413880930311010e0a2831914f601fc0b881d502e6010a03fc09d0e9201a4028ca7b028a07540b98050806f00840008163063200840a2800105361e5c23080371132010e17a832b0ae209843e680430d0a07ca028c29b01860bd42e0857104a209843e689cf02b9008604487ff00fe0004028808d00460edc04a820b0ffe1fbc01183b70afa06a4197833d0f2a327c59f83c30e7a2c04210832300421baa028c0890ffe01fc000808d00460edc0288095805a1f92028c319011600cc2e0832b03360cbc028833d0fea2c6c54188990146025414b82ed09b10256342836919f5023604480170fd5022604487fe81171704195844903410226000807f05ca022c59082310126226400082e50b82092412882610122022423380e5090a02ec3498691052e1534221408b800201fc1728219164202fc1188a7b11320534044850107e21cac5df407f84d6063c036c14d08620fbc009405983de05d2014c045093613fa005c42701f6126402284ff077e1272000c0010016003c014808100da016403f892b011610140008081084e03ec08483df0dea083c00889d10056011412b850081170004005802900da0164040842701f604241ef86f5041e00444e8802b008a118412b84fe80b30204213800f01f6042402c807f05de24ac6ab847b093a11e44e884990a0213fc20283730605020607d8109038e269a03fc42701f6042424a8231008a2742028c19500a100a60198001001600a4036800f06160b5c1d181cf0ef604345b0406d8002002c01ec0fb02120f7c13f86f88053003c1dc8385076e30640084023865610d4184808107f60abc0118094804317141d8400d8262101a005c001001a00a401e808700da02340dd83b7001621ac44088a710720914010845706020cc40b482c9059620d41eb8a610c9e15043d585a303c5002e04683b7005a209441188291c721e5459f800a80db0fa404583b7005a022c1db834f0066209403f8822807b00a400680870002053401e81d5013e0a8c036809301120454048409394f60a2a036c32b08f2103410e806c8123053404484fe811b0c24040408b886a04c426f408983aa053423d82550b5e068c124406d86aa01b2014c00d0052021e44c828480530034469802910d501ee22e84cb076501861f68010805322fc411401394f61cac3f2400d80020d640098029001a018403d889910d62204453845701020edc05b823f146a008419882c9059620d42e283d715ae05d2040c0810cfe0cac21a837b01790206213832b086a09da03dc3e9010e0edc02c814b06b206a4019832b00f602243ca8b3f0e4a02046328d7d12f10226048885a80f706a42b8807b07321b2410083d30dc9021e21a8376810338e4005cc9f0afa00841fa82cb0f621cc42af8621001501fe71c8795167e327c03583c310ba1e1c3a88159068637ec054406180c20036000802900b2052c21380130066003414f8079113221ac11e8349063a05ec13e8281057e028c5948282801b00040148013001a00fe44c8430801b000402c814b04b6075400680810346072c10e804f03ea0b1c24d80fc805300a4009835900020cac0a6803f053e01fc43582d7036a14ac01a823480ff01e403f8d2b002901fe134829f01c500fe009800108621b0c44c81d5123a0202009c1a90066))) (q (q (ReplayFast.packedGroup 6 0x5ac0c5833f10a22a0a01fc02302e200043e0834b105200fc3068447008620bc1d4803a80870004351833f08a231ec2a2827b07d500fe0008485095a0ea455a882e8077117416f8356803f00040c280710c1a121402283a908f6093400f88a5006e233200fc71f08020fdc03a801f006e378c0b7840d028d007e1278ba302de051a00ac15305ea07545688015034629ec12a40158002007c12487490b5e031c038401382a6046414f8015002629c201bc0010d4609f430f82bf0cf220442424021801201b200fc9670491004e13480230346100400f866b043e0dfa006c009001a008401b81710002004c30981a90d46008c1a582f5070a229c0ee829b0d9e12ec38383c5095a0192009c171070a23ac0008967070a1a8c02b886b06da1b3c0094037917e0032010c0090862003400486c3029a276a009c131057e0b8c45e87090802075a006c0010d4600240118021002600343098567007620a4228833f16da00dc1f2403b801a008c061803f08a200ea01fc001053e030c2b3861302a61a8c011803b067e29dc5b687d907ca321c2a28511057e09ec0c683170ed208ac0f683f480770254000400d80021a8c3a4800f001a20e408c826901860a7c532886b057e2bc40e0400d913200040a98385001a010c00085670c261a8c01186c305aa20a4228833f16722db401bc54504f6208c14d88ae801b0e1400688390002008c0068829067e11443e086a30d8625e420782d08027004c004803e804300040048021006e00ec4178d1b0ea900ee01d8d2b000200f441c80c300a1010e0e98050807700041c2845d02a6075401d81d3107221ac2ea82bf061900ee31d815300460bd42b8826100f616ba01bc0210012004c01e8d2b0ffd004e0048385029a00dc0098838806f0e143ff825b029a0bd42b8402180121d2400780210086013c3a4800f00920464134803702a609a414f8119039200ec1e3845d001e011c02984ff056e300c2658626809f233c417811904d200da021c02100121d2400780430093226441c404384d2046400787ff006f000435186c30dce270c65f83af0b8a199430683a70e1211b408984bc80431d244b3800904920afc451400d83aa0032004c001009201e42b3804305ca0f6c00480fb070a125418384ad0c1a008414d803708b20f8c64481ab0c9d00de06180231551008604980098086012403c800900420f6c17283330002051414d81d5006d002602480230086030c4888079011600244fc87fe8013000414c80c307b60b94011834b04b60754187812d056632241a98197095a1a6400484690871010e03c8043013a024c021c04900f20084027804280af019c000404f809e015c034886b00021164011825d00fe020c2578073067e0d7a041c0010ace11640b583e3018a1a8c69687a307121c9c1318241138e1d3c108853d015101fe00083e30ace031422c82f51912138c3a1807d0842060a02bc023114e27e4027c00104b60a7c0a281d50baa068c01d804f037e16740fa4049812e01e40248057028a00e447587490d920be202bc04900f201fc152807f028a015c142848d071901fe00082f503aa2b4403f80670e9101fe0ea81450262259c0e8831480af0004011829f023209a418b8a0f0882076a024c3bb0046244403c84690092015c59088ea80af00040ea83db05ca008c1a5813112ce0c54096814902720acc22383070cd212143498691083e0f6420184ad09ae067421f805709ca02e4139849310dd012603c87fd03aa012400682a280f3000403c802308aa01fc2b380890106027c04d80910fcd027e00086a90c2621241f189af0c9e03142ed85cb04821cb42af8b85020a3222041c0010c26159c22a802305ea08b424480830136030c14d882901aa2e7c32784eb057e06aa041c00108aa159c30983e319e2193c27584b701061d0c0008205040e06ca04dc0010046025668d885a8113000403f86130ace022404a83e303d626ba044c00100f201fc044809513e208e43fa4089800201e4116848900fe184c2b3845505ea02541f188870c9e020c3f480890001025601187ee80ff025c03cc0010046008404a856700f2026c45380d700fe21aa04dc6c30bb22cb203cc001012a184c0108b2100f200940ee4095804202543cb80d702f9025601080950f2e23ac1328967053605140ea830f037a22f204ac09500872c8441c8043000102560008023053e005408c8269054e04c40e083bd079d022e01188a7142625e2044c1af00021aa412e82dd04950036011801504d2003203fc0010d52184c42483e3135e193c06285db0b960904052872c801b005408c800c804701fc01e802280ff025401180fb0116030c14d80890c7601fc1c282e5060e039404d809f0a2609fc1d0409f853602d41ad82270519026e09e815480ff022404a808b0002159c0618023028a01fc22a809b0122027a04dc00108aa184c2b380c305ea08b4244809b013f00040f2882e81170254011808b013b0e1407d810904fe048437c80cd1b4e0a540a7409781f6042413f86f90dee0a54117408b8002025c0458088812300043098090812f022401182f5014208b422a80010c26159c24480970137035465184eb09c6193c0838736812f000468d88228113025c011827f01120a9204bc38500450256011809381f6042413f8da70df20334077409181aa) (ReplayFast.packedGroup 6 0x422a808d0352159c35182371a5a05ac3d18a610e4e245c3be87850e9e02a40c5800f10e20f8c12e838904c6090406489c6801f002400080030f4606a411b84550ace1a8c1a78341190e1ccc21583890b561e0426085db03be0d42005c05d000f000c44088990006001444080070016000400180090ace1a8c64f8795167e095c00983f50ae20cf43d0839901fe0b7c25f8877156a2fd443880a308c20104068400b8006001c002888106ca002400086c30c26159c12b857104562ee44ba864e800f000c6fb400580060edc002800f002e001c5518003000a0edc00780170055001e00d8005801200640038017001602b413a800507da021c00483db053a0d4c148825705da27a40674005800600040058279000e005c00c8005076e1a8c1f6803b00220d2c01e8015008620e200ac00300020edc01d834b007a00140088831002a00fa005c007002e00640058087000600041f683b70d4606a408c80390696226400f817f119e15b422b833f02d6298439387390f422c04030832308d60adc0ba401f801211741ee8dea802300941534007800600641b28881003e008c01088990002000c0048275015a0edc003803b10e2133c12b801105d600d428040078002000c00483b70d461b0c4e18a75167e095c1b8857106421c1c2b282bf095a001a010c037003f000c440801f00060edc44c8020806b10041fb808f00e90086004825f04ae15c200fc0030041006600183b7003e0064007801700060e5c0b8882507a2134a015c00302120e5c1e684d28033000c00f83b70032011404380010012005c1f686a3003a0a7410b80390816112c0268879067e12b41758a8300be028c0678035113221ba00cc01f008a005c043800300020fb41db81a9023200ac0ab8039113221ac0bf856d08ae012c4678d2d08160cfc58f882d0f46298425f873908d62c0415b80188073002403780391282050c1bc402b8006000408c81a907da0edc351802b113205fc437856d08ae05ac69687a314c21ce402588cf067e2c04030832308d60b840ba404b8012095c22e83a9086e0a2c27f402b80121184020802b12e1011600188811132007a01cc00900020fec230804b09f60ea41a64031867e0182015c009006a11840f78a3e803f006c0018001076e007c01582790d46008c018803902ae0fb401d834b007e00f4027817f119e115c022403b801204c412983788073000c0008031076e007c015802304f21a8c01d803906960fb401e803f009e010e0bf88cf08ae102c19f8169008621e2027c0011062005602384570029011e00086a3113a102c6e3403f801200041a5803d05fa1a8c01f8829105e115c19f8a1f091e1b24168403d8012117415c403b803e21bc00183b700561ed418d839d07220e6c11181f1030e005650f8169092e0052018c009000600041db801f0056008c13c86a306ca13e44128031108234740ab819d00be00f427081e9069621c4267803b10ee011655a833f00870444541403d8002002400183b70d4629d436189c3091e125c2b883711186159419087070b5202c415f84ad0256036c15640318012095c02a80f502d2036c36482ab055a08345b985a916260e92015c0090232097c153829d042e363c18d401f8016006e08480fb0061002e00086a30036008c015803d003e21ac418800a803f000c1db8131060a010c00f403d804600f401f81e7104500f600183b70262209442b803d060a010e1fd81f10cc500ae01183ed0006000400482a1104a215c0158d7904ae2baa00fc01f000100f60018001104a215c00fcaaf003d00e609881f100b100de0008003104a019c42b402b8012000c000845d08c2209442b88711b3e21da011c00300c5006e00183b70262046412f82a70046006c012c8050575006e0048001006a006c1e781c28047000c00b802194562202006c0010ace08fc2ec8a3505f60414682400980020034015805b08621a8c0048b3f0f2a0e0c005c00b12f1004e000821310b9002e20d8dc68013000c006802b00b610c41dd8009076e002c1058a1f092e004c3f28169002b2174362897e802704c4153825f02320aec1de8665100a07e422084470195002e004813107f6002c0f88663093612842208190802311042068126801b000c3f5400b826207c41fd8379027611ec2b2400984d6000e00080090046003401081530006030c01c8363002600040a9829b044200e405f83db021203ec04083070022002c29c401382c6054c01c81990049000e00080090042054c006802306960054009863b00060d8c01e803707520f7422e84390cce26ac34a86830d221044621828f0b6a086a01ec015000621ac5558384806f008c01e8001114e077441c88cf0c1a061401b400380120034010801500860afc000829f0006054c01e852b10d5010e000829f0006004c31d815300460d2c4fb8317146e11ec16f84850766183422280cf0146008c01e8001114e2db446740138002008c1a5817f002600fc021886b001e21a2021c001030a01c4306803700860ea41ee845d058a10e2021c8cf001e233201fc749001e20e200ac0090042003400a889902a60bd401f82e90b5e15c201fc0010ace054c124822b0b5e11ec242860d0c9e0f6453d8500802b004c00a8aab0002004c00a80230d4605c43a48829007e054415f81a3088a117403b8099105e)) (q (ReplayFast.packedGroup 4 0xc1f9400984ae0022017c02f0011007600e8008800320f4000403580020134004403184860002015c45d001100a62308008804b3414000402399220002010c3830001007e0208008803714f4000401981a2002200ac34b000100462b38000801f0cfc000400b80120004003800b0352005c00789dd10d60dbc1d681590a060132007c0010012001c00285670d46109400b825718321e5459f8c9f10ba0e0c0098159067e0dd4023861508c201040358aff01a1002e0008009000a1a8c0058755119e1e5459f8c9f07861d4449781590151002e004801d0352001c17880090002001c00285670d4630641ee8017075211743ca8b3f193e0dbc39283c3002605643a8833d015210e46328926800f003c0058007000620940b881cc801f000c00383608017001c0118003104a05c402e4007801e002c00380050012000c00080fb021206a435183df04ae0054225801101021bd41078b7f08d600a469684610f4600c443840118002002400181a9002a095c0088857053a12ec0b08870802b000c00483df10ee08dc22e801107ba10ca008cd1b0001003e0058005000211542b386a3001e10941a685b31a5a1d8c0b58a61122e1df439988ff0512004419f8887138e04ca008c00300120c8c43881df01ce01041d58a1b048204ca007c0090006) (q (ReplayFast.packedGroup 3 0x176c09680011a5a05ac41a83d70786245c0118783114e077c014801f11fe00642368afe8013041411f801d004a17646a34003800600240038005002200cc2258017048a2f9c5f58169020a361c39387630e9e04d4042807d0062193c0d880a700362a0a004c0050066000c205800b10721e5459f80211b8d000e00280070022002c60c801700061224004824517ce2fac15f8105005a233c1458d8707520f742068763004e04d43068b46801325e441c4003800e005c00480051832000c5f3802d119e00ac1d484fd1a8e311c01e801906d60052001c007002e001400880330016306441c882f0f2a327c009833d007a) (ReplayFast.packedGroup 2 0x7000a000c11f8017000203ec084801107be1bd42e282fb10ce0c02001c05d0003000c0b88049000e0014008800311e208fc18081051832005c004844b001a000443583db005e00d400789c705861d02000c0050022001c00b800311e208fc18080090896003408280250b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479355 : (runProg 6 (evenMask 217) (s2479355,get4 s2479355 0) p2479355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h42 h58 h60 h64 h90 h93 h106 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479355 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R Z3959 u12 12),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,Z1129,Z2057,Z2796⟩,⟨⟨(R u7 Z341 7),Z4077,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1365 u25 25) u28 28) u155 155),(R u101 Z2316 101),(R u121 Z2932 121)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2485 u128 128),Z3211⟩,⟨Z922,Z1870,Z2666,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3980,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R u42 (R u10 Z2135 10) 42),Z2832⟩,⟨⟨(R Z436 u74 74),Z4108,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1442 u90 90) u124 124),Z2370,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),(R u18 Z2548 18),Z3263⟩,⟨Z961,(R u101 (R Z1904 u69 69) 101),Z2700,Z3752⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z1198,Z2221,Z2869⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,(R u29 Z1554 29),Z2408,Z3105⟩,⟨Z794,(R (R Z1787 u3 3) u33 33),(R Z2616 u179 179),Z3382⟩,⟨(R Z1018 u82 82),(R u101 Z1940 101),(R u101 Z2745 101),(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4042,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1222,Z2267,Z2904⟩,⟨⟨Z629,Z4156,Z629,Z629⟩,Z1584,Z2444,Z3166⟩,⟨(R u1 Z827 1),(R Z1844 u164 164),(R u60 Z2649 60),Z3470⟩,⟨(R (R Z1075 u69 69) u93 93),Z2026,Z2773,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3965 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1139 7),Z2064,Z2800⟩,⟨⟨(R Z360 u136 136),Z4084,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1384,Z2329,(R u121 Z2936 121)⟩,⟨(R u7 Z716 7),Z1638,(R u57 Z2490 57),(R (R Z3233 u64 64) u191 191)⟩,⟨Z932,(R u37 Z1880 37),Z2677,Z3647⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R u71 Z1175 71),Z2188,Z2837⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z4113,(R (R (R Z515 u3 3) u9 9) u12 12),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R Z2377 u106 106),(R u57 Z3010 57)⟩,⟨(R u71 Z751 71),(R u42 Z1726 42),Z2573,Z3320⟩,⟨Z970,(R u37 Z1908 37),(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,Z1202,(R u42 Z2225 42),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z589,Z4141,Z589,Z589⟩,Z1558,Z2414,(R u57 (R u29 Z3112 29) 57)⟩,⟨Z798,Z1813,Z2630,Z3388⟩,⟨(R Z1022 u82 82),(R u37 (R u7 Z1962 7) 37),Z2755,Z3906⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4046,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1226,(R (R Z2275 u106 106) u124 124),(R Z2909 u128 128)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4161,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1589,(R (R Z2460 u64 64) u176 176),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u26 (R u18 Z866 18) 26),Z1849,Z2653,Z3500⟩,⟨(R u18 Z1083 18),Z2031,Z2780,(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3970 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z2808⟩,⟨⟨(R u71 Z365 71),Z4094,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1390,(R u42 Z2340 42),(R u121 Z2940 121)⟩,⟨(R u7 Z723 7),(R Z1654 u128 128),(R u57 Z2503 57),Z3253⟩,⟨(R Z943 u3 3),(R u101 Z1890 101),Z2685,Z3665⟩⟩,⟨⟨⟨Z179,Z3992,Z179,Z179⟩,Z1187,(R Z2195 u171 171),Z2847⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1540,Z2385,(R u57 Z3014 57)⟩,⟨Z778,Z1751,(R Z2590 u82 82),Z3324⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),(R u37 Z2719 37),Z3820⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,Z1210,(R u60 Z2231 60),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z594 u74 74),Z4146,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1563,Z2421,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z802,Z1819,Z2641,Z3425⟩,⟨(R u29 Z1032 29),(R u101 (R u71 Z1988 71) 101),Z2764,Z3919⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4067,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1231,(R u37 Z2284 37),(R u57 Z2920 57)⟩,⟨Z694,(R Z1603 u93 93),Z2465,Z3203⟩,⟨(R u26 (R u18 Z875 18) 26),Z1854,Z2657,Z3519⟩,⟨Z1118,Z2048,Z2786,(R Z3949 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3975 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),(R u42 Z2122 42),Z2817⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1425,Z2358,(R u121 Z2944 121)⟩,⟨(R u71 Z736 71),(R Z1658 u128 128),(R u121 Z2523 121),(R Z3259 u128 128)⟩,⟨Z950,(R u101 Z1896 101),(R Z2694 u124 124),Z3689⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,Z1194,Z2217,Z2858⟩,⟨⟨Z535,Z4123,Z535,Z535⟩,(R (R Z1547 u90 90) u93 93),Z2394,(R u121 Z3038 121)⟩,⟨Z787,(R Z1760 u106 106),Z2594,Z3351⟩,⟨Z1006,(R u101 Z1936 101),(R u101 Z2734 101),Z3825⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1217,(R u60 Z2240 60),Z2892⟩,⟨⟨(R Z598 u74 74),Z4151,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u29 Z1568 29),Z2432,(R u121 Z3137 121)⟩,⟨(R u18 (R u1 Z814 1) 18),(R Z1840 u164 164),Z2645,Z3445⟩,⟨Z1056,Z2011,Z2768,Z3928⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4072,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1341,(R u101 Z2307 101),(R u57 Z2926 57)⟩,⟨Z702,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2479,(R Z3207 u128 128)⟩,⟨(R u18 (R Z887 u2 2) 18),Z1866,(R u60 Z2662 60),Z3547⟩,⟨(R Z1125 u82 82),Z2053,Z2792,(R Z3954 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3960 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1132 7),Z2059,Z2797⟩,⟨⟨(R u7 Z342 7),Z4078,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1368,(R u101 Z2317 101),(R u121 Z2933 121)⟩,⟨(R u7 Z710 7),Z1633,(R Z2486 u128 128),Z3226⟩,⟨Z924,(R u37 Z1873 37),(R u60 Z2667 60),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2833⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R (R Z1444 u90 90) u124 124),Z2371,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z746 71),Z1712,(R u18 Z2551 18),Z3317⟩,⟨Z964,Z1905,(R u37 Z2703 37),Z3753⟩⟩,⟨⟨⟨Z188,Z4005,Z188,Z188⟩,Z1199,Z2222,Z2871⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R u29 Z1555 29),Z2409,(R u57 Z3106 57)⟩,⟨Z795,(R (R Z1788 u3 3) u33 33),(R Z2618 u179 179),Z3384⟩,⟨(R Z1019 u82 82),(R u101 Z1941 101),Z2748,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4043,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,(R (R Z2270 u106 106) u124 124),(R Z2906 u128 128)⟩,⟨⟨Z632,Z4157,Z632,Z632⟩,Z1585,(R (R Z2456 u64 64) u176 176),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z849 65),Z1845,Z2650,Z3471⟩,⟨Z1076,Z2028,Z2776,(R (R Z3939 u12 12) u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3967 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1141 7),(R u57 (R u42 Z2067 42) 57),Z2802⟩,⟨⟨(R u71 Z362 71),Z4088,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1387,(R u42 Z2330 42),(R u121 Z2937 121)⟩,⟨(R u7 Z719 7),Z1644,(R u57 Z2493 57),(R (R Z3234 u64 64) u191 191)⟩,⟨Z935,(R u37 Z1885 37),Z2679,Z3651⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z3988,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1182,(R Z2191 u171 171),Z2839⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R Z2380 u106 106),(R u57 Z3011 57)⟩,⟨Z754,(R u42 Z1729 42),Z2579,Z3321⟩,⟨(R u18 Z971 18),(R u37 Z1910 37),(R u37 Z2712 37),Z3810⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,Z1203,(R u60 (R u42 Z2226 42) 60),(R Z2882 u184 184)⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,Z1559,Z2415,(R u57 Z3116 57)⟩,⟨Z799,Z1814,Z2636,Z3390⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),Z2757,Z3910⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4048,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1227,Z2276,(R Z2910 u128 128)⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,Z1597,(R (R Z2461 u64 64) u176 176),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u18 Z869 18) 26),Z1851,Z2654,Z3501⟩,⟨(R u18 Z1089 18),Z2033,Z2781,(R Z3945 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3972 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z2811⟩,⟨⟨(R u71 Z366 71),Z4096,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1391,(R u42 Z2341 42),(R u121 Z2941 121)⟩,⟨(R u7 Z725 7),(R Z1655 u128 128),(R u57 Z2506 57),Z3255⟩,⟨Z945,(R u101 Z1891 101),Z2686,Z3666⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,Z1189,Z2201,Z2850⟩,⟨⟨Z526,Z4120,Z526,Z526⟩,Z1541,Z2388,(R u57 Z3015 57)⟩,⟨(R (R Z779 u12 12) u14 14),Z1754,(R Z2591 u82 82),Z3325⟩,⟨Z1002,(R u101 Z1933 101),(R Z2722 u181 181),Z3821⟩⟩,⟨⟨⟨Z289,Z4015,Z289,Z289⟩,Z1212,(R u42 Z2234 42),Z2888⟩,⟨⟨(R Z595 u74 74),Z4147,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u29 Z1564 29),Z2424,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z803,Z1825,Z2642,Z3427⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z2765,Z3920⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4068,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1276 121),(R u37 Z2285 37),(R u57 Z2921 57)⟩,⟨(R Z699 u74 74),(R Z1605 u93 93),Z2466,Z3204⟩,⟨(R u18 Z877 18),Z1855,(R u60 Z2658 60),Z3521⟩,⟨Z1122,Z2049,Z2788,(R Z3950 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3976 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1163 71),(R u42 (R u10 Z2124 10) 42),Z2824⟩,⟨⟨(R u71 Z370 71),Z4104,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1426,Z2359,(R u121 Z2945 121)⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),(R Z3260 u128 128)⟩,⟨Z952,(R u101 Z1898 101),(R Z2697 u124 124),Z3690⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1195,Z2218,Z2859⟩,⟨⟨Z538,Z4124,Z538,Z538⟩,(R (R Z1549 u90 90) u93 93),Z2401,(R u121 Z3039 121)⟩,⟨Z788,(R Z1763 u106 106),Z2606,Z3352⟩,⟨Z1015,(R u101 Z1937 101),(R u101 Z2736 101),Z3854⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1219,Z2254,Z2895⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R u29 Z1569 29),Z2434,(R u121 Z3142 121)⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z1841 u164 164),Z2646,Z3446⟩,⟨(R (R Z1070 u69 69) u93 93),Z2022,Z2769,Z3930⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4073,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1358,(R u101 Z2310 101),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨(R Z703 u74 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2482 u128 128),(R Z3208 u128 128)⟩,⟨Z917,Z1867,Z2663,Z3613⟩,⟨Z1126,Z2054,Z2793,(R Z3955 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3961 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1135 7),Z2060,Z2798⟩,⟨⟨(R u7 Z343 7),Z4080,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1372,(R u101 Z2320 101),(R u121 Z2934 121)⟩,⟨(R u7 Z713 7),Z1634,(R Z2487 u128 128),Z3231⟩,⟨Z926,(R u37 Z1875 37),Z2674,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2170,Z2834⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,(R (R Z1446 u90 90) u124 124),Z2375,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z748 71),(R u42 Z1723 42),(R u18 Z2560 18),Z3318⟩,⟨Z966,(R u37 Z1906 37),(R u37 Z2706 37),Z3754⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,Z1200,Z2223,Z2872⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R u29 Z1556 29),Z2411,(R u57 Z3110 57)⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),(R Z2619 u179 179),Z3385⟩,⟨(R Z1020 u82 82),Z1957,Z2753,Z3900⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4044,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1224,(R (R Z2272 u106 106) u124 124),(R Z2907 u128 128)⟩,⟨⟨Z638,Z4158,Z638,Z638⟩,Z1586,(R Z2457 u176 176),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z853 65),Z1847,Z2651,Z3475⟩,⟨(R u18 Z1077 18),Z2029,Z2777,(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3968 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1143 7),(R u57 (R u42 Z2070 42) 57),Z2806⟩,⟨⟨(R u71 Z363 71),Z4090,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1388,Z2332,(R u121 Z2938 121)⟩,⟨(R u7 Z720 7),Z1646,(R u57 Z2497 57),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z938 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2680,Z3661⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z3989,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1184,(R Z2193 u171 171),Z2841⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2382,(R u57 Z3012 57)⟩,⟨Z758,(R (R Z1735 u2 2) u33 33),Z2588,Z3322⟩,⟨(R u18 Z973 18),(R u37 Z1911 37),(R u37 Z2714 37),Z3811⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,Z1205,Z2228,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z591,Z4143,Z591,Z591⟩,Z1560,Z2418,(R u57 Z3117 57)⟩,⟨Z800,Z1817,Z2639,Z3422⟩,⟨(R u29 Z1025 29),(R u37 (R u7 Z1973 7) 37),Z2758,Z3914⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4049,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1228,(R u37 Z2278 37),(R Z2911 u128 128)⟩,⟨⟨Z687,Z4164,Z687,Z687⟩,Z1598,Z2462,Z3193⟩,⟨(R u18 Z871 18),Z1852,(R u60 Z2655 60),Z3505⟩,⟨(R (R Z1100 u30 30) u150 150),Z2034,Z2783,(R Z3947 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3973 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z2813⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1392,Z2343,(R u121 Z2942 121)⟩,⟨(R Z728 u143 143),(R Z1656 u128 128),(R u121 Z2516 121),Z3257⟩,⟨Z947,(R u101 Z1892 101),Z2689,Z3668⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,Z1191,Z2203,Z2855⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,Z1542,Z2389,(R u121 Z3036 121)⟩,⟨(R (R Z780 u12 12) u14 14),Z1757,(R Z2592 u82 82),Z3327⟩,⟨Z1003,(R u101 Z1934 101),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z290,Z4016,Z290,Z290⟩,Z1213,(R u60 (R u42 Z2235 42) 60),Z2889⟩,⟨⟨(R Z596 u74 74),Z4148,(R Z596 u74 74),(R Z596 u74 74)⟩,(R u29 Z1565 29),Z2427,(R u121 Z3132 121)⟩,⟨Z804,Z1830,Z2643,Z3430⟩,⟨Z1050,(R u101 (R u71 Z1999 71) 101),Z2766,Z3924⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4069,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1277 121),(R u37 Z2291 37),(R u57 Z2923 57)⟩,⟨(R Z700 u74 74),Z1606,Z2468,(R Z3205 u128 128)⟩,⟨(R u26 (R u18 Z879 18) 26),Z1858,Z2660,Z3524⟩,⟨(R Z1123 u82 82),Z2050,Z2790,(R Z3952 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z3978 u14 14),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u71 Z1165 71),(R u42 (R u10 Z2126 10) 42),Z2829⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,Z1428,Z2365,(R u121 Z2977 121)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),(R Z3261 u128 128)⟩,⟨Z954,(R u101 Z1899 101),(R Z2698 u124 124),Z3691⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,Z1196,Z2219,Z2862⟩,⟨⟨Z540,Z4125,Z540,Z540⟩,(R (R Z1551 u90 90) u93 93),Z2404,(R u121 Z3040 121)⟩,⟨Z790,Z1765,Z2613,Z3353⟩,⟨Z1016,(R u101 Z1938 101),(R u101 Z2740 101),Z3866⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1220,Z2256,Z2897⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z4153,(R (R (R Z621 u5 5) u9 9) u14 14),(R (R (R Z621 u5 5) u9 9) u14 14)⟩,Z1571,Z2435,(R u121 Z3143 121)⟩,⟨(R u18 (R u1 Z821 1) 18),(R Z1842 u164 164),Z2647,Z3449⟩,⟨(R Z1072 u69 69),Z2023,Z2770,Z3932⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4074,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),(R u101 Z2311 101),(R u121 Z2930 121)⟩,⟨(R Z704 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2483,Z3209⟩,⟨Z919,Z1868,(R u60 Z2664 60),Z3632⟩,⟨(R Z1127 u82 82),Z2055,Z2794,(R Z3956 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1137 7),Z2061,Z2799⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1381,Z2325,(R u121 Z2935 121)⟩,⟨(R u7 Z714 7),Z1635,Z2488,(R (R Z3232 u64 64) u191 191)⟩,⟨Z928,(R u37 Z1879 37),Z2676,Z3645⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u71 Z1174 71),Z2185,Z2836⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z4112,(R (R (R Z514 u3 3) u9 9) u12 12),(R (R (R Z514 u3 3) u9 9) u12 12)⟩,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R Z2376 u106 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z749 71),Z1724,(R (R Z2562 u58 58) u178 178),Z3319⟩,⟨Z969,(R u37 Z1907 37),(R u37 Z2708 37),Z3756⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,Z1201,(R u42 Z2224 42),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R u29 Z1557 29),Z2412,(R u57 Z3111 57)⟩,⟨Z797,Z1799,(R Z2620 u179 179),Z3386⟩,⟨Z1021,Z1958,Z2754,Z3902⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4045,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1225,(R (R Z2273 u106 106) u124 124),Z2908⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4160,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1588,(R (R Z2458 u64 64) u176 176),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z859 u82 82),Z1848,(R u60 Z2652 60),Z3488⟩,⟨Z1080,Z2030,Z2778,(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1145 7),(R u57 Z2076 57),Z2807⟩,⟨⟨(R u71 Z364 71),Z4092,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1389,(R u42 Z2335 42),(R u121 Z2939 121)⟩,⟨(R u7 Z722 7),Z1653,(R u57 Z2499 57),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z940 u3 3),(R u101 Z1889 101),Z2683,Z3663⟩⟩,⟨⟨⟨Z178,Z3991,Z178,Z178⟩,Z1186,(R Z2194 u171 171),Z2843⟩,⟨⟨Z523,Z4118,Z523,Z523⟩,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2383,(R u57 Z3013 57)⟩,⟨Z768,Z1750,(R Z2589 u82 82),Z3323⟩,⟨(R u18 Z982 18),(R u37 Z1913 37),(R u37 Z2716 37),Z3816⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z1209,(R u60 Z2229 60),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z593 u74 74),Z4145,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1562,Z2420,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z801,Z1818,Z2640,Z3424⟩,⟨(R u29 Z1028 29),(R u37 (R u7 Z1974 7) 37),Z2762,Z3916⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4066,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1229,(R u37 Z2281 37),(R u57 Z2919 57)⟩,⟨⟨Z693,Z4167,Z693,Z693⟩,(R Z1600 u93 93),Z2463,Z3201⟩,⟨(R u26 (R u18 Z873 18) 26),Z1853,(R u60 Z2656 60),Z3506⟩,⟨Z1104,Z2035,Z2784,(R Z3948 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3974 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1158 71),(R Z2112 u106 106),Z2815⟩,⟨⟨(R u71 Z368 71),Z4102,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1393,(R u42 Z2346 42),(R u121 Z2943 121)⟩,⟨(R u71 Z733 71),(R Z1657 u128 128),(R u121 Z2519 121),(R Z3258 u128 128)⟩,⟨Z948,(R u101 Z1895 101),Z2692,Z3670⟩⟩,⟨⟨⟨Z182,Z3995,Z182,Z182⟩,Z1193,Z2214,Z2856⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1546,Z2392,(R u121 Z3037 121)⟩,⟨Z785,(R Z1759 u106 106),(R Z2593 u82 82),Z3328⟩,⟨Z1004,(R u101 Z1935 101),(R u101 Z2732 101),Z3824⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,Z1215,(R u60 (R u42 Z2237 42) 60),Z2891⟩,⟨⟨Z597,Z4149,Z597,Z597⟩,(R u29 Z1566 29),Z2430,(R u121 Z3136 121)⟩,⟨Z811,(R Z1839 u164 164),Z2644,Z3443⟩,⟨Z1053,(R u101 (R u71 Z2000 71) 101),Z2767,Z3926⟩⟩,⟨⟨⟨Z334,Z4071,Z334,Z334⟩,(R (R Z1282 u90 90) u93 93),(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨(R Z701 u74 74),Z1614,Z2472,(R Z3206 u128 128)⟩,⟨(R u26 (R u18 Z882 18) 26),Z1865,(R u60 Z2661 60),Z3545⟩,⟨(R Z1124 u82 82),Z2051,Z2791,(R Z3953 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3979 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R u42 (R u10 Z2130 10) 42),Z2830⟩,⟨⟨(R u65 Z424 65),Z4107,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1437,Z2369,Z2999⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z2541,(R Z3262 u128 128)⟩,⟨Z958,(R u101 Z1901 101),(R Z2699 u124 124),Z3696⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1197,Z2220,Z2863⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,Z1553,Z2406,(R u121 Z3041 121)⟩,⟨Z791,Z1773,(R Z2615 u179 179),Z3359⟩,⟨(R Z1017 u82 82),(R u101 Z1939 101),(R u101 Z2742 101),Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1221,Z2258,Z2901⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,Z1572,Z2439,Z3158⟩,⟨(R u1 Z823 1),(R Z1843 u164 164),Z2648,Z3469⟩,⟨(R (R Z1073 u69 69) u93 93),Z2025,Z2771,Z3936⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4075,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1364 u25 25) u28 28) u155 155),(R u101 Z2313 101),(R u121 Z2931 121)⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2484 u128 128),(R Z3210 u128 128)⟩,⟨Z921,Z1869,(R u60 Z2665 60),Z3633⟩,⟨(R Z1128 u82 82),Z2056,Z2795,(R Z3958 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479355 ok2479355)
