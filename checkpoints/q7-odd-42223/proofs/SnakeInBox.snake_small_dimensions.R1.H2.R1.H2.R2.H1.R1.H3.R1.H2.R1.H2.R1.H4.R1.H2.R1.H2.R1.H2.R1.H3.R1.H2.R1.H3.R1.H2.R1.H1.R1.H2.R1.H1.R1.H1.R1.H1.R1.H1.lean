import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (lf 29140078370853) (lf 55531042021381) (lf 6913040483)) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (lf 57727649128485) (lf 6241755205) (lf 15638241449)) (node (node (lf 30238247673875) (lf 1638472) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 990910679573217428) (lf 16040927409)) (node (lf 2080595991) (lf 7010591510958326464662) (lf 123709890978005) (lf 68727664902236))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 1026937276964839556) (lf 59930162274341)) (node (node (lf 11879456905) (lf 139648178307096) (lf 11879456905) (lf 11879456905)) (lf 1342130966160039970) (lf 1712209) (lf 16040943787)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766673) (lf 9076798002144061571270) (lf 1007699)) (node (lf 1318945) (lf 864792845495992488) (lf 9298167940976811344076) (lf 572024230804963390))) (node (node (node (lf 40134925950981) (lf 3162443) (lf 40134925950981) (lf 40134925950981)) (lf 8412526037914533249156) (lf 360328107062231048) (lf 61029808136231)) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (lf 486415151055273996) (lf 1728595) (lf 15906726061)) (node (node (lf 119307817394327) (lf 138552827412566) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 1008925627905638600) (lf 1126035161941164210)) (node (lf 10805780625) (lf 106115691372719) (lf 140202833862871) (lf 3195139))) (node (node (node (lf 900803498022609028) (lf 3277149) (lf 900803498022609028) (lf 900803498022609028)) (lf 100616656707747) (lf 8560226109437932765320) (lf 57731273498697)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (lf 4228243495) (lf 51132995625029) (lf 69826438324327)) (node (lf 10671579283) (lf 99517749035156) (lf 16846151899) (lf 16577781943)) (node (lf 3422904355) (lf 4362469408) (lf 53332622934048) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 117111747322053) (lf 6913024035)) (node (node (lf 2214731789) (lf 92369177608216) (lf 2214731789) (lf 2214731789)) (lf 468396903785332744) (lf 7315496973) (lf 1925227)) (node (node (lf 47832447000599) (lf 1867876) (lf 47832447000599) (lf 47832447000599)) (lf 11215908654132681343016) (lf 1761367) (lf 15638077617)) (node (lf 6375858207) (lf 9076653869361651826838) (lf 14832853205) (lf 8389492828))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 179227241021511) (lf 486444291670442020)) (node (node (lf 14027202705) (lf 1376296) (lf 14027202705) (lf 14027202705)) (lf 129204361715875) (lf 1513254010118275088) (lf 68726792478821)) (node (node (lf 963870386419851410) (lf 126457259802696) (lf 963870386419851410) (lf 963870386419851410)) (lf 12953460905) (lf 9076798002144061472918) (lf 679987)) (node (lf 35736342700049) (lf 864792845361676440) (lf 53332690034719) (lf 140204578824383))) (node (node (node (lf 40134926082057) (lf 3293515) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 114912455614661) (lf 4353927054535982366758)) (node (node (lf 29138736029715) (lf 117659287601196) (lf 29138736029715) (lf 29138736029715)) (lf 792728653582860428) (lf 6107619411) (lf 16980484325)) (node (node (lf 119309428007061) (lf 138553498501216) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 1794139) (lf 974935)) (node (lf 15100813457) (lf 140200686117023) (lf 122610245099679) (lf 3285391))) (node (node (node (lf 9731940485) (lf 3277151) (lf 9731940485) (lf 9731940485)) (lf 127005875314855) (lf 745549) (lf 57731273269289)) (node (node (lf 12147957909) (lf 139650057355316) (lf 12147957909) (lf 12147957909)) (lf 11879702695) (lf 50583239802948) (lf 16040943847)) (node (lf 14832377997) (lf 30239992635415) (lf 9224371956933029675162) (lf 8389615723)) (node (lf 15235063971) (lf 106115624272048) (lf 123710025212113) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 117111478853765) (lf 15369789603)) (node (node (lf 5435957257) (lf 1245208) (lf 5435957257) (lf 5435957257)) (lf 101716168319113) (lf 14027432077) (lf 7449960547)) (node (node (lf 10256777031044749778962) (lf 109964048269376) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751783085) (lf 531476438915366934) (lf 130857723101360)) (node (lf 14966595743) (lf 101717107974297) (lf 15101305045) (lf 139105000063196))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 15436677319) (lf 1062977070778040516)) (node (node (lf 3422724115) (lf 117659019165736) (lf 3422724115) (lf 3422724115)) (lf 128654538793122) (lf 15101206733) (lf 68726792429613)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 119311441764505) (lf 2023635)) (node (lf 10625612834976808763408) (lf 69823350956087) (lf 69825364451415) (lf 1148555360443678942))) (node (node (node (lf 92919001325701) (lf 3244369) (lf 92919001325701) (lf 92919001325701)) (lf 56628540153895) (lf 114912455614601) (lf 9076870068535266394310)) (node (node (lf 46730922074117) (lf 138550008840236) (lf 46730922074117) (lf 46730922074117)) (lf 1062944631225090188) (lf 14430150867) (lf 16980484269)) (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140413874196) (lf 6376087635) (lf 8523800631)) (node (lf 123708011454617) (lf 1144019871287591070) (lf 1144037465621446814) (lf 3178761))) (node (node (node (lf 13758472325) (lf 3178861) (lf 13758472325) (lf 13758472325)) (lf 819750800968704162) (lf 1794253) (lf 7047028777)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 119311307530437) (lf 16040911023)) (node (lf 120957017735316) (lf 531458844581576726) (lf 68725718605909) (lf 17114833147)) (node (lf 8338730055520019054755) (lf 106115221553312) (lf 123709622460577) (lf 3277077)))) (node (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 125908377182341) (lf 1876069)) (node (node (lf 2951695242168969035784) (lf 117657945423896) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560118005452542083208) (lf 15906611405) (lf 16040960235)) (node (node (lf 100615985504407) (lf 125357211287616) (lf 100615985504407) (lf 100615985504407)) (lf 12953460911) (lf 122610110881991) (lf 974947)) (node (lf 12819095703) (lf 106115288703145) (lf 139103053717709) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 3025491222364862709779) (lf 138549740404776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 216197523944275980) (lf 123709085524113) (lf 13429720636300764741676)) (node (node (lf 17593863946248) (lf 139652204838996) (lf 17593863946248) (lf 17593863946248)) (lf 3691405347) (lf 123709622493385) (lf 2056371)) (node (lf 15100813471) (lf 69823216672799) (lf 12913288357382577635358) (lf 1148553160883421374))) (node (node (node (lf 110511187435657) (lf 3293523) (lf 110511187435657) (lf 110511187435657)) (lf 10846928735012546469922) (lf 114912455598217) (lf 9076870068535266164902)) (node (node (lf 10182981044251920580612) (lf 105565196386356) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4228259887) (lf 14430134419) (lf 130307497500845)) (node (lf 7969822190145161576584) (lf 101716973625493) (lf 14832853203) (lf 17114783975)) (node (lf 3422855203) (lf 4362584112) (lf 53332690051105) (lf 3178765))) (node (node (node (lf 385041) (lf 3211631) (lf 385041) (lf 385041)) (lf 26940786663461) (lf 1679437) (lf 15638257865)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 121510599237781) (lf 140203773452463)) (node (lf 1302559) (lf 105015777091751) (lf 68725718556749) (lf 17114816731)) (node (lf 55528088969251) (lf 55531042054213) (lf 1013431976714698912) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (lf 24741763391493) (lf 11953868503918762827780) (lf 7181475939)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 57727649128457) (lf 7315497029) (lf 128108474212521)) (node (node (lf 47830433718291) (lf 1736788) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 972894631594852500) (lf 16040730801)) (node (lf 6375596059) (lf 9076653869361651925158) (lf 139103322218715) (lf 8389607532))) (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 1630279) (lf 486445941139456068)) (node (node (lf 14026940553) (lf 94569274638376) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 53331750395977) (lf 16846250155)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 12953460909) (lf 8191327264458147414166) (lf 1007667)) (node (lf 35736342749209) (lf 864792845495992472) (lf 1826911) (lf 572024230268092478))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 22541666230281) (lf 22541666230281)) (lf 8412526040113556504708) (lf 468414498119122952) (lf 4353927054535982596166)) (node (node (lf 14161240211) (lf 105564659515436) (lf 14161240211) (lf 14161240211)) (lf 95119232770189) (lf 5839167571) (lf 139104127639781)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 12282388643) (lf 977398781112287384) (lf 2023543)) (node (lf 12953329817) (lf 106115691372703) (lf 123710025162911) (lf 3227907))) (node (node (node (lf 900812294115631236) (lf 3342685) (lf 900812294115631236) (lf 900812294115631236)) (lf 127004935774371) (lf 8560262138234951729288) (lf 57731273498665)) (node (node (lf 14295408787) (lf 125356405981236) (lf 14295408787) (lf 14295408787)) (lf 7449468967) (lf 51132995624981) (lf 69826438291503)) (node (lf 14698143899) (lf 101167217803412) (lf 14967070875) (lf 16577650871)) (node (lf 3615787041520735256611) (lf 106115691389105) (lf 53332622835744) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 125907840344261) (lf 13060772241828668530722)) (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (lf 468400752277372936) (lf 14027432133) (lf 7449976939)) (node (node (lf 47832446984211) (lf 1884262) (lf 47832446984211) (lf 47832446984211)) (lf 11215841098488869093392) (lf 47834326425623) (lf 130857723298000)) (node (lf 3468267126628559306774) (lf 9076653868811560468630) (lf 16980353243) (lf 139105000063196))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 179227241136199) (lf 486445941139210276)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95669055742114) (lf 1513262256791060496) (lf 59930565189677)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 11879653521) (lf 9076798001593970114710) (lf 549504032302579762)) (node (lf 53328528744465) (lf 1564735) (lf 69825498701911) (lf 140204578693311))) (node (node (node (lf 9740061028098951421956) (lf 3342667) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56627600613411) (lf 119310502125765) (lf 4353927053985891008550)) (node (node (lf 46730922074131) (lf 123156845821996) (lf 46730922074131) (lf 46730922074131)) (lf 1062946280693907620) (lf 5839151123) (lf 15906676941)) (node (node (lf 101715631349897) (lf 139653010145376) (lf 101715631349897) (lf 101715631349897)) (lf 29140480991253) (lf 6376104027) (lf 974903)) (node (lf 15101075617) (lf 140200551833775) (lf 140202699579551) (lf 3293443))) (node (node (node (lf 11611021453) (lf 3318163) (lf 11611021453) (lf 11611021453)) (lf 100617059360931) (lf 876621) (lf 7047258185)) (node (node (lf 14295441557) (lf 1490998) (lf 14295441557) (lf 14295441557)) (lf 12819243183) (lf 50583239802900) (lf 17114718443)) (node (lf 14832279693) (lf 34638307581975) (lf 1810525) (lf 8389615707)) (node (lf 11476983971) (lf 106115624272032) (lf 123710025212065) (lf 3178773)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (lf 55528894275589) (lf 125907571875973) (lf 15772475619)) (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (lf 6789194545579406164104) (lf 14832738501) (lf 8255299691)) (node (node (lf 10256777044239291965458) (lf 116561118134336) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702701) (lf 531472590289027094) (lf 130857454665904)) (node (lf 10671579287) (lf 106115288719529) (lf 139103322218701) (lf 16980476124))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 15436792007) (lf 1062977070778040484)) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 123709085556881) (lf 59930162339885)) (node (node (lf 18143619751945) (lf 125358553464916) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 123709622509769) (lf 2023603)) (node (lf 10625756950164884619280) (lf 69823350956079) (lf 69825364418591) (lf 1148555360443678910))) (node (node (node (lf 110511187370117) (lf 3342673) (lf 110511187370117) (lf 110511187370117)) (lf 30239724199971) (lf 119310502125705) (lf 9076870068535266394278)) (node (node (lf 46732801155093) (lf 139649520484396) (lf 46732801155093) (lf 46732801155093)) (lf 1062946280693858444) (lf 14698586323) (lf 15906480301)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140413874196) (lf 8255168603) (lf 7986798679)) (node (lf 123708011454609) (lf 1144019320927797406) (lf 1144036915530088606) (lf 3211529))) (node (node (node (lf 13758734477) (lf 3195245) (lf 13758734477) (lf 13758734477)) (lf 1035923583082487970) (lf 1925325) (lf 15638257893)) (node (node (lf 12147925125) (lf 117659958689846) (lf 12147925125) (lf 12147925125)) (lf 12819226791) (lf 121510330785989) (lf 17114718383)) (node (lf 120957017735308) (lf 531454995955236886) (lf 53332555767885) (lf 16980599019)) (node (lf 1351717) (lf 1613893) (lf 1013431976714764496) (lf 3326229)))) (node (node (node (node (lf 1409392645) (lf 3326251) (lf 1409392645) (lf 1409392645)) (lf 95119098552483) (lf 1026937276964864197) (lf 59930162520133)) (node (node (lf 9731940489) (lf 123155503644696) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123400) (lf 14832738445) (lf 15906726115)) (node (node (lf 118208171548823) (lf 126456722931776) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 122610110881943) (lf 974931)) (node (lf 14966579351) (lf 106115288703129) (lf 14832804045) (lf 69826438225983))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (lf 6641602578041397330052) (lf 44535120453641) (lf 1892455)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 486415151055323172) (lf 14027399313) (lf 13429788191944845393964)) (node (node (lf 17593863929864) (lf 123159664394326) (lf 17593863929864) (lf 17593863929864)) (lf 3691405331) (lf 123709622493337) (lf 1859795)) (node (lf 106113677910169) (lf 11732417495893667069982) (lf 123710025195735) (lf 9408965512754617893054))) (node (node (node (lf 110512261177481) (lf 3178845) (lf 110512261177481) (lf 110512261177481)) (lf 10847144907794660253730) (lf 128107668906181) (lf 9076870067985174806694)) (node (node (lf 10268876947) (lf 109963242962996) (lf 10268876947) (lf 10268876947)) (lf 7449485359) (lf 14698569875) (lf 139104127393965)) (node (lf 7969822190145161560200) (lf 101167217918116) (lf 16846135515) (lf 17114783959)) (node (lf 6644080675) (lf 4362584096) (lf 53332689952801) (lf 3195149))) (node (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (lf 22542605918217) (lf 5436448837) (lf 15638257833)) (node (node (lf 7822230218758660702340) (lf 138550679928886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941189365801) (lf 119311307415701) (lf 1144045712696983726)) (node (lf 2214846487) (lf 105015642841255) (lf 12839366271999406669900) (lf 1144052860663447770)) (node (lf 29140078338083) (lf 46734143692805) (lf 1013431976446263456) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (lf 55528357437477) (lf 11953940561512800755716) (lf 6778806307)) (node (node (lf 11678236816) (lf 3187075) (lf 11678236816) (lf 11678236816)) (lf 216195324652584968) (lf 7315628109) (lf 15638012073)) (node (node (lf 30238650343447) (lf 1753174) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 990909030104334484) (lf 15906709681)) (node (lf 4228112407) (lf 9076653869361651925142) (lf 15101305051) (lf 8389607516))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (lf 125906229436579) (lf 56630687899719) (lf 486445941139456036)) (node (node (lf 11879587985) (lf 98967321215016) (lf 11879587985) (lf 11879587985)) (lf 129204361732267) (lf 53331750395921) (lf 9224444023324234498218)) (node (node (lf 819742003801809042) (lf 123158724870216) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879686289) (lf 9076798002144061571222) (lf 811091)) (node (lf 53328528793625) (lf 833265998702641304) (lf 53332690034775) (lf 572022031244836926))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113757855876) (lf 468418346611163144) (lf 4353927054535982596134)) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390243469) (lf 6107603027) (lf 130307900350637)) (node (node (lf 119309428007063) (lf 125359358771296) (lf 119309428007063) (lf 119309428007063)) (lf 12282388627) (lf 1008925627905540248) (lf 1040503)) (node (lf 15100813465) (lf 140200686117047) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 8560262142083443769480) (lf 7047274569)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 46734814781461) (lf 1648378493627318318)) (node (lf 14698111123) (lf 1499191) (lf 14698569883) (lf 2056315)) (node (lf 11208532131) (lf 106115691389089) (lf 53332488618016) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 112713432342661) (lf 15504023779)) (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 468400752277356552) (lf 14832771277) (lf 7315742819)) (node (node (lf 47832447049751) (lf 2064508) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681342992) (lf 52232641372183) (lf 130857723297968)) (node (lf 10805829783) (lf 106115288719541) (lf 123709890928845) (lf 16980590828))) (node (node (node (lf 11074117765) (lf 3277119) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (lf 12953460881) (lf 123709622509781) (lf 2056439)) (node (lf 53330676293657) (lf 35738356211759) (lf 53332690001951) (lf 140204310257855))) (node (node (node (lf 9740205143287027277828) (lf 3178833) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 30239724216359) (lf 128106595147973) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 125355869110316) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 6107586579) (lf 15906676909)) (node (node (lf 119309428072601) (lf 126459138850916) (lf 119309428072601) (lf 119309428072601)) (lf 3557179428) (lf 6241869907) (lf 8523800679)) (node (lf 106113677861009) (lf 140200551833759) (lf 1008928926708973726) (lf 3326211))) (node (node (node (lf 13758505101) (lf 3342687) (lf 13758505101) (lf 13758505101)) (lf 127005875298467) (lf 876635) (lf 7047258153)) (node (node (lf 99516071190661) (lf 105565330604086) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 46734747664404) (lf 16040943791)) (node (lf 87971266199692) (lf 279253416822489110) (lf 53332555817045) (lf 8523833451)) (node (lf 12013854883) (lf 106115624206496) (lf 123709890961617) (lf 3195157)))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 125908377247941) (lf 15504007331)) (node (node (lf 5436088337) (lf 109961363914776) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123428) (lf 15906480325) (lf 7449960491)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 531476438915268630) (lf 129757943038128)) (node (lf 12819095707) (lf 106115288719513) (lf 15101305037) (lf 2089087))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 3422740499) (lf 125355600674856) (lf 3422740499) (lf 3422740499)) (lf 26941055131685) (lf 14027432081) (lf 68726792233005)) (node (node (lf 17593863946260) (lf 126458065109076) (lf 17593863946260) (lf 17593863946260)) (lf 3557187619) (lf 123709622509721) (lf 2056419)) (node (lf 10805829785) (lf 69823350956063) (lf 12913153249393756520478) (lf 1148555360443547838))) (node (node (node (lf 110512261111941) (lf 3227987) (lf 110512261111941) (lf 110512261111941)) (lf 56628540137507) (lf 128106595147913) (lf 8781695141208057757862)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (lf 1433647) (lf 14295916691) (lf 139104127590605)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557064724) (lf 4501428942933745877018) (lf 7986798647)) (node (lf 1335331) (lf 1581121) (lf 1843297) (lf 3227913))) (node (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035927981531652258) (lf 1925339) (lf 128108608659657)) (node (node (lf 14295408773) (lf 123157516910646) (lf 14295408773) (lf 14295408773)) (lf 16040452263) (lf 121510330785941) (lf 140203773485287)) (node (lf 120956615032972) (lf 531458844581478422) (lf 68725987057749) (lf 16980599003)) (node (lf 24741763391523) (lf 46734412161093) (lf 8302034753247350751392) (lf 3211543)))) (node (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (lf 99517145063587) (lf 954875284611965060) (lf 59930162520101)) (node (node (lf 14026940557) (lf 125354526933016) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034107016) (lf 15906480269) (lf 16846266603)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 119311441649815) (lf 974899)) (node (lf 14966841503) (lf 101716973658265) (lf 16980353237) (lf 572024230805094494))) (node (node (node (lf 22541666164741) (lf 3260743) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855906) (lf 44535120437257) (lf 61029942616135)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (lf 486415151055323148) (lf 15101206673) (lf 15906726117)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 12282405043) (lf 119311307448473) (lf 1859763)) (node (lf 123705863954585) (lf 11732696719620923834398) (lf 140202833862875) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3195229) (lf 110512261243017) (lf 110512261243017)) (lf 10847144912193109418018) (lf 119310502109321) (lf 1908841)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 981902380739747986) (lf 9298226494919463764140)) (node (lf 155033153003538) (lf 101167217918100) (lf 14832853147) (lf 17114783927)) (node (lf 2886000675) (lf 35738289045536) (lf 53332555735073) (lf 3244301))) (node (node (node (lf 148437157003280) (lf 3285391) (lf 148437157003280) (lf 148437157003280)) (lf 26940786663433) (lf 6241787981) (lf 128108608430249)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 121510330671253) (lf 16040960177)) (node (lf 4228128799) (lf 105015642742935) (lf 12839492374438441861196) (lf 2072701)) (node (lf 55528357404707) (lf 55530236715013) (lf 1013430876934635680) (lf 3277083))))) (node (node (node (node (node (lf 141839281831940) (lf 3195173) (lf 141839281831940) (lf 141839281831940)) (lf 29139809902597) (lf 11953940565911115702276) (lf 7181492323)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 468400752277372964) (lf 6241755149) (lf 1049465172316979368)) (node (node (lf 47830836387863) (lf 1835104) (lf 47830836387863) (lf 47830836387863)) (lf 35737416572945) (lf 990910679573102740) (lf 15906513073)) (node (lf 6375596055) (lf 9076626847213796245654) (lf 139103053766869) (lf 68727664902236))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 179226167279687) (lf 468429893160960036)) (node (node (lf 14027071633) (lf 100066832859176) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 53331750363153) (lf 1941613)) (node (node (lf 963857191877664914) (lf 125357748158536) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751733905) (lf 9076770979996205891734) (lf 811059)) (node (lf 53330676293663) (lf 864792845495894168) (lf 69825498701915) (lf 140204578824415))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 468418346611146760) (lf 4353900032388126785574)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 130303739076749) (lf 5704933395) (lf 139104127639725)) (node (node (lf 101715094446217) (lf 126458870415456) (lf 101715094446217) (lf 101715094446217)) (lf 819754100241744018) (lf 1008925627771322520) (lf 974951)) (node (lf 12953329809) (lf 140200686117039) (lf 140202699612375) (lf 3260675))) (node (node (node (lf 1207006482650996740) (lf 3244383) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127005338443943) (lf 8560262142083443753096) (lf 7047274537)) (node (node (lf 10268876933) (lf 138550545711156) (lf 10268876933) (lf 10268876933)) (lf 11879702699) (lf 51132995510293) (lf 1648386740300103726)) (node (lf 119857371898002) (lf 34638307680279) (lf 16846119067) (lf 8523849851)) (node (lf 11476967587) (lf 869299194036617376) (lf 123710025212121) (lf 3293455)))) (node (node (node (node (lf 10872832132) (lf 3211559) (lf 10872832132) (lf 10872832132)) (lf 55528894341157) (lf 125908377215173) (lf 15772459235)) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (lf 128105521160359) (lf 15906513101) (lf 7315742763)) (node (node (lf 10256632915856673923090) (lf 2080894) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 97318524526761) (lf 531476438915366982) (lf 1071986469257216176)) (node (lf 12819112095) (lf 101717107974313) (lf 139103322218709) (lf 16980590812))) (node (node (node (lf 13221601413) (lf 3326271) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 14362935495) (lf 130307497435301)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 128654538801323) (lf 14027432137) (lf 68726792429645)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 119311441764553) (lf 2023651)) (node (lf 53330676293649) (lf 35738356211743) (lf 69825498701855) (lf 140203773386943))) (node (node (node (lf 9740205152083120300036) (lf 3211601) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628003282983) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 126455380754476) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693907596) (lf 12470404365078758055954) (lf 16980484301)) (node (node (lf 119309428007049) (lf 138553766936676) (lf 119309428007049) (lf 119309428007049)) (lf 3557179412) (lf 8255152219) (lf 8523800663)) (node (lf 123705863905425) (lf 864796144030826654) (lf 1144037465621479582) (lf 3350935))) (node (node (node (lf 11610988677) (lf 3195235) (lf 11610988677) (lf 11610988677)) (lf 127005875364007) (lf 181426532859980) (lf 57731139051561)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 50583239688212) (lf 17114718439)) (node (lf 990879889287708812) (lf 531458844581576742) (lf 68725987057755) (lf 8523833435)) (node (lf 15235080355) (lf 869299194036617376) (lf 123709890896033) (lf 3227925)))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 15772442787)) (node (node (lf 5436219409) (lf 116558433779736) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 13758931085) (lf 4501501009324950700074)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 119311441748167) (lf 1007735)) (node (lf 14966579355) (lf 101717107875993) (lf 16980386013) (lf 69827243663455))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 44535120453701) (lf 1062975421309026468)) (node (node (lf 5570224147) (lf 126455112319016) (lf 5570224147) (lf 5570224147)) (lf 59926672416805) (lf 15101206729) (lf 13429788191944845590604)) (node (node (lf 13745371906056) (lf 138552693194836) (lf 13745371906056) (lf 13745371906056)) (lf 3557187603) (lf 119311441666201) (lf 2056403)) (node (lf 12953329823) (lf 69823216672815) (lf 12913288357932669026334) (lf 1148555359906676926))) (node (node (node (lf 92919001391241) (lf 3277139) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 119311039013061) (lf 9076843046387410583718)) (node (node (lf 10182836929063844724740) (lf 1474612) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3288719399) (lf 14698602707) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740197) (lf 14967087323) (lf 7986667575)) (node (lf 2617548835) (lf 35738356162593) (lf 53332690051153) (lf 3326217))) (node (node (node (lf 253969) (lf 3309933) (lf 253969) (lf 253969)) (lf 1384489) (lf 15705260236) (lf 128108608659625)) (node (node (lf 14295670933) (lf 125356540198966) (lf 14295670933) (lf 14295670933)) (lf 16040583343) (lf 117112149942421) (lf 131407411994799)) (node (lf 120957017686156) (lf 105015777091763) (lf 68725987057741) (lf 17114816747)) (node (lf 29139809902627) (lf 55530505183301) (lf 1013431976714764448) (lf 3227927)))) (node (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (lf 125905424130211) (lf 1026932878649892996) (lf 59930430971941)) (node (node (lf 10805715081) (lf 138548666662936) (lf 10805715081) (lf 10805715081)) (lf 1342130966160048171) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 100615985488019) (lf 139650862661696) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 122609976533143) (lf 1007715)) (node (lf 8191210140627843104918) (lf 106115288604825) (lf 16980353229) (lf 572024230805094462))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 40133852209157) (lf 40133852209157)) (lf 8412490009117514285188) (lf 468418346611163204) (lf 61029808365639)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 486413501586505740) (lf 1008921229187940496) (lf 16980484331)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 123709622395033) (lf 1728691)) (node (lf 123708011454623) (lf 11732696719070564040734) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 3244381) (lf 756688309946753156) (lf 756688309946753156)) (lf 96218610196643) (lf 8560262142083443769540) (lf 7047274597)) (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 1744981) (lf 1957999)) (node (lf 155037179559963) (lf 828761849185206420) (lf 14967070931) (lf 16577781975)) (node (lf 3422871587) (lf 35738289045536) (lf 53332622934096) (lf 3162383))) (node (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 7315529805) (lf 15638241481)) (node (node (lf 17044108140563) (lf 1572928) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622121) (lf 990910679573217476) (lf 16040927441)) (node (lf 6375612447) (lf 135802505322663) (lf 12839492372788973043788) (lf 68727732019293)) (node (lf 55528894275619) (lf 55531042086981) (lf 1859683) (lf 3326235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x374076821d001d 0x13fa4acc35b06ba 0x1ca41b8495b881e 0x16b41d7895d8a22) (w 0x167c23b495f821a 0x1c9c1b749618b16 0x13a24b1c2510c8a 0x2424481896587f2)) (q (w 0x9a414d49679202 0x8b400749698cf6 0x22b24b6c21d12d7 0x197c336892904d2) (w 0x25c60e583ec92df 0x25ce0e481b90109 0x25d63bb877908ed 0x1a1a4bbc22706b5))) (q (q (w 0x20724bcc227046a 0x1f418587df110a 0xfc24bec09312f7 0x1f3c3e6497f873e) (w 0xcac3894981800e 0xbe41ec4983897a 0x261e3538782930b 0x21124c4c58f0f15)) (q (w 0x1c23787c31106 0x160c2c984769317 0x263e07e8370931b 0x26462c3859908ed) (w 0x1f0a4c9c333069d 0x1f823e2c0070f8a 0x1c03e87c1110e 0x24006823e932b)))) (q (q (q (w 0x26661028624932f 0x1ac169499b8c02 0x17e24cfc32b133b 0x3a41ae49a1897a) (w 0x26960d683da9347 0xb4c16781e70561 0x26a6104834c934f 0x18ca4b1c75512c5)) (q (w 0x13b24d5c6cd046a 0x9441b749ad87e6 0x6fc0e98084935f 0x26ce19183ec9363) (w 0x9d24dac1c70109 0x83c1a649b783d6 0x26ee03580aa9373 0x1fa24dec2010699))) (q (q (w 0x20fc3f4c07d0f9e 0x27062b58780937f 0xdca4e1c56b0f11 0x27163aa86450e4e) (w 0x18ca4e3c0f706c1 0x1c0437e828703e6 0x199c49449c985f2 0x27360e780849397)) (q (w 0x273e06f84d50a01 0x11da4e8c4d10a41 0x27562ca89d38b0a 0xf3a4ebc2510c89) (w 0x6542b443cf832a 0x276e268852493b3 0x17824eec345001d 0xcfc00749df8b56))))) (q (q (q (q (w 0x194a4f1c34113c3 0xd724f2c60d0cee 0x149a4f3c34101ca 0xec41ec49e989a2) (w 0x27b62c7850093d7 0x1e3a4f7c7710f19 0x13c431a49f18b3a 0x221c42144f18e76)) (q (w 0x27ce03e846f0fc2 0xa624fac3290e25 0x27de341839d045e 0x27e61cd839d1155) (w 0x25124fdc67f11c5 0x3124fec91903a2 0x37c00749ff89aa 0x280e25b85fc9403))) (q (q (w 0x28161ce839f11b1 0x205a503c7390f21 0x37c0ab4817910e 0x1a0c14b4a098a7a) (w 0x1b5c3c64a0b8456 0xc7c19488c2941b 0x89c1cc8292941f 0x3741ae4a118636)) (q (w 0x27fa50ac3411427 0x1d6c2924a1781ca 0xc8c25b87149433 0x130c2764a1b8d9a) (w 0x18445008502943b 0x122c2104a1f8e76 0x1402510c46508c6 0x1b443c64a2389a6)))) (q (q (q (w 0x289e19f835a944b 0x2562514c21d06b5 0x7941214959873a 0x212121c29d0536) (w 0xf041c04a2b862a 0x28be0c78084945b 0xd0c1c04a3185d6 0x1ccc1c44a3384c2)) (q (w 0x99451683c1146b 0x28de1998350945b 0x28e61e2875d0f65 0x28ee300865f0c4d) (w 0x28f61308343070d 0xa7251fc40f0c69 0x3a520c31b044e 0x1ac43c14a4384c2))) (q (q (w 0x1d7c2934a458ece 0x21f441e4a47885a 0x1eca524c7f9107b 0x1dc43c54a4b8dde) (w 0x293e1348298949b 0x294624a84930f15 0x294e113831f0539 0x18ca52ac3b10f3d)) (q (w 0x8841b04a578dae 0x296e306863094b3 0x56252ec21f0531 0xa7252fc53f038a) (w 0x212530c31f0456 0x9841c34a6384ca 0xa6c0f2829c94cb 0xf1c1e4808494cf)))))) (q (q (q (q (q (w 0x12dc29f85fc94d3 0x165c536c1c514d7 0x29c63ba847694df 0x12b42fe4a738ee6) (w 0xd6c070896c895b 0x3841ae4a7586ba 0x29e639d850094ef 0xae4160868f0541)) (q (w 0x29f6358878894f7 0x212a53fc5ab0f41 0x1f3e3fd846f0f9e 0x1402540c1c502a5) (w 0x2a0e075859d09a2 0x2772542c57509dd 0x1d6c3da4a878686 0x541aa4a898b82))) (q (q (w 0x2a3625b85f49517 0xa6a547c32907cd 0x210c2374a918d0a 0x2a5630886329527) (w 0x18e254bc39914e9 0x2a6e1158a998d9a 0x103c3184a9d881e 0x29061cc8a40953f)) (q (w 0x212550c2f30535 0x1c8c3c24aa38b86 0x2a0629f8a80954b 0x2a9e37983170e25) (w 0x2aa638e87230f41 0x1e8e3d287170f45 0xe5c012809b00c1 0x13b204dc295052e)))) (q (q (q (w 0x2aae1a787a58e52 0x24421f4aad81a6 0x130c2884aaf8886 0x65c2b185ce9563) (w 0x1a2c34886229567 0x23c04683de956b 0x1afc3678a70956f 0x2ae63c9878f14e3)) (q (w 0x10ba55dc7670f05 0x1f0255ec4330cfa 0x9544ca4abf910e 0xdc41b7810b04ae) (w 0x2b0e30086249583 0x1efe3df884108dd 0x212562c4bb0109 0x292a563c32d0632))) (q (q (w 0x1cd43d94a4b8ee2 0x118a565c6511593 0x140a566c0530822 0x183c3184acf81de) (w 0xc5c0424ad18d7a 0x2b5608c808495a7 0x16ec56bc4d70a41 0x1ba4309865095b3)) (q (w 0x2b7635f870a95b7 0x1ee23c5c6c90f15 0x1c4c56383c90b8a 0x149256fc6ef0eb2) (w 0x17042174ae18236 0x8c420c863495c7 0x103c33a863495cb 0x134c2824ae78c1a))))) (q (q (q (q (w 0x8dc111800e95d3 0x1ef444287ea95d7 0x2123f5c00701b2 0x2bbe0c88aed814a) (w 0x20b2578c2310531 0xefc579c7e510fa 0xe7c1f74af580fa 0x15bc356846e95ef)) (q (w 0x2be63c28783090a 0x8f611e800b0489 0x2ba2122c0d306a9 0x124c5394ae98b0e) (w 0xa2257dcab90f1a 0xa1a57ec2510cd2 0x1e0a57fc66304a2 0x2c0e3128b018e3e))) (q (q (w 0x26d227bc4f70839 0x2c161f483f10792 0xe1a4d7c755135d 0x9c5434b07823a) (w 0x4741c3815502b2 0x27360de89cc9613 0x18d424a802b0839 0x8c4585c2990c66)) (q (w 0x108c32d4b0d95ca 0x1c7c3124b0f8dbe 0x18d2589c7871623 0x12409b4b158826) (w 0x2c660c98166962f 0x2c6e17681eb0561 0x1cdc204852f09fd 0x2c7e03982d2963b)))) (q (q (q (w 0x211a590c2470c8d 0x21843e4c46f0f92 0x2c8e101828c908f 0x1c52592c4150c6d) (w 0x29c43c94b278d0a 0xd42538c77312c2 0x34c2764b2981a6 0x2cb633b86329657)) (q (w 0x18ca597c771121d 0x2552598c7350d06 0x12409d4b338e8e 0x2cde1d58382966b) (w 0x287259cc3f909dd 0x1c942764b3b87f2 0x2fc58c4b3d8c4e 0x2cfe0d681349633))) (q (q (w 0x1cb45a0c11d0a4d 0x18043114b438e6e 0x2d1e26184e8968b 0x23f2422c84508dd) (w 0x4841c34b498e96 0x2d3633986329697 0xd825a7c3010519 0x19fc3184b51846a)) (q (w 0x130c2754b538816 0x2d5e4b08ab896ab 0x29d25acc2690705 0x65c0b34b5b871e) (w 0x17f424584fe96bb 0x13fc0a4850496bf 0x1cdc5af4b618e6e 0x2d8e05e816696bf))))))) (q (q (q (q (q (q (w 0xd725b2c0f706b9 0xc041f04b6781e2 0x1414063834e96d3 0x2db6300864296d7) (w 0x2123f0c7e100f9 0x191a5b7c3210622 0x1d5c1b84b71884a 0x8244a84b738212)) (q (w 0x2dde39484ea96eb 0x1a9c31b4b7986a2 0x2dee277878107e6 0x28da5bec3f91689) (w 0x4044ca4b7f8412 0xccc1a64b81820a 0x2e1639084ea9707 0x184c23b4b7b96f6))) (q (q (w 0x2e1e2168ad90ca2 0x262a5c4c57509d5 0x118a5c5c6070c12 0x34c09d4b8d80ba) (w 0x2e4639d865a971f 0x2e4e29284530a55 0xe1c1c282f3145d 0x2e562538444945f)) (q (w 0x2e5e268852f0a01 0x13fa5ccc59d0a01 0xccc1b94b9b8e62 0x2e7e123838a973b) (w 0x1c4a5d0c6a70f11 0x212c2374ba38d32 0x2e9e1cc8362974b 0x149c29484d70b9d)))) (q (q (q (w 0x28b61c98a2c9753 0x2eae3ac86ef0ca1 0x13a23eac8830fa9 0x17414d4bad87e6) (w 0x2ec616b836e975f 0x1a41ac8831069 0x11ba5d9c8850f7a 0x5da5dac76b0ed2)) (q (w 0x1e825dbc06b0382 0x16942874bb98ece 0x2a941a74bbb8992 0x2efe02d829a977b) (w 0xab25e0c2310c65 0x168c29242ad8d42 0x2ddc1a74bc381fa 0x2f162b580d316ef))) (q (q (w 0x2eaa5e3c393151d 0x1bbc3d84bc98c1a 0x2f3607e85249797 0xd3a5e7c7670f09) (w 0x1545784bd18e3a 0x2f4e19383f095e3 0xd325eacaa51379 0x1be43294bd7954a)) (q (w 0x130c2894bd984ce 0x2f7639084e897b7 0x1ac44844bdf8f0a 0x1ad45da4be18f12) (w 0x20c44258af90f12 0x3340fd80070f9a 0x15ac5de8bd701aa 0x183c31947cd920e))))) (q (q (q (q (w 0x2be6340884b8d7a 0x2e0c4dc81f31232 0x16542c284770666 0x274a5dac8ed0f9a) (w 0x29a43db89d38dd6 0x12f425885e912ea 0x1ee439687b697c7 0xd34107889c8f6f)) (q (w 0x1bac23b47b98d02 0x1c4c24c89d297cb 0x223c19987b90e2a 0x2aa3dccbe30652) (w 0x7444bf4be380ae 0x2f145da83290f72 0x46c04247b98f9a 0x4745aa8914976b))) (q (q (w 0x2f9e0ad8159018e 0x2fa61e583cd0109 0xe141c181151485 0x15c0288a8717d2) (w 0xe12521c3970eba 0x1bcc39c80850232 0x1d745f487b70f6a 0x25d44e987b097d7)) (q (w 0x2fac1958be30936 0x15ac5f385ed0bce 0x126e52183970eba 0x126c2f581cf17d5) (w 0xf14547449b872e 0x126e1cb849b03a2 0xfbc2f3c3271455 0xfaa2f6c5eb0b8a)))) (q (q (q (w 0x1ce41c182651362 0xf141c985ed0f6a 0x1ee43ae849b1126 0x224224dc7cd178a) (w 0xf141f545ed978a 0x17b447f81d1072a 0x8045c145ed8f9a 0x29a42e287b68f73)) (q (w 0x1eda4e9cac70f9b 0x272c4564a2b94d2 0x19c433288b69397 0x2e0c47549cb9396) (w 0x12f42f48a2a9487 0x2f1619988ea9457 0x2f145f1c9bd1151 0x1bbc5158ade97cf))) (q (q (w 0x83c10088b49457 0x28ae33c8a2a95bf 0x2f9a5f5c3ab135d 0x117a24dc5ed0936) (w 0xf0404245ed87e6 0x3f41c44be78786 0x123422f43898756 0x2ed42944bed8926)) (q (w 0x11dc2f484b90dee 0x2b645f68465170e 0x1bde29f875f085a 0x1482599c7451665) (w 0x16842acc5590aae 0x14dc3af842d17da 0x2ed60cc8084970f 0x2fbe1d586df0f3d)))))) (q (q (q (q (q (w 0x2fc624c869908ed 0x2a8a5f9c7130e2a 0x2c24294805904de 0x10b408e86f7072a) (w 0x19e40e18537170e 0x2ccc450894311fa 0x1d0c3a287490e96 0x23f606383548def)) (q (w 0x552551c11d02a9 0x1a0431c498f931e 0xe0c08c8a629613 0x15ac5e74bf5870a) (w 0x2fe65e7890e97ef 0x149224dc49b0ad6 0x13943134bfb822e 0x18841a644e58e4a))) (q (q (w 0x2ff6199878917be 0x9c25ffc20906a1 0x300638786530626 0x29a4042831107d9) (w 0x301619989a89807 0x301e37586c10e21 0x2b0a604c1a107d9 0x1a9c45188cd0412)) (q (w 0x1c4432e86850cfe 0xcb44e94c0b97e6 0x16144ea86eb1816 0x274e51588cf096e) (w 0x28ae33c86ef0e25 0x12dc1918c0713a9 0x20d443a49d393a6 0x186c06a86b9080a)))) (q (q (q (w 0x2d1c39584eb0906 0xeac1f6461b8986 0x30363d08ac71817 0x14cc2fd85a30b86) (w 0x1e04344861b1192 0x10d42b581cb13aa 0xccc3a28767096e 0x234e4e988d3117e)) (q (w 0x1a1438a86c113a9 0x243a607c4b70646 0xfb4608c3ab1772 0x14fc37b85fb0b46) (w 0x12dc3be812b0386 0x1b4c3884c138646 0x305e19183f0982b 0x304c1a483a50396))) (q (q (w 0x137c4e988d3181e 0x274e199836e91a7 0x303e0e1832912fd 0x24124ddc4bb1375) (w 0x241c4878c138b56 0x1df437b8c111833 0x1d2c47946f794d2 0x137c37b4c1b8e92)) (q (w 0x307619989ae8def 0x307e47588a91216 0x1bdc60f8679170d 0x4ac3be84df0756) (w 0xc8c4dd83ed0def 0x23044698c0f0386 0x1cac348861a970f 0x1d9c3ce84c30f02))))) (q (q (q (q (w 0x243c60c89050666 0x70c4d9461b91d6 0x2e1c02c805d0dee 0x82446646f791a6) (w 0x1bde37b88c0970f 0x91c607c1f3052d 0x34c199836f146e 0x2d22610c89111d6)) (q (w 0x29a46108b498e8a 0x71c4dd4c218756 0x1a146104c238646 0x91c36f86589843) (w 0xccc1b787670f3e 0x10b43af88eb121e 0x10d430d8c1f0cf2 0xeac534861b9692))) (q (q (w 0x1e02610c3231842 0x7cc39082d30d4e 0x31c0b58b7909d6 0x18e44844c258ad6) (w 0xfcc3c086a70c42 0x13ac27781f30e42 0x224447580d3146e 0x1bbc5654c278ad6)) (q (w 0x309e3428c269597 0xfa2614c0d31121 0x3084613cc27074a 0x15ac1a483231846) (w 0x18e2610c8d30dee 0x1a9c31088cd0cfe 0x13bc39083f30f02 0x34c51b81f309d6)))) (q (q (q (w 0xfc2611c8bf1116 0x71c02d8c2b874a 0x308c61083230692 0x2e02616c56b0dee) (w 0x6ac17181d70046 0x1d9c3cf8a3709de 0xdbc1b880d3171e 0x2244483890f0666)) (q (w 0x30b45348b4911d6 0x308c61080390756 0x234e2b588d30dee 0x234c1918349184d) (w 0x1bde2b586f71846 0x1f92469c50d0c8d 0x2bcc03e47e590fa 0x54a610c3bd15e7))) (q (q (w 0x12644d34c238072 0x5b42ae85a108e6 0x71c190806b184a 0x30963be84df0102) (w 0x14a2613c0fd02a9 0x201a616c75f085a 0x1cc42944807910e 0x46c2e185238a46)) (q (w 0x30be37a87b28a53 0x1bde24d86f711fd 0x30c63ef88851001 0x196a0d8c07d0362) (w 0x9240f14c338dbe 0x91c3408294986b 0x8ac1f383ab06de 0x30de0e18333073e)))))))) (q (q (q (q (q (q (q (w 0x1b7c3af86730ca5 0x91c3b3879f1832 0xdbc4878c110c1a 0xeac6128a69183e) (w 0x2ff4484833311fe 0x143a61cc56b11d6 0xfb261dc5df086e 0x242461b81c31872)) (q (w 0x15ac47f88eb17fa 0x30c6618807c986f 0x1c843c086a71611 0xfcc5bc81f309d6) (w 0x30e644880d309de 0xf9c1d58673183d 0x18e40b48c39074a 0xfcc3c086a705a6))) (q (q (w 0x13ac27781f30e42 0x30dc44880d316f2 0x2ff448488ff0692 0x23fc191856b11d6) (w 0x30de377870c82d3 0x5a461cc74b11d5 0x1834339863082d3 0x5a424d88c0987b)) (q (w 0x30fe27284e882d3 0xfe44ea86c512a1 0x1e04390876709d2 0x262a620c56b0d4e) (w 0x442621c4c7098a 0x1fdc622c4c3098e 0x21ec339888312ce 0x93436f86e50e1a)))) (q (q (q (w 0x22a460f818704a2 0xdc41b78bb90f3e 0x25c41f883ab073e 0x1d9c199812b09be) (w 0x2754344890f1882 0x31062b5874b0386 0x1bd43d88ae30cb5 0x307c12387590c26)) (q (w 0x25d44b883ab06de 0x70c1f8839f1882 0x1d2c2ca89d50666 0x23fc0b486f70646) (w 0x2b8e47586f71202 0xfe4484860f16f5 0x34c5bc84ef03e6 0x24042b5889113aa))) (q (q (w 0x31063408c2a96f7 0x2b8c0b486f716f5 0x1bde069899282d3 0x23020f6c1ed0e81) (w 0x2de20b4c49b02d2 0x30945f34ae381a6 0x3096069813496f7 0x21451680fd1122)) (q (w 0x6840e181c7036e 0x2ef2516c39307ce 0x12643884c4781a6 0x1ecc4ba848d891a) (w 0x243c042875d0de6 0x31261f681c7036e 0x19cc21885470a41 0x18e43b185570cfe))))) (q (q (q (q (w 0x2c7c48489050b42 0x82426084c307e6 0x2de45c484ef03e6 0x137c2b5889101a6) (w 0xf9a625c9070efa 0x312c626c1c3072a 0x1d9c45487810d4e 0x15ac5bd8a2d1892)) (q (w 0x23fc191816911fe 0x17408e8a5e945b 0x2dee02e815a94bf 0x12f438886a1059d) (w 0x27545f386c100d6 0x474291497192e2 0x23fc19189709893 0x1ed20b4c169145a))) (q (q (w 0xe124b8c55b0aae 0xfaa516c7630246 0x5a44604c4b872a 0x21f440141698936) (w 0x14fc546449b9046 0x210c44388789007 0x7c2411c46f0dca 0x1644dd4a8d854e)) (q (w 0xc9418980849377 0x17e438187b6989f 0x1b8412d4c518b8a 0x210c003846f040e) (w 0x220c44387c31022 0x15e42da886710ca 0x1f0e17181d70ae2 0x1ae2421c72706a1)))) (q (q (q (w 0x11bc420888510e2 0x1ef444288049083 0xe123dec007042e 0x1d9c3c04c538242) (w 0x315e393862498ab 0x7c262cc7350ca5 0x34c1a74c5b8c22 0x2960528a3098bb)) (q (w 0x2422518c57516f1 0x28c445482090d9a 0xfc40a485f698bf 0x269c4bf8c5f120e) (w 0x36c0b384750ac6 0x1ac5db8173018e 0xf4a62fc08100fe 0x5cc167819505de))) (q (q (w 0x318e340890898c3 0x12fc48486730e1d 0x23ac60f861b17fa 0x1e7c36f8c550d4e) (w 0x2d242ba890f0ece 0x31543538c6100e6 0xacc0b48575121e 0x29a430dc9070756)) (q (w 0x5a447f897f18be 0x307e1fc862a97fb 0x24041048c658cda 0x1b3453588a91212) (w 0x10fa633c97f0d4e 0x2414484850d07f2 0x1c3429a84a10ce6 0x168c36f85f70bf2)))))) (q (q (q (q (q (w 0x26bc608879f1216 0xccc3b3867106e2 0x23ac48788a91202 0x319c5358b490756) (w 0x317c534897f17fa 0x1e025fec8ff02d2 0x31544874c118aea 0x2f3a62fc9070aea)) (q (w 0x5940074c678aea 0xa9c1654c6988ee 0xdc40c38bb898d7 0x9441444c6d8772) (w 0x23fc5fe83ec98df 0x2ff41ca83f097fb 0x318c3864bfd91fe 0x15d451884ef0c42))) (q (q (w 0x1a9c448890701a6 0x317c3b3879f0dbe 0x318e3a583ab121e 0x2c638c2b10591) (w 0x59c07d81f308ea 0x31c05e89071462 0xf1c035817302ee 0x137c1a48a690792)) (q (w 0x1ac30d8c6318e7 0x31cc62f86a718c2 0x186e0b488ff17fa 0x1a9c3108b091211) (w 0x7cc39083f31822 0x15d45188b8909de 0xe94448890701a6 0xd24475861b07ce)))) (q (q (q (w 0x1c3230dcbfd11fe 0xfe435389091882 0x28dc3e184ef18aa 0x224448080d30202) (w 0xccc63685d50692 0x150c28486df0e96 0x168c2fb85f9096e 0x243c3b3879f1772)) (q (w 0x1d2c26f836f06e2 0x31c23e1c3ab0666 0x3ec23a800b0452 0x5cc0bb80bd02ce) (w 0x29a41e483c700d6 0x1f0e26f83490f86 0xfb23e0c7c1000d 0x2ff447f81690f86))) (q (q (w 0x23fc1a48c2b0c36 0xdca30dc8eb17fa 0xc407d47c38212 0x5cc0bb82d3017a) (w 0x2f9c62f806b0d4e 0xfb426f8349078a 0x243c1e283ec81f7 0x23fc0b480fa9613)) (q (w 0x2d8a07dc61b17fa 0x26840b981770ac6 0xfb41e18be700d6 0xeee57983ba96c7) (w 0xcdc19a82070f89 0x5a45b180fa95e7 0x1fd207dc61b11fe 0x1f230dc007157e))))) (q (q (q (q (w 0x10b45c647e58fca 0x130c0848510957f 0x1d7c216865096c7 0x2ff62e085f6971b) (w 0x310648586651201 0xab262fc6010c89 0xbb44db42ad85e2 0x25be335896e936f)) (q (w 0x286a4fbc05d13ed 0x1a045304a1b8cfe 0x296619f8a5894c3 0x2b32561c65f1585) (w 0x1d645ec4acd8a7a 0x2d7e2c68b5e97b3 0x257a4cdc6631335 0xe5c5fa495f8eae))) (q (q (w 0x2b063a98ac097eb 0x1a3e3c7c7000d 0x1f8c03e40078f96 0x1f7e3ef807c8f97) (w 0x11ba03ec7e700f9 0x215c267446f9092 0x1f9e42a84ce8fc7 0x182a267c859099d)) (q (w 0x22143ef460b90de 0x1f6e44387da8fbf 0x21723f6c8870fd9 0x221c4394849910e) (w 0x1f0644387c090ab 0x182a42bc8871525 0x220c41d460b910e 0x1fbe44187ee9077)))) (q (q (q (w 0x20423fbc8830fed 0x220c3f348119106 0x202643e88088fcf 0x1a3e3c87d0f8d) (w 0x21ac03e400790d6 0x11be435846e80fb 0x1f5a267c86b099d 0x20c43f947d79062)) (q (w 0x1fee41887fa8fe7 0x20323ffc8310ffd 0x20c440a480d9062 0x206e418881a902b) (w 0x20ba413c831104d 0xcc27b482f9062 0x20c63ab8b6289ef 0x85a42cc6c108ed))) (q (q (w 0x1f1440288450d5e 0x1cbc32c485d9766 0xccc1b846558caa 0x21be39f850490d7) (w 0x1caa439c7370a05 0x1f243f189810c0a 0x21f62d385ab174a 0x220e24c84950a09)) (q (w 0x221619a83370f89 0x10c2443c60f0e81 0x2a4e29185250ebe 0x1a9257bc31b15ed) (w 0x21b25b1c6f50c26 0x16d40498c618fd2 0xf643c2817f0a96 0x318e3b38bb907b6))))))) (q (q (q (q (q (q (w 0x17f2636c4bd0e29 0x51c14a4c71897a 0x1cdc2804147852e 0x64c05f812898e7) (w 0x1d6437a8650817f 0x31de102828c98eb 0xa224dfc9bf0855 0x16d263cc24903ea)) (q (w 0x1b6c23b4c7b90d2 0x1e3c3c987730eea 0x31fe39d852098fb 0x5dc0b980e102cd) (w 0x149426b84769903 0x29de1a08a769907 0x321603e887f0dc9 0x11da643c8311209))) (q (q (w 0x322e36d8c898d8e 0x11da646c4c709d5 0x40405c4c8f8d9e 0xf414440b9898e) (w 0x324e0d5813a9923 0x16bc4f94c958086 0xfe459e4c978b4e 0x191a64dc66f1933)) (q (w 0x9443318c9d8c02 0x20ec2144c9f8eaa 0x1d3c53f4ca18f96 0x129c2518c9694ff) (w 0x15b42b98ba49947 0x329e1fc8626994b 0x32a606680d51315 0xd6a655c3f30c4d)))) (q (q (q (w 0x8e458a4cad867a 0x48c2e78520995f 0x32ce1fc84469963 0x32d645e86a71331) (w 0x32de36a86c308ed 0x32e625487bf1099 0x32ee1d983b50f95 0x149a65ec5af0225)) (q (w 0x8045c34cb19962 0x91c07e838a970f 0xfac1e18b6e997f 0x1b0c3c84cc187e2) (w 0x91c3294cc38ee6 0x331631282870bfe 0x331e20586750c61 0x2b1a664c4a10bc5))) (q (q (w 0x8cc1b14ccb8786 0x30ce1238c32999b 0x333e0be817f0f41 0x13ac27684810809) (w 0x1f8441987c1098e 0x186c0894cd18fbe 0x33562d5811299a7 0x335e262854b09d5)) (q (w 0x1caa66cc6d70f21 0x1f044074cdb898a 0x13ac240857c99bb 0x21a42da84c3143a) (w 0x335c3ef87e510b6 0x1f24430857c8b6b 0x13ac24084ec99af 0xf4011828c99bf))))) (q (q (q (q (w 0x338e24184ee99c3 0x4ea672c4051439 0x11ec2774ce7807a 0xcf41d34ce988fa) (w 0x1792675c36106c6 0x7cc6754ced8952 0xe341ae4cef851a 0x18243234cf1867a)) (q (w 0x33d6024828899e7 0x33de46582351289 0x38467cc0f3001d 0xa1c00b828a99f7) (w 0x335e66f8cd699fb 0x4ea67fc1f3050d 0x127a680c0430352 0xeac5cf449f80e6))) (q (q (w 0x340e0c28134973f 0x1f82682c8851089 0x2352683c3b9076e 0x6b41f04d098e96) (w 0x343663e88c29a17 0x17e2687c6c91199 0x1d245584d11896e 0x345636488e29a27)) (q (w 0xa3268bc4b10bf1 0xfcc31b4d198606 0x32c07f81349a37 0x31c0998cee81ff) (w 0x347612e828a99df 0xffc1fc84e719d9 0xa340eb828a99db 0x34860d183da9a3f)))) (q (q (q (w 0x348e01e820b0519 0x17044d08be90f6d 0x2140358c809a4b 0x32ca693c5c50b7a) (w 0x12240334d298092 0x18da695c2bb0572 0x6a43e54d2d8c22 0xf141c683ea9a5f)) (q (w 0x34ce40282189a63 0x34d60fa8249050d 0x31461f68c51158d 0x1f14591c03d1645) (w 0x332c1f54d379a6a 0x34e61c68ccb87e2 0x1d0269dcab91219 0x31c4d64d3d89ae))) (q (q (w 0x10124d6cceb0c6e 0xd040074d3f99c2 0x350e09782889a83 0x347a6a2c0490889) (w 0x211c2bd4d478266 0x6940828138908f 0xc1c0d483e09a93 0x353611a8cea9a97)) (q (w 0x4ea6a7c4c509d1 0x20941864d518126 0x35560fb87c09aa7 0x355e200820b1679) (w 0xd8c1a0833f19f1 0x9b43294cf986b6 0x31a26acc7610c2a 0x5dc0b8806f00e6)))))) (q (q (q (q (q (w 0x1bc0bb4c6999f6 0x3fa6adccfb001e 0xd041ae40ff8346 0xbfc1d983d89abb) (w 0x68c1da83da9abf 0x342a6b0cd5f13e6 0xcfc6ad4d638602 0x8d406383610682)) (q (w 0x41409a4d6589de 0xdac1454d67999e 0x242c21281129ad3 0x12ac339817b088a) (w 0x18e40248b17166a 0x20cc35383f3080a 0x1e0c59588510fea 0x15e43e08bb31212))) (q (q (w 0xcdc19988850aea 0x7dc10487230e52 0x31745de81f3040e 0x340606983551a02) (w 0x23046b5c32301f5 0x35be211852a9adb 0x17e460383131a4d 0x35c62e08bca8627)) (q (w 0x35ce42286050f89 0x35d637587770f61 0x191a699cbb31a65 0x26845344d778e4a) (w 0x35ee30186229af3 0xa226bec2db1045 0xb6c1434d7f8432 0x131c3954d8185c6)))) (q (q (q (w 0x36161c68cc09b07 0x361e0bd81870bc1 0x49c1e5826b0715 0x342e085c51a4e) (w 0x1ed2693c75d067e 0x17e45f484b112ea 0x349e3ae8d271342 0x24142fc85c31901)) (q (w 0x130c23884b100e6 0x18dc4d6867f083a 0x240c36686111356 0x1eca4d6c2210016) (w 0x1bac3bb806b17d2 0x349c67d8c6902ee 0x2d8c4bc4d278eba 0xb1416184b70e1a))) (q (q (w 0x1b0418986eb0eee 0x33ec634817719d6 0x3fc0af80b88587 0x355c48440b98676) (w 0x2e40ea89ad1302 0xb0c1108ceb018e 0x22444818d2711d6 0x33ea05cc7ff11fe)) (q (w 0x242207fcd4d135a 0x57e35784831aca 0x34c42e08c8711d5 0x180c4cc42c38b46) (w 0xb0c6bc8c50858b 0x13b458b8d3e8587 0x20d469b84c70202 0xc0c17d89f28627))))) (q (q (q (q (w 0x21143a58d670626 0x10140248c788627 0x1efc5d288331302 0x1aa407f89088fff) (w 0x25e66a58d6081ff 0x2e944bc80b9121d 0x15c43c188ff01fe 0x1e142ba89070af2)) (q (w 0x3fe69d89031122 0x26044d6c4c709d9 0xa1c02481f51a7e 0x27cc67782e10516) (w 0x1efc5d281a31066 0x1ac41f083d91646 0x3fc46083010d5a 0x15c43c188ff1a96))) (q (q (w 0x34ec44887850af2 0xb7415e40ff9206 0x2c8c0d1806713e6 0x230418083e107b2) (w 0x1efc5d287d90172 0x1e242ba8579120e 0x224448188ff1a96 0x1d9c487876b0ed2)) (q (w 0x33b2628cd3b01fe 0x2e44f989070346 0x24240b0808505aa 0x352c6a6806b1ab6) (w 0x21343b3890f11fe 0x31c0b881770f7e 0x2e94065898103aa 0x843b587690906)))) (q (q (q (w 0x31443bf84eb17be 0x34ec44880ff0e42 0x351c1f040b99206 0x260405c88c10602) (w 0x120c01080cb174a 0x31443bf8bdf09d6 0x1c8447f88911206 0x34ec07f876b0ed2)) (q (w 0x15d416189068173 0x3fe55d8789121e 0x286c58f841d0c6d 0x2c11086110646) (w 0x1a243548c691212 0x240c2ba89070d4e 0xc86190899c9437 0x17e448084a11a51))) (q (q (w 0xeac3d085a31a22 0x210416189b3121e 0x15c42bc89071436 0x240c07f87850aea) (w 0x3614475874b0566 0x356c0b08c02933b 0x5dc0b881d500d6 0x31c0658ba51302)) (q (w 0x2f7c275815f0042 0x1da43b5877f121e 0x3fc4ce87210ece 0x4bc1b9415f9206) (w 0x260419c8c790492 0x243c18980cb01a2 0x15c44838ba50586 0x1ac435687850aea))))))))) (q (q (q (q (q (q (q (q (w 0x34e4475874b0d6a 0x32c3ff42c381fe 0x1dfc5ef84eb0042 0x23ac16187210ed6) (w 0x1ab435886b51a72 0x240c07f815f1182 0x2e64488d3b0172 0x23fc12282011ad9)) (q (w 0x2e446b8d0101ff 0x2e669d89031122 0x1e120afc60d1355 0xeac3db42c38aea) (w 0x136c1a087408627 0x89423b8975001e 0x18d436586bd0472 0x24145a383f30c62))) (q (q (w 0x18343ac8bab085a 0x1af423b44db97f2 0x16f44cec6cb0fff 0x12dc3778d110e16) (w 0x1e0c35689789437 0x14cc64349798ece 0x34442fe88eb0b46 0x243c4bc88ff1a72)) (q (w 0x15e448384b71436 0x230426d85750ae2 0x136e30689011356 0xfcc4bcca991181) (w 0x28c45a38bd503e6 0x10b448389050aea 0x26ae3068bab1436 0xa044428cbb07b1)))) (q (q (q (w 0x352c1aa834f040e 0x34c4d5890f01fe 0x240448584db11ae 0x199c48188911212) (w 0x2e432e866d0ce2 0x1a4439540b99a76 0xa06070836081ff 0x136e09084d9148d)) (q (w 0x1e124d5c239001d 0x1c942744a1b8ae2 0xbd41384bab8c46 0x300e358899897f3) (w 0x80c628c3031701 0x2bf463c83730516 0x124334875504a2 0x1d3c2d5879c98d3))) (q (q (w 0x33b667d8d5c990f 0x33be1d887510f41 0x9441454d018ece 0x34a639d85029a4f) (w 0x18d2698c5c113a1 0x305269fc40f1a52 0xdd225ac325096a 0xcec3e04c158212)) (q (w 0x12843874d478672 0x1324265898a9a9b 0xcf41c883869aaf 0xb1635582c49ab7) (w 0x31ca6b0c7230f3d 0x17da439c8730926 0x107a6b2c5810b7a 0x13fc2808d678066))))) (q (q (q (q (w 0x35e610486269adb 0x109c6c2c83b1089 0x8244218d789b13 0xccc1d883709087) (w 0x2b4e1958ad29af3 0x109a6c5c21306a1 0x1eca6c6c7c11072 0xf6a17ac2f305ea)) (q (w 0x36461d78d8f834e 0x2e9a6c9c53d0a05 0x29c43c54d95845e 0x366639f85009b2f) (w 0x18c26cdc60d0cad 0x1b243c68afb0e6a 0x26463b989909b3b 0x259a6cfc77308ed))) (q (q (w 0x210a6d0c4c309be 0x1dcc3c6484381a6 0x162c2cf8cb708ee 0x32de3ba8cb69b47) (w 0x2f4a6d1cda31b2d 0x167c6cf4da5838e 0x367e3c9878d0b16 0x177a6d3c1ad07bd)) (q (w 0x31f44604da98b56 0x36b64c088369b57 0x10943214daf880a 0x36ce01a841c9b63) (w 0x32a62b685731951 0x14426dac4230a29 0x4245b98db78e52 0x36ee2088ace9b73)))) (q (q (q (w 0x14026dec76f0f39 0x184c3a04dbf8b0e 0x370e39286429b83 0x27ca6e2c0fd0a45) (w 0x134427f4dc78ede 0x372e05a810e9b93 0x143a6e6c3fd1109 0x8244844dcf8986)) (q (w 0x371a6e9c8d71ba3 0x1f640334dc78eda 0x36cc3184dd58fbe 0x1cfc0ce8a2c9b67) (w 0x28b629185271752 0x10826ebc5a30bc5 0x1cd43194dd98926 0x2b2432d4ddb8f22))) (q (q (w 0xd82564c7590dde 0x9b41c54ddd83e6 0x2d026efc3430ec2 0x1faa6f0c73b0e5e) (w 0x1c7c3c04de38042 0x379e2b587849bcb 0x43a6f4c7f7021d 0x2bac4604deb815e)) (q (w 0x38c07a800e9bdb 0xb2434f82b09bdf 0xa6234fc2d30593 0x4e26f8c0270062) (w 0xd3a1c4c3db0712 0x3a579c35515e6 0xfcc2824df389aa 0xecc1da89f29beb)))))) (q (q (q (q (q (w 0x37e62b584ea9bef 0xd32421c3f91085 0x3241a74dfb98ae 0x1f843e587c1110a) (w 0x37fe06788849bfb 0x1402700c355069a 0x38160638e038ad6 0x27ca703c71f0c45)) (q (w 0x5422d2c5ad0b4a 0x6bc1f04e098342 0x27ca706c3071c17 0x36441d68e0f835e) (w 0xd32708c3d907c2 0x211213cc36f04f2 0x1e0c2428e138ade 0x1dac3c24e158f0a))) (q (q (w 0x184413a4e178ade 0x3ac2834e198c1a 0xccc13c83d89c37 0xec43a889d284f3) (w 0x27ca70fc2511c3b 0x351c1b94e2188f6 0x35a66b481389c47 0x1f02712c57113e5)) (q (w 0x4e2713c0cb01a2 0x10945ed4e298212 0x262a715c7550212 0x144a716c6a903f2) (w 0x351c3f04e2f8e52 0x38ce2ba85e09c63 0x1094289872906e5 0x18d271ac7550212)))) (q (q (q (w 0x38143c24e3783e6 0x9244ca4e05869e 0x21942db4e39849a 0x38f621285149c77) (w 0x242a71fc1a50271 0x1ad41854e418caa 0x1e243b4876b13e6 0x390e3ef881d0f0a)) (q (w 0x39163b486ad0f05 0x15bc2bb8ba50616 0x1fa43ef881d1c86 0xd32721c3ad075e) (w 0xc7c3864e4783ae 0xd6c6f889e29c93 0x68409d4e4b974e 0x393e1fc8aac9c9b))) (q (q (w 0x1e1e27487210f0d 0xcb456387010f99 0x1f36212850e8e03 0x1edc25e85c50109) (w 0x35dc2874e518e22 0x14fc29c80b89ca7 0x24404685e29cab 0x1ec40ce87b29caf)) (q (w 0x1ec272cc6ef0eb2 0x381c3c14e5b8b82 0x2f263398bc89c0f 0x2b1272ec1c312fd) (w 0x33e2562ca2b1cb2 0x8ac3194e5f845e 0x241a730c60d0d9a 0x25b467c4e638396))))) (q (q (q (q (w 0x1d9c52a4e6593ce 0x25b410e8cec94ab 0xe647254ced99f2 0x26d60db89b49c97) (w 0x2c7a733c3b111d5 0x108c6e74e69863e 0x1ba430986529cd7 0x1ba43098b8c9cdb)) (q (w 0x167c36787909cdf 0x57e339815e9ce3 0x1f12739c20f0615 0x8247394e7583fe) (w 0xd3439386269ce7 0x39e639389a89cef 0x1912525c7591495 0x1f2a73dc2db05ae))) (q (q (w 0x6243e54e7d9022 0xb642f285e1012e 0x23f647e85009cff 0x3a060ad818d02ad) (w 0x562741c39712d1 0x178a742c3970232 0x10b46984e878312 0x293e1cb8a4e9a63)) (q (w 0x3a2637c83c70f65 0x3a2e5d988330805 0x1e0a746c56b0f25 0x1ac41a68e8f8e46) (w 0x1d647444e91841e 0x1d8c29889e89d13 0x4545044e93823a 0x35ce3018d729413)))) (q (q (q (w 0x3a5627687250c45 0x3a5e358820f1bf5 0x3a663b486a90f05 0x82419b80c906a1) (w 0x3a765c287809d37 0x229a501c5391405 0x3a8645f8e9f8402 0x284e1a0839b1425)) (q (w 0x34f2513c225144d 0x7c2751c7790eb6 0x1962752c2ef05e6 0x19663af867d085a) (w 0x16ac321871f0f39 0xe02753c4250e9e 0x114c2174381946a 0x28d610f800e88a7))) (q (q (w 0xd145a54ea98462 0xa5405082989697 0x2400682409d57 0x210e33788429d5b) (w 0x1082757c343001d 0x2c1394eb18056 0x55401381589d67 0xd0c13683869d6b)) (q (w 0x184c374865a9d6f 0x16f43bc87b49d73 0x27b629689ec9d77 0x3af6067803f0275) (w 0x3afe075853d0a0d 0x18da760c1ad1669 0x1b2457d878d0e6a 0x3b0e02d829c95f7))))))) (q (q (q (q (q (q (w 0x1e82762c05d0539 0x1d4468387e10b5e 0x1404072800e9d8f 0x3b2e21684629d93) (w 0x12a2766c4950841 0xcfc5144ecf909a 0x3b46118829c9453 0x1b8c3cf4ed380aa)) (q (w 0x1f1276ac74d0766 0x9a41c34ed783f6 0x35de6bb85129db3 0x3b6e26a80bb0a09) (w 0x2b9407a873b0a09 0x8a6114829c9dbb 0x3b7e14a80290535 0x140c2808493083d))) (q (q (w 0x3b8e2c484769dc3 0x3b743078ee58b36 0xd7a76ecae50832 0x3b9e26a896d0e7e) (w 0x26d2774c4dd0e81 0x3bae1f883e9078e 0x14aa776c7670f39 0x6641c14eef9566)) (q (w 0x1c842874ef1870e 0x262a779c5ab14fe 0x111a77ac3f707fa 0x3a6470a4ef7894e) (w 0x19843008b709df3 0x3bee25385e296e3 0x3bf625381af0bc9 0x3bfe26c81210a55)))) (q (q (q (w 0x1412780c473083d 0x198464e4f03883e 0x18541318652993b 0xba430682749e0b) (w 0x37c4019829d0c6a 0x26d2783c00b004e 0xc561f483eb062a 0x1e4a784c73f0a41)) (q (w 0x2ec0074f0b8b3e 0x3c3627f85010066 0x3aae75580610531 0x10fa787c56b1671) (w 0x19dc6cd4f1187e6 0xc546d28be69b37 0x3c4e071800e9b4b 0x3622578c68315e1))) (q (q (w 0x13b26c4c5ab0b4e 0xc9c7614f1587f2 0x9a43b08d9a864f 0x3c5e39786329b37) (w 0x173a6e1cdc30a25 0x189278cc19d0abe 0x311a78dc6010cc2 0x84c3134f1d8aea)) (q (w 0x163423b4f1f87fa 0x38d2791c5811e43 0x1b1c3c64f2584a2 0x3c9e20785028d8f) (w 0x1faa794c0a300bd 0x27c0314f2b802a 0x3cbe74081289e5b 0x3b4798c22d06bd))))) (q (q (q (q (w 0x18043308ca69e67 0x10c01e8e309e6b 0xbbc17b86a49c63 0x31ae1118c6a9e6f) (w 0x2d8a63ac61318e9 0x1b446874b638eee 0x3ce63648c3c9a1f 0x3bfa737c6791cdd)) (q (w 0x1d8c5a54eff8ec6 0x2d4e3658b529697 0xa02663c60d198d 0x18345a642818682) (w 0x2d063b18b40969b 0x3b4a72dc75b1cb5 0x19845be4ed38d06 0x2df63628c6a8cc3))) (q (q (w 0x2b2a635c76b1435 0x1b4c7344acb8eb2 0x2bc65788b0c9cd3 0x3982586c7631961) (w 0xe4c6d24cb18ce6 0x3c3639d8f0c9b4b 0x30526e1c7531b85 0x1d5c6dc4c158eae)) (q (w 0x25763ab895c9b73 0x27b2779c74f1de5 0x15c0a849ed89a2 0x14f46944f3b873e) (w 0x18c279eca9f081e 0x1cec3184f3f9a52 0x216636988589e83 0x35e217ac2f50715)))) (q (q (q (w 0x9441b94d798ea2 0x31da7a1c3330eaa 0x2aa44d74c778cde 0x884119800e9e8b) (w 0x30c661881b29e8f 0x3d262e085350bed 0x9c27a5c3950709 0x1cd430a8a391d12)) (q (w 0x3a263ac86550ca2 0x3d3610381f70f89 0xd541a68dff1df1 0x1abc2b789f29bff) (w 0x1d9c74c8abb0f0a 0x3d462bb87889e9f 0x1c8c1a64f538d5e 0x3d561048dff0412))) (q (q (w 0x44a7abc6631805 0x44a7acc7e50ff2 0x3d6e09c813b015e 0x21727aec0f70a09) (w 0x13645fd4f5f8412 0x2ed27b0c5c117f7 0xfc41f582eb0142 0x3c19f835c976b)) (q (w 0x3d9635f84769ec7 0x1e3c3c68e710b16 0x3da62c5878e9ecf 0x3da27b5c19502cd) (w 0x1b3c35f84770eea 0x15ac62a46cf9b3e 0x270635389c09ed3 0x2ef27b6c6b118a9)))))) (q (q (q (q (q (w 0x36027b7c0c70ad6 0x1f443f4f7183e6 0x6ac02181389ee7 0x1e84172879c9eeb) (w 0x3de637787b69eef 0xd527bdc22506c1 0xfe474a4f7d841e 0x1bac3884e958cd6)) (q (w 0x1ac46084f7f8d7a 0x1c4c247870c9f03 0x3e0e20c886e891f 0xb3a7c2c48b0a0d) (w 0x7cc1b14f8780e6 0x379474e8625018e 0x3e260658c8c9bcb 0x4ea7c5c0d309d5))) (q (q (w 0x1a0c20e4f8d811e 0x1cec26986370c66 0x38c77285049f1f 0x1e6c2874f9189aa) (w 0x26bc32386490e4a 0x19a412884250eae 0x3e560238b949f27 0xd827cbc7170f05)) (q (w 0x3d42814a07940e 0x1b6423b4f998822 0x3e7611089c69f37 0x3e6a7cfc33316e5) (w 0x1d9c53f4f9b8d8a 0x88c36c8b249f43 0x3e8e0578e38964b 0x1e827d2c0cd0f81)))) (q (q (q (w 0x1c641b74bc39786 0x28402f4fa78e4e 0x3ea61fc892a80bf 0xdb61ba871d06d9) (w 0xdd64a6820911c9 0x22927d5c0e906c5 0x1e227d6c8e30cda 0x4041b94faf8aea)) (q (w 0xc143f04fb18676 0x3ed642b82fd1f67 0x392e340822f1c95 0x27ca7dbc6a71575) (w 0x2bc1b94fb9860a 0x3ef610482889f77 0x31da7dfc30113d5 0x3dc6784fc18092))) (q (q (w 0x3f1628586469f87 0xdb27e3c6b11585 0xfe45ef4fc984a2 0x6bc3f44fcb8aea) (w 0x3f3e1c8835c9f9b 0x196a7e8c1f3138d 0x1c5c3c24c7f98fe 0x3f561048dfe9fa7)) (q (w 0xa327ebc8850699 0xc147054fd98082 0x1f2a7edccbb1c17 0x1e4a7eec04d0faa) (w 0x93c1454fdf8b2e 0x3f8e38f86449fc3 0xd527e7c33d1f9d 0x4541c34fe58402))))) (q (q (q (q (w 0xcf41c8835e9fcf 0x3fae07e85149fd3 0x37ca7f6c60503c5 0x21127f7c2250472) (w 0x3a47e74ff19e9a 0x16d671385b49fe7 0x2ac27fac0f11f9d 0x940314ff78b56)) (q (w 0x1fec652402582da 0x26560eb89949ff3 0x26027fdc31b01f5 0x2caa7fec0c9019e) (w 0xfcc71b4fff87f2 0x1c740698b2b06a2 0x3b9449b4e378e36 0x178423e85e2a003))) (q (q (w 0x40162078506a007 0x401e68786cd11a1 0x40262808033150d 0x402e33c84b708bd) (w 0x24f2806c413001d 0x403e491892f1086 0x4046104871d1651 0x253a809c71d06a1)) (q (w 0x14bc4ad5015a022 0x14040638350a02f 0x15843a050198e3a 0x28c054829a8ac3) (w 0x407638d8f8aa037 0x18347548af11d55 0x14045288d669d53 0xcc2804d6789fe)))) (q (q (q (w 0x19dc754501f89fe 0x40860698b3e9d53 0x1492811c3f30a0d 0x15740b350259566) (w 0x3b2a813c16d02ee 0x2a7a02ac055081a 0x405a206c60d0d9a 0x40a62c88ecb89a2)) (q (w 0x16e2815c6a70c65 0x16e2816c5e50a96 0x2e1c451502f90da 0x1dc44f8503195be) (w 0x40d63a988f2a067 0x40de47c8757127d 0x381281ac7552069 0x4e2702c7170e3a))) (q (q (w 0x40d481b5039835a 0x40de3bb8476a06b 0x24dc46387711419 0x40ee3778652941b) (w 0x9c25a7c201169d 0x5942b4503d83ca 0x91c1d58380a07f 0x40ae0f9902aa083)) (q (w 0xf6a821c2d91bf9 0x15ac0b750458756 0x41260c28138a08f 0x2312644c58b1911) (w 0x24ca825c92b144a 0x25127aac8af1eaa 0x413638d89311ffe 0x22ec4a888431271)))))))) (q (q (q (q (q (q (q (w 0x1d1480e89389087 0x413e0698bd0a03b 0x1482421c8431259 0x3c747aa50518862) (w 0x414e37980849eab 0x2fa43da87b30b96 0x25441049018a0ab 0x2744586855712b6)) (q (w 0x10b45a4874309a2 0x1d143a489431666 0x2c346128938961b 0x1d0c2168a2d01fa) (w 0x1d244a18b331692 0x1d1448f894b035a 0x19343278712961b 0xf841c484a105f2))) (q (q (w 0x3f45168423088a 0x24b433880490272 0x2ccc5a48743161a 0x252c0d687491286) (w 0x34f21c4c745123e 0x2d4c2098477150e 0x19367378f390c1a 0x2542327c71d17fd)) (q (w 0x255c597864f0c9a 0x14bc49c80d31e3a 0x250c5998b490e86 0x37f2326c7450e92) (w 0xbfc586c1f7030a 0xf841a68d4b07b6 0x24b402481391d7a 0x252c0d683890c9a)))) (q (q (q (w 0xe263a2891f0e3a 0x24e2326c40908ed 0x18345ba494b98ba 0x2cbc54387412026) (w 0x163c4f6901f018e 0x13445998b490e86 0x1d143a489430a5a 0x27b4702895693db)) (q (w 0x1d244a184d10a5a 0x22ec4a587450712 0xd241d487450e3a 0x103c79c43898256) (w 0x2dd62178bc893db 0xe225ffc6bf191d 0x261c54f4c25a066 0x34f638b86750c1a))) (q (q (w 0x34f41f08301200d 0x186433a860d153e 0x405c7b785029d7b 0x254c49f84d10a5e) (w 0x1d243a3840f1d7a 0x8dc80386369d7b 0x2da400788d10832 0x186447d8343068a)) (q (w 0x106407a85049edf 0x23bc1a18345001e 0x6144df8442a027 0x14141ed813907e6) (w 0xd3c18382ff018e 0x1c74338804907c2 0x11da80bc7490e8e 0x41662829057882a))))) (q (q (q (q (w 0x3a8c3bb8bd1018e 0x1d0c80b90130e82 0x404e26881ad0e96 0x3dbc3a087772001) (w 0x1344809856b1fa6 0x137c3a1860d16ea 0x2dd60d68ebd0e96 0x3f4c268856b202d)) (q (w 0x2dd44a98929127e 0x1d243a381ad1d7a 0x117c7cc8f2896eb 0x19d4297842d08c6) (w 0x2d3275ec4d1081e 0xd347cb81f30d4e 0xe245ba88fe9e53 0x23f25bacc25120e))) (q (q (w 0x39bc268852f2002 0x137c4a789410412 0x3f5449e48fd8e92 0x13442978e049edf) (w 0x1c5c47e8f6f1fa7 0x37fc4a648fd8e92 0x23f41a4895306ea 0x253a1bac7170e8e)) (q (w 0x249a47ec71d1352 0x2c3409c4f6f9faa 0xc1c17f83db069a 0x33c7b7804907c2) (w 0x6b41ba88fd17a2 0x25121bac7170e3a 0x309438e83751352 0x3ca21bac8ff16ea)))) (q (q (q (w 0x1d1c45b88fd8e3a 0x37fc73a8ef8961b 0xd3c06780c916eb 0x22e44598b0d116a) (w 0x1c5c38e8c2506ea 0x24bc2168bc886eb 0x31745b48a0c961b 0x28363be81ad0e3a)) (q (w 0x240c069864f1211 0x40444a64c2586ea 0x30926ffc747126a 0x28361ba8389141a) (w 0xbe43668d4d0889 0x1245b483e1118e 0x2c3421189210ce2 0x24d45e486ef0ce6))) (q (q (w 0xdd41c4871d18ba 0x30960d687490e8e 0x3d544a79011126d 0x22a41ba8a0d184a) (w 0x15ac66c88c2941b 0x1c741a88f8b0402 0x2462461c0d30e36 0x34c3b888c30c9e)) (q (w 0x230c5c4891c9187 0x283448988ab01a6 0x241c1ba83890e36 0x1bbc33c870a86eb) (w 0x108c25084449187 0x1bbc3398bc90e16 0x28ac014805e941b 0x40a4219405f95ce)))))) (q (q (q (q (q (w 0x19fc233845f00be 0x14e402fc40f096e 0x2c3449a4c25925e 0x17e612853300be) (w 0x2c362178bc9127d 0x35363b8858f0f1d 0x3534794c6ef1269 0x17043b88f558f62)) (q (w 0x1edc1be86529edf 0x183433986ef1432 0x23ec4a984d10a5a 0x2c342e08f6f126e) (w 0x2bbc2f9405f80be 0x12dc50183cb1456 0x24fc29c858f1496 0x1d243a3892f1836))) (q (q (w 0x280e2e08f5486fb 0x1d1c3a1877106fa 0x250429c8d3086fb 0x1d0c1be893712a6) (w 0x23221bec7490e8e 0x1244c486d1169e 0x1d24491900f0ce2 0x1d1c3a187711406)) (q (w 0x1ddc80090189407 0x14b437782091cb6 0x254c4a0894f09a2 0x17c1be8a03126e) (w 0xdd41c4812b0e86 0x17e3a587490e8e 0x30941bec9a91279 0x17ca501c7490e3a)))) (q (q (q (w 0x280c2e085331bce 0xdf2501c717096e 0x1d243a3871d161a 0x13442968e04984b) (w 0x231c25a84769a63 0x2d3c3bb877917d2 0x19c40248e5b0f6e 0x24d447889210dde)) (q (w 0x17043a587471a62 0x3d564d48932969f 0x17c5018b4f1849 0x17e1ba83890256) (w 0x1ec446185bd191d 0x19e437784b715ba 0x1d0c4a0893f0ee2 0x1e32501c7490e8e))) (q (q (w 0x17a56ec7710d92 0x110a02fc71d18ba 0x2c5c06385912046 0x17ca5a7c0490ce2) (w 0x2442612c4b30b1a 0x108c21680fd169e 0x134429689d11432 0x17043a3891b0e86)) (q (w 0x2f2a5a7c749122a 0x1d1c48d87430ee2 0x2f2e3a489150b82 0x17cc3da84b917d1) (w 0x10b429985210e6e 0x23b43a3891b0e86 0x1d2448a85c10e96 0x244c5e5891d02d2))))) (q (q (q (q (w 0x39346924f6f969e 0x3dbc48880490dde 0x34c5e5891d02d2 0x24544768b4f1226) (w 0xdd41c4805f1236 0x17e3a587490e8e 0x11da5a7c4d11c09 0x1ddc3bc8be9184a)) (q (w 0x14b43778e5b0f6e 0x1d2c4538747116e 0x1d2402f88b10b82 0x396a1bac3750712) (w 0x317445743898dde 0x17e38e805f06ea 0x10b437786791d11 0x105436c863886eb))) (q (q (w 0x2f2e30887408db3 0x243a612d01f001d 0x1bd451c4d258e8a 0x3a263778a389c9b) (w 0x3af63a48ebd1209 0x17a7b7ce891835 0x3a2402f437586ea 0x242c692874b11d6)) (q (w 0x1b2c23b4fd58e8e 0x2832807c65d0c62 0x403c480899d0092 0x1ddc3bc90570e6a) (w 0x34947ea812b1d7a 0x2412506c7471216 0xdd61ba8ebd8e92 0x403e338866d124d)))) (q (q (q (w 0xfcc282859b12e9 0x8243278627018e 0x2424809c7370e32 0x34947ea8375201e) (w 0x19b48094375941a 0x1d1c5068375129a 0xdd64818d251faa 0x137c3c7856b2039)) (q (w 0x255c1ba8745165e 0x3a2447d4a0d8e8a 0x1d1c56e89529fab 0x1b0c2c58c8e95bb) (w 0x2b747ea89ef0f1e 0x27be506874b00be 0x1d1c4a986731c6d 0xdd44f787350ee2))) (q (q (w 0x137c6ff49ef941a 0x1d2c74488ea95bb 0xdd450689ef15ba 0x1dc480a4add80be) (w 0xdd450689ef15ba 0x34c38d8b8893df 0xdd61ba89ef120e 0x14b43a090091b91)) (q (w 0x11da506c58f09a2 0xf1451c8ebb0dea 0x1d1c3a18c1b127e 0xfcc8054a398e92) (w 0x34c59e842d0a66 0x24fa421c9391086 0x14b45af4add9ede 0x2e26137808496bf))))))) (q (q (q (q (q (q (w 0x323e2c685390959 0x2ff46b288871e41 0xf1c09289b10182 0x286454483c50792) (w 0x15a2092c52d0b82 0x2e2432d4d6589ae 0x17143d384b3085e 0x1cd42fb85fd095a)) (q (w 0x1d1c5448adc9713 0x13440924add8e92 0x2b74692412591e2 0x21256ec05f06ea) (w 0x306c2e089b11342 0x37fe1e283c9078e 0x17c1ba8d2515ba 0x38de2c6892e95bb))) (q (q (w 0x49251cc7491472 0x5a451c8a89078a 0xf54095874315ba 0x17c1ba8d2513de) (w 0x14e458641258e96 0x150a51cd05709fe 0x28e40e58b8916a6 0x17c1ba812b0e86)) (q (w 0x24fc60d87370e6a 0x1de43bb84770e8e 0x28e63a48d25024a 0x11dc51c81691c6d) (w 0x27bc1ba805f07aa 0x4943bc87770e92 0x1bbc4854a399a4a 0x17043db874715bb)))) (q (q (q (w 0x28e61ba8d251472 0x12cc47881690bf1 0x11dc04289b116be 0xf141e483c71836) (w 0x1ddc3bc8a390f56 0xf54692874b024a 0x4964f7837500be 0x1c640638cab0a0d)) (q (w 0x19b4104871d06a2 0x1d143a489430a5a 0x2ccc42183748967 0x4944a8866d0412) (w 0x210e3a287491286 0x254442185910965 0x12ce09283750e8a 0x3942421c7771c99))) (q (q (w 0x2b24441870104de 0x3dbc39b86ef1596 0x31c0e58c8f085e 0x24f442184770c9e) (w 0x1d0c75d8c1b127e 0x2ff2327c7490e8e 0x72e327852d0396 0x1d2449e9011125d)) (q (w 0x1c042e08f788e03 0x17c25981250396 0x37fc3a3890b06ea 0x72e02f83750966) (w 0x193e3a4864f125d 0x1edc3bb8f211e51 0x3aec32785c11512 0xf540b487470e86))))) (q (q (q (q (w 0x1ddc37a87b08c9f 0x23c42e085811e42 0x193c1e28c1b11f2 0x72c3a3874b02d2) (w 0xdd44f781250966 0x22a402f83d50e86 0x496822838a80bf 0x18d20e5c4d90e81)) (q (w 0x16748004375a0ae 0x120421f44b389be 0x1cd43c7890c8c9f 0x1bbc73686530966) (w 0x23ac48582690cf6 0x12ce3a587470e86 0xf2c2178ad31589 0x1dc452586551cb2))) (q (q (w 0x1d2460d894104d2 0x3492380c67b0dde 0x1d02259c05f0966 0x19dc3068ae5150e) (w 0x140422585049087 0x10bc39d8ee50897 0x31c73686550ca6 0x9a45e8867b0dde)) (q (w 0x349402f87431836 0x3c02a84769363 0x195c63a85c70c2a 0x136c216867d0a42) (w 0x15613484d10a5e 0x6b4702851d0249 0x110a4f7c4d10e86 0x7cc31082970072)))) (q (q (q (w 0x232c18f834d0f06 0x24944a2866b1d2e 0x1cf4306842313de 0x9a402a86530caa) (w 0x12cc38b871d0e86 0x1bbc02f867b1362 0xaac5b140559a4a 0x1de481f49ef8d7a)) (q (w 0x3e4428090570a32 0x98c00789ef1dca 0x398476e8bd90ca6 0x19ec268860d1792) (w 0x3245ba88f70dde 0x23d45e880c7019e 0x1c5c3a189b100aa 0x12cc3a58d2500be))) (q (q (w 0x1d1c7e9893e80ab 0x1ddc44345198e92 0x1e142b5850520ae 0x1d0c1a28eff0b8e) (w 0x415a4d8c4d10e2e 0x18d43a08ea30d46 0xd0c308821f03e2 0x3b744d8800f04c2)) (q (w 0x3245ba894d0d02 0x10c45e880c7019e 0x251c49f84d10a32 0x1c5c3a1805511f2) (w 0x1d243a38d2500be 0x40ea02ac4b30e96 0x23fa259c6770c1a 0x3b7c543405580aa)))))) (q (q (q (q (q (w 0x1ce4744451984d2 0xf141c983830d47 0x17c3a189b184d2 0xd34815878293df) (w 0x23aa51cc7170e3a 0x1d2c02a8d2513de 0x1d1c3a4893e93df 0xf141c98314958b)) (q (w 0x27bc3a3874b11f2 0x156692805f00aa 0x23c218aca4b1a49 0x27be3a58055209e) (w 0xeac02a89a51225 0x2b2638e8c5d062a 0x3245ba84b31265 0x413c49b8bd1019e))) (q (q (w 0x1c5c3a182691592 0x27bc02a8d2500be 0x27bc827893493df 0x41324f7c74700aa) (w 0x196432989250c1a 0x23d4134867b0dde 0x1d0c4f789471276 0x1d1c02a8d2500be)) (q (w 0x23aa02ac74b0e92 0x17c69280551362 0x1d1c485874b0e86 0x3c26d8d6680ab) (w 0x283480f88430c2a 0x1d0c2c7852d09a2 0x1d244a1805500be 0x1d1438e894b0e8a)))) (q (q (q (w 0x17a26dc745165e 0x1dc46b8877d0e02 0x136e02a874309b6 0x14b43a48b4f1285) (w 0x1d143a4894300aa 0x1d1438e89571296 0x2a9c04244db89b6 0x210e25b8e591306)) (q (w 0x210a4a3cc591cb5 0x19f43a186530e6a 0x1bbc32a48438dde 0x210e421842f0cf6) (w 0x35643098f231e19 0x1d0c33d852d0ca6 0x1bbc02a805f04d2 0x170429684d11432))) (q (q (w 0x17c13480551086 0x2af4329484389b6 0x3174497494b8cb6 0x251a4d8c7490e3a) (w 0x1544d889478cf6 0x9a4377874300be 0x136e26d884300be 0x251a421cd311835)) (q (w 0x210c47d49478dde 0x2d2402a874b1a9a 0x3174478484389b6 0x1c7426d88430e96) (w 0x210e62e893489b7 0x2b4c2f9858117e5 0x10c40918685096e 0x14b426889d10a4a))))) (q (q (q (q (w 0x2b142e0805f0e86 0x1d2c47c80551666 0x1d1c42184db0e8e 0x189a02ac71d09b6) (w 0x82402fc3f90cde 0x1c6449b894f1256 0x17e38c805e89b7 0xa12421c68b1af9)) (q (w 0xa4a4d8c3d9173e 0x3ad40ab80a50062 0x19dc57849ef80a2 0x37c40528150941b) (w 0x9a41c083870a32 0x2592553c051072e 0x136c45c471b8e36 0x25960e0815a89b7))) (q (q (w 0x259255ec0590109 0x1c64313496580b2 0x7c0668d54958b 0x2b2638e834f069a) (w 0x2972443c88720ad 0x15d438d4a5d84c2 0x2b2e13686568e37 0x3ce421784491185)) (q (w 0x1c32224cbc90d92 0x7044dd48c38152 0x167470d49bb864a 0x25a6569896895e3) (w 0x228a599c7170585 0x7040424b499912 0x46c02b8084969f 0x2a0a08dc15502b6)))) (q (q (q (w 0x8ac52b4b5f8a62 0x12fc2cd8f8494af 0x12fa4cfc0eb133e 0x1c2c3868a510152) (w 0x18343398f39171a 0x1de42e387b08153 0x2dd633d8e4896c7 0x17a5c4c4a1088d)) (q (w 0x6ec042405f8412 0x8dc31b4b9f839a 0x124c2d04bd18832 0x2f6619687148927) (w 0x2ff67a683f51089 0x415a617c777185d 0x25c6281850112e2 0x2b3a62cc9bf0889))) (q (q (w 0x9a41c04acf8832 0x3abc1c34c89872e 0x2a1c0e54c8f9696 0x2cbc5a68035001e) (w 0x72e30686c91e72 0x2a9e33d8aa7191d 0x9b43a085170cad 0x183433981cb0686)) (q (w 0x15444841cb965e 0x27b469e8940991f 0x1d243a3892f161a 0x377c5004cab9a4a) (w 0x1d043bb87ab12e2 0x183408e8525150e 0x2a24b8c4d1159e 0x23ea054c6ef0d92)))))))))) (q (q (q (q (w 0x25c42688a831c0a 0x323c3a587431a4a 0x2a63b880a892e3 0x24da500c6731471) (w 0x25c44814d3191fa 0x401c5a649719956 0x26f469ec1f31957 0x2a46924d4d869a)) (q (w 0x26f45998d3c8153 0x34f630c871d069a 0x2a469e8a011291 0x2a64b88ebd0c1a) (w 0x1c744b8cdd10699 0x34f638e8f549403 0x28026aac9a911ed 0x112469240a98152))) (q (q (w 0x19b410486248893 0x26243538449127a 0x34943b887490e32 0x280c49147198152) (w 0x19b41048ac507f2 0x1c644978449127a 0x2a43be8d250e92 0x27344c68f488893)) (q (w 0x17043d886f50df2 0x34943a187710892 0xd32224c0a9191e 0x36c54047198e3a) (w 0x104c227800f022a 0x31d43628d590c72 0x29b24c4c6750dea 0x2c3460d898913aa)))) (q (q (q (w 0x1c640f982011192 0xdf43a48d250e8e 0xe221bec7490e3a 0x170408e8a190e6e) (w 0x11da4c4cd2506fa 0x148463a8f410816 0x1704216867515b2 0x263456c8f9a931b)) (q (w 0x25d41c4498d885a 0x1344567800f164a 0x18343a18d251ec2 0x9dc3a587191d42) (w 0x139c2158442939b 0x26043c28039107e 0x71406380cd02b6 0x19c44e688f1069e))) (q (q (w 0x81c0fb898d11de 0xe8447d87191d42 0xd2438b871d1312 0xdf413b87490e8e) (w 0x349464784490152 0x35521bec7430e96 0x1d2c38e837d1312 0x3532054c0a9191e)) (w 0x280430c877d0e3a 0x24c402f892486fb 0x226c4a285310a6e 0x5f80aa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(18,60452489807400837852561545),(42,7986389017),(47,564568365766887091924998987817),(62,222654191878160),(77,574464631271698236443916009613),(82,12819243169),(84,8523368645134427529257),(92,8117522247922920652841),(95,117659959255191),(125,53199119357137852752724021),(127,4501537039771236974642),(141,534855083523274103454310801556),(146,74355690216362675144237088),(163,70124191552762045392953493),(175,127008962420909),(180,995364242830393397),(216,2361390425161636970512),(229,626472017339735924473123496062),(246,9224480046622017118371),(276,70124486732196270763475077),(286,1026919682631073957),(289,4706083584322330994628697533776004),(290,46732801245209),(316,4353724369459785146409),(320,12148048019),(342,131403183644834),(353,68727664812117),(354,481942341511651369),(356,71635348849802178288959628),(378,631424986975923723333533032598),(393,140203706269759),(394,139103724617847),(400,1062955626542694545),(403,70125113998062017867710609),(438,34088551759894),(442,70730720768154582065520804),(446,1139537707304132649),(448,855785096552431766),(452,1148555359436939479),(477,2361466997901248151568),(487,864796144030826651),(518,8560329707623531749549),(549,8117526774615044055188),(553,119311374540937),(567,222658218901580),(582,130856716443824),(583,130857454641328),(585,9298167940976811344069),(589,2498849),(591,8707854109071898083501),(598,8302025743848334500000),(601,9408947490109166788774),(602,130855642439825),(615,14942268070955837972498),(621,623990696393869991957740052533),(626,3837377677628765667349),(632,8560320693827207323812),(635,950371684984594581),(652,70126220762173494709846185),(657,999917878962077846),(660,8302007728899599098009),(684,9076793500193768792262),(688,9076816020391130185906),(722,32040113316027771239383056),(730,65300840549438047730694628326156476432),(755,106114751733918),(758,8560262142083443769413),(773,14499618279578013556770),(781,153384153923588),(806,1053962173867958469),(807,3837341646082565283910),(810,1071984270166769830),(812,8781690628810659405990),(816,486445391383535689),(847,6494037635399687618700),(849,1148544911525994675),(867,139105000054957),(871,253),(876,8560320691627646886052),(891,46732935602201),(896,9408879926764880494711),(909,4612222002314892451913),(963,563009333223923780),(965,139105000005852),(977,69826371108926),(978,46733808001044),(987,140203706269886),(988,30240126902313),(990,30224768984008544149979140),(991,213862125879372),(992,216056316706820),(993,4353823444802960932889),(994,218255339962372),(995,220454363217924),(996,220459195646028),(997,217706389553168),(998,4353895523839958990921),(999,153388986351692),(1002,3252489),(1003,3350793),(1005,3219725),(1007,213858098855952),(1008,215507366297616),(1009,14757800630218742456338),(1010,220455168622608),(1011,14647120165776485146642),(1012,224853215133712),(1013,3099206139966084235268),(1014,3219733),(1015,3252501),(1017,3350805),(1019,3252503),(1021,3350807),(1023,130307497607372),(1025,8302034753246343725209),(1027,3219749),(1028,3285285),(1030,3350821),(1032,3252519),(1034,3350823),(1035,3219755),(1037,3350827),(1041,4095654622005155168302),(1043,3350833),(1047,3350847),(1048,423386199433338905),(1050,3252549),(1053,3252551),(1054,3285319),(1056,4021867644610805334060),(1057,4095668132804037279793),(1058,217710416576588),(1059,3911142140323983687756),(1060,3219805),(1061,129208187396260),(1066,3219821),(1067,216061149134924),(1068,15906586797),(1070,20771398479256599329133785817098108932),(1077,531458844581601302),(1079,990909029164671124),(1081,1130522268021661844),(1086,1416263397510015110796392331549878651709440004),(1089,1067470223769706644),(1090,218256615301124),(1091,619044377030187124733630783666),(1121,1071986469257224337),(1129,292185285143130409415026720791),(1150,1040457416393547829),(1187,77078097838972098397413542),(1189,74357719596934553090203814),(1196,99517749076121),(1197,8449599696438547857609),(1198,423386197889835030),(1199,436896996973273119),(1200,16980459741),(1201,4058752127206357917737),(1202,7969898764532966391953),(1203,1026937276695543890),(1204,8523224525001905651848),(1205,815244452360896658),(1206,99517145063570),(1207,900820541996081253),(1208,125347882745897),(1209,15100919969),(1210,17114816716),(1211,828761849185280169),(1212,1044961020786016300),(1213,1807988108998335512592),(1214,1807988108998335537182),(1215,869291496448458905),(1216,224852409729028),(1217,1071984269763879057),(1218,11878801470),(1219,15905824890),(1221,3911115109376611991556),(1223,4381456084685895986383111464607794),(1224,139105067049173),(1225,3691421716),(1226,13904085938255664949362692),(1227,1026915284316102803),(1228,3984965149814423920681),(1229,486445391383207977),(1230,15906676954),(1231,39216769670260716207655868077698220185),(1232,1013431976714305681),(1233,101167217918105),(1234,53330676531225),(1235,8707917141872414662796),(1236,55528894382121),(1237,1031423831544447122),(1238,46733807747091),(1239,463904850171019305),(1240,4989925902355422662305114845642760),(1241,106115624181920),(1242,12953436321),(1243,126456052408487),(1244,55528894382125),(1245,110512529678481),(1246,29140413947945),(1247,3763523139640452431888),(1248,130306959974522),(1249,14832083052),(1250,4058752127205888016406),(1251,117110136520868),(1252,72241767348670681707782182),(1253,126457260343401),(1255,990910679572750483),(1256,9076798002144061595846),(1257,531458844581601318),(1258,15705317597),(1259,35667370430758769427669033),(1260,75566055071195379099230367),(1261,9076798002144061595798),(1262,100617327755396),(1263,572010485164728352),(1264,99517815996548),(1265,12148170884),(1266,9076870067985375895718),(1267,117110337872019),(1268,9076770979996407218326),(1269,69823350890544),(1270,1139537714687418569),(1271,534847829968333896031388483717),(1272,16980590805),(1273,3911115109377417396240),(1274,1071984268623225001),(1275,8449514108801221181593),(1276,833265447134036008),(1277,1049449226176331828),(1278,8412440461270913384512),(1279,7859114700806403817619),(1282,833258850064269364),(1283,9335115471767519658132),(1284,64382716314359581811826824),(1285,69218419556783805007446152),(1286,69823915709445276012167301),(1287,97318120980524),(1288,7121258459103539544200),(1289,106115020038291),(1290,101167217713299),(1291,7859128224799693914259),(1293,68727664762965),(1294,47834460618772),(1295,69219378967641615043338372),(1296,574473094970082794893887996036),(1297,990912329042010260),(1298,16980590765),(1299,125906430894243),(1300,101167217844387),(1301,1148544912532775088),(1302,5152341173534668555019712390946966),(1303,74355727132375418508853392),(1304,4612122914324044087316),(1305,7010591510957722460310),(1306,1031417234474549380),(1307,30240126828564),(1308,8560320698769103314997),(1309,56631627382820),(1310,9076626847213192241302),(1311,8560320698775009566884),(1312,8560158544446727987336),(1313,12214247460),(1314,69827377799213),(1315,8523368657784919367830),(1316,2679063),(1317,140204712976574),(1318,140204713017564),(1319,70126220757662197494259848),(1320,139104999809221),(1321,8560118012050081652872),(1322,4686036009554215968823),(1323,9335097462319832473769),(1324,99517413482644),(1325,1062977070912282820),(1326,70126146975197199200444552),(1327,68010010358599278637949081),(1328,1031425481348817032),(1329,824251651749822608),(1330,74355727132375419045830806),(1331,8560118009301034098824),(1332,140200686117008),(1333,1013430875927609497),(1335,139103322054809),(1336,2072827),(1337,16980598988),(1338,101167217918121),(1339,12349513875),(1340,1022438076189417620),(1341,90066744655911273919430668),(1342,68726255484973),(1343,572024229395619902),(1345,1139529467410686105),(1346,563003285440069652),(1347,12282388612),(1348,1148555359034204350),(1349,29139474128901),(1350,71032730632416633300484259),(1351,869299194036560032),(1352,7416419876731041923208),(1353,8191327264458147430550),(1354,1062977070777532579),(1355,106115020243113),(1356,1044961020786090148),(1357,1044961020786090153),(1358,8560320691627378450601),(1359,8707908163813708046537),(1360,70124745022643749386526856),(1361,65289927187904618030112916),(1362,8389361715),(1363,4990044755783012800335122149875862),(1364,69825297104947),(1365,46733808017428),(1366,46733808017433),(1367,468414498119122961),(1368,531476438915391510),(1369,139653010940059),(1370,499958389490360388),(1371,35738288791561),(1372,2072796),(1373,8523849836),(1374,905319193217540233),(1375,574474001664461016664517189785),(1376,255041944517008945423063318532),(1377,59380540940324),(1379,12953460894),(1380,1769980080203145257),(1381,74357498236005667501957283),(1382,8560248627436069265541),(1383,8449581680390569140357),(1384,129208187396292),(1385,11879653534),(1386,824254399589310608),(1387,9076798003793396162758),(1388,9076811514592278274246),(1389,1108014716520554694),(1390,17114718310),(1391,1026913077574344741),(1392,74357129233564152391524505),(1393,414377898519330841),(1394,8560320698775009304709),(1395,1040457422299799716),(1396,1139531116543770772),(1397,125905692565650),(1398,97318457319582),(1399,122607426191521),(1400,1139529467276329113),(1401,218256615219220),(1402,4648863263041232551952),(1403,7121298991500185829529),(1404,129207985578148),(1405,16980418724),(1406,3800358072196287201288),(1407,3800484172986323378212),(1408,8389492835),(1409,563009334029361188),(1410,1148524020201029806),(1411,74356870835014338048475289),(1412,869295345208918142),(1413,4706086072897311371056559204647076),(1415,9076838540034976899143),(1416,554002134774620196),(1417,4612172464368527310884),(1418,8560320698774203957381),(1419,328785314464317460),(1420,14631002263),(1421,15704875175),(1422,9261256435132012273865),(1423,1062962223813861540),(1424,6161744002556537618502),(1425,3837138964855463813125),(1426,8449626716386507464867),(1427,1062963874759049385),(1428,382835108740366361),(1429,382851052867067929),(1430,8707903660214080315556),(1431,16980598910),(1432,9261328500421825994916),(1433,68727463485525),(1434,328785314934104084),(1435,9076626847213796245567),(1436,454914145604149268),(1437,454911396825079828),(1438,3837377677627759034388),(1439,436884899660742676),(1440,7969961829224420925593),(1441,9261238420732495978649),(1442,486445941273698372),(1443,50583374045252),(1444,76473302842723912737194024),(1445,968375087236694163),(1446,129757876101284),(1447,95668317438105),(1448,1031423832416952468),(1449,125909249663177),(1450,50583374045204),(1451,2072810),(1452,74357461157846844609806505),(1453,100617462104233),(1454,122610177499282),(1455,139102651064473),(1456,9261256434031359631513),(1457,1148553160883396823),(1458,117110337872050),(1459,959367887847833753),(1460,35737148137504),(1461,8117526774614707314738),(1462,4353927054535982620742),(1463,106114751766686),(1464,4353895527688249614374),(1465,391847256133091353),(1466,1071986469189820585),(1467,50583239565332),(1468,414377898519330836),(1469,65289410679062857581273236),(1470,1058471818326024355),(1471,454893802491289620),(1472,16624427273292065200537604),(1473,3691421732),(1474,67626139820052),(1475,1026915276597567525),(1476,941309501624582152),(1477,3800475185030400983044),(1478,8781695141208057897161),(1479,382835107532316680),(1480,9076870067984168173734),(1481,74357129229057803381031049),(1482,3837359656632313847816),(1483,990910129817329812),(1484,1139529467276443796),(1485,1112510068736827588),(1486,531454996156563478),(1487,106114550341785),(1488,15905824860),(1489,1067482319874031792),(1490,224307486343244),(1491,869294245227561108),(1492,628947897159993720095179522198),(1493,3984965149814021595204),(1494,108308070047826),(1495,70125113957525223174881433),(1496,4353710854812276760623),(1497,213857293451268),(1498,869295893890916489),(1499,990887036046180497),(1500,572025880072405054),(1501,531478088451285062),(1502,68725651185684),(1503,70125113957525223174881425),(1504,8707908163813707686021),(1505,4990007617582793217391287194861591),(1506,12214247475),(1507,869299193969451168),(1508,140203236565190),(1509,9224480048271284650147),(1510,9076798002144061571095),(1511,8523849820),(1512,8707894651364685750405),(1513,869295894494970001),(1514,563000534513328169),(1515,68725651185700),(1516,1062977069368483985),(1517,531472590490353686),(1518,67626139820100),(1519,68725651447876),(1520,125352714928173),(1521,92362533912621),(1522,140203773345996),(1523,106115691372688),(1524,140200551833744),(1525,860244157367992361),(1526,8560284664479895593158),(1527,1076465322825826422),(1528,131407546130650),(1529,1044956624216260784),(1530,74355948493304303560368272),(1531,14832099453),(1532,1076460377775333538),(1533,9076798002144061104275),(1534,2150158272886515635611036134187026),(1535,16980484314),(1536,334877398370301189759007086386948976476322),(1537,4612154448320548675625),(1538,55529028624425),(1539,1148547111555825837),(1540,106115624206369),(1541,106114684551231),(1542,58336574466148013037240414),(1543,8560081976655522889765),(1544,563017030879158357),(1545,117656267792479),(1546,391847256132993049),(1547,106115221528736),(1548,139653010866271),(1549,14362787959),(1550,463904850171043881),(1551,3984965149813551734820),(1552,4648867771588662247440),(1553,7969714099905612644361),(1554,8117540287063797285010),(1555,7969822190145161560087),(1556,83568588398613),(1557,58337386221993389181894808),(1558,8523395679932774949014),(1559,1148553160682168510),(1560,3541982045879048273936),(1561,9076838540037124382759),(1562,29620711947609596695445539),(1563,1148547662922703024),(1564,1491063),(1565,292183169190877664491053064261),(1566,129757876101316),(1567,31435797966661147397750805),(1568,15436677225),(1569,3911092595229584539652),(1570,10256772556582583205911),(1571,563000536660877337),(1572,8191327264457341984921),(1573,869299193969377433),(1574,869299193969508505),(1575,11879686302),(1576,1115653860228999157785186401443844),(1577,74356870862036485904154771),(1578,69827377856604),(1579,486445941139071012),(1580,2109623164542644871220977918410760),(1581,8449410519962276364451),(1582,46732801359897),(1583,4353927054535982620710),(1584,192967377928208),(1585,314474553264213541229131448366),(1586,3984951630217771032612),(1587,69827377766485),(1588,255037713018363356992864854041),(1589,8389353557),(1590,1062977070509195409),(1591,3837386668332527419400),(1592,1013430876934242449),(1593,1130524467246309524),(1594,1148547113166889158),(1595,3726571092053426774024),(1596,3837170490052855488520),(1597,14757827656764711682078),(1598,16980345005),(1599,609138438938069845619039060134),(1600,8117549276667510505612),(1601,74357571982444069276713110),(1602,4095654622002202001424),(1603,572024230268117079),(1604,8523251546599669833878),(1605,139104127500461),(1606,50583239294995),(1607,10201522229),(1608,3837107435809445978117),(1609,436862909092601864),(1610,436871705521192977),(1611,38387305919409498479771664),(1612,3837377677628094578708),(1613,3726625148992582090772),(1614,4353895527687310065702),(1615,463926291654434857),(1616,3763460089245669244944),(1617,38387305919409498815537198),(1618,1837526928593756245),(1619,3837377684775725768740),(1620,32040113307019470929412117),(1621,8523427176536756486188),(1622,101167352160420),(1623,8560320698774204096645),(1624,127008962355369),(1625,3837377677628564643848),(1626,586837986629301299864293244969),(1627,139105067180261),(1628,3911115112128210075664),(1629,1783495275789672464),(1630,688333048816540436867087261714),(1631,9076653868811559428119),(1632,869295895434600608),(1633,139103993372892),(1634,40878588658345829868817308748528033828),(1635,1062976521022054601),(1636,114905475432480),(1637,106115221610656),(1638,828761848849531013),(1639,572024230804463647),(1640,2028451431934207563698445750501380),(1641,25993897523213369436422148),(1642,688333048816540419273290604562),(1643,307041169819187842249420062740),(1644,1139548160047939757),(1645,4501537032623337676850),(1646,162180246945796),(1647,46734747738132),(1648,3837233542096906035205),(1649,490942942623146004),(1650,802215371812533100444062482436),(1651,184665178586120197),(1652,46734680629268),(1653,7084364968207005712532),(1654,12349513897),(1655,572024229194113079),(1656,106115154485396),(1657,4353900032386247475235),(1658,3837251552646923583513),(1659,8264956587270854148140),(1660,12349513892),(1661,12148031637),(1662,468400752277372933),(1663,743151116342337574),(1664,572025878461554743),(1665,283744370790965268),(1666,3911115109377887330308),(1667,1765480877145907216),(1668,100067638698036),(1669,53330676416537),(1670,1139531664889217068),(1671,139104126533676),(1672,1013431976714641568),(1673,51682885672982),(1674,1139541009933041716),(1675,1013431976714674336),(1676,3837125451857222836232),(1677,1062975421308764229),(1678,5963285945831363328468749115473928),(1679,468400752277348360),(1680,35738288906265),(1681,3837377657284981891077),(1682,2080887),(1683,3837386668332997222408),(1684,1022435876964696212),(1685,80999801004296306214174724),(1686,1062975419295498403),(1687,14610114065644726239257),(1688,76170850062924562706366517),(1689,30225064149928122012286980),(1690,3837170491702391414819),(1691,982955825293259964260374749202),(1692,106115154485408),(1693,1802364),(1694,8412670126159137513513),(1695,70126147119328882098208916),(1696,99517816127620),(1697,31433584114150981452881941),(1698,3837283095438648746009),(1699,216057726263300),(1700,436879402505281544),(1701,35736879570961),(1703,50583642480708),(1704,220690126978818056),(1705,14905257468874591666192),(1707,3911101602428839280644),(1708,1071984270166646947),(1709,9076622342513851834518),(1710,101167217672339),(1711,69823350825001),(1712,572022031244574771),(1713,436884901003075609),(1714,9224371956933029716122),(1716,257510570782376071020819980296),(1717,58337054090500026745225269),(1718,68916889258320926755881160),(1719,9076798001593969721415),(1721,3726688208735562776580),(1722,140204243247326),(1723,35667149065317487313469462),(1724,571992890495377430),(1725,486447590608248900),(1726,4095654622005155168305),(1727,48518931464351934650942240337627774980),(1728,499956736397221924),(1729,4501537032622934736915),(1730,179777265418316),(1731,53332488216599),(1732,38387305919409498479984711),(1733,454892702778163205),(1734,3173164278886158188548),(1735,53330676531231),(1736,53330676473887),(1737,7859258841836089974932),(1738,1031430429688012948),(1739,16980418780),(1740,990910679572963476),(1741,1040457421293019305),(1742,16980443365),(1743,2072812),(1744,1026930672377978965),(1745,2072805),(1746,12953510057),(1747,436884902143983641),(1748,572010485164728400),(1749,16980344876),(1750,178672921362436),(1751,30225949719762041823182852),(1752,35667370430758769427931209),(1753,584377824689863854081204355237),(1754,896281203341713430),(1755,531476438915112982),(1756,423386197889835033),(1757,7969952822025367265413),(1758,572022031244836955),(1759,9335038908376978964628),(1760,9224480051571229081778),(1761,4058752127208035762198),(1762,999917878962077719),(1763,4686026979260921790480),(1764,990910679707459780),(1765,10256632927401948676119),(1766,14647169698224553762867),(1767,531476438915391558),(1768,125347882672165),(1769,125356405497893),(1770,2804112281280459153412),(1771,122602056712224),(1772,1026942225304035460),(1773,9335115478367811109028),(1774,99517748903973),(1775,1040435979809480854),(1776,8375794705194437501081),(1777,3099363771450801692690),(1778,455616642962529967501560479829),(1779,14832083066),(1780,14646958005399547207698),(1781,10256632915856673923093),(1782,125905155538988),(1783,14295515285),(1785,117112149655684),(1786,990909030103941189),(1787,38387305887873854989656080),(1788,121501739794452),(1789,486445941139087396),(1790,16019964363487499526471684),(1792,218256615178265),(1793,972894631594459229),(1795,563009334029361220),(1796,6789090952341407989793),(1797,53330676391953),(1798,53330676359185),(1799,262472608100382515612715589662),(1800,32040113293503725050454064),(1801,14610384314612012785740),(1802,1783494180103602273),(1803,8389402715),(1804,1031449121452834983),(1805,990910679573102745),(1806,571992890495377446),(1807,4685936901221664596009),(1808,32039854998550446904426512),(1809,14499672296930857369604),(1810,309517049787042101860742971408),(1811,1769961385082691605),(1812,391843406298685448),(1813,3800421139085892444185),(1814,2535571101913720717392102952157188),(1815,531472589483565078),(1816,16624611794784794387357705),(1817,563003286044188704),(1818,3800421132487614578713),(1820,16624242828372074685399044),(1821,14462814860124271362078),(1822,4353895523839958917142),(1823,436866207963070472),(1824,1071984267951915110),(1825,309514328670831210080892157968),(1826,8389484589),(1827,29140413898787),(1829,1031430429688012966),(1831,454910296507981849),(1833,35667149065321336745279526),(1834,68010194898106954613522473),(1835,53332622319625),(1836,140204511649951),(1837,1148555359906701527),(1838,106114684625049),(1839,125906430894249),(1841,12953329760),(1842,117110337872041),(1843,100064081485887),(1844,112711553065124),(1845,896281203341713493),(1846,1108014716520554662),(1847,129208120172745),(1848,16980590797),(1849,91882088771732427979923472),(1850,14647169687227289714692),(1851,468429891147571236),(1852,55531981414441),(1853,4353900032388126613551),(1854,162181052350480),(1855,14610258206123582955552),(1856,7969822189595405746312),(1857,8523220017553987543176),(1858,65288746528717261757423752),(1859,436893148548169759),(1861,25390246441303525124358148),(1862,16980475997),(1863,8389492787),(1864,68726255165485),(1865,968391031162069145),(1866,486444290798067732),(1867,563007134804385837),(1868,8389484645),(1869,454892702174224403),(1870,563009333223923732),(1871,6715371477258046119973),(1874,8338788606713825362083),(1875,38387453524891685003911241),(1876,571997516532545009258778001554),(1877,574464631308560197744541761668),(1878,1026919682362613907),(1879,100617327624324),(1880,1026937276964839561),(1881,1035923583082487941),(1882,7969822190145161576581),(1883,9076838516946373992598),(1884,1108014716453175462),(1885,1148553160010981566),(1886,1753207),(1887,990909029500354713),(1888,3578997148809330630676),(1889,70125113957525223174865041),(1890,70125113957525223174865049),(1891,118479416344720865891827728),(1892,66498890031626628634001540),(1893,1031445275377049801),(1894,1067478470241067140),(1895,1747441190741540880),(1896,70126146975193350909526149),(1897,8449514110450958409861),(1898,572024229798092847),(1899,14646953510047129419780),(1900,74357461130824696754151574),(1901,990909029164441747),(1904,68916741670855888258367620),(1905,128657693253836),(1906,15705284821),(1907,7859263336088862007444),(1908,619044376919506660841263349906),(1909,140200686059696),(1910,572025880072536158),(1911,628947897159989213746773057686),(1912,9076626847213796245663),(1913,572010484829044798),(1914,32040260867454665727688722),(1915,3837359656632179630088),(1916,1783494180103561313),(1917,436900845800652817),(1918,436899746289295377),(1919,999917328065290387),(1920,1058471270181019780),(1921,564567156693471053444235296900),(1922,9076870068535265927331),(1923,574473396020810952250481614981),(1924,9076798002144061472947),(1925,16980476109),(1927,995351048690933780),(1928,887266306565939270),(1929,117108861214852),(1930,454910297112125460),(1931,1112518865903722660),(1932,1144037465621422271),(1933,486445391383437348),(1934,563003285439946777),(1935,3837377684774920298501),(1938,3800421132487614603289),(1939,8449581680390569533588),(1941,3099206139966084235273),(1942,900812295256481924),(1943,4381530368342877960579801465110664),(1944,6789217068525546537093),(1945,6789217068525546578053),(1946,463926292661215268),(1947,9224435015574619676847),(1948,139103724937412),(1949,58336906516562834594365585),(1950,71335183677954748685951124),(1951,71335183677956398759051412),(1952,1062977070777917636),(1953,463901001746030614),(1954,4685936917165052977193),(1955,99517413499026),(1957,74356059205296692592320662),(1958,1787958191875989522),(1959,38388006913699795450445840),(1960,68726725288013),(1961,68726255525965),(1963,4612149944720921305129),(1964,25993897577256564964868112),(1965,84023517546409379762479112),(1966,990909030104334517),(1967,170159296342097310288254824220715179458564),(1969,828761847171793028),(1970,139104127500492),(1971,2072826),(1972,121504558719084),(1973,119859586490514),(1974,572025878931537965),(1976,743154968391180329),(1977,201763470950416),(1978,436871705521209361),(1979,572024230804963375),(1981,1031423832416870548),(1982,55528894341140),(1983,1148547112965374128),(1984,4612235513113774563373),(1985,8449599694786998206597),(1987,1062962223813861546),(1988,50583239335955),(1989,414377900465627161),(1990,220693975605084177),(1991,584376917626496703240326119556),(1993,38387195193896963911598121),(1994,3837359656632314044433),(1995,8389582956),(1996,972894631594893445),(1997,130307497607341),(1998,959366238379024547),(1999,391847256133115929),(2000,572025878663061566),(2001,136185797250024038571903680516),(2002,14499523677043374071812),(2003,54429986775078),(2004,9298059801251587727429),(2005,101167217803417),(2006,1026919682362122292),(2007,68726725288021),(2008,531454995149824019),(2009,14462540114705189806110),(2010,32039854976030249945767966),(2011,15905841277),(2012,262470491963639807555798409246),(2013,4353679326865300561939),(2014,3837377660033761067016),(2015,571992890495311913),(2016,3726571092053426774041),(2017,117110941868213),(2018,292185285143130405016711774231),(2019,563006585048506404),(2020,463904850170945558),(2021,563005485268770889),(2022,15089873537195483340830),(2023,100617461899412),(2024,117110136520741),(2027,218256615178244),(2028,3837251556495415607301),(2029,14610393316861317472301),(2030,21762361988639290457923588),(2031,16980476129),(2032,3837386664484639416328),(2033,4538430527368699109414),(2034,29140078370836),(2035,74355727132375418844422291),(2036,824258248618221716),(2037,680108421227929670),(2038,3726467505962992566307),(2039,1031441426817654949),(2040,32039854976023652339064850),(2041,12282405017),(2042,117110270763161),(2043,4686004472810408943638),(2044,1256562576662962261),(2045,477897147441575260402257231925),(2046,1842001386934575125),(2047,3726625153942532038681),(2048,1135035763789889620),(2049,53332622811168),(2050,8449599696438547783828),(2051,1067479014090506284),(2054,1031434828808208530),(2055,125357748199465),(2061,8560230603689764896913),(2063,990910679573217413),(2064,3579051192005664382998),(2066,628947897159993720095984803990),(2067,720662811731181708),(2070,866596112242180292797012377630),(2071,15053110669932885622814),(2072,1026915284315185189),(2073,17114833109),(2074,126458199982199),(2075,140204578652364),(2076,436884899660742664),(2078,819750800968704165),(2080,828762946816958503),(2081,155996465025001866579073433604),(2082,12818325536),(2083,720660612707876957),(2084,283744370790965256),(2085,1126009866327490604),(2088,74357424408491479600349384),(2089,140203772854416),(2090,9408965512753074069648),(2091,1053968221517553861),(2092,70730610047153344779796628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf402a88fd113d 0x34c4599890c8893 0xdf42248ebd0a62 0x2abc25547198152) (w 0x1214273842b087e 0x1e0c3c28839109e 0x19c444dc34f1592 0x34c438c8949124a)) (q (w 0x1c7422485310a6e 0x2a43a487470e2e 0x34f2224c37d1d7a 0x14c429b84db1666) (w 0xdf4224805f191e 0x17e75e80a904ee 0x227a1bec7710711 0x2254338837d1136))) (q (q (w 0x14d42968533112e 0x2a475e805f0baa 0x1d1c02a87170e3a 0x3d2a02fcd250e92) (w 0xf1475e811d0d46 0x323c02f8d250e86 0x1c04458405f9872 0x1df402f8d250e92)) (q (w 0xdf602f88a88153 0x1cf41348a0d150d 0x3c02889688893 0x2d2c1c384db8686) (w 0xf341be839704d2 0x1d0c054811d062a 0x2b5a054cc8f1a4a 0x119424584770b8e)))) (q (q (q (w 0x17433e8abf18ea 0x1c3218ac537085a 0x2b4c2478b631eca 0x1dc4377867b1cb2) (w 0x1d0c0548c1b114e 0x2a602f8d250e96 0x1a8e2218aaf0095 0x12ce69287430965)) (q (w 0x147e3dd851f0715 0x7cc353809b0599 0xcac1a687830562 0x147c5f4888b0796) (w 0x1cd439e866b1d2e 0x19546ac8653112a 0x1bbc33d8e6d0cb2 0x1d0c44f84b3113a))) (q (q (w 0x349402a87170e3a 0xdf41348ebd0152 0xe1c1e684da8137 0x4741cb8c891696) (w 0x3af469287430136 0x28e204dc37d04d2 0x229c47d860d0cee 0x1d2c04d80a900be)) (q (w 0x1a9c4cf870e86fb 0xc7c1a6878303e6 0x22fc29886ef0cf6 0x19ac38d8e9711e2) (w 0x23bc47d87170e3a 0x223c02f88a7062a 0x1d0c6928c1b00aa 0x1d2c04d80a911ea))))) (q (q (q (q (w 0x2a41be88f68153 0x212054c74b0136 0x1edc39b82f315c2 0x19ec1c489471306) (w 0x229c29a85c10dde 0x2a404d8c1b111e 0x1543a18d2500be 0x1563a3890b0e96)) (q (w 0x3a02fca65001d 0x5b204dc0e501f2 0x2ea429181970322 0xc5630a8aca8153) (w 0x3121bec7731b81 0xd1426c8121204a 0xd7c1168ee08967 0x3145598efe89b7))) (q (q (w 0x28ba28fc4d90242 0x1c060a686598382 0x106a38cc96102e1 0x106e0bb80370b3e) (w 0xed40d78fd70f95 0xc046af83d907c2 0x39c007471b8402 0x19623ddc0db0e87)) (q (w 0x208c3ce46598282 0x50c4b4488b9eee 0x195c39e83871de2 0xe5c13487610cf6) (w 0xa601480628287 0x63e03f818f02a2 0xf4403f81950049 0xe1c1c2815104de)))) (q (q (q (w 0x2d32012c7610cb2 0x3ce4364841d006a 0x22764b888d69137 0x137c47ece711136) (w 0x9419887391152 0x249626f8541023a 0x2494498cc671219 0x251e0d385e0924b)) (q (w 0x2ce24b8c3fb09d1 0x32a24c4c3f9187e 0x262464d86030c0a 0x263610483f90c4e) (w 0x11dc2cf807102ed 0x3c038c7750ee6 0x27362cf889a933f 0x329a500c6c90f22))) (q (q (w 0x1c9c48089090412 0x235c44ed00f113a 0x22a44cf84df1402 0x22a24cfc925029a) (w 0x1cd431b88d7113a 0x127403987910476 0x11dc2cf8177092e 0x13641be80c502ca)) (q (w 0x1d844cf8009068a 0x53426f8541023a 0x3dac38c499f924a 0x280e00687730eea) (w 0x1e7c39188fd1151 0x1d0428b865b0dbe 0x9b46ef83ab1406 0x1d844cf86150686)))))) (q (q (q (q (q (w 0x53426f8541023a 0x3ada47ec931124a 0x39c00789258ec2 0x47447e814901b6) (w 0x242247ec4df0a82 0x22a48078901131a 0x81c06a8354933f 0x72e3b081ca941b)) (q (w 0x1dac5ea83f51081 0x15d45ef87890ed2 0x25440e589570586 0x22ec4968671131a) (w 0x137c2a088fd11d2 0x23f638d88c08397 0x235c4548a19941a 0x299636887909473))) (q (q (w 0x403c5c38e790c49 0x1a9c36886c91a1e 0x107a536c59d0f22 0x1c45b09057092e) (w 0x3ac0bb87730eea 0x80416040718b3a 0x1e4453686a70602 0x5340bb806500e2)) (q (w 0x5c2032c59d01d6 0x1dd432c80251632 0x2422012c7610e72 0x23f4393900f1e3e) (w 0xacc4de86c91202 0x194012879114da 0x72c48180eb0b3a 0x9648788d71152)))) (q (q (q (w 0x240447e86711fb1 0x243c46083010402 0x222a160c8a900cb 0x306477688fd8d16) (w 0x2f3c55d856f0aee 0x240c298890d0ece 0x72c012863b121e 0x72e2b58a64804b)) (q (w 0x208a4e6c9cd19b1 0x29b62b785770d16 0x1dbc214847b1b09 0x3bcc5a385df0eda) (w 0x3bca540c5ab14fe 0xf6418088c91942 0x2afe0d781a71abe 0x2414562c5ab1b9d))) (q (q (w 0x69c0d78ac99942 0xc1c1da8ac89597 0x357c56583e107b6 0x2b2629b84350c76) (w 0x37ac08780b5069d 0x2b5e1da8d8e9597 0x344c2148a491595 0x2b2445885ab158a)) (q (w 0x10d431d83650256 0x14f44818ad70a6e 0x3bb2524c025121e 0x357c5e78abb14da) (w 0x3fc41a64a6d8b56 0x1caa564c0cd0906 0x29fc34883b51b96 0x215a570c76d190e))))) (q (q (q (q (w 0x2c362f090030ada 0x69c0d78d5f1941 0x20fc3fd8ae1161a 0x2b1468984291072) (w 0x237c46e85ab0986 0x14f452488e9114a 0x4ac01284350a6e 0x1f12012c63b06ca)) (q (w 0x944834a4981aa 0x11b4372402591fe 0x218e43188810afe 0xd3410381f70fd5) (w 0x2cce39484cb069e 0x3ddc3b3876f0afd 0x1fd43fc88490fca 0x10bc0a14b619596))) (q (q (w 0xbe433d8518970f 0x32241c383ab07b2 0xe5c1348761023a 0xf641988b368a33) (w 0xa6c0f982f9069a 0x1d8402e867d149e 0x252a527c39704d2 0xeac36f83830e7a)) (q (w 0x9a43b08a7f0f3a 0x2bc3f5494b8b56 0x293c28c8b86966f 0x4745534025804a) (w 0x14661cb82690ec2 0x3fcc47f802511ad 0x293e5e7890c804b 0x24224d1c33d1345)))) (q (q (q (w 0x24344608aa7948a 0x306e07e8d12970f 0x30e64a08ff7126d 0xf624d5c2251355) (w 0x6540b64c3f8602 0x20c1394c75a04e 0x323e63a90270716 0x14c451c82c111b9)) (q (w 0x1bc00742c18a6e 0x1d8c64782c11473 0x10c428f814d0292 0x323e0a480250a6e) (w 0x259a653cc4f05a5 0x1d043c884c10ad6 0x7a611181e9058e 0x32a62958ab30e31))) (q (q (w 0x3a94165873b0d36 0x2a32177c2ef05d6 0x65429587190e76 0x7a417783d1033a) (w 0x1d8c1bc8c751406 0x322c3c641958a3e 0x32a20f4c74109ae 0x7a2177c7370ee6)) (q (w 0xbbc0ca838b03de 0x10c429882c10ec6 0x5340a480250a6e 0x28e40b64195991e) (w 0xd0c29582c11566 0x5340ca873f068a 0x14dc21887630292 0x1cdc0f44195804a))))))) (q (q (q (q (q (q (w 0xb041e8819d0a56 0x9cc0f785370862 0xe1c012838505e6 0x267a177c763032a) (w 0x162c46b890319b2 0x2992501c19d0b9e 0x9cc04185cf0b16 0x14ac1608a030702)) (q (w 0xbbc39c873f0686 0x14c429b8431032a 0x18ca0cac0250ec6 0x32ea177c6c90cfe) (w 0x17846f581af0fee 0xed42d58b551a26 0x178c1838cb89407 0x1f9251cc3df2006))) (q (q (w 0x1e8c1ed86e3035e 0x1fe43fb8fdb15ae 0x37aa546cad71596 0x371c3f28cdf0ff2) (w 0x32a65468510991f 0x337e4818a8d1a25 0x235c4858c19120a 0x69c0d78c8e9a4b)) (q (w 0x1b8c6898a391a63 0x240c390876d0ede 0x16ac53f87a31216 0x1a247fc4d3d920a) (w 0x2b40b28477021e 0x5c40378073001e 0x4ac0a4814d02ee 0x1cb45324d4d8ad6)))) (q (q (q (w 0x58c64587929aab 0x2edc0b8826b010a 0xe2c1c281491a9a 0x280c2b58d550e02) (w 0x306448289031a26 0x230469e83ab076a 0x941b2812b1a4a 0x6544548541086a)) (q (w 0xbfc212882282c7 0x35361ef90031472 0x2992032c06511ad 0x1bc031815100e2) (w 0x2edc6aa870102ee 0x1c062ce80eb0a7a 0x14525dbc53d00c9 0x228c21285ab151a))) (q (q (w 0x22dc45288ad1162 0x58c29e8701176e 0x65401283650256 0x1b8c6988d4c82c7) (w 0x29fc3d1876d0ede 0x280a380c4c30b56 0x230448289030396 0x150469284351a7a)) (q (w 0x16745328064976f 0x1960958bb70a7a 0x6540b187391152 0x58e487802506ca) (w 0x241a0cac08d1861 0x344c481416382c6 0x2c625dbc9051832 0x167403281710eea))))) (q (q (q (q (w 0x4fc08e802506ca 0x3f45db81630282 0x243c4548163023a 0x6d40b64065920e) (w 0x321c31f872a827f 0x19603288fe8283 0x24c20b1c7f9021d 0x2ff41a64bb780ca)) (q (w 0x1da43b58bdf019a 0xb0c2ba8bbd0e46 0x1945db8957125a 0x383c5b44bb78a6e) (w 0x2edc4814bfd9c8a 0x2b243c44bb78a62 0x1c8c3b4876b168e 0x250c1618575177a))) (q (q (w 0x2b2a4abc93112ae 0x1b84564c8570fea 0x321c2bb856f0a22 0x2f3c2d58b3315ae) (w 0x24d449b892f0ece 0x16ac5998ca89a4b 0x1f32654c94111a2 0x2314698c5ab1666)) (q (w 0x15bc2bb8bfd1192 0x2b5c6af8ca9179e 0x8047ec871a97fb 0x2ff449488cf0602) (w 0x2504698892a8e37 0x2ff672b828c919f 0x21044f98209060e 0x15bc60c8eed0dc2)))) (q (q (q (w 0x2f3c6af8ad70aee 0xacc09588cf1576 0x24fc5368952919f 0x349429e871b119e) (w 0x4ac1b2802512ae 0x4ac692853d1396 0x1945db895706ca 0xb94324471b804a)) (q (w 0x1f9417f824f07b2 0x3e542d68acb0ff2 0x24b4212850f0a26 0x24e43338b330a7a) (w 0x255c38d89551286 0x941b2812b176e 0x1fdc565471b80ca 0x1b8428a8e15119f))) (q (q (w 0x22b42d58c87084a 0x22bc298853d1162 0x22e456b876718ce 0x4ac38d88bb116e) (w 0x1c6e032802506ca 0x239c2988c6711b9 0x24e62ba8a029177 0x14542658de91975)) (q (w 0x236c212850f1f2a 0xed449c88dd0a7a 0x22ec46f85ab1f42 0x239445288e70cce) (w 0xd94095871b11d2 0x30c238dc065004a 0x22ee1ec83db060e 0x6c238dc71b120d)))))) (q (q (q (q (q (w 0x34c448848e9812a 0x244c298853d122a 0x245c48d891d18ce 0x1c6c46c891f1156) (w 0x196012812b00ca 0x254a38dc0fd1561 0x1b34653491798ce 0x1967f98064923f)) (q (w 0x2b1249cc5d907b5 0x1440074953884a 0x147c130815112ab 0x1d8c1cb83870cb2) (w 0x41141c0451f823a 0x7040da808504ca 0xe5c02881510342 0x147c1a28343001e))) (q (q (w 0x137c2a0811d0862 0x3abc3b1805e8a3f 0xe5c28f80db01ce 0x17e26f8541023a) (w 0x147e38f87970c89 0x17e012805f00c9 0x98432c87bb02a1 0x17432cc397070e)) (q (w 0xf44175829a8f2f 0x298c1c0437b86f6 0x255c342837a92af 0x1741cb81c1036a) (w 0x1d0c0a8437b80ca 0x19402e839706f6 0x1e5c1bdc343068a 0x38223cbc05f00ca)))) (q (q (q (w 0x15ac27585e1018e 0x144454688c11aaa 0x235c4828c190986 0x941b2812b1216) (w 0x17c02e8537072e 0x24123cbc79700ca 0x14dc07e8c131a26 0x2d3a3cbc05f0f2e)) (q (w 0x86c5c34a63836a 0x984342829914ba 0x29b602e83970f76 0x255c1bf80a51521) (w 0x29b40a881b50382 0x19402e83970cb2 0x319c4a0437b86f6 0x16ac60d837a86ff))) (q (q (w 0x1e5c02f853706fe 0xdee298890280bf 0x196602b81c102a1 0x31043cbc4250885) (w 0x14141f98901120a 0x1440078a3d0e62 0x3bca536c3970072 0x240448283ab084a)) (q (w 0x5440da8a9192ae 0xe5c075865914da 0x27fc0b08a9094db 0x167432c8a6d068a) (w 0xe5c1bd854101d6 0x242c012805f00ca 0x14f44814a6d804a 0x29b602f8a6d1523))))) (q (q (q (q (w 0x2d3e4808e3d1209 0x2ede60c8b879216 0x29b407e811d1522 0x1f3a536c05f004a) (w 0x2b2c242856f0dc2 0x2b5c55d8bcf1dda 0x2e1c48588d7121a 0x2a461b2812b0f9f)) (q (w 0x17c012837b1826 0x3324385437b94da 0x1a9c4f98685035e 0x2b5c55d86df0dc2) (w 0x15dc2b78eed1daa 0x24dc2d58767179e 0x14dc29e892f126a 0x1940128a6d06f6))) (q (q (w 0x1b84643402580be 0x5440da808480bf 0xdee02880e70cb2 0x9447f4a6d801e) (w 0x1e848208646804b 0x2e1e28787210e4a 0x1944d1c3971345 0x25b41b14025804a)) (q (w 0x1f04407825880cb 0x329e5698ed29837 0xf6404982fd1861 0x944834ca987b6) (w 0xa4c18783d0804b 0x349613083970436 0xa4c187831d0109 0x2b4c533430f8436)))) (q (q (q (w 0x94487431d8d0a 0x34c60eb8646804b 0x34f626580af0a25 0x18a6b3c8790dcd) (w 0x3c640a9838b1d66 0x1cfc041807f036a 0x10c45a08ba90a46 0x24226b8c11d0ec6)) (q (w 0x1dbc66d4d8f8cfe 0x21d443888850f7e 0x28ec37083ff0d76 0x18046338ac30c86) (w 0x7cc11e82b319b7 0x22a211ec6190022 0x1bc8188cdb16d2 0x363c30c823d006e))) (q (q (w 0x108c0d0865d0022 0x8f63b18ba9089a 0x2a1c007826b0249 0x704042823d089b) (w 0xe440a981a1036a 0x35c43b184b3023a 0x22a211ec0250c76 0x37444544cdb8512)) (q (w 0x197433f8cdb1b1f 0x1cfc78c838b048e 0xe422a8b410a46 0x35c43b1811d047a) (w 0x411a11ec0250c76 0x102c7cd84e900ea 0x1d631a863307e6 0x115645486631211)))))))) (q (q (q (q (q (q (q (w 0x1d46c78cdb99b6 0x14c123827303ca 0x3c640a9838b0072 0x20c03f81b51566) (w 0x148c39f84c109ae 0x108c5a08de11752 0x18ec6b8811d0ec6 0x135c0b381749753)) (q (w 0x17942d1856b0a4a 0xb423384a10bc6 0x1d8c2268763006a 0x6840da81c1010a) (w 0x1d8c259811d02a6 0x1c3a016c63b1ae2 0x243461f88c10da2 0xe2a0bacc671152))) (q (q (w 0x1cfc0078f1903ca 0x4743b18b410a46 0x242436f8b6c889b 0x1b4417c82230e1e) (w 0x199c61f828d1182 0x7cc63388a9121a 0x3c0f2838b0756 0x14c2268451150e)) (q (w 0x12cc08e802d0072 0x9431d8d710ec6 0x313c36882d2805b 0x22a45b488c100de) (w 0x119a226c1a11262 0x173c23884211992 0x1cec30885250b46 0x2a1c135838b1d4a)))) (q (q (q (w 0x704042844d001e 0x137c0a981a1036a 0x35c43b184b3023a 0x70601680250c76) (w 0x2acc2e7855702e1 0xe2c752873b1726 0x2af4543800f04d6 0xb43b184b3023a)) (q (w 0x35c40e080530296 0x5d2210c0250c76 0x5d619782af0d42 0xa9c641807318e9) (w 0x3c22881f102ea 0x67429285230e76 0x1d8c1d5837706f2 0x8244a741758106))) (q (q (w 0x336c81881e91172 0x130426b8ab300ea 0x1d8c5a08b430a46 0x1d631d8d71023a) (w 0x2424300865f0c8d 0x7bc03a844f0c6a 0x14c1c5824704e6 0x20c0128d7100b2)) (q (w 0x1d8c08e803918ce 0x12cc08e81750c76 0x1640a5802d0ec6 0x7040298a870842) (w 0x2ea4012863b1ae2 0x235a016c025047a 0xb6482802d0722 0xed418388cf1975))))) (q (q (q (q (w 0x20d46f58ce480eb 0x1db465288450ff6 0x82410386410f3a 0x10942d5828d0516) (w 0x52e2b685730cce 0x395c647805f13e5 0x1d42b9856d0296 0x1c041da83b31406)) (q (w 0x2b142d58d130986 0xd9409588a900bf 0xb6016839111ae 0x23fa03acb5308ed) (w 0x15ac3c5402d805a 0x5d663388e68297 0x8242b58cd91211 0x1d94390835109d6))) (q (q (w 0x37e43c841c18e46 0x149436884c10e6e 0x23040e087a10b46 0x3f9446041e9987e) (w 0xb440b58792847b 0x7940f5823d0da2 0x1d8c0f483ab0716 0x2434454805f120a)) (q (w 0xd0c063836518ce 0x36c00788d703d3 0xe44012812b01ce 0xb647f802d027a) (w 0x2da44d881a11845 0x3caa09ec3010402 0xa341aa8335066e 0xcbe1808201137a)))) (q (q (q (w 0xf841bbc0970bc5 0x2b5c37089f3035e 0x15dc2b78ed51dda 0x10863b385ab179e) (w 0x16744608c7314c9 0x173c0c88152889b 0x14042818557089e 0x27a426884310a4a)) (q (w 0xcbc22644518ec6 0x22a433389030256 0x233e0168025065f 0x24124d8c63b08a1) (w 0x26c24f4c90d0842 0x9448189e9023a 0x1142467c02d119e 0x233c46b4451823a))) (q (q (w 0x3ac48148cf8722 0xb601688cf1363 0x3cf2467c4831d15 0x31cc3c84a038cfe) (w 0x16ac2884b438b3a 0xb601688fe9727 0x55c0aa809f145d 0x2a1a04fc763023a)) (q (w 0x27c0ab8ba980a6 0x2412611c11d1ae2 0x4ac61188a900be 0x240c31d802506ca) (w 0x3fcc46b4c23805a 0x18d2611cc23191f 0x5644fd88e3089e 0xf4432381b50c02)))))) (q (q (q (q (q (w 0x91c0f781e50cce 0xe141c388a505e6 0x36c0078a8703d2 0x4743b1812b01ce) (w 0x3fcc31d84310846 0x9408e8763145a 0x17c46b41e99362 0x4ac7f988a9120a)) (q (w 0xb40f4890306ca 0x19fc22f402d9846 0x18047ab405f881e 0x3fcc19788d683d3) (w 0xbce01684df004a 0x94179845113d1 0xb4075802d0c76 0x55c5d48430805b))) (q (q (w 0x1d8c08e8a2d013e 0x241c01688fe85e7 0xcbe73c8626805b 0x4f44de80fd1b6d) (w 0x1bc6ef800e87a3 0x10b461680a91e32 0x6d438c40a9948e 0x1dd42928ab30b9e)) (q (w 0x2272227c7370ee6 0x113c05484519402 0xb409e890b1182 0x1d8c01284b3023a) (w 0x273450c40a991ae 0x2d04485842d113a 0x2a439c873f11ae 0x2a0c4818025005a)))) (q (q (q (w 0x380c52740a9804a 0x2a4498890309a2 0x2b8458640a9804a 0x2ac43fc8aca827b) (w 0x383460c89050fca 0x240c1b28ad71abe 0xcc439883d0889f 0x26f42808c19120a)) (q (w 0x4ac227844d0b3a 0xf4605488d7004a 0x2ccc7068b610a21 0x2f3c2bb8c19120a) (w 0xf444868ad71262 0xd9409580a911ae 0x2d1a054c8a91fe6 0x11421e8c4c31876))) (q (q (w 0x168c2928c2d0e6e 0x240c11e81c10f42 0x242c6ef83ab11ae 0x9407380db001e) (w 0x1d8c05480c7005a 0xb605480eb023a 0x4ac46b80eb089d 0x24d2016c02d0152)) (q (w 0x24c44d841c1922e 0x2a407480a9005a 0x395c145402d9152 0xb601688fe8153) (w 0x2d0a11ec1850a21 0x241a226c0eb0da2 0x474516402d805a 0x1146260850e889f))))) (q (q (q (q (w 0x2eda259cfeb170d 0x24142d588c1151a 0x4ac38cc8d71216 0xe5c218844f06ca) (w 0x107244ec025005a 0x29847348a9900a2 0x2274226822b0d02 0x22760168397004a)) (q (w 0x199448bc4250965 0x253449385ab1363 0x10c4227889d127a 0x22760168397004a) (w 0x27a62d58cdf1181 0x27ee08a80db02ad 0x3c0738e81194d 0x1744fd868314ba))) (q (q (w 0x28f43a14a19872e 0x28b61cb811d05e6 0x9444e8a191211 0x310448b489d805a) (w 0x24142d5890b1202 0x94218844f072e 0x55a227c02d072e 0x3f448bca3d0e86)) (q (w 0x24142d589031a26 0x28661cb805d13f6 0x2fd405286850485 0x56c28084110e7e) (w 0x1674578844d12ca 0x27ec5168a1901d6 0x227430c8397004a 0x90e016844f00ba)))) (q (q (q (w 0x3a227ca67001d 0x1b0c3408bc114ba 0x1e2c2c5859f08ee 0x254c480458b927a) (w 0x1b0e3b189051206 0x24a42d5814b07a1 0x1b0c49a894d127e 0x1b0e12187630e5a)) (q (w 0x1b0c44ec0eb1731 0x1b0e01282430e62 0x1a0c5468a571181 0x4ac48189091a26) (w 0x16ac397802d06ca 0x118c52e900c92a7 0x28664a689658d06 0x1cb439789530b15))) (q (q (w 0x27ec398889d0ec6 0x94016839700ba 0x162c4b288e28b17 0x1b0c02e89fb1432) (w 0x10cc0168397004a 0x24122c5c2430ec6 0x109448046c38ec6 0x1b0c2d584b30e5f)) (q (w 0x242c01683970cbe 0x55c0638b548967 0x344c6aa80fd0ad6 0x1b0c2d5890313d2) (w 0xe5c01283650256 0x242c01684b300ba 0x9444e858b11ae 0x118a121c2430e62))))))) (q (q (q (q (q (q (w 0x12ce02e840f0d06 0x1a145698acd089d 0x36c516444f80ba 0x2772179c39705e6) (w 0x322451e838713de 0x1c8428880fd070f 0xe5c48285ab1296 0x90c28c82690ec2)) (q (w 0x252a121c025005a 0x162e2d585110e42 0xbce012876305e5 0x1b0e1cb89fb122d) (w 0xb2121c24311fd 0xdfc49742f385e6 0x1eee3dd815686ff 0x245e4958c671241))) (q (q (w 0x3f44a5c4211871 0x26c448b805d0d86 0xdfc2d583970382 0x1445438a2e8d87) (w 0xe5c0ab81550cb2 0x113c5db495381d6 0x3f42198397089f 0x1b0c4a98119022a)) (q (w 0x90c179802d004a 0xa6c34287188d87 0x28cc0da80a51a4a 0x4ac3dd815904c2) (w 0xb41cb802506ca 0x252c0e0471985e6 0xbcc1bf871901fa 0x1743e741c18486)))) (q (q (q (w 0x4ac1bf85ab0382 0x90c179802d06ca 0x3a0407e844e8383 0x10cc1cb89fb02ae) (w 0x2f3c4a0444f81d6 0x113c02e8a910b56 0x70407585010ad6 0xb401286c30e62)) (q (w 0xe1a0e0c24305e6 0xbce1348761072e 0xdfc17980fd0b15 0x162c48242f3872e) (w 0x1d841cb895301fa 0x940e0851905e6 0x241c47f8243005a 0x37408a8156804b))) (q (q (w 0xb44d180248383 0xb540424025921e 0xcd419b8de2805b 0x233a121c34d06aa) (w 0x189419a83370042 0x39e41a683550c4e 0x1faa179c66d0412 0x140a1bfc01f03ae)) (q (w 0x3121c3cee1006a 0x113e00784d91dde 0x351c3f2830719f9 0x16bc08887f50ff2) (w 0x258c19d8aa90dc6 0x146612889af1f92 0x399c454866911d6 0xd822c5c0250256))))) (q (q (q (q (w 0x162c47f46c39356 0xec44e585188b17 0x146238cc8ef115a 0x22c43ddc6670762) (w 0x4ac38c853711e6 0x244429b89148e33 0x242c012858b0e32 0x144438088f08b17)) (q (w 0x3bcc5548721135e 0x1e8a380c5ab14fe 0x1c8c1b78ac50c82 0x4ac38047cf99de) (w 0x1f3a4a5c0251cce 0x16ac45388af0762 0x942c5894b0f9f 0x1cac3cc86449297))) (q (q (w 0x252e4a588fe92a7 0xdbc4b2c24d1045 0x1db43b785730f46 0xec46778a810e46) (w 0x22dc48d893511f2 0x16ac2a084351296 0x162e012858b0a12 0xf7c6c083070fc1)) (q (w 0x15cc2ec879f10ae 0x189c4c4871f0c06 0x22de2d785a707f2 0x1d7c227494b9bba) (w 0x5dc24b8f38889f 0xdf43ba84770b3e 0x183422785170e82 0x107461e437d8ebe)))) (q (q (q (w 0x159c3bd84730d3a 0x145c0078741018a 0x1d7c306837d089e 0x5140a681490a6e) (w 0xd8411c8225120a 0x6bc7d141458292 0x17841b78371034e 0xfe4462437d9552)) (q (w 0x1c7c677444f919a 0x113c45b85178c4e 0x167e80788cd118a 0x131c1b880af09d5) (w 0x24224d1c7c11a8e 0x29cc3c849dd9312 0x15ac0bb82c700e6 0x124a163c1f313ba))) (q (q (w 0x5dc0b680370aba 0x9fc4c4403780de 0x110c2ed85d707be 0x189a249c3f9087e) (w 0x1c9c6a389dd8802 0x32124f4c11106e2 0x27be67787a30eda 0x240424982c7129d)) (q (w 0x403c1b081f30b3e 0x319c4f7863b137e 0x6bc56b83d90602 0xb1e6af863b07b6) (w 0x10413e8d4706dd 0x1f844f785db088a 0x6bc4df82c71242 0x357c1ed83d915ae)))))) (q (q (q (q (q (w 0x5340a48537201e 0x2b44f442c78c76 0x7cc11987f7001e 0xd843e58a590fc2) (w 0xf6c0d38abf1abe 0x24f421a866d1c1a 0x4ac1638541125e 0x514475863b0292)) (q (w 0x5162c580250742 0x319c1ec83011955 0xb1e1ab89030c32 0x81445b824d13dd) (w 0x23ac480890906de 0xf7c0d781a7201e 0x1bc20d459f8602 0x167c46089e3006e))) (q (q (w 0x53c0a681490a6e 0x18ec48283570662 0x51401282c71206 0x399c2c580250742) (w 0x15cc42b4037804a 0x1db43b78a811072 0x5165628a7f0852 0x108c36f86790ca9)) (q (w 0xdbc28787a3048e 0x16ac67787230e42 0x10d431d814511e2 0xb1e1be84ea829f) (w 0x53a1bec23306c1 0x14242a0858b004a 0x1fec09e414f806e 0x328441c883f035e)))) (q (q (q (w 0x130c5588ac50852 0xec41da83b311e2 0x16ac2a08435029e 0x9409580370a12) (w 0x96a01bc58b0c76 0x21143cf82e31022 0x1c7c30186051f4e 0x262431384850ada)) (q (w 0x22a209ec3f90c56 0x25943cf4037806e 0x15cc2b6871f1f4e 0x81416289890c4e) (w 0x24c1bb414f87f2 0xde01b88fe86ef 0x106e5a887391399 0x234a2c5c1f30c4d))) (q (q (w 0x199c7a28fc91f4e 0x7945fc45db84a2 0x241a32ac6570ca2 0x40884037806e) (w 0x1f843e589a30fee 0x242a3fdcefd1b0e 0x234e09588b78a32 0x2394494898d1299)) (q (w 0x142446945198a32 0x272c01288eb0a82 0x1c6638c893e91a7 0x24d24a6c7010289) (w 0x14dc38c894d0e02 0x9409588d3086a 0x1b7c3b2879e8e03 0x19cc44d86531ce2))))) (q (q (q (q (w 0x1c6630689d3048e 0xb0436f82231801 0x122c73887650f3e 0x3ce4364889b0c66) (w 0x1d7c012860d0ce6 0x35a160c7010a82 0x82c26387c70fe2 0x262459c84e903f2)) (q (w 0x15ac55c47f187f2 0xb044cf88e30fe2 0x1c644cf42c18256 0x15043af82c111b6) (w 0xb06012870111d6 0x23ac160827902e9 0x35bc24942c1804a 0xdb455480fd0b46))) (q (q (w 0x1c6448b449386de 0xb04807867111b6 0x15043af802511d6 0x17741ef42c18e02) (w 0x226e221843f04fa 0x2412160c2c11205 0x14dc21a863b028a 0x9340d789ee91a7)) (q (w 0x1dbc4e9895f1472 0x24bc2d58cef0eda 0x14dc46988f111ba 0x1c0431d82c1086a) (w 0x2302160c8ff004a 0x278c11c82330b3e 0xd741b18331135e 0x1c0648180e911d6)))) (q (q (q (w 0x10d4095894d1209 0xb0448187010a6e 0x947338037004a 0x23a42ef403791fe) (w 0xdc45442c18bc2 0x4f651d813c806f 0x107a01bc037120d 0x2ba423b4701805e)) (q (w 0x1e2c24e86bf0e02 0x534038879102ee 0x1c62ce80eb0a7a 0x330c39b877520b1) (w 0x403c588449d8f16 0x40c446686a719de 0xec461f8a650f22 0x1afc3b28cee8d7f))) (q (q (w 0x32d43c846bf8b56 0x33bc3b2871f14ca 0x127435f8fad11c6 0x23ac2ce89050b56) (w 0xdc298853d01d6 0x299411f46bf804a 0x1ce419f886f006a 0x16745b28363093a)) (q (w 0x234c35f88a891a7 0x1c601b80eb00e2 0x15dc2888ad716c1 0x6bc6a646bf979e) (w 0x2412469c24d13de 0x234c1b748e98a62 0x2aa43d1876d0ede 0x234e4af8a7f1de6))))))))) (q (q (q (q (q (q (q (q (w 0x23a42d583b10bb6 0x16ac68048e991d6 0x229c45888b9122f 0x9403888e9126b) (w 0x241c47f80370a62 0x1c65ee879e806f 0x2592474c1a71f99 0x1db43b7836f0946)) (q (w 0x3d1455487a30bbe 0x9447549658f42 0x268e3998f08931b 0x19d4306865505dd) (w 0x1c62177c42d0ebe 0xec446d89290ebe 0x1d7c38c88d6939b 0xec44e68671116e))) (q (q (w 0x242a38cc5090f76 0x9438c82ef85de 0x1c6609585090f76 0x53c3f881cb1179) (w 0xec4095899f11c6 0x9e446d414fa01e 0x91c58748b78762 0x1fc4249879f1136)) (q (w 0x1cd439b876507f2 0x22dc4cf814f11c6 0x14243dd85190ebe 0x1c6480783b10256) (w 0x31fa0a7c903131a 0x2aa43cf85a30dbe 0xdb41b882470e46 0x30cc1b744938ebe)))) (q (q (q (w 0x168c39d8aa90f46 0x124c07e8c2d148e 0x53c485875f085a 0xec401b812b0f76) (w 0x53e454898d0a12 0x237228cc3b104f1 0x14640ba471984f2 0x53c4c683b10e32)) (q (w 0x22bc63388b882eb 0x208a0a7c14f02ea 0x146446b41758ae6 0x1fc6171836e8e33) (w 0x5d238cc7191319 0x274c1e887a305c6 0x514677876d0ede 0x22c445285ab0f9e))) (q (q (w 0x940a78719115e 0x52a0a7c98d0762 0xec467789650eca 0x268c08b86c28297) (w 0x24a40a585a30a46 0x4ac28487bb0862 0xd841808cfe8e33 0xec41b783311182)) (q (w 0x351c39489709137 0x3bf43fd87e106e2 0xc1c13e8c588ff7 0x1fec2ec85d707be) (w 0x226c45bc24d0492 0xec4338814b0b5e 0x1c6420d89010f76 0xbbc28480e90256))))) (q (q (q (q (w 0x4ac28487bb006e 0x72c460414b804a 0x1d94390859f12ce 0x72e1d88cef1552) (w 0xdbc198894b1211 0x72c2d783b1116e 0x4ac28487bb01d2 0x72e480900f004a)) (q (w 0x291a177c0fd0925 0x3f43af842d1722 0xdc436f890b048e 0xec455487a306de) (w 0x14243dd890a8837 0x10b41778c2c8927 0x106c2d184930b3f 0xec401b814b0396))) (q (q (w 0x263428487bb029e 0x2ee4486414b8256 0xcc45a841cb8762 0x19c445b836f1136) (w 0x24042d787bb0762 0x1424074812b0396 0x242c2d1859e8927 0x1eec1d884930836)) (q (w 0x1f9220dc12b0a12 0x108c7ca83611ee2 0x1e7c08885230ff2 0xdb4391833b01fa) (w 0xec428488b706de 0x132249c5af0b46 0x1f44291c28b19fa 0x1efc6be8079049a)))) (q (q (q (w 0x1abc3cf86a91046 0x24ac49387671822 0x1eec1d8900f0926 0xdc203cc5a70a12) (w 0x124e198873f179a 0x1d7c249859f00f1 0x106c0e5890b0b46 0xdc09587bb0296)) (q (w 0x53c074898d0762 0x1a2c77a40798a12 0xcec62b879f0c4e 0x52e39187270672) (w 0x277203cc0791205 0xd4231414f8416 0x23a45d241cb9442 0x177c2f084e908f6))) (q (q (w 0xdbc3c582e30ad6 0x1d94390876d0ede 0xec43d08aa90f46 0x124e39984928837) (w 0x106a03cc0791151 0x5d41e8459f9826 0x1e843b7876d129a 0x5d416347198f46)) (q (w 0x1c6449e866d029e 0x1db43b7836f049a 0x2aa43d1871f0e42 0x304c1d887a11e8a) (w 0x2634012812b0b3e 0x24da0bac90300f2 0x5d4498892f1f42 0x5d603c898d0762)))))) (q (q (q (q (q (w 0x1d941e8856b0f1d 0x1f3c49a8cef028a 0x5d445788b10b56 0x26341d8802500f2) (w 0x5d604b897a80f3 0xb5c16d8d6106dd 0xf466b98626858f 0x94462f459f89ce)) (q (w 0x1e603c88fe8e33 0x19244e284231b89 0x2cda3e7c2510cce 0x3b4666489b8492) (w 0x24a60668c8c916f 0x252e01b8a8300f1 0x25360758bf70a01 0x134428c896591f6))) (q (q (w 0x2f3c49c8cee92cf 0x22e449cc7670762 0xdc4a58967114e 0x1eea4b3c02500f2) (w 0x12722edc3b10bb6 0x1eee075849d8b3a 0x40c433685ab0a2d 0x11341f988cd1192)) (q (w 0xec461f87bb15e2 0xdc03c8967131a 0x16ac35f444d9152 0x25944798e0d0982) (w 0x146426f812b11f6 0x944b3844d126a 0x415a226c079006e 0x24e447345178b0e)))) (q (q (q (w 0x2d4414089e08a33 0xec461f88c1046a 0xa0607884d1159e 0xbbe523842d05dd) (w 0x124c559813f0b9d 0x1624119806f138e 0x230407884d10a02 0x30fc48582ef1dc2)) (q (w 0x134409585db0762 0x23ac28c828101e2 0x1e42268037004a 0x234a09fc8a91296) (w 0x2ffc3c842818b56 0x22742ce873709a6 0xde03c803705df 0x208c44084a50fd1))) (q (q (w 0xb8c32080798dca 0x257c28787a30bc6 0x1c843b6876f06de 0x16ac1d88cef0e46) (w 0x23cc7338fa0889b 0x245c46f449391f6 0xec4140451991ce 0x124c09585db120a)) (q (w 0x9409f8037126a 0x2f0c435403791fe 0x19a42128e52827f 0xde01b89068503) (w 0x124e44281fb0699 0x161e5bb80d51f4a 0x15cc2ec8dc70f41 0xc143e587e10b0e))))) (q (q (q (q (w 0x2b5c1ec83db05fa 0x1f0470587e08b0f 0x1afe1ce8cec8bb7 0x8ac78b47bb91aa) (w 0x4f6335813c9103 0x2e0c12382f9181d 0x22761d88e1d07b2 0x2e0c08881fb0c35)) (q (w 0x69c06a80cd1af2 0xec419983db069e 0x227230dc5090256 0x186c2a0805d0d0a) (w 0x263401b88c111fe 0x7ec10687ea8c37 0xd3c6bc8b83015e 0x4ac30d8913118e))) (q (q (w 0x376a30dc98d0666 0x5d42f2489d8d02 0x94c3f281af07be 0x4443fa87f91f4a) (w 0x33444e856b1b0e 0xccc13b835101aa 0x5d670e8d790762 0x44410b88090ff1)) (q (w 0xd3c6c880d5019a 0x1b5c115817503ae 0xacc19982770c32 0x2e520bace1d1af2) (w 0x95421587cb156e 0x1fdc3e0883d04a6 0x1b5e08887f50ff2 0x1db418588271949)))) (q (q (q (w 0x69c6c38cef07be 0x1b5c03d80770b5e 0x202c10b46d78762 0x75c36b80070cd6) (w 0x202610989088daf 0x131c27683f91211 0x9dc09586d7019a 0x240470e8d790566)) (q (w 0x4ac0ba8b831012 0x14244c6861b006e 0x16ac20d46d78a6e 0x6bc560441b82ea) (w 0x2414226814512be 0x10d419980d5118f 0x202446348c98762 0x4ac20d88c9146e))) (q (q (w 0x26341d883330c36 0xdc36b8541086a 0x186e3b68ca48837 0x1ec03b8d871d8e) (w 0x1f1c3e087f90222 0x3344d646d79302 0x240c20d88fe918f 0x232611788d68837)) (q (w 0x232446b839d06b5 0xec401b83710662 0xb8c010807091a7 0x1fe43f687e501ae) (w 0x1c605781110fea 0x1e7c3fc82e30fc9 0x1c42758721188a 0xf7c18288c480e3))))))) (q (q (q (q (q (q (w 0x1b5a06bc1af1dfa 0xcec27484eb0042 0x1c41b787290672 0x1c61d88d8701ae) (w 0x15ac3c58cb71139 0x4ac46988c900e2 0x52a038c509006e 0x35e46d88e30cd6)) (q (w 0x2ad42b982b71c21 0x19ac3fd83f90c46 0x22f446d88e301ae 0x16bc2d383390e4e) (w 0x1c8c3cf82e31552 0x25641d8836d06e2 0xec409583710662 0x131c05784ec81af))) (q (q (w 0x4f40fe82110dae 0x22f446d88e307f2 0x9dc09580d70d7e 0xdc03885090762) (w 0x1c64c6841b0a6e 0x1e8c554864106dd 0xec42d58145158a 0x3a453b806481af)) (q (w 0x4f635f88de80cb 0x1c42a0843501ae 0x1c64c6841b006e 0x3eaa0a2c41b11ad) (w 0x5140a5c39d044e 0x2362038c071006e 0x1c4032ca0500ca 0x2372038c41b006e)))) (q (q (q (w 0x106c03881458d7e 0x161c4604071806e 0x28da20dc98d0762 0x1792275c0d51012) (w 0x6bc1ef8587812e 0x1fe412987e507bf 0x24a46c381110dae 0x94e1d88e1d1af2)) (q (w 0x299439b8765027d 0x13ac129856b1aaa 0xdc095841b02ea 0x14244c683b100e2) (w 0x4fe17189ee80e3 0x2b143d181af084a 0x16ac22680d712be 0x387403889050762))) (q (q (w 0x16bc4a34071931a 0x5d61088a3a81af 0xda038c07111ad 0x96a038c0710d7e) (w 0x19ac4c4425383ae 0x13ae32f8b6c8837 0x4fa038c07111fd 0x1c4481413f8c82)) (q (w 0x1b5e113836280e3 0x24da3f6c0711261 0x1fb447889131272 0x4fa038c02500e2) (w 0x257c77987a3035e 0x16ac1d88e1d089a 0x2bc1bf413f920a 0xd3c70e8d791706))))) (q (q (q (q (w 0x14c409f437f8666 0x4fa226c98d00e2 0x11344c680711506 0x137c095837e827f) (w 0x1fb61078b82889b 0x1ce44378e71083d 0x8b61b1835d045a 0x8b209fc13f11ad)) (q (w 0x1674075839d093a 0xdc038853d027e 0x136a09fc07105de 0x2aea116c35f045e) (w 0x15dc2b78c8711fa 0x1d9c5e785ab0842 0x4ac1bf88fb11e6 0xdfe29882ef89be))) (q (q (w 0xdfc210c51911a9 0x13444a6437f8a62 0x4fc1bf844d11f6 0x23521bfc071004a) (w 0x4fc1bf88e71272 0xbbc210437f804a 0x4fc038802506fe 0x279c514896a804b)) (q (w 0x941ce80f106c6 0x9647f8071006e 0x36fa01bc66b1569 0x3741af407189a6) (w 0x9448340dd8682 0x86c1318296804b 0x24c16b8994827f 0x86e1ec83db13a6)))) (q (q (q (w 0x243a177c1fb0bb5 0x11c71c4025804a 0x10860778a1e86ff 0x103c5738fef0a05) (w 0x3b411c8362889b 0x136e17f89f2893b 0x7c43580af0435 0x39147dc8e108437)) (q (w 0x3ed470845199b22 0x169c3d045db9b22 0x335472b47fb8ede 0x1f4c3fa804f00ee) (w 0x3ffc59584010f82 0x20263948335066e 0x32f244ec76d10ad 0x10f421c85e3158a))) (q (q (w 0x2ecc3fa8833080a 0xcdc59580190f82 0x2dda464c729066a 0x234e48180251852) (w 0x232247ec0251121 0xf841d8827f1012 0x269462e82452042 0x15cc47e81ad171e)) (q (w 0x202648388d31206 0x15f63e2885f0af9 0x2ef41a785711a09 0x287480184049193) (w 0x334400281130b56 0x232672288c891a7 0x245e44287e70e55 0x3ee249ace570271)))))) (q (q (q (q (q (w 0x1f5c42949399c8a 0x33a421e84a9009e 0x13bc2f2813b0122 0x202640488fe8faf) (w 0x19124a3c6df0e1d 0x202446b494b85c2 0x17b62f684e8929b 0x19c476084e7088d)) (q (w 0x57c82849598092 0x1d42a388c51246 0x1cd439b872d0eea 0x23f203ac78b1986) (w 0xc0463b4547934a 0x25ec02484a892cb 0x78a4b3c7e910a6 0xa7c27487290e4a))) (q (q (w 0x259c13e846b08f6 0x4e41f08e2712f6 0x1fdc40c8113167e 0xec465d807d0fc2) (w 0x17947c483b3076a 0x25ae0d685e10b56 0x17944b5809707c1 0xe3c4bb496b835a)) (q (w 0x25ac2a34971867a 0x77c395496b91fa 0xa244f98e270d22 0x12a44b3879d0ce2) (w 0x1f842b685730bae 0x214e27187e910a6 0xa0c03a83d11211 0x168c2d581130272)))) (q (q (q (w 0x139c42985e312b2 0xec401280d10196 0x1fdc2b685730ad6 0x25343f4861b1976) (w 0x151c1da83b307c2 0x1d647e81ad12d6 0x44c27080b50e55 0x234c2d58603167a)) (q (w 0x259c141803d0bc6 0x4d409d89f3166a 0x15b42b983b100ea 0x186c65d87f7106a) (w 0xed41d983e10fd2 0x23f40d6896b0a8e 0x25ec1f040759c1a 0x138668588fc8507))) (q (q (w 0x110422386650855 0x281c11388a88c37 0x4ec06388c10da2 0x1d414184e1011e) (w 0x23f40d683b3076a 0x25342a3896b0ad6 0xcf41c7835c80eb 0x138619e8b5a8507)) (q (w 0x342c1808e671152 0x151c47e894d00ea 0x335c5c24075920e 0x214e17889a68a8f) (w 0x1e02469c9a51121 0x1aa43c0494d8d5e 0x124338828c92b3 0x1d603a893092cf))))) (q (q (q (q (w 0x25ae26c81210a49 0x339a4bbc6cd0e29 0x137c03a498981a2 0x23f203ac79507aa) (w 0x107247ec79507aa 0x32b4733498d805e 0x9fc1f0499583e6 0xd8406381ad0276)) (q (w 0x23ec1c788b8933f 0xe3c4cf88a89347 0x26544488e67067a 0x7cc3ca83d5004a) (w 0x1a44411407580ea 0x1d44d288fc932b 0xf5426f880911ae 0x2a5203ac9070f2a))) (q (q (w 0x6a43f04809844a 0xbf40d1893891fb 0x228a4cfc3d907b6 0x2d62451c96d1e8e) (w 0x1e6c6e149ad8ec2 0x277626187cc939b 0x27a630a8f33001d 0x2124f7c05702b5)) (q (w 0x27ee3428ad31d86 0x281608f81610189 0x22ea503c4e706a9 0x28666af83db02fe) (w 0xa2a510c0231109 0x2b43e24a298092 0x28ce68f8d1c945b 0x30c251cc1a31a5d)))) (q (q (q (w 0x1b6c3c94a5782fe 0x1dcc3ba84770b26 0x23163be904b118a 0x55247ec1a311f9) (w 0x1d8c5834a5d81d2 0x25362bc894c94cb 0x2a066a58e25179d 0x1e82541ccbf0271)) (q (w 0x1c842a34a199432 0x397a2a3c76d0ede 0x2302546c909071e 0x6a46fb414b8296) (w 0x24e44be4a9187c2 0xf641ed85b305b6 0x15e43b38bb90f3e 0x318a4becbcf0ae2))) (q (q (w 0x17544be83d905b6 0x25f63b3879f00ea 0x1e6c3458ac91561 0x2a666a38370952b) (w 0xd3a558c1230109 0x2ade0668ab3866e 0x3e72380c4970e01 0x18648034abf867e)) (q (w 0xc563b083149583 0x2d8a564c759185d 0x1d8c4b54acb8eb6 0x14a629a852892d7) (w 0x21aa4e9c05513a5 0x1844592486b80aa 0x2b860e68f3a959b 0x3cca206c6730819)))))))) (q (q (q (q (q (q (w 0xe440e04af1873a 0x2c1e3a98b708383 0x2772586c53d1b75 0xd1450249dd8ea6) (w 0x2c3e2388f8e940b 0x2d22588c0551739 0x1d3c5624b258932 0x198e3318718958b)) (q (w 0x2e228fc7170a3d 0x8c478340b984ee 0x1c663ae90548e2f 0x38fa0c7c199031d) (w 0x9dc72a4199820e 0x9e602a82789657 0x151a140c7530501 0x1d5433145478ece))) (q (q (w 0x2cce3358c1e8cc7 0x1f3a4f4c39d13d1 0xbf449c47cf8eaa 0xbbe10682ee9273) (w 0xf6c1ec809314ad 0x31c29a8aa294af 0x155626285549547 0x60c0c08aa906e1)) (q (w 0x333c39183708307 0x1d8476c4b3782f6 0xe3c4d64b3f871e 0x250408e889e9683) (w 0x2d2635786229687 0x249a5acc1950519 0x22425adc6650cbe 0x8e41af4b619fe6)))) (q (q (q (w 0x1447704b6381da 0x322c3c84b6d80ba 0xdfe020837e96e3 0x10944ee879b0c85) (w 0x58e3e3816296ef 0xecc1da8b5907c1 0x2e1601a800e96b3 0x19cc5a68631062a)) (q (w 0x3bc28343158c1a 0x108469f40ef8832 0x103c3418421947e 0x2e461fe8442970f) (w 0x127e25886d3093d 0x2e662a584c90a1d 0x14425cec70102ed 0x407c7894ba98992))) (q (q (w 0x2f0680f8ec8976f 0x141a5e1ce2f16e5 0x3d1c4684bcd8e02 0x2ede5db850097f3) (w 0x38047a680c915e5 0x2f0e0848bc29803 0x303e34586070c85 0x12aa60cc6cb0c61)) (q (w 0x2e92426c7df109a 0x211a60fc6b50d5a 0x2aec5e78e45090a 0x2ab41fd88c89847) (w 0x15bc60f48c981a6 0x12142a588429853 0x2f02421cabb179e 0x178a616c73b0c2a))))) (q (q (q (q (w 0x36e2617d0031d9e 0x15e44204c338b56 0x30f611383a69873 0xdc412b82551701) (w 0x2d847334c4186de 0xcbe104832e988b 0x35cc395834b0c4d 0x130c1fc8b3b01aa)) (q (w 0xe5c29489569677 0x24144548423023a 0x2cec1978087155e 0x1e0c2bc86a913e6) (w 0x1d9c5e788c718d6 0x243446b866b07f2 0xeac3a288911202 0x240c62283b3076a))) (q (q (w 0x294a294c9091cce 0x29144864a5380ba 0x824503832e9677 0x24141cb8a5e940f) (w 0x15c45038a951152 0x1e0c357879d179e 0x2eba52fc7670e8a 0x22a41348397063e)) (q (w 0x197432f866d1216 0x71440185a314be 0xed41d888c111ae 0x297e7338b3b121a) (w 0x90e1048243065d 0x14a44488a5f1205 0x225a294c909188a 0x1e541ea802500ea)))) (q (q (q (w 0x15ac5274a5f8e8a 0xd7a294ca5f0a52 0xfe473b458b8b16 0x2304480820f0cd6) (w 0x235c2cb8c7d14de 0x297c4488ff31212 0x14a64818e670a52 0x1d9c3a28a1912f9)) (q (w 0x19b45038bce949f 0xc2c24d81b2940f 0xb6c0498ccf0937 0x2cee3cf83d907b6) (w 0x2ebe3a28767148a 0x17545b08a4f11cd 0x281c4864c4594be 0x281c5d7890c940f))) (q (q (w 0x14a452f85d5188a 0x281c527894e940f 0x281e2948a5f0baa 0xc2a527c6850e25) (w 0x200440e81b300f6 0x7fc109820f1766 0xf641ed8e770126 0x1b7c5ff871080f7)) (q (w 0x17ec2c185a30f46 0xf6c17c81a114d6 0x6ce25b853f07b2 0x1a9c2728e8d09d1) (w 0x19b41fc8b331936 0x29bc46244e58412 0x1ea272cc3f09ca 0x19ac1fc88c70baa)))))) (q (q (q (q (q (w 0xd3452b8aa880f7 0xf642ea820f05fa 0x20040d988c49003 0x297c64784e500f6) (w 0x6ce4488a070a52 0x165c63e8c3f1199 0x151c551893c89cb 0x5fc0bd8ccf1a26)) (q (w 0x31f44668ca907b6 0x22d41cb81c50b2e 0x281c44881b309ca 0x1d142948a5f0baa) (w 0xf6c59b88ba8367 0x353a272c7451abe 0x139447548018ae2 0x25f2272ca5f0baa))) (q (q (w 0x1eea45dc8fb0e8a 0x22ec53788ef00f6 0x13944488a5f114e 0x126a03dc5290366) (w 0x24c3cf8ccf05b6 0xf6c59b8ca88937 0x14a452f85d50e8a 0x2ec461847bb80f6)) (q (w 0x24c24d8b370e46 0x1eec3a283d907b6 0x6cc2728a5f0baa 0x1ee484807b0a52) (w 0x6ce1ce868514a5 0x2cea03dc07b1205 0x124c3e2449b8e8a 0xc1068a7a8927)))) (q (q (q (w 0x211440d80890926 0x39141f08c1f13e6 0x15e449c8ab71576 0xd52272cbcf0ae2) (w 0x1eee06a8529841a 0x1b247ef481b8926 0xecc1da84e49177 0xec44758b6111ae)) (q (w 0x3c5c02b8bf489cb 0xe5c340822b14c2 0x23140288a86918b 0x23041cb86cd14c2) (w 0xec448684e511d6 0x231603d88910756 0xc1417e8ccf1861 0x1d9c3a283d907b6))) (q (q (w 0x231452f85d512fb 0x1d9c24d4a07921a 0x231413b8a5f0baa 0x25f224dc90d140e) (w 0x139652f85d509ca 0x7143ce85a31005 0x224452f8745152a 0x3d02462c3b50762)) (q (w 0x168c2928c830816 0x1a9c344868b0f3a 0x2414420811d0ec6 0x15e455d88c51cce) (w 0x18645e7856b0ae2 0x1d1433f853f0ece 0x13944488a5f00f6 0x399c5b088d6918b))))) (w 0x462c8c512fb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,222653386473476),(18,1144037463540572278),(20,900812295524974729),(22,10604380207),(27,499958389288804420),(42,974901),(47,8449581680390435315910),(50,864784047455862836),(56,1139531116745236628),(58,1008876143438897217),(60,274854729019146898384798203934),(61,1026937271796375576),(62,222654191878160),(77,117110136389781),(79,65289927187904619238072468),(82,12819243169),(84,31435650401695414199042065),(92,990908476992716841),(95,117659959255191),(107,572010485164548127),(110,828761848245592211),(119,8449599696438547390597),(125,53199119357137852752724021),(127,4501537039771236974642),(141,534855083523274103454310801556),(146,74355690216362675144237088),(158,963863239258193972),(159,70126220726139199461548168),(160,2576168112700459921436119235354674),(161,8523373152036885700761),(162,954856040003436596),(163,70124191552762045392953493),(165,99517144965164),(167,3837377684775725506565),(175,127008962420909),(177,16321753078515690612342788),(180,995364242830393397),(186,463926291520135173),(193,4686004453566807531547),(199,495233748711197223085636001940),(202,3541982045879048273929),(204,436896994691325960),(216,2361390425161636970512),(217,905323042515001497),(224,7969817698090406273160),(229,574473094970082794893888233608),(244,563006585048506409),(246,9224480046622017118371),(269,292173496603562474859313479701),(276,70124486732196270763475077),(278,4381527900321481439729077982666900),(286,4353854987594686259231),(289,3837377677076996628504),(290,46732801245209),(297,10847144907794660253733),(316,292768064330965033),(320,3800452665382795550758),(321,100617462030484),(342,131403183644834),(352,29319919527906968059756568),(353,68727664812117),(354,481942341511651369),(355,4686004453566807679023),(356,71635348849802178288959628),(375,240180014621494573192085487634),(377,454909746685059113),(378,631424986975923723333533032598),(391,55616971036922052972101768),(393,140203706269759),(394,8707903660212201382034),(398,7416419872882348507272),(400,1062955626542694545),(403,70125113998062017867710609),(407,468429891147571241),(438,34088551759894),(442,70730720768154582065520804),(443,53332622581777),(445,6789185538379278893189),(446,815249400699977861),(447,22064925534484117701410825),(448,855785096552431766),(451,68916741670855888258506900),(452,1148555359436939479),(477,2361466997901248151568),(487,864796144030826651),(488,257522056869060610790890029060),(495,436899745752399889),(518,1040457422299799725),(525,454914145604149284),(528,574473397201542202150675054745),(548,8523427187535832834217),(549,8117526774615044055188),(550,69823915664425224804671636),(551,8412616112100734443564),(552,950324398870159430),(553,119311374540937),(554,125355600715879),(567,222658218901580),(582,130856716443824),(583,130857454641328),(585,1787958192144269316),(589,76170148816387052575137816),(590,1031425481885556869),(591,1013430876196339885),(598,8302025743848334500000),(601,69218973125754597615673497),(602,130855642439825),(615,14942268070955837972498),(621,262470491963639807555462742032),(624,12282405033),(626,64077754475566755513475096),(629,531485236082286662),(632,8560320693827207323812),(635,950371684984594581),(651,9335106469518751998149),(652,309514329593226966059486396461),(655,4686026994657910317094),(657,653663775470538107444107870224),(660,29140078198789),(675,572024779084308500),(682,4501428942933745901594),(684,9076793500193768792262),(688,9076816020391130185906),(702,307038147393944822735339405316),(707,436899744678412305),(709,455616644918064983299867820100),(719,17282012698857926440773156638615027716),(722,32040113316027771239383056),(730,65300840549438047730694628326156476432),(749,32040113293503725050454061),(755,106114751733918),(758,574469467897426504574728577106),(773,14499618279578013556770),(781,12027664489611946131464),(806,1053962173867958469),(807,3837341646082565283910),(810,609136625549358428175966994597),(812,6789163011584847675537),(816,486445391383535689),(817,495452590638030889),(847,6494037635399687618700),(849,653663775507530689626870317060),(863,12148088985),(865,1031423832416747666),(867,139105000054957),(871,253),(875,828761848849703060),(876,8560320691627646886052),(891,46732935602201),(896,125357748953229),(907,70126146975196649444515973),(908,1148555358362853520),(909,680108421227929685),(919,109958075703367),(929,89070710726802),(963,563009333223923780),(965,139105000005852),(971,3837386685926861209608),(977,69826371108926),(978,46733808001044),(987,140203706269886),(988,30240126902313),(989,46732801318917),(990,30224768984008544149979140),(991,213862125879372),(992,216056316706820),(993,4353823444802960932889),(994,218255339962372),(995,220454363217924),(996,220459195646028),(997,217706389553168),(998,4353895523839958990921),(999,67103352950386161659338793),(1002,3252489),(1003,240188176051341563911030865924),(1005,3219725),(1007,213858098855952),(1008,215507366297616),(1009,14757800630218742456338),(1010,220455168622608),(1011,14647120165776485146642),(1012,224853215133712),(1013,3099206139966084235268),(1014,55529028624429),(1015,3252501),(1016,4353931535042644164655),(1017,3350805),(1019,3252503),(1021,572022030372397118),(1023,130307497607372),(1024,68725584339012),(1025,8302034753246343725209),(1027,3219749),(1028,1062977070777671843),(1030,3350821),(1032,3252519),(1034,3350823),(1035,3219755),(1037,1787975784867405842),(1041,4095654622005155168302),(1043,3350833),(1047,3350847),(1048,423386199433338905),(1050,3252549),(1053,3252551),(1054,3285319),(1056,4021867644610805334060),(1057,4686036005705388646449),(1058,217710416576588),(1059,3911142140323983687756),(1060,3219805),(1061,129208187396260),(1062,3542139695506580029456),(1065,72242025639115965536231564),(1066,3219821),(1067,216061149134924),(1068,15906586797),(1070,20771398479256599329133785817098108932),(1073,1010196552852914960480541966382),(1077,34088551882774),(1079,990909029164671124),(1081,1130522268021661844),(1086,1416263397510015110796392331549878651709440004),(1088,9113754549483296104617),(1089,1067470223769706644),(1090,218256615301124),(1091,619044377030187124733630783666),(1093,314473646569893875051563532364),(1101,207990550842772254959538970628),(1102,1769984480800096332),(1105,815242252061605928),(1115,828761848849571973),(1117,16980418785),(1121,1071986469257224337),(1122,524947329865472863082511851544),(1123,46733808017427),(1124,37782068151763399745052697),(1127,32946327961800136819097604),(1129,83569393803326),(1140,1842025578270933025),(1150,1765446791144415257),(1163,65965414036981566971374739240761049092),(1167,1031419433430794380),(1170,1040432681274597526),(1172,50583239565331),(1176,138546988720213),(1178,3579091706258489786385),(1180,37782252619199738525622302),(1187,1062977069368344687),(1189,35667370430758769427734575),(1190,563017030409297997),(1193,2576158204948905274243567503949862),(1194,761197407736316041),(1195,57430765657765662059315344),(1196,563017030812082268),(1197,8449599696438547857609),(1198,423386197889835030),(1199,436896996973273119),(1200,16980459741),(1201,4058752127206357917737),(1202,3726571101399275610120),(1203,328789163828871193),(1204,8523224525001905651848),(1205,999917878961954963),(1206,99517145063570),(1207,900820541996081253),(1208,100617462063273),(1209,15100919969),(1210,17114816716),(1211,1044961021591421101),(1212,1044961020786016300),(1213,1807988108998335512592),(1214,571992891032240152),(1215,869291496448458905),(1216,224852409729028),(1217,1071984269763879057),(1218,11878801470),(1219,15905824890),(1220,382828510462550021),(1221,3911115109376611991556),(1222,954875284611965069),(1223,4381456084685895986383111464607794),(1224,139105067049173),(1225,3691421716),(1226,4095636605957378244654),(1227,1026915284316102803),(1228,3984965149814423920681),(1229,486445391383207977),(1230,15906676954),(1231,37782252619199739398037529),(1232,1013431976714305681),(1233,9297992278594801811496),(1234,53330676531225),(1235,8707917141872414662796),(1236,55528894382121),(1237,125906229436562),(1238,8523251547150365376681),(1239,463904850171019305),(1240,455617247499271786557034127433),(1241,106115624181920),(1242,12953436321),(1243,126456052408487),(1244,55528894382125),(1245,110512529678481),(1246,29140413947945),(1247,3763523139640452431888),(1248,130306959974522),(1249,14832083052),(1250,4058752127205888016406),(1251,117110136520868),(1252,72241767348670681707782182),(1253,126457260343401),(1254,314468205850253739165141688342),(1255,990910679572750483),(1256,9076798002144061595846),(1257,34088551882790),(1258,15705317597),(1259,35667370430758769427669033),(1260,75566055071195379099230367),(1261,9076798002144061595798),(1262,463922444504834121),(1263,572010485164728352),(1264,99517815996548),(1265,12148170884),(1266,9076870067985375895718),(1267,117110337872019),(1268,69823841719803699407298706),(1269,69823350890544),(1270,1139537714687418569),(1271,65288783422205408773832849),(1272,16980590805),(1273,3911115109377417396240),(1274,1071984268623225001),(1275,8449514108801221181593),(1276,833265447134036008),(1277,7416419875631530279070),(1278,8412440461270913384512),(1279,7859114700806403817619),(1280,9335178528212838416584),(1281,8707894644217054699668),(1282,945856537733267603),(1284,64382716314359581811826824),(1285,69218419556783805007446152),(1286,46732801286149),(1287,97318120980524),(1288,7121258459103539544200),(1289,106115020038291),(1290,101167217713299),(1291,7859128224799693914259),(1292,314473646569848818712176828440),(1293,68727664762965),(1294,47834460618772),(1295,69219378967641615043338372),(1296,1787966988774432805),(1297,990912329042010260),(1298,16980590765),(1299,125906430894243),(1300,3837251556495415623705),(1301,1148544912532775088),(1302,218262923395076),(1303,74355727132375418508853392),(1304,4612122914324044087316),(1305,727940178934492593807220350984),(1306,1031417234474549380),(1307,30240126828564),(1308,1783461189653897241),(1309,56631627382820),(1310,9076626847213192241302),(1311,8560320698775009566884),(1312,8560158544446727987336),(1313,12214247460),(1314,69827377799213),(1315,8523368657784919367830),(1316,14647097629633050484754),(1317,140204712976574),(1318,140204713017564),(1319,1071971074013790377),(1320,139104999809221),(1322,4686036009554215968823),(1323,3542202739855123136536),(1324,99517413482644),(1325,1062977070912282820),(1326,7969822201690503454870),(1327,1008922873286893592),(1328,1031425481348817032),(1329,11678261401),(1330,7932928714643804045465),(1331,8560118009301034098824),(1332,140200686117008),(1334,55617007930408000696795282),(1336,2072827),(1337,16980598988),(1338,101167217918121),(1339,12349513875),(1340,1022438076189417620),(1341,90066744655911273919430668),(1342,68726255484973),(1343,572024229395619902),(1344,21104029996754976747516218108088139801),(1345,609123930057148783290159931400),(1346,563003285440069652),(1347,12282388612),(1348,1148555359034204350),(1349,29139474128901),(1350,100617462030436),(1351,869299194036560032),(1352,314468809833462620075262869529),(1353,8191327264458147430550),(1355,106115020243113),(1356,14499672300780288917508),(1357,1044961020786090153),(1358,8560320691627378450601),(1359,8707908163813708046537),(1360,70124745022643749386526856),(1362,8389361715),(1363,125352849416237),(1364,69825297104947),(1365,46733808017428),(1366,46733808017433),(1367,468414498119122961),(1368,968374536876777616),(1369,3556933651),(1370,499958389490360388),(1371,5704687635),(1372,2072796),(1373,8523849836),(1374,905319193217540233),(1375,117110136479907),(1376,130307496837164),(1377,59380540940324),(1378,572010484829167686),(1379,12953460894),(1380,140203505017022),(1381,140203706245335),(1382,1031441426414936227),(1383,8449581680390569140357),(1384,129208187396292),(1385,11879653534),(1386,824254399589310608),(1387,69825498456095),(1388,9076811514592278274246),(1389,1108014716520554694),(1390,17114718310),(1391,1026913077574344741),(1392,7121204404911619604625),(1393,414377898519330841),(1394,8560320698775009304709),(1395,1040457422299799716),(1396,1139531116543770772),(1397,125905692565650),(1398,97318457319582),(1399,122607426191521),(1400,815249400431583365),(1401,218256615219220),(1402,4648863263041232551952),(1403,7121298991500185829529),(1404,129207985578148),(1405,16980418724),(1406,3800358072196287201288),(1407,3800484172986323378212),(1408,8389492835),(1409,563009334029361188),(1410,1148524020201029806),(1411,463926292795432998),(1412,869295345208918142),(1413,4706086072897311371056559204647076),(1414,959382182840967301),(1415,71335072952453208495915140),(1416,30240126844950),(1417,4612172464368527310884),(1418,8560320698774203957381),(1419,328785314464317460),(1420,14631002263),(1421,15704875175),(1422,9261256435132012273865),(1423,1062962223813861540),(1424,6161744002556537618502),(1425,3837138964855463813125),(1426,9335119975916029444136),(1427,1062963874759049385),(1428,382835108740366361),(1429,8302025744397821542441),(1430,8707903660214080315556),(1431,16980598910),(1432,9261328500421825994916),(1433,486444290798067748),(1434,328785314934104084),(1435,4686004453566807547935),(1436,454914145604149268),(1438,3837377677627759034388),(1439,8523220020303370723478),(1440,8523251546600475345065),(1441,9297983254902872915992),(1442,486445941273698372),(1443,50583374045252),(1444,4612154448320548937796),(1445,968375087236694163),(1446,129757876101284),(1447,7896107248351261212694),(1448,1031423832416952468),(1449,125909249663177),(1450,50583374045204),(1451,2072810),(1452,2576123540208551534172329920987160),(1453,125357748199527),(1454,122610177499282),(1455,139102651064473),(1457,8449437547608159756421),(1458,117110337872050),(1459,959367887847833753),(1460,35737148137504),(1461,8117526774614707314738),(1462,564565947767651419570452988041),(1463,106114751766686),(1464,1139548159443943597),(1465,391847256133091353),(1466,1071986469189820585),(1467,2576158204948905274246317759602751),(1468,414377898519330836),(1469,65289410679062857581273236),(1470,1058471818326024355),(1471,454893802491289620),(1472,16624427273292065200537604),(1473,3691421732),(1474,108312969625746),(1475,69218973125754595669475481),(1476,941309501624582152),(1477,3800475185030400983044),(1478,8781695141208057897161),(1479,382835107532316680),(1480,3837377671030823256069),(1481,4686004472810408919062),(1482,3837359656632313847816),(1483,990910129817329812),(1484,531475889428029510),(1485,1112510068736827588),(1486,8412706199493961580692),(1487,106114550341785),(1488,15905824860),(1489,1067482319874031792),(1490,224307486343244),(1491,869294245227561108),(1492,531476439183843350),(1493,3984965149814021595204),(1494,108308070047826),(1497,213857293451268),(1498,869295893890916489),(1499,990910679573217442),(1500,572025880072405054),(1501,531478088451285062),(1502,68725651185684),(1503,70125113957525223174881425),(1504,8117540287063797440674),(1505,4353823453050103586841),(1506,12214247475),(1507,869299193969451168),(1508,140203236565190),(1509,9224480048271284650147),(1510,68916889258320926084333709),(1511,8523849820),(1512,8707894651364685750405),(1513,869295894494970001),(1514,563000534513328169),(1515,68725651185700),(1516,1062977069368483985),(1517,531472590490353686),(1518,67626139820100),(1519,68725651447876),(1520,125352714928173),(1521,92362533912621),(1522,140203773345996),(1523,106115691372688),(1524,140200551833744),(1525,860244157367992361),(1526,8560284664479895593158),(1527,1076465322825826422),(1528,131407546130650),(1529,1044956624216260784),(1530,74355948493304303560368272),(1531,14832099453),(1532,9297974255401676275756),(1533,9076798002144061104275),(1534,31435650401695414199025681),(1535,16980484314),(1536,218256615219225),(1537,4612154448320548675625),(1538,55529028624425),(1539,1148547111555825837),(1540,106115624206369),(1541,106114684551231),(1542,58336574466148013037240414),(1543,4353922552585689817158),(1544,563017030879158357),(1545,117656267792479),(1546,391847256132993049),(1547,106115221528736),(1548,1044961022799618244),(1549,16322195845417702990692356),(1550,463904850171043881),(1551,1837537374759501869),(1552,4648867771588662247440),(1553,4686035997458246041645),(1554,8117540287063797285010),(1555,7969822190145161560087),(1556,15053106174030309466157),(1557,58337386221993389181894808),(1558,8523418200130002264245),(1559,14315110302044345597968),(1560,3541982045879048273936),(1561,4685909891718998056985),(1562,29620711947609596695445539),(1563,1148547662922703024),(1564,309517956961089722092284977196),(1565,292183169190877664491053064261),(1566,58035265456564122514923672),(1567,35738289020969),(1568,292184981398848812186400325636),(1569,3911092595229584539652),(1571,563000536660877337),(1572,8191327264457341984921),(1573,869299193969377433),(1574,869299193969508505),(1575,11879686302),(1576,1115653860228999157785186401443844),(1577,74356870862036485904154771),(1578,69827377856604),(1579,486445941139071012),(1581,8449410519962276364451),(1582,46732801359897),(1584,192967377928208),(1586,3984951630217771032612),(1587,69827377766485),(1588,255037713018363356992864854041),(1589,8389353557),(1590,1062977070509195409),(1591,3837386668332527419400),(1592,1013430876934242449),(1593,1130524467246309524),(1594,860275499691294860),(1595,3726571092053426774024),(1596,3837170490052855488520),(1597,14757827656764711682078),(1598,16980345005),(1600,8117549276667510505612),(1603,572024230268117079),(1608,3837107435809445978117),(1609,436862909092601864),(1610,436871705521192977),(1611,38387305919409498479771664),(1612,3837377677628094578708),(1614,4353895527687310065702),(1615,463926291654434857),(1616,3763460089245669244944),(1617,38387305919409498815537198),(1618,1837526928593756245),(1620,3542067630215893598232),(1623,8560320698774204096645),(1624,127008962355369),(1625,3837377677628564643848),(1628,3911115112128210075664),(1629,1783495275789672464),(1632,869295895434600608),(1634,40878588658345829868817308748528033828),(1635,1062976521022054601),(1637,106115221610656),(1639,572024230804463647),(1640,2028451431934207563698445750501380),(1641,25993897523213369436422148),(1646,162180246945796),(1648,3837233542096906035205),(1649,490942942623146004),(1653,7084364968207005712532),(1656,106115154485396),(1657,4353900032386247475235),(1658,3837251552646923583513),(1659,8264956587270854148140),(1660,12349513892),(1661,12148031637),(1662,468400752277372933),(1665,283744370790965268),(1667,1765480877145907216),(1668,100067638698036),(1669,53330676416537),(1670,1139531664889217068),(1671,139104126533676),(1672,1013431976714641568),(1673,51682885672982),(1674,1139541009933041716),(1675,1013431976714674336),(1676,3837125451857222836232),(1677,1062975421308764229),(1680,35738288906265),(1681,3837377657284981891077),(1683,3837386668332997222408),(1684,1022435876964696212),(1685,80999801004296306214174724),(1686,1062975419295498403),(1688,35667149065323534627414051),(1689,30225064149928122012286980),(1690,3837170491702391414819),(1691,982955825293259964260374749202),(1692,106115154485408),(1693,1802364),(1694,531472589483319315),(1695,70126147119328882098208916),(1696,99517816127620),(1697,31433584114150981452881941),(1698,3837283095438648746009),(1699,216057726263300),(1700,436879402505281544),(1701,35736879570961),(1704,220690126978818056),(1705,14905257468874591666192),(1707,3911101602428839280644),(1708,1071984270166646947),(1709,9076622342513851834518),(1710,101167217672339),(1711,69823350825001),(1713,436884901003075609),(1714,9224371956933029716122),(1715,1765480330611736622),(1716,257510570782376071020819980296),(1717,58337054090500026745225269),(1718,68916889258320926755881160),(1721,3726688208735562776580),(1722,140204243247326),(1723,35667149065317487313469462),(1725,486447590608248900),(1726,4095654622005155168305),(1727,48518931464351934650942240337627774980),(1728,499956736397221924),(1729,4501537032622934736915),(1730,179777265418316),(1731,53332488216599),(1732,38387305919409498479984711),(1733,454892702778163205),(1734,3173164278886158188548),(1736,53330676473887),(1737,7859258841836089974932),(1738,1031430429688012948),(1739,16980418780),(1740,990910679572963476),(1741,1040457421293019305),(1742,16980443365),(1743,2072812),(1744,1026930672377978965),(1745,2072805),(1746,12953510057),(1747,436884902143983641),(1748,572010485164728400),(1749,16980344876),(1750,178672921362436),(1751,30225949719762041823182852),(1752,35667370430758769427931209),(1753,584377824689863854081204355237),(1754,896281203341713430),(1758,572022031244836955),(1760,9224480051571229081778),(1761,4058752127208035762198),(1763,4686026979260921790480),(1764,990910679707459780),(1766,14647169698224553762867),(1767,531476438915391558),(1769,125356405497893),(1770,2804112281280459153412),(1771,122602056712224),(1772,1026942225304035460),(1774,99517748903973),(1775,1040435979809480854),(1778,455616642962529967501560479829),(1779,14832083066),(1782,125905155538988),(1783,14295515285),(1785,117112149655684),(1786,990909030103941189),(1787,38387305887873854989656080),(1789,486445941139087396),(1790,16019964363487499526471684),(1792,218256615178265),(1793,972894631594459229),(1795,563009334029361220),(1798,53330676359185),(1800,32040113293503725050454064),(1801,14610384314612012785740),(1802,1783494180103602273),(1803,8389402715),(1804,1031449121452834983),(1805,990910679573102745),(1807,4685936901221664596009),(1808,32039854998550446904426512),(1809,14499672296930857369604),(1812,391843406298685448),(1813,3800421139085892444185),(1814,2535571101913720717392102952157188),(1816,16624611794784794387357705),(1817,563003286044188704),(1818,3800421132487614578713),(1820,16624242828372074685399044),(1821,14462814860124271362078),(1822,4353895523839958917142),(1824,1071984267951915110),(1825,309514328670831210080892157968),(1826,8389484589),(1827,29140413898787),(1829,1031430429688012966),(1831,454910296507981849),(1835,53332622319625),(1837,1148555359906701527),(1838,106114684625049),(1841,12953329760),(1842,117110337872041),(1843,100064081485887),(1845,896281203341713493),(1846,1108014716520554662),(1847,129208120172745),(1849,91882088771732427979923472),(1850,14647169687227289714692),(1851,468429891147571236),(1853,4353900032388126613551),(1854,162181052350480),(1855,14610258206123582955552),(1856,7969822189595405746312),(1857,8523220017553987543176),(1858,65288746528717261757423752),(1859,436893148548169759),(1862,16980475997),(1863,8389492787),(1864,68726255165485),(1865,968391031162069145),(1866,486444290798067732),(1867,563007134804385837),(1868,8389484645),(1869,454892702174224403),(1870,563009333223923732),(1871,6715371477258046119973),(1875,38387453524891685003911241),(1876,571997516532545009258778001554),(1877,574464631308560197744541761668),(1878,1026919682362613907),(1880,1026937276964839561),(1882,7969822190145161576581),(1884,1108014716453175462),(1885,1148553160010981566),(1887,990909029500354713),(1888,3578997148809330630676),(1890,70125113957525223174865049),(1892,66498890031626628634001540),(1893,1031445275377049801),(1894,1067478470241067140),(1896,70126146975193350909526149),(1898,572024229798092847),(1899,14646953510047129419780),(1901,990909029164441747),(1905,128657693253836),(1906,15705284821),(1907,7859263336088862007444),(1908,619044376919506660841263349906),(1909,140200686059696),(1910,572025880072536158),(1912,9076626847213796245663),(1913,572010484829044798),(1914,32040260867454665727688722),(1915,3837359656632179630088),(1916,1783494180103561313),(1917,436900845800652817),(1918,436899746289295377),(1919,999917328065290387),(1920,1058471270181019780),(1921,564567156693471053444235296900),(1922,9076870068535265927331),(1925,16980476109),(1927,995351048690933780),(1928,887266306565939270),(1929,117108861214852),(1930,454910297112125460),(1933,486445391383437348),(1934,563003285439946777),(1935,3837377684774920298501),(1938,3800421132487614603289),(1939,8449581680390569533588),(1942,900812295256481924),(1943,4381530368342877960579801465110664),(1944,6789217068525546537093),(1946,463926292661215268),(1947,9224435015574619676847),(1948,139103724937412),(1951,71335183677956398759051412),(1952,1062977070777917636),(1953,463901001746030614),(1954,4685936917165052977193),(1958,1787958191875989522),(1959,38388006913699795450445840),(1960,68726725288013),(1961,68726255525965),(1964,25993897577256564964868112),(1965,84023517546409379762479112),(1966,990909030104334517),(1967,170159296342097310288254824220715179458564),(1969,828761847171793028),(1970,139104127500492),(1971,2072826),(1972,121504558719084),(1974,572025878931537965),(1977,201763470950416),(1978,436871705521209361),(1979,572024230804963375),(1981,1031423832416870548),(1982,55528894341140),(1983,1148547112965374128),(1984,4612235513113774563373),(1985,8449599694786998206597),(1987,1062962223813861546),(1989,414377900465627161),(1990,220693975605084177),(1993,38387195193896963911598121),(1994,3837359656632314044433),(1995,8389582956),(1996,972894631594893445),(1997,130307497607341),(1999,391847256133115929),(2000,572025878663061566),(2003,54429986775078),(2004,9298059801251587727429),(2005,101167217803417),(2007,68726725288021),(2008,531454995149824019),(2009,14462540114705189806110),(2011,15905841277),(2013,4353679326865300561939),(2014,3837377660033761067016),(2015,571992890495311913),(2016,3726571092053426774041),(2017,117110941868213),(2018,292185285143130405016711774231),(2019,563006585048506404),(2020,463904850170945558),(2021,563005485268770889),(2023,100617461899412),(2024,117110136520741),(2027,218256615178244),(2030,21762361988639290457923588),(2032,3837386664484639416328),(2033,4538430527368699109414),(2035,74355727132375418844422291),(2036,824258248618221716),(2038,3726467505962992566307),(2039,1031441426817654949),(2041,12282405017),(2042,117110270763161),(2045,477897147441575260402257231925),(2046,1842001386934575125),(2048,1135035763789889620),(2049,53332622811168),(2050,8449599696438547783828),(2055,125357748199465),(2061,8560230603689764896913),(2070,866596112242180292797012377630),(2071,15053110669932885622814),(2073,17114833109),(2074,126458199982199),(2075,140204578652364),(2076,436884899660742664),(2078,819750800968704165),(2081,155996465025001866579073433604),(2084,283744370790965256),(2089,140203772854416),(2091,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c2d181a11005 0x1d145e7856b1772 0x297c2ea8a189007 0x200a503c7670e8a) (w 0x200e52f8891118a 0x28ca24dc49b1151 0x2d640ca820719ba 0xecc1da83b107c2)) (q (w 0x292457948c5956e 0xcd446283071976 0x2104346872b16ee 0x1ec30c8a5f0baa) (w 0x19c43a284c3156e 0x2d3421848c59202 0x168c4b58c4915d6 0x210429a868b0f3a))) (q (q (w 0x1d9c30c88c1120a 0x231473386a70e8a 0x2f3c2b885791576 0x1d9c448807b14be) (w 0x25f424d84e51006 0x126e486849b140e 0x297a272c67f1b39 0x126e03d849b1176)) (q (w 0x2632401cdb30c65 0xc1c1464497892e 0x38b431148bb8086 0x23164008d730c4e) (w 0x2aa4bec21d06c1 0x165c69d498d80b6 0x281e3a280750efa 0x334420287a503c5)))) (q (q (q (w 0x27cc74c868d0d1e 0x9fc13e88351436 0x25ec65d8989166a 0xed403a85d50a8e) (w 0xf8409d808f0766 0x2f3c2bc87451576 0x151e510824480eb 0x7645a08a3b1215)) (q (w 0x2e9439588a91302 0x242474c8d731502 0x34427384e316a2 0xeac3a280c70196) (w 0x15c43b383b3076a 0x399c19e8bcf0af2 0x2a32065ca07121a 0x2e44f988a91d32))) (q (q (w 0x32c03a81a10352 0xed426f812b1182 0x15c42b58e670766 0x281c4868bcf0af2) (w 0x391449c8a908197 0x151c51c40d1876a 0x34c62e8aab00ea 0x15e406880cb11ae)) (q (w 0xecc4868bcf0ae2 0x1a2c4f94075940e 0x1e7c2b8857905b6 0x32e3b38bcf1576) (w 0x68c0658a071219 0x1d41ec83db0126 0x120c3e440758e8a 0x1e143c48bdf0ed2))))) (q (q (q (q (w 0x3e341f040cb98d6 0xa7e14f8fec81a3 0x138e3b585710aa9 0x151e2bc86af0f11) (w 0x15566358e9913e6 0x19a347c6b50f11 0x7615e82bb003a 0x28a23d2c5790d1d)) (q (w 0xe3c1b149898ce2 0xdf6079837c940f 0x263250cc7491b9d 0xeac544498d95a6) (w 0x24044b98d109437 0x1bac48589d51c56 0x1ed43db87590de6 0x23ac48288310b46))) (q (q (w 0x388250dca1b0756 0x1e145ef80970ed2 0x15d42f28d0b18d6 0xeb41d78a21835a) (w 0x286e50d88eb120e 0x1ed43d985c520a5 0x21407e82f49467 0x1ed42d185c51a26)) (q (w 0x21c51942f58eba 0xeac03a836515ea 0x2412524ca1b0eba 0x6140c48d131512) (w 0x26344544a538756 0x1b40d089010172 0x275423b83e1084a 0x1bbc3758a191216)))) (q (q (q (w 0x1fc25e89050b46 0x2a243da87b31d76 0x1d7426f812b1466 0xeac5298a4905b2) (w 0x32c4164a499436 0x32e2ba8075077e 0xb6406581891c65 0x292448381ad1a16)) (q (w 0x1d44878a1b06ca 0x25cc2ca89a08197 0x17e43798972905b 0x1b2c3434a1b8f6e) (w 0xba4137848f0e22 0x12c42a185fd12e6 0x313c7c34a498b2a 0x165450d4a538da6))) (q (q (w 0x297e2e08a1b8962 0x241441885a31435 0x29ae475897514be 0x1ddc3bc8a5f08ed) (w 0x32c1d58a6a94df 0x2e40d08b6894d7 0xe3c52988a91182 0x3f41c583851636)) (q (w 0x286c2d185c51a26 0x25d4537890513aa 0x1ddc39684df0256 0x32c1d58a6f8e72) (w 0xb0c4834a8194d6 0x2a04065c0cb0eca 0x238a540c075121e 0x3c7447a4a8d8aaa)))))) (q (q (q (q (q (w 0x1bdc46b48f591aa 0x1bdc51088e09523 0x29ac47a83ad075e 0x31ac4c54a219502) (w 0x1b3433f8c6c94d7 0xb6449c8a8d117a 0x22f6635808705f2 0x12b44c68b2b1149)) (q (w 0xf840d0859500da 0x109423c88db117a 0x344c4728477030a 0x168c37786eb1432) (w 0x1ecc03f84bd11be 0x28cc75d8a890f6a 0x2a04510875d0756 0xa3c569848e88f3))) (q (q (w 0x3f41c583850752 0x168c2e287a71a26 0x1d7452f8a1b11be 0x1de43bb84770e72) (w 0xeac1ea812b08f2 0x340a147ca811442 0x262410b43a982fa 0x101417082d91192)) (q (w 0x20a44058833077e 0x18843e080071766 0xea455587830046 0xcd419b8579048a) (w 0x1d41a78bbd0e46 0xa3c0698a2106ca 0x85e78e8906800f 0x1d448780070195)))) (q (q (q (w 0x32e2ca8948800f 0x2432147c205050d 0x347744007800e 0x3f41c5827303de) (w 0x31c42a1898d1a26 0x1bbc23b859500da 0x1ecc75d85a30dd6 0x1fc0e484bd0f6a)) (q (w 0x142426f8a330102 0x19b414341ef8eba 0x23444a78301040a 0x2c6c5248a5316a6) (w 0xe2c4d1838f048e 0x1c6c19e8365070a 0x286c2d187a70b8a 0x1d743a4850909be))) (q (q (w 0x1ddc3bc84770e6a 0x12b65978f6688f3 0x1e003871b80ea 0x1e9e1b08c3d06b9) (w 0x1b5652886d514b5 0x20ce3d28c6b1271 0x11dc45ec5951a2d 0x2692464c7b10dd6)) (q (w 0x359423b4989800e 0x1ec437588bd13aa 0xf3a4eac75b0b82 0x396c4ea8a8905ee) (w 0x262448383db0342 0xf3e00383d5120a 0x22f24a4c9a51291 0x241c2e083db0342))))) (q (q (q (q (w 0xf3c4ba89a5120a 0x1c1ed49d5800e 0x12c405287109443 0x11dc3c186a7117a) (w 0x3aec52f90369493 0x3182528c75b1512 0x20c41b685b705ae 0x6b44758a538212)) (q (w 0xf6463581a30352 0x2754003807507b6 0x260e342898294bf 0x6a40d685b511f9) (w 0xf6419c82d70346 0x344c5b9836d07b6 0x297c47d8109000e 0x1b464045b593aa))) (q (q (w 0x1af411f406d8b2a 0x38415583610d4a 0x1d0426e8009001a 0x7240368476847f) (w 0x29bc3d98a330dd6 0x13763ae8ebb0b8a 0x2f924eacde70171 0x3aec26e87b71436)) (q (w 0x170448244dd8eba 0x23243b287849437 0x25cc4d0856b0b0a 0x28ce1e5875d17d2) (w 0x23262c290371191 0x2fa44b9882d1342 0x1d7426e83cb1436 0x286e238806c89bb)))) (q (q (q (w 0x1c62270c4e11165 0xb4c58f806b12ea 0x15544a28cf70d9a 0x68c17c82ff1196) (w 0xf6c1ec8d4b187e 0x137449d84e1000e 0x1b45f244dd9312 0xcf417a87b300fe)) (q (w 0x684537875d1d76 0x113a036c00707b6 0x1a6c11f8a1d1306 0x301c7bf812d1066) (w 0x12f423b8d130e22 0x168c2de87ab0f5e 0xf2c5198be91436 0xcf426f806d079a))) (q (q (w 0xf6c0d181a10a12 0x1d7400383d905f2 0x8fe3b489f280db 0x2d1c3c287890906) (w 0x31ac26f80b90ad6 0x6a403684e105fe 0xf6c1ec81a10346 0x1c095898909ba)) (q (w 0x29d445c406d8b6a 0x20b446442f59346 0xf2c5f489730172 0x25242e0875d14a2) (w 0x113e00384df0256 0x7be19e847903dd 0x12f42c28c0708ed 0xf345f48a1b0172))))))) (q (q (q (q (q (q (w 0xbe418088d103de 0x137c1ed83d90342 0x4ac1b2833d05ea 0xbd42278941000e) (w 0x1b44a4833d06ca 0x2922036c0070b6a 0x1d943bc87770f52 0x7be2e08a51079e)) (q (w 0xbd6365867f0e15 0x7ba1e7c1870b6d 0x1bdc47941ef8a12 0x3e7c47c444f91be) (w 0x15ac7c5447991ca 0x168c5e185f711aa 0x137626184251432 0x137446d8f9f11dd))) (q (q (w 0x113c51081a108f2 0x137c0958543206a 0x393c47b4479800e 0x6a452988d511de) (w 0xf6c1ec8c6b0346 0x10bc22784791792 0x1754003807503de 0x238437b88f483df)) (q (w 0x301c2de8476889f 0xfcc45f8d11093e 0x311c55588330ad6 0xbe454888d501a6) (w 0xf6c1ec81a10346 0x113a23cc007096e 0x11e40f7444f9312 0x1e0a0f7c06d089e)))) (q (q (q (w 0x180430387851872 0x25ea227cc6b0e3e 0x396a23cc7cb1802 0x14ac39b84d717ca) (w 0x12c423c82d51562 0x15e44d085f9133e 0x1d74623856b0ae2 0x6841ec85c10862)) (q (w 0x68c00383db0352 0x37f216ac00707b6 0x68c0d48e7b07f6 0x1c9c19a83db155a) (w 0x248c62e83d90cca 0x15400382d5127e 0x2864397890a85ab 0x15ac0d085f70b46))) (q (q (w 0x150c0038c4707b6 0x137c09582d50a12 0x116c38a42d591ae 0x8c3108dae88b7) (w 0xcdc1228aab0f06 0x15e462e8723066a 0x235c0698435188e 0x22f481b42d585aa)) (q (w 0x1bbc2e083891596 0x4b42d18d128713 0x2d1c2b58a1d0bee 0x237c5e488e307f2) (w 0x6841c48543085e 0xf6c46d84df0256 0x26145154389800e 0x1e0038389096e))))) (q (q (q (q (w 0x18843538b4d1211 0x914555878303e6 0x1c0698c5d0e46 0x1e0f7806d05aa) (w 0x1c4c4821711c1 0x16c230400780da 0x1e003890c80db 0x1a0f7c7571785)) (q (w 0x12ec59340078e36 0x1c03a890e842f 0x1d6216890a800f 0xb562b9856d0b3d) (w 0x1b5a1c4c595120d 0x84c73a442d871e 0x127e1078f1a88c3 0x13761a780c90925))) (q (q (w 0x1372270c7710f15 0x1dac70a44dd910a 0x87c14a4571908a 0x167e30784768b2b) (w 0x2a722dad0571831 0xd1462946d78d0a 0x1c6e4f388a28ddf 0xf841828e431349)) (q (w 0x1c4814771835a 0xeb417e83d88f17 0x13741068e008f53 0x1eae1d78d2089bb) (w 0xaf2416cf730dcd 0x5f48244487890e 0xcf41c683829067 0x109433286469167)))) (q (q (q (w 0x61c43548bd8e92 0x232607b8282917f 0x3a465c7771b81 0x26ac57348d1940a) (w 0xcf41c78f3091c3 0x3a6472288cc91cb 0x23e601a836091eb 0x81449dc6b11605)) (q (w 0x3cbc0ab493f8cda 0x1e1423f823e928b 0x17840c485e50f12 0x1a044bb423f835a) (w 0xc3e130830e9293 0x32824b9ce451c29 0x25de288850f021a 0x260e23884750db9))) (q (q (w 0x134c7a08b530ffd 0x14524c2c40f0e76 0x7cc1aa4989939a 0x1e242bb8844933f) (w 0x21024d1ce451343 0x1e0c3c28485181e 0x286e3358dfa939b 0x2f02510c5ab0a29)) (q (w 0x1d7c2688741067e 0x1e7c42183d89467 0x210e3b387451772 0x2562524c4bb0e25) (w 0xb9471849598ed2 0x9447e4866306e6 0x28a63348a2894a3 0x1c9431288cf0c4d)))))) (q (q (q (q (q (w 0x1f0441c84290a26 0x33c1b9824904a2 0x19b41048b7f0192 0x1412529c1090e96) (w 0x6ac09c4a5f9ed2 0x168c71e4a6f808a 0x94e13d825294eb 0x22ac48d899b1231)) (q (w 0x103c4cf863684f7 0x1543a488de9237 0x1a0c5728a34933f 0x6140884a35970e) (w 0x1f12088c37306de 0x1112540c01b015e 0x1f8425187c10082 0x149a544cf9513e6))) (q (q (w 0x2d7208bc4d9022e 0x171c0124a8d8ac6 0x15426b852115b2 0x1e946358844804b) (w 0x35424984d79c8a 0x183459647a5956e 0x2a562a6872a9523 0x29aa54ec6b11bf5)) (q (w 0x3245594a6b956e 0x232e3ac88ca9547 0xdcc172810b1511 0x1c9c30486071f4e) (w 0x22f45dd86490b5a 0x1d2412884250502 0x9447ac42818ce2 0x19fc54f4a89937e)))) (q (q (q (w 0x141422b845a953f 0x25c14644578a02 0x116e0d580430bca 0x652556c4611c01) (w 0xa1c146817d05c2 0x30a43c1419587b2 0x129c2ef4ab38f0a 0x1ac16483209597)) (q (w 0x381a164cb6f010a 0xf0c2f34ad98d62 0x26fa575c3f107d6 0x1a9c62a4b1f85ae) (w 0x178a596c56b1657 0x168c25087091812 0x1bcc38687110f6e 0x2c4a59dc3ed136a))) (q (q (w 0x1e025a9c6b1040a 0x285a5acc76b0ade 0xeac1b84a178682 0x2d863588b3296bb) (w 0x410a5bbc0ed06c1 0xf840c2808f002e 0x6b409a813b07b6 0x2ebe1a7833506aa)) (q (w 0x1086207853d0841 0x14a259dc3231675 0x13744b94529819e 0x245e02a891692e7) (w 0x2ec626885310a01 0x3b422cac2610b29 0x19b45814bbd80a2 0x21125e0c2090d62))))) (q (q (q (q (w 0xe7c14e4bc388c2 0x8c1aa429d80ba 0x12ca555c0d51556 0x6541f044b38a7a) (w 0x1e963d2834e97cb 0x126a05ec0bd1519 0x1ce43c7449b800e 0x303e05785109813)) (q (w 0x306608281a50269 0x24d2614c0cf1b15 0x2c7c14449358356 0x2c7e024896715fa) (w 0xa2261cc04918dd 0xf6a61ec287011e 0xc6c1d24c4582f6 0x1c52623c3ed07d6))) (q (q (w 0x1c2a629c3290d02 0x19cc4854c598d7a 0x10c631d84308ce7 0x10ca37dc63b0df5) (w 0x183448544338c76 0x184e309890a8c1b 0x242a328c6511215 0x194c48546578cae)) (q (w 0x196e32d890a8ca7 0x9ca13ac63b04e9 0x18ec4db42738c76 0x19e633c890a936f) (w 0x242a33ac6751215 0x18ec34347618ec2 0x19f633e890a8d0f 0x242a33bc6771215)))) (q (q (q (w 0x1d7c485467b8cf6 0x1d663ac890a8ebf 0x242a134c2691215 0x1ba448546158c2a) (w 0x1bd637a890a8dd3 0x242a37cc6f91215 0x9b448546f18de2 0x98e131890a84db)) (q (w 0x242a133c2671215 0x291c485426f84de 0x2b9e573890a948f 0x272a515ca2b1215) (w 0x331448549cb8c76 0x31866ac890a98bf 0x242a61bcc371215 0x2f244854c63998e))) (q (q (w 0x31b679c890a9793 0x242a525ca4b1215 0x39b44854b4d969a 0x31c6737890a98df) (w 0x242a63fcddf1215 0x2e344854a5b94b6 0x3206658890a971b 0x242a0afc15f1215)) (q (w 0x3aa44854c839d72 0x1036206890a990b 0x242a564cac91215 0x2dd4485496992d2) (w 0x27b64f6890a96eb 0x242a224c4491215 0x249448549e593ca 0x195632a890a924b)))))))) (q (q (q (q (q (q (q (w 0x242a0a1c1431215 0x4fc4854a019402 0x1136226890a827f 0x242a644cd9b1215) (w 0x2d0448549ad935a 0x2cfe59f890a9683 0x242a4f4c9e91215 0xc544854c8b9e0a)) (q (w 0x2b6e56d890a862b 0x242a616cc2d1215 0x1b544854c8d9d06 0x2386470890a8dab) (w 0x242a13dc63b04f5 0x28cc485463b9196 0x242e548890a9197 0xfc24b9c76712e5))) (q (q (w 0x9a432b4a338732 0x1b2548c67b0ec2 0x3d7a036c6850976 0x30a43b58c8f83fe) (w 0x2a943c28789069a 0x326e74c8aa31d22 0x1782653c52f0a41 0x3902655c5af199e)) (q (w 0x109c6794cad84c6 0x32d61028b329963 0x1d0265bc2e904e1 0x3f7265ec4d10ebe) (w 0x2bfc7de82d9011e 0x1541b98c1d030a 0x2bb257fc2510666 0x6361f582e9031a)))) (q (q (q (w 0x2ec25cac0451729 0x3546b94cbf81e2 0x311410d4cc3918e 0xf8410081948437) (w 0x46608c8380832b 0x13403387db0fa5 0x1f4e1ca8cca80cf 0x2e7a622cbe707dd)) (q (w 0x2e7e3e983e90782 0x1e325bcce8d16f1 0x26463688c7d1322 0x291a51ac53d1469) (w 0x19ec7204a478a5e 0x331e56e87b0998b 0x2d8a04fc531013d 0x18da5b1c391067a))) (q (q (w 0x1d408b4cc98e76 0x2dde1198b769997 0x6ee5cf81bb158d 0x11325cfc19d07d5) (w 0x1eca666c8e101ca 0x1412667c75915ba 0x13c62078d3f09e2 0x140a668c611001d)) (q (w 0x10cc00784d101be 0x2e1c259821f0462 0x70c1f744b3881e 0xb943734b87873e) (w 0x335e0f98b8299ab 0x2c0a66cce8f1379 0x336e358820f0cbe 0x27ba226c53d0899))))) (q (q (q (q (w 0xe641af41cd839a 0x28fa4f7c33f043a 0x10c3e54cdd8cfe 0x210a66fcd370516) (w 0x183454f4ce58762 0x33a61a28fe699cf 0xdc2676c6851d89 0x1545c1834f0436)) (q (w 0x2c6c14b421b8666 0x2c6e04e80a3059a 0x18da677c39b116d 0x1cf420c886f1382) (w 0x2bf421c8c9e9383 0x103c29e8a1e95fb 0x2bf657e8a3a99e7 0x24c4108a390619))) (q (q (w 0x2f0e5e1884099ef 0x15bc2bb8ad71271 0x1e6c2f04cff979e 0x268674c89a09a03) (w 0x16e2681c76b047d 0xddc32581390a1a 0xc2c3738077011e 0x21a4412887f03ae)) (q (w 0x262c5c584dd1c02 0x15bc2b887c908de 0xf844d282d90aee 0x1545d780cf1546) (w 0x1374420464b835a 0x39fc64d876b08fe 0x192c3c487850bca 0x192e0d683e1134a)))) (q (q (q (w 0x209673f85771c25 0x351264dc1090a29 0x1d432b4d058ce2 0x14e44834d118ebe) (w 0x163e2c789068a73 0x241a29dc53b120d 0x72448345978b2e 0x7160e289068393)) (q (w 0x241a2c8c591120d 0x163448345938b26 0x12c625889068b1b 0x241a2e0c5c1120d) (w 0x16fc48345bd8b7a 0x17162e289068b7f 0x241a2e1c5c3120d 0x17ac48345e98bd2))) (q (q (w 0x12de25b89068bd7 0x241a25cc4b9120d 0x17c448344bd897a 0x17be2f789068be3) (w 0x241a29fc53f120d 0x14d448345338a66 0x14b629689068a6b 0x241a0e8c1d1120d)) (q (w 0x160c48345818b02 0x16162c289068b07 0x241a2ddc5bb120d 0x6f448341bf837e) (w 0x6e60dc8906837b 0x241a0e9c1d3120d 0x17f448341cf839e 0x17ce2f989068bfb)))))) (q (q (q (q (q (w 0x241a2fbc5f7120d 0x17d448345f98bf2 0x17ee2fd89068beb 0x17322e8c5d50ba1) (w 0x17542e745cd8baa 0x12fe2ea84be8b9f 0x16822a2c5d50a89 0x17542a045a18baa)) (q (w 0x17563408a9a8a83 0x2baa17ac4af05e9 0x14dc66549078726 0x7361cf81cc9537) (w 0x28824c6c07f1319 0x1d4c3e6474f8e9e 0x6ee1ca81ba9443 0x60a259c53d0965))) (q (q (w 0x11c42da41838ea2 0x2bae3348c388b6b 0x3fea59bc17d166d 0xf546b54c3987aa) (w 0x25de3ab89769997 0x31024d8c74d1361 0x1d545284c418eaa 0x14fc0e885fc8eab)) (q (w 0x2b1c378871294a3 0x163c3c74d17810a 0x118c24584769a3b 0x12dc38a446388ca) (w 0x17ac5cf85d29a3f 0x29c2f945eb8b06 0x1d46534b9f8bee 0x333629c8ccc9a43)))) (q (q (q (w 0x1d4638864d08bd 0x349625b85390b76 0x1d463885590c99 0x34be2978c2d0ebe) (w 0x117a06ec22f01b9 0x224269dc0750a66 0x159c3a04d3f800e 0x157c2b045658aca)) (q (w 0x1c9c1b488bc8abf 0x1c9c1b486468ac3 0x6ee0dd87d286d3 0x29ca3e9c49b1205) (w 0x2f9a6a2c6c91e16 0x2d2c2174d4d83a6 0x8ea6a7cc8904d2 0x17f26aac009001a))) (q (q (w 0x7941394d598962 0x9ce3e988fe83cb 0xc4a465cc2d1195 0xbe462783d90b8a) (w 0x30b60788a588627 0x100c6b0c8351089 0x1d7c2688d209acb 0x331e3ac8cc69a43)) (q (w 0x21a262cc6e918b1 0x1d843a0483d907a 0x19e46924d6b867a 0x13443af8075194e) (w 0x16342c08476994f 0x103c7658ad11a4b 0x134c2c0895a9adf 0xdd642583749ae3))))) (q (q (q (q (w 0x345e0e981bf1a2d 0x17f42328bed1d61 0x14cc03a8d171a76 0x21025f6c4b70cf2) (w 0x1b9269dc4850d16 0x2cc1a74d7990f6 0x118430e83370e56 0x2b4c3894d8b80aa)) (q (w 0x347e3428d1e9b1f 0x31126cdc5850bf1 0xfb2622c4bd0be2 0xbec6284daf9cc6) (w 0x2bac5148c790406 0x2baa628c2510092 0x12f42fd4db383e6 0x36e625b84649b6f))) (q (q (w 0x8bc33b89f71615 0x74c04249f78c1a 0x313c38841bf837e 0x36ee3a28bb89617) (w 0x36fe3af80750ab1 0x35aa509ca13001d 0x37063128ac30bfe 0x375a167c853059d)) (q (w 0xc7c59348538942 0x19ec18f8294964f 0x3716113838f04d2 0x241a6e5ce6307d5) (w 0x26c26e8cbe703a6 0x2f9c1f44dd78b56 0x377e78584769bb7 0x378612385ff0cb5)))) (q (q (q (w 0x3d426f1c5bd198d 0x122c3854de7983e 0xe2423b448b8c62 0x285424e800e9bd3) (w 0xba4576449d944e 0x2ef44fb815b1d02 0x18d40158033073a 0xba63068677045e)) (q (w 0x21224ec39b0939 0x17145854a158392 0x36c2576c6eb1aea 0x12f45f44deb8cca) (w 0xeb41ec4be98f66 0x38343e582ff1be3 0x83c73b4df99b22 0xd343d28bc29bff))) (q (q (w 0x1e2455287690906 0x2adc635878517be 0x206e55b881a9c0b 0xd5206ec39d01b9) (w 0x212704c0230042 0x45406d8659140a 0xa6418b82748cb3 0x2c0288bbd16c6)) (q (w 0x359a14cc22f073a 0x9a46374a0590ae 0x3bc44b44d678cf6 0x119a705c33d04d2) (w 0x20b2233c685096e 0x2abc0c382e3156a 0x27745ed8b070c86 0x2ad6212860107f2))))))) (q (q (q (q (q (q (w 0x212a707ccfb06c5 0x3dc5034e13845e 0x1a343458dea9c3b 0x38963418a3e9c43) (w 0x2b3a648c20b1921 0xce461a4e278a62 0x30d63e28d7303f2 0xdbc08082490f81)) (q (w 0x32c2716cd471532 0x4143e58b811076 0x33c51b4cb18212 0x12c420e4e2f840e) (w 0x39dc6e68570883b 0x373658186a9069a 0xfa263dc7c918f5 0x37461c983291ba2))) (q (q (w 0x86a693c3071a4d 0x16ac1bb4e318762 0x38de0e883ee9c67 0x2a62d58e330151) (w 0x38f622384811045 0x143c214883b1af1 0x29fc3d187210eda 0x2542ef4d798b56)) (q (w 0x22404585e29c7f 0x35e472b8e3c9c93 0x1b7c2118e410cba 0x190403c85df048e) (w 0xdbc17187210a1e 0x1db44ae810d1552 0x1d2c53f876f0f46 0xc12d4d798b56)))) (q (q (q (w 0x1204223837f0096 0x25dc6e387d11026 0x177c6bc87df00fa 0x190472080790cba) (w 0x143c12382e30846 0x1dbc3b686df06de 0x2aa4086810b0e42 0x1d2c4ae8a7f0f46)) (q (w 0x56a025cc330b56 0x2e1a03cc05d0a7a 0x22a444888ff0652 0x12c53fc3b10756) (w 0x1c7c31f8c869553 0x254e7e289528c7f 0x16ac392863f0a1d 0x254e4a98372970f))) (q (q (w 0xd9e39483670a21 0x9443338b8712a6 0x16ac3a58aa91867 0x19046434aa98096) (w 0x144428a83730e42 0x1d2c554810906ce 0x22d2554c04b0b56 0x1a2c31286730cf6)) (q (w 0x96c0eb865d0dca 0x21fc40987251af3 0xedc1dc893500fa 0x1c8464386df1c82) (w 0xdcc1238aa90a22 0x1454211804b06ce 0x371e2d581090e96 0x1a5434582bf0619))))) (q (q (q (q (w 0x7c00d86e5051a 0x371c0248e39162e 0x21fc36f8e410cba 0x1f41238c87103a) (w 0x132c2118ca10fbe 0x145449a83730e42 0x1d2c08483670a22 0xedc1dc83b10b56)) (q (w 0x178200dcaa90096 0x2c5e0d882bf8afe 0xa347198d071092 0xee41d885ab06fe) (w 0x2ff21bfc04b076e 0xdfa5fec5ab1c66 0x321c65086e508d6 0x145439084cb0992))) (q (q (w 0x1df41b58d130a22 0x1f443f801b1552 0xee42d5874b17fa 0x178a1bfc04b076e) (w 0x16ac6e3c43b0362 0x78c34a86e49c7b 0x143c3908725190e 0x21fc02087c11c7a)) (q (w 0x2c5a020c5ab00fa 0x78e64386e508d6 0x2c5e6e78bbb0e42 0x42c0208ca112ee) (w 0x21fc1bf83730512 0x2ff4683807d1092 0x1df41db83b90762 0x12c1b3801b1552)))) (q (q (q (w 0x1f02020c74b0b56 0x9fc186820318f2 0x132c1b5852306ff 0x16ac65089770e9e) (w 0x20743e88d070762 0x148e1dc83b70fbe 0x1c8426184c903c5 0x1f443f88490b56)) (q (w 0xdfc6e3828a83c7 0x1444287810b06d6 0x1f7c40e852303c6 0xedc1dc83b11a0e) (w 0x15fc2ef41e38b56 0xdfc04a82be86ff 0x20ec43d86e508d6 0x1f040118ef70852))) (q (q (w 0x2602291ce571092 0x3bdc23588630046 0x21e421486e51596 0x132464385231072) (w 0x144428a87210996 0x395c1b582491a26 0x12c1db81e30152 0x1d2c00d8aa90efa)) (q (w 0x1a2c37240238b56 0x8e011804083c7 0x2424020c60d0c65 0xa140f982bd1a1e) (w 0x20ec214874f06d6 0x178c1bf808910be 0x1974554877d0096 0x395c71986710cda)))))) (q (q (q (q (q (w 0x23321bfc4c30b56 0x343c020866d18fa 0xaf4291c66d0cba 0x36d4720481d83e6) (w 0x2072431c24706d6 0x25404585e10ad6 0x222c34a868b06fe 0x1b7c43182850f32)) (q (w 0x1d2c0258aa90cba 0x22e2d58e571c66 0x148c40e81f50541 0x15ac242881706ff) (w 0x1b9404485df10f2 0x22c2359003094a 0x218c14281f3076e 0x12c554865d0dbe))) (q (q (w 0x16ac72b8e330e96 0x1a4430588388117 0x143c395842903b6 0x11ac264808a88d7) (w 0x1b7c3cc8863050a 0x197402583671552 0x38cc01186710cda 0x22e3a585ab1cae)) (q (w 0x177c2b5848506fd 0x215c80184a50112 0xa1441c81f3102e 0x1444287836b0852) (w 0x321c390876f0eda 0x16ac7198e570116 0x1d2c554804b076e 0x2c5a045c0230ce2)))) (q (q (q (w 0x32844bb884910fe 0x19c40458d0700fa 0xec42d5874b0046 0x1df402583b70772) (w 0x29fa011c01b1552 0x6e02580230036 0x2222011ce3f0bc1 0x22e4fc88930732)) (q (w 0x130c2748c3b12ed 0x34543c642858046 0x16ac3a58c3286ff 0x8c650446b8096) (w 0xd9c56281411432 0x16ac3a584c30aea 0x1d9c02583b70772 0x4245d489f28283))) (q (q (w 0x177c34581b10946 0x1d2c62a85e10046 0xedc1dc83b10b56 0x3bb448644a58096) (w 0x143e00d85ab0e96 0x148e02583b111fd 0x130451089950e55 0x15ac2b785770a02)) (q (w 0xd9c3cc83b7094a 0x24343a585ab0096 0x1514287801b01ee 0x10d428485230736) (w 0x111c0108e388c17 0x14441b985dd0996 0x42409b8139126a 0x225c25286710092))))) (q (q (q (q (w 0x6c1dc8937115e 0x1d2c2d5804b06ce 0x227c2ba82848bbb 0x182c2ee883113ba) (w 0x16ac3a5839b0732 0x143c00d804b076e 0x15d4481460b8a46 0x2972287c50f094a)) (q (w 0x344c44f80fd0386 0x16ac28789371062 0x150430585230036 0x227a291c4350a12) (w 0x3db240ec8310aea 0x141448488c10ad6 0x278c5c282390466 0x33e4486873f067e))) (q (q (w 0x148c5b289e701ee 0x177a291c60b0036 0x28645a3860b886e 0x18f4320895290c7) (w 0xedc1dc8ca1170e 0x145431ec5ab06ce 0x23362d58109126a 0x215c4a9c68b0f05)) (q (w 0xdcc32084291072 0x1a446c2842892ef 0x142c31fc72b0c7e 0x8c2bb856f12ee) (w 0x1d9c46b85230c7a 0x16ac776804b06ce 0xe6c448450b8e96 0x1d2c77688cd11fe)))) (q (q (q (w 0x6c46b8523121a 0x18f62d5804b0762 0x14f439f8f9913c5 0x1a46481890116ca) (w 0x2244084850b0e9d 0x6c486863d0d22 0x2432291c8d70a46 0x148c00d8a190a16)) (q (w 0x1a24372450b8b56 0x94c09b4523a002 0x148c28080c7146e 0x233432084350a8a) (w 0x1c84409887f190e 0x145449b807d0982 0x20c449a8b110a22 0x16ac284889f0212))) (q (q (w 0x6c02583b70772 0x1f02291c50b0e96 0x233409b8d07007e 0x16ac28884cb126a) (w 0x18f40eb8b108c7b 0x31c51b88910212 0x1d2c2d58eed0096 0x380a31ec50b0a46)) (q (w 0x10d425284c10a8a 0x142408488cd0a22 0x16ac2918eed0096 0x112a252c63d0e96) (w 0x2242225c42308a2 0x218c0a04451894a 0x148c00d85ab103a 0x9dc6bc8e40894b))))))))) (q (q (q (q (q (q (q (q (w 0x108c320881310fe 0x1f42ee82470e4a 0x233458885110a2a 0x129444b8109126a) (w 0x148c77686df08a2 0x12c1db83b90b56 0x2a3a228c50b0e96 0x50448144a5873e)) (q (w 0x1e6431f41418a1e 0x11ac25288b88a1f 0x50448e81c30756 0x114400d804b0762) (w 0x321c44e883888d7 0x321a287c50f0852 0x2a2291c76d01fe 0x27cc25288b90ce2))) (q (q (w 0xeac2b9856d0a1e 0x130c29185ab1432 0xdac0e1846b050a 0x50448e89371a26) (w 0xedc1dc83b10b56 0xccc3a5801b0096 0x2432054c4510a16 0x2cc607401b8036)) (q (w 0x1a2c5d287f301b2 0xd341a78abb003e 0xedc16085770ade 0x3bb402583b10772) (w 0x4ac05484df0036 0x16ac285833308a2 0x12dc385401b8e96 0x2a629f8b7a8097)))) (q (q (q (w 0x5063c18483080d 0x5c2142c4b10bf1 0x12dc2fe436b8ac6 0x150a235c53908a3) (w 0x142e2fc85f7096e 0x143e30a82631a21 0x1f2a291c2d712f5 0x17ea2eec30505fa)) (q (w 0x126a25cc1cf0972 0x351403d463d89be 0x18fe00384df165e 0x135a345c5751c09) (w 0x6f404246919036 0x1a0c278474f839e 0x37346c58e1489e3 0x19ac2bb87830d52))) (q (q (w 0x1d1c6bb481b8f0a 0x218e2128665103b 0x46244ecdd71209 0x212c15741198786) (w 0x316c2ca82e7063e 0xe5c1a18261043e 0x8a602882288b2b 0x23361cb811d06f5)) (q (w 0x22f458386090f79 0x13641328658926b 0x25de1a2839714ca 0x19624cac2e31835) (w 0x3a26cc39709b2 0x356c13284d915e2 0x1d8c08e8a3d067a 0x231c16a4659872e))))) (q (q (q (q (w 0x24641fc841b06a6 0xa6c0f982310cba 0x255c19882eb0526 0x2040418265145e) (w 0x14c44888913119a 0x5440ab85350a6e 0x4741cb801100a2 0x369432c88d90ec6)) (q (w 0x2d2c13284d886a7 0x47451e8353001e 0x36c1a9c3970ec6 0x28f41a98743120a) (w 0x24141cb8763023a 0x1bbc51e8a6c86a7 0xe5c1c082650ec6 0x31221c0c905023a))) (q (q (w 0x9a4042819d0862 0x15c5438a6504ca 0xe5c0ac8eb500ba 0x106e1c08905023a) (w 0x6841d583db06a5 0x2cfa20dc3810836 0x1ec48744d9867a 0xf2c17582930462)) (q (w 0xd4c1cb812b04ca 0x14420d85310702 0x4741cb837b120a 0xe5c51e800f120a) (w 0xa4e482811d0ec6 0xa4e14989771209 0xd6036803513f5 0xbae02e853f1b71)))) (q (q (q (w 0x33b21a9c8571c75 0x1a14175437b863e 0x2f9c2f38bbe85d7 0x15a21c0c3930786) (w 0x168c2fd41938326 0x196625d898c8837 0x1f9a377c1bf07dd 0x27723a1c0b70212)) (q (w 0x41c71d441b8836 0x2e642898a2110ae 0xfcc51d48c7884a 0x3334219805e919b) (w 0x3892489c4b70a72 0x19f428749578c22 0x3b5428f87a28a1f 0x147e371824f0766))) (q (q (w 0x124183883315e9 0x26546f5497785b2 0x3824467498d960e 0x39dc6fd8335066e) (w 0xcd472348cf869a 0x9624cacaa31836 0x279e321864705c6 0x27ee17282db07b1)) (q (w 0x1b9a517c52d1b91 0xb841ec49fb93f6 0x28f630086451cf6 0x2f2a526c5971499) (w 0x11fc2234a5d8686 0x16442354a658906 0x19f41c04a6d9cc6 0x6341f4438184d2)))))) (q (q (q (q (q (w 0x19f63388cf4831b 0xfc253fc57919c5 0xcec6c14aa99cc6 0x1d2c33389d6958b) (w 0x2b2e19d8fba93af 0x5600a801f0511 0x317a578cb491189 0x1dac4224b1785f2)) (q (w 0x3ac2804b3f8ed2 0x28825a4c53109a2 0x23e420f4b4b8b46 0x1ecc0ce85cc91f3) (w 0x141444188f896cb 0x1cac2a6878491f3 0x94e73e825296f7 0x110a5d4c0f70a01))) (q (q (w 0xce43e28ef5007e 0x20ec7d8836f0856 0x1e7c42282e30dc6 0x6c64b83b70b4e) (w 0x2a4a5dfc66b0e96 0x1ea607c4d10a62 0x6409d4c33800e 0x62a00cc4030042)) (q (w 0x100e08281830b5e 0xa7a61dc3d70435 0x1f2c40b87c108c2 0x2c444e981850fc2) (w 0xebc1b8429f8666 0x31f61d687f098bf 0x35c207fc69301fd 0x14b428046938a72)))) (q (q (q (w 0x2a544224ca189a2 0xd345e78d8b0c3a 0x1d9c55d86a90d5e 0x2dae6648b6a99c7) (w 0x332650786850e19 0x7e41b98c3d1961 0x38b43e08d4705ca 0x327c7d884271072)) (q (w 0x19b43a582510cc6 0x30541b3837299eb 0x1354268812886cf 0x14fc0e8815a982b) (w 0x6941dc84029a1f 0xd741a088a28807 0x228e13b8399174e 0x3a52688c4d10a89))) (q (q (w 0x3c3c3c94d1581a6 0x13544b689c69ab7 0x365a6b8c50510de 0x35144844d798b3a) (w 0x29763b18a5c9b07 0x141a6c2c59d1571 0x2292688c5051a22 0x87c4ab4db59336)) (q (w 0x1dd4326850492af 0x55a6dcc7370ee6 0x12fa6e3c1551e5a 0x12dc20e48c39186) (w 0x28560dc8a14883b 0x124c391820d0699 0x35d24d1c9a30f06 0x215a5b2c6eb16ca))))) (q (q (q (q (w 0x1b9c41688790b52 0x327432182e3192e 0xb8412c4dc98c02 0x189c15b83e09b9b) (w 0x380e300866b0c46 0x13a24a5c2e51295 0x40cc4504c439886 0x2232450c89f112e)) (q (w 0xf6270ec8971c3a 0x1d1c3f08e259296 0x3872716c1af034e 0x2d7c4574e1d8526) (w 0x38ee45c88b11112 0x5144868b5f0279 0x223c4f588a0827b 0x4f671d8e1d027a))) (q (q (w 0x2eea0a2c56d09d1 0x13340a2813d084a 0x6b471688570f82 0x1ac435586b31c06) (w 0x83c10881fd056e 0x189c31181f3040a 0x1336300866b0e8e 0x15fc1ee8efd1bed)) (q (w 0x21e443088e90dce 0xf7642b87c9174a 0x257c1f081af1ba9 0x3fc05a85128adb) (w 0x7f42b68c1b0996 0x1aac34a8ac3057a 0xff41fb83f907ba 0x190c1718bbb099a)))) (q (q (q (w 0x19ac5838601084a 0x61c3e6456d8e8e 0x132c03e87cd8a26 0xb8c4f38c1b1026) (w 0x22863a384250c86 0x1f046a384cb01fd 0x22844af85db0fc2 0x109432182e31776)) (q (w 0x23a415f44cb8e8e 0x1f245d285a510c2 0x132c0eb8ac30d56 0xfdc1fc856d060a) (w 0xb8c5dd84cd07fa 0x2c1c30084250c86 0x3bca15fc7470cd6 0x23a4373857f1a02))) (q (q (w 0x1f245d2887910c2 0xb1415f44cb90ae 0x13341fb83f90996 0x109432182e31776) (w 0x1d1c3358b070c02 0x7f440889e6857f 0x1ac428c8ac31342 0x2eec17182bf03d2)) (q (w 0x1d1c2128b070c86 0x13341fb86010cd6 0x2d6447a8a0483d3 0xacc30c86b1148a) (w 0x15fc06b89f2857f 0x21e443083050dce 0x35e42b87c907ba 0x178c1eec18907b5))))))) (q (q (q (q (q (q (w 0x69c6c889e7086e 0x395c04c44cb8e8e 0x392418281af094e 0x219426585b90fc2) (w 0x2dc07f44cb901e 0x10dc4f38d471532 0x16e42f085df07ae 0x1fa43e5886d1022)) (q (w 0x15b677e87c10dc2 0x15b40d383dd0bc1 0x21242bf8efd003a 0x2b0c0fe84cb0fb6) (w 0x1a5437081e907fa 0xfe41fb82bf01ae 0x1d1c3358601099a 0xafc1fc80d70d56))) (q (q (w 0x1f8206bc4cd07ee 0x279a1eec1a7035e 0x6241d785e3086e 0x15b62a585e28997) (w 0x1b9a253cefd094e 0x32722d2c87b1976 0x153421b872b03be 0x132c2f085e30a9e)) (q (w 0x1d1c33586010b52 0x32740ef89e68997 0x178c2a684370e56 0x1e6c3cc83b10bc2) (w 0x169440884cb105a 0x19ac253846d0c02 0x129e26683db0e8e 0x1cac64e854d0c15)))) (q (q (q (w 0x29ec15c81e103ba 0x83c09e41dd8c02 0x1e841eb81dd03e6 0x375440b85a70ede) (w 0x6bc0d683dd105a 0x35c23684a7034e 0xafc0f483fd07f2 0x35e3a384cd07ee)) (q (w 0xf746ea881714f5 0x10f46e485e3034e 0x31dc320824b008e 0x8141628301050e) (w 0xfdc335874701ae 0x36f206bc4cd07fa 0x153c2ef41dd8b4e 0x351c12c41e18aa6))) (q (q (w 0x15342ef42bf83be 0x23a481744a78aa2 0x15fc2f285df034e 0x78442b87690eda) (w 0x342c09e41e19092 0x2b0c15a81f31c8a 0x215c3558697093e 0xff415f872b094e)) (q (w 0x78421c89650c8a 0x7a406b8643086e 0x180426683f907ee 0x4f215fc7470cd6) (w 0xad40f98e452072 0x1a5c7be813d9586 0x215c05980b70d56 0xad630084a7099e))))) (q (q (q (q (w 0x1804355813d0d2d 0x127e2b685e4827b 0x127c0d381af0f95 0xcdc05a813d174a) (w 0xad439581df0f82 0xafc4098811102a 0xff41fb83f903c2 0x259421b864503d2)) (q (w 0x180406b86430872 0x2d63a3866b099a 0x2c0c28c81fd04b1 0x36447d9413d8d62) (w 0x7f412c83dd07c2 0x21843e486ab1586 0x179424f813d0afe 0x259405a880f07ba))) (q (q (w 0x190c32284370872 0x1804335874701ae 0x2d626683f707f2 0x2d417e86011c49) (w 0x215a05ac7470cd6 0x3a4c45840d781fe 0x3a4c45740ff8526 0x274209ec8b11112)) (q (w 0x126c55a41df8a5a 0x41c4f941e189be 0x109451085150992 0x355c3e6884c820f) (w 0x188c21f80370d66 0x18043a3866b0c86 0xb8c0fe80b5084a 0x19ac3a386010c86)))) (q (q (q (w 0x19ac5578b07084a 0xde0ba8a3b084a 0x11422280950271 0x2d66b08406812b) (w 0xab415582ed0ca5 0x7a64cd88c082eb 0x2bb2156c56b1d7d 0xad63758be90d82)) (q (w 0x32ca15fc3231181 0x3212176c0490cde 0x2302191cd4f04d2 0x351450043f79982) (w 0x3ddc01187e0886f 0x129e2bb868e8937 0x132670b87a90a32 0x132e471866b11b5))) (q (q (w 0x17ca266c74f0bf5 0xebc49c44cf896e 0x257228ac3db07c2 0x8f20bdc17f02f6) (w 0x11244d6417f8b5a 0x11263a38fe2847b 0x32e23b85930195 0x28c2a6ca6704e9)) (q (w 0x123c25f901b0102 0x8ac46040a38e26 0x2264003892e8a9f 0x4c24480668aa3) (w 0x3842009c2b90576 0x19e559876b1bce 0x8043e58a8b1fad 0xc041f081a71c1a)))))) (q (q (q (q (q (w 0xa1c33880128573 0xf6417082dd0402 0xae41808d0b1c1a 0x19e72280668027) (w 0x134c15cc49908ed 0x230215dcf27200a 0x10bc72042238446 0x122663786e90ebe)) (q (w 0x1c542fc85bf158d 0x12dc52845539a2e 0x31b428b84368adb 0x161406544379b2e) (w 0x60c59b818a8a2f 0x60e2d783b91b0e 0x62e341822b0539 0x1332115c6811101))) (q (q (w 0x1d1c275429d896e 0x13ae36688c0899b 0x169617c83010e2a 0x210a2d4c54b108d) (w 0x16be3b38ed50766 0x33fc55988e907c1 0x2532305c5af0ece 0x2c52320c3ff17ba)) (q (w 0x2302337c2390cea 0x19e45c64235846a 0x12d625a88c08d1f 0x122a0c6c18d0709) (w 0x122e33983858d96 0x2ae234ac4250999 0xe0411e46978b2e 0xe0651288c0847b)))) (q (q (q (w 0x1aae6f983450e81 0x3dea359c94b0775 0x15e453546cd867e 0x182422787ea8dcf) (w 0x2bc4eb89bd002a 0x9443338f43069e 0xb645c0444f8666 0x4bc09680151ad2)) (q (w 0x28a467e8d8c8edb 0x1fa400a8c948edf 0x1e6641c883f0f82 0x365a3d0c6631211) (w 0x167c4e447cd8b1e 0x1c2c2c985830e2a 0x1b246cb867f096e 0x167e6d187a08b27))) (q (q (w 0xeac3b782f91b5d 0x18247d889630c92 0x24dc003891d13ae 0x944448874b0b3e) (w 0x1f34486459f8cce 0x354a2cfc7a10b3e 0x34c0a047cd80fa 0x2ecc41b88050432)) (q (w 0x2cd422380151302 0x5060248093012e 0x1db43e683d71669 0x199c5758c510282) (w 0x50616c810504a2 0x1fa401e80151aa1 0x109c41c883f0f82 0x1dbc16c81050282))))) (q (q (q (q (w 0x18240a0c66704a2 0x275c32489630e3e 0x199c3a58fb1138a 0x167c3d0861904a2) (w 0x4244e2459f9122 0x5023edc2510cce 0x258c38f87a10c32 0x19247d889d70c12)) (q (w 0x2714448874b0fb6 0x1f320a0c2510cce 0xb64082876d1d82 0x1db468d8ef68edb) (w 0x31440f981411582 0x1e64213804915d6 0x17fc304876f05b2 0x275c3248963020a))) (q (q (w 0x199c3a58fb1138a 0x1f6c2cf87a104a2 0x4ac22741419122 0x12144f9444f8282) (w 0x1e0c70b87851c1a 0x236c20782ac8b3f 0x3ac5d888df0502 0x23fc2b5849d11ba)) (q (w 0xdfa156c2c30f0a 0x198c3d088e71a8a 0x23fc3d08141093a 0x275c38f8141055a) (w 0x32945d642ad8f42 0x2a7c33f89370c72 0x38545608afb1256 0x26043fa81110502)))) (q (q (q (w 0x540f98f4d0f82 0x264c4de834d1596 0x1d2c0a0812b055a 0x1c9c2ff82510cce) (w 0x181c30487250e3e 0x178a156c7a113ae 0x1adc00e437fa05a 0x177c2428486803b)) (q (w 0x10ec00e84690b72 0x1f443ec82a1009a 0x1f7c434881910ee 0x109a00ec7e500fa) (w 0x244023837f107a 0xa2c00e81af0123 0x349a00ec30119fa 0x10ec6bf40918122))) (q (q (w 0xdfc08884270002 0x21a43fc880b107e 0x2443f2807d0fd2 0x201c10c400184a2) (w 0xf5c1ee828719fa 0xeb41d882510002 0xd3c56587c48003 0x1d2c61d8cfd1bf2)) (q (w 0x44405789928433 0x86404887e50ff2 0x61412886670e96 0x72048c3ad0762) (w 0x4ac04880010b3e 0x1d2c32486630282 0x1c9c12889c5030a 0x275c30386090e3e)))))))) (q (q (q (q (q (q (q (w 0x258c15683ad0762 0x395c3e540018cce 0x7667e828b0f8a 0xc1c1eb87df185d) (w 0xa04085850d003a 0x182415683ad0002 0x275c3248963030a 0x944333874b138a)) (q (w 0x763ad890e8003 0x246104801515fd 0x1b2436881e91279 0x42e0008a4d0d4e) (w 0x2932088c4250c91 0x16f426741e98002 0x249c5ff853f0b06 0x199c3a581111336))) (q (q (w 0x1a9c000814104a2 0x7a436888c10d92 0x164c4a8410b8216 0x1d2c088892d0cc6) (w 0x250c00082510cce 0x6f42e9410b8216 0x3c423585f300e2 0x6f625b853f0b1e)) (q (w 0x17f42fd839b0bd5 0x6f403d89fd1232 0x444493853f096e 0x1e54095893d11c6) (w 0x944333874b1b46 0x42c33180010282 0x5042cb856c80f7 0x198c48c41bd8002)))) (q (q (q (w 0x199c0de82510b26 0x44448041bd8002 0x6f4482866703d3 0x1d2c085807b1c3e) (w 0x15ac2f6407b84a2 0x14fc25b856d0cfe 0x42e26181111256 0xe448e85a50515)) (q (w 0x19fc49b84650216 0x12dc331894f00be 0x2504088892b0a7e 0x944333874b00f6) (w 0xe621980010282 0x1ee39d8b0d19e5 0x42e25b867f0e29 0x2302088c44f0071))) (q (q (w 0x235a0dec39b182e 0x15e45c541118222 0x5456584e91002 0x1d2c26189d709da) (w 0xfcc48182510cce 0x12dc33f891308be 0x241401c84330002 0x9440f440398222)) (q (w 0xe2088c74b0cce 0x40a081110a7e 0x56a01cc7a1120a 0x243a05dc1590176) (w 0x1c7c2d185c10f3a 0x14d43a589d70f9e 0xe60a080010072 0x4461998c0b135d))))) (q (q (q (q (w 0x50602183771ad1 0x6c404680930515 0x15d43a180d682b3 0x127c43388650aee) (w 0x35e084837f0bca 0xe6c45b8c2d1425 0x168c2e18c0c8363 0x23b414988aa83d3)) (q (w 0x9440488b7e8433 0xa063f980d88123 0x274a156c189117d 0x3092171c2e305ca) (w 0x10ee29884d1139e 0x185c12f82a903e1 0xaa661c88c084bf 0x6241a9444f8f4a))) (q (q (w 0x307c4d1435394ae 0xd3c0fd80c91ffa 0x121e199834d1c2e 0x15d45c780170fad) (w 0x27a224fc0d31462 0x14d42fb44cf8e7a 0x1ad42498b3e89d3 0xa2c15b87828a1b)) (q (w 0x1f2a2c1c0490cfa 0xc0c17d87c51066 0x28a463c82031f92 0x9440248aeb18a2) (w 0x1e6c0c483bc8b1f 0x1c9c32384271062 0xb944148839000e 0x2e041818cde8b27)))) (q (q (q (w 0xb942c98373020a 0x9447d882030f82 0x424213459783ea 0x165c7d3836d0c8e) (w 0x80c0fa87c11072 0x164a0fac2511f62 0x32c47e483731a8e 0xa2461e8d81007a)) (q (w 0x3ec401c858f03ea 0x7d63a582510cce 0xa32101c0431a31 0x17941ee804d05fe) (w 0x188420088570faa 0x383463585711972 0x19047e5878917be 0x23021b6c57512b2))) (q (q (w 0xc7c4604227844e 0x8de11b88c0863f 0x2302119c2331181 0x1b4446042218442) (w 0x163e36988c08803 0x23022c9c6c11181 0xb2c46042d385a6 0x165e36d88c08597)) (q (w 0x2302039c0731181 0xb4446042cd859a 0x167e4d388c085a3 0xaaa157c2b3055d) (w 0xacc11d42ab8566 0xc6e18d88c08477 0x1b72037c06f1181 0x1b1446045a58566)))))) (q (q (q (q (q (w 0xa9e15388c08bd7 0x2302188c3111181 0xa8c4604325864a 0xa9615288c08547) (w 0x2302035c06b1181 0x282c46045ed9422 0x1ade52088c08c83 0x2302360ca611181)) (q (w 0x301c46046c594b2 0x1b4e62788c08da3 0x230207dc0fb1181 0x2bdc46046db96de) (w 0xc8619088c08dbb 0x23023adc9b31181 0x2b34460469f8d3e 0x1e865be88c08edb))) (q (q (w 0x23023e7cabf1181 0x216446047d79f36 0x1f6e5a888c08fb3 0x23023f4cc811181) (w 0x1b6446047f39376 0x1fe648f88c08db3 0x2302403c9711181 0xdf446041b38366)) (q (w 0x1b5e36b88c086fb 0x23022eac5d51181 0x1e9c460442d885a 0x202e4a488c08f4f) (w 0x2302409cb711181 0xacc4cb430f861e 0x20c61598982902f 0x230241bcb3b1181)))) (q (q (q (w 0x311c46042c98592 0x21265ba88c0907b 0x2302206c40d1181 0x332c460415f82be) (w 0x1b1e36388c0909b 0x355209fc13f1181 0x264446048598566 0x21de58d88c090db)) (q (w 0x230243cccef1181 0xc4c460488196ee 0x22666e288c08627 0x230245bcc2d1181) (w 0xb3c46048bf97a2 0x23d659388c0859f 0x2302489cb0b1181 0xacc0ba437b86f6))) (q (q (w 0x8a611488c082eb 0x2302159c2b51181 0x8ac460418b8316 0x6c60d888c08457) (w 0xad624a849909fd 0x3a24ac7d70c65 0x1b1a27fc3410466 0x8cc6f946c78ee6)) (q (w 0x8846f983868faf 0xd82110c3590466 0x14141c3c6c50fae 0x1c44747d790de) (w 0xd72460c8ed11e2 0x21e61cd887913c6 0xfe4462491f91fe 0xcc6ec492d8cda))))) (q (q (q (q (w 0xa9c352403389fa 0x86c47542a78c2e 0x1ddc3d982b30756 0x352c54444fd8dd6) (w 0x26541ed81391066 0x133432288fd0872 0x233c4fd8deb147a 0x29ac3e0887b0fd6)) (q (w 0x382419a80b1110a 0x28ec1aa834d0d5e 0x3a643008b831586 0x191221cc0550cbe) (w 0x39ca30bccd51b9a 0xf641ed8e7b0126 0x208443d880f0c2e 0x15419b88850f82))) (q (q (w 0x7fc10986010cbe 0x2cc3f140938412 0x185e3bb8b648167 0x85c03680351d99) (w 0x11d430b403580fe 0x85e2a6829a80db 0x153644a80071241 0x24da30bc6691b61)) (q (w 0x21123f1c89f000e 0x4c14647e78fce 0x202c43b84be8027 0xc7c2a786d909d6) (w 0x21de14988f28db3 0x3e9c1d783ad0aa9 0x19e474806691fb 0x287a086c10d18bd)))) (q (q (q (w 0x25e43188f3f0062 0x5940b748e989d6 0x3be47a98b3e925f 0x25265518aad1287) (w 0x11dc21986cb18c5 0x17c3498d6f15a2 0x14e425b867f081e 0x1a4e2c8850680bf)) (q (w 0xb2a4a6c5910a01 0x1144bd49518d42 0xb6459a813b0752 0x124c2868e14808b) (w 0xb4a1d4c9a31c8a 0x944648450d8b26 0xd824aec66d19ea 0x3943ed495f8e66))) (q (q (w 0x38c49740e58682 0x17f41f98b88925f 0x12fa4b1c52d145e 0xb4c248809d0cfe) (w 0x13ac15f87110e1a 0xe9c67c4971846a 0x8d400086df12e2 0xd9413b812b02be)) (q (w 0x235c6008df8874f 0x30da4b8c8ff074e 0x2f1446b49838ce6 0x1f340d58f7501ae) (w 0x1245148d4905b6 0x1c34250867f1202 0x412886df0e22 0x25c41ea82bf1306))))))) (q (q (q (q (q (w 0xd9448784eb074e 0x294c4ae40d78e96 0x24245e28dd31652 0x207a1d3c36511ae) (w 0xf41868cb11c46 0x36041448c3d050e 0xc3633382510e96 0x14447e481890ea9)) (q (w 0x9fc699876f0212 0xce43948fb1007a 0xf612887270c8e 0x1f3421381091ee9) (w 0x352414582db0f32 0x1c9c19c8647007a 0x50201ec2511f62 0x1edc61081a10b46))) (q (q (w 0xeac0c282e507da 0xf5401e89af06e6 0xe9c1a486df04a2 0x199c00082bf121e) (w 0x21c25f403d8e96 0xb6c3e68713091e 0x12451486871a92 0x1b7c1288277086a)) (q (w 0x50401e830c8283 0xf615f83d50002 0x1de40a0c58f08ed 0xc366678ac9106e) (w 0x11dc05c8557198d 0x164c1d287cf12ea 0x71c1908b050592 0x2b7425a82bf04ee)))) (q (q (q (w 0x30c31d84768593 0x5dc0b68c750aba 0x1ac164835906ae 0x29a41e383e5096a) (w 0x3bac1d2830d0792 0x4ac15f803d15ba 0x35c1b28277121e 0x30e2008d9e807b)) (q (w 0x1fec2d38f770775 0x2f0c571887c81af 0x15465588570936 0x1b92164c845110a) (w 0xeec43f829f04aa 0x126c011807d0f82 0x1fec2d381dd05ca 0x8e02a8cab0592))) (q (q (w 0xa7e0fb83350699 0x1f82164c2ff1fc1 0xc7c68f430d82fe 0x19b4003836c8643) (w 0xd661028b6086af 0x3ee24f81a101f5 0x3b6076805102b5 0xdb62878a9b001d)) (q (w 0x291a0c5c31b0315 0x1b943ce43a789a2 0x37dc03e854b10fe 0x1d142d78bcf076a) (w 0x13ac5a6407d8ece 0x177426e8ca88777 0x127e26e87ca8937 0x11f4327450f9862))))) (q (q (q (q (w 0x11e22aecb99108e 0x152c69d45a78346 0x2aec3b3879f1b76 0x34651c80d08c77) (w 0x233a323c481108d 0x3c4216464f9b16 0x1b960f988cc885b 0x14a655185290751)) (q (w 0xfb23aac33f1795 0x6fc3ad476f837e 0xe7c4fc88a48f33 0x197c56e47cf87aa) (w 0x18c03f8c148fc3 0x1ea4180806680c7 0x19b4197406796d2 0xcbe212855c80ff))) (q (q (w 0x9ae13582a318b5 0x56c0aa805715a9 0x714054455d8e9e 0xdb63af836c903f) (w 0x28d406f84d51b25 0x350c5884837881e 0x9260fb8249146e 0x386a466cdf3176d)) (q (w 0x2ed40aa49718ad6 0x1d401284629307 0x1743428c710ebe 0x378c48740258a6e) (w 0x118e25b8a2a80eb 0x5424c8cac71c6d 0x3c9a0aac15508a6 0x1082229c4d10a5e)))) (q (q (q (w 0x10860788f271fde 0x194a4cbc4251aed 0x1ccc39e82670cf6 0x268e02a8d089343) (w 0x1e8a4d0c6f11341 0x3ddc371871f1296 0x1ee445742c18582 0xb043cd8c1c8f47)) (q (w 0x37a2000c1830002 0x1a4444f41838b0a 0x22ac00388ae8583 0x26b63e78e36934f) (w 0xd324bfc1d112fd 0x11da4d9cbc51d3e 0x14d408d49bb8962 0x1d7c21749c58e9e))) (q (q (w 0x27466458cad1393 0x2524ebcdb511c5 0x19ac4c688a10206 0x276204ac425160e) (w 0x1a1c37841038b7e 0x1a92450c7150e22 0x49c63f42a5854a 0x1f8c48e4127801a)) (q (w 0x31c2c88ca08fc7 0x27663048d30931b 0x321a4f3c6971255 0x1ab403e49e98ece) (w 0x2aea4f5c8430d6a 0x2f9a4fdce171a76 0x1fce15f8c4d0fe6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,172883050618400210696231758981557062541336),(3,5704785945),(9,257520847020800198690296111140),(10,468396903785209861),(12,97926090784102505085403161),(13,69825498636343),(14,16577650814),(17,95043827631324189314992213101654453367310967136993284),(18,64987179260187996836380725),(20,900812295524974729),(22,10604380207),(25,125359158239381),(26,4624914336965066032943935671050385),(27,31133566489232894897692717),(28,60480052191273),(30,477882940939597544760830926873),(32,1062977070777532518),(34,22065220718420842986545172),(37,1071986469257158752),(42,974901),(47,125908377215072),(49,527426234952074045781106040964),(50,864784047455862836),(51,4612122903329062101033),(53,9731940396),(54,1148553160682029153),(55,9463439404),(56,1139531116745236628),(57,13758472236),(58,1126020311822418016),(60,64382716314351885700243604),(61,1031449123533430937),(62,314474552821518699560308301840),(63,55529901039657),(69,833265441161150488),(72,257522661737780766182893494296),(73,2555846084482005364178889004703781),(74,160630393045894718059925143045566850342916),(77,117110136389781),(79,64987621946024667106189460),(81,4827787950300406179649483396931681),(82,12819243169),(84,60755311598650549368684640),(89,14757800630218742456341),(90,32040223973972566092587012),(92,990908476992716841),(93,7969822190145161552008),(94,14966546581),(95,117659959255191),(97,2072620),(101,1053963823470313568),(104,14610114065644189286417),(107,2576168112700238533472990693408784),(110,1031423831812808851),(114,1031441424804110380),(118,65288783476253552574406789),(119,8449599696438547390597),(125,3570013604572102700090245280759833),(127,7859204788742070648872),(129,75565981279710535555997792),(131,19608263128289557262021155495000350736),(133,1062975419631140960),(134,4353823450300854714399),(136,58337164770952372361273385),(139,9076770979995400216723),(140,7121271975399778410649),(141,534855083523274103454310801556),(146,74355690216362675144237088),(147,64684541936379023087304806),(158,59848580335907143879557144),(159,70124191552760394246045740),(160,130307833151532),(161,8006778741332821352550),(162,436899197338927172),(163,70124191552762045392953493),(165,99517144965164),(167,3837377684775725506565),(170,64684873982274299883602068),(172,257510872681758054504749842456),(175,125906228920364),(177,16321753078515690612342788),(180,995364242830393397),(186,74357498213457430378758189),(189,391847256132952095),(191,4353868498393568370719),(193,15705284704),(197,8449514115398290841644),(198,74356059205297242683883687),(199,495233748711197223085636001940),(201,75566055071195379098968215),(202,257520544789345295033002434584),(204,436896994691325960),(216,959372835649953836),(217,905323042246434860),(220,10805829728),(221,12953510041),(222,869294244623491116),(223,106114550341728),(224,7969817698090406273160),(226,10805780576),(228,10805715040),(229,574473094970082794893888233608),(230,7969862727489610219665),(231,88520954880096),(232,106113677860960),(233,106113677795424),(238,572022031244861531),(239,9076798001594171441248),(240,292185285143143915815728390209),(241,1648378493828644910),(242,783718705347731559),(244,552186244405247747142592675936),(246,9224480046622017118371),(247,391851654649405465),(250,3800412115392084123673),(257,3837125451857222901777),(267,574459795531526292528778248295),(268,7084238822330750910504),(269,35738289102901),(272,564565947767606392372151492652),(273,125905155678252),(275,99517145063468),(276,70124486732194070666453036),(277,1112518865701904428),(278,4381527900321481439729077982666900),(281,99516876365868),(282,125906229436460),(283,125905155432492),(285,6641584561993418833965),(286,69218419633351046926245990),(287,2535541388632694724605089060954128),(289,3837377677076996628504),(290,46732801245209),(292,3837170494450901999641),(297,30829305676288553679716361),(303,8670771451595771379875),(305,92919941062758),(307,96218610196582),(308,100616656707686),(309,69217755483005449894387756),(310,100616522457190),(311,100617059360870),(313,14228652159),(314,819750800901554279),(316,292768064330965033),(317,68915856024422285364953133),(320,15089814967858661310468),(321,100617462030484),(322,999920077313933408),(327,3837377657285250457638),(329,100616656592982),(332,70126146961678702662951015),(334,8191327256759149731936),(335,3557105699),(337,96218744381484),(338,75566645439072129009442860),(339,9224444023324233981996),(340,58336906516547437068722220),(341,95668988559405),(342,52230493741087),(343,128654538793005),(345,77078245480484177894441004),(346,1067471873238515917),(348,130307833176282),(349,71637488919836350890975380),(351,12953460780),(352,9297843607025775648792),(353,68727664812117),(354,481942341511651369),(355,4686004453566807679023),(356,3837386673830488252424),(357,1062946280492531756),(358,8707655929794820931628),(359,8818606645399897866284),(360,1062942981554798636),(361,1062946280089681964),(362,2109620691987591973784272165289988),(369,61026586763311),(372,567041827809198087583638265958),(373,905332388095271008),(374,3726625152843020312601),(375,240180014621494573192085487634),(377,454909746685059113),(378,130857253314761),(390,970580657690476975633006444560),(391,55617339971801877559967788),(392,106114751782956),(393,9408911431616407543852),(394,8707894635969509474406),(397,106114751733804),(398,7416419872882348507272),(399,11879653420),(400,1062960024320213036),(401,69218382699329952165331046),(402,11879456812),(403,70125113998062017867710609),(407,2393586807955097382300294333497417),(425,2555846082366163931526489551781912),(427,4612140935321771057193),(428,4612140928723895820329),(435,35666780058360824750874646),(436,35667149065308140458106903),(437,1004423677880828052),(438,7933005268139209949286),(442,8560320698775345209508),(443,53332622581777),(445,7416419872882415575084),(446,99517748781100),(447,105785658232683075817701406),(448,16980590636),(450,1071984270032781517),(451,7859263334439393067052),(452,14832738400),(467,968391031363125350),(468,37782510936660567904108548),(477,125905088069676),(487,12913288357932669026327),(488,257522056869060610790890029060),(494,1765464384605634593),(495,436899745752399889),(507,869295895434493996),(512,16980484140),(513,572010482681241625),(518,1031441426145919020),(525,534852967017326266604579364937),(526,954878033189175392),(528,70126147119328882098348185),(534,7859137233649222754348),(536,13423403111),(537,14362927207),(539,1139539363954753638),(540,38085775467805537710022692),(541,990910129817010329),(548,554003234286264358),(549,544758000001949215288034312279),(550,69218862391235961693569126),(551,58336906516547437068722226),(552,990910678767501408),(553,1031442526463664276),(554,125355600715879),(555,71334740884037736351531156),(557,31435650392684366317953041),(560,1787984580960362514),(561,1148528417710063712),(563,7969898771131109802080),(565,990909029500059744),(567,222658218901580),(572,16020075098002834229239824),(579,4612122897831369744409),(580,1058473469204021350),(581,1071982620563841126),(582,130856716443824),(583,130857454641328),(585,1787958192144269316),(586,8560320698775344807980),(587,116561655931021),(589,29016618026732999678468126),(590,125907034874009),(591,1955562062137096609808),(594,869299193029853337),(595,68725986926637),(598,2072702),(600,14027432032),(601,8449568162991865798759),(602,130855642210348),(603,14027399264),(604,8191327256757740380256),(606,14026940512),(607,941364485729419361),(612,563003284097785901),(613,1026930678283706420),(614,60480052568134),(615,8375637053915691892838),(619,217711691604013),(620,824258248953741414),(621,262470491963639807555462742032),(622,218256615251993),(624,140204712960220),(625,563001636575420442),(626,16980418761),(628,8191345278853301084256),(629,15906676780),(632,69219120699707185345888404),(635,950371684984594581),(638,77078097856915568339623980),(639,815249949919035436),(645,67103500519891230627397728),(646,1058442680462311468),(647,29016175232813237490925584),(650,37782252619199738928275488),(651,128657692524640),(652,309514329593226966059486396461),(655,4685941425712683933737),(657,1807979099599990407184),(660,4612122917072823230489),(662,119311441764448),(665,119311441666144),(666,119311441272928),(668,119311307448416),(669,119311307055200),(671,119310501748832),(672,977398781112287329),(674,977398780306587745),(675,68726255427661),(678,954873082366459969),(679,125905424130092),(680,963886878691082305),(681,584377824357790933357278576736),(682,4612140928722083758096),(684,9076793500193768792262),(686,534845714311278601930317922400),(687,1108009768114151602),(688,3800421132487614685207),(690,1108009767845380251),(694,990902431893364832),(696,1783494179029786700),(702,307038147393944822735339405316),(704,121510733455456),(705,309521885896094869760757776409),(706,14832853088),(707,436899744678412305),(709,455616644918064983299867820100),(710,121510330736736),(711,15906480172),(712,14832803936),(713,15906725932),(714,8560320675132556468377),(715,139104127393836),(719,8707917141872414392364),(720,9298154428528259072097),(722,9298226494919463764013),(723,160948225182197438571316715536),(724,3911142141423696642124),(727,69827377504303),(730,8634121187518869840077),(733,122610245099616),(734,140202699612256),(735,122610244640864),(736,140202699579488),(737,122609976205408),(738,140202699120736),(742,1004422578033639521),(743,1144036915529629793),(744,1144036915261194337),(746,125907236102188),(749,32040113293503725050454061),(750,1783461189855322142),(755,106114751733918),(756,122610379268192),(757,130307900350508),(758,7121258456904314716204),(759,121510061940832),(760,119311038685280),(761,999920078052524128),(762,8191345279406278180960),(763,999920078052130912),(764,999920077515260000),(765,999917878492004448),(766,990910679237263456),(773,572025878662881325),(774,15369789542),(777,15772442726),(778,15235047526),(779,35667370426252420283179049),(781,12027664489611946131464),(797,38388006990262641537564716),(798,8523522113),(799,139105065934913),(800,69218419556781605782618156),(803,3911142140323983687749),(805,2555893127110266504437837280378905),(806,1053962173867958469),(807,982961267451948822420636893237),(808,9076870068534930620518),(809,9076870068534930358374),(810,609136625364764877852272533606),(811,9076843043636752203878),(812,905316444572622988),(813,9076870065234516426854),(816,486445391383535689),(817,495452590638030889),(823,8449626709787826757734),(825,15638241382),(826,128108474212454),(827,128108473950310),(828,15638012006),(829,15637749862),(830,328785315336847385),(835,1049464070926041191),(837,68725986992181),(839,1071980970558169190),(840,68725181423661),(841,972894630654935136),(842,495452590638293065),(843,2072672),(847,6494037630451750895660),(849,653663775507530689626870317060),(853,619044376919484125797340569732),(857,2393581855892524174303117382500368),(859,8560158544446459281452),(863,12148088985),(864,1031425481080111148),(865,1031423832416747666),(866,99516742271020),(867,16980467756),(870,125906229420180),(871,253),(872,1148547111555825708),(873,11879563308),(874,9335178528762594173030),(875,1031441426146467884),(876,579426064532663779587032621100),(877,106114751643692),(878,7121298989300558536748),(882,108312969142373),(883,37782842991582286281195524),(884,16040943718),(887,7121298997547969658976),(888,16040452198),(890,140203773485158),(891,46732935602201),(892,140203772993638),(893,1144045712696524903),(896,125357748953229),(907,70126146975196649444515973),(908,1148555358362853520),(909,7859141737248580796456),(919,109958075703367),(929,119989208389033215431745559),(935,95668317397088),(938,9224480048271284674723),(940,17114783846),(941,106115624075308),(943,16577650790),(944,16577388646),(950,1031441426414854188),(951,869299193499730016),(952,37782510824071676731654169),(963,563009333223923780),(965,14227611673),(971,3837386685926861209608),(972,869299193364873260),(976,1058471818325942316),(977,7822176138173427916845),(978,562996686222671917),(979,58035154771594429953376300),(980,35737819275309),(981,35737819144217),(987,140203706269886),(988,30240126902313),(989,46732801318917),(990,30224768984008544149979140),(991,213862125879372),(992,216056316706820),(993,4353823444802960932889),(994,218255339962372),(995,220454363217924),(996,220459195646028),(997,217706389553168),(998,2361403943108284235792),(999,869296443176157224),(1001,14228119617),(1002,3252489),(1003,8117526766917120065580),(1004,15906586668),(1005,1031423832416747564),(1007,213858098855952),(1008,140203772420197),(1009,1135023667216056444),(1010,220455168622608),(1011,32039855021076693861892114),(1012,125905423613996),(1013,3099206139966084235268),(1014,55529028624429),(1015,3252501),(1016,4353931535042644164655),(1017,905329640255725612),(1019,3252503),(1020,1031414485225668652),(1021,572022030372397118),(1023,130307497607372),(1024,68725584339012),(1025,71335183677961896250147016),(1027,100617462030380),(1028,1062977070777671843),(1029,1031438675689676844),(1030,3350821),(1032,3252519),(1033,1139548159443943468),(1034,3350823),(1035,1026913085091373101),(1037,4612235513113774465077),(1038,3837386685926659637270),(1039,7416419872881677336672),(1041,4095654622005155168302),(1042,119688268305301606727295008),(1043,3350833),(1046,4649079464410648657936),(1047,3350847),(1048,1135037413527871533),(1049,34636696854536),(1050,3252549),(1051,8449626716386238996633),(1053,3252551),(1054,58337681378907966275780652),(1056,4021867644610805334060),(1057,572025878998425662),(1058,217710416576588),(1059,3911142140323983687756),(1060,1071986465028489260),(1061,129208187396260),(1062,7121163857117447626796),(1065,122609573044256),(1066,3219821),(1067,216061149134924),(1068,810740302977589293),(1070,20771398479256599329133785817098108932),(1073,463918595274227734),(1077,34088551882774),(1078,16980287532),(1079,990909029164671124),(1081,1130522268021661844),(1083,963863239258193974),(1084,869294244153688108),(1086,1416263397510015110796392331549878651709440004),(1088,815249399357677612),(1089,1067470223769706644),(1090,218256615301124),(1091,619044377030187124733630783666),(1093,314473646569893875051563532364),(1100,824258248953348140),(1101,207990550842772254959538970628),(1102,64684320575430343671947337),(1104,71335036009419418331635880),(1105,869294245227429932),(1113,9076667383459068944550),(1115,959366237372227628),(1117,3837215523849770311697),(1118,463924643527991334),(1119,8707894651364685422636),(1120,954868686333870134),(1121,71939794175223253010284641),(1122,2535558722513143396163460540809220),(1123,171521921191281275747487143581850997956633),(1124,117110270763177),(1125,75565981266202486929530982),(1126,990910679572824196),(1127,3837377677078271795236),(1128,7748456758760933851268),(1129,83569393803326),(1136,8449568162992671047782),(1138,824258248953725061),(1140,70126147119328881762574380),(1146,1062963874758991916),(1148,4807495643222139361526742492004500),(1150,309515538851128506412079300624),(1155,106115154387104),(1157,1062975417483559014),(1161,1071986467646193708),(1163,8052418699641302172941567645597700),(1165,71335072983979507545710612),(1167,815235655126220844),(1170,828762947690086502),(1172,50583239565331),(1174,309515538334579144348672344068),(1175,8117553797859323830412),(1176,138546988720213),(1178,2089303612807477411444746507927556),(1180,37782252619199738525622302),(1181,563007134804320292),(1183,68726255099945),(1185,217711691735137),(1186,534854781291855219797137703048),(1187,1062977069368344687),(1188,563005485268508697),(1189,4353900032388126728239),(1190,972894631594459232),(1192,8818606645949653876780),(1193,68727664926827),(1194,761197407736316041),(1195,1031441426146468003),(1196,68726658211932),(1197,8449599696438547857609),(1198,31133566484728744641896473),(1199,135801834078356),(1200,16980459741),(1201,544758604907405215795451076616),(1202,3726571101399275610120),(1203,328789163828871193),(1204,6789226070776260657254),(1205,999917878961954963),(1206,99517145063570),(1207,900820541996081253),(1208,972894630654976093),(1209,4686035998005518508057),(1210,17114816716),(1211,311982955194484282305886363673),(1212,1044961020786016300),(1213,1807988108998335512592),(1214,815249400431665300),(1215,869291496448401504),(1216,224852409729028),(1217,65289115531152729956319369),(1218,1044961021927252169),(1219,15905824890),(1220,314472437127551907311691227158),(1221,3911115109376611991556),(1222,118211794960405),(1223,4381456084685895986383111464607794),(1224,7121298997546761527392),(1225,3691421716),(1226,16322454126856882780053508),(1227,35667149065317487514796054),(1228,3984965149814423920681),(1229,486445391383207977),(1230,15906676954),(1231,14362771575),(1232,98418036121702),(1233,12215287927),(1234,53330676531225),(1235,954868685393428505),(1236,55528894382121),(1237,125906229436562),(1238,58337681351871520808796200),(1239,463904850171019305),(1240,55617339782617703566205001),(1241,819747494782476333),(1242,12953436321),(1243,100067035111527),(1244,55528894382125),(1245,128657491894368),(1246,29140413947945),(1247,3763523139640452431888),(1248,567040919897271695007047196794),(1249,14832083052),(1250,64986551989824697419333728),(1251,117110136520868),(1252,135803109433446),(1253,109962437927015),(1254,2535603293493193501105117278552108),(1255,990910679572750483),(1256,8781695124161802035302),(1257,34088551882790),(1258,7822140146764502482985),(1259,68915413302564516335616045),(1260,4353900032386247467043),(1261,9076798002144061595798),(1262,463922444504834121),(1263,572010485164728352),(1264,99517815996548),(1265,12148170884),(1266,9076870066881837711462),(1267,109959485063240),(1268,572025879535558743),(1269,38388006949731342523670544),(1270,1139536614101950566),(1271,869294245227552916),(1272,16980590805),(1273,3911115109377417396240),(1274,1071984268623225001),(1275,567040617850360804827601248358),(1276,833265447134036008),(1277,38388006958737444414660652),(1279,7859114700806403817619),(1281,8707894644217054699668),(1283,824258248953856148),(1284,64382716314359581811826824),(1286,46732801286149),(1287,97318120980524),(1290,11678261344),(1291,959366236768223379),(1292,51682885673030),(1293,486444289992597540),(1294,47834460618772),(1296,463922444504809545),(1297,990912329042010260),(1299,125906430894243),(1300,3800358068347996520473),(1302,218262923395076),(1305,869294245697364128),(1307,30240126828564),(1308,1783461189653897241),(1309,56631627382820),(1311,8560320698775009566884),(1313,12214247460),(1316,1071984268153323665),(1317,140204712640614),(1319,1071971074013790377),(1322,4686036009554215968823),(1325,1062977070777794662),(1326,9224403479381037998243),(1327,64383048409776860913705068),(1329,11678261401),(1330,490949539156008968),(1331,8560118009301034098824),(1333,37782842955548541459906564),(1334,117111478820960),(1335,436889297707253777),(1336,2072827),(1337,16980598988),(1338,8227779338261177638934),(1339,12349513875),(1340,1022438076189417620),(1342,68726255484973),(1343,563009882509910036),(1344,1787947745307435021),(1345,609123930057148783290159931400),(1346,563003285440069652),(1347,12282388612),(1349,29139474128901),(1350,14966546578),(1351,869299194036560032),(1352,1017922379719188582),(1353,8191327264458147430550),(1354,4501537032623471943730),(1355,106115020243113),(1358,4612154448317528776740),(1359,1062975421309165769),(1360,70124745022643749386526856),(1361,3556974611),(1362,8389361715),(1363,125352849416237),(1364,106115221553248),(1365,5704687621),(1366,1787984580960264210),(1368,968374536876777616),(1370,311996557048981154459615404105),(1371,5704687635),(1373,8523849836),(1374,905319193217540233),(1376,130307496837164),(1378,4501537032622934777875),(1379,12953460894),(1381,531454995149791251),(1383,8449581680390569140357),(1384,129208187396292),(1385,11879653534),(1387,69825498456095),(1388,563007134804508717),(1389,1108014716520284262),(1390,17114718310),(1391,1026913077574344741),(1392,7121204404911619604625),(1393,414377898519330841),(1394,8560320698775009304709),(1395,1031441426146426982),(1396,1139531116543770772),(1397,3800358072196287201305),(1399,122607426191521),(1400,2535558722513623052041773635485700),(1401,218256615219220),(1402,4648863263041232551952),(1404,129207985578148),(1406,3800484182882397790244),(1408,8389492835),(1409,563009334029361188),(1412,869295345208918142),(1415,71335072952453208495915140),(1416,30240126844950),(1417,4612172464368527310884),(1419,40878588658329509370252511807982084132),(1420,14631002263),(1422,9261256435132012273865),(1423,17281708413190526589696146536373886992),(1424,6161744002556537618502),(1425,3837138964855463813125),(1426,9335119975916029444136),(1428,382835108740366361),(1429,130300651741276),(1430,130306959990909),(1431,16980598910),(1432,9261328500421825994916),(1433,486444290798067748),(1434,328785314934104084),(1436,454914145604149268),(1438,3837377677627759034388),(1439,217711691915340),(1440,7010587006259187490918),(1441,9297983254902872915992),(1442,486445941273698372),(1443,50583374045252),(1444,120960709206169),(1445,1004359347591594057),(1446,129757741351014),(1447,7896107248351261212694),(1449,4612154448320146022441),(1450,50583374045204),(1451,2072810),(1452,68726725288027),(1453,125357748199527),(1454,860252403705200662),(1457,1031424932129742981),(1459,959367887847833753),(1460,35737148137504),(1461,584376917663399194188616998962),(1462,564565947767651419570452988041),(1465,391847256133091353),(1468,9335115397541893799956),(1469,4612235522459690557490),(1472,16624427273292065200537604),(1473,3691421732),(1474,108312969625746),(1475,4686004476109749231703),(1480,3837377671030823256069),(1481,4686004472810408919062),(1482,3837359656632313913361),(1483,990910129817329812),(1484,531475889428029510),(1485,1112510068736827588),(1486,8412706199493961580692),(1487,999920078052008032),(1488,15905824860),(1489,1067482319874031792),(1490,224307486343244),(1491,869294245227561108),(1492,990910679573217461),(1493,3984965149814021595204),(1495,436884901539815444),(1496,990910129816936596),(1497,213857293451268),(1500,572025880072405054),(1501,531478088451285062),(1502,70126146975193350909665413),(1503,172883715272957970601425144729415633281040),(1504,563005482315653161),(1505,269902968419188923580549472274),(1506,12214247475),(1507,869299193969451168),(1508,140203102093414),(1510,68916889258320926084333709),(1511,8523849820),(1513,869295894494970001),(1514,563000534513328169),(1515,68725651185700),(1516,1062977069368483985),(1517,531472590490353686),(1518,67626139820100),(1519,68725651447876),(1520,125352714928173),(1521,92362533912621),(1522,31435613377602877586178072),(1523,106115691372688),(1525,860244157367992361),(1526,68916704772859192939429984),(1527,1076465322825826422),(1528,131407546130650),(1529,1044956624216260784),(1530,74355948493304303560368272),(1531,14832099453),(1532,9297974255401676275756),(1533,9076798002144061104275),(1534,38387232132428803246161937),(1535,16980484314),(1536,218256615219225),(1537,4612154448320548675625),(1538,55529028624425),(1540,16980345011),(1541,106114684551231),(1543,8191322759758336958614),(1544,563017030879158357),(1545,117656267792479),(1548,436879402505281556),(1550,463904850171043881),(1552,4648867771588662247440),(1553,4686035997458246041645),(1555,7969822190145161560087),(1556,454892702778204165),(1557,58337386221993389181894808),(1561,1026937271796539457),(1562,8052366703741283899272020667547652),(1567,35738289020969),(1568,31132127499067310207008772),(1569,32039928803544990019239940),(1570,65591937322412338755010656),(1572,8191327264457341984921),(1573,869299193969377433),(1577,1062975420101042345),(1578,69827377856604),(1579,486445941139071012),(1580,1058473471150522470),(1582,46732801359897),(1584,1071984266945257574),(1586,3984951630217771032612),(1587,69827377766485),(1588,255037713018363356992864854041),(1589,8389353557),(1591,1108014716520022118),(1592,129207046316134),(1593,1130524467246309524),(1597,32040076422541273759055902),(1598,4353931536691911606319),(1601,1108014714238320742),(1604,1031433178601300070),(1605,9076870068531105128550),(1606,6752301057431114416230),(1607,20771398479259925572296731472255139844),(1608,3837377653436489867269),(1609,436862909092601864),(1610,436871705521192977),(1611,38387305919409498479771664),(1612,3837377677628094578708),(1613,4353854987593880887321),(1615,463926291654434857),(1616,990910129816895584),(1617,38387305919409498815537198),(1619,968391031362732128),(1621,4686022498754461663263),(1623,8560320698774204096645),(1626,3984951630217771065385),(1627,819752450236145826),(1628,3911115112128210075664),(1629,1783495275789672464),(1630,9224389968582357172326),(1631,990910129817165977),(1633,250093812170479058623748546581),(1634,1071965574308085862),(1635,140204511576166),(1636,8781713139110066520108),(1638,8449568162992670687328),(1640,125909316288644),(1641,25993897523213369436422148),(1642,1648386740300103743),(1643,11073413173),(1644,563009330606350377),(1645,563006585048571949),(1646,1031448573777617060),(1648,3837233542096906035205),(1649,4686036009553611890738),(1650,572025878998425655),(1651,1062975420436652134),(1652,9076626847212990832787),(1653,7084364968207005712532),(1654,7416419876731041906841),(1656,106115154485396),(1659,14610042008051426533401),(1661,12148031637),(1662,468400752277372933),(1665,2535605763025968625873965122002960),(1666,360328107062009881),(1667,1765480877145907216),(1669,53330676416537),(1670,1139531664889217068),(1671,60755643707594021924831328),(1672,66498779292607692693209185),(1673,51682885672982),(1674,3984951630217771130905),(1678,139104999874656),(1679,1062960024790573152),(1680,999917329072070758),(1681,3837377657284981891077),(1682,128657693253728),(1683,31435871632023757810442248),(1684,1022435876964696212),(1685,80999801004296306214174724),(1686,1062975419295498403),(1687,68614473322459135542206566),(1690,3837170491702391414819),(1691,982955825293259964260374749202),(1692,106115154485408),(1693,4095668131704727093292),(1694,531472589483319315),(1695,10201243713),(1696,99517816127620),(1698,16980599013),(1701,35736879570961),(1702,869299743725199456),(1708,990910679035936864),(1709,9335115406340134608916),(1710,101167217672339),(1711,69823350825001),(1712,178677753790540),(1713,436884901003075609),(1714,32039855012065095822385156),(1715,1108014713231712358),(1717,9224389965831564861542),(1718,68916889258320926755881160),(1720,8117526766917120237716),(1721,3726688208735562776580),(1722,140204243247326),(1724,16980418773),(1725,486447590608248900),(1726,4095654622005155168305),(1729,16980598884),(1730,2072789),(1731,53332488216599),(1732,38387305919409498479984711),(1735,1071984268623028382),(1736,53330676473887),(1738,1031430429688012948),(1740,990910679572963476),(1741,999919527759446112),(1742,16980443365),(1744,1026930672377978965),(1746,12953510057),(1747,436884902143983641),(1748,572010485164728400),(1749,16980344876),(1750,178672921362436),(1751,106115624206432),(1753,6087889455221636931609),(1755,999917875270656096),(1756,9335183025764078002324),(1757,69827377741886),(1759,8154447287659701805158),(1760,619033495000543447372092186660),(1761,4058752127208035762198),(1763,534850550051423518200377278596),(1765,106115624271968),(1767,531476438915391558),(1768,106115154387040),(1771,55617339782617703767531593),(1773,869295895434625168),(1774,99517748903973),(1775,139104060522714),(1776,9076870049834910638119),(1778,455616642962529967501560479829),(1780,128657693294688),(1781,4353927053985891147849),(1782,125905155538988),(1783,14295515285),(1784,35737819283503),(1785,117112149655684),(1786,990909030103941189),(1787,38387305887873854989656080),(1789,486445941139087396),(1790,16019964363487499526471684),(1791,468429891147571245),(1792,218256615178265),(1794,68725651447861),(1795,563009334029361220),(1796,4630945797),(1797,74355727132377068313051238),(1798,53330676359185),(1799,101167217803426),(1800,32040113293503725050454064),(1801,1058473471150301353),(1802,1783494180103602273),(1803,8389402715),(1804,1031449121452834983),(1808,4353922552585622577225),(1811,8449577176790941769861),(1812,391843406298685448),(1813,3800421139085892444185),(1815,247727119315181573),(1816,69823350890549),(1817,572010484828872721),(1818,3800421132487614578713),(1819,7121298997547969486944),(1820,16624242828372074685399044),(1825,309514328670831210080892157968),(1826,8389484589),(1829,1031430429688012966),(1831,454910296507981849),(1838,106114684625049),(1841,12953329760),(1842,117110337872041),(1843,100064081485887),(1845,896281203341713493),(1851,468429891147571236),(1853,4353900032388126613551),(1855,14610258206123582955552),(1858,65288746528717261757423752),(1859,436893148548169759),(1862,16980475997),(1863,8389492787),(1864,68726255165485),(1865,968391031162069145),(1866,486444290798067732),(1867,563007134804385837),(1868,8389484645),(1869,454892702174224403),(1870,563009333223923732),(1875,38387453524891685003911241),(1877,574464631308560197744541761668),(1878,1026919682362613907),(1880,1026937276964839561),(1892,66498890031626628634001540),(1898,572024229798092847),(1899,14646953510047129419780),(1901,990909029164441747),(1905,128657693253836),(1906,15705284821),(1907,7859263336088862007444),(1910,572025880072536158),(1912,9076626847213796245663),(1915,3837359656632179630088),(1917,436900845800652817),(1918,436899746289295377),(1919,999917328065290387),(1920,1058471270181019780),(1921,564567156693471053444235296900),(1928,887266306565939270),(1929,117108861214852),(1930,454910297112125460),(1935,3837377684774920298501),(1938,3800421132487614603289),(1946,463926292661215268),(1947,9224435015574619676847),(1953,463901001746030614),(1954,4685936917165052977193),(1959,38388006913699795450445840),(1961,68726255525965),(1964,25993897577256564964868112),(1965,84023517546409379762479112),(1966,990909030104334517),(1969,828761847171793028),(1970,139104127500492),(1972,121504558719084),(1978,436871705521209361),(1982,55528894341140),(1984,4612235513113774563373),(1985,8449599694786998206597),(1993,38387195193896963911598121),(1994,3837359656632314044433),(1995,8389582956),(1999,391847256133115929),(2000,572025878663061566),(2003,54429986775078),(2004,9298059801251587727429),(2005,101167217803417),(2007,68726725288021),(2008,531454995149824019),(2011,15905841277),(2015,571992890495311913),(2016,3726571092053426774041),(2017,117110941868213),(2019,563006585048506404),(2020,463904850170945558),(2023,100617461899412),(2024,117110136520741),(2036,824258248618221716),(2041,12282405017),(2042,117110270763161),(2046,1842001386934575125),(2048,1135035763789889620),(2049,53332622811168),(2050,8449599696438547783828),(2055,125357748199465),(2078,819750800968704165),(2091,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d324fecabb1219 0x40c3774987930e 0x40e32a83a50e5a 0xc5408f85650189) (w 0x10bc0818761150e 0x17dc29d852d09f6 0x12f438180850b7e 0x415c26985810aa6)) (q (w 0x183437886e9037e 0x10652d84190082 0x157c06284fb12d5 0x40e09084d10aca) (w 0x1c3a08fc5eb117d 0x89451f44fb88b2 0x12ec5ec45538c22 0x34e46a68dca8977))) (q (q (w 0x16ec2fd45eb871a 0x136c70845bb8a66 0x1bbe39c836089b7 0x134c29d85810a01) (w 0x14046cc83868e07 0xe1e39f83868e1f 0x1a7a396c8c30e15 0x1a4415442418482)) (q (w 0x20b4046828a8553 0x230e731884c811b 0x25ae075856b1761 0x243a500c32912fd) (w 0x2a5442345c18b82 0x1e143c186af0c3a 0x118c4804a059d32 0x19ac32f87e10626)))) (q (q (q (w 0x1e2442384810c46 0x1d9c3b5890f191e 0xd346148a050e3e 0x3a647488aa3000e) (w 0x26ec388446380aa 0x1d6456e84fd0626 0x3a6474887950126 0x1c8c3c186a70666)) (q (w 0x36ec0688cba8127 0x152c049890f0b5e 0xd2c556885d0a92 0x3a4455182090426) (w 0x1e0c55283351d32 0x25466940938e46 0x197c04788cf0272 0x21ec51c81e307c2))) (q (q (w 0x2a8c0038aad1bfa 0x1542d78355019e 0x2546a58dfc812b 0x16bc6dd879d076a) (w 0x1541aa80cf0f06 0x11dc1598bc4812b 0xc4c38884b112ea 0x243c21c875915ba)) (q (w 0x211c2a4854b012a 0x1e0c35386af0126 0x1c9c19a8333154a 0x3a6474880070e46) (w 0x11e2049c94908c6 0xfcc5b54095893e 0x75c5a689350c36 0x38043e2888503e6))))) (q (q (q (q (w 0x13ac06480cf1076 0x78e2ea88a881a3 0x1102159c7e91151 0xc4e45888ad084a) (w 0x98439d88d10109 0xa5c31983a304ca 0xc4c340854f0d82 0xfcc20c80610566)) (q (w 0xc1404b84eb03c6 0x4bc04a80871a96 0xb6417c80c7030a 0xd2402f898d07c2) (w 0x4be1ed812b07aa 0x6244878b4f1791 0x4e40478095076a 0xf841ed82d9025e))) (q (q (w 0x15402f898d085e 0x98602f8900825f 0x143c17089971209 0x6a402a82610cca) (w 0x9864c6812d0346 0x68c130849b07b1 0x243c4f58aba84c3 0x263421782611792)) (q (w 0x98609781a900be 0x243c7008cbb1085 0xace1dd8bc903e6 0x15ec189c46d0d71) (w 0x21d43c184850873 0x38043918aa510be 0x11060498007069a 0x2992189c4690625)))) (q (q (q (w 0x1c8428889230cca 0x1e12231c4850f0a 0x16dc2318b3f0af6 0x21d4433885f0626) (w 0x248c33284468627 0x16dc240847d0a22 0x1e24390876b167e 0x28e42d783130f06)) (q (w 0x154049800710ce 0x34448043138346 0x1da4423847d01a3 0x1c3c187890ed6) (w 0x111e02f8c010b22 0x346600847f01a1 0x23bc3f288d10059 0x15ec431806b10c2))) (q (q (w 0x415c3c28917125e 0x16445e186890ed2 0x37cc0eb8b1103b6 0x118e3e281d50832) (w 0x344231876b16f5 0x76c20c800f088e 0x30043e281e303aa 0xacc220834b0626)) (q (w 0x68c099812d04c2 0x10bc09781a10352 0x1c02f898d0b22 0x32406780c700aa) (w 0x11ec23f862a8193 0x4e40578f5881a3 0x1792097c049166a 0x17642d441338ad6)))))) (q (q (q (q (q (w 0x28e465d83da83b7 0x78e2d78d4b1802 0xf6c31d81a30a1d 0x9863b387450f0a) (w 0x137442d88710871 0x9841da8cbb0fbe 0x1d9c3c18785090a 0x1d1431d878484c3)) (q (w 0xc3c00742b38ece 0xc7c33d8228861f 0x4e10080128627 0x6521a5cadd121d) (w 0x3b5c2ee41958602 0xb364db82cc8873 0x11061b782d707b9 0x2102223c68b11ad))) (q (q (w 0x2f7c241830106ae 0x111c48144638aea 0x11a631f8380888f 0xe02236c63d121d) (w 0x264c31f80cd05de 0x95c066cb83055a 0x18fc23685a3198e 0x274c1d680cc84af)) (q (w 0x235c48188eb04ae 0x1d746ba8b56819b 0x168c481846d019a 0xbbc21c8df0819b) (w 0x33448642579706 0x111c48640cd888e 0x95e6c88256855b 0x6bc1ee82dd1a55)))) (q (q (q (w 0x1f742ee83e107b2 0xd3419a88850f82 0x344c14988a8835f 0x8043e087f5021e) (w 0x22441b281af03f6 0x43e55b87bb000e 0x115456f82d51ef9 0x292c6898293116a)) (q (w 0x15ac1d5818509c2 0x69c5b485e107b6 0x22443dd8ab7021e 0x43e481800708da) (w 0x1b4403683250e31 0x177c25089610eba 0x43c236863f0ad6 0x235c06682ad1206))) (q (q (w 0x235c066810f1b56 0x11a4156406d855a 0x95c47540cd9206 0x3344818ab70f76) (w 0xd32036c8d700da 0x3363dd8ab71dae 0x19cc30786e90ca5 0x95e23985b4821f)) (q (w 0xe3419e818d1165 0x3d4c70b84da831b 0xacc1da897a85ab 0x2432159c1e30b5e) (w 0x24c003890310da 0x170c29242dd9212 0x37fa091c7630246 0x13c2f1866b087a))))) (q (q (q (q (w 0x2ecc41981890fa2 0xc04182820f035e 0x6b455183db07c2 0x26e419a8f7d019e) (w 0x2432027c2dd1212 0x24c02781af8d2e 0x1a9c747404f9212 0x1cec063891b069e)) (q (w 0x13c29c895b200a 0x24e00389030b22 0x240216ec5bd121d 0x1141ed40938126) (w 0x1e0c1aa82b70126 0x240c064834f0e46 0x169a022c04f000e 0xadc73d80450352))) (q (q (w 0x261c33287830e4e 0xd3c391835503e6 0x1c481804f0192 0x2bd2022c09300aa) (w 0x6a40d1894b04c2 0x199402283e107b2 0x1c8c39381f3130e 0x3241a783551326)) (q (w 0x240c02786190126 0x254a022c055000e 0x265432586450ed2 0xacc1d7883304fe) (w 0x269416c8619012a 0x13c0f983bb1a16 0x385c5d780cf0752 0x24e02280551546)))) (q (q (q (w 0x1e6c3c187690c95 0x17940eb86451a76 0xc1c04b83770f7a 0x342c4d286190126) (w 0xea402781f30776 0x6b470b8baf019e 0x24e02280551546 0x182430387c51c29)) (q (w 0x7cc1dd80930e3e 0x2ebc06783a9009e 0x24e0228aa31c2e 0x9f41df8199084d) (w 0x191412c81e312ee 0x20ac5c182d9139a 0x1c8c3c18d3b0e4e 0x26946858e011cfe))) (q (q (w 0x13c30c8e170752 0x1f044078ffd107e 0x33c049834d066a 0x2a8c02281ad175e) (w 0x147432a409580aa 0x5943af80c50206 0x233423b80c98a8a 0x16d452d8df3001e)) (q (w 0x19cc30682370446 0x25420687e90776 0x2094198856b0d12 0x24c700834d1cfe) (w 0x269400389030256 0xea427580c71a16 0x6b470b8baf019e 0x24e02780451546))))))) (q (q (q (q (q (q (w 0x1a2446680c920ad 0x39fc41283310ad6 0x2e14700834d1be6 0x296c0f982370446) (w 0x10343f483bb0c1a 0x269400389030256 0xea427580c71a16 0x6b470b8baf019e)) (q (w 0x197402780451546 0x27a408940958126 0x34ec3fa83bf0272 0x1e0c3e08077011e) (w 0x39fc39183350616 0x2e0c1a688211056 0xb6402786191c02 0x33c1d48d0b134a))) (q (q (w 0x2a8c0d68e17175e 0x24c04a8667008a 0x103c36c89ca80ef 0x1dc0f986391096) (w 0x13ac049865d012a 0xea40038903009e 0x2a8c70b8baf019e 0x35e44814045808a)) (q (w 0x2432027c04f000e 0xb52022c04f008a 0x349a027ce991b22 0x14242174047808e) (w 0x20da03bc2931912 0x4241b3407b80f6 0x25634b891c8127 0x2d02064cc331205)))) (q (q (q (w 0x1d846b340cf867a 0x66607c88e48227 0x8aa08cc3950231 0x183c08f41a989d6) (w 0x75e6f98ec8823f 0x384a0f1c31f1015 0x19cc62c422b8d02 0x98629f84b884b3)) (q (w 0x165213fc3291a3d 0x183433742b38d02 0x8f61c9823c856f 0x9aa076c39d01d9) (w 0x14f4210426b8446 0xbbe38e836885ab 0x382a185c39d13ed 0x1d9c3cf4325871e))) (q (q (w 0xa663408298866b 0x2e4a1b3c73f0d85 0x13140a243698e92 0xe061118494828b) (w 0x122a14ec53f0539 0x19b445443af8c1a 0x10e61cb855c8843 0x185a086c7570219)) (q (w 0x329c5f6443d8ea6 0x8b6773822c888f 0x2e1a22ac7531bd5 0x1d2471044698e9a) (w 0xc8e03b832288db 0xb1a0bdc17d02f5 0x1d143ce42c7876e 0x40e1a2810288f3))))) (q (q (q (q (w 0x652049c7570125 0x1d4c55a4195808a 0x7863a981e088fb 0x2c7a01ac32b0069) (w 0x1d14671432b8ce2 0x12063a988c688ff 0x243a245c52f13b5 0x1ddc48744958eba)) (q (w 0x127e3bc890e8937 0x243a25cc759121d 0x1bac48744db8f5e 0x1386379890e89bb) (w 0x243a27ec7ad121d 0x1be448743c5878a 0x15762e5890e8a1f 0x243a2bdc5c7121d))) (q (q (w 0xf2c48743cd879a 0xf1e1e3890e8797 0x243a1e4c3c9121d 0x171448745958dea) (w 0x16a63db890e8b4f 0x243a2d7c7b3121d 0x1ec448745b58f6a 0x170e3ca85d28b7b)) (q (w 0x17422e2c7950df5 0x1e542e745c78f2a 0x173e3ca877a8b97 0x19321e9c79507a5) (w 0x64416e8ad31746 0x12dc23586850be6 0x1b7c34a834a8323 0x174e2c989128ba3)))) (q (q (q (w 0x366a2eecad3149d 0x6e404245df8392 0xb4a304c5f7173e 0x1ac055461780e6) (w 0x196c2e0842e8c77 0x184e30985950b7a 0x14e02980e702b5 0x149c31ec19b0b95)) (q (w 0xfc0108c928a4f 0x1a4a31fc0b513e6 0x1624511464b81d6 0x19be2c08a228cab) (w 0x1a2e29d80eb1299 0x1b4a025c6790095 0x1a4e38a85f90372 0x2a4a0b9c06b02e5))) (q (q (w 0x14b400e85c10916 0xd2c662448b89a2 0x1ae633c8a488d2b 0x59a04ec09d097d) (w 0x1b060b682d31d5a 0x19cc36a86e90e59 0x1a5c6a284370d92 0xe9c31e8d20886f)) (q (w 0x7b630a81ec8c7b 0x117e22f8eb108c9 0xd820c9c19b0325 0x119619f81ed09ea) (w 0x16842e08da11209 0x40f413884651206 0x16bc2de83c70aae 0xd2c25c856b0d9e)))))) (q (q (q (q (q (w 0x11da27ac6790ce6 0x13d4361c49f0936 0xa1c102890889eb 0x123415f82f91152) (w 0x91c32e867309ea 0x126438544f58696 0x157423b842f095e 0x16a4328849f0936)) (q (w 0x32dc1e486150b5e 0x18561a584b9158e 0x40f413884650b41 0x16f41e385570bd2) (w 0x123438986c30b5e 0x12e41a584f50c2a 0x161423b42718d9e 0x2432246c49908cb))) (q (q (w 0x1a9c2b5869718aa 0x3a40c7836289eb 0x16d22d0c19d053a 0x2b1a364c495078a) (w 0x372c1f883190b42 0x18346b545a183a2 0x1b5624a85bc8da3 0x1b6633d82690529)) (q (w 0x1bae361807508ed 0x16bc2f4819d1b1d 0x67633d84b90b7a 0x56c0a885350251) (w 0x2a401984668253 0x27d2019c53f00ba 0x212054c685096e 0x15c379c3c9078e)))) (q (q (q (w 0x15e17b85c5042e 0x1bd645c803911f5 0x2aa237cc6990919 0x2aa237dc3990652) (w 0x1af424647078e0e 0x253c65a892a8e33 0x1d4e62a871d9172 0xcb438c8dcb0de6)) (q (w 0x1a5c3838713057e 0x240c37c86a70ad6 0x1c72383c6fb0b22 0x240c37d82bf1ed2) (w 0x1c7634b86a70b22 0x1a7438e84b90b5d 0x1a5c15f83e30b4a 0x1c1e38386f90932))) (q (q (w 0x12f41f684f50de5 0x1be438387130bde 0x1af427a86ea8bdf 0x31ba2f7c4990bde) (w 0x17ac27a84b90c2a 0x1c4c15f87190b4a 0x1a5c25b80a90cf2 0x2aa227ac6f90932)) (q (w 0x184c2d7827106f2 0x19ec38286f90d3a 0x9c625c84f50bde 0x9c423b855b00e9) (w 0x1d4c2c942718932 0x19cc33d8271091a 0x164448184f50bde 0x9c6353856b0d2e))))) (q (q (q (q (w 0x253a1bcc39b0b41 0x740ef44f59336 0x742de41df8b82 0xfe45d545a18b82) (w 0x24ac4a789370cd6 0x15ac5d589028b4b 0xfe448145ef8d4e 0x11922f7c5910bde)) (q (w 0x257c2de44658d32 0x1ff40c0815c8c27 0x2bc4c587c709c6 0x7f430985a30a22) (w 0x168449184c303e6 0x2c4c1ff8021018e 0x2d1c5aa86a70b4a 0x248c3a4856b1242))) (q (q (w 0x17bc36186f90b42 0x126424685930d12 0x236a0aec6970b22 0x12342c9815d0d22) (w 0x16442d285ef1242 0x57634b856b0d4e 0xd2c361819d1159 0x5745ad866b201e)) (q (w 0x9c4471415d8932 0x164c61f891902d2 0x16bc45a84770756 0x126425c819d00ea) (w 0x1f1459f878080eb 0x23dc2b0836f04aa 0x34f42d486d50756 0x277421285a30a26)))) (q (q (q (w 0x2d1c01083f500ea 0x24f43a48b550986 0x1694353856b0b42 0x249c34b856b0d4e) (w 0x57436185911266 0x1c6424c84650932 0x57624c87fe80eb 0x60624a83cb0b5d)) (q (w 0x22e212ac78909e9 0x1a1412a83f58f12 0x1d4353856b0cf2 0xae42c9869702ba) (w 0x14e43c487e284ab 0x169c2d480a50bf6 0x1a5c25b83f50bba 0x14fc2c8845e814b))) (q (q (w 0x1a9c2b58433014a 0x1d425b87130932 0x2940ce83f4814b 0x296353856b0d2e) (w 0x253a0cec6a71385 0x164c34b819d051e 0x19b461f8918851f 0x16bc12383ab051e)) (q (w 0x164c34e84b90ca6 0x12dc38982f90d36 0x67427a428f80ea 0x1a5c35380a5051e) (w 0x16a2052c5930d3a 0xcb456386f30b4e 0xae412a8713014a 0x2960ae8075096e)))))))) (q (q (q (q (q (q (q (w 0x5762d485a7158d 0x1682052c5850149 0x2fc424c80a50d86 0x1e2c44840a58b0a) (w 0x95659680a4833b 0x19ec66289c918dd 0x15ac2c885a4851f 0x161412a899d0d4e)) (q (w 0x2ca447342b98d2e 0x1a9c4cd8c5704e2 0x2a445c82050cda 0x126423b86990572) (w 0x16143ec899d129e 0x95434b8591126e 0x117c735894084e3 0x12dc4cd8679088e))) (q (q (w 0x168c34b8937129e 0x9c444f853f0bf6 0x2a445c85911cc6 0x1f6405287450d4e) (w 0x95423b8699133a 0x12dc34b84990b0a 0x164406442718572 0x9544ce8271123a)) (q (w 0x9c634b80a50b0a 0x4644c842b98e1a 0x126c0654119872a 0x2d1c4a085a1093e) (w 0x155c2e184da8197 0xfd613885fb0e22 0x18ac313868d0d75 0x164438743ff8032)))) (q (q (q (w 0x1b94281444781ee 0x167465f445f99d6 0x1a5c064801b120a 0x3c47e788ea88cb) (w 0x117a232c4650192 0xf5429784d101ee 0x242423280c9120a 0x232c6df863c88bf)) (q (w 0x32422f89050a5e 0x19342cc8f5c88bf 0x1cdc3b9877508ee 0x36e222fc0c908be) (w 0x180c314448d81ee 0x21840f983f30f92 0x3dc2bf8ceb0a0a 0x1a9c5ff854909a6))) (q (q (w 0x400c2b5848d0f22 0x6b422f85ab13be 0x224406484df07aa 0x1a5c486890908ca) (w 0xcfc4be445f921a 0x224473389a488cb 0x1a5c0648e65073a 0x117c464890d08be)) (q (w 0xa0c733445f8192 0x4ba141c0c901ee 0x88418385450a12 0x1a5c4b28967035a) (w 0x240445489090092 0xd741b0889103e6 0x3dc733833d1f9e 0xec41da83b30192))))) (q (q (q (q (w 0xa0e22f890d0506 0x32fc475801b1209 0x3dc2ce88d31f9e 0x243414186970192) (w 0x3ac5cb89048507 0xece475859d0036 0x55c26080fd06d1 0xe5c2ce80eb0a02)) (q (w 0x14f402e83b30526 0x235c17988a882af 0x137c21a815705e7 0x55e14189090192) (w 0x22441b4c04511ad 0x204a0abc28302ae 0x1a5a038c0eb00e2 0x1fc454415782ae))) (q (q (w 0xfcc5218a3b0286 0x32439b8c730a0a 0x10bc3c780451122 0x22442ce80eb1762) (w 0x324436820f008a 0x360c4f880c88287 0x2e7432541438286 0x55c0a188d68767)) (q (w 0x11412141438506 0x50e0a1890c82af 0x303a121cbcd02ed 0xa0e44f89411686) (w 0x39e03780e702ed 0x10ba22fc34b0b5d 0x240a246c6510b42 0x16e2271c0070b3a)))) (q (q (q (w 0x21941bb808f1c52 0x3a647a9885713e6 0x1ac43358e0689eb 0x3e0c48689011212) (w 0x26c437841107e6 0xd0400780071206 0x155e6048369067e 0x1a7c3538b451341)) (q (w 0xfcc18f833f05a6 0x24043358701170a 0x3e0c484886f0822 0xcfc1a0800f0136) (w 0xda445480071206 0x158413b8cea8ac3 0xd044378557170a 0x1c481809b0256))) (q (q (w 0x26e1b4833f07aa 0x155e00385911205 0x1c48189a50b21 0x6b42c845618136) (w 0x16ba2bfc0071206 0x16042c6847709ba 0x23ac3d5890909ea 0xb6448687850ed6)) (q (w 0x15841d58e6707c2 0x15ac19e87390e66 0x15fc003890306d2 0x1c481859d0136) (w 0x13ac45f44f58136 0xd04007873d09ea 0x1c4818369067e 0x138e271809a89eb)))))) (q (q (q (q (q (w 0xbf44868d030f09 0x155c1f083db060a 0x15ac2bf84f509c6 0x17042da409b8136) (w 0x24342b58be089c7 0x1a9c03782d289eb 0x1644454803d18aa 0x228c119856b057e)) (q (w 0x3e64f180f909ea 0xa241958b911c71 0x12408081050212 0xf841bb897a820b) (w 0x13d604d89c68513 0x155e39e8caf13c5 0x12e437986c308bd 0x22fc3558dec8ac3))) (q (q (w 0x221a2bfc60f0446 0x13ce2798419150e 0x16061e284950b5d 0x22322ccc1c50be9) (w 0x3c422d2c8d51936 0x14ec2fe8b9b0942 0x12e421285a503a2 0x267c2d185af0b02)) (q (w 0x170e2d485c111be 0x109434383930b49 0x19ec1d245ef886a 0x3d400785ef024e) (w 0x220c29d83e901c6 0x12c438882b50d96 0x170c39b849b08ee 0x267c46f82dd0b46)))) (q (q (q (w 0x16a42d38ac70b82 0x1a9c4eb87d8824f 0x1a1425b86790e22 0xb7409388db00be) (w 0x49e2d485a7158e 0x11dc46d849b0b85 0x49c389848f096e 0x16a416e85a7158e)) (q (w 0x27cc04b8ce0824f 0x34143cb847b016a 0x23546d288a50092 0xcd4084860705c2) (w 0x370c26686430c92 0x109423c85b30b62 0x239c3b387450cca 0x23aa04bc8db0d2e))) (q (q (w 0x1fc4548e310226 0x15ac075850707e6 0x15ac6b640b5979e 0x13444488bcf0a62) (w 0x23fc0648143008a 0x222a089cc7108e6 0x2d429d8e171826 0x12143b380550d12)) (q (w 0x22444848bcf1576 0x3240a180450226 0x148c1ec40b591fe 0x3842089c27913a6) (w 0x2f7c3b4848308c6 0x31ac2ba82c31f5e 0x21436988a084f3 0xe0e1e58382856b))))) (q (q (q (q (w 0x6fa231c1d317a5 0x6fe1f483eb0622 0x6dc0e386db1bb5 0x12540c6431187ee) (w 0x12f42b0418d878a 0xfde1a58713091e 0x5da23dc74b0f85 0x2e72039c59b00e6)) (q (w 0x111c2c887d70a72 0xe41a5448381ee 0x385c4f945238dbe 0x4047ba43038606) (w 0x2c8c69a89f31316 0x3ec469b43038606 0x211418182fb049a 0x2e743eb42fb8e96))) (q (q (w 0xc0e62a856b01ee 0x110c16981f30655 0x1241f987011dee 0x259c16387cc8657) (w 0x3e41b081f308b6 0x1d2c3be87d70ad6 0x1a9c19580f70806 0x3e6201801b0606)) (q (w 0xb1e2fc82550e21 0x2b1a181c4db0bf1 0x70c1f583f10792 0xfd42fe432b8736) (w 0x14fc4c18d0e87eb 0x28401445b383a2 0x28616e86c88053 0x185a2e1c0d316a9)))) (q (q (q (w 0x3ac1d945ef8b2e 0xf9a1d9c5910a76 0x1b6a303c31b0726 0x18561f586138792) (w 0x27ec3c2461787e2 0xfda314c76713d2 0x370a321c3290cf6 0x4245b9842519aa)) (q (w 0x1a362e08c488d0f 0x1a6673183c5178d 0x17ca34dc5a70539 0x123c2b0469d84aa) (w 0x1aee33c86b90d57 0x1bbc0578b5d0b5d 0x82c25c87271ae6 0x3a54330862303e6))) (q (q (w 0x1d2c1fc866d1666 0x131c0a78af08cc3 0x15e4330414f8e4a 0xfe429187871002) (w 0x54c2e080be8cc3 0x13740c040bf8bee 0x11dc04280bf02a7 0x169c16e84bd0056)) (q (w 0x35642fb85fd083e 0x31cc0e2870102de 0x14ec32580eb0b22 0x82446b402b88d6) (w 0x5be484866d1606 0xd5403f84e71549 0x13a203fc8d7069a 0x1dfc395899f0b82))))))) (q (q (q (q (q (q (w 0x310c78a80b10ad6 0x7e446d814f118a 0x824310861d0416 0x5bc35486af00fe) (w 0x1fe484866d038a 0x186a058cc651201 0x23f4255810d04fa 0x2f9417f83070aaa)) (q (w 0x1c9c42b8839109e 0x19b41fc86271002 0x344a0a7c9091202 0xf442158353015e) (w 0x9742558015087e 0x213c5f282ff060e 0x181442b8839101e 0x3cd459e88010c4e))) (q (q (w 0x1aa4336812b07f2 0x3f3c47740158d5e 0x1aa4357814f002a 0x3a409589090162) (w 0x1984480401580fe 0x24b2058c8eb1212 0x1aa4621877f158a 0x23ac480874b0d5e)) (q (w 0xe4405886210c3a 0x7cc10581f906c6 0x242403f80e9002a 0x2af431d8084802b) (w 0x169c369891309c2 0x12dc2fe85fb04e2 0x71400a807f8a7e 0x201410a401591fe)))) (q (q (q (w 0x7c3028cc30f7e 0x3a5431586231af6 0x22a2058c3f90cd6 0x7140154015802a) (w 0x54481802b8b22 0x8141808be4802b 0x5be49d8908829f 0x17f20c0c3f915b1)) (q (w 0x22b429f84b71386 0x53c35881c50302 0x4ac47f80150842 0x37740b7420b9212) (w 0x240c2c8853b1b32 0x53c45280e90416 0x23fc00a84211d2e 0x32a00ac12b1212))) (q (q (w 0x540d740cb8ad6 0x53e34b88b8802b 0x24420b7c8f90569 0x504489420b9436) (w 0x21416e84e10ba6 0x14e40dc81c90be6 0x5062c8846b096e 0x6e40e484ff02dd)) (q (w 0xe1c3628ceb0be2 0x3dc38781410906 0x1a5c44f41418b22 0x235c336815682df) (w 0x5044848d3f02af 0x5447f8d3f1206 0x19e458b871284bb 0xd6448884b704fb))))) (q (q (q (q (w 0x240c4cd84b90696 0xad6358866d040a 0x10bc33e8de11331 0x12e41a580f71942) (w 0x2444105899b11b2 0x1644358866d040a 0x9f2105c893056a 0x214270827b0972)) (q (w 0x12dc23581b90392 0x1ac415a85910416 0x2424336825d040a 0x320a0e4c095002a) (w 0x1cc42d18a3b0896 0x14042f983f30c9a 0x14e425b866f0a0e 0x3f04143892b048e))) (q (q (w 0x3dc65089410e92 0x240c2c8869711ce 0x24fc0b78045000e 0x81433681c90602) (w 0x72600a890904ba 0x1144528141134d 0x72445580151112 0x22e45978d1c8283)) (q (w 0x7cc0a084211276 0x269c45280f706c2 0x22ac44480450136 0x5648480150392) (w 0x1a6a0a0c53f08a1 0x1cdc2d040838106 0x169c2f485d28393 0x13742d0420b89ba)))) (q (q (q (w 0xf34042425d8936 0x19342c6850684f7 0x9f629c866f08ee 0xad607489f906c5) (w 0x1682183c34b1091 0x27141af84e10e72 0x16a453a8cc486b3 0x11ec08483ab048e)) (q (w 0xf3602a833316e6 0x33121c1c2650705 0x7141d9442184d2 0x6e42d3850a8897) (w 0xe0e24a83828373 0x1e0c2308579167d 0x114655b8dfb0f12 0x23cc255cbc31705))) (q (q (w 0x11f425588ee89cf 0x1abc190830709ce 0x3a6463584510d4e 0xc860a588d7156e) (w 0x12ae2c9858f0dd5 0xc86190865f060e 0x17440f084ab1091 0x1fe0e2807e83c3)) (q (w 0x786495866b03c1 0xc86190894100fe 0x1a9c183847d1201 0x1a52183c29308a2) (w 0x10bc183865f12de 0x1fe0a588d700fe 0x14c74280bb061d 0x7141cb853f00ba)))))) (q (q (q (q (q (w 0xc8403f829303c2 0x17da029c19d1206 0x14d42e081c50306 0x1a7468f407f84ba) (w 0x73c6db40bb896e 0x23fc03f8052839f 0x23fc0ce8909002a 0xd2c33d871280a7)) (q (w 0x1774219834a80ff 0x78625b808305d6 0x602183c69111ad 0x3f1c21441818cd6) (w 0xd4c41d81f31432 0x31ac74c84d706c6 0x23bc07485470f52 0x7840c080071246))) (q (q (w 0x5020f0c307073a 0xe0c3a789010066 0x60434888d7067a 0x5448481e1072e) (w 0x1fb446b403391fe 0x162a187c8fb03c3 0x19ec32885ff0e7a 0x10bc01b84b90ba2)) (q (w 0x250421a866b07f2 0xc8440f892a8643 0xc86187839d01d2 0x3cd42e8842f0841) (w 0x10cc4b44421886a 0x24ac02e82eb0106 0x250446b820f0842 0x133c5484421872e)))) (q (q (q (w 0x10bc01b826919d2 0xde1cb843507f2 0x704742831d001d 0x24ac29f805d01da) (w 0xcf41c1874f006e 0xc8424a83970842 0x23fc00a80331282 0xc5c14e40339212)) (q (w 0x24240c089010176 0x5401985350b82 0x25b40748358806f 0x17045fd830f073a) (w 0x1424149801d0a6a 0x544848033006e 0xa82019c0531206 0x2247e382bd03fa))) (q (q (w 0x286449c85550852 0x20ec1a9817b1032 0x3a64635851508de 0x223c2a387a909ae) (w 0x1c0b781810d62 0xd2c77885dc806f 0x212044c49504d2 0x379401a856b0372)) (q (w 0x12dc044865f0866 0xdc19e838f0706 0x1534358888d0aa2 0x5bc00a82c10302) (w 0x24244818053000e 0x17ca01ac8ff0066 0x5bc35884b71386 0xd42e08533000e))))) (q (q (q (q (w 0xcc0b781810a9a 0x240c003890900a6 0x1e9a019c69711fe 0x9540c8403581ee) (w 0xac01940378a72 0x16445d4402b9122 0x4ac01a88d680a7 0x2261b2809b008a)) (q (w 0x29f4722864715b1 0x2ee35887830ed6 0x3b605d866b1201 0x23fc484808909be) (w 0x285423540898066 0x25b4208800f04be 0x9f4029850709aa 0x164407b80890a72))) (q (q (w 0x11400a88d70136 0x17ca044c03311fe 0x12c2ee82710b4e 0xaa0bdc4b70696) (w 0xd2044c90d0112 0x5446b8191900e 0x26c022812b0066 0x5ea0dcc8ff0056)) (q (w 0x2ec32f84cb0a72 0x242401984df002a 0x6e447f802b008a 0xdc79b85ae8177) (w 0x29e450a84dd0e62 0x9f4029850718e6 0x3dc2c8853908d6 0x24240dc80bb01da)))) (q (q (q (w 0xde01984df002a 0xdc47388c911f5 0x5401580450112 0x5634b803311fe) (w 0x2fa015c2bf1855 0x192c2fe817108b2 0x398c29d80eb0766 0xfc2019c591002a)) (q (w 0xcc1d2883d0c26 0xce00a8e630906 0x205c0c780290251 0xd8c55485b307d6) (w 0xa673180e90736 0x36c0a48a8d0c11 0xde035817702e6 0x148c25e85d308ed))) (q (q (w 0xe9401b85850712 0x1bcc1e386db07e2 0x1d6c73183650792 0xdc1f840539cc6) (w 0xf2437983c70db6 0x5a43ad80899cc6 0x14c45788a51112 0xd940198e6307aa)) (q (w 0xb7423b4053802a 0x12f425a85d3058e 0x1bcc36d80bb8a46 0x398c3ad8e630792) (w 0x22c30a8aa8817f 0xf547318053017e 0x17041fa4053802a 0xf2437984bd039e))))))))) (q (q (q (q (q (q (q (q (w 0xe6c30b40bf83a2 0x3ea45a340db83a2 0x17a44a080ab00b2 0x32a02cc56b0b82) (w 0x24ac1fc8f350b2a 0x1ac28b805904c2 0xf2437980890db6 0x12440bb405983a2)) (q (w 0x17dc2fc84770292 0x16542da8517093e 0x16a436f80390972 0xfb40df86db0b4e) (w 0xd94019893700b2 0x36c473820903a2 0xce48488b9002a 0x12e424d85950b5d))) (q (q (w 0x14c019816e80b3 0x14e1028b828067 0x14fc4818cb511b5 0xa456380bf0a76) (w 0x14c1e486b106ca 0x14e4488909002a 0x398c1f6852302b9 0x14e019801500a6)) (q (w 0x2261e48ac7017d 0x222401487ed1149 0xd9400a890900a6 0x23aa019c90d0066) (w 0xe544754053878a 0x2fe00a8053037e 0xf14065c2bf1b5d 0xcc00a80bf111e)))) (q (q (q (w 0xcc0298014817f 0xa601488d480a7 0xa206dcbc11211 0x74401980db1896) (w 0xa602980bf002a 0x229c029c3c51895 0xcc00a81d10052 0x36e5e088888053)) (q (w 0x223c06d818d1119 0xcc00a89090052 0x23aa014c1af017e 0x540e986db0176) (w 0xce00a83c90de6 0x2ee2d386db1b5d 0x2ec2d484e10f31 0x36ba019c0150066))) (q (q (w 0x5401980bb878a 0xce4548015057e 0x91c33e8fa711dd 0x17fc35d842f0cb6) (w 0x19b4358899b1806 0x136c27e83ab040a 0xf2456383c50b82 0xd2c56382c6817f)) (q (w 0x74c05f899b097a 0x2fe35883c90de6 0x91c33e847b1245 0x16bc21787350cb6) (w 0x266c62b84b90d76 0x81433686b10a46 0x91c33e40db817e 0x10bc47787350cb6))))) (q (q (q (q (w 0x12e41a586bb0b5e 0x170456380db1336 0x2fc10286b10b4e 0xd2a06dc909002a) (w 0x36c076c5a91336 0x242400a80bf0d62 0x196c137876e81b7 0x117c33c8735085e)) (q (w 0x2b1c4cd83f70696 0x2fc35885a70b82 0x36c24a8909002a 0x2fc07680290066) (w 0xcc3588029002a 0xa648688a91212 0x1ac0b980bd02ed 0xa4428684768067))) (q (q (w 0xcc2f483890156 0x784475403380d6 0x74c1e485e70066 0xe641e282dd0de6) (w 0x118c48480150052 0xce00a86f30052 0x177c055c4dd1bd1 0x179c25e82c70bf2)) (q (w 0x1bcc0e980290792 0x36ba019c033002a 0xa401980150652 0xc6c6d74015921a) (w 0xce00e84e28053 0x13a00ac6970029 0xd5c486404f9c1a 0x22a44848903002a)))) (q (q (q (w 0x12e43a040bd91fe 0x2e9205fc5ff0c02 0x385c19b80210502 0x1abc4d483551cee) (w 0x19b41048b030d52 0x242426f88d701b7 0x23aa076c0bd002a 0x1cc20f404f809e)) (q (w 0x14145b38881029a 0x3c4387853d070e 0x13fc0a68faa8253 0x14f4380812902ee) (w 0x3c41c3870f0a0a 0x13c00a4129916e 0x2f2027c8ff1212 0x2244076804f1fea))) (q (q (w 0x62027c8a9121a 0x18942bb86031ac2 0x2f65ac8b130c56 0x19b402481050271) (w 0x91c07e812481db 0x6b4024867d0272 0x41604d836103e6 0xbfc65c8e8713e5)) (q (w 0xf841ed8d4b1c2e 0x1c05e86a90d5e 0x7cc08281ad0cda 0x3dc01a8361092a) (w 0x2424095893f06d2 0x1c48180150136 0x1f5a05ec04f11fe 0x18ac24d83f32002)))))) (q (q (q (q (q (w 0x41607b83871b82 0x1ac3eb8f010b3d 0xf2c6c380850ad6 0x285c1c5812f02c2) (w 0x91c2a280fd0a12 0x88409c82f905fe 0x10d402489670cfa 0x3dc0d6809b0256)) (q (w 0x8cc0f9849506ca 0x21541ff4125802a 0x12a4428884f106a 0x6b400385e501a2) (w 0x1b0c05f40d18cda 0x1f5c1f984090c4e 0x49449580d10ad6 0x1a9c5fc835d070e))) (q (q (w 0xd840f98015020a 0x239c33680f70136 0x22ec4848007008a 0xd41b0866d03e6) (w 0x1f8c07b809b1212 0x247402288e70256 0x247400a81ad16d2 0x19f2027c0bd009e)) (q (w 0x22a205ec0491506 0x12e422f404f809e 0x13e256804e817f 0x3463c68b250f1d) (w 0x2452082c5971ec9 0x299c5c24125804a 0x1a146768a0912e2 0xd82097c53d00ba)))) (q (q (q (w 0x206a0a4c4651a82 0x52c46b414d8efe 0x5861eb844082bb 0x5ce156814b1121) (w 0xa2412d84550b71 0x58456582d919aa 0x2c0410980d90436 0x7fc1998e111b22)) (q (w 0x1fbc42b8b031326 0x1f2443488451022 0x1d2c5ac846f10fe 0xf6c16c83be82f7) (w 0x14442ec85ad07c2 0x5ec06c80af10ee 0x21145d287ef105e 0x84c2bb8b5904ee))) (q (q (w 0x1c8c1a787211606 0x14c474c80550f06 0x2c0431183f312e2 0x52c26f878911ae) (w 0xeb44f940af9122 0x36670b8d910226 0xe5c14984250db1 0x9dc3ea86a311d6)) (q (w 0x188406c8943063e 0x1c7c1a68f1f03e6 0x1abc3548785154a 0x2bc46b814d1dfa) (w 0x188a057c8910296 0x15bc38f87691aca 0x1e243c182130aee 0x224426f815d1606))))) (q (q (q (q (w 0x390c0b0858681b3 0x385c42b821b1c22 0x1aa413b8055154a 0x3640a588d70d5e) (w 0x24041cb837a8227 0x7cc089815d91d6 0x52c46b8aa5069a 0x1dfc32789428227)) (q (w 0x137c0a588d70226 0x5cc44880af01b2 0x91c4aa8296815f 0xd2c64580ad1596) (w 0x7fc4c987eb0972 0xc7c5c181f30426 0x57202ac05509be 0x1e0c391834d03e6))) (q (q (w 0x4bc480405580aa 0xd3455288eb072e 0xc7c02a861f1706 0x235c335865f0cba) (w 0x5cc05788910296 0x23fc02780151212 0x6441b44055921a 0x240c04d812b009e)) (q (w 0x15647f8055000e 0x5145d585730161 0x30c02a40af87f2 0x2c6092891080ab) (w 0x1afc46b8e911219 0x366027890900aa 0x2232089c7a90a31 0x2352092c3691d22)))) (q (q (q (w 0x140a097c88f008a 0x1344297868f1a5e 0x3d4c74c85da828b 0x6042a6415d9c2e) (w 0xfcc68841619206 0x19ac53e8ad90ad6 0x48426c417382c2 0x8742a28fc7001e)) (q (w 0x664503822d03e6 0x2254477809b071e 0x5860b080f702e6 0xc94067805b04f5) (w 0xe3c6f283830cbe 0x23042ba8495067a 0x1c840bf405b9206 0x33c479878315ea))) (q (q (w 0xf841d582fd060a 0x22447cb81ad134a 0x33e07b834b028a 0x1da42bb8d6515b1) (w 0x1e0c3c482110ed6 0x33c32f86b11f8e 0x58421a805b09be 0x2434358812502ba)) (q (w 0x5448488ff01b2 0x13e2568055009e 0x1e202acaa1042d 0xf5415a405b81d6) (w 0x235c66d890c80f3 0x1bca067c909095a 0x28cc1f480d9838e 0xfc2092c3990652))))))) (q (q (q (q (q (q (w 0x22a206cc3e901b2 0x33c0278145824a 0x8147e3890c819f 0x33e48484ad019e) (w 0x7342de851b0b99 0x1b0c41883c915c2 0x1aec38683ef097e 0xd2c194807f091e)) (q (w 0x12e402780150cf6 0x113c495415d819e 0x2f1456386bb115a 0x12e422f85810792) (w 0x3e0445c41618696 0x1d94361848f0652 0xd2c32e866b02c2 0x5ce54e890c82c3))) (q (q (w 0x5720b0c20f02c2 0x22b4490839f01d6 0x2fa0aec04f0386 0x1584075853d10e6) (w 0x2b1c19688af0792 0x19ac0ae86bb0652 0x33c1a5804f1212 0x1aec19488a8817f)) (q (w 0x2fc0b9415d8696 0x83c067801502c2 0x12b402781c31212 0x71c56386aa817f) (w 0x23ba0b0c34b036e 0x1aec44a892b090e 0x117c2c083c9158e 0x22b20b9c34b0972)))) (q (q (q (w 0x1b0c0ae848f0652 0xd2c32e866b02e6 0x5ee74b890c82bb 0x33c027801502ba) (w 0x2fe05f84ad1212 0x242405f866d02f5 0x237a05fc8d7095a 0x57607e8109074e)) (q (w 0x1c4c2b080a707e1 0xd2c33d8329091e 0x2fc0278399019e 0x12bc2b040a79152) (w 0xd2c33c84bb0e16 0x13c19580be82f7 0x606367890c82ff 0x5540788c111205))) (q (q (w 0x3dc44141558736 0x157432881550172 0x1cdc3b2819b15de 0x117c2d484990e6a) (w 0xcb418c83c90ac2 0x19e435d817b158e 0x55625c834b0d62 0x80c17d81a501d9)) (q (w 0x2d642bb88911202 0x19b41028b53058a 0x63447540ed8d62 0x5540bf80ed02f7) (w 0x29c05f80cf009e 0x29e00a81811212 0x1bcc36d806b0d81 0x2fe053804f0792))))) (q (q (q (q (w 0x21aa067c31b1cb9 0x5da076c9d31136 0x4b6063812d0266 0xdfc21581310889) (w 0x11843e088671072 0x4c60ff81090202 0x21ac53782e104a5 0x306409881371622)) (q (w 0x4c61998c29146e 0x4ce06c81c30c29 0x4cc06c831b1111 0x13c1cf88a88267) (w 0x29c02781331122 0x19b457e80908267 0x11d42cf40918412 0xf1c1f180bf00d6))) (q (q (w 0x1d6c053804f0de6 0x29c02782770d4e 0x4cc1048351018e 0xafc60540bf9212) (w 0x2c4c010857501da 0xd440e180bf0c56 0x29c4758209178a 0x604336804f072a)) (q (w 0x235c4848133002a 0xafc06c40219122 0x29c0278021017f 0x36633d81608043) (w 0x19ac250812d0261 0x1964620890100fe 0x21c035886b1852 0x1bcc45488eb178a)))) (q (q (q (w 0xafc1f683ab078a 0x24041e6890480ff 0x3642ee857b0866 0x4ac47583a508ee) (w 0x163c2e983e50b52 0x21427082bf0e22 0x22a206cc1c7036e 0x178c25080d90726)) (q (w 0x21427085a90b46 0x6840db81c707ca 0xafc584407f80fe 0x15ac58e890081b3) (w 0x178405e85cd08ee 0x168c39c849f0936 0x138448185a90b02 0x71c04283c5092a))) (q (q (w 0x91406c81a1036e 0x1fc13b8209074a 0x2424053804f0256 0x13c05f80150042) (w 0x22ba010c8d7014e 0x1e60a580790e36 0x222444b80f71145 0x1e61ea808b00f2)) (q (w 0x84027832b1121 0x2f61cc88a880ff 0x36602781450041 0x3b63a0801d0a89) (w 0x1f5a096c58906d5 0x4c607b859b082e 0x60402780a70079 0x5ec03f801501b2)))))) (q (q (q (q (q (w 0x23fa00ac04f0042 0x374447540218286 0x18f40968d20809f 0x54553818080ff) (w 0x3a407b8896814f 0xe646ae896c81b3 0x3fd4453412d974e 0x16a099c8af1112)) (q (w 0x341c5dc405b8386 0xe7c02d41378ea2 0x1dd40828dde80b7 0xa5a068c6c701a2) (w 0x191421182470396 0x14dc66486df099a 0x2454200805d0d0a 0x324053891d1222))) (q (q (w 0x197c30080150e8a 0x1541f441059212 0x283c480805d0d0a 0x4141cf8365014e) (w 0x6c05380c9141e 0xdb44954105802a 0xe7c36783131282 0x32405381050162)) (q (w 0x2542058c0150036 0x4163c9896103e6 0xccc0588c5d1121 0x29c06788fe8163) (w 0x19ac05380ae828b 0x393c44840af9212 0x32448480b1028a 0x112423c40b1802a)))) (q (q (q (w 0xa6c36f865f048e 0xe5c2d58cc9191a 0x864200805d0d0a 0x29c48e891111da) (w 0x23ea0a2c0151212 0x5146d281558d9e 0x33240828b78828b 0x2444448840101a6)) (q (w 0x4160538a0f123a 0x23ac0b0c3930621 0x283c0a2810502f7 0x2c405380150192) (w 0x8647468b46820b 0x36944754145923a 0xfe405786a7028a 0x34c6ad41459212))) (q (q (w 0x242448e88910802 0x4140a2817b014e 0x5406480a70162 0x22e405380d08163) (w 0x5ac3c840b18162 0x17bc0378a730292 0x2364200822705a6 0x1be0538a0f123a)) (q (w 0x1adc01389e306b5 0x1a1445182270732 0x1bc367892b11ce 0x33c0324027814e) (w 0x29c0614065814e 0x1ac03085ec81a3 0x3cc16982cb03d6 0x228c11386a719f6))))) (q (q (q (q (w 0x1bc06888e7015e 0x283c013843500ca 0x30c45c4027814e 0x32405380b1004e) (w 0x149c2904027802a 0x9c48140658ab2 0x1be36f8334804f 0x9c057cc670029)) (q (w 0x2c607d8890804f 0x11fa013c0271205 0x34600a89090666 0x168c2fb852d1209) (w 0x398c1d58bb91f3e 0x1d1405385910052 0x6bc448804f002a 0x13c37d88d6809f))) (q (q (w 0x164c3748848809f 0x13c05380ce81e7 0x224402288fe809f 0x26c0c840fb91ae) (w 0x224405380fb11fe 0x41622580fb809e 0xa5a0a2c66f08ed 0x197c51d81f31642)) (q (w 0x6cc46b416b8c02 0x5ee07d8105014e 0x37c0bd80b50289 0x10440b5813f001e) (w 0x119c21183f30812 0x414342805d05d6 0x13c3a280fb0a76 0x29c00a8909063e)))) (q (q (q (w 0x221467b404f9152 0x19f459a8f1f05ae 0x82439380a712ce 0x8241a889090cda) (w 0xd2461540b59212 0x9dc05382bf1cc6 0x1ac5f340fb809e 0x2d40638daf02ee)) (q (w 0xafc731804f1202 0x3ec4488591014e 0x398c24140b594da 0x2d605a88d7014e) (w 0x2d42c8856d0895 0x540a18094816b 0x2d447f4095816a 0x3ec26f815681f7))) (q (q (w 0x111c082c909009e 0x173c3a0413f814e 0x1d842ff847108e6 0xfcc51d8627083e) (w 0x33ac3eb81f30466 0x29c07b8035070e 0x19b413b85910efa 0x26c02780951212)) (q (w 0x3ec00a80b51122 0x256082813f0a72 0x137c225843505e5 0x4a4027890904ee) (w 0x13e0538591012a 0x244a04ac69711cd 0x1bec45440b58dbe 0x41606488fe81f7)))))))) (q (q (q (q (q (q (w 0x4fe07d804f002a 0x15f2082c04f0209 0x7fc10984c5098e 0x19ac1fc8c9909da) (w 0x1a9c242827f1256 0x16fc1e941458d2e 0x9fc2fc82f70fb2 0x34544f384b70152)) (q (w 0x54484856b028a 0x34c731890707da 0x29c15f897f02de 0x17f42dd8bf28153) (w 0x279c29984b70d0a 0x1a5c2e18b391282 0x25fc0b780a901a6 0x25434b82bf1172))) (q (q (w 0x398c053813f1212 0x2a642688d6812b 0x25473180a7027e 0x5402780c911fe) (w 0x22441768900812b 0x1b7c38884a1096e 0xafc6d783ab066a 0x1d1402780b904e2)) (q (w 0x242404a8e63014e 0x235a04ac1af002a 0x29c7318095037a 0x6bc73180a7109a) (w 0x13c4818015020a 0x5204ac0af009f 0x25448640af979e 0x32648180958d9e)))) (q (q (q (w 0x235a082cc051211 0x29c057856b0252 0x41647580c9020a 0x23ec0d88c0511cd) (w 0x29c04a8105126e 0x13a082c8911212 0x99c08d4129804e 0x1ba4454828f073e)) (q (w 0x1fc121858908ee 0x1cc02780150a62 0x241405381c301d6 0x54027801b0252) (w 0x1fe448810511d6 0x225c05380d910f1 0x1b3c03f40d9812a 0x14f46dc807080ff))) (q (q (w 0x204a038c0eb0b3a 0x1c0457485050e6e 0x70c075817700e2 0x1a7a038c59d014e) (w 0x2c640b389251d5a 0x1ac0bb816d0b12 0xf9c1e08be70786 0x36940758cf1057e)) (q (w 0x224405381c3072a 0x23aa03fc07f0192 0x235a082c9090122 0x29c1ea8105123e) (w 0x416064807f01d6 0xdc43fd80b70fcd 0x1abc45486dd0756 0x2542b58c5512b2))))) (q (q (q (q (w 0x13c00a801b0386 0x22a205bc0a71212 0x2dc0738f0300b6 0x1804199872b0982) (w 0x70c07580730e9a 0x543b38909014e 0x13445b6815a80b7 0x22943e788df0a62)) (q (w 0x263a039c0eb0386 0xe7c36e85310756 0x16c19988b91282 0x1e4475801b00e6) (w 0x13c0e180eb020a 0x543a680a7012a 0x16e448807f0192 0x36446e8091004d))) (q (q (w 0x13c04a807111e2 0x9e03f890900b6 0x16c013886d112d 0x902013c0a7012a) (w 0x16240b38009001a 0xf0c035817702da 0xafc1f383c117ce 0x369406480eb19e2)) (q (w 0x9c05381c3072a 0x3014475400d9122 0xb44df40279212 0x110c77b81b7038e) (w 0xfcc480804901f2 0x2bc2b587d7172e 0x29c46b8905057e 0x13c201801b0cda)))) (q (q (q (w 0x3401380151212 0x3dc46b402d87aa 0x262a013c027005a 0x2bc0fc856f0aee) (w 0x32447d8867d0dc2 0x9c128866312ba 0x2424027866d0036 0x23ac00a8745001a)) (q (w 0x25643578022804f 0x13c3b380a718aa 0x52011c909002a 0x344475402d9576) (w 0x96c1db837080b7 0x1c9c30281011f62 0x24243a2862707a2 0x76443e4071802a))) (q (q (w 0x29c0388215000a 0x24243b38745012a 0x4ea002c015009e 0xec1b980991502) (w 0x29c7a7825b0612 0x13c48484030e8a 0xcd2001c003002a 0x1d1400183b70fe2)) (q (w 0x7c09d4003802a 0x1c9c31380170077 0x242444580050006 0x211400a87450ece) (w 0x2e944138815101a 0x645ca8bbe8007 0x20d441d842b0006 0x222c42285d70bb2)))))) (q (q (q (w 0x1d1404a802d0d52 0x54484801b0ece 0x13c057856f0aee 0x6ac2ec81368007) (w 0x4d2002c04f002a 0x22a2038c7430166 0x236a039c8d71146 0x31c07b813502ba)) (q (w 0x1aa444585d900e6 0x15dc001866b005a 0x1d1405380af0ade 0x5402789090ece) (w 0xf54006802700b6 0x28ec00b81388007 0x254213801905de 0x197c00a804f0036))) (w 0x179212 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,172883050618400210696231758981557062541336),(1,68916630900304055257317431),(2,118483142600532355080003609),(3,5704785945),(6,15302402072),(9,31435650271093774254186537),(10,1867902),(11,443782044823377473702013888824157308919813),(13,69825498636343),(14,16577650814),(16,125357211508860),(17,564538440240485531593155428356),(18,64987179260187996836380725),(20,869299193029328940),(21,58337386221988990598447148),(22,15301845100),(25,1126018117094326368),(26,64382384263957957951291436),(27,544749536524912095268619157548),(28,60480052191273),(29,166650780076539909),(30,477882940939597544760830926873),(32,325349159708378895057096490936897555447904),(34,4362510361),(35,31435871668058053327265809),(37,1071986467175972960),(39,1867872),(41,869295344135118974),(42,574461911225524617121948041319),(43,325348827401290810495617364372725725077607),(44,129205367980134),(47,125908377215072),(49,527426234952074045781106040964),(50,609133300449902632736692101217),(51,4612122903329062101033),(53,9731940396),(54,116560312934465),(55,1076430138319487038),(56,8113946793055864921175007015731225),(58,1067474621144481888),(59,8449509606301105332326),(61,1031441426146467993),(62,314474552821518699560308301840),(65,905310946544566368),(68,7969862739584237944928),(69,833265441161150488),(70,20937592543553152504557237182979645470),(73,423386197419933721),(74,1867861),(75,272257964813297280542673154265958534512665),(77,12013019161),(78,941364485729394785),(79,64987621946024667106189460),(80,9224358431288323981408),(81,4827787950300406179649483396931681),(82,130306959982688),(83,1867821),(84,7121253948354133139500),(85,1076481821607182432),(87,15301845084),(88,3570080461797147664366903178395688),(90,1062963871872835628),(92,990908476992716841),(93,869295345208639584),(94,106115288703016),(95,106115221143596),(97,2072620),(100,1867988),(101,106115623551020),(102,1787975784867446829),(103,106114214731820),(104,125352714625077),(107,2576168112700238533472990693408784),(109,37782658542155397939404824),(110,1031423831812808851),(114,1031441424804110380),(115,990879889220476972),(118,5071162015402648845293450175692897),(119,8449599696438547390597),(121,129203958497324),(125,106115019571240),(127,7859204788742070648872),(129,609134811717857617114618585235),(131,19608263128289557262021155495000350736),(133,1062975419631140960),(134,391848905400533023),(135,1108014716318695526),(136,58337164770952372361273385),(137,37782510936673213630308397),(139,9076770979995400216723),(140,7121298996997542584416),(143,1058471820808724524),(145,7969961829223414095968),(146,106115020169342),(147,39548995532134845003323396622098628660),(150,106115020169364),(151,819754098429009974),(152,959379432719556652),(153,6678478005603368501272),(158,59848580335907143879557144),(160,990902429678772320),(161,125352849408065),(163,70124191552762045392953493),(164,815244452293673092),(165,99517144965164),(166,37782953708082125311909941),(167,92367299018792),(169,1126029111741243518),(170,12214829110),(172,257510872681758054504749842456),(175,125906228920364),(176,106115154386988),(177,16321753078515690612342788),(180,995364242830393397),(183,83571205996568),(185,41875752947516561908416978299298160685),(186,74357498213457430378758189),(192,124),(193,15705284704),(197,8449514115398290841644),(201,9224362949183414722711),(202,3837355148633499344937),(206,14228324417),(212,135805055344684),(215,1015904),(221,12953510041),(226,10805780576),(228,1071974922975166560),(232,106113677860960),(235,8117540287061851127940),(237,3911137636723953598497),(238,572022031244861531),(239,968391031161602144),(241,125908041408556),(242,783718705347731559),(244,552186244405247747142592675936),(246,9224480037823038382182),(247,391851654649405465),(250,3800412115392084123673),(257,3837125451857222901777),(261,8670974138864884252716),(273,125905155678252),(276,70124486732194070666453036),(277,129207985676457),(282,125906229436460),(283,125905155432492),(285,6641584561993418833965),(286,8449514115399230496870),(287,2535541388632694724605089060954128),(292,3837170494450901999641),(299,1044961022799683789),(300,129207985897574),(302,129207045701728),(305,92919941062758),(307,96218610196582),(309,8449433042359063699500),(310,100616522457190),(312,15906611296),(313,14228652159),(314,819750800901554279),(316,4612122914324849549353),(321,623988883042034066407734034456),(322,999920077313933408),(332,8449424030210529992807),(335,3557105699),(337,96218744381484),(338,75566645439072129009442860),(339,9224444023324233981996),(340,7121204408758232064053),(341,95668988559405),(342,138552693653601),(343,128654538793005),(345,1031424931324518553),(347,1031434827734229094),(348,1071984269495500896),(349,71637488919836350890975380),(351,12953460780),(352,9297843607025775648792),(353,68727664812117),(356,3837386673830488252424),(357,1062946280492531756),(358,584362711161498060632718368812),(359,8818606645399897866284),(360,1062942981554798636),(361,1062946280089681964),(362,8560320691627378516121),(366,122610244370528),(369,61026586763311),(372,567041827809198087583638265958),(373,905332388095271008),(375,3837386676579804274711),(378,130857253314761),(385,72241435226220261983371360),(387,98964435804205),(389,69218825407669225529745510),(390,970580657690476975633006444560),(394,8707894635969509474406),(397,106114751733804),(399,11879653420),(401,8449509606851800801382),(403,70125113998062017867710609),(405,106115020038270),(407,2393586807955097382300294333497417),(410,572025880072536126),(421,16040050790),(435,1031440325292490898),(436,12080128025),(442,8560320698775345209508),(443,53332622581777),(444,869294245160362080),(446,99517748781100),(448,8560320698775344799788),(450,1071984270032781517),(451,959382731254562860),(452,14832738400),(468,37782510936660567904108548),(471,130857253314662),(477,125905088069676),(482,106115691372670),(483,106115691307134),(487,12913288357932669026327),(494,1765464384605634593),(495,436899745752399889),(513,572010482681241625),(518,1031441426145919020),(525,534852967017326266604579364937),(526,954878033189175392),(534,7859137233649222754348),(536,13423403111),(537,14362927207),(539,139103590482022),(540,65288746551240207293907040),(541,990910129817010329),(542,4058747620859629346857),(550,69218862391235961693569126),(553,1031442526463664276),(554,495452590436966473),(555,71334740884037736351531156),(557,31435650392684366317953041),(563,7969898771131109802080),(564,572013784169455703),(566,490951190168395849),(572,69827176546398),(576,20937491124075077819245243300099727385),(579,4612122897831369744409),(580,1058473469204021350),(581,968391027940376672),(582,5071211539351892587326175722651744),(585,1787958192144269316),(586,16577388670),(587,116561655931021),(589,16846250110),(590,125907034874009),(591,16846119038),(594,869299193029853337),(595,68725986926637),(598,2072702),(600,14027432032),(601,8449568162991865798759),(603,14027399264),(604,16576921702),(606,14026940512),(607,941364485729419361),(612,563003284097785901),(622,16040943742),(624,16040452222),(626,16980418761),(629,15906676780),(632,69219120699707185345888404),(633,619044377030200638281493291191),(634,959366237438615577),(635,950371684984594581),(637,71939794175218854493814921),(647,131403384602726),(651,128657692524640),(655,4685941425712683933737),(657,131400095686697),(660,4612122917072823230489),(662,119311441764448),(666,119311441272928),(668,119311307448416),(669,119311307055200),(671,119310501748832),(672,977398781112287329),(674,977398780306587745),(679,125905424130092),(681,8560320691627378516131),(683,1044961021121700019),(687,1108009768114151602),(688,918840436520370278),(690,1108009767845380251),(696,1783494179029786700),(701,122610245099646),(703,5071211538747540371501252926021676),(705,309521885896094869760757776409),(706,14832853088),(710,121510330736736),(711,15906480172),(712,14832803936),(716,8191345279406278123616),(719,8707917141872414392364),(722,450664581570102753222761955380),(723,122606217838688),(724,130856783429758),(727,1126035162746306686),(734,1126035162746568830),(735,122610244640864),(736,122609975935072),(738,1076488965479981159),(739,1004420375252033633),(741,1004422574275289185),(743,1135045110511911039),(746,125907236102188),(749,32040113293503725050454061),(751,999919527759323232),(756,122610379268192),(757,106115154485344),(761,999920078052524128),(762,8191345279406278180960),(763,999920078052130912),(764,999920077515260000),(766,990910679237263456),(771,7121298996997743968300),(773,572025878662881325),(774,15369789542),(788,4686035999657739083820),(799,144296340892041806108411976518814000201753),(800,69218419556781605782618156),(801,869287645271605344),(805,972894630654976096),(807,982961267451948822420636893237),(808,9076870068534930620518),(809,9076870068534930358374),(810,120411020501140),(811,9076843043636752203878),(825,15638241382),(826,128108474212454),(827,128108473950310),(829,15637749862),(835,60814736653244685496054321486259175449),(837,117112082473056),(838,65289927250955012343316576),(840,68725181423661),(841,71335183646433400054349868),(843,2072672),(844,869295344738877536),(849,653663775507530689626870317060),(857,2393581855892524174303117382500368),(860,1071967224045117542),(861,8781555508725532311654),(865,16845996158),(870,125906229420180),(871,253),(872,9224403476630446973030),(873,11879563308),(874,1126030763625996414),(875,1031441426146467884),(883,37782842991582286281195524),(884,16040943718),(885,1053954471447281760),(887,138000857333908),(888,16040452198),(889,106115691053182),(890,9297978760649094578279),(891,46732935602201),(896,125357748953229),(897,986405426651365472),(907,70126146975196649444515973),(918,8781713156154846675041),(919,109958075703367),(935,95668317397088),(938,9224480048271284674723),(943,16577650790),(944,16577388646),(950,1031441426414854188),(952,37782510824071676731654169),(971,3837386685926861209608),(976,1058471818325942316),(977,7822176138173427916845),(978,562996686222671917),(980,35737819275309),(988,30240126902313),(992,216056316706820),(994,218255339962372),(996,220459195646028),(997,217706389553168),(1001,14228119617),(1002,3252489),(1004,15906586668),(1005,1031423832416747564),(1009,1135023667216056444),(1012,125905423613996),(1013,3099206139966084235268),(1017,905329640255725612),(1019,3252503),(1020,1031414485225668652),(1021,572022030372397118),(1025,71335183677961896250147016),(1028,1062977070777671843),(1038,3837386685926659637270),(1041,4095654622005155168302),(1042,119688268305301606727295008),(1046,4649079464410648657936),(1050,3252549),(1053,3252551),(1057,572025878998425662),(1058,217710416576588),(1059,3911142140323983687756),(1060,1071986465028489260),(1061,129208187396260),(1065,122609573044256),(1067,216061149134924),(1068,810740302977589293),(1083,963863239258193974),(1093,314473646569893875051563532364),(1100,824258248953348140),(1102,64684320575430343671947337),(1118,463924643527991334),(1119,8707894651364685422636),(1121,7121006215187571056684),(1124,117110270763177),(1126,990910679572824196),(1136,8449568162992671047782),(1140,70126147119328881762574380),(1146,1062963874758991916),(1157,1062975417483559014),(1161,1071986467646193708),(1172,50583239565331),(1176,138546988720213),(1186,534854781291855219797137703048),(1187,1062977069368344687),(1189,4353900032388126728239),(1195,1031441426146468003),(1196,68726658211932),(1201,544758604907405215795451076616),(1205,118211795427421),(1208,972894630654976093),(1209,4686035998005518508057),(1212,1044961020786016300),(1213,1807988108998335512592),(1216,224852409729028),(1218,1044961021927252169),(1219,1031414483010928742),(1220,314472437127551907311691227158),(1225,3691421716),(1230,15906676954),(1233,12215287927),(1234,53330676531225),(1237,125906229436562),(1238,58337681351871520808796200),(1239,463904850171019305),(1240,55617339782617703566205001),(1241,819747494782476333),(1242,12953436321),(1243,100067035111527),(1246,29140413947945),(1248,567040919897271695007047196794),(1253,109962437927015),(1254,2535603293493193501105117278552108),(1255,990910679572750483),(1256,8781695124161802035302),(1257,34088551882790),(1258,7822140146764502482985),(1260,4353900032386247467043),(1263,572010485164728352),(1264,99517815996548),(1265,12148170884),(1266,9076870066881837711462),(1267,109959485063240),(1268,572025879535558743),(1270,1139536614101950566),(1271,869294245227552916),(1273,3911115109377417396240),(1278,16912474220),(1279,7859114700806403817619),(1280,106114214731872),(1281,8707894644217054699668),(1286,46732801286149),(1291,959366236768223379),(1294,47834460618772),(1296,463922444504809545),(1299,125906430894243),(1300,3800358068347996520473),(1302,218262923395076),(1309,56631627382820),(1313,12214247460),(1322,4686036009554215968823),(1326,9224403479381037998243),(1327,64383048409776860913705068),(1329,11678261401),(1333,37782842955548541459906564),(1336,2072827),(1339,12349513875),(1340,1022438076189417620),(1343,563009882509910036),(1346,563003285440069652),(1347,12282388612),(1349,29139474128901),(1350,14966546578),(1351,869299194036560032),(1355,106115020243113),(1359,1062975421309165769),(1362,8389361715),(1365,5704687621),(1368,968374536876777616),(1371,5704687635),(1373,8523849836),(1376,130307496837164),(1379,12953460894),(1383,8449581680390569140357),(1384,129208187396292),(1385,11879653534),(1387,69825498456095),(1389,1108014716520284262),(1393,414377898519330841),(1394,8560320698775009304709),(1395,1031441426146426982),(1397,3800358072196287201305),(1401,218256615219220),(1402,4648863263041232551952),(1404,129207985578148),(1415,71335072952453208495915140),(1420,14631002263),(1425,3837138964855463813125),(1429,130300651741276),(1432,9261328500421825994916),(1439,217711691915340),(1443,50583374045252),(1444,120960709206169),(1445,1004359347591594057),(1446,129757741351014),(1450,50583374045204),(1457,1031424932129742981),(1460,35737148137504),(1465,391847256133091353),(1472,16624427273292065200537604),(1473,3691421732),(1474,108312969625746),(1482,3837359656632313913361),(1484,531475889428029510),(1488,15905824860),(1490,224307486343244),(1497,213857293451268),(1501,531478088451285062),(1502,70126146975193350909665413),(1503,172883715272957970601425144729415633281040),(1506,12214247475),(1511,8523849820),(1514,563000534513328169),(1515,68725651185700),(1517,531472590490353686),(1518,67626139820100),(1521,92362533912621),(1523,106115691372688),(1525,860244157367992361),(1527,1076465322825826422),(1530,74355948493304303560368272),(1531,14832099453),(1533,9076798002144061104275),(1534,38387232132428803246161937),(1544,563017030879158357),(1550,463904850171043881),(1552,4648867771588662247440),(1553,4686035997458246041645),(1555,7969822190145161560087),(1562,8052366703741283899272020667547652),(1567,35738289020969),(1570,65591937322412338755010656),(1577,1062975420101042345),(1584,1071984266945257574),(1587,69827377766485),(1588,255037713018363356992864854041),(1589,8389353557),(1593,1130524467246309524),(1597,32040076422541273759055902),(1598,4353931536691911606319),(1608,3837377653436489867269),(1610,436871705521192977),(1611,38387305919409498479771664),(1615,463926291654434857),(1616,990910129816895584),(1617,38387305919409498815537198),(1621,4686022498754461663263),(1627,819752450236145826),(1630,9224389968582357172326),(1638,8449568162992670687328),(1640,125909316288644),(1643,11073413173),(1644,563009330606350377),(1646,1031448573777617060),(1650,572025878998425655),(1651,1062975420436652134),(1653,7084364968207005712532),(1661,12148031637),(1662,468400752277372933),(1666,360328107062009881),(1669,53330676416537),(1670,1139531664889217068),(1672,66498779292607692693209185),(1680,999917329072070758),(1681,3837377657284981891077),(1682,128657693253728),(1684,1022435876964696212),(1686,1062975419295498403),(1694,531472589483319315),(1695,10201243713),(1701,35736879570961),(1711,69823350825001),(1713,436884901003075609),(1720,8117526766917120237716),(1726,4095654622005155168305),(1730,2072789),(1732,38387305919409498479984711),(1738,1031430429688012948),(1740,990910679572963476),(1742,16980443365),(1746,12953510057),(1747,436884902143983641),(1748,572010485164728400),(1750,178672921362436),(1751,106115624206432),(1753,6087889455221636931609),(1763,534850550051423518200377278596),(1767,531476438915391558),(1768,106115154387040),(1771,55617339782617703767531593),(1783,14295515285),(1785,117112149655684),(1786,990909030103941189),(1787,38387305887873854989656080),(1789,486445941139087396),(1794,68725651447861),(1796,4630945797),(1798,53330676359185),(1799,101167217803426),(1803,8389402715),(1804,1031449121452834983),(1811,8449577176790941769861),(1813,3800421139085892444185),(1815,247727119315181573),(1816,69823350890549),(1817,572010484828872721),(1818,3800421132487614578713),(1819,7121298997547969486944),(1826,8389484589),(1829,1031430429688012966),(1841,12953329760),(1843,100064081485887),(1865,968391031162069145),(1868,8389484645),(1869,454892702174224403),(1870,563009333223923732),(1875,38387453524891685003911241),(1877,574464631308560197744541761668),(1898,572024229798092847),(1901,990909029164441747),(1905,128657693253836),(1906,15705284821),(1910,572025880072536158),(1917,436900845800652817),(1919,999917328065290387),(1929,117108861214852),(1938,3800421132487614603289),(1953,463901001746030614),(1954,4685936917165052977193),(1959,38388006913699795450445840),(1965,84023517546409379762479112),(1969,828761847171793028),(1978,436871705521209361),(1985,8449599694786998206597),(1993,38387195193896963911598121),(1994,3837359656632314044433),(2000,572025878663061566),(2008,531454995149824019),(2011,15905841277),(2015,571992890495311913),(2017,117110941868213),(2020,463904850170945558),(2024,117110136520741),(2036,824258248618221716),(2041,12282405017),(2048,1135035763789889620),(2050,8449599696438547783828),(2078,819750800968704165),(2091,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff401f803b1475 0xce419d87c5002e 0x20ec00280710e56 0x1f244228857106a) (w 0x6c3b38745012a 0x15bc4848601002a 0x2422002c04f0aee 0x1405740179d32)) (q (w 0x23ac0068003002e 0x582001c0c9121a 0x34844584017814e 0x13c00a85a30b56) (w 0x1aa40a6888b115a 0x543b387451212 0x6602785770ade 0x5e00180171151))) (q (q (w 0x1aa40a6864f1089 0x543b380951212 0x9e02785770ade 0xee46f8d2111b5) (w 0x37ea01fcfc311ad 0x24243368209004e 0x348c16b8c9080b7 0x8c35780d713e6)) (q (w 0x1e044ac8cab08b6 0xfc1048e9b00b6 0xd941ea80170cda 0x13c3a289090006) (w 0x240c00a8767001a 0xe367890d012a 0x35c422b8701059d 0x168c01d80f7070e)))) (q (q (q (w 0x212436f89e91dda 0x13c05380f3063e 0x543a280951206 0x240c05380f31dca) (w 0x3635388a9012a 0x5e02280d111d9 0x2e545df8df711d9 0x774422883b0856)) (q (w 0x1b7c19a89e908f2 0x13c3a280a71092 0x242433580150ece 0x1abc00b800d1152) (w 0x1a9c00189090d52 0x540a1891c801b 0x236452a88d48047 0x22a4424814b0dbe))) (q (q (w 0x8c00a8745014e 0x94479403b8006 0x1b7c4f48b8311de 0x5402780a71092) (w 0x2e0c45340258046 0x1a9c335861f004a 0x9c5e740259212 0x224401d8025004f)) (q (w 0x8c00a86a7001a 0xb4011400d8006 0x3600680258006 0xb7c19d8cfd1869) (w 0x208c4228c7d049a 0xec419a87fb1afa 0x543a2804f0cda 0x23ac48486af0d52))))) (q (q (q (q (w 0xc00688ff0046 0x5400180231576 0xb600188fe801b 0x100c1ec83df12f5) (w 0xd446a83b1000a 0x5c0168ed50136 0x25448180a70256 0x3400a8767009e)) (q (w 0x242400180230d52 0x215c1ee83da800b 0x23541d887fb1daa 0x29c454802d0296) (w 0x343b3804f0e8a 0x8c48486af0d52 0x5400180051122 0x3432f8015004e))) (q (q (w 0x1600180231212 0x3d1464b80471b11 0x13c48483b1193e 0x23fc47580150a3e) (w 0x8c35486af000a 0x2424006865f0006 0x50c6864005804a 0x54002877d0b3a)) (q (w 0x2540018903014e 0x235c44c88a8800b 0x235a006c005014e 0x3d3a00bc8a9085a) (w 0x13c6af8e0d15ae 0x34012c0151212 0x3601680030046 0x1fdc0478e331eb5)))) (q (q (q (w 0x21146858ad71e9e 0x6b435786a90ade 0xd6484804f002a 0xee45288f511b5) (w 0xec023c8c91151 0x17842f284a11946 0x22440d68ed5006a 0xd9404a8903014e)) (q (w 0x543b3804f000a 0x3401686a90d4e 0x5c00180231212 0x1404a8903014e) (w 0xc011802d004a 0xcc45fa8018801b 0x1f41a68bcf010e 0x1aa400a88430756))) (q (q (w 0x25402280db0d5e 0x187c3b08909009e 0x9c00a40179212 0x6432f80168033) (w 0x3401680451122 0x1404a89031212 0x8c55d80030046 0x82002c003002a)) (q (w 0xc00a80050efa 0x16248809c8007 0x3652006c6190005 0x235c00ac00301ee) (w 0x15ec1ba40179152 0xcb435c903d085e 0x194c32885bd0102 0x12e41a585610d86)))))) (q (q (q (q (q (w 0xc306867304ae 0xafc020870c8033 0xc02f867309d6 0x1a9c4c28a5e8043) (w 0xc2078ce70cea 0x960af80028047 0x11dc22185891be9 0x91c24486570846)) (q (w 0x240433880490b06 0x95c07b84d10ebe 0x9e00186730c1a 0x160c23b82470911) (w 0x151449186550ce2 0x18343398257004e 0x9400180f70256 0x3dc3b3801b0046))) (q (q (w 0x8e13b88eb0032 0x3943ed89c1001d 0xc3b386cd046a 0x3e0c0988ee2804f) (w 0x394366800f023e 0xb600180f70fb6 0x14145c2816520ad 0x195c399873106c2)) (q (w 0x19c42c182470912 0x1b3430686731202 0x32842178e6302e2 0x333401387670b22) (w 0x9dc00c800301ee 0x5e00b88d70046 0xc11a80f719d5 0x9e04d83608047)))) (q (q (q (w 0x19dc572822f0291 0x229a01ac0030c1a 0x3dc01a88ab19ca 0x13e6b188fe8077) (w 0xec47f8e67187d 0xee00b88d7004a 0x3dc09580350045 0xd607b803480b7)) (q (w 0xd44558771114d 0x19dc1a58650806b 0x22a400184b90c1a 0x16446668ca1085e) (w 0xc02d80f7006a 0x95c56d86ea806b 0xc25c860d0ce6 0x3334650842f00e3))) (q (q (w 0x16c01a804f0b22 0x235c01d800301ee 0x19cc4254017802e 0x135447040358006) (w 0x194465e8741085e 0x19cc1a582570d86 0xee00184b90c1a 0xa00bc0171219)) (q (w 0x1fa4001405b881a 0x66321801880e7 0x224403cc49d0005 0xd7a03ec8d7002e) (w 0x57c46b407f93c2 0x37403f40878006 0x19dc572839d045e 0x1fe00180f10c1a))))) (q (q (q (q (w 0x23fa047c60b1155 0x23e03f808f1f7e 0x23e047860b11d9 0x12243748cb70571) (w 0x8e411281d71a4a 0x1fc306867306ea 0x3c43818ccd0a76 0x2244043808f0006)) (q (w 0x1f646b801700fa 0xcfc2178e27001d 0xb54328873f0682 0x1834339834b0076) (w 0x113203fc0030972 0x1fa043c00301e2 0x5c46b889100fa 0xe4c1914017921a))) (q (q (w 0x28203ec003047a 0x159423b407f893e 0x2b6c06f811513fe 0x10bc45f8315150e) (w 0x19cc12b840d09d6 0x23e00187610c1a 0xaea048c1970b95 0x103c673853d15a2)) (q (w 0xa04ac0030ce6 0x103c00140998d06 0x2862058002813b 0xa053c22f0005) (w 0x13ac00140af8d02 0x2de30780028167 0xa064c6110005 0x18dc00140d18c72)))) (q (q (q (w 0x366319800281af 0xa06dc6310005 0x18bc00140e58832 0x3e620a800281e7) (w 0xa080c62d0005 0x3420341058d96 0x47e00684048237 0xa094c4130005)) (q (w 0x89400141318cfe 0x4de11c8002826b 0xa09cc2310005 0x18d4001413b843e) (w 0x50e35e8002827f 0xa0a2c6410005 0x2b9400141499662 0x55e4bc8002829b))) (q (q (w 0xa0adcd9d0005 0x289c001415d8e2e 0x5863b6800282bf 0xa0b3c7a10005) (w 0x2c3c001416b933a 0x5de725800282e3 0xa0bdcac10005 0x2b3c001417fa0ae)) (q (w 0x63e4f68002831b 0xa0c8ca030005 0x202400141978ff2 0x66e4d580028333) (w 0xa077c0ef0005 0x1b5c00141b19006 0x6de2ea80028367 0xa0dccd2d0005))))))) (q (q (q (q (q (q (w 0x78c00141bd85ea 0x70600689cc837f 0xa0e3c3150005 0x19cc00141cb969a) (w 0x73e8028002839b 0xa0e9cae70005 0x242c00141d78c1a 0x7764f2800283b3)) (q (w 0xa0f0c4e50005 0x2a7c00141e399ba 0x7e65b1800283d7 0xa0fecad10005) (w 0x2ef400141ff8966 0x8261858002840b 0xa06ec0dd0005 0x8ac001420f89e2))) (q (q (w 0x84e12c80028423 0xa10ac3750005 0xe1400142178532 0x86e17480028433) (w 0xa10ecce70005 0xd9c001421f92ae 0x89615980028443 0xa113c2b70005)) (q (w 0x88c001422b8576 0x8b61c080028447 0xa117c3af0005 0x42c0014231917e) (w 0x6a60d480028217 0xa119c2350005 0x62c00142358fb6 0x8e62a780028317)))) (q (q (q (w 0xa11bc2370005 0x1d54001423d84d6 0x90e22980028483 0xa122c8e90005) (w 0x1b34001407b80f6 0x94e1dd8002849b 0xa12acaf90005 0x154c001425998a6)) (q (w 0x1de03b800284b7 0xa087c10f0005 0x297400140418082 0x17e02f800284bf) (w 0xa12bc2570005 0x343144261930e 0x9ae2bf800284d3 0xa006c00d0c7d))) (q (q (w 0x155c001426f8da2 0x9f6668800284f7 0xa13fc4370005 0x3864001428189e6) (w 0x3c08a8a168007 0x5a08ac1f90ace 0x4dc09f403f807e 0x3b6c50b41f981ca)) (q (w 0x9bc2b2800f0ab6 0x96c0fe8df308ee 0x95c19e8761013a 0x96e0eb81cd03f2) (w 0x11e448804f008d 0x2b6c611854908ed 0x3dc2c88ca1085e 0x75c12b802509be))))) (q (q (q (q (w 0x96c0238761039a 0x1bc41574047804a 0x9b463081f1006a 0x73419e81d7026a) (w 0x2b6c2e74025804a 0xe4404f8115085e 0x11c13780f1010e 0x7340fc80251be6)) (q (w 0xec19e876103ae 0x235c01f890d067a 0x7cc5214017802e 0xd600b8253004b) (w 0x9455d86a70395 0x82012c90d002e 0xd2c4e8402180e6 0x19ec0a680ad001e))) (q (q (w 0x83470b88890752 0x94c5c187b9090e 0x5c01281d703a6 0x5942bd85688077) (w 0x162432a800f0a8a 0xea01fcdf3093e 0x14a201dc01719ae 0xec47540479c2e)) (q (w 0xec01280188077 0x1b0c0608740809f 0x3c038842f0916 0x4fc13180f91be6) (w 0x75c33d814d1d56 0x2222038c1d30972 0x1c447f80450f72 0xd24129804f0746)))) (q (q (q (w 0x13e01d8025002e 0x1c6097801911d9 0x9400b8349009e 0x335c038404f8076) (w 0xd24012803b009e 0x9201dc77d002e 0x5ec10e404f8d9e 0x5ac24f817280e3)) (q (w 0x21e44f8045123a 0x1c621a821d00e2 0x19440b5857b085d 0x8bc361872d0b7a) (w 0x12e40eb834b039a 0x5c0278071013f 0x11448e80190076 0x13c01d889f002e))) (q (q (w 0xee0c7827e8033 0x1a9c4fe40198032 0x40c0bf404f843a 0x88c3748b8500e3) (w 0x95c129872d01b6 0x3063b081d7039a 0x162407181031a21 0x13c0604103801e)) (q (w 0x38c32a41158032 0x95c56d81c708ee 0x10bc3b081d7039a 0x13c00c81150a8a) (w 0x39407a8d10809f 0x13e059804e81c7 0x48477f80910189 0x2461a284d10206)))))) (q (q (q (q (q (w 0x5c02789731219 0xd24010404f9122 0x5c022804f11fe 0x318442c8b8481eb) (w 0x104130810381b6 0x1f41a481d7039a 0x4567db8767043a 0x87406d8071085d)) (q (w 0x23fa038c76103ae 0x3d44868045022a 0x224402780170032 0x10408181ca809f) (w 0x10610e81d7039a 0x27a027c6cf009d 0x8402780b3043a 0x11447f80170692))) (q (q (w 0x21c10e4021802e 0x13c023809f086a 0x102043c021002e 0x41400c807d0692) (w 0x1fc1e2805908ee 0x5c0438019009e 0x5c02288ff0042 0x71a00cc6cf1122)) (q (w 0x302010c1cb10b2 0x6404780b300b6 0x17a438a4041804a 0x88c29286d30876) (w 0x94c08e84d10246 0x1d840e6808f0166 0x9402080190a76 0x6403d80768083)))) (q (q (q (w 0x8744b88b2a808b 0x13e00c809d0a7a 0x2aec21786a70041 0xd2400c85310043) (w 0x9b40874059808a 0x157c10a84770476 0x1344292818d150e 0x1143b08019023a)) (q (w 0x16e0e681d704ae 0xd2402780590042 0x1044868017008a 0x25c45d04021804a) (w 0x6404e853d043a 0x11dc07986a4804b 0x2fec281857b042a 0x7b40ba834701be))) (q (q (w 0x10bc29884d1197a 0x95c32886530d86 0x640eb834b039a 0x5c1a480250972) (w 0x9601a8021121a 0x772018c0310475 0x1c4007403584ce 0x1944361823104d6)) (q (w 0x95c059825318c2 0x12e40eb834b039a 0x16a020c0250042 0x252027c0190a62) (w 0x13c21781d30062 0xd2c0e68c610ca2 0x11425c801903ae 0x9402080170692))))) (q (q (q (q (w 0x371a00bc03b0042 0x3bc280894500c6 0x8624b82d28033 0x64c292402582ae) (w 0x11c44b40318b92 0x8041a8403b8d22 0x319c48140418666 0x2372022c017121a)) (q (w 0xfcc068403b8076 0x16605381d8809f 0x247202dc0170559 0x1b3c02240638fa6) (w 0x1c60e6815a808b 0xd203bc0171205 0x158201ac4b90a1e 0xd2c35d81bd065a))) (q (q (w 0x1f605080d080f7 0x57c1a0815d001d 0x1fe1cc8a97025a 0x1a9c2ba8bdd1821) (w 0x21e09f80d907e6 0x27a047c0b91151 0x23fa04ac04500f6 0x25400b809f80da)) (q (w 0x75c04387e28143 0x1942060c0171206 0x298c0a886fd0a3a 0x8142a081d701d2) (w 0x3c113821b00a2 0xe7410480dd04c6 0x30433d8059002e 0x12e433d80a7006a)))) (q (q (q (w 0xd60508095008a 0x240c45482791219 0xd404a88ff002e 0x240a01ac07111d6) (w 0x2f1400b80730f4a 0x1232022c8d7121a 0x1c625c81d70696 0x75c1a582190d85)) (q (w 0x2cc38a407180e2 0xaa039c4b7057e 0x2fbc386402b9cc6 0x73415f80b307da) (w 0x5c4d189370ece 0x287204ac0351cc6 0x2432050c3fb01aa 0xd446b80951186))) (q (q (w 0x3063d188f0812b 0x25406086911219 0x9cc022801711ae 0x1ec0384045802e) (w 0x12a03dc035039a 0x1c204ac34b0166 0x11403d40c1839a 0x25604a80c080f7)) (q (w 0xd2c0a080a50095 0x240c47f80070582 0xb040e280c1002e 0x240c04a88ff000e) (w 0xd402288d700f6 0x2cc0124007802e 0x6f410986ea804b 0xd2c0e68071096e)))))))) (q (q (q (q (q (q (q (w 0x1c7db8058808b 0x19ec03f806280b3 0x1660038059002e 0x6c423b86e90095) (w 0x2e42c2838904e2 0xde4731801703ae 0x33ea025c1cd1152 0x5c139406382be)) (q (w 0x1c02c804b00e3 0x38411a4007806a 0x1c022404b8682 0x1e01a8697006a) (w 0xd6094823701a1 0xaa40ce8169011d 0x235c486801700ee 0x67447f805b1cc6))) (q (q (w 0x6ec0034059802e 0x2f6a02cc07100b2 0xab4022405b879e 0xd72022c059002e) (w 0x16619e838d00c6 0x18e4818d3f11fd 0x1c0228059002e 0x1b3c02280071fe6)) (q (w 0x141409c8df2800f 0x5e10f809d041e 0x11da022c0471121 0x88c0f14047816e) (w 0xb9461040718192 0x24c7ba8fc90b5a 0x1acc7d040778212 0x1ee003874708d2)))) (q (q (q (w 0x134c03fc16b03d5 0x2dc03f408f8e76 0x14142cd858908ee 0x1fe04e8def011e) (w 0x1fc46b804500e1 0x13541104071921a 0xe400d807680ff 0x23ac448890504a2)) (q (w 0x90c00383d51152 0x1c47e1801501ee 0x209437083bc802b 0x10c0d588290516) (w 0x6145c087c10f8a 0x30747a18fb105c6 0x38bc12482510072 0x10e00387470cce))) (q (q (w 0x8e404c858f00f9 0x5600a890280e3 0x9dc1ea80b111ad 0xbc427d40778636) (w 0xb2c4db82b1028a 0x8e404c81b70166 0xc203ec475000e 0x15ac0a2808508ba)) (q (w 0x26dc151806b1282 0xb4c0b88a1d09de 0x6a41f981490596 0x2c11c81b70166) (w 0x34c18d807d000e 0x26dc27d81448017 0x11dc16580d10d42 0x227c473800b0fb2))))) (q (q (q (q (w 0xc6c11c807100ee 0x22a2005c0070132 0x23ac018c8910086 0xf54005890d11ae) (w 0x1e9446b400b802a 0x2c48682c30e46 0x26d4303400b802a 0xa54193826517ce)) (q (w 0x26418d82390726 0x7dc6d6811e8087 0x3a745428a7f040e 0x224445480d315c6) (w 0x10d42ba88d71252 0x2c00a890d0086 0x2e4868015060e 0x4c40cc8035001d))) (q (q (w 0xdf400740438166 0x1c6025873d0192 0x21a03bc04b0085 0x2640538a970e7a) (w 0x23ac0fa88a880fb 0x2244003807d00ee 0x9ec54b407d80b2 0x16447d40878132)) (q (w 0x1dc04388b903ea 0x1de003807d113e 0x2a03ec49f0481 0x152005c01500ee) (w 0xe7c02e84a50652 0x8aa00ac0070262 0x14f4075819103fa 0x240c02ac131013a)))) (q (q (q (w 0x1de0e180a900bb 0x1c32043c7f30015 0x1b7c05982bf0262 0x62c04380770dea) (w 0x229203bc0070016 0x560e180150d22 0x15d400a8bd511ad 0x546338052802b)) (q (w 0x17403b890d0386 0x2e00580790016 0x240a00ac13100e5 0x5446b869100be) (w 0x5600581af0016 0x14e42c880f7039d 0x17e42df816a80bb 0x1c2c3898271158e))) (q (q (w 0x4c447580390dbe 0x3ec0038e63096e 0x2e00580150bd6 0x14f404e81310489) (w 0x2e0f0800a802b 0x1ac4db8061052d 0x8e416980e50596 0xca400580b3036e)) (q (w 0x121c4864061800e 0x1ce47580af00c2 0x36405680e304f9 0xd3c35387eb0ad6) (w 0x7cc10681fb179e 0x2c44f834d1576 0x2bc0308bc500e6 0x335c14a407391ae)))))) (q (q (q (q (q (w 0x12941d589d3048e 0x2bc0e1839f11d6 0x1cc46b80778652 0x8e4057802480e7) (w 0xea012c00b0636 0x24dc46e802500ee 0xf54018403b80e6 0x28a2018c8d711d6)) (q (w 0x9445c0879b06ee 0x38bc3718c1d1e86 0x227c37a88b90492 0x235c018892b11f6) (w 0xec003800b1396 0x24144b580008063 0xf54475801b1152 0x1d3400589cb0256))) (q (q (w 0x3bec4f94073800e 0x1b842b7857702b2 0x43cd83b9076e 0x22bc60e82510072) (w 0x1cc49b892111e2 0x2c1ea89cb11ae 0xc4095803b0e9a 0x64818d85000e)) (q (w 0x158c06240319b4a 0x2440908eff008e 0x344400780f9150e 0x1d8c268843101c6) (w 0x2ac40cf403b800e 0x159c2af8be7010a 0xb4c2e789b500d6 0x88c12f8167047a)))) (q (q (q (w 0xea039c0c90686 0xee00580e31e26 0x134405982bf00e5 0x24400740738ec6) (w 0x19402384f90462 0x1cc01d859b0b12 0x2cc21884d10ec6 0x241201dc0070016)) (q (w 0x1243cb404780f6 0x3254023892b1282 0x2244003800b07aa 0x195404280c702f2) (w 0x35c23b806b07e6 0x5840b3823d0b3e 0x233406483430446 0x2cc15f836501c6))) (q (q (w 0x2402023c00b0a8a 0x2e5403d40658016 0x1940038905084a 0x1d341ea87671956) (w 0x32035c00706ca 0x2eec37181a50946 0x3a9c4ef8da90d12 0x400402484250f2e)) (q (w 0x2c035892b1282 0x2244003856b0e9a 0x272c454803b008e 0x1c00080310016) (w 0xee022890c801b 0x237a006c8d7001a 0x11600388db1bae 0xa0a023cfa11209))))) (q (q (q (q (w 0x171c023892b1bae 0xafc1f383ab0786 0x3a4c1ca812b0386 0x11e003800b0862) (w 0x1ca47d08bfd0619 0x1ab4371834d10ae 0x2aec4f4856f0aee 0x22b44918201179e)) (q (w 0x1c00589cb0e9a 0x3a4c1ca889c80d7 0x1ce003800b0862 0x1cc005806b1255) (w 0xe542188e93008a 0x3402380070016 0x648180310002 0x1c51087250879))) (q (q (w 0x24c43678000801b 0x18401240018d9e 0x2fc1d280af004b 0x16a2022c0010063) (w 0x26d4270871110a6 0x2cc15f83ed0342 0xec0008045078a 0x137402b403b91ae)) (q (w 0x2bc19483ef0146 0x116003800b073e 0xfb41d589af1151 0x2f140e18045057e) (w 0x2f8a023c00711d6 0x11c5e281c3008a 0x6ec01d800111ae 0xafc088403b8076)))) (q (q (q (w 0x42564045800e 0x2f9c01240018076 0x12f405780cf0052 0x4ec10a4025837e) (w 0xee2c88b488053 0x4012c0251151 0x152c0c48c7a808f 0x1c3436f84790f3e)) (q (w 0x2aec72284850d4e 0x1c3a387670f0a 0x2bc34b890d00af 0x7a42fb40618652) (w 0x2f3c457856b0a5a 0x18445c87670d22 0x1a5c46b87471cc6 0x18600380470002))) (q (q (w 0x22c4057832900ad 0x434b80611282 0x1e6c04b4057808e 0x109471581ef0b4a) (w 0x1d1c46d888d11aa 0x211a030c0070016 0x39145e783330f4a 0x211a035cabb0d6a)) (q (w 0x1b7c3ce85b10d22 0x391435386b50e1a 0x1d9c0308abb179e 0x2dca030c0070e8e) (w 0x199421283331312 0x5bc4f388fb0212 0xca46e8806111ce 0x1a5c0058747015e))))))) (q (q (q (q (q (q (w 0x211a030c0070002 0x1e1435686b51732 0x1d9c55d84250d22 0x18445c88a5115a) (w 0x15c3a380010d2e 0x11e00380470016 0x2aec353806f0e19 0x38dc1d580070e8e)) (q (w 0x1860578329073e 0xfcc08c81e501a1 0x10fc5f383190e12 0x17e425084bd188a) (w 0xe544d885a30bee 0x2aec353806b114e 0x10945e7856b1732 0x2c03089cb115a))) (q (q (w 0x235c01281d10e8e 0x280445c4025800e 0x15c0238697004a 0x258c4ea40258002) (w 0x2d2023c0070cce 0xf0c5f3879f097a 0xafc6d780b30756 0x2414024804680af)) (q (w 0x1e142b588911202 0x1d9c0058e63008f 0xaa030c0250002 0x1d9c3a3800100ae) (w 0xae003802504ee 0x1a44423872f1731 0x336435686b50f0a 0x1d1c00088d70056)))) (q (q (q (w 0x2c03080250ece 0x40d7402b800e 0x2fac475402b8056 0xafc02b8daf178a) (w 0x1d9c3a388d7000e 0x2fdc2fb4057800e 0x7443a3853503d2 0x22f2030c0070ece)) (q (w 0x18446f8f930e4e 0x2c46d88d504a2 0x2f12030c1bb000e 0x184100834d0376) (w 0xac012800100ae 0x177a012c001035e 0x9743798477097a 0xae36185c10066))) (q (q (w 0xafc05d80250061 0xc0a018c001004a 0x12f412c871300ea 0x77c48140578de6) (w 0x10c444889050dee 0x39143434061800e 0x21ec00386651122 0x1842128d3d0926)) (q (w 0xd34106834f0e8e 0x2f1447580070016 0xca4005805680c3 0x235c030806480af) (w 0xc600080250062 0x22a401280010d32 0xac0c1828480c3 0xae73185c104ba))))) (q (q (q (q (w 0x17e436f85a30019 0x2c46d8591024e 0x3601588df1cc6 0x3446e85430835) (w 0x237c2128d050942 0x943338e630056 0x223400588db0002 0xc41e28061000e)) (q (w 0x1214240400d804a 0x39145528783008e 0x1c8c39488911202 0xf1400580cb137a) (w 0x403080071cc6 0x6bc00680250062 0x15c4d6400d8002 0x74413b80af0652))) (q (q (w 0x1c945a585a88057 0xbbc1b788bd0756 0x19943a38425103a 0x2242d44031800e) (w 0xc446f85c10a6a 0xac45282510a46 0x1c46a800b11b6 0xe7c02b8a8e8057)) (q (w 0x22ba023c1d1015e 0xdc0b48591008a 0x23ac06586f3078e 0x11c0e883d5017e) (w 0x11dc05b82a4806f 0x12f425880850d86 0xb742d380b31226 0x1c01c86df0b52)))) (q (q (q (w 0xdc3dc88a8808b 0xdc4d9802b008e 0x34012802b008e 0x1a5c4a0402b8002) (w 0x14d40e48520806f 0xc401b85c1003a 0x1c12880390dbe 0x15c34b88fa80af)) (q (w 0x10c44f38047029e 0xc2023c0070016 0x22e44a086df04a2 0x15e003892b0dea) (w 0x34012802b008d 0x340e880530002 0x373a000c001004a 0x8406b400d80b6))) (q (q (w 0x57c0cd8e0e8043 0x405e800114ee 0x2cc15f8020804b 0x1c4119800b005a) (w 0x160c44840218002 0x94403286690ece 0x1c01288eb0042 0x24aa010c00100f2)) (q (w 0x602012c00b0d9e 0x49400040218042 0x11e45480210057 0xac439a83c70065) (w 0x97424b81b901ae 0x1c005843103be 0x2cc15f82cb05a6 0x160c3918c688067)))))) (q (q (q (q (q (w 0xe4514803d05b6 0x224400382510cce 0xf6023802100ca 0x77c48181f50065) (w 0x10c457581f3120a 0x8444880070016 0x1b7c01e80650062 0x84023803904a2)) (q (w 0x1f2018c8eb000e 0x27bc0b5810509ee 0x9d400e80d9027e 0x38d427089410006) (w 0x5dc19482470146 0x22e405e80a7015e 0x2c01286cf113e 0x1c01880210002))) (q (q (w 0xb4c00287108007 0x2c119817b057e 0x1a40b640058002 0x278c54686f307ca) (w 0xd8c2de85af0682 0x36cc00086ef06c2 0x250400e800101ee 0x240c00380251e4a)) (q (w 0x1b7c367800503ea 0x1b3c44f80070072 0xe01880210006 0xc4001802b029d) (w 0x8cc01940058042 0xdc0ef890303ea 0x2c21880251e4a 0xc0b780070002)))) (q (q (q (w 0x55400280210062 0xcac00040038062 0x402c80030042 0x12fc04085c48003) (w 0x6cc07c82550e1a 0x6fc0db8239063e 0xe00380af0166 0xda4002c00111fd)) (q (w 0x9f4014400b9122 0x29c1b04021801e 0x182c011402581ee 0x2c002809b004a) (w 0x2472014c0011122 0xae00080291b0a 0x9e07b80a7004d 0x2244005802b0046))) (q (q (w 0x92c51640318002 0xa1c101800f0f96 0x2c8c0f98137076a 0x33ac126851f1b4e) (w 0x22e4333830101ee 0x361400080071122 0xa401580270062 0x2a013c00b1122)) (q (w 0x13d444840298046 0xae002800b014e 0x22c2014c0010052 0xc600388ad065e) (w 0x76c48081071209 0x32840188b691a96 0x164426f874d01ee 0x39145e787671daa))))) (q (q (q (q (w 0x22444e58abb0d6a 0xac0058029000e 0xc6002802700be 0xa32011c0010045) (w 0x12401183011fa2 0x272c01889e7029e 0x17c002809b0056 0x1c0058891004e)) (q (w 0x1412011c00100c6 0xd843c8807f01e6 0x9e53880f70b3a 0x42c34985a70da5) (w 0xae0598131096e 0x344072803f02fd 0xc607b80230332 0x1b52019c1e70555))) (q (q (w 0x2aa01bc4dd0936 0xac098870b0b0a 0x22a2015c0b3096e 0x3b432a4017802e) (w 0xc423b810109a6 0x3dc05380af0422 0x8c07c86c30016 0x15ac00b8d111152)) (q (w 0xf8417e8305047e 0x3dc4d28e1716d2 0x1404d81ad0052 0x26c013890d0016) (w 0x2bd200bc00b000a 0x9e003871f1296 0x2a00bc0171121 0x96002809b004a)))) (q (q (q (w 0x28a4164825115e9 0x352c0d189010092 0x22a41808b69187e 0x8c02e80251396) (w 0x140058029002e 0x93c416400b800e 0x1c7c3b48455117a 0x109433287470382)) (q (w 0x2c4484017800e 0x4ac005c005033a 0x23b41cb89b08047 0x2d2448a801b0b56) (w 0x7fc4888bcf0ad6 0x4003800b1156 0x9a407f88a68037 0xc21888a51c62))) (q (q (w 0x182c003800b002a 0x126c15340038036 0x140c007817f09ba 0x14c40c681170caa) (w 0x10c4059801d09a2 0x6e003800b002a 0x5600580151201 0x17fc250894708a9)) (q (w 0x8e41f980d9087e 0x2cc057831f036e 0x9600384250cca 0x7c69e89d90fd5) (w 0x704391834f069a 0x10945dd8025114a 0x1d1c48280150cca 0x8c003801b09be))))))))) (q (q (q (q (q (q (q (w 0x1954010401f8006 0x1344298818d022e 0x2c02a8431003a 0x44c43b4021800e) (w 0x83454540258016 0xa601184430d46 0x1f540148e090235 0x10942b88031906a)) (q (w 0x240433284a7004a 0x137c46b80af0042 0x1c7228e1700aa 0x109409e40218016) (w 0x176c2b888a70062 0x22944e588ad094e 0x137c70b8e450042 0x8c00380550862))) (q (q (w 0x1400f80030016 0x15ac5a489048007 0x241200fc00b179e 0x70200dc01f0036) (w 0x1d1c3338bbb0ece 0x16b4510401f800e 0x1d1c0e080170e42 0x7c00384250cce)) (q (w 0x542128bbb1f2a 0x6c00387470cce 0xc0400940158006 0x1c33388ff11ae) (w 0x3ac00180150002 0x85c7b140038016 0x404588ab01ba 0x4e01180070016)))) (q (q (q (w 0x56005814b1151 0x37410b839d1ec5 0x5200bc0070016 0x4c26f81330992) (w 0x8c005800301e2 0x2c00180f1002e 0x10945a488f28027 0x7cc026856b1fd2)) (q (w 0xa1c67e86490f0a 0xb2412782e5004e 0x2c07889f31bee 0x19c3ea8023000e) (w 0x38342538c3f0ae2 0x2da40d38e171c8a 0x199c3a3802d0602 0xc0098005000e))) (q (q (w 0x952001cd85121a 0x3bc0bf800f0276 0x1a2c2c8864b09aa 0xc381853b1156) (w 0x34a2009c00b0002 0x14ec12a821502fe 0x2bc00580030e06 0x2c0758012802b)) (q (w 0x164426a80188027 0xc29d803b0d16 0x328400c401b8016 0x2c001853b139e) (w 0x9dc1b2801a8033 0x4c13b83650742 0x7e000800300be 0x288425085a30b31))))) (q (q (q (q (w 0x14041f984c1087e 0x1094001853b0a0e 0x35a010c00b000e 0xa04352820b0066) (w 0x137401b80b702a6 0x2f3c23b84950936 0x842b582710b1a 0x7c4768e93122a)) (q (w 0x199c02f84311222 0xc48e87030026 0x1a5c003800b0002 0x4e00580eb0006) (w 0x10e418b86ed0571 0x5fc5c18bd711f6 0x37cc28085030ad6 0x7cc09d813911ae))) (q (q (w 0x1c0c29d80af002a 0x6a00ac00b0006 0xc02f83650742 0x1644010401b8002) (w 0x6c453813d0006 0x10c400a89cb115a 0x8c00184df00be 0x560018697000e)) (q (w 0x6843a78b690479 0x12846e385f50742 0x168c289843f01fa 0x236c46f8a21084a) (w 0x199c13b80130e8e 0x3664650805f002a 0xfcc4e780ef001e 0x14ec28084c10a0e)))) (q (q (q (w 0x1c000800b0006 0x41d080188037 0x1d3c37f85fc8033 0x14ec11e822d054e) (w 0x7e00581430006 0x7c00386670329 0x3c0bf801b0032 0x31cc2838d9914f2)) (q (w 0x4c29d89cf01de 0x17c00a82770e06 0xc2c8800b0006 0x23cc21281c08027) (w 0x3ac0094015800e 0x1fc34540138016 0x2c00980f10006 0x9443d4808c8007))) (q (q (w 0x199c1ec817d0072 0x240a009c0070602 0xc04f40198006 0xb3414b401b8002) (w 0x1c11c8051005e 0x10740df401f8016 0x6dc00d801f0043 0xc05980af063e)) (q (w 0x7e00182ac8037 0x244448a83331f25 0x14fc46c88ab11da 0x2c00080070a6a) (w 0x2cc0988034804b 0xeac60e88d6804f 0x309a016c007008a 0x23b40128f43038a)))))) (q (q (q (q (q (w 0x2c1d088d91156 0x7c3e98001000e 0xb447540018006 0x6c00f80011152) (w 0x8a400740018186 0x2bc18f8397044a 0xc3e9401b8016 0x2c29a868c804b)) (q (w 0x1e0c2368904805f 0x15e45d28b3f0063 0xa7c70289810f8a 0x1c55b8c6b1202) (w 0x61c0b140338032 0x28845ed8ab7006b 0x25042618425053e 0x235c454803313ce))) (q (q (w 0x9c2188025005e 0xd943a3800f0022 0x14000801b003e 0x9e00380190046) (w 0xce00c8a0d0065 0x2adc01ac0a10069 0x130c2128a2117b6 0xbc01989e71282)) (q (w 0x235c01584311152 0x1401381d5004a 0x6c1b28747003e 0x1c00c80230002) (w 0x4a423340018186 0x7e00580510a7e 0xbac2f985c10865 0x2c00384b70a7e)))) (q (q (q (w 0x7e00f800e804f 0x17da01bc6910031 0x14d42e0825d0a2e 0x34201cc00b038a) (w 0x341f9854902d6 0x2504212803b8052 0x219c5d987d10072 0x2e0c0fd80cd156e)) (q (w 0x199419980110272 0xdc4f388fb001e 0x9dc3e98747003e 0xc0038019015e) (w 0x2b4c138810a8023 0x7e0058083004e 0x1524014816b009d 0x219c5d985b70fa2))) (q (q (w 0x130c212810d1442 0x8344a080cd156e 0xccc3328b830072 0x7c01b88fb13ce) (w 0x2bc00881d50276 0x6400387d304ee 0x1ee445c40118006 0x2432013c03711f6)) (q (w 0x4014c8d7006e 0x26dc16540018d9e 0x2cc11c831f028e 0xe6057800b000e) (w 0x235445280250059 0x401c800500da 0x264c47540398006 0xe60008039018e))))) (q (q (q (q (w 0xdc47d80411171 0x31c01c88d70022 0xc002806d0002 0x6c01988a88023) (w 0x3457988668067 0x2d542128a210a96 0x22e44f389410986 0xac218802f0066)) (q (w 0x1d1c00d88d70fa6 0x140368001018e 0xc00380190022 0x6da000c6cf0052) (w 0x45a006c0030042 0x460058535003a 0xa7c70287690dcd 0x23bc47980150142))) (q (q (w 0x1d1c63588a9005a 0x2400688d71396 0x9401584310022 0x64000800500da) (w 0x23ea00ac0070006 0x34008801500ae 0x24012802b0862 0x1c002806d0002)) (q (w 0x219401d40158006 0x8345d987c10fa2 0x10941a681f303f6 0x279c4a083330cca) (w 0x10c401b801111f6 0x1d1c13b80af003e 0x1c00c87d3015a 0x5446b80270006)))) (q (q (q (w 0xc002806d0002 0x2cfc0188a6a8023 0x381455585790f8a 0x2b44548901053e) (w 0x10c40178009001a 0x5600380190056 0x288414f803517b5 0x279c4a084c3084a)) (q (w 0x235c01780151172 0x94015800d0862 0x405680090e8e 0x441b2800500da) (w 0xc00380190046 0x1a000c6cf0052 0xc24b40078862 0x260da800a8007))) (q (q (w 0x62006c0e90015 0x39c0054011968e 0x2e7f9800a802b 0x2c6429580111209) (w 0x5b423a856b151a 0xb9c00482b1002a 0x3c168819705a6 0x35c003800307e6)) (q (w 0x12c12680b30086 0xd8439f873300e2 0xe0008233001a 0x22a4000800d002d) (w 0x391400988ea800f 0xc012800716d2 0x4005890d000a 0xd9e))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h29 h30 h44 h56 h58 h60 h64 h93 h94 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,Z875,Z1732,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,Z983,(R u37 Z1910 37),(R u120 Z2686 120)⟩,⟨⟨Z496,(R (R Z4053 u29 29) u93 93),Z496,Z496⟩,Z1193,(R Z2166 u122 122),(R u120 Z2892 120)⟩,⟨(R u7 Z716 7),Z1388,Z2356,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R Z1763 u97 97),Z2560⟩,⟨⟨(R u71 Z366 71),Z3959,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1049 u5 5) u29 29),Z2011,(R u101 Z2742 101)⟩,⟨⟨Z535,Z4105,Z535,Z535⟩,Z1222,Z2217,(R u57 Z2924 57)⟩,⟨Z758,(R Z1442 u124 124),Z2376,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z157,Z3661,Z157,Z157⟩,Z914,(R (R Z1840 u44 44) u164 164),Z2613⟩,⟨⟨(R u65 Z427 65),(R (R Z4001 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1102 u30 30) u150 150),Z2064,(R u120 Z2783 120)⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u121 Z1271 121),(R Z2270 u124 124),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z795 78),Z1584,Z2414,Z3319⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3746,(R Z189 u67 67),(R Z189 u67 67)⟩,Z945,Z1867,Z2650⟩,⟨⟨(R u78 Z472 78),Z4027,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u7 Z1146 7),Z2122,Z2817⟩,⟨(R u78 Z626 78),(R (R Z1339 u94 94) u122 122),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨(R u1 Z828 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z336 7),Z3940,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1915 37),Z2700⟩,⟨⟨Z503,(R (R Z4059 u29 29) u93 93),Z503,Z503⟩,(R Z1204 u56 56),Z2170,(R u120 Z2904 120)⟩,⟨(R u7 Z725 7),Z1392,(R u78 Z2362 78),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),(R (R Z3983 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1062,(R (R Z2034 u39 39) u56 56),Z2758⟩,⟨⟨(R Z545 u67 67),Z4109,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u120 Z1226 120),Z2221,(R u57 Z2928 57)⟩,⟨Z775,(R Z1446 u124 124),Z2386,Z3252⟩⟩,⟨⟨⟨Z161,Z3668,Z161,Z161⟩,Z919,Z1845,(R Z2619 u179 179)⟩,⟨⟨Z443,Z4009,Z443,Z443⟩,(R Z1123 u94 94),(R u57 Z2076 57),(R u120 Z2790 120)⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,Z1288,Z2276,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u78 Z799 78),Z1589,Z2421,Z3324⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3754,(R u78 Z284 78),(R u78 Z284 78)⟩,Z952,(R u37 Z1875 37),Z2657⟩,⟨⟨(R u78 Z478 78),Z4033,(R u78 Z478 78),(R u78 Z478 78)⟩,(R u71 Z1161 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2833 120)⟩,⟨(R u78 Z693 78),Z1355,Z2325,(R u57 Z3110 57)⟩,⟨(R u65 Z847 65),(R (R Z1654 u94 94) u128 128),Z2463,Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,Z883,Z1753,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z3944 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1010,(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨⟨(R Z515 u3 3),Z4067,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1210,(R (R Z2193 u44 44) u171 171),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u71 Z740 71),Z1423,(R u78 Z2368 78),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z395 1),Z3991,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1075 u69 69) u93 93),(R u120 Z2051 120),Z2771⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,Z1235,Z2253,(R u121 Z2937 121)⟩,⟨(R Z779 u14 14),Z1560,Z2394,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z181,Z3691,Z181,Z181⟩,Z926,Z1851,Z2641⟩,⟨⟨Z455,Z4015,Z455,Z455⟩,(R Z1127 u94 94),(R u121 Z2093 121),(R u120 Z2794 120)⟩,⟨⟨Z593,Z4157,Z593,Z593⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R u57 Z3012 57)⟩,⟨Z803,(R Z1603 u93 93),(R Z2433 u103 103),Z3351⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3810,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z964 u67 67),(R u101 Z1891 101),(R u60 Z2667 60)⟩,⟨⟨Z482,Z4041,Z482,Z482⟩,(R u71 Z1171 71),Z2145,(R u120 Z2839 120)⟩,⟨(R (R u78 Z701 78) u94 94),(R (R Z1364 u28 28) u155 155),Z2335,(R u121 Z3132 121)⟩,⟨Z859,(R (R Z1658 u94 94) u128 128),Z2479,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,Z889,Z1758,Z2541⟩,⟨⟨(R Z360 u136 136),Z3952,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1020,(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨Z525,Z4073,Z525,Z525⟩,(R u120 Z1217 120),Z2201,(R u57 Z2920 57)⟩,⟨(R u71 Z748 71),Z1431,Z2372,Z3226⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,Z910,Z1822,(R Z2593 u122 122)⟩,⟨⟨(R Z410 u137 137),Z3997,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R Z2776 u56 56)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4139,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),Z2260,(R u121 Z2941 121)⟩,⟨(R u78 Z788 78),Z1572,(R Z2408 u39 39),(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z185,Z3704,Z185,Z185⟩,(R Z938 u3 3),Z1857,Z2645⟩,⟨⟨(R Z462 u14 14),Z4019,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1137 7),(R u121 Z2106 121),Z2798⟩,⟨Z597,Z1328,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨(R u1 Z819 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2439,Z3372⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3820,(R u7 Z305 7),(R u7 Z305 7)⟩,Z971,Z1905,(R u120 Z2679 120)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1182,Z2156,Z2850⟩,⟨Z705,Z1372,Z2346,(R u121 Z3143 121)⟩,⟨Z868,Z1726,(R Z2485 u128 128),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,Z876,(R Z1734 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,Z989,(R u37 Z1911 37),Z2689⟩,⟨⟨Z497,(R (R Z4056 u29 29) u93 93),Z497,Z497⟩,Z1194,(R Z2167 u122 122),(R u120 Z2895 120)⟩,⟨(R u7 Z720 7),Z1389,Z2358,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1765,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3980,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,Z2022,(R u101 Z2746 101)⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,(R u120 Z1223 120),Z2218,(R u57 Z2925 57)⟩,⟨Z764,(R Z1443 u124 124),Z2382,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z158,Z3663,Z158,Z158⟩,Z915,(R (R Z1842 u44 44) u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z431 65),Z4002,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1108,(R u57 Z2067 57),Z2784⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,(R u121 Z1276 121),(R Z2273 u124 124),Z2999⟩,⟨(R u78 Z796 78),Z1585,Z2415,Z3321⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3749,(R Z190 u67 67),(R Z190 u67 67)⟩,Z947,Z1868,Z2651⟩,⟨⟨(R u78 Z473 78),Z4028,(R u78 Z473 78),(R u78 Z473 78)⟩,(R u7 Z1148 7),Z2124,Z2824⟩,⟨(R u78 Z629 78),(R (R Z1340 u94 94) u122 122),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨(R Z833 u145 145),Z1637,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,Z1750,(R Z2511 u33 33)⟩,⟨⟨(R u7 Z338 7),Z3941,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨Z509,(R (R Z4060 u29 29) u93 93),Z509,Z509⟩,(R Z1205 u56 56),Z2185,(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z728 u143 143),Z1393,(R u78 Z2365 78),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,(R (R Z1070 u69 69) u93 93),(R (R Z2035 u39 39) u56 56),Z2760⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,(R u120 Z1227 120),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z776,Z1553,Z2388,Z3253⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3670,(R Z162 u3 3),(R Z162 u3 3)⟩,Z921,Z1846,(R Z2620 u179 179)⟩,⟨⟨Z444,Z4010,Z444,Z444⟩,(R Z1124 u94 94),(R u57 Z2080 57),(R u120 Z2791 120)⟩,⟨⟨Z589,Z4152,Z589,Z589⟩,Z1296,(R u37 Z2278 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u78 Z800 78),Z1597,Z2427,Z3325⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3756,(R u78 Z287 78),(R u78 Z287 78)⟩,Z954,(R u37 Z1876 37),(R u60 Z2661 60)⟩,⟨⟨(R u78 Z479 78),(R (R Z4034 u29 29) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2834 120)⟩,⟨(R u78 Z696 78),Z1358,Z2329,(R u57 Z3111 57)⟩,⟨(R u65 Z849 65),(R (R Z1655 u94 94) u128 128),Z2465,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,Z884,Z1754,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z342 7),Z3945,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1017,(R u101 Z1936 101),(R u37 Z2714 37)⟩,⟨⟨(R Z519 u3 3),Z4070,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u120 Z1212 120),(R (R Z2194 u44 44) u171 171),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u71 Z742 71),Z1425,Z2369,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3992,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,Z2052,Z2772⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,(R u57 Z1239 57),Z2254,(R u121 Z2938 121)⟩,⟨(R Z780 u14 14),Z1562,Z2401,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z182,Z3696,Z182,Z182⟩,Z928,Z1853,Z2642⟩,⟨⟨Z456,Z4016,Z456,Z456⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u120 Z2795 120)⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2290 37),(R u57 Z3013 57)⟩,⟨Z804,(R Z1605 u93 93),(R Z2434 u103 103),Z3352⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3811,(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z966 u67 67),(R u101 Z1892 101),(R u120 Z2674 120)⟩,⟨⟨(R u78 Z483 78),Z4042,(R u78 Z483 78),(R u78 Z483 78)⟩,(R u71 Z1172 71),Z2148,(R u120 Z2841 120)⟩,⟨(R (R u78 Z702 78) u94 94),(R (R Z1365 u28 28) u155 155),Z2340,(R u121 Z3136 121)⟩,⟨Z864,Z1712,(R Z2482 u128 128),Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3525,(R u1 Z40 1),(R u1 Z40 1)⟩,Z891,(R Z1759 u97 97),Z2547⟩,⟨⟨(R u71 Z361 71),Z3953,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1021,(R u101 Z1940 101),(R u101 Z2732 101)⟩,⟨⟨Z526,Z4074,Z526,Z526⟩,Z1219,Z2203,(R u57 Z2921 57)⟩,⟨(R u71 Z749 71),Z1432,(R u78 Z2373 78),Z3231⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,Z911,Z1825,Z2594⟩,⟨⟨(R u65 Z415 65),Z3998,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2056 120),(R Z2777 u56 56)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4140,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2262,(R u121 Z2942 121)⟩,⟨Z790,(R Z1574 u29 29),Z2409,Z3263⟩⟩,⟨⟨⟨Z186,Z3742,Z186,Z186⟩,(R Z940 u3 3),Z1858,Z2646⟩,⟨⟨(R u78 Z467 78),Z4022,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u7 Z1139 7),(R u121 Z2109 121),Z2799⟩,⟨Z598,(R (R Z1336 u94 94) u122 122),(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨(R u1 Z821 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2444,Z3373⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,Z973,(R u37 Z1906 37),(R u120 Z2680 120)⟩,⟨⟨Z490,Z4048,Z490,Z490⟩,Z1183,Z2158,(R Z2858 u103 103)⟩,⟨(R u7 Z710 7),Z1378,(R Z2351 u14 14),(R Z3155 u93 93)⟩,⟨Z869,Z1727,(R Z2486 u128 128),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,Z877,(R Z1735 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3866,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1913 37),(R u120 Z2692 120)⟩,⟨⟨Z499,(R (R Z4057 u29 29) u93 93),Z499,Z499⟩,Z1196,(R Z2168 u122 122),(R u120 Z2898 120)⟩,⟨(R u7 Z722 7),Z1390,(R u78 Z2359 78),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,Z1773,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3981,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1053,Z2026,Z2748⟩,⟨⟨(R Z540 u67 67),Z4107,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u120 Z1224 120),Z2219,(R u57 Z2926 57)⟩,⟨Z765,(R Z1444 u124 124),Z2383,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3665,Z159,Z159⟩,Z916,(R (R Z1843 u44 44) u164 164),(R Z2616 u179 179)⟩,⟨⟨Z436,Z4005,Z436,Z436⟩,Z1114,(R u57 Z2070 57),Z2786⟩,⟨⟨Z582,Z4147,Z582,Z582⟩,(R u121 Z1277 121),(R Z2274 u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u78 Z797 78),Z1586,Z2418,Z3322⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,Z948,Z1869,(R u60 Z2655 60)⟩,⟨⟨Z476,Z4029,Z476,Z476⟩,(R u7 Z1149 7),Z2126,(R (R Z2829 u39 39) u56 56)⟩,⟨(R u78 Z632 78),Z1341,(R u101 Z2320 101),Z3105⟩,⟨(R u65 Z840 65),Z1638,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,Z1751,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1933 101),(R u37 Z2706 37)⟩,⟨⟨Z512,(R (R Z4063 u29 29) u93 93),Z512,Z512⟩,(R Z1206 u56 56),Z2188,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u71 Z736 71),Z1421,Z2366,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,Z1799,Z2573⟩,⟨⟨Z387,Z3987,Z387,Z387⟩,(R Z1072 u69 69),Z2048,Z2762⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u120 Z1228 120),Z2250,(R u121 Z2935 121)⟩,⟨Z777,Z1558,Z2389,Z3256⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3689,(R Z163 u3 3),(R Z163 u3 3)⟩,Z922,Z1847,Z2630⟩,⟨⟨Z450,Z4011,Z450,Z450⟩,Z1125,(R u57 Z2083 57),(R u120 Z2792 120)⟩,⟨⟨Z591,Z4153,Z591,Z591⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),(R u57 Z3010 57)⟩,⟨Z801,Z1598,(R Z2430 u103 103),Z3327⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3757,(R u78 Z288 78),(R u78 Z288 78)⟩,Z958,(R u37 Z1885 37),(R u60 Z2662 60)⟩,⟨⟨Z480,Z4035,Z480,Z480⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2836 120)⟩,⟨(R (R u78 Z699 78) u94 94),(R (R Z1362 u28 28) u155 155),Z2330,(R u57 Z3116 57)⟩,⟨(R u65 Z851 65),(R (R Z1656 u94 94) u128 128),Z2472,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,Z885,Z1755,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z343 7),Z3948,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1018,(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,Z1213,(R (R Z2195 u44 44) u171 171),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u71 Z745 71),Z1426,(R u78 Z2370 78),Z3211⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1818,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z401 1),Z3993,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1077,(R u120 Z2053 120),Z2773⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4135,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1244 57),Z2256,(R u121 Z2939 121)⟩,⟨(R u78 Z785 78),Z1563,(R Z2404 u39 39),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z183,Z3701,Z183,Z183⟩,Z932,Z1854,Z2643⟩,⟨⟨Z460,Z4017,Z460,Z460⟩,Z1129,(R u121 Z2100 121),Z2796⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),(R u57 Z3014 57)⟩,⟨Z811,Z1606,Z2435,Z3353⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3813,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z969 u67 67),(R u101 Z1901 101),Z2676⟩,⟨⟨(R u78 Z484 78),Z4043,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u71 Z1174 71),Z2150,Z2843⟩,⟨(R (R u78 Z703 78) u94 94),(R (R Z1366 u28 28) u155 155),Z2341,(R u121 Z3137 121)⟩,⟨Z865,Z1723,Z2483,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,Z892,(R Z1760 u97 97),Z2548⟩,⟨⟨(R u71 Z364 71),Z3954,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1022,(R u101 Z1941 101),(R u101 Z2734 101)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,Z1220,Z2205,(R u57 Z2922 57)⟩,⟨(R u71 Z751 71),Z1434,(R u78 Z2374 78),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z155,Z3647,Z155,Z155⟩,Z912,Z1831,Z2600⟩,⟨⟨(R u65 Z418 65),Z3999,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2057 120),(R u120 Z2780 120)⟩,⟨⟨Z575,Z4141,Z575,Z575⟩,(R u121 Z1265 121),Z2264,(R u121 Z2943 121)⟩,⟨Z791,(R Z1577 u29 29),Z2411,Z3317⟩⟩,⟨⟨⟨Z187,Z3743,Z187,Z187⟩,(R Z943 u3 3),Z1859,Z2647⟩,⟨⟨Z469,Z4025,Z469,Z469⟩,(R u7 Z1143 7),(R Z2112 u97 97),Z2804⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R (R Z1337 u94 94) u122 122),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨(R u1 Z823 1),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2450,Z3375⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3823,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z976,(R u37 Z1907 37),Z2683⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1184,Z2161,(R u120 Z2889 120)⟩,⟨(R u7 Z713 7),Z1384,(R Z2353 u14 14),Z3158⟩,⟨Z871,Z1728,(R Z2487 u128 128),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3489,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z878,(R Z1737 u33 33),(R u57 Z2499 57)⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1914 37),(R Z2697 u124 124)⟩,⟨⟨Z500,(R (R Z4058 u29 29) u93 93),Z500,Z500⟩,Z1199,(R Z2169 u122 122),(R u120 Z2901 120)⟩,⟨(R u7 Z723 7),Z1391,Z2361,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z369 71),Z3982,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,Z2029,Z2753⟩,⟨⟨(R Z541 u67 67),Z4108,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1225,Z2220,(R u57 Z2927 57)⟩,⟨Z768,(R Z1445 u124 124),Z2385,Z3251⟩⟩,⟨⟨⟨Z160,Z3666,Z160,Z160⟩,Z917,(R (R Z1844 u44 44) u164 164),(R Z2618 u179 179)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,Z1121,(R u57 Z2074 57),Z2788⟩,⟨⟨Z586,Z4148,Z586,Z586⟩,(R Z1282 u93 93),(R Z2275 u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u78 Z798 78),Z1588,Z2420,Z3323⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3753,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z950,Z1870,(R u60 Z2656 60)⟩,⟨⟨(R u78 Z477 78),Z4032,(R u78 Z477 78),(R u78 Z477 78)⟩,(R u71 Z1158 71),Z2135,(R (R Z2830 u39 39) u56 56)⟩,⟨(R (R Z651 u69 69) u93 93),Z1353,(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨(R u65 Z843 65),(R Z1653 u94 94),Z2462,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3500,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z882,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z340 7),Z3943,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1005,(R u101 Z1934 101),(R u37 Z2710 37)⟩,⟨⟨(R Z514 u3 3),(R (R Z4064 u29 29) u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1209,(R (R Z2191 u44 44) u171 171),(R u120 Z2908 120)⟩,⟨(R u71 Z739 71),Z1422,Z2367,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3612,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2586⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1073 u69 69) u93 93),(R u120 Z2049 120),Z2770⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,Z1229,Z2251,(R u121 Z2936 121)⟩,⟨Z778,Z1559,Z2392,Z3257⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3690,(R Z164 u3 3),(R Z164 u3 3)⟩,Z924,Z1848,Z2639⟩,⟨⟨Z454,Z4012,Z454,Z454⟩,(R Z1126 u94 94),(R Z2086 u33 33),(R u120 Z2793 120)⟩,⟨⟨Z592,Z4156,Z592,Z592⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),(R u57 Z3011 57)⟩,⟨Z802,(R Z1600 u93 93),(R Z2432 u103 103),Z3328⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3767,(R u78 Z290 78),(R u78 Z290 78)⟩,Z961,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2663⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2837 120)⟩,⟨(R u78 Z700 78),(R (R Z1363 u28 28) u155 155),Z2332,(R u57 Z3117 57)⟩,⟨(R u65 Z853 65),(R Z1657 u128 128),Z2476,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,Z887,Z1756,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z344 7),Z3951,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,(R u101 Z1938 101),(R Z2722 u181 181)⟩,⟨⟨Z523,Z4072,Z523,Z523⟩,(R u120 Z1215 120),Z2198,(R u57 Z2919 57)⟩,⟨(R u71 Z746 71),Z1428,(R u78 Z2371 78),Z3225⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,Z909,Z1819,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3994,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1089,(R u120 Z2054 120),(R Z2774 u56 56)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4138,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1245 57),Z2258,(R u121 Z2940 121)⟩,⟨(R u78 Z787 78),Z1571,(R Z2406 u39 39),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z184,Z3703,Z184,Z184⟩,Z935,Z1855,Z2644⟩,⟨⟨(R Z461 u14 14),(R (R Z4018 u29 29) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u7 Z1135 7),(R u121 Z2102 121),Z2797⟩,⟨⟨Z596,Z4167,Z596,Z596⟩,Z1316,(R u101 Z2304 101),(R u57 Z3015 57)⟩,⟨(R u1 Z814 1),Z1614,Z2437,Z3359⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3816,(R u7 Z304 7),(R u7 Z304 7)⟩,Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2677⟩,⟨⟨(R u78 Z485 78),Z4044,(R u78 Z485 78),(R u78 Z485 78)⟩,(R u71 Z1175 71),Z2152,Z2845⟩,⟨(R (R u78 Z704 78) u94 94),Z1368,Z2343,(R u121 Z3142 121)⟩,⟨Z866,Z1724,(R Z2484 u128 128),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,(R Z1761 u97 97),Z2554⟩,⟨⟨(R u71 Z365 71),Z3958,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1047 u5 5) u29 29),Z1957,(R u101 Z2736 101)⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,(R u120 Z1221 120),Z2214,(R u57 Z2923 57)⟩,⟨Z754,Z1437,(R u78 Z2375 78),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3651,Z156,Z156⟩,Z913,(R (R Z1839 u44 44) u164 164),Z2606⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1101 u30 30) u150 150),(R Z2059 u103 103),(R u120 Z2781 120)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R u121 Z1270 121),Z2267,(R u121 Z2944 121)⟩,⟨Z794,(R Z1579 u29 29),Z2412,Z3318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3745,(R Z188 u67 67),(R Z188 u67 67)⟩,Z944,Z1865,(R u60 Z2649 60)⟩,⟨⟨Z470,Z4026,Z470,Z470⟩,(R u7 Z1145 7),Z2117,Z2806⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z1338 u122 122),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨(R u1 Z825 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,(R u37 Z1908 37),(R u120 Z2685 120)⟩,⟨⟨Z494,(R (R Z4050 u29 29) u93 93),Z494,Z494⟩,Z1187,(R Z2164 u122 122),(R u120 Z2891 120)⟩,⟨(R u7 Z714 7),Z1385,(R Z2354 u14 14),Z3166⟩,⟨Z873,Z1729,Z2488,Z3449⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
