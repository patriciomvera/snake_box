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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 114912455614601) (lf 15906726061)) (node (lf 1433759) (lf 1053937981860438178) (lf 50583239688212) (lf 8523800631)) (node (lf 118207768879251) (lf 12282405043) (lf 139103053766869) (lf 3162383)) (node (lf 53328528793625) (lf 11732696719620923834398) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 4630683653) (lf 2064508) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 1925339) (lf 69826438291503)) (node (lf 7674638256168252833928) (lf 1433647) (lf 119311441748167) (lf 17114833147)) (node (lf 101715094462613) (lf 101167217918100) (lf 69825498701855) (lf 3277089)) (node (lf 15101075617) (lf 12953575585) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 139651399532616) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 8707854109071898083468) (lf 1908913)) (node (lf 46732801155093) (lf 8781505959783715651750) (lf 123709622493337) (lf 69827243663455)) (node (lf 10671579283) (lf 105015642742935) (lf 53332622934096) (lf 3309873)) (node (lf 12013854883) (lf 125908377215173) (lf 128108608659657) (lf 105564391079976))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 5839151123) (lf 2023635)) (node (lf 12147925125) (lf 106114751766697) (lf 14698569883) (lf 139654889996480)) (node (lf 4228112407) (lf 106115288703129) (lf 15369789603) (lf 3195211)) (node (lf 29140078338053) (lf 14362935495) (lf 15906726059) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 119310502109321) (lf 16980484325)) (node (lf 2214731785) (lf 59926672416805) (lf 990910679573217476) (lf 17114783975)) (node (lf 100615985488019) (lf 12282388627) (lf 139103322218709) (lf 3293455)) (node (lf 53330676293657) (lf 140200686117047) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 7315529805) (lf 17114718443)) (node (lf 3422740499) (lf 4228243499) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 119307280507017) (lf 1499191) (lf 12913288357382577635358) (lf 3309861)) (node (lf 8265006124671624741008) (lf 55530505183301) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 53331750363153) (lf 974947)) (node (lf 10268876947) (lf 35737416622121) (lf 1008925627905540248) (lf 572024230805094462)) (node (lf 14832279693) (lf 9076653869361651925158) (lf 15101321437) (lf 3244351)) (node (lf 24741763391523) (lf 117111747289221) (lf 128108608430249) (lf 123156577386536))) (node (node (node (lf 1207006482650996740) (lf 139653412798566) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104984289445) (lf 14295916691) (lf 2056371)) (node (lf 1237015) (lf 11879686289) (lf 53332555817045) (lf 3227907)) (node (lf 10805829783) (lf 864792845495992472) (lf 1053968771944571042) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 1941613) (lf 139649520484396)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 8412526040113757855906) (lf 8560262142083443769480) (lf 16980484269)) (node (lf 5436088337) (lf 486415151055273996) (lf 990910679573102740) (lf 16577781943)) (node (lf 1253401) (lf 3557179428) (lf 16980353237) (lf 3227925)) (node (lf 10805829785) (lf 1581121) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 10847144912193109418018) (lf 6241755149) (lf 140203773485287)) (node (lf 10403111059) (lf 11879702699) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 119309428072601) (lf 279253416822489110) (lf 122610245099679) (lf 3309863)) (node (lf 6644080675) (lf 55531042086981) (lf 7047274569) (lf 116558433779736))) (node (node (node (lf 9740205152083120300036) (lf 125358687682646) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786647049) (lf 15101206729) (lf 1007699)) (node (lf 14295408787) (lf 35737416572945) (lf 6241869907) (lf 17114816735)) (node (lf 120956615032972) (lf 9076653868811560468630) (lf 1859683) (lf 3178821)) (node (lf 55528357404707) (lf 1026932878649892996) (lf 15638012073) (lf 139649252048936))) (node (node (lf 13758734477) (lf 8560118005452542083208) (lf 1744981) (lf 1126035161941164210)) (node (lf 47830836387863) (lf 7084346957107568115856) (lf 68725987057749) (lf 3293443)) (node (lf 12819095707) (lf 35738356211759) (lf 59930162274341) (lf 3342673)) (node (lf 99517145063587) (lf 468418346611163204) (lf 68726792429645) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 1753174) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855876) (lf 876635) (lf 130307497500845)) (node (lf 10805715081) (lf 8707655931444491223180) (lf 531476438915366982) (lf 8389615723)) (node (lf 17593863946260) (lf 3557064724) (lf 53332690034775) (lf 3227927)) (node (lf 10805780625) (lf 35738289045536) (lf 4353927054535982366758) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 123158724870216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 15906480325) (lf 1958121)) (node (lf 46730922074131) (lf 12819226795) (lf 119311441764505) (lf 8389492828)) (node (lf 7969822190145161576596) (lf 531458844581478422) (lf 53332690051153) (lf 3326251)) (node (lf 11476967587) (lf 11953940565911115702276) (lf 7047258153) (lf 94569274638376))) (node (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372964) (lf 5839167571) (lf 679987)) (node (lf 14295441557) (lf 97318524526761) (lf 14832853147) (lf 2089153)) (node (lf 4228128799) (lf 106115288719529) (lf 7181492323) (lf 3227975)) (node (lf 55528357437477) (lf 179226167279687) (lf 7315742763) (lf 105564659515436))) (node (node (lf 385055) (lf 1342130966160039970) (lf 51132995510293) (lf 974935)) (node (lf 10256632915856673923090) (lf 3557187603) (lf 12839492374438441861196) (lf 3211529)) (node (lf 14966841503) (lf 69823350956063) (lf 486444291670442020) (lf 3178845)) (node (lf 125906229436579) (lf 468418346611146760) (lf 13429720636300764741676) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 119310502125705) (lf 139104127639781)) (node (lf 11678236816) (lf 128654538801323) (lf 119311307530437) (lf 7986798679)) (node (lf 100615985504407) (lf 12148170915) (lf 14832853205) (lf 3211535)) (node (lf 53330676293663) (lf 11732696719070564040734) (lf 1062977070778040484) (lf 3244383))) (node (node (node (lf 4630814725) (lf 2080894) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 15705260236) (lf 1648378493627318318)) (node (lf 1204243) (lf 3288719399) (lf 122610110881991) (lf 16980599019)) (node (lf 119307280507029) (lf 828761849185206420) (lf 69825364418591) (lf 3178789)) (node (lf 106113677861009) (lf 869299194036617376) (lf 9076843046387410583718) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 117661971955796) (lf 40134925950981) (lf 40134925950981)) (lf 819750800968704162) (lf 1712209) (lf 1712305)) (node (lf 46732801122309) (lf 1450033) (lf 119311307448473) (lf 69827243663423)) (node (lf 14698143899) (lf 135802505322663) (lf 53332622934048) (lf 3326257)) (node (lf 15235080355) (lf 117111478853765) (lf 128108608659625) (lf 109962437656616))) (node (node (node (lf 900803498022609028) (lf 138553766936676) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104447402149) (lf 12470404365078758055954) (lf 2023603)) (node (lf 14295408773) (lf 97318390276241) (lf 16846119067) (lf 3162371)) (node (lf 6375596055) (lf 101716973658265) (lf 15772475619) (lf 3244363)) (node (lf 55528894341157) (lf 15436677319) (lf 16040943787) (lf 125355869110316)))) (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 8560262142083443769540) (lf 15906676941)) (node (lf 3288473609) (lf 216197523944275980) (lf 990910679573217428) (lf 17114783959)) (node (lf 118209782145171) (lf 819754100241744018) (lf 15101305045) (lf 3326223)) (node (lf 53330676293649) (lf 140200551833775) (lf 1892455) (lf 3178861))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 6241755205) (lf 16040943791)) (node (lf 5570224147) (lf 4228243495) (lf 8191327264458147414166) (lf 1144052860663447770)) (node (lf 119309428007063) (lf 34638307680279) (lf 140202833862871) (lf 3326245)) (node (lf 1335331) (lf 55531042054213) (lf 7047274597) (lf 1245208))) (node (node (node (lf 40134926082057) (lf 138552693194836) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 1513254010118275088) (lf 974931)) (node (lf 99516071190675) (lf 35737416605737) (lf 1008925627771322520) (lf 572024230804963390)) (node (lf 87971266199692) (lf 9076653869361651925142) (lf 15101305041) (lf 3277119)) (node (lf 29139809902627) (lf 125908377182341) (lf 15638241481) (lf 125355600674856))) (node (node (node (lf 11611021453) (lf 139654889193596) (lf 11611021453) (lf 11611021453)) (lf 6789194545579406164104) (lf 14698602707) (lf 1859795)) (node (lf 30238247673875) (lf 106114751733905) (lf 68725987057755) (lf 3252619)) (node (lf 12819112095) (lf 864792845495894168) (lf 1876069) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 68726792478821) (lf 100067638165556)))) (node (node (node (node (lf 872488965) (lf 1572928) (lf 872488965) (lf 872488965)) (lf 8412490009117514285188) (lf 8560262142083443753096) (lf 15906480301)) (node (lf 5436219409) (lf 130303739076749) (lf 1761367) (lf 16577650871)) (node (lf 18143619768341) (lf 3557179412) (lf 16980353229) (lf 3277077)) (node (lf 12953329823) (lf 35738356162593) (lf 4353927054535982596166) (lf 3211631))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 7315496973) (lf 140203773452463)) (node (lf 7748434236364146507923) (lf 11879702695) (lf 9076798001593970114710) (lf 8389607532)) (node (lf 119309428007049) (lf 531458844581576742) (lf 1144037465621479582) (lf 3326247)) (node (lf 3422871587) (lf 55531042021381) (lf 7047274537) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 57727649128485) (lf 14027399313) (lf 1007667)) (node (lf 117110136283283) (lf 11215908654132681343016) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 120957017686156) (lf 106115288719541) (lf 6913040483) (lf 3227973)) (node (lf 55528894275619) (lf 1026937276964839556) (lf 1925227) (lf 98967589650476))) (node (node (lf 918828891648401540) (lf 8560118009301034123400) (lf 51132995625029) (lf 2023543)) (node (lf 47832447000599) (lf 1466419) (lf 68725987057741) (lf 3326211)) (node (lf 14966579355) (lf 35738356211743) (lf 486445941139456068) (lf 3195219)) (node (lf 125905424130211) (lf 360328107062231048) (lf 68726792429613) (lf 116560312827956)))) (node (node (node (node (lf 1409392645) (lf 1835104) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 181426532859980) (lf 139104127393965)) (node (lf 11879456905) (lf 1062946280693907596) (lf 531476438915366934) (lf 8389615707)) (node (lf 13745371906056) (lf 101716973740197) (lf 69825498701915) (lf 3277079)) (node (lf 12953329817) (lf 4362469408) (lf 4353927053985891008550) (lf 3342703))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 13758931085) (lf 1958065)) (node (lf 46732801122323) (lf 16040452267) (lf 123709622509721) (lf 16980599021)) (node (lf 7969822186296669536392) (lf 105015777091763) (lf 53332690051105) (lf 3178801)) (node (lf 12013838499) (lf 117111747322053) (lf 57731139051561) (lf 98967321215016))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 468396903785332744) (lf 6107603027) (lf 549504032302579762)) (node (lf 99516071190661) (lf 11879702701) (lf 14967070931) (lf 2072801)) (node (lf 6375612447) (lf 106115288719513) (lf 6913024035) (lf 3260743)) (node (lf 29139809902597) (lf 179227241021511) (lf 7449960547) (lf 109962706092076))) (node (node (lf 148437157003280) (lf 96218878664867) (lf 50583239802948) (lf 974903)) (node (lf 10256777031044749778962) (lf 3691405347) (lf 12839492372788973043788) (lf 3227913)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 486445941139210276) (lf 3195229)) (node (lf 99517413531813) (lf 119310502125765) (lf 13429788191944845393964) (lf 138550545711156))))) (node (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (lf 125905424130181) (lf 128106595147913) (lf 130307900350637)) (node (lf 1187857) (lf 128654538793122) (lf 121510599237781) (lf 7986798647)) (node (lf 118208171548823) (lf 12148170899) (lf 16980353243) (lf 3244303)) (node (lf 35736342700049) (lf 106115691372719) (lf 1044961022799544484) (lf 3277151))) (node (node (node (lf 9463472261) (lf 109964048269376) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 5436448837) (lf 1648386740300103726)) (node (lf 1543675923) (lf 4228259887) (lf 119311441649815) (lf 16980599003)) (node (lf 88520954929289) (lf 99517749035156) (lf 12913153249393756520478) (lf 3195173)) (node (lf 123705863905425) (lf 1613893) (lf 9076870068535266164902) (lf 94568200896536))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487970) (lf 53331750395977) (lf 1071986469257216176)) (node (lf 10182836929063844724740) (lf 26941189365801) (lf 123709622395033) (lf 69826438225983)) (node (lf 14698111123) (lf 135802505322647) (lf 53332622835744) (lf 3227955)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 15638257865) (lf 116559507521576))) (node (node (node (lf 900812294115631236) (lf 139653278580836) (lf 900812294115631236) (lf 900812294115631236)) (lf 97318121824393) (lf 14430150867) (lf 2056419)) (node (lf 14295670933) (lf 11879686313) (lf 9224371956933029675162) (lf 3187075)) (node (lf 6375858207) (lf 106115288604825) (lf 15504007331) (lf 3260747)) (node (lf 55528357404677) (lf 15436792007) (lf 16846250155) (lf 126455380754476)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 8560226109437932765320) (lf 15906676909)) (node (lf 5435957257) (lf 486415151055323172) (lf 972894631594852500) (lf 17114783927)) (node (lf 118209782210711) (lf 1482805) (lf 139103053717709) (lf 3178773)) (node (lf 10625612834976808763408) (lf 140200551833759) (lf 61029942616135) (lf 3195245))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 10846928735012546469922) (lf 7315497029) (lf 17114718439)) (node (lf 10134659219) (lf 7449468967) (lf 9076798002144061571222) (lf 2072701)) (node (lf 119309428007061) (lf 30239992635415) (lf 123710025162911) (lf 3211559)) (node (lf 2617548835) (lf 46734143692805) (lf 57731273498697) (lf 105563317338136))) (node (node (node (lf 9740061028098951421956) (lf 139652204838996) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 22542605918217) (lf 1513262256791060496) (lf 974899)) (node (lf 117108257235091) (lf 26941055115281) (lf 1794139) (lf 572024230268092478)) (node (lf 990879889287708812) (lf 9076626847213796245654) (lf 15101272273) (lf 3326271)) (node (lf 55528088969251) (lf 1026937276964864197) (lf 15638241449) (lf 126455112319016))) (node (node (lf 11610988677) (lf 8560118009301034123428) (lf 14430134419) (lf 1859763)) (node (lf 47830433718291) (lf 12953460905) (lf 68725718605909) (lf 3260675)) (node (lf 14966595743) (lf 864792845361676440) (lf 59930162520101) (lf 3211601)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 59930565189677) (lf 1474612)))) (node (node (node (node (lf 1409359877) (lf 1638472) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 745549) (lf 139104127590605)) (node (lf 2951695242168969035784) (lf 792728653582860428) (lf 47834326425623) (lf 2056315)) (node (lf 13745439023113) (lf 29140413874196) (lf 9298167940976811344076) (lf 3326229)) (node (lf 106113677910169) (lf 4362584112) (lf 4353927054535982596134) (lf 3244399))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 14027432133) (lf 1144045712696983726)) (node (lf 1220629) (lf 12819243183) (lf 123709622509781) (lf 8389607516)) (node (lf 6789122479188201341064) (lf 531458844581576726) (lf 1144037465621446814) (lf 3195179)) (node (lf 3615787041520735256611) (lf 11953868503918762827780) (lf 57731273269289) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 57727649128457) (lf 1008921229187940496) (lf 811091)) (node (lf 10268876933) (lf 11215841098488869093392) (lf 14832853203) (lf 2089213)) (node (lf 1302559) (lf 101717107974313) (lf 7181475939) (lf 3342661)) (node (lf 29140078370853) (lf 1630279) (lf 7449976939) (lf 100067101294636))) (node (node (lf 253969) (lf 8560118009301034107016) (lf 51132995624981) (lf 1040503)) (node (lf 47832446984211) (lf 3691421747) (lf 68725718556749) (lf 3350935)) (node (lf 12819095703) (lf 69823350956087) (lf 486445941139456036) (lf 3227987)) (node (lf 99517413499043) (lf 468414498119122952) (lf 68726792233005) (lf 117659824472116)))) (node (node (node (node (lf 2483134469) (lf 1867876) (lf 2483134469) (lf 2483134469)) (lf 30239321546787) (lf 1794253) (lf 1957999)) (node (lf 14026940553) (lf 1062944631225090188) (lf 531472590289027094) (lf 8523833451)) (node (lf 17593863946248) (lf 101716973625493) (lf 69825498701911) (lf 3326231)) (node (lf 15100813465) (lf 12953575609) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 126457259802696) (lf 13745036271621) (lf 13745036271621)) (lf 100617059360931) (lf 15906611405) (lf 1941737)) (node (lf 29138736029701) (lf 12819226791) (lf 119311441666201) (lf 139105000063196)) (node (lf 7969822190145161576584) (lf 105015777091751) (lf 53332689952801) (lf 3244337)) (node (lf 15235063971) (lf 125907840344261) (lf 7047028777) (lf 100066832859176))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372936) (lf 5704933395) (lf 2056439)) (node (lf 117108257235077) (lf 106114751783081) (lf 16846151899) (lf 2072769)) (node (lf 2080595991) (lf 101717107875993) (lf 15504023779) (lf 3342663)) (node (lf 55528894308389) (lf 179227241136199) (lf 15906726115) (lf 116559775957036))) (node (node (lf 1302673) (lf 129204227498147) (lf 50583239802900) (lf 8523800679)) (node (lf 10256777044239291965458) (lf 3691405331) (lf 123709890978005) (lf 3178765)) (node (lf 1318945) (lf 69823216672799) (lf 130307497681093) (lf 3244381)) (node (lf 95119098552453) (lf 128106595147973) (lf 15906726117) (lf 139650057355316))))) (node (node (node (node (node (lf 141839281831940) (lf 117659958689846) (lf 141839281831940) (lf 141839281831940)) (lf 99517413499013) (lf 114912455598217) (lf 139104127639725)) (node (lf 2214731789) (lf 1417261) (lf 119311307415701) (lf 7986667575)) (node (lf 118209782161559) (lf 12282388643) (lf 123709890928845) (lf 3260687)) (node (lf 53328528744465) (lf 106115691372703) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 30239724199971) (lf 6241787981) (lf 16040943847)) (node (lf 5570207763) (lf 7449485359) (lf 122609976533143) (lf 17114816747)) (node (lf 119307817394327) (lf 101167217803412) (lf 12913288357932669026334) (lf 3260709)) (node (lf 123708011454617) (lf 46734412161093) (lf 9076870067985174806694) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 125358553464916) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531652258) (lf 53331750395921) (lf 1007735)) (node (lf 10182981044251920580612) (lf 35737416622125) (lf 1008925627905638600) (lf 572024230805094494)) (node (lf 119857371898002) (lf 7010591510958326464662) (lf 53332488618016) (lf 3211583)) (node (lf 1351717) (lf 125908377247941) (lf 15638257833) (lf 117659019165736))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 14698586323) (lf 2056403)) (node (lf 117110136283269) (lf 12953460909) (lf 1810525) (lf 3195139)) (node (lf 3468267126628559306774) (lf 864792845495992488) (lf 15772442787) (lf 3293515)) (node (lf 55528894275589) (lf 1646665) (lf 9224444023324234498218) (lf 138550008840236)))) (node (node (node (node (lf 10872832132) (lf 138550679928886) (lf 10872832132) (lf 10872832132)) (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 16980484301)) (node (lf 3288604689) (lf 486415151055323148) (lf 990909030104334484) (lf 16577781975)) (node (lf 963870386419851410) (lf 29140480991253) (lf 14832804045) (lf 3195157)) (node (lf 10625756950164884619280) (lf 1144019871287591070) (lf 61029808365639) (lf 3244397))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 10847144907794660253730) (lf 7315628109) (lf 16040911023)) (node (lf 14161191059) (lf 7449600047) (lf 9076770979996205891734) (lf 68727732019293)) (node (lf 101715631349897) (lf 34638307581975) (lf 140202699612375) (lf 3227943)) (node (lf 3422855203) (lf 55530236715013) (lf 57731273498665) (lf 109961363914776))) (node (node (node (lf 9740205143287027277828) (lf 123159664394326) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786663433) (lf 14027432137) (lf 1007715)) (node (lf 12147925139) (lf 35737416605713) (lf 6376104027) (lf 572022031244836926)) (node (lf 120957017735316) (lf 9076653869361651826838) (lf 8302034753247350751392) (lf 3350935)) (node (lf 29140078338083) (lf 954875284611965060) (lf 128108474212521) (lf 138549740404776))) (node (node (lf 13758472325) (lf 8560081976655523119240) (lf 14698569875) (lf 1728691)) (node (lf 30238650343447) (lf 11879653521) (lf 53332555767885) (lf 3285391)) (node (lf 10671579287) (lf 1564735) (lf 59930430971941) (lf 3244369)) (node (lf 95119098552483) (lf 44535120437257) (lf 68726792478765) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 1736788) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 876621) (lf 139104127590573)) (node (lf 9731940489) (lf 1062946280693907620) (lf 52232641372183) (lf 8523849851)) (node (lf 18143619751945) (lf 29140413874196) (lf 1826911) (lf 3211543)) (node (lf 123705863954585) (lf 4362584096) (lf 4353900032388126785574) (lf 3285391))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 14832738501) (lf 16040960177)) (node (lf 29138736029715) (lf 11745452199) (lf 119311441764553) (lf 68727664902236)) (node (lf 7969714099905612644488) (lf 531454995955236886) (lf 1843297) (lf 3309867)) (node (lf 11208532131) (lf 11953940561512800755716) (lf 7047258185) (lf 138548666662936))) (node (node (node (lf 110511187370117) (lf 139652339056726) (lf 110511187370117) (lf 110511187370117)) (lf 216195324652584968) (lf 1728595) (lf 811059)) (node (lf 12147957909) (lf 11215908654132681342992) (lf 16846135515) (lf 2089185)) (node (lf 2214846487) (lf 101717107974297) (lf 6778806307) (lf 3211591)) (node (lf 24741763391493) (lf 56630687899719) (lf 7315742819) (lf 1409068))) (node (node (lf 385041) (lf 1342130966160048171) (lf 46734814781461) (lf 974951)) (node (lf 47832447049751) (lf 3557187619) (lf 12839366271999406669900) (lf 3178761)) (node (lf 14966579351) (lf 69823350956079) (lf 468429893160960036) (lf 3277139)) (node (lf 125905692565667) (lf 468418346611163144) (lf 13429788191944845590604) (lf 125356405981236)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 1925325) (lf 69826438324327)) (node (lf 11879587985) (lf 1062946280693858444) (lf 531476438915268630) (lf 8523833435)) (node (lf 17593863929864) (lf 101167217918116) (lf 53332690001951) (lf 3178785)) (node (lf 12953329809) (lf 12953575601) (lf 9076870068535266394278) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 138551887888456) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 15906480269) (lf 1908945)) (node (lf 46730922074117) (lf 16040452263) (lf 123709622493385) (lf 2089087)) (node (lf 7969822190145161560200) (lf 105015642841255) (lf 53332555735073) (lf 3260721)) (node (lf 11476983971) (lf 112713432342661) (lf 15638257893) (lf 1376296))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277356552) (lf 6107619411) (lf 2023651)) (node (lf 117110136316053) (lf 11879702697) (lf 14967070875) (lf 1843393)) (node (lf 6375596059) (lf 106115288703145) (lf 15772459235) (lf 3162443)) (node (lf 55528088969221) (lf 127008023060679) (lf 16846266603) (lf 117659287601196))) (node (node (lf 1433745) (lf 95669055742114) (lf 46734747664404) (lf 8523800663)) (node (lf 100615582834835) (lf 11289650596080848748562) (lf 15101305051) (lf 3195149)) (node (lf 35736342749209) (lf 11732417495893667069982) (lf 130307497435301) (lf 3277149)) (node (lf 125905692598437) (lf 110514274869385) (lf 16980484331) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c06d81f1001d 0x1222436c31f0642 0x196419a486f8782 0x147c1b988718936) (w 0x144c211487381ee 0x195c19948758a0a 0x11ea43bc2250b2a 0x207440b88798756)) (q (w 0x8ec139487b902a 0x804007487d8b8e 0x108a440c1f110ff 0xc7a441c6a70d52) (w 0x1e7c39d488583f6 0x221e03d82d50e02 0x1bd43794889811e 0x17a435946f3800e))) (q (q (w 0x1ba43ce87629117 0xcd2446c0070836 0xbd4189488f81d2 0x1c37586e89123) (w 0x1b9c3d087028dd3 0x15d2375c00700f6 0x1ac14f489383b2 0x35c190489585de)) (q (w 0x22660c48396912f 0xa7c14d81b90509 0x22760ee83109137 0x160a43bc68510ed) (w 0xcca44fc60d0412 0x67c04148a1844a 0x22960df82469147 0x1c2a453c1d50621)))) (q (q (q (w 0x1d74385c07b0dea 0x22ae27386b09153 0x1a142ca8657066d 0x22be0728324915b) (w 0x122a458c5b31079 0x12a2459c0cd08d2 0x8942ca48b588ca 0x22e628886bc916f)) (q (w 0x150a45dc309001d 0xc0c00748bd8a3a 0x167a460c305117f 0xc82461c55d0b86) (w 0x12ba462c30501a6 0xdd41ca48c788ca 0x232e284848a9193 0x120e33584830b09))) (q (q (w 0x106c38187a10ec1 0x80c13848cd80f6 0x1f02467c5cf06c6 0x1fda468c36106c6) (w 0x11a405948d38b96 0x235e066800e91ab 0x23661b183650fdd 0x1cd246dc6690d79)) (q (w 0x33409d47358f42 0x173c13748dd8986 0xbb43ec48df83fe 0xd7c13548e185ca) (w 0xc82471c2e103f6 0x239e18288e58196 0x11fa474c0d311a9 0x235c24648eb88b2))))) (q (q (q (q (w 0x122a476c66b0ac2 0xc0c18f48ef88ce 0x23ce0f8831e91e3 0x85a436c36310d9) (w 0x85e13a8273036e 0x9ca47ac2dd0105 0xd1a47bc2dd046e 0x5ac04148f9870a)) (q (w 0xd1a47dc2b502d7 0xd3a47ec233060e 0x23e41c288ff8cc6 0xbd418a48f9846e) (w 0x154c2d585769203 0x8cc183834c9207 0x241e1e08584920b 0x242617081fb04e9))) (q (q (w 0x242e34b85f30d65 0x24361ef868f095d 0x1c6c3adc7970eb5 0x244611d8270921f) (w 0x244e0fd82e504e9 0x160a48ac6090b05 0x7d419249178c2e 0x246e2ae85809233)) (q (w 0x4f248ec1f304e1 0x9d248fc4c5033a 0x20a490c2e503fe 0x8cc1a64923846e) (w 0x9cc0db8274924b 0x24a63528422924f 0x33c440492b8d46 0xc82496c321063e)))) (q (q (q (w 0x19ac245492f819e 0xa442ec82789263 0x17cc35c49338516 0x24de28e86ca926b) (w 0x1c7420d86f50ed1 0x1444232848a8deb 0x120249dc0d91273 0xc1c45d493d89e2)) (q (w 0x250600a8318927f 0xe8a4a1c4510a9d 0x1a341a5494585da 0x25262e88272928f) (w 0x160a4a5c7610835 0xd7c496494d8ac2 0x25463068588929f 0xf042c0495383fe))) (q (q (w 0x24261af890892ab 0x1b2a4abc6530d69 0x1b324acc64d0ca6 0x18a366c6cf0c8e) (w 0x9bc1ae8025012e 0x196423f409784da 0xfc24adc3130d9f 0x126a4aec3f5011a)) (q (w 0x137c299495f88b2 0x176c2b9496182e6 0x2241cc49638baa 0x1a5c35949658116) (w 0xf942e483e092cf 0x25ae3d086e692d3 0x3d411582290dd5 0x15d2115c3350666)))))) (q (q (q (q (q (w 0x1d7c20d496d8aa6 0xf0c20746e58dca 0x374246496f80ae 0x17f42af858092e3) (w 0x25d616f808292e7 0x12a24bbc1030105 0x158c2ce497988d6 0xf2c2c2497b8c4e)) (q (w 0x17042c2497d840a 0x123a4bfc55d0782 0x7dc007498188ce 0x1e7c38649838416) (w 0x1c3600380c70dc6 0x9c24c2c09f0105 0x1e5c3a54987840a 0x1ec1c189898e0e))) (q (q (w 0x84400582189317 0x86606083188423 0x96a4c0c5011301 0x9624c6c2250b6a) (w 0x1aca4c7c5af044a 0x264e2ba89918c9e 0xd32450c6851141 0xac1e74995820e)) (q (w 0x9c42c185850872 0x265e4be82050873 0x266630e83d50b4d 0x1adc4cdc64f0ae9) (w 0x26761e285848d6f 0x51a4cfc04b0235 0x1b6c42f49a182de 0x2696038829e9347)))) (q (q (q (w 0x1d924d3c21b0b2d 0x1dfc377c41b0dde 0x26a60eb825e8ecb 0x9aa4d5c3c70b0d) (w 0x30418a49ad824a 0x26c6060847e935f 0x208a4d9c5c30b05 0x173c2c149b58d42)) (q (w 0x19dc43449b78cca 0x26ee025811e9373 0x12024dec36f0691 0xeac47549bf8756) (w 0x15dc32a847e9383 0x2c605889a09387 0x12ba4d0c1890231 0x199c32e89c5820e))) (q (q (w 0x27262a98572938f 0x106a4e5c45908f5 0x19ec40847638ec6 0x2736085834c9023) (w 0xc924e7c5bf0b05 0x172c2c049d18412 0x116423e49d3877a 0x275e11d834893ab)) (q (w 0x2692496c3551259 0x5cc0a349d98c36 0x1224096848e93b7 0x39419049dd8cce) (w 0x278606f832093bf 0xc4a4f1c2cb0735 0x164a4f2c48f016a 0x1c0c03d49e78aa6))))) (q (q (q (q (w 0x27a61eb85968e07 0x27ae07986870669 0x11f24f6c1dd10c9 0x27c618a89ef8cb2) (w 0x1baa4f9c1dd1201 0xc424fac0ef01d6 0x194423e49f785ea 0x27ee278847c93f3)) (q (w 0x27f62ac855b1119 0x47a4ffc061081d 0x19ac2d34a018182 0x12b420184b29407) (w 0xd2c15e816a8807 0x11241fb416b869a 0x119425b848a940b 0x2826288848a940f))) (q (q (w 0xd42505c2f5066d 0x17a435c4a0d8436 0x1da63b4841a941f 0x14ca508c35f064d) (w 0x284e25784b108d6 0x167247cc35911f1 0x1bea50ac6890c5a 0xe9423d46fb8f3a)) (q (w 0x28660308272942f 0x1d4a50dc2a30665 0x1b8c00347538f3a 0x6640a94a1d8f3e) (w 0x1a5c3654a1f80d6 0x117c28c84989443 0x288e4ab83128a33 0x160a512c05f04e5)))) (q (q (q (w 0x178c1404a27840a 0x3a428b84ac8503 0x27be4f783129453 0x12b2515c55d1429) (w 0x1a5c35a4a2d81d2 0x28c63268312945f 0x229a4c3c059130d 0x255c1884a3392ae)) (q (w 0x8e4319859e946b 0x28e622c849c946f 0x1ad451dc65108f5 0x1ae42f9881c947b) (w 0x17f42af8582947f 0x282521c5cd1483 0xe340414a4580b6 0xbac47a4a478716))) (q (q (w 0x29260ea89f691eb 0x1f32458c8b10f85 0x22c645885bd0b62 0x1ffa525c9f70ffd) (w 0x7543e54a4d85ea 0xe140414a4f83c6 0x19d44dc4a51870e 0x135426984a89373)) (q (w 0x294e11b834889ab 0x4e252ac0b50631 0x40c491488f911e 0x28ba52bc34b0692) (w 0x28bc4114a5989ce 0x297608084ac94b7 0x11de32a84770aed 0x90a52fc1dd0629))))))) (q (q (q (q (q (q (w 0x2986322859f05b6 0xcca531c2f51139 0x147440c4a6585ea 0x29a640d882314cf) (w 0x29ae33c867b100d 0x1f8a536c2f51141 0x71c1374a6f83ba 0x204633a881094e3)) (q (w 0x165a539c0c10f55 0x1e5c3834a75892e 0x26264c4807a8e0f 0xec09b4a778702) (w 0x1a3c1ef84b094f3 0x1c963d0872494f7 0x12ae25586610961 0x1c7a258c1050a5a))) (q (q (w 0x634296c7010f3e 0x18742d3418d80f6 0x15041f484988e3f 0x14b6296807a94fb) (w 0x29fe2ae85bf0b01 0x3ea23bc47708f5 0x19c2540c45908ba 0x3044f841c18382)) (q (w 0x2a1606081189507 0x208a543c0c11445 0x41c48f4a898db2 0x41c255491f80c2) (w 0x2a3636f88129517 0x2a3e349810d0695 0x1c8639f87970e41 0x1e4a39fc4c51285)))) (q (q (q (w 0x106c31187610f42 0x1e4e13e81c48ec3 0xb6e17482db0105 0x1d7c3cf878b0bf1) (w 0x1e7c39142e98836 0x1b8e00381eb0dc6 0x1ac23afc10b0695 0x195c2ba49438d2e)) (q (w 0x2a4e2b081c49523 0x23ea54ac0c10625 0x13c44f8409f813e 0x27c636f881a91f7) (w 0x28ba54bc4f10d61 0x2a6e4118a9989e2 0x206a54ec27d052d 0x204c54dc6d91536))) (q (q (w 0x2a86112825a953f 0x2a7e40986df153d 0x2a22373c6e7000d 0x26241bf4aa38cea) (w 0xbdc0ed86e886ff 0x25ac38b498985f2 0x1c1c03d496b800e 0x27fe1ef89fe8e0f)) (q (w 0x2a9622c80f30935 0x2a9e34783df0b39 0x2aa640f85b11029 0xa02555c5530b29) (w 0xadc45242818576 0x233e03088ce914b 0x248247bc35911ed 0xc0c48c49218b9a))))) (q (q (q (q (w 0x25b62d5896c9233 0x28da4b7c4c312dd 0x1a1c4394a378d12 0x295e1ae8a5690e7) (w 0x1a115c6830455 0x1bc400346ed8dda 0x1bc6382807a800f 0x1ea380c70100f5)) (q (w 0x1d1417f407b8e12 0x106e3b3841a85ff 0x118a382c77308c5 0x1dd423147098eee) (w 0x1c063cf870088c7 0x1c3a37fc7a10dfd 0x1e843bd470f8f42 0x1d9e3d0878c8e8b))) (q (q (w 0x252a373c7a10dcd 0x1e8438247738f42 0x1d663ce87588e0b 0x1c62388c79d0e21) (w 0x1e7439747198f3a 0x118e3ce84628e5f 0x1c9a17fc79d05fd 0x1e5c37647278f2e)) (q (w 0x1e3c380068ddb 0x106a03dc78700f5 0x1d3c38a441b8f0e 0x1c763a7871c8e2b) (w 0x1cca395c74f0e55 0x1d3c39c47338e9e 0x1d0e3a787428e73 0x2a923a6c74f0e99)))) (q (q (q (w 0x1804211474f8d0e 0x1d8c2f881ea8c03 0x1dd650e86e90e46 0x16862d0865f0b49) (w 0x123a3bbc2f50669 0x155c32d477b8cde 0x1da437787090de6 0x2823c3c51b0a3a)) (q (w 0xbe437440a180a6 0x157c338478d85ee 0x12b434783e28f2f 0xd941d1479d8956) (w 0x158c2f3479f85c2 0x1c2c3c447a18c62 0x56c2678525011e 0x28841cb83950d6a))) (q (q (w 0x199c24545258d2e 0x1a24318859c8f13 0x252e0ec825e8c63 0x96a454c8a907b9) (w 0x12a2552c21d0392 0x11ac2114aad8cd6 0xc144974aaf895a 0x1ec3cc8622925f)) (q (w 0x186c30384229563 0x2ace22e847c8c0f 0x96a55ac60f0845 0x61c08f4ab7807e) (w 0x233255dc0451573 0x270a55ec51b0a42 0x2b062dd8abf8756 0x8942d785530b2d)))))) (q (q (q (q (q (w 0x1d641ed4ac38d0a 0x19fc49b4ac58de2 0x13a42778768926f 0x2b261d58576958f) (w 0x2b2e05d80c31119 0x2672566c301063d 0x14cc2544acf841a 0x3a408d4ad1821a)) (q (w 0x1f4c2f4889295a7 0x1854301842295ab 0x112c372876a8c2b 0xddc1bc86f095af) (w 0x2b6e29080fc95b3 0x2b761ea861d0b39 0x29ba568cad1095d 0x180c35e4a6f83aa))) (q (q (w 0x17042c04adf8d46 0xe741a84ae1877a 0x13a423e439d869a 0x110c2a24ae388b6) (w 0x2b9e103832695cb 0x1b2a38fc21b0e3d 0xeda574c15902b6 0x117423e847f0856)) (q (w 0x1c0438187510dce 0x2bb64b580fc95d7 0x462577c51d01f9 0x1af2578c17f02c6) (w 0x116c32d4af38c2e 0x2bde2aa877295eb 0x2bac23f865b0762 0x2be6381800508ba)))) (q (q (q (w 0x196c363858f07b5 0x3f422c851d0932 0x1c1c38d8ae315f2 0x1cb257cc6f10eb2) (w 0x1dfc27c4afb8dce 0x10ac23f44f98dde 0x10b42404afd88fa 0x2c061db88ea95ff)) (q (w 0x268a581c03f023d 0xc041b549a38daa 0x151a582c325064e 0xd4c1904b078896) (w 0x156c2cb4b098602 0x2c36025825a9617 0x2c3e12f81170731 0x33c588c0e1001d))) (q (q (w 0x96400b825c9627 0x13e657e84f8962b 0x208a58bc1c704b1 0x61408f4b198daa) (w 0x2bdc2ba4b1b808a 0x20740ec89c30762 0x17a430886090fae 0xbfc0d7825895ef)) (q (w 0xd4457c821b0152 0x2bdc35e865d0d2a 0x2b643ff87030602 0xdbc1ba837706f2) (w 0x3a4571830d0732 0xe94038844085ff 0x113c4e9881d1386 0x199435186a50846))))) (q (q (q (q (w 0x9443eb86110d7a 0x268458d82ff0596 0x26ec40a811f007e 0x24a435e42ff8312) (w 0x182456f855d15c2 0x16cc40e844f903e 0x26ec40a82ff0b72 0x19d436d881b0312)) (q (w 0x2c3c3748ad885ff 0x84c04282cb0356 0x184430480730fae 0x24a601781c70c1e) (w 0x964506c36f1419 0x1c43eb82cb161e 0xc8421180b106d6 0x19a432e86a30d4a))) (q (q (w 0x71c3d589290d7a 0x24a61c880b5160a 0x16cc40e844f1029 0x53c49485b90b7a) (w 0x2d405c80bf02a6 0xbfe3d58b1905fe 0x1e344ac8af10de1 0xe641648251062a)) (q (w 0x113e08f803f1636 0xc540e581dd15d5 0xddc1bc8ad90f1a 0x47c4dd803f089e) (w 0x2c6c36d881b0312 0x2c6417f87ed0182 0x58408c42ff8f56 0xc041a9831e889f)))) (q (q (q (w 0xdf41bd87029253 0x2bde36e881295e3 0x6241cd42ff85fe 0x2c3e30487e295f3) (w 0x97a58ec67912bd 0xe942c34b1f859a 0xbfe17f88169643 0x2c1a118c23104b9)) (q (w 0x2c1e1d883ab08f2 0x2c8e12f81ad04b9 0x97a592c17f072d 0x1bc2593c03f03be) (w 0x87412c4b29830a 0xfc4d44b2b8392 0x2cae59586e91353 0x19c217fc2ff1041))) (q (q (w 0xbfc3df4b2d88d6 0x15742e0858285ff 0x2cc6182800e965f 0x251a599c11504b5) (w 0x1d9427b43898712 0x172c4d283ce8ecb 0x6141cd49478c82 0x6042944b3585a2)) (q (w 0x1e0422585470a82 0x2aec4df87730eda 0x11ea571cae313aa 0x23c08f4b3788b6) (w 0xb5e3a082d69673 0x2c4259dc1cb0dcd 0xc7c19383050606 0x159411f859e9623)))))))) (q (q (q (q (q (q (q (w 0x251c2c34b3d8d22 0x3845898561113e 0x251e3068209160a 0x13c459fc6d71035) (w 0xbfc4b386b91046 0xc141904b41902e 0xb241bb83949687 0x5fc1bc8396968b)) (q (w 0x208c5a3cb45119a 0x13c4276881b0dae 0x2c1c5714b49966a 0x1dcc40d876d0312) (w 0x28f4411869b0dae 0x17c45a48a2f0d6a 0x1f5a571cb350bd6 0x10bc5a489470bde))) (q (q (w 0x251e40987ab102e 0x206c583c2cb15f1 0x1a6c21686d705d2 0x1ad451e88230d32) (w 0x2b8c40e8947145e 0x204c3d5881705fe 0xcbc12e49479682 0x1b7e36f8a9a95c7)) (q (w 0x251e40b82ff128e 0xfdc40f83d701f9 0x26ec22685bf02ae 0xedc2c4804b133e) (w 0x1c5c3a885e9074a 0x207435989b10ede 0x13c427a86e7143a 0x196417c82f50f1a)))) (q (q (q (w 0x76c0e581dd0ca6 0x2c6c54a8a23038e 0x1fb454f80c10632 0xbfc40b87ab128e) (w 0x267e1ea84b2928f 0x2a6e3b185570dd1 0x15ca58dc6550b2d 0xa9c3b04b418aaa)) (q (w 0x2d2e0f6825a9693 0x2d3615682a704b1 0x2d3e0ab81630a85 0x2d1a449c5551125) (w 0x117423f4b47966a 0x2d4e2ae889e96a3 0x19c25aac4f10d69 0x220c007846f060a))) (q (q (w 0x17f410681f90846 0xe942c085850c16 0x28541ef88191396 0x11be52d855d0d12) (w 0x182c441c5fd0845 0x1acc2f78b4694b7 0x1b5c4118a8d0d2e 0x13c427684f51036)) (q (w 0x205444f87d708de 0x25443eb446f8aba 0x28cc0e383a5113f 0x206427888fb1396) (w 0x285436b83df1036 0x2b641ca48fb8aba 0xc4c0ed82530f1a 0x208c54f8b350632))))) (q (q (q (q (w 0x11bc3f680c111f6 0x1eac40e8815103e 0x16e42de85b3102e 0x94e17f89470b52) (w 0xc9217fc5db0cb5 0x11b4486446f819e 0x83400748fb8216 0x285627686b4928f)) (q (w 0x2a362b9865508f5 0x27d215fc2bf0485 0x14743634a9f859a 0x2c4c5a14b478cfe) (w 0xdd434086ca9687 0x9725acc69716af 0x19ac2464b5b844a 0x2d7e1e0858516bb))) (q (q (w 0x1b9a5b0c0f30671 0x19125b1c2fb05fa 0x41c4634b658886 0xd5c1a64b678d26) (w 0x17b44494b698602 0x224e32986c88bdb 0x1224245803507a1 0x2db63ac876296d7)) (q (w 0x2dbe17a83750669 0xc524bac2ef12e9 0x1d5c1ec4b7183ce 0x60c1cb4b738dce) (w 0x12325bbc37316eb 0x173448a4b798986 0x2dee1018a10922b 0x168a5bec66f0915)))) (q (q (q (w 0x1a9430a4b7f8aba 0x2e060c483988c2b 0x1d525c1c51d0a81 0xf5c2c94b858de6) (w 0x2e2601b83ce970f 0x2b2e27484ef1595 0x27ac5c5c6590935 0xf0c4b849eb81e6)) (q (w 0x2e3e34f86c6971b 0x374246802b0275 0x2e4e2b186709723 0x23325cac0e90955) (w 0x2a407c4b978d3e 0x2e6e1d7878c9733 0x20725cec4590931 0x1a745cb4b9f83ba))) (q (q (w 0x2e265c48580972f 0x284c3378179151d 0x160a5d0c4ab095e 0xc925d1c6bd0cca) (w 0x18f435e4ba5838e 0x1a4411f8350974f 0x197c4e24ba9860e 0x843864bab8cd6)) (q (w 0x2ebe32786b0975b 0x3e25d8c71901f1 0x260c3eb4bb3814a 0x344071800e976b) (w 0xa542f08284976f 0xcc1384295853e 0x262418945e1804e 0x11a400749898632)))))) (q (q (q (q (q (w 0x2eee1d2848e9773 0x2ef61bb83791199 0xc425dfc4e708f9 0x2dc1894bc19522) (w 0x1c0c37886e70f1a 0x2f1605e878c9787 0x122a5e3c3190622 0x2f2e05a8bc989ce)) (q (w 0x4d25e6c64f0ae5 0x62c1cd4bcf82fa 0x23325e9c2d117a3 0x2ddc1b88bd58316) (w 0xe8a5ebc3950736 0xc425ecc36f02fa 0x1d8a125c3330496 0x1acc2178bdb89d6))) (q (q (w 0x1a6c35a4bdd8d6a 0x3642484bdf89d6 0xbd4125839497c3 0xdd43408a648497) (w 0x2f9621288cc97c7 0x2332571cae30239 0x2fc3734be789da 0x3cc08e4be98172)) (q (w 0x2fb6278854297d7 0x2f2e1898bcb0d69 0x2fbe110821d0dd5 0x4725f8c3d7093d) (w 0x168440f4bf38302 0x23342fa82d497eb 0x1ad435c86990d36 0x1aca5fbc7010e76)))) (q (q (q (w 0xb545fcc6990bde 0x2fdc27584f30ed2 0xdcc38587010e76 0x6b4188473b86e2) (w 0x2fee1eb849897ef 0x15125fecb1b0931 0x2d9a5ffc08d0112 0x2f343594b6787be)) (q (w 0x28ae2df8a2a979b 0x160a600c2031621 0x300e2ae860d03fe 0x2c420d0c1a11035) (w 0x2d0a602c8c51102 0x2d0e588888103e2 0x1ffa451c1931145 0xb944d24c0786ea))) (q (q (w 0x189c2b1859e9813 0x189c2b18aa69817 0x144c30786bc981b 0x2d4e2df8b528c1f) (w 0x15da607c1d30dd1 0x2272608c3110cae 0xa8c2ca4c138cae 0x5943784c15854e)) (q (w 0xa942a385430126 0x295652a848a982f 0x5a609f81690275 0x244260cc1650a89) (w 0x1d441da491186ba 0x194c3594c1b943a 0x78c2f98311183b 0x1a4c25c88c6983f))))) (q (q (q (q (w 0x3fc46e4c21820e 0x20c081834e91bb 0xd9417582dd14a2 0x2a6e2aa8a9a869f) (w 0x308e23f86550ae5 0x30962f981e31781 0x309e34c85eb0d65 0x77417c80b70629)) (q (w 0x30ae4fc86b09853 0x2396182836111c9 0x2cb2478c1f911e1 0x712616c6a90d16) (w 0x1692617c2b9057a 0x169634785c907be 0x14742c9864f0d8d 0xd1a618c3d70cfe))) (q (q (w 0x7cc007434791fe 0x2732619c20511ff 0x26c13849cd8612 0x3410a409b84da) (w 0xc1c0074c358012 0x30e60058244986f 0x30ee09c80270279 0x30f6183823f0699)) (q (w 0x47a465c4b51195 0x124261fc0bd0082 0x26ea620c0d90986 0x17c13a4c438312) (w 0x311e0308274988b 0x2bc438185210d95 0x34c0074c498d02 0x103a626c48b1897)))) (q (q (q (w 0x1dac2254c4f87be 0x23ce18188f28ed7 0x164628c20504e9 0xddc31086c898a7) (w 0x8ec1a64c558cfa 0x2c6e58d849c98af 0x2b623480ad091d 0x25f4071866b091d)) (q (w 0x9b4014827298b3 0x122c21b83d098b7 0x140c2114c5d891a 0x157c630c50f18bf) (w 0x31664be83cb18b2 0x11a4440866f0645 0x319634b86c698c7 0xd22633c9610965))) (q (q (w 0x12620bac34d02ea 0x31a628e89370ca2 0xea61d483af1119 0x2f72635c44907f1) (w 0x154c4f44c6d984e 0x11242a249e98b5a 0x11240c5854698df 0x11b408584b28893)) (q (w 0x31ce20f83d098e3 0x167a63ac3d1091d 0x9d263bc565046a 0x12a2029c2eb00a6) (w 0x18c1384c798cde 0x2a3c041409b8136 0x18c47b4c7b94a2 0xa41364c7d80fe))))))) (q (q (q (q (q (q (w 0x23dc11b82dd18fa 0xb762e18b7e8053 0x261a5bfc0d1001d 0xbac62249878b9e) (w 0x8ec34882dc85d7 0x311632f858285bb 0x31f60bc84db0a65 0x16b62a985ad0ae9)) (q (w 0x15da543c4f1150d 0x210263fc3af03ce 0xf042464c8187ae 0x321600a870c9907) (w 0x43a643c09900c9 0x8041914c8982d2 0x912646c0db1917 0x7dc54e4c8f837e))) (q (q (w 0x18c62b18630953b 0x2c3a3d0c6a70f41 0x182453f4b0f8c22 0x30362e28c0c9923) (w 0x2732638c69318e1 0x182c4e949cd8d26 0x2b862ae8ae093a7 0x273a237c30508dd)) (q (w 0x1a4c4e249cf8aba 0x314e2e78c52938b 0x285254ec6051539 0x184c6044c938d36) (w 0xa61ac80289813 0x2b424c3c987132d 0x16fc60149978d26 0x2d863438b6095a3)))) (q (q (q (w 0x21c24f5c68713d5 0x19fc63448718d0e 0x232e23288ca98d3 0x25541e084c316b9) (w 0x325e5ae8580992b 0x180264cc66b0b01 0x1a045b746018c26 0x1a14112833696df)) (q (w 0x16ec4a54c9b85ea 0x32764ac88a09297 0x327e0fa8207001d 0x1ba2296c52d031d) (w 0x31b2650c1db0396 0x2f1618c8311178a 0x1ad42f884eb1199 0x328e34b8c2712ce))) (q (q (w 0x17c4652c4f30d71 0x7743298310994f 0x3f2654c1dd178a 0x123a655c7070e36) (w 0x7743ba4cad81ca 0x29762368a5c995f 0x32c600783030641 0x250a659c171028d)) (q (w 0x17a44554cb589ce 0x32de2f989429157 0x32e605a84e71445 0x1e6265dc1c71699) (w 0x11408e4cbd80f6 0xabc3634cbf830e 0x7e41924cc18d96 0x16dc1d58c229987))))) (q (q (q (q (w 0x145c1b78a209847 0x331e1e5877a998b 0xc9a664c4350921 0x30ac2ba80b5038e) (w 0x2e45594baf975e 0x3336060847c9997 0xf3a667c08b023d 0x119c2c385830b9e)) (q (w 0x31842474cd18cd6 0x2812669c46901a2 0x191c3594cd58092 0x236e46d832499af) (w 0x33661e180e30919 0x336e30286190845 0x26aa66ec697126d 0x2fba30cc1f70c32))) (q (q (w 0x2ec37349ab814a 0x28a651486ca99bf 0x338632b86490665 0xcc619c864d0661) (w 0xce643081dd0ff1 0x1eea671c0d7064d 0x1ae2672c7f70b72 0x3ac19b4ce789e2)) (q (w 0xb3c3814ce985fa 0x259a675c773058e 0xb3c4664ced8bd2 0x33c6052833699df) (w 0x2322679c1dd04b5 0x2f642a148c98596 0x2c225ecc51d126e 0x12542cb4cf581ca)))) (q (q (q (w 0x33e62f9896c99ef 0x28f267dc2250661 0x1c2a67ec4f10756 0xd5c1904cff8316) (w 0x340e0e388ae9a03 0x1ad2556caad0b4d 0x7745e24d058c8e 0x34263c683109a0f)) (q (w 0x2f42685c04304bd 0x1bc25e8cad9059e 0x972686c04f0df6 0xc046804d0f8446) (w 0x34460ea83189a03 0xc8a689c0ff0699 0x245268ac30106ae 0x3a424f49158406))) (q (q (w 0x34660df82429a2f 0x2ee268dc5570369 0x1d8a68ec1f9041a 0x35c6804d1f9942) (w 0x348e06f8d009a43 0x192692c51d12bd 0x2b1a012c14b004a 0x6b43754d278e3a)) (q (w 0x2dc05e86f28dd7 0x34ae1d589b09a53 0x1512696cc611095 0x1242697c543084e) (w 0x18343f34d318782 0xf140074d33961e 0x77432689ae9a6b 0x34de3268314935f)))))) (q (q (q (q (q (w 0xc5269cc4b710dd 0x34ee326848b016a 0x26a26ec4dd0ce1 0x26e2ae8c33130e) (w 0x122624480350915 0x268204dc5c30135 0x25842564d3d8182 0x54c26c81469a7f)) (q (w 0xefc6274d418296 0x18344aa405980b2 0x119469c43bf8aba 0x350e2f48582989f) (w 0x35162a384cf0a51 0x293e5278a6f0f71 0x2f2e323864d1795 0x13926a3c62d0b3d))) (q (q (w 0xdbc1a34d49828a 0x71c6a14d4b8436 0x35361528bc29a87 0x5326a7c36f072d) (w 0x58408e4d5189ce 0x1f1465488469aa7 0x211469588589953 0x3045184d558c96)) (q (w 0x35661f184a89aaf 0x34ea654ca871951 0x134c437886503ba 0x19cc23288b5132e) (w 0x215c4dc83df1022 0x213245ac6750cf2 0x2e8407488b5150a 0x26e4408867307be)))) (q (q (q (w 0x217c0c4867910ae 0x1b8245ac6751066 0x280405a884d1272 0x22d4420804b1886) (w 0x217c0c4867910ae 0x2cb245ac6751066 0x274c1e28423127e 0x24e66068c910aba)) (q (w 0x21924cbc64d14bd 0x21ac4da89971272 0x12dc42680c1150e 0x215c4dc88110ce6) (w 0x2f0a49cc6750cf2 0xb2452fc1cb02c2 0xe6c1888b35072e 0x2104025811d187e))) (q (q (w 0x217c0c488b51272 0x217e33a88330c9a 0x213245ac3bb0845 0x15744f64939952a) (w 0x26d449f86711a6e 0x14244658489016a 0x11944dc88110ce6 0x19d433c8857096a)) (q (w 0x14245e5886a8a13 0x19e442b8465096a 0x1f4449c867510be 0xc341b686750c9a) (w 0xf0464845098222 0x217e1f08a2a9023 0x1422465c5ff1569 0x222c4aa49b98daa))))) (q (q (q (q (w 0x27b632385c10aba 0x27b41cd82cb1a65 0x15ac2e0855d12aa 0x34e465c848c950b) (w 0x219c4298465096e 0x19e433b83c1150a 0x82c6998586950b 0x278c00787e70796)) (q (w 0x15ac40783070612 0xf2c071848e950f 0x200c1838309001e 0x58445483f4965b) (w 0x123c1cb811d074a 0xc4c16882c9016a 0x19342de804b0736 0x108a61fc6790cee))) (q (q (w 0x34de2478cb9878e 0x30b43538a31016a 0x19cc61f8b2d0ce2 0x2cb623281890cf6) (w 0x2a1c33886a71a59 0x119459684e71a0a 0x11c4339855d10be 0x217e0c48a850cf6)) (q (w 0x341423284e7187d 0x217c433883d10a6 0x19e433b8189150a 0x71c2f489ce90bf) (w 0x204a542c31119ae 0x26e440d850910be 0x12dc6968a5490bf 0x21540ee8c0d08ca)))) (q (q (q (w 0x295633c847110c6 0x2f2a543cd0710a1 0x2a1c596c465096e 0x295633c864714aa) (w 0x219c19c8bc510c1 0x191c33b8a55061a 0x193444e88628673 0x2a1e683883a94ab)) (q (w 0xe5c1888a5f0239 0x12c1cd82d10592 0x295451880bd150e 0x191c32681890672) (w 0xce444e88588673 0x204c42f89b90c9a 0x217e3268a848673 0x31b252ac6770f9a))) (q (q (w 0x2dc52fcbc5181e 0x29543e58313017a 0x26e419c87cf0f92 0x28aa19cc6470c9a) (w 0xfda3e4c84307be 0x1f74161860d16ca 0x16f402589e30736 0x16fc3e483d5106a)) (q (w 0x2a544248a2b0c5a 0x19dc19c85090c9a 0x212a3e4c1890cf2 0x1f246548863135e) (w 0x1f263df83391372 0x7542738af30fb1 0x192c3268315199a 0x265c41647d98182))))))))) (q (q (q (q (q (q (q (q (w 0x1a8606086a10fb2 0x30435089fb1061 0x192c3e488270f82 0xce640d83390a12) (w 0x1a861f08a2b10a5 0xce619c86d70a11 0x2f2a284c89d108d 0x158433847c988ca)) (q (w 0x265e244800e8fb3 0xce24d7c6751045 0x206219cc9af0db2 0x16e441d49b98cf2) (w 0x18b440f49fb8b7a 0x2a166a7835094ab 0x1612543c46d0ce1 0x10ac1f84b659972))) (q (q (w 0x26bc36a8820987f 0x25f449f86709953 0x123a666c5c30aba 0x19ac630848b07f6) (w 0x302c2d0859f07c2 0x28c42e3862d016a 0xce43398a6b0476 0x16421143fb935e)) (q (w 0x18c42978565001e 0xf7c2e484a90b46 0x8ec23284b711f6 0x2f2c2528a8480b3) (w 0x23ee23286730312 0x15c4137803b07e9 0xb9418886b3038e 0x21642db8c250fc2)))) (q (q (q (w 0x15741ea88fb1072 0x1642cf85a10cda 0x191c32686730476 0xce42e383fb1952) (w 0x1e8202cc9af0c5a 0x35223d0c5fd04fe 0x122c65c84a30d52 0x3c3d08c6119a6)) (q (w 0x316451b859f046a 0x11942ae8a2b1806 0x297c405862d0b8e 0x28c405a80bd016e) (w 0x19cc1fd80591012 0x19ec4d783390c8e 0x2cb442940599952 0x1e5a1fdc6790cee))) (q (q (w 0x139c2478cb90d4e 0xc24638852f0d6a 0x128e23286470ce6 0x19c461685e51971) (w 0x15840f981c50b0a 0x128c0078233060e 0x297c43085cd18b2 0x28c405a80bd016e)) (q (w 0x214c23283fb07c6 0x19cc02c880d10b6 0x19dc4d783390c8e 0x166654867b0cf2) (w 0xfee2e1855d1a8d 0x24fa02cc0591025 0x1aca251c23b18b6 0x191c32683111a86))))) (q (q (q (q (w 0x16655180588bcb 0x20123cbc6d5135d 0x1e8633d80591aae 0x2dc52f83fb108d) (w 0x355c4258a31017a 0x191c339823b0f2e 0x1e8402c89af0672 0x1e846ab88488f43)) (q (w 0x35523d0c67700b2 0x16942cf88390aba 0x202411d85c70c5a 0x19cc3d0885b109e) (w 0x19dc02c89af0672 0x268a02cc67b0cf2 0xce633a80590a6e 0x12d433c87c910ad))) (q (q (w 0x19d433c885700b2 0x19d4326886b1272 0x1b5c02c43398672 0x25a42cf40598672) (w 0x16ec2bb43398b4e 0x20fc0ee85bb8756 0x1e86324884b10c6 0x2d222ddc6490b75)) (q (w 0x283412b46498baa 0xcc1354257872a 0x15461d813b013e 0x1f862e189868f93) (w 0x128c2f0809f0269 0xd7411d8347069a 0x192c43c45e180aa 0x1e863d087ce8c97)))) (q (q (q (w 0x20a423c199027d 0x174423484f80ba 0x7c05d8b3a908f 0x216e32683130622) (w 0x192a43cc2331239 0x8fc2d1464b89e2 0x24762888be091f7 0x2d5249cc97510f9)) (q (w 0x66404149698c8e 0x41402d8082930f 0x245a082c139027e 0x143c664491783fe) (w 0x115606c889508aa 0x20a2ddc1dd0b75 0x161a0cac1a3032a 0x145244ac3cb0416))) (q (q (w 0xe9c3b14515886e 0x8ec1a749a39942 0x28c645483f6941b 0xd1a4b8c3cb12e1) (w 0xd3251bc35d0476 0x2a1a52fc9cd186e 0x273c01b800f127e 0x15743048c91136a)) (q (w 0x171c2f08a5e9547 0x19c425085a28bc3 0x16fc5518307047e 0x16c5284a5f8aba) (w 0x297e4da8a5e9547 0x2152596c0590f55 0x210c350881113da 0x1a864d786790cee)))))) (q (q (q (q (q (w 0x12b449f86d10ce1 0x11944b8855d020e 0x24ec5e5880e8da3 0x19cc4d786d108ca) (w 0x1792368cb2d0cf6 0x217c42549ed8b7e 0x1a8436888169677 0x1b4669989ce8d43)) (q (w 0xc444538bcb838e 0x229c4b48bca9807 0x2f2e2b5864d0622 0x217204ec09d0c89) (w 0x15743cb8bcb13da 0x139c50b46a18d42 0x2f2e5cf831093db 0x19342844c2d8c9a))) (q (q (w 0x1a863508c2c8a13 0x1a8635086d7135d 0x15ac356864d1805 0x16ec41c4c03985a) (w 0x216425c84bd108a 0x1eda2ddc0590f66 0x1ece601805910be 0x12e459d89691041)) (q (w 0x1a8460187b31372 0xfc44ae844c908b 0x1db4217847907ba 0x216c35986b50eae) (w 0x217441c85bd0626 0x12e425e8b3b108a 0x19dc323864d0f66 0x300c4dc86a10cf2)))) (q (q (q (w 0x1e844b48508889b 0x16ec59684b9097a 0x1a841248c03089a 0x11364d786d71372) (w 0x1f8449f45098f7e 0x3a2ddc66d0476 0x1a8608384b91722 0xc1c00780551271)) (q (w 0x108c29789788f43 0x27fc3188411086a 0x12f41ef80610b92 0xfd44ae804c8c63) (w 0x26bc33983fa8f67 0x1b4c253835087f7 0x17a404b8298894f 0xc443598285038e))) (q (q (w 0x291c3d2838b05de 0x19b42db8c25094e 0x2cf42cf87af0cca 0x171c60585a50b42) (w 0x1edc1fd87b50c5a 0x164323864d0ce6 0x8ec4dc8797135e 0xe343d040978a12)) (q (w 0xd7451b89cd069a 0x26bc3398097020e 0x25e284823b1372 0x203c2ae85c30bc9) (w 0x25c3cb844d0f7a 0x115432242998cf6 0xc4435981c70bd2 0x12e431685c705ca))))) (q (q (q (q (w 0x192c61288050faa 0x203c323864d0b6e 0x11343de86311006 0x26bc53580590f52) (w 0x25c3cb88090ce6 0xa6440540598cf6 0x1b5c33d809700b2 0x16633b881f135e)) (q (w 0x3a04bc925001d 0x52a14cc0d301ce 0x284c255817302da 0xfee2b288fa85df) (w 0x2ca226c6a31725 0xc24236810b1a7e 0xc8c1008c5c88ab 0x2cc4b08c70894f))) (q (q (w 0x5aa284c46d0216 0x179609885a58332 0xf32316c875029d 0xf360a980390a26) (w 0xde40c58d090de1 0xb2c5a283950736 0x354007463183aa 0x1692339c0c90c97)) (q (w 0x1d8436345a5824e 0x4a449c46d39982 0x168c336834d02ea 0xd7411d86910b8e) (w 0x1f40b880248253 0xd2c09a8241071e 0x9634885a5069a 0x18241e78037139d)))) (q (q (q (w 0x2f2c3f642419922 0x1e8630782410f2f 0xbcc33487bf08e2 0x11c42638107004a) (w 0x1ed654c88208f4b 0xeb423d47a58f4a 0xeac23b89be875b 0x15542ab8aca88ef)) (q (w 0xeac2bb84771582 0x1bc0a947d583ba 0x1a9435184230a26 0x9023f0c00f00df) (w 0x182435e88098a26 0x20740ee8ac89017 0x27ec3cb8657102a 0x11c440587ed0f2f))) (q (q (w 0x1e9409887bf0fc2 0x1fb43cb87be8fc3 0x1af410786650b0e 0x54c21d843f00e2) (w 0x2cc0a284230a26 0x24184846d089a 0x131c08386910fc2 0x1f863d2813108e2)) (q (w 0x1a8c3528cb30c59 0x1e843df4839801a 0x169c30e86c90ca6 0xdbc41c86710942) (w 0x1594183823f1752 0x131c08386910fc2 0x1ed43d2813108e2 0x1e863488c3c8b4f))))))) (q (q (q (q (q (q (w 0x4b406480d5001e 0x11c426381070b4e 0x1e9629984b28b4f 0x27ec40a87d51039) (w 0x30c18c47e18f7e 0x1a4452f484583b6 0x28cc1d382e890b3 0x28f435c86990d36)) (q (w 0x21644358b5509e2 0x21042de87d510ca 0x131c2d387fd0fa2 0x18c43eb43a788e2) (w 0x1efc422c8450b4f 0x184435e48598fda 0x29bc609857490b7 0x18443048b0f13f6))) (q (q (w 0x217628886bd0bd2 0x277465c843b07a1 0x54c35186a500de 0xa42037c51101b2) (w 0x21742f482cb03aa 0x54c033806f0d7a 0x19e28880d90262 0x169401280b1029d)) (q (w 0x9634886690d4a 0x195c4fd8c7f1039 0x229c30488150b4e 0x9435e885d050e) (w 0x205c06c851100ce 0x208c3f687bf074e 0x169c2de8d0a804b 0x1f5c16581d5102a)))) (q (q (q (w 0xa463df80679046 0x31942d3c5d50da5 0x259c27584f314d2 0x12e44108697145e) (w 0x942c58823102e 0x139c42d4025874e 0x20264048af2874f 0x13ac27985d50ec1)) (q (w 0xf6c2128b6c90bb 0x272c2a0869d0d3e 0x217e28e893718d2 0xb2c3ef8ac518d1) (w 0x62c0c18b45072a 0x249628e8b9c91f7 0x62c4b4cac51032 0xde44b449798306))) (q (q (w 0x25e41cd839705a2 0x12f41f3858b168a 0x3e4054831292d3 0xde45ba49799766) (w 0xf6c4878978935f 0x1f1c28e8925163a 0x162c194811112d2 0x205c4d784bd07ce)) (q (w 0x243e01288230986 0x28bc4b3885d18c9 0xc4242ec51d168a 0x25a605d842d1a3e) (w 0x176c1bc8b990cb5 0x26e634e8b47126e 0x150c69784e90ee5 0x62c5a28ac493bb))))) (q (q (q (q (w 0x1c744dc89dd0306 0x2c741ed87570eba 0x1fcc28e8459124a 0x243c3fe87bb0fea) (w 0x941f384bd0986 0x962c583290222 0x206a487c0c30dd1 0x1c32012c813004a)) (q (w 0xc4c18881db0396 0x13ea4ffc65908c2 0x1c1c66086970d3e 0x25e438b871b0e8a) (w 0x4a61f081288e8b 0xe5416185c70945 0x41c51b834d06de 0x28ce1ae823b0d22))) (q (q (w 0xc441ca82f31379 0x244413981c70586 0x8ec34880610b92 0x19b419c491186ba) (w 0x1b1c1b7861d0692 0x147411d8691126e 0x244451981288673 0x41c2f04025804a)) (q (w 0x4a61ae823b0d22 0x348440980250fd9 0x17865178820804b 0x207244bc301112d) (w 0x20843eb89119216 0x28ce0748b1c937b 0x291e42a8d251095 0x251a52fc51d1639)))) (q (q (q (w 0xb2c1ca494783f2 0x35040b8814a94d7 0xd44040824494df 0x1fca560ca6f1a82) (w 0x12f425c88590522 0x2166036800e8523 0x4b43498ac10522 0x12f41f185090262)) (q (w 0xa7a560c12d004a 0x139c43d4ac985b6 0xa4c33886bd08ae 0x18b20dec1f7037a) (w 0x1774565c4b312c2 0xad461782970cd6 0x19ac3c942b98572 0x5e40b884b30c5a))) (q (q (w 0x20e40de82b9071e 0x1424349833d14de 0x6f631d85e682e3 0x181c35e829710ea) (w 0x2b2a15cc67108d6 0xae22eec6670d46 0xd440db81bf0386 0xa4434985dd02e2)) (q (w 0x9425e83e30972 0x5c65608131025a 0xa444b088590295 0x19bc18483070966) (w 0x1a4c096813102e2 0x5c601284bd07c6 0x5e425986670571 0x12f41f18291071e)))))) (q (q (q (q (q (w 0x9140e181b7191e 0xd34012834b057a 0x1f822eec69302e2 0x14143f6881715e6) (w 0x216a41cc1790a66 0x91404085330a0a 0x12cc1488839068e 0x1774334866f060e)) (q (w 0x12e425e83e302e2 0x160a0b8c0250d26 0x2b622eec6090b96 0x150c5d9818b0e32) (w 0xde428e89d5163a 0x15141688ad69073 0x1c1a42cc3991a5e 0x1b341cb86210316))) (q (q (w 0xb3c1cd4875935e 0x1c645e888749583 0x21d64d789790e36 0x1c1c57e871b1765) (w 0x21d424d4acb972e 0x205c43a8b1c95fb 0x207c5348819161f 0x62c5654b2d8fda)) (q (w 0x2c7442c8b3b8306 0x194434e869f0c42 0x24dc366881f102e 0x349a5bac8190a3a) (w 0x51421180f90ba6 0x1b4038800f0146 0x4b40988153029e 0x216a07cc4e70222)))) (q (q (q (w 0x1a8c0de4b918cba 0x50c3038423052e 0x6fc0e180710106 0x287c0a7823d036e) (w 0xd2c09680f902a6 0x139c5c885e506a2 0x206440b8b1d1072 0x2dd41b7837914d2)) (q (w 0xca40888b2d0fae 0x1efc26383e7004a 0xf5c3b040f982e2 0xe6469788590592) (w 0x19e03387ec8287 0x19409a806f10b5 0x2e442f2815300da 0x144406c84c3143e))) (q (q (w 0x17962618066837b 0xf5c28e8875093d 0x1eec3e187c70f72 0x130c0de85e50f9a) (w 0x94194811101f2 0x2cec0a140f982e2 0x1b3434e869f0c42 0x6f622c851d126e)) (q (w 0x206440b83a71071 0x2cb41f38b750fae 0x216c03345e5898e 0x4442f284c30a22) (w 0x3e433487bf00cf 0x208c012832902e2 0x5c6044852c81f3 0x205a07cc0f91035))))) (q (q (q (q (w 0x179640c8a69163a 0x19c0a786a50161 0x41c01283290a22 0x179407c81270246) (w 0x1efc07c810701d2 0x1af2033c81b1046 0x6440a540f98c12 0x2d1c2c7865a8247)) (q (w 0x19e03388128bcb 0x268c18846078f6a 0x1a6434d8a3d0176 0x2d542788a230ca6) (w 0x19c303886b1082 0x2f544f14607897a 0x181c40b49a397f2 0x25a435c46078972))) (q (q (w 0x194c34c869b1396 0x215c5aa84f11446 0x25e24b4c7b510d6 0x187c50fc7730e2e) (w 0x2d1c27984eb0936 0x28bc28e89ff135e 0x212442588430d2e 0x14744ff8afc9447)) (q (w 0x2fea57ec8550fce 0x1f6c596c51d13fe 0x13ac27989a30fbe 0x26bc5a28afd145e) (w 0x75468586309347 0x268c41e87e50596 0x2154596883e8c63 0x268e5ff825e8fcb)))) (q (q (q (w 0xba446681dd05a2 0x13ac5348c650c3e 0x28bc5a289af09e6 0xa1c08887e512ce) (w 0x214c42e88668fcb 0x288c26186310fca 0x444194802512d2 0x44451184c31162)) (q (w 0x19c30389690652 0xabc2cc4631804a 0x1c1c1648223072a 0x335428f89790e36) (w 0x21041eb8499093a 0x21342d989ff0986 0x25a4318886910ae 0x9419481110c0e))) (q (q (w 0x1c644bc460780ce 0x187c24f8bdd0c63 0x1f0c28e8b4707ae 0x1f1425c84c30f8e) (w 0x1f3c4d786971532 0x44430387d10f9a 0x181e03380250652 0x1fec25c8a990fe5)) (q (w 0x1f9627888388fa3 0x127c2308bb115b1 0x1fc41eb849919aa 0xde43f287f30986) (w 0x1f443fa851d19ba 0x1fe43dd87fb0b66 0xca408886070ffa 0x14b2303c067004a)))))))) (q (q (q (q (q (q (q (w 0x1f461ca839705a2 0x632303c6071035 0x2cb441247e58122 0x209c25c84c31052) (w 0x20ac41788311532 0x181c3f788330f82 0x19e012811100ce 0x2b22303ca9910cd)) (q (w 0x3484033482b8c1a 0x20ce29d839680cf 0x3a42bc3d71249 0x8cc09a885d80aa) (w 0xd741a685a50a12 0xd1a284c1070d26 0x64404182371a9e 0x15409a817d0332))) (q (q (w 0xc24183800f06ba 0x131c08383e30a12 0x1a4c04b450988e2 0x142406480d5186e) (w 0x11c4263810706ba 0x193c3608594812f 0x9404b80668a13 0x16943398134812f)) (q (w 0x16961ae834d0466 0xad413946c180c2 0xd1a433c33f071e 0x174443348699246) (w 0xd740cc819110d2 0x4d2433c06700c2 0x1841ae88670c96 0x219e183830900ce)))) (q (q (q (w 0x1b0604b80670d82 0x11f42a180b5179d 0x21d43eb8b9109ce 0x206453484590936) (w 0xca4088881f0fda 0x18425e835d004a 0x1b063608067012e 0x3a45338b1d1031)) (q (w 0x1b0604b86c1097a 0x26f2491c191130d 0x1744138887903de 0x1841ae86730466) (w 0xd0c04f894892d3 0x4d40c8819910d2 0x1841ae85a512d2 0x21522d2c86700ce))) (q (q (w 0x28cc2d248679532 0x25c25e88670a3a 0x12e440b40978d82 0x16c0cc81348b4b) (w 0x25261eb83f48d83 0xe9440a88191552 0x3c4828661091e 0x25a61ae803b00aa)) (q (w 0x20641b783d718d1 0x6444c3c869102a 0x3643608969026a 0x5044c3496986ba) (w 0x1b044b4830911aa 0x169426380d90a22 0x9404b806706ba 0x205a2d2c025103e))))) (q (q (q (q (w 0x25c2d289698986 0x20545f888188b4b 0x29a44dec81f130f 0x3a408389691447) (w 0x9604b80250b4a 0x10bc275861f0de9 0x259c5178c6512f2 0x207c3f68821135e)) (q (w 0xca40888097937a 0x9601286e08b4b 0x20a37ac61f168d 0x35436081350322) (w 0x26f6007896980aa 0x165a012c0251025 0x194432a86cb1a96 0xd7444b4a338932))) (q (q (w 0x960128067112f 0x8b2033c881064d 0x314a564c6e70e5a 0xb1c2964afd92ea) (w 0x2cb61cb8395011e 0xe3a012c0251035 0xd740f7826b05b2 0xb8c0414b3b8466)) (q (w 0xb660f7826b05b2 0x165a012c0251045 0x29424e42e3835a 0x30e40324b7588c2) (w 0x64463e813706a2 0x12ac337808100fa 0x1a4c1f189c51426 0x172c40e4b93820e)))) (q (q (q (w 0x1b9434f8af49733 0x17ec3c7878b0f1a 0x164c481861f0762 0x2bd62a98a9912da) (w 0x440e38211050e 0x278c3df42118ad6 0xe40368a4f15ea 0x445cc856b0422)) (q (w 0xff41ea817d0b52 0x2a12108c6931426 0xff649f800f047a 0x6440cc80830422) (w 0x41c1ab813702fa 0x162c5c9869308aa 0x96c3df4211804a 0x2e665cf87be95eb))) (q (q (w 0x86c2d485cb15ea 0x12ac3378c7d06a2 0x84401d8405138a 0x162c5c98693020e) (w 0x1cc6a84211804a 0xe941de8cdb08f6 0x2072039c5850b06 0x101657a87bf0b5e)) (q (w 0x9140db80731732 0xd4401d80570436 0x6444b08c7d026e 0x115c235808100fa) (w 0x2eac50984ab0cde 0x41c34983d5138a 0x542509c58b1726 0x139c256846b028e)))))) (q (q (q (q (q (w 0x110c2a285470a2e 0x1a4c01b802f0826 0x664041869307fa 0x41c09b817d0322) (w 0x162c5c9869308aa 0x1f5c308864482a3 0x2a643df882114d6 0x31f40db835087fb)) (q (w 0x2714255866f001e 0x279a57ac1070d26 0x7dc322881d0c3a 0x97c3eb86110586) (w 0x1efc41085b314d6 0xd441b781c71532 0x100449f800f036e 0x54401d805715ea))) (q (q (w 0x2e4c3498455020e 0xa7a0a8c0250b16 0x1f5c03682db0c22 0x5f43da87bf13c6) (w 0xf4c572841293cf 0x12b428b8533083a 0xd44617866b0ac2 0x279c007893f047a)) (q (w 0x5f40c881990106 0x11540838471026e 0x942c58b930d26 0x134c0a7419982a2) (w 0x19ac20189610a66 0x3c11e8351185e 0x1154083884f127e 0x15c09781510d26)))) (q (q (q (w 0x942c58b930332 0xa0c2f183fc87a7 0x1c453742f185e2 0x714178827d155e) (w 0x12ac335800f0802 0xcec19e8179095a 0xbc6040869306de 0xae43e781dd10c5)) (q (w 0x25840398405149e 0x271c255845708d6 0x2e4c0838693138a 0x16ac2cb40738b16) (w 0xffc2c2881d0aa6 0x91464781c300e6 0x17402b83510436 0x2a6404080251726))) (q (q (w 0x162c34981070076 0x1a4c22a810705e2 0xf4c02e812f02a2 0x2e4c0cc8057127e) (w 0x84450980250b16 0xd5c3f6405d804a 0x2b6202ec81900ba 0x1ce1bc82d10c62)) (q (w 0x1c743a98bb31601 0x1b1c34e8ac70ec6 0x9740ee81db0b22 0x16cc1eb851d04be) (w 0x2332097c4e909de 0x4bc5ff8acb0dea 0x20e403984ef09d2 0x11640de837906ee))))) (q (q (q (q (w 0x1ce492851d163a 0x1fb419481110f7e 0x108a02ec05d06ae 0x174409412f93a6) (w 0x54627380f880bb 0x20720ccca990ff5 0x11f40ee84e715e6 0x194c34a8651062a)) (q (w 0x199c5df86bc8423 0x145c256861108ae 0x29ac3eb82110d96 0xae668887d6848b) (w 0x7743208ba31039 0xa74161814904b2 0x6fc15c8611052e 0xdbc1a8821b036e))) (q (q (w 0x1cc40c8693048a 0x2a6441087bf0b66 0x91618380b50652 0x354064800f0fda) (w 0x4841ab80250222 0x29e202ec81300ba 0x7544f1825702fa 0xbe464241218596)) (q (w 0x229c12f831905ee 0x151212bc2cb03aa 0x62c1cd82f18126 0x31944d7861f119a) (w 0x28bc27984eb18aa 0x216a19dc6970a3a 0xcf628887d70f12 0xffc299816d026d)))) (q (q (q (w 0x12b4245848d09a6 0x1a4c463846507c6 0x44412b833c826f 0x5b63df85b3102e) (w 0x4da12bc05d004a 0xcec40c43d38b16 0x41c1e943fd9042 0x95c012881707fa)) (q (w 0x41c09b425780ba 0xd5c12b87ec826f 0xf4e06c881684af 0x306a02ec05d04ae) (w 0x172c64a4257885a 0x14443c486bc8803 0x17602e88128807 0x4ec09c809902d5))) (q (q (w 0x24fa04cc693020e 0x26409d805780ae 0x2062202c1071726 0x44420287bf00e6) (w 0x205c2c580250652 0x34843f6440580ba 0xffc2c24405880a 0x154c09e88d30fee)) (q (w 0x16cc1c785970322 0xaf410d81c3036e 0x9141a5834d0f76 0x354064800f127e) (w 0xf5408386930222 0x2e84690858b07c6 0xf4c01281070d26 0x206403987ec8387))))))) (q (q (q (q (q (q (w 0xca40888d210f7e 0x101402e81c3102e 0xf042e5840a80bb 0x34840b687ec80e7) (w 0x5b602e8471004a 0x940b6813707f9 0x17406c805d0b16 0x4ec02b83e280bb)) (q (w 0x1a4c0838ba10132 0x206c02e881280af 0x4de609857680bb 0x48445380e91715) (w 0x1b45d4800e82db 0xf7c53d82ef18fa 0x64431641c3921a 0x1a9425689610a66))) (q (q (w 0x1e5a122c6670d46 0x9140e182bd9016 0x174090881f0fae 0x1a4c0128455020e) (w 0x202442241218fda 0x271440f83df0f2e 0x484334866f0fda 0x24ec40b802500ba)) (q (w 0x2f242f04121804a 0x4843da881708ca 0x26e44ee4121804a 0x257c38d89788387) (w 0x2f4c53488190e0e 0x205c19489af168a 0xbcc330816c848b 0x229c2458a691032)))) (q (q (q (w 0x444122833d0a22 0x5b609087ed004a 0x27fc5e987450935 0x28bc2798a691032) (w 0x5b441089af0f6a 0xca408881210fda 0x272a090c7bf1a42 0xaf20b6c45914fa)) (q (w 0x145c2568a7b0cce 0x205c15c82110d96 0x207c5d4836f0fda 0x9406a80c9001e) (w 0x1a4c09080b500ba 0x17609080d9020e 0x4443f680d90489 0x212202ec05d0242))) (q (q (w 0x1ed41e942118c0e 0x48406b812100ba 0x2ffc12e405d8f7e 0x17602e88128243) (w 0x100a122c1610935 0x206a15cc0d90c22 0x41c5d0405d80ba 0xbbe68b8a32857b)) (q (w 0x14743eb88751445 0xcf63f6881f1032 0xf8c15e83290222 0xd2e012805d06ba) (w 0x30244a88055079d 0xae40ff85cd1242 0x1741ae80250696 0xe3e1eb82ee8697))))) (q (q (q (q (w 0x20ec28e83d38b62 0xaf41a5885110c2 0x1741ae802507c6 0x147458787d68697) (w 0x3fc064813a87fb 0x3540b48afc87ff 0xffc2e78879001e 0x192a201c35d00c2)) (q (w 0xd740838057120a 0xd2c201881c880b 0xe3a1a5c05d004a 0x147440f88151552) (w 0xf8c15e835d1032 0xaf602e835d004a 0xe3e482864b0275 0x147440b8b1d01d2))) (q (q (w 0xd7403083ff1032 0x27c2e882168807 0x122c1e1866f14ae 0x247415c8847027e) (w 0x101420180d90a22 0x15ac1ae802507fe 0x17415e80610696 0xaf6493800e842f)) (q (w 0x17345138879001d 0x141428984230c06 0x20521a5c85101f2 0x1a4c40c881710ae) (w 0x14740a8816c8807 0x21244308853107a 0x85c349865d0806 0x115606c8a088807)))) (q (q (q (w 0x9410b86610806 0x21d448b87d68807 0x205c40e8b1d0b9e 0x197c02e83290222) (w 0x21e469a446b8a3a 0x2184207c5cf081e 0x197c235834a89a7 0x198422a86930cba)) (q (w 0x1741ae806107fe 0x103c3fb434b804a 0x1841ff84d30696 0x1741ae80250806) (w 0xd2e10b869307ca 0x2052201c6931031 0x100c28e82ef07ae 0x207c02e835d0b56))) (q (q (w 0x4ec05a89d485df 0x2c745c880e909ce 0x100c28e881707fa 0xd7401283290222) (w 0x207c02e82ef00c2 0x9422a834b0fda 0xaf210bc2170cc2 0x1842e8897512de)) (q (w 0x15c0648404857b 0x1f2445d405786ba 0xbbe51b8905069a 0xce4328849b01d2) (w 0x1a441ae88190a3a 0x17410b81290476 0x194419c4217804a 0x15a19cc51d0936)))))) (q (q (q (q (q (w 0xe3a02bc0250d26 0x204a1a5c35d07fe 0x15c02e4217842e 0xe3e433884280af) (w 0x20d21fec6730275 0x291a201c83f1532 0xd2c07484058676 0x8441e9840300c2)) (q (w 0xd2e1c7851d06ba 0x1b0402a893f02d5 0x3641ae813b0272 0xaf615e8a22881f) (w 0x3fc07483e506ba 0x941a5840f0206 0xd2e10b805700ba 0x2cec13985d10679))) (q (q (w 0x8cc47e8191013e 0xca408883fd027a 0x15c02e835d004a 0x3a42028210813f) (w 0x85c02b838f013e 0x27c0308096813f 0xca4088838f0a3a 0x25e10b805700ba)) (q (w 0x4ec0b480e90579 0x3641f2835d07fe 0x14745178854813f 0x139c04f80610b4a) (w 0x198404b80d90916 0x15c02e80250696 0xd741774057842e 0xce204bc23b0d22)))) (q (q (q (w 0xd741c7809701d2 0x3a419c8818812f 0x25c348835d081e 0x17401280570252) (w 0x225c40d8813042e 0x20a012c82300ba 0xbe45d640578542 0x176188831905ee)) (q (w 0xbdc17c802104ad 0xc4418c85770aea 0x25e2dc81dd1826 0x27e00f81ad0e19) (w 0x4a662e80370919 0x3c2368c670165 0x1c1c1688b148423 0x3ec38b871b16c6))) (q (q (w 0xbf44ac86210a42 0x8944508cfb10ee 0x1efc2da87ff042f 0xa860128111180e) (w 0x204a15ec9470649 0x22c410b42a18542 0xbbe40187c306ea 0xce62d98375042d)) (q (w 0xbbc25e88070f8e 0x12f441442ef8222 0x9415082ef104a 0x6f440242a1903e) (w 0x256432888a10936 0x6f628e893718d2 0xccc49285910d99 0x6f219ecb570ca6))))) (q (q (q (q (w 0xd2e0128c070222 0x1ef43e283750679 0xa841a5833d8a3a 0x1b0c2ca434b804a) (w 0xd2c409438f8cb6 0xff611087608697 0x1a7c27786cd0666 0x2d5c42f86530d3a)) (q (w 0x20bc424880d06ea 0x131c1f3834b0f9a 0x9415084930a3a 0x2d3416887028543) (w 0x14ec36487730732 0x11dc327855509de 0x148428d83ab0aee 0x8421ffcba50697))) (q (q (w 0x10ec64842118d1e 0x1a94211851302a6 0x8442508671089a 0x29fa202c68f0aba) (w 0x1aac20f85df079e 0x3c33880b309c6 0x157420282110942 0x4c409684bd0d1e)) (q (w 0x8340fc88190256 0x26aa095c12d064a 0xccc19a81830316 0x1f6a108c9590a86) (w 0x2d5a202c7e30756 0xd2c207c5770c9e 0x27ec3f187db080a 0xcd4052847c880b)))) (w 0x11363738b6308ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(18,9371954901326381654134),(20,70125077104573321095487640),(41,70124818809616195195641989),(43,10604380207),(44,974901),(46,378340305407344664),(51,828761848581095570),(55,76473819315526981704220825),(57,8449581680390435315910),(61,222654191878160),(75,454909746685059113),(76,65289927187904619238072468),(77,571997516532545009258778001554),(78,8781713156152967176329),(79,3099228665111248019474),(80,62870636635070970534658181),(86,990909029164441747),(88,14631002263),(124,139105000005852),(130,534855083523274103454310801556),(144,31435650401695414199042065),(145,716157013416116364),(148,68916741670855888258506900),(149,345765270895278230290499042872951840120918),(151,1053968222054465737),(155,3837377668280903606308),(161,151102985151467319398692978347111935713312),(168,139105000005725),(180,7969822189595405746312),(181,74355727132375418508853392),(182,35666890770370808653717577),(184,3541982045879048273929),(186,9076626847213796245663),(198,2361390425161636970512),(202,106114550341785),(204,9297969730908039323700),(208,12953329760),(222,288589689662018128499502637574844699713560),(224,9224480046622017118371),(225,294102908464381535530153899588188623488715497658318871),(264,172883050476401059037809521463511274921988),(267,21103604058729286973118767725164175384),(268,46732801245209),(277,255041944517008945423063318532),(280,5963285945831363328468749115473928),(288,9335092958719265833160),(290,4353854987594686259231),(293,4353724369459785146409),(297,8117522247922920652841),(299,32946327961800136819097604),(320,131403183644834),(328,42207390681423696278210697451562344513),(330,6494037635399687618700),(332,117110136389781),(336,345765104640349376485311361595659359535201),(348,1139529467276140697),(350,1031423832416747666),(351,1076460377775333538),(363,14905257468874591666192),(364,55616971036922052972101768),(365,11879686302),(366,1040457421293019305),(369,35667149065323534627414051),(372,4021867644610805334060),(373,70125113998062017867710609),(375,313095836568463594193259596712884562362433),(376,436900844190040081),(383,4501537039771236974642),(408,34088551759894),(412,314467903397397362131052339224),(413,38388006990264291073646657),(414,35228233702834376184524107828792139816),(419,855785096552431766),(421,1416257950665893961205230735445101021290111012),(423,74356059173768196061970585),(447,2361466997901248151568),(452,9408708773487305965718),(455,2576158204948905274243567503949862),(462,9076667379610442580118),(467,139104999546973),(468,32040260867454665727688722),(470,414377900465790981),(479,8560329707623531749549),(486,42041460281034626060674239760992108677),(489,455617247499271786557034127433),(509,9076843046385531412643),(510,274854729019115365489080344615),(511,135456540590872769272621404543826686214637392623026217),(512,8707894644217054699668),(513,9298113886230302957640),(514,20828628640620591976319930130908872309360822657060),(519,314468205776462248824980037668),(525,222658218901580),(540,4706086072897311371056559204647076),(548,436899746289295377),(550,973056537584571277250801188868),(551,283744370790965268),(554,1139529467276443801),(561,14647120165776485146642),(567,12148048019),(571,3837377681477190885412),(577,8560320693827207323812),(580,990910679573217413),(593,70126220762173494709846185),(595,37887379407770423859198230295972487316),(597,999917878962077846),(600,8302007728899599098009),(618,9076793500193768792262),(622,9076816020391130185906),(636,307041169819187842249420062740),(644,38387933203288546393972774),(650,9298167940976811344069),(652,531478088451285062),(658,314474553264213541229131448366),(662,3541982045879048273936),(720,1071984270166769830),(723,2576168112700755123392741259296844),(726,486445391383437348),(733,8523427187535832834217),(750,1139536614974365860),(752,16912474204),(754,2576168112700459921436119235354674),(758,481942341511651369),(768,15906586797),(775,16980590797),(778,139105067180261),(780,8449626716386507464867),(804,4095668132804037279793),(805,89070710726802),(825,10872889493),(848,532378599941069271115811201170),(859,4612172464368527310884),(864,6789163011584847675537),(870,69826371108926),(871,46733808001044),(872,8523427176536756486188),(873,314473646569893875051563532364),(879,12953034837),(881,30224768984008544149979140),(882,213862125879372),(883,216056316706820),(884,218255339962372),(885,13904085938255664949362692),(886,220454363217924),(887,220459195646028),(888,217706389553168),(889,224852409729028),(893,3252489),(895,3219725),(896,213858098855952),(897,215507366297616),(898,14499546213186808733714),(899,220455168622608),(900,14757800630218742456338),(901,224853215133712),(902,3099206139966084235268),(903,3219733),(904,3252501),(906,3350805),(908,3252503),(910,3350807),(911,9076838540037124382759),(912,2498849),(914,3219749),(915,3285285),(917,3350821),(919,3252519),(921,3350823),(922,3219755),(924,3350827),(925,309514328670831210080892157968),(927,8302034753246343725209),(929,3350833),(930,1416257949004196675005072118100670175428927504),(934,3350847),(935,423386199433338905),(937,3252549),(940,3252551),(941,3285319),(943,74356870862036485904154771),(944,4095654622005155168302),(945,217710416576588),(946,3911142140323983687756),(947,3219821),(948,224307486343244),(949,1747441190741540880),(953,216061149134924),(954,20771398479256599329133785817098108932),(955,531458844581601302),(957,990909029164671124),(963,1416263397510015110796392331549878651709440004),(964,1130524467246309524),(966,218256615301124),(969,71032730632416633300484259),(974,8191327264458147430550),(975,7121298991500185829529),(976,1040432681274597526),(978,5152341173534742342002605238239382),(985,653663775507530689626870317060),(986,138546988720213),(1000,29016618026729150850777112),(1002,31435797989179145870286889),(1004,9224480048271284650147),(1008,8412616109902516625461),(1010,2988660795608081350680),(1028,76473782503119572308656301),(1032,1139537714687418569),(1045,1031419433430794380),(1049,436901396898914366),(1068,2150175606767775927883703850967072),(1069,139104999932077),(1070,761197407736316041),(1071,314467601165969492168164311102),(1076,57430765657765662059315344),(1078,99517749076121),(1079,8449599696438547857609),(1080,423386197889835030),(1081,436896996973273119),(1083,4058752127206357917737),(1085,1026937276695543890),(1086,8523224525002375504008),(1087,815244452360896658),(1088,99517145063570),(1089,130307497607372),(1090,828761849185280169),(1091,1807988108998335512592),(1092,1807988108998335537182),(1093,15905824890),(1094,3911115109376611991556),(1095,4381456084685895986383111464607794),(1096,3691421716),(1097,572022031244574771),(1098,8707894651364685750405),(1100,53330676531225),(1101,8707917141872414662796),(1102,55528894382121),(1103,1044961020786016300),(1104,463904850171019305),(1105,12953436321),(1106,126456052408487),(1107,29140413947945),(1108,3763523139640452431888),(1109,130306959974522),(1110,4058752127205888016406),(1111,117110136520868),(1112,126457260343401),(1113,990910679572750483),(1114,1053962173867958469),(1115,35667370430758769427669033),(1116,139105000063189),(1118,572010485164728352),(1119,99517815996548),(1120,12148170884),(1121,9076870067985375895718),(1122,117110337872019),(1124,571992890495311913),(1125,16980484314),(1126,3911115109377417396240),(1127,8449514108801221181593),(1128,833265447134036008),(1130,7859114700806403817619),(1131,959355791340642436),(1132,833258850064269364),(1133,9335115471767519658132),(1134,64382716314359581811826824),(1135,69218419556783805007446152),(1136,97318120980524),(1137,7121258459103539544200),(1138,106115020038291),(1139,101167217713299),(1140,7859128224799693914259),(1141,47834460618772),(1142,69219378967641615043338372),(1143,990912329042010260),(1144,125906430894243),(1145,101167217844387),(1146,106114751733918),(1147,8560158545546373832840),(1148,869295345141883030),(1149,35560337776165928853369165869165649953),(1151,1031417234474549380),(1152,30240126828564),(1153,56631627382820),(1154,9076626847213192241302),(1155,8560320698775009566884),(1156,8560158544446727987336),(1157,69827377799213),(1158,8523368657784919367830),(1159,14647097629633050484754),(1160,125352849416237),(1161,8560118012050081652872),(1162,1139536614974202025),(1164,99517413482644),(1165,1062977070912282820),(1166,1139529467276329113),(1167,68010010358599278637949081),(1168,1031425481348817032),(1169,11678261401),(1170,4686004472810408943686),(1171,8560118009301034098824),(1172,106115154485412),(1173,16980598988),(1174,100617462104233),(1175,12349513875),(1176,1022438076189417620),(1177,90066744655911273919430668),(1178,68726255484973),(1179,572024229395619902),(1180,8523224525001905651848),(1181,1139529467410686105),(1182,563003285440069652),(1183,12282388612),(1184,29139474128901),(1185,69827377856604),(1186,869299194036560032),(1187,125906229436562),(1188,3837386685926861209608),(1189,3726571092053426774024),(1190,1062977070777532579),(1191,106115020243113),(1193,1044961020786090153),(1194,8707908163813708046537),(1195,8389361715),(1196,69825297104947),(1197,46733808017428),(1198,468414498119122961),(1199,531476438915391510),(1200,139653010940059),(1201,499958389490360388),(1202,35738288791561),(1203,8523849836),(1204,6789185538379278893189),(1205,153384153923588),(1206,59380540940324),(1208,8449581680390569140357),(1209,129208187396292),(1211,824254399589310608),(1213,1108014716520554694),(1214,8560320698775009304709),(1215,1040457422299799716),(1216,1139531116543770772),(1217,125905692565650),(1218,97318457319582),(1219,7896107248351261212694),(1220,218256615219220),(1221,4648863263041232551952),(1222,3800358072196287201288),(1223,3800484172986323378212),(1224,8389492835),(1225,563009334029361188),(1226,74356870835014338048475289),(1227,8117540287063797285010),(1228,9076838540034976899143),(1229,554002134774620196),(1230,8560320698774203957381),(1231,9076798001593969721415),(1232,436884899660742676),(1233,31435650401695414199025681),(1234,1062962223813861540),(1235,6161744002556537618502),(1236,3837138964855463813125),(1238,455615133428830169469295992983),(1239,69825498456095),(1240,382851052867067929),(1241,8707903660214080315556),(1242,16980598910),(1243,9261328500421825994916),(1245,328785314934104084),(1246,55617007930408000696795282),(1247,454914145604149268),(1248,454911396825079828),(1249,3837377677627759034388),(1250,7969961829224420925593),(1252,486445941273698372),(1253,50583374045252),(1254,968375087236694163),(1255,129757876101284),(1256,1031423832416952468),(1257,125909249663177),(1259,74357461157846844609806505),(1260,1139523417479159972),(1261,122610177499282),(1263,117110337872050),(1264,959367887847833753),(1265,35737148137504),(1266,8117526774614707314738),(1268,4353895527688249614374),(1269,423386197889835033),(1270,121509256011858),(1271,50583239565332),(1272,1581152),(1273,454893802491289620),(1274,16624427273292065200537604),(1275,3691421732),(1276,67626139820052),(1277,125357748199465),(1278,3800475185030400983044),(1280,382835107532316680),(1281,9076870067984168173734),(1282,3837359656632313847816),(1283,990910129817329812),(1285,531454996156563478),(1286,74357461171357093333377177),(1287,15905824860),(1288,869294245227561108),(1290,68727664762965),(1291,108308070047826),(1292,70125113957525223174881433),(1293,4353710854812276760623),(1294,213857293451268),(1295,262470491963590270157846675479),(1296,572025880072405054),(1298,70125113957525223174881425),(1300,4990007617582793217391287194861591),(1301,140203236565190),(1302,9076798002144061571095),(1303,8523849820),(1304,2109623164542644871220977918410760),(1306,68725651185700),(1308,531472590490353686),(1309,67626139820100),(1310,68725651447876),(1311,125352714928173),(1312,129208187396260),(1313,129207985578148),(1314,62870636635070971071570060),(1316,30240126902313),(1317,12214247460),(1318,12214247475),(1319,1026915284315185189),(1320,106115691372688),(1321,74355948497810652570968233),(1322,17114718310),(1323,74355948493304303560368272),(1324,14832099453),(1325,15906676954),(1326,9076798002144061104275),(1327,572010484829167638),(1328,334877398370301189759007086386948976476322),(1329,55529028624425),(1330,531458844581601318),(1331,117656267792479),(1333,35738289020969),(1334,463904850171043881),(1336,8560081976655522889765),(1337,83568588398613),(1338,292185285143130409415026720791),(1339,4648867771588662247440),(1341,8523395679932774949014),(1342,292183169190877664491053064261),(1344,10256772556582583205911),(1345,414377898519330841),(1346,74355690216362675144237088),(1347,9224480046622352752787),(1348,1581182),(1349,8191327264457341984921),(1350,3984965149814021595204),(1351,7932955736791659724959),(1352,486445941139071012),(1353,8449410519962276364451),(1354,46732801359897),(1355,563017030879158357),(1356,69827377766485),(1357,3726688208735562776580),(1358,1058471818326024355),(1359,1115653860228999157785186401443844),(1360,3837386668332527419400),(1361,7121303500597371281545),(1362,3837170490052855488520),(1363,8781695141208057897161),(1365,4353927054535982620710),(1366,609138438938069845619039060134),(1367,74357571982444069276713110),(1368,4095654622002202001424),(1369,50583239294995),(1370,139104127631578),(1371,3837107435809445978117),(1372,436862909092601864),(1373,436871705521192977),(1374,38387305919409498479771664),(1375,3837377677628094578708),(1376,35737148063761),(1377,463926291654434857),(1378,3763460089245669244944),(1379,1837526928593756245),(1380,16322195845417702990692356),(1382,101167352160420),(1383,8560320698774204096645),(1384,127008962355369),(1385,83014805782536),(1386,586837986629301299864293244969),(1387,3911115112128210075664),(1388,1783495275789672464),(1389,688333048816540436867087261714),(1390,9076843046387409870919),(1391,139103993372892),(1392,1062976521022054601),(1393,257510570782376071020819980296),(1395,828761848849531013),(1396,572024230804463647),(1397,2028451431934207563698445750501380),(1398,25993897523213369436422148),(1399,688333048816540419273290604562),(1400,1765480877145907216),(1403,2072640),(1404,53330676416537),(1405,162180246945796),(1407,490942942623146004),(1409,184665178586120197),(1410,7084364968207005712532),(1411,436884901003075609),(1412,106115154485396),(1413,4353900032386247475235),(1414,3837251552646923583513),(1416,12349513892),(1417,12148031637),(1418,468400752277372933),(1419,743151116342337574),(1420,2072702),(1421,35667149065317487313469462),(1422,51682885672982),(1423,3837125451857222836232),(1424,1062975421308764229),(1425,468400752277348360),(1426,35738288906265),(1427,3837377657284981891077),(1428,14610114065644726239257),(1429,982955825293259964260374749202),(1430,3542067630215893598232),(1431,1062976521022021796),(1432,99517816127620),(1433,31433584114150981452881941),(1434,35736879570961),(1435,50583642480708),(1436,220690126978818056),(1438,1071984270166646947),(1439,2089056),(1440,486447590608248900),(1441,12349513897),(1442,69823350825001),(1443,572024230268117079),(1444,4095654622005155168305),(1445,48518931464351934650942240337627774980),(1446,499956736397221924),(1447,53332488216599),(1448,46733807747091),(1449,127008962420909),(1450,68727664812117),(1451,572024229194113079),(1452,572025878461554743),(1453,3837386668332997222408),(1454,1022435876964696212),(1455,70126147119328882098208916),(1456,391847256132993049),(1457,216057726263300),(1458,70730720768154582065520804),(1459,69823436044575708728975513),(1460,9076622342513851834518),(1461,68916889258320926755881160),(1462,179777265418316),(1463,571992890495377430),(1464,454892702778163205),(1465,3173164278886158188548),(1466,531472589483319315),(1467,53330676473887),(1468,7859258841836089974932),(1469,1031430429688012948),(1470,990910679572963476),(1471,117108861214852),(1472,436884902143983641),(1473,572010485164728400),(1474,178672921362436),(1475,35667370430758769427931209),(1476,584377824689863854081204355237),(1478,7969952822025367265413),(1479,572022031244836955),(1480,139104798605485),(1482,999917878962077719),(1483,4686026979260921790480),(1485,14647169698224553762867),(1486,531476438915391558),(1489,9335115478367811109028),(1491,139105000038620),(1495,455616642962529967501560479829),(1498,125905155538988),(1499,14295515285),(1500,117112149655684),(1501,990909030103941189),(1502,38387305887873854989656080),(1504,486445941139087396),(1505,16019964363487499526471684),(1506,37783433323428039075594265),(1507,218256615178265),(1508,972894631594459229),(1510,563009334029361220),(1513,53330676359185),(1515,32040113293503725050454064),(1516,477900472245684997228256264279),(1517,14610384314612012785740),(1518,1783494180103602273),(1519,8389402715),(1520,990910679573102745),(1521,571992890495377446),(1522,32039854998550446904426512),(1523,309517049787042101860742971408),(1524,1769961385082691605),(1525,391843406298685448),(1526,563003286044188704),(1527,16624242828372074685399044),(1529,436866207963070472),(1530,1071984267951915110),(1531,29140413898787),(1532,8389484589),(1533,4353895523839958990921),(1534,35667149065321336745279526),(1535,53332622319625),(1536,125906430894249),(1538,117110337872041),(1539,100064081485887),(1541,1108014716520554662),(1542,129208120172745),(1543,14647169687227289714692),(1544,468429891147571236),(1546,4353900032388126613551),(1547,14610258206123582955552),(1548,436893148548169759),(1550,8389492787),(1551,68726255165485),(1552,968391031162069145),(1553,486444290798067732),(1555,8389484645),(1556,454892702174224403),(1557,563009333223923732),(1560,38387453524891685003911241),(1561,125905424130194),(1562,1026919682362613907),(1565,7969822190145161576581),(1567,3837341646082565283910),(1568,990909029500354713),(1569,3578997148809330630676),(1570,1112518865903722660),(1571,70125113957525223174865049),(1572,118479416344720865891827728),(1573,959366237305086084),(1574,66498890031626628634001540),(1575,1031445275377049801),(1576,70126146975193350909526149),(1578,572024229798092847),(1579,74357461130824696754151574),(1582,68916741670855888258367620),(1583,128657693253836),(1584,15705284821),(1585,7859263336088862007444),(1586,572025880072536158),(1588,572010484829044798),(1589,3837359656632179630088),(1590,1783494180103561313),(1591,436900845800652817),(1592,999917328065290387),(1593,1058471270181019780),(1594,564567156693471053444235296900),(1595,9076870068535265927331),(1596,9076798002144061472947),(1597,64986884076261718724296848),(1599,3837377684774920298501),(1600,9371846778646071795783),(1601,8449581680390569533588),(1603,900812295256481924),(1604,4381530368342877960579801465110664),(1605,6789217068525546537093),(1606,6789217068525546578053),(1608,139103724937412),(1609,8389353557),(1611,71335183677956398759051412),(1612,1062977070777917636),(1613,463901001746030614),(1614,4685936917165052977193),(1615,99517413499026),(1616,1787958191875989522),(1617,38388006913699795450445840),(1618,68726725288013),(1619,68726255525965),(1621,25993897577256564964868112),(1622,990909030104334517),(1623,170159296342097310288254824220715179458564),(1624,828761847171793028),(1626,121504558719084),(1627,572025878931537965),(1628,1053968221517553861),(1629,743154968391180329),(1630,201763470950416),(1631,436871705521209361),(1632,572024230804963375),(1633,1031423832416870548),(1634,1004407728787923062),(1635,8449599694786998206597),(1637,50583239335955),(1638,619044377104023640624369950889),(1639,220693975605084177),(1640,584376917626496703240326119556),(1642,3837359656632314044433),(1643,8389582956),(1644,972894631594893445),(1645,130307497607341),(1646,572025878663061566),(1647,14499523677043374071812),(1648,54429986775078),(1649,101167217803417),(1650,1026919682362122292),(1651,68726725288021),(1652,531454995149824019),(1653,32039854976030249945767966),(1654,15905841277),(1655,262470491963639807555798409246),(1656,4353679326865300561939),(1657,3837377660033761067016),(1658,117110941868213),(1659,292185285143130405016711774231),(1660,563006585048506404),(1661,463904850170945558),(1662,563005485268770889),(1663,15089873537195483340830),(1664,100617461899412),(1665,117110136520741),(1668,218256615178244),(1670,21762361988639290457923588),(1671,3837386664484639416328),(1673,74355727132375418844422291),(1674,824258248618221716),(1676,819750801170038951),(1677,3726467505962992566307),(1678,1031441426817654949),(1680,12282405017),(1681,117110270763161),(1684,1842001386934575125),(1685,3726625153942532038681),(1686,1135035763789889620),(1687,53332622811168),(1688,8449599696438547783828),(1689,1067479014090506284),(1691,70730610047153344779796628),(1694,3579051192005664382998),(1698,866596112242180292797012377630),(1702,155996465025001866579073433604),(1705,283744370790965256),(1708,74357424408491479600349384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af2235c4771039 0x54c14980711256 0xa4e0e3846b09ce 0x52c01c84d90a29) (w 0x11da01cc06d02a6 0x14f429c839904a2 0x11ae1d583f107ea 0x2d8c250c3b30aed)) (q (w 0x134e07d83350cae 0x2d5c366869d1561 0x11ac149886289b3 0xc940e38405102a) (w 0x13642c588a913f6 0x26bc1ca82cb1532 0x2d142c583970316 0x93c5b183328527))) (q (q (w 0x136429e83f70086 0x22a414988350e06 0xe5c1ca89af0316 0x4b425e89fb168a) (w 0x134a149c58b0262 0x81c38c800f0146 0x1bc448c8703038e 0x60c47d8b45064a)) (q (w 0xf9c2dc8bd3072e 0xa4c263884310a2 0x1ffc2c5812d0222 0xa8401283670256) (w 0xe5416586d08257 0xc6c40b856b1532 0xd2c11084d88527 0x205440e833303b2)))) (q (q (q (w 0x62c0c189fb0ffe 0xf32202c2cb0732 0x1f5c460803900da 0x4c409684bd080a) (w 0x206418d82f30266 0x9414988170b16 0xa8401283670256 0x1dca01cc025180e)) (q (w 0x1a7c42f875709de 0x249449b83db0d3a 0x18742e285a08257 0x1264366821b07aa) (w 0x2d5c32986510666 0x162c09588050a3a 0x84423e412d87ce 0x84610383248267))) (q (q (w 0x131c15080250259 0x70a096c0390926 0x1d5c3ae818b0e3a 0x257c49283db158a) (w 0xde41bb880508b2 0x131c1f3812d06ea 0x44401c84930a3a 0xe6150858b004a)) (q (w 0x1b24156872f045d 0x15542ab8ce10ec6 0x15dc21784e90c9e 0x4b61d5857b08ee) (w 0x1b2201cc0390f7d 0x13a43278ce107fa 0x17b423b857709de 0xbc20e1c3ab03b2))))) (q (q (q (q (w 0xe44094293811e 0x274433488088073 0x33ec6708a748543 0xbc611285b3193a) (w 0x168c2ce81b7057d 0xe601c881a857f 0x113438c800101f5 0x11245a787030de2)) (q (w 0xf3610b881e8637 0x1f54430444d8222 0x85e10b87f9107a 0x1ffc26384930899) (w 0x214a226c8b1004a 0x6f409542ef85de 0x134c0de884889a7 0x11341f384bd05de))) (q (q (w 0x1b220dec0250222 0x167c307861d0d2a 0x299410d85bf0482 0x7dc53042ef8aba) (w 0x1a5436482910c3a 0x9042c184350c1e 0x15742df8c910c12 0x6f4263868f004a)) (q (w 0x1bb438980c48483 0x11ec0e681df08ba 0xa461d58477137e 0x26945ab81c70695) (w 0x2e9c32086951256 0x11aa1a5c7f70c22 0x1a545ab86c915ba 0x139c1a5885b0cca)))) (q (q (q (w 0x1fdc0e187d30522 0x162c08882410fc2 0x6f43ff84c70d1e 0xbbc3f04241804a) (w 0x131c34782410fe2 0x90601281bd0ffe 0x1ffc120824b0331 0x267c2354241804a)) (q (w 0xcc44ac80e90a2e 0xbbc201434b8666 0x9044fd85bd0fe2 0x131c34780250ffe) (w 0x14fc1cc4241837a 0x100e1fa83f1049e 0x2062120c241102d 0x12f41f3858b0256))) (q (q (w 0x8840c584d8886b 0x1a7c532887310b2 0x210c28e8b570d3a 0x12f421a88050fe6) (w 0x6f42c5824107ce 0x1f5a0dec813004a 0x23041068207080a 0xc8419382f31142)) (q (w 0x90640b80d70ffe 0xf9c08884d31031 0x6f440b8241097a 0x946038039004a) (w 0x1f942a040399026 0xe43df41bd8a86 0x4b6481812c8073 0xf4201cc0391035)))))) (q (q (q (q (q (w 0x260421142418062 0x3e421f85ff0482 0x4c403786bd02a6 0x1be28880d90986) (w 0x2b7c33386a51a6d 0x27ec4cd443581f2 0x293c3f185e916ae 0xdd4535885b0d7a)) (q (w 0x10fc34a8b56887f 0x2b5435e443f8a3a 0x2d5c34a864f10b6 0x10d421f8ce50fee) (w 0x1ffc28888190a3a 0xe425c84c301b2 0x216c109443f804a 0x19a4181877b006e))) (q (q (w 0x14444ef8327086a 0x84c21f87be8427 0x1be01c80d900de 0x13cc24d89af0e89) (w 0x62c0a14213945e 0x20620a1c22109b2 0x50c199443f8972 0x2564366869d0d3e)) (q (w 0x50e439893718d2 0x10fc28e837505e2 0x14745ac443f8ffe 0x1ef43e387cf089b) (w 0x94037843f08d7 0x206c40980390972 0x1be51d86c88073 0xff221fc18319fd)))) (q (q (q (w 0x1a7434f8333088a 0x32744ac86cd0a82 0x943ff43fd8d96 0x144e3318c788a0b) (w 0x17042ae82bf0bb9 0xbba28ac3df0d1e 0xdd43f8883d0d1e 0x1a3c17787ec8a7b)) (q (w 0xdd429e85bd079a 0x207a177c4930672 0x9417783cd8a2a 0xbbe08884930672) (w 0x70c14883a70fa5 0xdd408887e10fee 0x92c3f841c393f6 0x86c4cc451586ea))) (q (q (w 0xa441a586c90806 0x199433386950756 0x14543f081c30fee 0x124c19c82170d1e) (w 0xbbc4fd83750222 0x2ab20e1c8170a0a 0x256436485170c3a 0xcc419a821b0ca6)) (q (w 0x1c7c19942178d1e 0x145c33589590d9a 0x85c0748a7b121a 0x70c40f868f07be) (w 0xdd401c81110672 0x70e3df85050926 0x1fca148c3750495 0xa440cc42ef8496))))) (q (q (q (q (w 0x70c282837505de 0x1f1454c87ce8333 0x1d820ccc1c30332 0xa443f641c389de) (w 0xd2e156833285df 0x70a177c2ef0a09 0x29940b686cd055a 0x4ac5ab869d0d3e)) (q (w 0x1f1c3dd851d067a 0x940cc82ef0f8a 0x5420ccc50506ea 0xdd45ab83fd0d2a) (w 0x144c08082bc82a3 0x20f40a885170956 0x444249833907c6 0xc941658b1685df))) (q (q (w 0xdd419982f30fae 0x2d8c32c83ac87fb 0x112418d8703066a 0xb441278a308637) (w 0xc6c29d85390732 0xff41d6c221043a 0xdd42de81510a42 0xbbc15088150672)) (q (w 0xf3424980d70222 0x44424983390072 0xe9c3eb4151804a 0x1a54328840510f6) (w 0xa861ba8b5712b2 0xccc17983ff1039 0xa842908375075a 0x444249833901ae)))) (q (q (q (w 0xa8640a89fb004a 0x243210bc0e9042d 0x3a434783df1406 0xcd430e881f0436) (w 0xdd44ac86cd0666 0x124c19c881e85df 0xf7c10b8a7a874f 0xbbc28b83a7079b)) (q (w 0xdd401c81510542 0x141424983390332 0x288441041518222 0xbcc4e842a186ea) (w 0x16f41d6833307fa 0x2054290833906ea 0x124c06b81110542 0x207c28b83cc874f))) (q (q (w 0xce41ba83a705de 0x1c1a177c1110926 0xf5466a83251976 0x1b2407d84ab0e36) (w 0xcc432982fd01d2 0xdd424983ad0666 0x13a1d3c5210a2e 0x88437b825d162a)) (q (w 0x1d843728b4900ee 0x2a5c2f886c90bd6 0xe9c41f883b0d2e 0x124c19c837513f6) (w 0x28b419a40778a36 0x1da1d3c2f30cde 0x145c34783a7079a 0x54417782a1103e))))))) (q (q (q (q (q (q (w 0xdd401c81110672 0x124c0cc80d70a0a 0x15dc2ea83a880ef 0xbec17e8a910d92) (w 0x205a0a8c6530cae 0x77c250407780ee 0x109421f87688333 0x139c2a0854308f6)) (q (w 0x1a7c19980f9055a 0x1b3434a86510d3a 0xa861ba86cb12b2 0x1efa177c663074d) (w 0x299c150407780ee 0x134c0e1816c874f 0x1b34365869f0d3a 0x6640e18132875b))) (q (q (w 0x8841d688510b72 0x194434e869f0666 0x32744ac86cd0c9e 0xe9c53383750d96) (w 0x1dc28280250222 0x33744254133902e 0xdd409987b51086 0x1682099c0770a0a)) (q (w 0x187410d86bd0c7a 0x1b3419983e109ce 0x194c34a83e702da 0x11ac5ab87cd0256) (w 0x1f143e3851d067a 0xdd401280770266 0x24c44340778a0a 0xa9c44983328267)))) (q (q (q (w 0x2a6c2bb416d8546 0x2aaa0e1c4790333 0x1dc4094221844a 0x22b41ea8b9480ef) (w 0xcf611285b30b32 0x2aca1d3c0db15cd 0x24ec03b43ad8176 0x296424543cd8072)) (q (w 0xffe40783fd81b2 0x2d5a201c4650522 0x1a5c1ba8a2f1066 0x100c3de87cf080b) (w 0x9403b8039079a 0xdd417883388807 0xce6288843485e3 0x1474207443581b2))) (q (q (w 0x1f8c3ef8a4f0b72 0x10d448e82b9074a 0x100c282837514d6 0xae63df803900ee) (w 0x2f4c22b851d0425 0x44440783ff100e 0xae4235829108e2 0x1dc01c80250806)) (q (w 0xa4620287fa8427 0x8244e8846f117d 0x25c41ba8a6b0fae 0x85a15cc0df08ca) (w 0x14ca10bc90d07be 0x22bc17789610246 0x122c281820700da 0x31743eb80df08ca))))) (q (q (q (q (w 0xdd4535881f042e 0x37c232811105e2 0x943ff82910572 0xf3403b82130072) (w 0x14740a141238f7e 0x119c46586bc8287 0x84e22a85110cce 0x1c2a01cc0770072)) (q (w 0x188c3b0879b088e 0x1514156859100ef 0xccc43984990d9a 0x194c328869d0d3e) (w 0x85e28e837516ae 0x203c4038c0719b9 0x1fec22687f48523 0x20641ba81428573))) (q (q (w 0x11ac148811105e2 0x204c01281230072 0x48e51487768073 0x50e2da83d717f9) (w 0xc4201cc0391035 0x337c148c78d039e 0x1b2a177c9ef0186 0xbbc277853b172e)) (q (w 0xb1c16786f10e06 0xbbe4d78395072e 0x3112178c3631685 0x16dc09643cd83fe) (w 0x86c1618a70825b 0xdd45f1839513ee 0x3ec0e7896a87ff 0x30c05d8b6f13ee)))) (q (q (q (w 0xbd41cb83130306 0x100e249811106ea 0x131c03085d107fd 0xe43eb88130806) (w 0x78438643ff8a0a 0x2dbc4fb80a5039e 0xffc41387dd0626 0xffe28282f50222)) (q (w 0x151a201c5cd1745 0x1c1c0c583990266 0x1c5c38d8cdf044e 0x100c2738b4f01f6) (w 0x92418a80c30176 0x2f8c5b7837505ea 0x7ac393871a8267 0x2ddc06180bb01f6))) (q (q (w 0x7fc09981ad0626 0xbd4124856b0c2e 0x4ce5f18b6f050e 0xf7437889651409) (w 0x1b9c3ad82270452 0x3ec38b871b0e32 0xb543a18ac6881f 0x2d3c5ab83990d3a)) (q (w 0x1e403a85210306 0x7aa207c375081e 0x103c00385b70e52 0x79c40e4007835a) (w 0x11fc1d5881c83d7 0x44400380bb08ba 0x2f8c5b782870492 0x4cc4fb81eb102a)))))) (q (q (q (q (q (w 0x14141ff80390222 0xa82003c4bd0926 0x8aa150c1330a3a 0x85c09588730316) (w 0xbd4061822b9032 0x8aa207c37507ce 0xa84207890103d6 0xdd417a83ff0222)) (q (w 0x1c26383e70a0a 0x1a7456340078072 0x1d45a78c490457 0x1b9c38d80fb00f2) (w 0x2d4203cc6f30dda 0x1c40942a18176 0x80c3f64007902e 0x1fb41b1831e87ff))) (q (q (w 0xe419a82f307fe 0x84037440f86ea 0x1c3c38380c5055a 0x29407d87170e36) (w 0x1c6c156870680df 0x11f43288a810d92 0xb3c3ed406f80de 0x3160c584490732)) (q (w 0x11ec23e802100f1 0xccc32c82fb05fa 0xdd45a780c500de 0x3e430a840280df) (w 0x103c1ff806f09ce 0x1be24980390222 0x1fc43fb85b702a1 0x13bc1448bd6818b)))) (q (q (q (w 0xc6c1d5857312c6 0x1fc43fb80c50b6e 0x146c17d86570fa6 0x1b2415689590a42) (w 0xdd419883350ca6 0x44419a82f310da 0x29423f40c586ea 0x7440f2807908ba)) (q (w 0x1fc43fb83ab025a 0x44406282f10fa6 0x1bc24983750492 0x141400384bd0072) (w 0x25642c8833280df 0x147409589250d9a 0x24bc03340c586ea 0xbc43fa406781ae))) (q (q (w 0x1bc26383e7018a 0x1be28280070072 0x338a095c0070fd9 0x4ac096c36303f6) (w 0x1fba037c06f0072 0x1bc033c8d900ce 0x1fca037c0070072 0xe4003806f05e2)) (q (w 0xdd417787d6800f 0x7ac480406f8a0a 0x24c2a3412b8186 0x1c1c0c5839902a3) (w 0x3ec03c871b044e 0x2f8c5b783ad169e 0x1a54091407986ea 0x139c5c8885b0cce))))) (q (q (q (q (w 0x1bc099812b00f2 0xdd400380390222 0x1362003c4930a0a 0x62c1eb806f855a) (w 0x31443989250d9a 0x20641ba851d042e 0x1fb42828be3000e 0x1c1788038800f)) (q (w 0x1e60d6822e800f 0x204a062c5b708ed 0x16440374007800e 0x1e003881680df) (w 0x101442541238f6a 0x1c0918805104e 0x62c0374007804a 0x85c4398c690d9a))) (q (q (w 0x206428e837517c6 0x27dc052809e80df 0xbd41898be316de 0x1c25c806e813f) (w 0x24ec03741238a0a 0x1be0918505000e 0x48e2388111013d 0x19a43bd860f07a1)) (q (w 0x4ae19383210402 0x4aa037c06f0fd9 0x144406c83630672 0xe400384c300de) (w 0x129a037c0070426 0x259a095c3230406 0x13cc2758b470b4e 0x1a5c517851d0676)))) (q (q (q (w 0x44404f880f100e 0x4ce25c809f88e2 0x4cc0e8c2b90fd5 0x11941fe41338972) (w 0x1bc0998123101e 0x1faa091c007004a 0x1bc09187fb080a 0x27c0e84123804a)) (q (w 0x1bc00380250246 0x2314479887e804b 0x941b180df064e 0x1e40980070072) (w 0x9618280cb0645 0x9ba003c0071035 0x1baa01cc1ef046a 0xe5c532808f0546))) (q (q (w 0x1c411406f872a 0x27e0248bee800f 0x1232065c0dd11d9 0x48e1e0897f1a3a) (w 0x4ce06d820d064d 0x1ba0e8c2c91199 0x1be00f8777014a 0x2ddc5fc8cef17ad)) (q (w 0x2ddc6758bd683d7 0x1a7c28d86ca8427 0x1d45778bfe842f 0x1b9c37c871700a2) (w 0xbe469589b10766 0x1dca028c65905ee 0x249456d42278d3a 0xedc1f783eb0a8a)))))))) (q (q (q (q (q (q (q (w 0x1b9c50e87170ea2 0xbdc17c89b10032 0x29cc4f742b98cb2 0x1eaa177c817000e) (w 0x14415c431b800e 0x34f41cd837504a2 0x280444c8a950432 0x205c277831b0312)) (q (w 0xeda028c81b05de 0x3f428e88eb1a5e 0x196a15ccaeb000a 0x472177c78d08c6) (w 0x2fe4677433997fe 0x14602888128677 0x16521f7c61d0c89 0x1443f643fd8556))) (q (q (w 0x310c23c83f887ff 0x3562201c04b0b7a 0x132c3ed883716a6 0x199c32e86a5025e) (w 0x4be07c8adf0cca 0x252a202c8990635 0x12c225440f8596 0x10d63858771110e)) (q (w 0x11ec32c86550369 0x93c20b842504ee 0xe6c5f48887086a 0x1cdc07e89a1023a) (w 0x2b6403d87030e32 0x332c1bb837906ea 0x6242a1851d0a8e 0x105c049839a882f)))) (q (q (q (w 0x221220bc1890a8e 0x1012223c30106aa 0x196a20bc31b082e 0x23345f485db0366) (w 0x10d436385bd04b6 0x13a427785390896 0x11d438587710e06 0x4bc0cc881c8367)) (q (w 0x147407e811d04aa 0x6cc2a284030a2e 0x1c05f80b908f2 0x13a427784e706ea) (w 0x1c2c1158ad90e32 0xde41bb839b07fe 0xc6c0c48417080a 0x11cc054865a825f))) (q (q (w 0x14742aa89c301fa 0x95401f85450572 0x47c46689bb086a 0x13bc1ba812f0232) (w 0x2b6438c875309d2 0xddc1cd870b0456 0x62420b840506f2 0xe6a054cbd30636)) (q (w 0x2be418d412f910e 0xfe42d883dc8367 0x7ec3df422b87e6 0x2d43eb861111b6) (w 0x4bc0d9808b023e 0x6241bb83790152 0x101420b84e70636 0xd5419040a987fe))))) (q (q (q (q (w 0xc04496412f8602 0x2be41658c070f7e 0x101418d83ff0152 0x13e44fc40a99036) (w 0x95644c87aa8367 0x1ac215cc5f10d61 0x16f412f43ff8bd6 0x2a43da44038096)) (q (w 0x11b408584ac8153 0x105e05f8b02880b 0x1afc1c884710151 0x1afc1c8831a8153) (w 0xc601883ce886b 0xf3e0e38acd180d 0x62408f82510735 0xd543df8325016a))) (q (q (w 0xf3c3d58c070602 0x71c35f8391000e 0x176c3b040a98152 0x2a444c8434879f) (w 0xe4423880510fda 0x2532054c81b0d7e 0x327c3dc443583f2 0x1a444eb444d9102)) (q (w 0x117622c8bfa88ab 0x2ca235c05b027d 0xc62084c1090282 0x56c3e8446f88f2) (w 0x1e320adcb45072e 0x12c12e44738046 0x11f605186e888ef 0x2ca2118cb230461)))) (q (q (q (w 0x35c09c44a182fe 0x12ae3498994894f 0x28ba15cc4f50571 0x1b2a265cb3517ce) (w 0x19440d9415b82b6 0x30020d9c69d0d3e 0x1f5a269c81d06aa 0x6145de412d825a)) (q (w 0xcec44444d98736 0xe541cb8523054e 0x13d434b8a210d92 0x149227cca2f09da) (w 0x14dc27c8395054e 0x13e634b86c90152 0x1b142ea8a1f12bd 0x144e5b183348a0b))) (q (q (w 0xc4a28ac10d0105 0x2ee05d852385f2 0x902292c2b71a31 0x15ac69942418876) (w 0xfee34883fa8a7b 0x12c2202c6930809 0x16453244b18976 0x16962b086188b43)) (q (w 0x2d9a1dfc5bf077d 0xd8c64645a7896e 0x17b634189e88bbf 0x1172301c4c31719) (w 0xc24084445d8d06 0x181e20e8cd08213 0x2832307c0591415 0x19fc49246158d22)))))) (q (q (q (q (q (w 0x8862d782208c2f 0x94a284c6470a11 0x119435042538492 0x18663488ccc8b5f) (w 0x92a316c0f117e5 0x1a0c0a1424b80b2 0x6ce34b81b28287 0xcf2110c6850441)) (q (w 0xb1c19d433d8d0a 0x5744ac83348677 0x194c19a415d82be 0x3a0afc15715d2) (w 0x1a4462b46318066 0xd5422a463d86aa 0x215408387b68c8f 0x1a160b8825e8cbf))) (q (q (w 0xc8a34acd210f55 0x3172350c0db041a 0x27a365c06100aa 0x1b142c9409f8086) (w 0xe6a368c3d708ba 0x1a161bb83790d0a 0xfec375c037001d 0x15742df89cf0b02)) (q (w 0xf2c06e849087f7 0x241c0658b5e81bb 0x1bb61e085cf0197 0x1bd6267845f0931) (w 0x126a387c24102a5 0x12245bf471388be 0x12262448c4c8e33 0x1f9a38ec2410921)))) (q (q (q (w 0x38c0a9471f993e 0x1c6638c848a8e4f 0x2f1c65080b71311 0x14602c80508e8b) (w 0x1d462ea85590b25 0x1da23b8c60b0b01 0x1d923bbc5f50bde 0x259c5178bf9085e)) (q (w 0x1e6e27587768f2f 0x28bc21784cf0c91 0x1594244464992ce 0x1dac2a247b98cd6) (w 0x14744f5476b9a5e 0x1f3627a82e88f93 0x301a1b5c1fb06d5 0x77409b47d38d2a))) (q (q (w 0x196c1878576826f 0xeac4e080c31536 0x12c443447d588b2 0x1efc1ea810706ba) (w 0x4dc042895d1032 0x13d42f588cd0faa 0x28bc1508c930d66 0x1fb42db83ab0d2e)) (q (w 0x19d43d588151042 0x1f4c1bb837906de 0x12c640e8c07102e 0x20823eac0611225) (w 0x11bc09b47dd9216 0xd7448f446f83ba 0x11bc28287bf1032 0x17c43638a2f09da))))) (q (q (q (q (w 0x1f8634b86750d66 0x8ec1ae82e51431 0x16ac2dc881f0f7e 0x1cfc28b87e10b52) (w 0xdd43eb87ed033a 0x301c3ee882106f2 0x77402e81368fbb 0x1eac3ee881680bb)) (q (w 0x12c640e87d30962 0xe4400380a90f61 0x17823e9c6750d7e 0x12c63e984b109ce) (w 0x12c42f0c6db0fa5 0x19d40ad84f88963 0x11bc51747dd8d2e 0x1c840c7446f8b72))) (q (q (w 0x23c574818f85aa 0x1b241ca8397054e 0x19d434b890b0e43 0x1a543ee87fa8fc3) (w 0x20823f1c7d30a6e 0x1f84410446f88de 0x1f4c29b87e308de 0x1f74431446f8962)) (q (w 0x12c43e9853708de 0x57c3e8446f8bc2 0x1f4633a8b45072e 0x1ffa3eec4ed166d) (w 0x1f463e985370fa2 0x1b6c407867509f1 0x12c423787d10fa6 0x2ba4153818e89f3)))) (q (q (q (w 0x2cb20c7c08f0d92 0x14dc33a839702be 0x1f8627c84b10fa6 0x57c3298a1b0a59) (w 0xe541cb808f031e 0x1f4c29b87e10cea 0x13e4258846f0fa2 0xd8c2e887d4831f)) (q (w 0x63e0c7881688df 0x1ba2258c6750e41 0x78449944f98522 0x1ce404384f90006) (w 0xe6c3bb88cd0ec6 0xcec05d896717f2 0x21e51784ed09ea 0x30c390c1e10631))) (q (q (w 0xde4043473989f2 0x1ffc34a87ed06ee 0x16c52b408786ea 0x17340ff8921188a) (w 0x15449f47d186ba 0xd7430689210fa2 0x208404387ff0fae 0x63c3d5836f06ea)) (q (w 0xb1c574852c8fa3 0x19d41ca8397059e 0x1f4c29b87d58d2e 0x12c23f0c8210fa2) (w 0x9243e985370d2e 0x12c641087e10fa2 0x1f4c29b80870fa9 0x1b1c28b873e810f))))))) (q (q (q (q (q (q (w 0x1f4c33a8505033a 0x14161bc83750f56 0x12b455783bd1931 0x174c2ea86c70a2e) (w 0xba408386930bd2 0x259c2828c071032 0x28bc27384ed09ea 0x172c26286970ad6)) (q (w 0x1eac3e9818f0cea 0x1a543f64505810e 0x14162828695980e 0xe5c28b817d0e7d) (w 0x19d451784e71442 0x1f4c29b815a8e7f 0x1cfa0adc6970cea 0x14163e987ab0a0a))) (q (q (w 0x8c2258c4b10f7d 0x1a140b881db15f6 0xddc1bc83750736 0x243c4c442318176) (w 0xbdc11882d115b2 0xba42eb865b0da2 0x63c2b587d30a6e 0x16f433a84590176)) (q (w 0x273c1f14231902a 0x145c2028a8b1306 0xba425d85d50d8e 0x1a5c2b587d71032) (w 0x8c460385e90cea 0x28bc27684f512ce 0x1a5c3d5818f0fa6 0x1a5425880870a0a)))) (q (q (q (w 0x178441084b102b6 0x56e5c48582810f 0x97a018c43b0061 0xc92118c04505a2) (w 0x1b6c054443b83e2 0x128456044b18cea 0x1b3c0da450595b2 0x175c2ec8aeb076e)) (q (w 0x1d4c50a88cd184e 0x105c4dd8251049e 0x14dc0d9888715b2 0x22c1bb83790152) (w 0x19d44b3839b023e 0x862054ca2f09ea 0x240c40f41b388e6 0x1efc37981af0c8e))) (q (q (w 0x2a6c26587690cb6 0x11d44e8881d184e 0x2d405c80bf08f2 0xddc1bc836f0cea) (w 0x28bc27a84ed0d2e 0x12c44108c070602 0x1efc61384d28173 0x5f40c28253119a)) (q (w 0x4443eb80b90152 0x301c1bb837908e2 0x28bc27a84ed09ce 0x136205cc4b11042) (w 0x2fe1bc8bf90676 0x256c05481b30941 0x2e43f680c1152a 0x28bc27684f5017e))))) (q (q (q (q (w 0x2a625883771042 0x13d415385d51199 0x28bc4b386c909da 0x12c441040b98d2e) (w 0xe5c047817f0172 0x2a633a80a9072a 0x28f434c842d0ddd 0x2e664986b50d72)) (q (w 0x346a05fcccf0735 0x17d435c41b384ee 0xa3400e8068836b 0x13d40da401d851e) (w 0x94e1aa83268433 0x2e72108c0e10421 0x1a645f242778cf2 0x324c35a8a3d0126))) (q (q (w 0x624278854715f2 0x1ffc40d837106e6 0x2e43a542a78dae 0x2e627880a90706) (w 0xa9405c816517d9 0x1b5c40d818915f2 0x2a441182a70652 0xa9e0ac844e8173)) (q (w 0x2e636a80b91041 0xdae192836b0641 0x226405480b91045 0x1a6446640b9967e) (w 0x1ad43e686b2882f 0x324c32785530ab2 0x1bc43a28886889f 0x103602f840c88e7)))) (q (q (q (w 0x2a605c80a91045 0x70a05cc3df103d 0x303a0e1c4ef09d2 0x78c2d643df83ce) (w 0x2dc27c41e38be6 0x2f7223ac78d0626 0x9b223cc7630d36 0x32e43b844b183e6)) (q (w 0x134e184875e8997 0x113226cc4670845 0x1cec44c44ed918a 0x16b60c4839b059e) (w 0xe522ecc0a9102d 0x2f1a2f0c371058e 0x2c9223ac47503c2 0x32f4312468586e6))) (q (q (w 0xa3e218828e8d2b 0x165a218c1591aa5 0x1b3e33c83d70b62 0x2072368c0e5025d) (w 0x42400746d79206 0x1d2e4a3897e8e7f 0x1d7e18083551915 0x16e40ec85f31325)) (q (w 0x1dc6644813a83b3 0x105a3e6c4ed1251 0x151c35c86b50852 0x105e0c4854302ca) (w 0x2f7216cc23305b1 0x3dc56247d197f2 0x220a3e9c49b0932 0x19ac2338c9913a6)))))) (q (q (q (q (q (w 0x71c18c47d58782 0x1ae427987628fc3 0x1d4417447e397f2 0x1d4635986b5085e) (w 0x12223f2c51d093d 0x1a3c23286710606 0x1b2432483948913 0x192634b86751442)) (q (w 0x11da1ffc69907fd 0x32d424744778b6a 0x1e612680788fcf 0x9361e087e10b0d) (w 0x1bb42e7897d11fd 0xccc0b080fa8ddb 0x29437440fb866e 0x10c1fb401b8036))) (q (q (w 0x233438184450dce 0x404257404399aa 0x128c22a410188da 0x81402947e18b8e) (w 0x1fde26f89da80a7 0x2fe410c8c930ec5 0x2ec06184f90433 0x20262ae89b28ff3)) (q (w 0x148a405c4d10cb5 0x3d40214523816e 0x15646708337055e 0x166428f86570ab6) (w 0xf5c0a186cf0a32 0x10e2de8679044a 0x97a0a1c5cb12a9 0x61c02285470126)))) (q (q (q (w 0x31b41ef8bc48cf3 0xf7c5e3480d8d2e 0x5641558170905f 0x5c61ca825904be) (w 0x1e6e35a879b0d65 0x2f32393c06d0e4d 0xa8c45448338be6 0x20f62f489429073)) (q (w 0x13ac358484589ce 0xc1447448478d36 0x36e06d83249093 0x58404580171a99) (w 0x46408f83970736 0xc4c17b83190312 0xf0426180ca909f 0x1c8605e87208197))) (q (q (w 0xbba3e8c4750fa1 0x12e424542ef80b2 0x8cc258485388ca 0x215e02a8c508963) (w 0x23e242cc3df0ec5 0xc4a093c195024e 0x2a404347f98ff2 0x217e052849a810f)) (q (w 0xce2430c0bd16e1 0x20e412d4339830e 0x20e60258403131a 0x96a431c04b1541) (w 0xe5a433c2590116 0x16fc40f415782ae 0x21b643e881e8b7f 0x18d21f1c58b07c5))))) (q (q (q (q (w 0x162c1f246358b16 0x15762ae881e87cb 0x15a22b1c563103d 0x167440f45698b16) (w 0x168e2d1881e8b3b 0x91a2cfc59f103d 0x162c45242478b16 0x17162e2881e90e7)) (q (w 0x207a2e0c5c1103d 0x172440f46918d22 0x170e2e1881e8b93 0x207a2e3c5c7103d) (w 0x1a2440f468f8d1e 0x8ee11d881e8d13 0x207a2b2c565103d 0x18cc40f46278c4e))) (q (q (w 0x18be317881e8c67 0x207a11fc23f103d 0x8e440f4235846a 0x21d6486881e8473) (w 0x22c243cc97f103d 0x2cf440f458b8b16 0x21f6597881e90f7 0x207a43fcae1103d)) (q (w 0x324440f48819456 0x22164e7881e9107 0x207a444cc0b103d 0x246c40f4893981a) (w 0x2286553881e912f 0x207a452cad1103d 0x26c40f48b196a6 0xefe1df881e8137)))) (q (q (q (w 0x207a30cc619103d 0x128c40f48bb9272 0x2046408881e8947 0x207a2ddc5bb103d) (w 0x185440f48c39186 0x1e863d0881e8c2b 0x207a2d3c5a7103d 0xe440f42bf857e)) (q (w 0x48e091881e8073 0x207a16ec2dd103d 0x191c40f445588aa 0x18f631e881e8c8f) (w 0x207a463cc77103d 0x25ec40f43fb87f6 0x1ee63dc881e91a7 0x207a3a5c74b103d))) (q (q (w 0x122440f47e18fc2 0x2026404881e8913 0x10323e8c6970fa1 0x1e92206c5d108a6) (w 0x1a4c4e281070976 0x1a6c0e98cae88a7 0x1ad435c831110c2 0x309c2918c1f12ae)) (q (w 0x207e25b84a88f4b 0x21862908ae90a85 0x2c2a46cc23517e9 0xacc12148db87b2) (w 0x119434786708487 0xa940458d0c91d3 0x29b40b0898f19e6 0x89417a8059066e))))))))) (q (q (q (q (q (q (q (q (w 0x23ee0238a0491e7 0x2a6a47ec0df10a5 0x1ba061c2a10186 0x7540b8406f82ae) (w 0x40c1a341578736 0xe7e1cf88f502e3 0x1bfc37c48ff86ca 0x1f82034c04f00d2)) (q (w 0xec56946f99546 0x1a44251886d069a 0xc1c338434d8476 0x4f2251c5650d22) (w 0x130c37646ff832a 0x158c31385e68ddb 0x12dc43a45638d46 0x24362e38bf490eb))) (q (q (w 0x1a8204cc4b90131 0x2212350c3570602 0x19ac2c3490f8c12 0x36e10380da9227) (w 0x245e3a580d30245 0x123a48dc55d0ce1 0x120e1e08b5f0906 0x3a48ec3651431)) (q (w 0xabc312491f8ac2 0x24a60e389f6924b 0x11aa091c4c30245 0x172c48341a38346) (w 0x97402286f088d7 0xdd4324492d9656 0x24e62ae81429267 0x311a49dc3091a25)))) (q (q (q (w 0x1bc19a494b8ba2 0xbd402c89f70626 0x1f3614387cc80df 0x23e237cc6f910d9) (w 0x21b60ca8237135a 0x161a4a6c361074d 0x19b41e5877b1156 0x26341f58ac29157)) (q (w 0xf0426188ec87d7 0xfae1f5890292a3 0x196a42cc85905d1 0x3f417b87170e0a) (w 0x175c28e811d15da 0x11cc17482930116 0x259c40684eb09e6 0x28bc1ba83790fa2))) (q (q (w 0x213c05e88230d2e 0xe6c44c82a50152 0x204c0c480590a46 0x26bc19d47059036) (w 0xcee51784eb09e6 0x16400387050f55 0xc6e02c831a8e0b 0x213c05e82911785)) (q (w 0x14140c4839b059e 0x26bc44c839b054a 0x54a282c1890523 0x2040d4872716fe) (w 0xa6c44d81b900fe 0x6a6038851113b2 0x20741d281dd0dad 0x190c3df84cb0882))))) (q (q (q (q (w 0x1c40d482e50c82 0x1a8c35286bb0846 0x14143eb885b0cca 0x206c02c80070636) (w 0xf8214dc0510a22 0xdbc6038a8f0776 0xe641b6859d0882 0x190416d863b0c86)) (q (w 0x1c40d482c305ca 0x1a8c35286bb0846 0x216c33286690cba 0xc6c0c4830d0fae) (w 0x144440d8059000e 0x624148829b00a2 0x2084411881b0636 0x105a003c8130e0a))) (q (q (w 0x125c29440518d36 0x22c149859b023a 0x6b416a862500ea 0x2f1c3c287410f32) (w 0x106c44689fd08ea 0x13cc27584790dde 0x148c1cd8899054a 0x62402c884f017a)) (q (w 0x10a423a82e88353 0x151c60b87a50d36 0x22640d486b90d6a 0x2f6a0d4c1890736) (w 0x2472148cc1709e6 0x1b6c003429b85da 0x12fc40d40078daa 0xc6e36d881a85b7)))) (q (q (q (w 0x206a1b6c4c11035 0x142c40d419d833a 0x1106283881a8733 0x206a25fc5491035) (w 0x114440d44c18a56 0x14162a6881a88a3 0x206a283c54b1035 0x12ec40d44c5898a)) (q (w 0x12d625a881a8977 0x206a0d3c1a71035 0x13fc40d44fd89fa 0x65e0cb881a89ff) (w 0x206a0d2c1a51035 0x14dc29a450b8a9e 0x14ce29b85328a57 0x131a264c5370991))) (q (q (w 0x14dc37044c78a6e 0x1e36e80068a6b 0x68a29bc5cd12a5 0xd4c3e641a386ca) (w 0xa6e2e8829a8a93 0x2fea2a5c67f0fc9 0xd9437c454d8d06 0x166e1b2886c8a9f)) (q (w 0x132a0aec68102b9 0x16d443144cb883a 0x57e0ac815e8c4b 0xf4a31dc6870fa5) (w 0x171c1a643d38cfa 0x190605c881e869b 0x22d2321c2db122d 0x1a3c05c889309aa)))))) (q (q (q (q (q (w 0x9232ec4b70f72 0x2a43d540258406 0x138427186708cd3 0x136e26d84dc89c3) (w 0xcb632b832d0b2d 0xcc211850d091d 0x137635286a30cce 0x2d40e383190fd9)) (q (w 0x1a9465c8667091e 0x19fe495850d0d46 0x123c33f81f91895 0x1a9465c84dd0cce) (w 0x1376495850d0d46 0x32e426e8ab50b0d 0x137635286a30cca 0x26d433fc087102d))) (q (q (w 0x27341f044dd89ba 0x83a35dc2dd0476 0x204a36bc009001a 0x204a26ec6dd09ba) (w 0x1ee424446db8cfe 0x1b8606f89188913 0xed437cc7530ec5 0x1a3c23286408e0b)) (q (w 0x1c9e3ad87848c83 0x1d0618086910ce1 0x110622084fd0845 0x1d6e1e08c4f12e6) (w 0x1e9623384fd10dd 0xba23dcca4116c9 0x188a3e6c42f0baa 0x29c18947d38f2a)))) (q (q (q (w 0xf7c2b682f90cb6 0xb1454f47e580b2 0x189423b8aa503ae 0x1042406c2250096) (w 0x233c21c441188a2 0x10e62ae82030b86 0x135240dc6751441 0x3a40fc68f0172)) (q (w 0x15443a0485b91ca 0xf4a431c57512da 0x1ddc65243d38a3a 0x239c099800e90db) (w 0xacc4c2413391e2 0x215c21c813f02d2 0x1614015803506c6 0xae2ae85c30406))) (q (q (w 0x2e1a01ac3610265 0xdc41ca41338b62 0x2ddc5e986f10592 0xc443fc885882d3) (w 0x1ae44ab8699085a 0x2ec64986b5147a 0x2ee05d87388567 0xc62012c3630049)) (q (w 0x20a011c0230042 0x3fc06486c10212 0x9c416f82468213 0x2c02a88570d42) (w 0x2222123c20306c6 0x22ea138c5c70476 0x5d6180823b02ea 0x104e2e884510825))))) (q (q (q (q (w 0x2902360cb13064d 0x294c63d47398406 0x241a45dc69314a2 0x77c55b48cf8b9e) (w 0x239625c897083bf 0xccc075821d0dcd 0x236a289cb630a26 0x3bc37889f50eb2)) (q (w 0x2f448048db81e6 0xc1454348e783b6 0x30445cd8478922f 0x24764c985eb0622) (w 0x1ba4a9c2d116b5 0x1474149495586ea 0x48628e812112b7 0x1d861fc842b0ec1))) (q (q (w 0x12641ed87590fa5 0x24dc36686510d3a 0x2442a047d38a3a 0x1f4c5ff876092bb) (w 0x18741ea8bf50b52 0x164403b85410436 0xccc15686510932 0x1a7443880f712b2)) (q (w 0x19ec49b869f0d9a 0xc11747618a3a 0x10ac1fc809f009a 0x18ec5cb86f70e62) (w 0x15043b0870100f6 0x16445fa80770b52 0x126410d82ad07aa 0x1a7c34e861d0666)))) (q (q (q (w 0x256407b80f50ca2 0x19ec43889370d9a 0x4fa026c7c90a3a 0x2bda03bc0610986) (w 0x2d1a04fc04d06ea 0xe3a07bc64f0b1e 0x3dc24c438f99ee 0xcda24cc51d0caa)) (q (w 0xcac24d438f871e 0x12641c7832b8cb2 0x1f2a2c7c2250b66 0x17542ba85bf0b8e) (w 0x8bc0d685a90c46 0x14744ad89a28d3f 0x1f262ea86228ec3 0x1e8a3e5c95d0a85))) (q (q (w 0x1eb646887ad06be 0x116423d8a7d0c75 0x19ec2c7463b8f96 0x2b122c7c04d0a3a) (w 0x185c2f282770f96 0x19ec22c84f10656 0x1341bd837d0a3a 0x1c4c46645e58d2e)) (q (w 0x17540c6844501e6 0x250c2a187cb0a82 0xdf41ba851d0cf6 0x208230bc04d06f6) (w 0x27c28e867b18ca 0x1341ba88128e27 0x15341e7865a8fa7 0x13ac279848b08ae))))))) (q (q (q (q (q (q (w 0x1b0c1bd861709ce 0x19ec28e804d0656 0x1c4c04f80e51042 0x124c3e983610992) (w 0x845f743cf87ce 0xcdc29f846107f2 0x46c08e83390936 0x185c2de804b01e6)) (q (w 0xdf442587c50f62 0x1474026832b013e 0x13c431d453f8cf6 0x14fc3a7845d0f6e) (w 0x19ec1b0835f079e 0x27c026837b0a3a 0x205a1e7c7d30e26 0x1176389861709e2))) (q (q (w 0x1edc074819b094d 0x1174425874f163a 0xf3c3e9809f0a3a 0x129e1f38493098e) (w 0x1c4e3a784f10f6d 0x20743eb84e7196d 0x1bac1068207091e 0x208433783031182)) (q (w 0x277c46280e51622 0xf3e1e7809f094e 0x9dc4e583e90a81 0x16342c8838e87d3) (w 0xdec1be8ac50932 0x127c1c7c51d0656 0x129e28e80f30672 0x1dcc2c6c5d50d65)))) (q (q (q (w 0xcdc2c883db0eae 0x176c5b683da8fa7 0x125407bc65b01ee 0x1f2c27984eb0fa6) (w 0x1a5c3f683cf071e 0x1474632804d0656 0xd843d5438f8cf6 0x19ec63284a71026)) (q (w 0x27c3f683cf1042 0x125628e804d06ea 0x130c3378cd91181 0x176e40b881513be) (w 0x1eac079838f0a95 0x27c41084950bb6 0x20821e7c7ed079e 0xf3c04f8277071e))) (q (q (w 0x174c311438f8a3a 0x1e408d43cf9a5a 0xf3c24580b51202 0x129c2c883e70992) (w 0x19443988799168e 0x127c425807b08ae 0x1d3c19c860f0936 0x147424987b701e6)) (q (w 0x27c026837b06fa 0x1b9a03cc38f0cf6 0x129c08d8af10082 0x147424d84610672) (w 0xf3c0d6860e879f 0x2d448087ab01e6 0x19ec28e8c65009a 0x2f221e7c38f00f2))))) (q (q (q (q (w 0xf9c30b84570992 0x124c07984a70936 0x147403c8c65009a 0xf3e3d583cf0cf6) (w 0x147438983e90bc9 0x2fd21f4c079013e 0x1cc43cc82490d3e 0x86c32a83d50b22)) (q (w 0x126c24f807b0a7e 0x3cc19c84a70c1e 0x18741e783e90f62 0xdf428e807918ca) (w 0xe3c33d804d06f6 0xce61b2894480f3 0xf3e22e85e5102d 0x1f3a07bc6c301ed))) (q (q (w 0x66c1b7858f0672 0x1341ba83cf1062 0x1d5a1f4c079013e 0x3dc1ed8b47044e) (w 0x1a7417f8b4681ef 0x1f3c2de8120844f 0x13a407b88cd0672 0x147413b836f09de)) (q (w 0xfa431d8459044e 0x212c58e832f0336 0xdd428e83cf1062 0x27c026837b06fa) (w 0x1e41c782f50cf6 0x27e04f882081ef 0x1c5406380a710bd 0x259c00f85d50ed2)))) (q (q (q (w 0x13cc27583110626 0xdd41be837b037a 0x11c404f8c65009a 0xbd403c811101ee) (w 0x13633d851d071e 0x1e6359842d0771 0x221a04fc4df029d 0xb1c37840f78546)) (q (w 0x11c40434121859e 0x89e27882b2810f 0x20a05dc0bb0431 0x120a0cbc1a5032e) (w 0x1f945ee41a58b9e 0x13cc35985eb123a 0x153a10cc6b50b6e 0x166c1d142778c2a))) (q (q (w 0xace02d8a5106ba 0x198c1598265069d 0x166c19f83a284cb 0xd7413282ed04d6) (w 0xd74176894a84cb 0x10842b484da8567 0x3c0578c7108a6 0xb446b83e3098e)) (q (w 0x173431f8135148a 0x9d411983410686 0x29441c3805b04d6 0xd7417683390db2) (w 0xacc13b812704ca 0x29441d1402d93e2 0x166c13580af80b6 0x4e2132c35d11fe)))))) (q (q (q (q (q (w 0x6541ae81a312ee 0x9d611986728347 0xb413282370346 0x16c433b8b1a805b) (w 0x29441a3426587ae 0xb41ae826100b6 0x23e40ca813484c3 0x23e437f42b386ba)) (q (w 0x242c36e883e85ff 0x20ec0fe832f8fb6 0xcfe01686d91082 0xcfc00781ef065d) (w 0xb4131835d1276 0xcbe36c88411076 0x4a41a281270745 0xcbc33080d90566))) (q (q (w 0x49e016826906ba 0x9a607f80cd0565 0xcbe01681f3024d 0xcbc0078205024d) (w 0x49e016883504d2 0x69e0d3836d027d 0xd74197c3d31031 0xcfe13b83e31842)) (q (w 0x78e36e81e310d5 0x7f419f88650fd2 0x9dc01682050db2 0x1fd41e987fc83fb) (w 0xcc36c81a703fa 0x49c016835d0402 0x7f613b83e31842 0x80613b835d07a5)))) (q (q (q (w 0xd7410080d9034d 0x242c36e8854834f 0x7bc0f987df10a2 0x49c01681a7001e) (w 0x9a413b83e31842 0x78c3fe41a783fa 0x7c436c87e910ca 0x9dc01681ef03e6)) (q (w 0x9a40fe81a7001e 0xf4c4f841a7824e 0x7be42181e3909a 0xc2407f89cd0712) (w 0x78a0fec27706ba 0x6ec25588430db2 0x98c13b835d001e 0x41c0f741e3805a))) (q (q (w 0x78c01982b30db2 0xd7409381a703fa 0x49e016826304ee 0x49a0d3c35d05fd) (w 0x9a400741278ba2 0x5c61c3817083c7 0xd740db839f124d 0xd041d141b7805a)) (q (w 0xacc08188f504e6 0xb41ae81e30066 0x78e0db88f7032a 0x14140f7c40d098d) (w 0x23d404183e50142 0xacc0d18103020e 0x9dc01b8033005e 0x78c47b8195005a))))) (q (q (q (q (w 0x324159402f824e 0x6dc017800f01fe 0x9d4159402f824e 0x2860f789f0806f) (w 0x8cc07f86310345 0x2840168237006e 0x41c375808307ca 0x8cc01b80ff0206)) (q (w 0x11c40168277046e 0x131c4f84037805e 0xdc01784710536 0x6541d082c08143) (w 0x214455f88368207 0x28e452f8c80824f 0x40c09f80b5024e 0x19dc0e386d90c72))) (q (q (w 0x23d413985a904ee 0x3a401b835d02e2 0xbc4f880a1034e 0x174401681f30372) (w 0xd740b888f504e6 0x66c09f402f806e 0xbc31880a106ba 0xb405081a701fe)) (q (w 0xacc4828630805f 0xbc0838693139a 0xbe016835d006e 0xd741308125015d) (w 0xb6016802f04ce 0xbe1ae810712d1 0x1b3c2f6855b0dc5 0x11b411b8108806f)))) (q (q (q (w 0x286184835d0956 0x422057c2ad1591 0x3a081c35d08da 0x2da411b81030bbe) (w 0x1a4c08389050602 0xa840e1410986ba 0x20b41d580c5062e 0x9cc0e382050b52)) (q (w 0x21a417982b504d6 0x1fc040823702d6 0x12e44128827005e 0x4d409d84bb097a) (w 0x41c1ae801100aa 0xb408487ef0d26 0x273411b81028023 0x41c4828011001e))) (q (q (w 0x324008c35d0d26 0x2414008864b1032 0x20641ae8693020e 0x134c48289bc8023) (w 0xd741a382370d26 0x2a2a017c819020e 0x8ec041817907c6 0x16c49f84ab046e)) (q (w 0xd7409e8c3b00c2 0x1fe0178819020e 0x5f41b783970021 0x18f203fc02f00fe) (w 0x63c41140818602 0xe2c15a826b040a 0x441ae8111046e 0x15403f84b9005e)))))))) (q (q (q (q (q (q (q (w 0x41c1ae89691032 0xd74482800f1032 0x4640c81070d26 0x4600880a11031) (w 0xbe03084c50821 0xba03fc2e51295 0x23d4512402f8ba2 0x2861ac838714a2)) (q (w 0x118a062c16f09c9 0x240a064c0ab01e6 0xf940394103874a 0x42622882db0c86) (w 0x1b32092c561119d 0x88c1bb8c550a12 0x10c44c541278c42 0x4f6152804b05a2))) (q (q (w 0x2be2f680af0265 0xbdc17c802304ad 0x5ae1888c111782 0x148c56482f717ed) (w 0x165c156822c82df 0x5e61ec81718b26 0xfe20cac3070fb1 0x2820d1c42d0852)) (q (w 0x246a050c23b0b92 0x16f458641a789ba 0x6e627a8afe836f 0x70e33d85b3116d) (w 0x96a0f1c2fd19e1 0x1d8a00ac015003e 0x122a0f7c6990d36 0x7f625c846501b2)))) (q (q (q (w 0x80632d84d10d69 0xffc35885f10ed1 0xea402083f484af 0xccc1ee82fb0dd2) (w 0xab4310875919d2 0xdec28d86c90ec6 0x16dc33d804d157a 0x119425c879c84c3)) (q (w 0x63e054818e84c7 0xed40108019023d 0x57429081668033 0xe4c037426781de) (w 0x1b9c1ef81b284d3 0x58438186f10e6a 0x6ce17a860f0b42 0x122a135c2db0f49))) (q (q (w 0x1d8a139c465096a 0x28bc3f2856d1016 0x259c2f585f10622 0x244c4f242758d2e) (w 0xcdc43388da84ef 0x1b9c5b182af039a 0x33a41ec87570a26 0x19ec11282211586)) (q (w 0xcac19b429b8b72 0x119408742a196c2 0xdf4133410f88d2 0xc1422642678302) (w 0x9241af8a110642 0xad623284c88567 0x12420cac6930329 0x1fd215ac48f056a))))) (q (q (q (q (w 0x492160c7eb071e 0x22d424742ff83e6 0xc5e33386a30d4a 0x4ee09c8c870275) (w 0x13e432981e10621 0xff2195c7e30d66 0x13a423d433f855e 0x12740b18bfa8683)) (q (w 0x2b24398846100f6 0xf5c2c982ad02e2 0x62c38141638cee 0x146c5c743438306) (w 0x1e8c61087c4868b 0x3c446643478f8e 0xf5c2a6849f08be 0xfdc048811c81e3))) (q (q (w 0x1be41dc4091808e 0x9fc15b859e869f 0x139c620427f8502 0xade17387d68503) (w 0x26e35d823b0135 0xb9e66087cb0e05 0x7ac0dac4f30369 0x9121c4cbdf0bc2)) (q (w 0x16ec22a42458a3e 0x7fe0ff87d6871f 0xa34009843300d1 0x21b45eb40138516) (w 0x3422034c79b0d36 0x2f4c0ea86f11282 0xa2e165839b0306 0x75412c85bd0025)))) (q (q (q (w 0x2f4c1ca82ab0552 0x4e14582cb15f2 0x108a034cbf900d1 0x320c6988467087a) (w 0x7de0fb87d68517 0x189c34783e117e9 0x57c0b3428d9112 0x14841be8b4f02ba)) (q (w 0x57e2e683cc82bb 0x4920b3c60d0fad 0x11a45dc83e11866 0x133c3b2412588ca) (w 0x31541bb86488553 0x10fc1cd439f8d2e 0xe7c34b833b0f36 0xec451d82b88677))) (q (q (w 0x8342e0899c8573 0x82610487d68753 0xe3a1d8c5c51141 0xc2433840a18142) (w 0xcfc1bf438f9772 0xf361818cc2876b 0x542ad844f0e19 0xc4c05281c3114e)) (q (w 0xbd411285b31936 0x2b8c15289f4879f 0xf6e08a8113002a 0xf7e23b8b1516e5) (w 0x1b9c38580151575 0x20721f4c7570eba 0xc6c41043f78442 0xb5e03d82d687fb)))))) (q (q (q (q (q (w 0x1c8c0f680c100f1 0x543798a1d0eaa 0x23c04989bb07f2 0xe4c4dd40798096) (w 0x203403c83db05ae 0x3bc11285b30c4a 0x5459c4079854a 0x1d74373870b007e)) (q (w 0x3bc03c83d90eae 0x16cc11283df054a 0x21dc327855b00f3 0x33a445681c30b32) (w 0x15ac11285b30cf6 0xff63d583fd07ee 0x8942d980f31159 0xfdc2b58078881b))) (q (q (w 0x70c2ad88770c9e 0x19ec206859919d2 0x8942d988ad0f56 0xf6c62182d680f3) (w 0x31aa1edc2a501de 0x1e429e83db1642 0x12c312880d038e 0xf7c15283e907b2)) (q (w 0x21dc07785510ab6 0x33a445681c30b32 0xfdc11285b30cf6 0x1e63d5840d07fa) (w 0xf3e03c8111079d 0x1ad45e9842f1199 0xa021edc6b317be 0x1fd402187f10782)))) (q (q (q (w 0xd43f980d910a6 0x2d5435a881309ce 0xd436e87fa8503 0xa0440983f700f2) (w 0xfdc0e1864f00f2 0x1b742ee88248503 0x16245638a1687bf 0x20fc0a185cb1096)) (q (w 0x10c5ee853d07be 0x1b9c379871701f6 0x78c00a81c71942 0xa0444888a70622) (w 0x16cc33d80790222 0x193c32b8551044a 0x70c2ac855b0caa 0x35142a2428187ee))) (q (q (w 0x762fb801c87bf 0x14a42a0842f051d 0x13c1f6801d082a 0x1e4437b86fd04f2) (w 0x1ec38087850e6e 0x1c9c1ec401d8e0e 0x126046804907be 0x2c5412e801d0316)) (q (w 0x1244a9401d8596 0x41f68b4a8093 0x1d741ef80fb07b2 0x1c2c3c2871b0e52) (w 0x894024870700f6 0x2c5439281ec8003 0x41c9834304b2 0x61b88375044a))))) (q (q (q (q (w 0x5a418981e30dd1 0x23633d8269162a 0x1c6c07d80a51121 0x19ec04680490e0e) (w 0xdd40b082250b66 0xf6c00e404986e2 0x1e408880490002 0x58433d85990442)) (q (w 0x193c32b8225115a 0xdd40e185590ab6 0x16cc43b828106e2 0x1ba45ff86f08003) (w 0x1daa00ecb1504ba 0x7416883930e02 0x402180f5092e 0x5842ad828106e2))) (q (q (w 0x22b40e1859910ee 0x611285b30cf6 0x208a00ec5b310ed 0x5447940438d16) (w 0xf5c2cc404983ba 0x3d6000831a811b 0x21aa046c08d1029 0x459f801d06ea)) (q (w 0x407a89f11062 0x19ac3018950803b 0x1fb41e7801c81eb 0x1f7427a89fc81f7) (w 0x11fc00a81e308f6 0x16cc33d84590386 0x102c1d28817044a 0x422885cb0212)))) (q (q (q (w 0x3ec40c801d07ca 0x16cc112808c802b 0x131400a401d8cf6 0x20640008079003a) (w 0x1b1c411401587ee 0xcf432785170982 0x5425d867b0386 0x97200ac0790002)) (q (w 0x760c68089011e 0xd841d386e110b5 0x89402489f280f3 0x23638a80c68093) (w 0x23e15682af0b41 0x12e423288b3132d 0x34a43bb832a81f7 0x2f7c18981cf016e))) (q (q (w 0x1e4a084c2f50622 0x13e40f741698ace 0xa24359418b8bea 0x63602581b704ba) (w 0xb1437484310de1 0x2a940eb8cfb059a 0x12c312880d08ee 0x5941c041c3844a)) (q (w 0x165c1ec874f0d8a 0x1d1c3ab80a90cae 0xb3449641ed855e 0x7b419b80ef13ea) (w 0x33a40eb86e7055e 0xf62077c1c9044a 0x3384198859701e6 0x724373875701de))))))) (q (q (q (q (q (w 0x3be1128ce903ae 0x33ec19b8b6303d9 0x219c5a6803f11b6 0x540e180ef04b6) (w 0x19ec11285b319d2 0x3be0228b1e807f 0xd0c02782c904bd 0xecc3b986fb0a8e)) (q (w 0x324c23c8ad70ae2 0x33f435c8a3d17a6 0x70e27883ff0572 0x1f5a0e4c1fb0fad) (w 0x82c3eb41d785ca 0x7ee10387d683db 0x1f5a0fac1f50fad 0x184c3eb42078c22))) (q (q (w 0x96e14f87d68417 0x1f5a134c2970fad 0x1c43eb42798c36 0xa0614e87d680e3) (w 0xa0a147c89b0fad 0xa1c1074283850e 0xa5e17087d6841f 0x1f5a036c06d0fad)) (q (w 0x9f43eb429d8c0a 0x9ee13d87d684fb 0x1f5a035c06b0fad 0x237c3eb429f91c6) (w 0xae648487d6855b 0x1f5a162c9210fad 0x1e7c3eb42cd9232 0xa5614a87d685c3)))) (q (q (q (w 0x1f5a172c5a50fad 0x336c3eb4331953a 0xe9e30087d6867b 0x1f5a1d9c9d10fad) (w 0x20ac3eb43cf914a 0xf7e22387d687b7 0x1f5a1f4c46f0fad 0x14dc3eb42118422)) (q (w 0xdae1b587d687db 0x1f5a0b4c1690fad 0xefc3eb42d985b2 0xfde45887d6877f) (w 0x1b5a01cc0390fad 0x15243eb43fd850e 0x10364a687d68817 0x1f5a06dc0db0fad))) (q (q (w 0x22543eb44118dc2 0x1fe03f87d68867 0x1f5a13fc28704fd 0x1e43eb415f82be) (w 0xa1e19e858280f3 0xcf618281fb001d 0x4a221ec1fb1771 0xc740fd81f51772)) (q (w 0xb3421e83248253 0xb363bd848f03eb 0x200440280a90f51 0x10344608320863b) (w 0x179a1b0c81306c2 0x1c2213ec56704fa 0x2a441a40a7814e 0x2a4425440d8f5e))))) (q (w 0x118c3b1443d8f6e 0x4e009825e888f 0x1a2226c011100d 0xcc4764069887e) (w 0x59c44f8581192e 0x5360a2814c887f 0x113e6368ca703dd 0x229c523105e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,495452590369595433),(3,2072629),(8,100616656592982),(9,257520847020800198690296111140),(10,60480052191273),(12,97926090784102505085403161),(13,1787947745307435021),(14,257510872681758054504749842456),(17,4630945797),(18,1031423831812808851),(20,70125077104573321095487640),(21,567041827809198087583638265958),(22,106115154387097),(23,905332388095271008),(24,116561655931021),(26,125907034874009),(27,2089303612807477411444746507927556),(28,70124191552760394246045740),(31,3800412115392084123673),(33,16577650814),(36,257522661737780766182893494296),(38,69825498636343),(40,2535605763025968625873965122002960),(41,70126147015730145602445445),(43,10604380207),(44,974901),(46,3837377677076996628504),(51,864784047455862836),(52,309514328670795177435381211169),(53,9731940396),(54,9463439404),(55,35738289102901),(56,13758472236),(57,8449581680390435315910),(59,64382716314351885700243604),(60,959372835649953836),(61,222654191878160),(63,7416419872882415575084),(64,824258248953741414),(67,8523522113),(70,15089814967858661310468),(71,61026586763311),(72,3837251568588969656337),(75,454909746685059113),(76,64987621946024667106189460),(77,69218382699329952165331046),(78,8781713156152967176329),(79,1004423677880828052),(80,69218419633351046926245990),(83,14757800630218742456341),(84,5704785945),(86,990909029164441747),(87,160630393045894718059925143045566850285572),(88,14631002263),(92,118210990497894),(93,68725181423661),(95,292751569643012113),(97,250093812170479058623748546581),(98,75566055071195379098968215),(100,119989208389033215431745559),(101,8560320691627378376857),(109,815249399357677612),(110,8449599696438547390597),(119,3837125451857222901777),(120,19608263128289557262021155495000350736),(122,1031449123533430937),(123,1807979099599990407184),(124,139105000005852),(125,990910129817010329),(128,9076770979995400216723),(129,108308808376356),(130,534855083523274103454310801556),(132,4612122897831369744409),(135,959382731321753751),(144,1783461189855322142),(145,69218862391235961693569126),(146,8449568168491437334660),(147,4685941425712683933737),(148,564565947767606392372151492652),(149,4381527900321481439729077982666900),(150,99517144965164),(151,100617462030484),(153,4353927053985891147849),(155,468429891147571241),(157,534850550051423518200377278596),(158,311982955194484282305886363673),(161,1062975421309165769),(166,8117553768721460387980),(168,436899744678412305),(171,257520544789345295033002434584),(173,71335183677961896250147016),(174,4686004472810744242207),(175,1112518865701904428),(177,141574580437447696382215467414550682402820),(179,15906676780),(180,8670771446647633502252),(181,3837377677078271795236),(182,4686004453566807679023),(183,16322454126856882780053508),(184,5963320608758734235036160794886178),(186,74355727132377068313051238),(188,443777057987330707907093976387748037460002),(197,37783470252920793720832004),(198,309521885896094869760757776409),(199,1026937271796539457),(202,9224403479381037998243),(203,95668317397088),(204,257522056869060610790890029060),(206,10805780576),(208,12953329760),(209,490949539156008968),(210,69219120699707185345888404),(211,9335160512713541959782),(212,2555893127110266504437837280378905),(217,17614319603709528420488620353375043588),(218,68725986926637),(219,328785315336847385),(220,563009882509910036),(222,29319919527906968059756568),(224,9224480046622017118371),(225,309516445619334247870114373656),(228,99517145063468),(232,262470491963639807555462742032),(235,11879653420),(236,68726255099945),(239,3837377653436489867269),(241,531454995149791251),(245,309514329593226966059486396461),(246,125905155432492),(247,217711691915340),(250,7859263334439393067052),(251,125905155678252),(253,99516876365868),(254,120960709206169),(255,125905424130092),(256,4612235522459690557490),(259,16980484140),(260,125906229436460),(261,15906480172),(263,6641584561993418833965),(264,99517748781100),(265,32040113293503725050454061),(267,572022030372397118),(268,4612235513113774465077),(272,495452590638030889),(275,68725986992181),(277,12027664489611946131464),(280,3837215523849770311697),(282,92919941062758),(284,96218610196582),(285,100616656707686),(287,100616522457190),(288,125357748953229),(289,819752450236145826),(290,4353868498393568370719),(291,70126146961678702662951015),(293,292768064330965033),(294,71335072983979507545710612),(297,824258248953856148),(298,83569393803326),(299,15053106181177403474010),(301,1062946280089681964),(304,172883715272957970601425144729415633281040),(305,8191322759758336958614),(306,463918595274227734),(307,572010482681241625),(308,1062946280492531756),(309,1031444725486919776),(312,1108014713231712358),(313,990910129816895584),(314,4686036009553611890738),(315,584376917663399194188616998962),(316,139104127393836),(317,96218744381484),(318,9224444023324233981996),(319,74357498213457430378758189),(320,1062942981554798636),(321,128654538793005),(323,8560320698775344807980),(325,71637488919836350890975380),(326,1058473469204021350),(327,8707917141872414392364),(328,119688268305301606727295008),(329,53332622581777),(330,6494037630451750895660),(331,106114751733804),(332,117110136389781),(333,255046176642897876106415906820),(334,130307900350508),(335,7121258456904314716204),(336,35666780058360824750874646),(339,34636696854548),(340,3911142141423696642124),(342,69218419556781605782618156),(345,869294245227429932),(346,66498779292607692693209185),(347,12953460780),(348,8560158544446459281452),(350,1031423832416747666),(351,609136625364764877852272533606),(352,7896026217644439642164),(354,1031425481080111148),(358,8117526766917120065580),(363,2361403943108284235792),(364,55617339971801877559967788),(365,119311307448416),(366,1031433178601300070),(368,7121298989300558536748),(369,35667149065323534627414051),(370,1031441426414854188),(371,970583378696047932070993559582),(372,4021867644610805334060),(373,70125113998062017867710609),(375,8052418699641302172941567645597700),(376,12148088985),(383,1031441426146468003),(395,9335183025764078002324),(397,2072672),(398,954868686333870134),(405,37782916796575728408043538),(406,35667149065308140458106903),(407,64684320575430343671947337),(408,1058471818325942316),(412,869299193029853337),(413,572025878662881325),(414,815249949919035436),(415,4353900032388126728239),(416,436899197338927172),(417,1765464384605634593),(418,572022031244861531),(419,59848580335907143879557144),(421,4353931535042644164655),(422,55617340003330369727438868),(423,32040223973972566092587012),(432,815235655126220844),(437,58035154771594429953376300),(438,119311307055200),(447,2361466997901248151568),(452,563003284097785901),(455,619044376919484125797340569732),(460,14832803936),(462,9076667379610442580118),(463,69827377504303),(467,15906586668),(468,8449626709787826757734),(470,50583239565331),(472,1071980970558169190),(473,1031423832416747564),(474,2393581855892524174303117382500368),(479,1031441426145919020),(486,125906229420180),(487,125905423613996),(489,55617339782617703767531593),(493,1031414485225668652),(495,100617462030380),(497,13423403111),(498,14362927207),(500,905323042246434860),(501,3800484182882397790244),(502,125907236102188),(503,1062977069368344687),(507,125906228920364),(509,8707894635969509474406),(510,810740302977589293),(511,68726658211932),(512,8707894644217054699668),(513,328789163828871193),(514,999917878961954963),(517,7859182270745812500520),(518,954873082366459969),(519,3726571101399275610120),(520,959366237372227628),(521,7969898771131109802080),(523,2535541388632694724605089060954128),(525,222658218901580),(536,34636696854536),(537,8707894651364685422636),(538,1062977070777671843),(540,567040617850360804827601248358),(541,815249400431665300),(542,1135023664531472449),(543,70126147119328881762574380),(544,128657693253728),(547,32039855021076693861892114),(548,436899746289295377),(550,963863239258193974),(551,217711691735137),(552,14027399264),(553,563005485268508697),(565,1031448573777617060),(569,16020075098002834229239824),(570,218256615251993),(571,3800358068347996520473),(572,1783494179029786700),(574,218262923395076),(580,75565981266202486929530982),(588,4686004476109749231703),(592,1783461189653897241),(593,1126015367845797990),(600,70126146975197199670255779),(607,14967087200),(611,977398781112287329),(612,977398780306587745),(613,8634121187518869840077),(617,9076766462650938220691),(618,9076793500193768792262),(620,128657156366540),(621,1108009768114151602),(622,16980599013),(624,1108009767845380251),(630,7859141737248580796456),(636,1787958192144269316),(638,121510733455456),(639,14832853088),(643,14832771168),(645,8191345279406278180960),(650,968374536876777616),(652,531478088451285062),(657,3556974611),(658,100067035119783),(661,1144036915261194337),(662,3541982045879048273936),(665,1144036915529629793),(666,139654889734241),(678,463922444504809545),(686,15369789542),(689,1139540463868788838),(690,15235047526),(709,109962437927015),(710,68727664926827),(718,9076870068534930620518),(719,9076870068534930358374),(720,34088551882790),(721,9076843043636752203878),(723,7933059328928937877606),(726,37782510824071676731654169),(727,64987621946024666032447634),(735,15638241382),(736,128108474212454),(737,128108473950310),(738,15638012006),(739,15637749862),(748,14227611673),(752,35737819275309),(758,463926292795432998),(771,71335072952453208495915140),(775,30240126844950),(780,75566313294082264026914918),(787,16040943718),(790,436896994691325960),(791,16040452198),(793,140203772993638),(794,1144045712696524903),(800,999917329072070758),(801,8449568162992670687328),(803,7010587006259187490918),(804,572025878998425662),(814,68614473322459135542206566),(815,9297983254902872915992),(820,10201243713),(828,31435650392684366317953041),(831,14228119617),(834,35737819144217),(836,17114783846),(839,16577650790),(840,16577388646),(842,4649079464410648657936),(848,1031424932129742981),(859,4612172464368527310884),(864,101167217803426),(869,564565947767651419570452988041),(870,69826371108926),(871,463924643527991334),(872,117110270763177),(873,314473646569893875051563532364),(877,14228652159),(879,12953034837),(881,30224768984008544149979140),(882,213862125879372),(883,216056316706820),(884,218255339962372),(885,108312969625746),(886,69219342060636069860417682),(887,220459195646028),(888,217706389553168),(890,531475889428029510),(892,178677753790540),(893,3252489),(896,213858098855952),(897,215507366297616),(898,32039855012065095822385156),(899,220455168622608),(902,3099206139966084235268),(903,8412706199493961580692),(904,3252501),(908,990910679573217442),(910,68916889258320926084333709),(911,9297974255401676275756),(912,29140078239749),(917,3350821),(919,3252519),(921,3350823),(924,1058473471150301353),(925,309514328670831210080892157968),(927,7748456758760933851268),(928,9224389965831564861542),(929,3350833),(930,218256615219225),(933,8449568162992671047782),(934,3350847),(936,2535603293493193501105117278552108),(937,3252549),(940,3252551),(941,8560320692727695614048),(943,824258248953725061),(944,38387232132428803246161937),(945,217710416576588),(946,3911142140323983687756),(947,3219821),(948,224307486343244),(952,534854781291855219797137703048),(953,216061149134924),(954,20771398479256599329133785817098108932),(957,990909029164671124),(963,1416263397510015110796392331549878651709440004),(964,1130524467246309524),(966,218256615301124),(971,4686035997458246041645),(976,828762947690086502),(982,833265441161150488),(985,653663775507530689626870317060),(986,138546988720213),(988,8560320698775345209508),(996,1648378493828644910),(997,53332622934033),(998,4095668131704727093292),(1000,4686035998005518508057),(1002,1044961021927252169),(1008,7010591510958192271462),(1010,14647264293610085326885),(1011,64383048409776860913705068),(1019,14966546578),(1020,562996686222671917),(1028,1062975417483559014),(1029,4501537032623471943730),(1032,1139536614101950566),(1037,69827377741886),(1039,8154447287659701805158),(1047,1787984580960264210),(1049,563007134804508717),(1052,17281708413190526589696146536373886992),(1054,130300651741276),(1058,130306959990909),(1059,68726725288027),(1060,959366236768223379),(1063,436884901539815444),(1065,990910129816936596),(1067,70126146975193350909665413),(1068,269902968419188923580549472274),(1070,761197407736316041),(1072,4686022498754461663263),(1073,619033495000543447372092186660),(1079,8449599696438547857609),(1081,100067035111527),(1082,7933059333877948137574),(1084,1031441426146426982),(1085,1071984266945257574),(1086,1062975419631042662),(1087,1062975419899781222),(1088,140203102093414),(1089,139103590449254),(1090,129757741351014),(1091,1807988108998335512592),(1092,1108014716520022118),(1093,15905824890),(1094,3911115109376611991556),(1095,4381456084685895986383111464607794),(1096,3691421716),(1097,129207046316134),(1099,1062977070777794662),(1100,53330676531225),(1102,55528894382121),(1103,1044961020786016300),(1105,12953436321),(1108,3763523139640452431888),(1109,567040919897271695007047196794),(1111,117110136520868),(1113,990910679572750483),(1114,1053962173867958469),(1116,139105000063189),(1117,64986884076261718724255888),(1118,572010485164728352),(1119,99517815996548),(1120,12148170884),(1121,9076870066881837711462),(1123,9076870068531105128550),(1124,571992890495311913),(1125,16980484314),(1126,3911115109377417396240),(1128,833265447134036008),(1129,1108014716520284262),(1130,7859114700806403817619),(1132,8781695123062290407526),(1134,64382716314359581811826824),(1136,97318120980524),(1138,8449577176790941769861),(1139,247727119315181573),(1140,9224389968582357172326),(1141,47834460618772),(1143,990912329042010260),(1144,125906430894243),(1149,3837359656632313913361),(1150,990910129817165977),(1152,30240126828564),(1153,56631627382820),(1155,8560320698775009566884),(1158,1071965574308085862),(1159,139103590187110),(1160,125352849416237),(1162,1139536614974202025),(1163,9224480046622352777363),(1167,125909316288644),(1169,11678261401),(1170,1648386740300103743),(1171,8560118009301034098824),(1172,11073413173),(1173,16980598988),(1175,12349513875),(1176,1022438076189417620),(1177,572025878998425655),(1178,68726255484973),(1180,1062975420436652134),(1182,563003285440069652),(1183,12282388612),(1184,29139474128901),(1185,69827377856604),(1187,125906229436562),(1188,3837386685926861209608),(1189,7416419876731041906841),(1191,106115020243113),(1194,69823350890549),(1195,8389361715),(1203,8523849836),(1208,8449581680390569140357),(1209,129208187396292),(1211,824254399589310608),(1214,8560320698775009304709),(1219,7896107248351261212694),(1221,4648863263041232551952),(1224,8389492835),(1225,563009334029361188),(1235,6161744002556537618502),(1236,3837138964855463813125),(1243,9261328500421825994916),(1245,328785314934104084),(1252,486445941273698372),(1253,50583374045252),(1264,959367887847833753),(1265,35737148137504),(1270,121509256011858),(1272,1581152),(1274,16624427273292065200537604),(1275,3691421732),(1283,990910129817329812),(1287,15905824860),(1296,572025880072405054),(1303,8523849820),(1306,68725651185700),(1309,67626139820100),(1310,68725651447876),(1311,125352714928173),(1312,129208187396260),(1313,129207985578148),(1316,30240126902313),(1317,12214247460),(1318,12214247475),(1320,106115691372688),(1322,17114718310),(1325,15906676954),(1326,9076798002144061104275),(1329,55529028624425),(1331,117656267792479),(1333,35738289020969),(1334,463904850171043881),(1339,4648867771588662247440),(1345,414377898519330841),(1346,74355690216362675144237088),(1348,1581182),(1350,3984965149814021595204),(1353,8449410519962276364451),(1355,563017030879158357),(1356,69827377766485),(1372,436862909092601864),(1373,436871705521192977),(1383,8560320698774204096645),(1387,3911115112128210075664),(1388,1783495275789672464),(1398,25993897523213369436422148),(1400,1765480877145907216),(1403,2072640),(1404,53330676416537),(1410,7084364968207005712532),(1411,436884901003075609),(1412,106115154485396),(1417,12148031637),(1418,468400752277372933),(1420,2072702),(1421,35667149065317487313469462),(1427,3837377657284981891077),(1430,3542067630215893598232),(1432,99517816127620),(1433,31433584114150981452881941),(1434,35736879570961),(1439,2089056),(1440,486447590608248900),(1443,572024230268117079),(1447,53332488216599),(1450,68727664812117),(1454,1022435876964696212),(1461,68916889258320926755881160),(1466,531472589483319315),(1467,53330676473887),(1468,7859258841836089974932),(1469,1031430429688012948),(1470,990910679572963476),(1471,117108861214852),(1472,436884902143983641),(1473,572010485164728400),(1474,178672921362436),(1495,455616642962529967501560479829),(1498,125905155538988),(1499,14295515285),(1500,117112149655684),(1501,990909030103941189),(1502,38387305887873854989656080),(1504,486445941139087396),(1505,16019964363487499526471684),(1507,218256615178265),(1513,53330676359185),(1515,32040113293503725050454064),(1516,477900472245684997228256264279),(1518,1783494180103602273),(1519,8389402715),(1520,990910679573102745),(1525,391843406298685448),(1532,8389484589),(1538,117110337872041),(1539,100064081485887),(1544,468429891147571236),(1546,4353900032388126613551),(1547,14610258206123582955552),(1548,436893148548169759),(1550,8389492787),(1551,68726255165485),(1552,968391031162069145),(1553,486444290798067732),(1555,8389484645),(1556,454892702174224403),(1557,563009333223923732),(1560,38387453524891685003911241),(1562,1026919682362613907),(1567,3837341646082565283910),(1574,66498890031626628634001540),(1578,572024229798092847),(1583,128657693253836),(1584,15705284821),(1585,7859263336088862007444),(1589,3837359656632179630088),(1591,436900845800652817),(1592,999917328065290387),(1593,1058471270181019780),(1594,564567156693471053444235296900),(1599,3837377684774920298501),(1601,8449581680390569533588),(1609,8389353557),(1613,463901001746030614),(1617,38388006913699795450445840),(1619,68726255525965),(1621,25993897577256564964868112),(1622,990909030104334517),(1624,828761847171793028),(1628,1053968221517553861),(1631,436871705521209361),(1632,572024230804963375),(1634,1004407728787923062),(1635,8449599694786998206597),(1642,3837359656632314044433),(1643,8389582956),(1646,572025878663061566),(1649,101167217803417),(1651,68726725288021),(1652,531454995149824019),(1654,15905841277),(1658,117110941868213),(1660,563006585048506404),(1661,463904850170945558),(1664,100617461899412),(1665,117110136520741),(1671,3837386664484639416328),(1674,824258248618221716),(1678,1031441426817654949),(1680,12282405017),(1681,117110270763161),(1684,1842001386934575125),(1686,1135035763789889620),(1687,53332622811168),(1688,8449599696438547783828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c1f2860b10fd 0x1cc135875b12e6 0xb6c22885cb0782 0x9ae1cc849080e7) (w 0x221a1f2c3990915 0x26ec08f82a7008e 0x62c5ee4047854a 0x62e1958bf909f2)) (q (w 0x16e414d822503bd 0xc1406983b28537 0xbb41ac834c81a7 0x536068814c854f) (w 0x85c28d8cc106fd 0x216454187868657 0x164430877305ce 0x188a1a6c7630f1a))) (q (q (w 0xdfc3cc81b30452 0xb9c3e5807b0dce 0x85c28d8345055e 0x6ce02c8861069a) (w 0x1c0a114c2c91a1d 0x2a40e14345848a 0x119443a41c38b72 0x1e6431186c6869b)) (q (w 0xde45de807b099e 0x1a5c33a839f145e 0xdfe0b3888480f7 0x48609084751659) (w 0x14b4228c4750de1 0x1d942138c3e88ab 0x5fc23944598dea 0x206c26787cc88bb)))) (q (q (q (w 0x117e4b386970d92 0x5aa05fc4a1017d 0x71c08144618fca 0x148c390818a8207) (w 0xd9446887ba88c7 0x1f4087446d8722 0xb2c034406580ca 0x4da034c9e30bc2)) (q (w 0xf5c22c407d8b72 0x8f413d8a92821f 0x4e402d8976826f 0x49202dc197027e) (w 0x170c2ae861912fa 0x11a45bc412585ba 0x4e61e086ed019a 0x8744808b330c1d))) (q (q (w 0x2ee438c421d8396 0x11662738be0847b 0x11be23284b71905 0x32a23dc0ff0275) (w 0x32e06f8c831a3a 0x167a23fc3d71635 0x198c33682390b8e 0xcfc36644838c5e)) (q (w 0x6f466086210c9e 0x6f43628a6c837b 0xf82000c15d0002 0x231c46c815d8d1e) (w 0x58c0768090837b 0xf5c2f685b7015e 0x2be21e88308123 0x3b605a839904e5))))) (q (q (q (q (w 0x22ea0b1c55b05c5 0xc6c41f42e386b2 0x125634b8b46887b 0x19242fa85ef00f5) (w 0x125e4b3882080f7 0x101224fc88b1109 0x138426d80b3090e 0x10ca202c10b08ca)) (q (w 0x101c322429d853a 0x15840fc8906880f 0x7460e88bd6890f 0x119c1b684fd0915) (w 0x122c5be81f4894f 0x7d633781f48957 0x97210ac2150529 0x214a044c6950112))) (q (q (w 0x1d9225ac0d909ce 0x1acc2f8856d1016 0x208a25dcc270d6a 0x12ec34b84bd967e) (w 0x12ee02c80a90622 0xe7c40d80bf15b1 0x1dd42678b3f1046 0x7740f3830f105e)) (q (w 0xbdc6138c1f0a46 0x2fe32986b312ae 0x5ac08e809115d9 0x1f241cd85ab0116) (w 0x20bc5e187950942 0xc6405e85230152 0x2f0a048c059073e 0x1b1c1bc8091166a)))) (q (q (q (w 0x2f4359839f1036 0x133c25e80590632 0x1acc2f880bf0eca 0x195c17b82f512ae) (w 0x12ec61380a90ca6 0x1144239409188a6 0x8ac1d28276817f 0x71c0d68885006e)) (q (w 0x1d645e386e90f1a 0xde0b380b7017a 0x1efa0b5c3ed0f7d 0xf5c1f9422b879e) (w 0x20a13bc7c70f86 0x8dc119866b0e7e 0xb14137858306d2 0x8ac13b85cd03fe))) (q (q (w 0x5ac1d283cb00c6 0x2cd4167809302ce 0x58408a80bf010a 0xe6c15282c3016a) (w 0xe44186807301da 0x2202042c3970222 0xde40b28823130e 0x21408e808b017e)) (q (w 0xf841cd8397054a 0x21602c807301da 0x206208ac0731029 0x16c422a82ab08fe) (w 0x5fc0c28059022a 0xe5208ac0ed0226 0x4560bf81150242 0x2204411807b12cd)))))) (q (q (q (q (q (w 0x1cc07683e1022a 0x192203dc085030a 0x71c4118bc715b2 0x17e208ac37f1102) (w 0x59627b81218832 0x1df43c786b3085e 0xc445e3865312ae 0x482115c0910152)) (q (w 0x16c40d14121882a 0x1ad4328849b106e 0x13dc35a41a3885e 0x48429381a303de) (w 0x4863c787830efa 0x126c41b85b107f1 0x7bc293842b084e 0x1acc35c86510d36))) (q (q (w 0x1e0c250839f0242 0x5fc02c80910152 0xde01b88148243 0x1a6c34c8765084e) (w 0xe6405486b30d72 0xda0d1c0730e8a 0x15a01bc7450852 0x1dfc40187070e7e)) (q (w 0x53427b826500d6 0x1a6465c86b505de 0x6c41cc88590ba6 0xf2c5dc81ad0c1e) (w 0x8020a6c6e90356 0x68c01b814d0d36 0x6ac0d883cb001e 0x4843a286e902d6)))) (q (q (q (w 0x1ec08a822b061e 0x6140bf81170226 0xe641f0808502fa 0x164054807301da) (w 0xde05b80bd016a 0x1ee21284290af5 0x26ec08e80a51955 0x14ec15440858096)) (q (w 0x128456c839681db 0x44e1cf8b350e8a 0xe5c22f817f08a9 0x45634b86750d6a) (w 0x11d43bc878b02c9 0x4541bc8ad90e02 0x1a5c35986b5085e 0x19d422f86b4822b))) (q (q (w 0xb6400741178d2e 0x4e0ea80128243 0x55a0a6ca551045 0xa8c1a141578596) (w 0x89c3f641658666 0xb2c0e182e882d7 0x68e2788a3d085a 0x208a0b5c16b102d)) (q (w 0x208440b86d5010e 0x5ac410408782d6 0x157c313859e82d7 0x107c26541b18b7e) (w 0x329c5ef81d083df 0x806043831a83a3 0x221a113c2071171 0x44c1cf811706f2))))) (q (q (q (q (w 0x8ae0038820822f 0x3072048c81d0122 0x2d412683130bd2 0xb6c4378d310cd6) (w 0x2a440b83990122 0x11c1cb4233902a 0x1acc18c82890466 0x205c01b83130ca6)) (q (w 0x1172023c0910152 0xa2460a8047030a 0x127c2d886b30cae 0xc4c3298319038e) (w 0x2a440b8091006e 0x262a023c23300b2 0x6140bf833f022a 0x16c4023839b072a))) (q (q (w 0x194c32b81c7093e 0xdc18983191122 0x205c048856b0466 0x163201bc0590152) (w 0x5bc0d485950d32 0x45c1b9843104a2 0x2264152856b017e 0x2440e3837f15f2)) (q (w 0x2f7c42780bd0316 0x11e01b80590a46 0x1b1435986990351 0x151c0d685950f9a) (w 0xb4404982930dc6 0x2be444c856b008e 0x62c04881c706fe 0x6245ef884f017a)))) (q (q (q (w 0x11e01b80590a46 0x156c2ac86e917b9 0x71c1bf80470c9e 0x213c05e818b0122) (w 0x11e01b852317be 0x93c1c1862d07b1 0x16541168113027a 0x1d244fb82a50ea2)) (q (w 0x194c35987cd0cae 0x226457c8bc7182e 0x2442b58bdf0316 0x1b9c3968d290eba) (w 0x2f4023831105ee 0x148c01b8189109e 0x129415f409380b2 0x51434780b3080a))) (q (q (w 0x8f421180bf8992 0x132c44b8bb9001e 0x16fc2ae81ed03ee 0x24c1df83cf06fe) (w 0xa4417984e70ba6 0x11c5e38311182e 0x226405488170222 0x62c0b380b515f2)) (q (w 0x6245ef884f017a 0x11e04880370a46 0x174c11e80bf1971 0x305c14882f309ce) (w 0x1bac5e383111772 0x225c0e381ed03ee 0xefc1e7837f0aba 0x226405488170222))))))) (q (q (q (q (q (q (w 0x62c0b380b515f2 0x6245ef884f017a 0x16a404880370a46 0x125407e4093808e) (w 0x1f3438b8383023a 0x1acc37380750116 0x305c32982f705aa 0x27dc188873d0e92)) (q (w 0xa94048856b178e 0x2f40c58af91132 0x148c0c48bdf109e 0x11c04985b3006e) (w 0x1394297853480eb 0x140c47781450992 0x32e4332866b001e 0x160c0d583c10796))) (q (q (w 0x71c37185891482 0x16a404985b300ea 0x4441c88167008e 0x2a440b80910ad6) (w 0x2f40c580b50d5a 0xdc2918bdf109e 0x74201bc0071042 0x11ea023cc2716ee)) (q (w 0x124c1f04075819a 0x4e2048c01105ba 0x3cc150409381ea 0x2fe18d8830817b) (w 0x191a07ac18f102d 0x1a4c26940fd8602 0x4562ff85628227 0x1d7a08bc69104e1)))) (q (q (q (w 0x59c0af40e781ce 0x4f62af829c8273 0x3132014c02d0051 0x173439c415f9772) (w 0x6162ae83a882df 0x4da050c3590141 0x130c065413783ee 0x63e326832c8197)) (q (w 0x5d20d4c3630871 0x1a5c364417586aa 0x6b62e682468357 0xd020e8c66f0579) (w 0x7dc143422d88b6 0x16e1ae805a8467 0x4ca095cc630255 0x19f424c41338d06))) (q (q (w 0x26e048809a848f 0x5b203ac00900e9 0xc24202416d86f6 0x2f634380bc849b) (w 0x20e20abc03702ad 0x19d413a424f8b7a 0x99643082e684a3 0x208a138c68d1045)) (q (w 0x1aa441142758d4e 0xa1e344882284ef 0x208a144c6291045 0x14bc411429d8c66) (w 0xaa61c688228543 0x18d2155c38b1045 0x1afc29542bd8d7e 0xb6635f853285ab))))) (q (q (q (q (w 0x14d216ec6bf0d55 0x1c412d42e78d7e 0xbbe0bb82d885d3 0x8455c42f3895e) (w 0xbde1a788cd0082 0x23ba135c0d904d5 0x13f4477430f8a06 0xdb406c83e4865b)) (q (w 0xd0603581528667 0xd0e1ac82ed0fc1 0xbbe1a682ef0c81 0x3120e0c5650381) (w 0x9d421140c582ee 0x15743a0417784ee 0x171c11d826c869f 0x1f3c00a880e8477))) (q (q (w 0xdce2ec87aa86d3 0x22221c5c8450979 0x5762e3890d02ba 0x27c4418839901e9) (w 0x12f427f838b14b6 0x141c322438b8636 0x175c2fd438b8716 0xe3600c857b0aee)) (q (w 0xe7e07283990955 0x40e58281030919 0x13440c851111f9 0x1ffa1d4c31b01ea) (w 0xea407a80df1a02 0xf3e288815e8753 0x12dc23280e50205 0xea407a88190722)))) (q (q (q (w 0x207c1774103903a 0x40c40c84b70912 0x1434656410381ea 0x1a8c3528423116a) (w 0x40e07a81030cce 0x15e218bc0e5062d 0x71c1d286ef0aaa 0x13ec582848f0efe)) (q (w 0x232c266846701ca 0x139c18b86bd0bd2 0x40c28e88bd1a5e 0x3d423883910312) (w 0x208440e83a90f56 0x10ea081c8210636 0x301c44c43178606 0x3d460283630f56))) (q (q (w 0x1b4441081030636 0x301a081c0f50206 0x4be07a80e5025e 0xb4426484930109) (w 0x103c20181890252 0x1efc40e804b0636 0xc943d581c7102a 0x301c1808d010642)) (q (w 0xde41bb80f501ca 0x40c410812f06ea 0x1ffc02688188207 0x144412a8d0111fa) (w 0x40c18d80f501ca 0x25c3df41039042 0xdc3f640978fda 0x956387826a825f)))))) (q (q (q (q (q (w 0x40c168c0070fd9 0x17601b805c86eb 0x54a1bac3751041 0x197c13143778e3a) (w 0x54a131c7b710aa 0x205a06ac06d01aa 0x14a21d4c0a90a22 0x1e04149808b17d6)) (q (w 0x309c6538773119a 0x17a44e484828117 0x75c181825b052a 0x16dc12086eb074a) (w 0x20743bd83c3102a 0xc140078299198e 0x1efc05488170606 0x92458243e5825e))) (q (q (w 0x1bac1d2883307ca 0x1dec1e188150b6e 0x3c14c8cc7103a 0x4440978303060a) (w 0xf961c880a9102e 0xf940818b191041 0xa64182800f198e 0x4bc18180a9102e)) (q (w 0x2a41cc88168207 0x205c44c83988533 0xe621f2c1030152 0xfce05488170312) (w 0x1a1440e808b0979 0x208435a869b0ffe 0xf94603839b054a 0xfcc09784e70602)))) (q (q (q (w 0x2a440b85110206 0x59c219408b8206 0xc14007866d0116 0x2a440b812f0606) (w 0xea61d481028117 0xb1c41080510d69 0xa641cd8397059e 0x139c1f9808b0752)) (q (w 0x139c51f40518206 0x1b412d408b9042 0xadc54489430bd2 0x230404581fb09ce) (w 0xe6c14988868117 0xa6602888ae8207 0xea63368acf1181 0x7dc219838f1769))) (q (q (w 0x674285438f8abe 0x255408b87fe87cb 0x12441d2807d0f7e 0x1f651784e701b2) (w 0x28bc25c84e716d5 0xdd401b84650f56 0x224c20f881301ea 0x2f7c53386d287e7)) (q (w 0x1642e9807d06da 0x28bc4b3842f0d2e 0xdc1f987ab103a 0x1f640980f506ea) (w 0x92c2d080f70729 0x10b40d18bd681ef 0x2d546738a3d0d32 0xd220d1cc9309e2))))) (q (q (q (q (w 0x1c40a9424b8556 0x1c3c16640718a1e 0xd264a184e701ca 0xfd412d81c7049d) (w 0x12c1d2824118d6 0x100c0b682d6849f 0x22c19281c70cf2 0x19ec35682cd09ce)) (q (w 0x17a412780e504ce 0x22e133804d0692 0x9520b6c27905d1 0x93e1cc836d01b2) (w 0x95614b83590745 0x30c372872303d1 0x15cc5a0801f0aae 0xeac2db8c230af6))) (q (q (w 0x9e61d588328187 0x17216bc31b0f9d 0x20a02ec7ed0b72 0x234419342a98552) (w 0x8dc12542e981ae 0x6760ce824e8497 0x1fb2125c2710495 0x16dc13c424f8176)) (q (w 0xc9e072836a84f3 0x2f4c023434987be 0x12f40e18820808f 0x204c3df881d102e) (w 0x154c14386708387 0x2343b4436b8aa2 0x30445ef82f90042 0x17ac2f8889d0632)))) (q (q (q (w 0x1fb42dc81dd1326 0x70c25e881d08e2 0x11e02387fe8043 0x36c098807107a1) (w 0x130c0fa848f13c2 0x338a046c0df0956 0x2340a9833d0262 0x12ac24784c30482)) (q (w 0x23620880df03ea 0x204c40e80470979 0x11c69181c2808f 0x1efc41087ab0042) (w 0x155437c80188043 0x1adc2bd857509e6 0x3a45424047908e 0x12c0db811d0436))) (q (q (w 0x14419281c70312 0x2b5c60c88cc81b7 0xe5c59a8bdf0592 0x11c2f585f10736) (w 0x36c0c485b90152 0xc9c1928271038e 0x4440ec812f01ca 0x205c25e8051103a)) (q (w 0x11e01088130152 0x9d41d28d2d0599 0x3940fa88630af6 0xb34639828e81b7) (w 0x2d3c04184e700d6 0xd4404281410556 0x132407484931092 0x47416182c90436)))))))) (q (q (q (q (q (q (q (w 0x12c20181b70252 0x624028811107ce 0x71c138832901ca 0xe32042c4bd03f6) (w 0x1dbc3b687530ece 0x2a42a3807b0896 0xdaa03dc5b90312 0xe941dd857702ee)) (q (w 0x20fc03d84e7059a 0x1c7c19081f5010a 0x71c25e80db0bd2 0x16e40728051064a) (w 0x207405480370ff6 0xc942dc81c70462 0x394028881d064e 0xdc3fd8111015e))) (q (q (w 0x12f40c489e31062 0x1efc02380211062 0x249c37540219632 0x17444a588dd08b2) (w 0xc92023c4c300c2 0x86203dc3171662 0x4b43f640858d5e 0x4a61c9816481b7)) (q (w 0x4c60b5812d0f55 0x40c11781330a51 0x4a40f182a5124a 0x26440f380c700de) (w 0x74c17a8bd716ee 0x1c443b989931122 0x1bbc3c287630e5e 0x19ec423841b0f32)))) (q (q (q (w 0xe5c15283828207 0x126c29d851f0736 0x40c06380a5089a 0x1d8c3b487110e9a) (w 0x79c27988470492 0x194c18986511326 0x12e461380590d66 0x26442b983a508b2)) (q (w 0x4b423886b90fda 0xdc446640a58f56 0x31e5ef8b7701ee 0xd7400883d70475) (w 0x92437d87b30ffe 0x15c4063844f03ae 0x193c1888c7f038e 0x17c42f586b512ae))) (q (q (w 0x2943f680850892 0x15ca008c7ab025a 0x13ac32786990e0a 0x1ae435981e709e6) (w 0x1eac23880db1326 0x1cec0948150814b 0x2f7c3b9806f17ae 0x17ac124805912ae)) (q (w 0x29409687ed0be2 0x20541ae807e80df 0x71c037807f8ffe 0x4b43f689570622) (w 0x1abc230844e80df 0x11c409687ed00de 0x4c43d58011014a 0x86c42e826e8023))))) (q (q (q (q (w 0x53446380a303c6 0x74c448870d050e 0x75c4fb81c703ce 0x1fa02cc05908e2) (w 0x1acc3298311038e 0x11c40a405980b2 0xc444ab87ff06ba 0x75c02c856f13ee)) (q (w 0x1fb42db85ab0b52 0x4c400887ab025a 0x204c01084bd103a 0xd2409740119042) (w 0x205c02881110042 0x4640980110152 0x8b454684ef0185 0x2c6400840478756))) (q (q (w 0x1fb460f88208023 0x8440e801105e2 0x1be2f081ea80b3 0x1fe0978c1f0f4d) (w 0x2963d480370fd5 0x12dc1d8865d0919 0x309c10940a988ca 0x1032061cbdf194e)) (q (w 0xad2063c81704f2 0x24d441984e7074a 0x20206dc0c70b6e 0x132467c800f0216) (w 0x94c09581c703e2 0x200c028835501ce 0x31c07280db0f5e 0x3f402f82a88103)))) (q (q (q (w 0x2ebc12585ab02ea 0x13c4138830106aa 0x91202fc817063a 0x201c359898b0ca2) (w 0xdbc16382cf01fa 0x335c0c488990736 0x3940a680a90f56 0x13cc38288328153)) (q (w 0x1ae40f2869b0d32 0x16ac2f98cf90d66 0xf9c02f84710152 0x17cc03f80c30102) (w 0x207440980591042 0x2c640088021097a 0x8606c80768023 0x4202cc39105d1))) (q (q (w 0xd343fa40119512 0x208202fc0e901e6 0xfac02440778dba 0x1f12024c1dd0b72) (w 0x166096805909da 0x1e8c3d880e50565 0x1661c887ad00b2 0x132203fc35f0f7d)) (q (w 0x27a040c6710086 0xf24166409f8a06 0x204a054c0e50a1e 0x1dc00880c386ea) (w 0xbbc04f8640818f 0x4448880c6813f 0x36e36e87ee818f 0x1f143d18d230f79)))))) (q (q (q (q (q (w 0x860cd802081cf 0x3de3408af11441 0x11a010c3650041 0x11e40e85b7018e) (w 0x3f63e786dd0f81 0x24ac03d81490d79 0x72412d816d00da 0x238441887ef040e)) (q (w 0x230418f4103818e 0x7241af82b9004e 0x20fc3fd85d10566 0x9e06381030dba) (w 0x1b743fd80d70565 0xa7a033c0c700ce 0x9a40df806b00c6 0x17a458980e104b6))) (q (q (w 0x1fec02382b30392 0xf9c03381030dba 0x3f406388e1004e 0x9e00880f50456) (w 0x11e26a82f30951 0x42013c027102d 0x9e01380679532 0x3860898cc518e1)) (q (w 0x942013c027102d 0x3f6008881d05ea 0x1fb43d580371025 0x204c02883488207) (w 0x27c43d580c70206 0x108a089c19d0207 0x269c1374129865a 0x154c2d58903038e)))) (q (q (q (w 0x31c1f487ec8257 0x4a2098c1030226 0x3c066813100fa 0xeec1e1812b0072) (w 0xbc20983d5074a 0xdb408985d100c2 0x75c4f886750206 0x1efc0638011103a)) (q (w 0x441ba80be805f 0x27c4409403993e2 0x184238805c80c3 0xe7c02ec81d005e) (w 0xb74338407d818e 0x1a442a8841d083e 0xe94481857707a2 0x2c1416681c703f6))) (q (q (w 0x31c072832703ea 0x16e412483990d5a 0x1440178039103a 0x18400889f10f56) (w 0xe602e807d05b6 0x11c40ce83e7012d 0x234017881d0492 0xbe06383990072)) (q (w 0xbc00880f51025 0xe6033802f93e2 0x208202eca2f0021 0x3d440986dd0072) (w 0x205c01cc01108e2 0x1f6531881c80cf 0x174273808d0fd9 0x1ffc033807d018e))))) (q (q (q (q (w 0x1e453187fa80fb 0xe403e884b101e 0x1e63d5881d018e 0x412013c027005d) (w 0x1efc0ae83650472 0xddc28184230c4e 0xbc00884b9013e 0x31c0cd80d900e2)) (q (w 0xbc02680271032 0x1eac03c87ff0022 0x30d414a40278dba 0x140c05881470f42) (w 0xe1c03581530296 0xadc1d1838514a2 0xd6c01680d91612 0x19c3d580c70336))) (q (q (w 0x1243ff4027804e 0xd843f64049903a 0x36406383910092 0x111a024c067004e) (w 0xdbc19a82170156 0xffc2f887bf05c2 0x66c01c84e71286 0x20740178011009a)) (q (w 0x843df4079818e 0x115c03c80d518ea 0x19f42a982f50cb6 0x31c0cd80d900e2) (w 0x860088697103a 0x12e423286cb027d 0x66c3dd846d0fea 0xdbc447407181b2)))) (q (q (q (w 0x21541b282e10972 0x1c401082f50f9e 0x12402c87ff009a 0xe4017819b01b2) (w 0x19c008867d018e 0x8636e87ab004e 0x51c004800d0429 0x1ac0a9814b0a06)) (q (w 0xe8c1c28a51070e 0x19c06c8b09056e 0x31c0cd835b005a 0x1ffa004c7ab0042) (w 0x22a2006c81d14c6 0x31ac0c9819f00ae 0x2054025808b07ea 0x139c1668a07074a))) (q (q (w 0x1fb440c82b700ba 0x99c02685b9018e 0x34008881d005e 0x1fb2010c3910012) (w 0x36006802101ca 0x73427584f31119 0x33a40db861f00ba 0x894110829b03be)) (q (w 0xbc2dc804d001a 0x4433a8009103a 0x17c40d9400d8ffe 0x1a5c063894307fe) (w 0x8640e8011005e 0x1ffa013c9670021 0xdec19a404981fa 0x155c0758ce9045e))))))) (q (q (q (q (q (q (w 0x19d42bb81990cae 0x1e1a02bc011103a 0x15c0f48005035e 0x1a5c33a8039018e) (w 0x15e008802f103a 0xcdc04a801b023d 0x328c11782d3007a 0x20741338675018e)) (q (w 0x6e0018011005e 0x6c1bd834b0355 0x47a00dc0110cea 0x15dc00b803d803e) (w 0x1b4c02b801b0cae 0x4433a8697103a 0x1d0c399872b0ec6 0x23ec130401b8ed2))) (q (q (w 0x1d641ee801b0032 0x1d8c29c853b0ea6 0xe401385eb0da6 0x207402686970cea) (w 0x17427584f30022 0x14ec07b401b805e 0x15e0178011030e 0x16606480a70231)) (q (w 0x1c63f682b30f7d 0x39408c805f0fe1 0x1b4c29d8071016a 0x6c2db80270bd6) (w 0x31c02e84eb09e6 0xbc40e86970cea 0x2400680490022 0x5c08e400d8722)))) (q (q (q (w 0xf6400c818f1206 0x44017804d0072 0x240a00bc81d0b56 0x5c1d78041007a) (w 0x196c17d82fd0dd2 0x1d4c3ac805700b2 0xe437787630ee6 0x4402686970cea)) (q (w 0x13cc275881d0aa6 0x309c40e4017805e 0x6400b805c8033 0x20843ff8009001a) (w 0x5f412a400d80ce 0x146c10b854306de 0x5e01780c70022 0x34063840b0fd9))) (q (q (w 0xe8405a83408033 0x31c1a182a714a2 0x6c08b8c608037 0x6e004800d0f7e) (w 0x17ac04284610ec5 0x4434b8039103a 0x9e01784f309d6 0x442d586970d66)) (q (w 0x31fc0bc403d903a 0x482001c5530006 0x12cc01d806d021a 0x71c1ea811b04b6) (w 0x196c18a81710156 0x1e340518005016e 0x1a4c28b80030042 0x1ccc3ac826508ca))))) (q (q (q (q (w 0x95c3b187731032 0xadc1ac801717b2 0x31c2a986750b56 0x1ac42f885e907fe) (w 0x1a5c1c88329007a 0x2074008802f0012 0x3400c801b0f7e 0x1667a87ec8007)) (q (w 0x16e40ee80271781 0xa8c0ef4017903a 0x17c419588cd164e 0xffc43086790042) (w 0x77461480170d62 0xe4400185b9000a 0x19d440e800d0652 0x4434b8009005e))) (q (q (w 0x1b744108039102e 0x44173802e8007 0x1b443df40098006 0x2435680c2801b) (w 0x16ba001c0030022 0x169c08380750f42 0x26016835b0972 0x2dea008c56b0005)) (q (w 0x1fb400bc00301ca 0x1f543f340198f7e 0xf0449c85c10bd2 0xfdc001401b8006) (w 0xfd42818bba8043 0xa342d183d50846 0x16f4025818d0436 0x394232868f102a)))) (q (q (q (w 0xc2df855d03de 0x108c10d828c804f 0x20dc18785bd031a 0x16fc0f780270992) (w 0xc07281110aba 0x1a5c026801b0042 0x6e3ff8a8901ca 0x34c1d988ab001d)) (q (w 0xc34b83cd0412 0x331c0548c5e804f 0x34c1e6800f027a 0xbe00180e50766) (w 0x123c37581451971 0x168c3318661064a 0x16f40c6821b051a 0xf342ae85bf102a))) (q (q (w 0x9cc1f081a1029e 0x190c01386970732 0x6c544800301ca 0x2c1200cc0190fda) (w 0x6e001820901ca 0x1ea013c0510649 0x15742e1897d0406 0x24cc3de40398006)) (q (w 0xee07280390f82 0x29aa01ecb071025 0xec4098041980e 0xee00c87ed0042) (w 0x39408880390035 0xe607280388093 0xe43e085ad0f79 0x170c0a6859c8073)))))) (q (q (q (q (q (w 0x1efc00182870aba 0xe64321827307c2 0xc02480e50072 0xe401e84bc8073) (w 0x643f6803b0092 0xc66388c08033 0xc2df8a408073 0xf84234874a8077)) (q (w 0x5dc2ce88e90ce2 0x15742df814d03de 0x2082024c003050e 0xd400140198032) (w 0x1fb400c87ab006b 0x16645f832280af 0x17600183f70fd9 0xd8c101802500b1))) (q (q (w 0x37c2ae85c312fa 0xcec3e040598006 0x17c464881280bf 0xcec400405f80b2) (w 0x90c1c5405f80be 0x57c220828d0c4e 0x16fc3dc820d03f2 0x190c1b680590aba)) (q (w 0x17c00180df094e 0x6402b87ab00ba 0x239400740578fda 0x19bc182830307c2) (w 0x53402480cb0b3a 0xc143855d0b7e 0xc06f812280bb 0x1eac02b805c80bf)))) (q (q (q (w 0x6641080190fda 0xc05083590135 0x2354270842280af 0x24fc46980cd01fe) (w 0x59c1f0843307f6 0x15742df81ef077e 0x2402ec0030d22 0x1b60b982d880cf)) (q (w 0x24e426189730515 0x1c600185bf0782 0xa03ac5cf0005 0xef400140798782) (w 0x1f6101800280f7 0xa042c6090005 0x59c001408b8b9a 0x2562af8002811b))) (q (q (w 0xa04bc5610005 0x161c001409b8b12 0x2862c18002813f 0xa053c5810005) (w 0x15fc00140a98796 0x2de1e380028157 0xee205fc57d0005 0x441db40c38022)) (q (w 0x3261e28002818f 0xa065c5cb0005 0x83400140d383f2 0x3d6102800281d7) (w 0xa07bc1f30005 0x17f400140fd8b0a 0x41615680028207 0xa086c2c50005))))) (q (q (q (q (w 0x25f40014113936e 0x46644f8002822f 0xa08dc8830005 0x23c4001411d922a) (w 0x4861728002823f 0xa091c3310005 0x181c001412994b6 0x4c665c80028257)) (q (w 0xa09ec9710005 0x1004001413f9022 0x51e1ed80028283 0xa0a4c4350005) (w 0x374001414f928e 0x5460ad800281bb 0xa0a9c3ed0005 0x443a8405380a6))) (q (q (w 0x5761fd800282b7 0xa0afc8850005 0x12c400141658b7e 0x5b6698800282cf) (w 0xa0b8c8790005 0x1574001417390fa 0x5e6404800282eb 0xa0c7c8c30005)) (q (w 0x11ac0014193921e 0x50e0a180028333 0xa0cec6a10005 0x215c001419f92e6) (w 0x6a60d480028343 0xa012c0250005 0x5bc00141a5834a 0x6ae3dc800282df)))) (q (q (q (w 0xa07cc0f90005 0x137400141ad835a 0xae0158002835f 0xa0d9c9390005) (w 0xbfc00141a7834e 0x70e0e88002837f 0xa0c2c1850005 0x7dc00141c98516)) (q (w 0x7461198002839b 0xa0e9c4330005 0x82400141398272 0x7761d9800283b3) (w 0xa0efc1ff0005 0x4dc00141e383da 0x7962378002826f 0xa0f3c43f0005))) (q (q (w 0x49400140938126 0x7a61e68002824b 0xa0f5c37f0005 0x121c00141ed9486) (w 0x246048800283e3 0xa0d8c1b10005 0x1cc0014195832a 0x7be0f7800280e7)) (q (w 0xbda0f9c38f0005 0xd3c00140118022 0x7de1d4800283eb 0x2122001c91f0005) (w 0x674271800f01fe 0x16002801881ff 0x67605480eb01f9 0x3c26b80ad1091))))))))) (q (q (q (q (q (q (q (q (w 0x2ee421181f509c2 0x1a4403c81f1033e 0x5940ce81ef0602 0xf400640ad82ea) (w 0x1334211400d8f56 0x9cc1f088d30f2e 0x8423880e50732 0x1a440b2817503de)) (q (w 0x3601080ad001a 0x71401d862f0505 0x5d4069823f10f6 0x8601081650602) (w 0x3fc1f088d305b9 0x37c02f83570132 0x845dc800d03ea 0x1a440ba8165033a))) (q (q (w 0x208418080490602 0x1600c87ed000a 0x7ac006c1c71495 0x17a40af4019800a) (w 0x2084002800d12ce 0x3c0a681bc801b 0x62c2e381170146 0x4240f08bdf0f46)) (q (w 0x5c40f589f71492 0x86002800d02ea 0x13240a282a109c9 0x9dc281830f001e) (w 0x24a4010403b9772 0x2f7c2314021800a 0x8601087fe807b 0x1ab4010800d0979)))) (q (q (q (w 0x1260d782268043 0x36a04cc1930019 0x6bc3fa88e900a2 0x1344fb807d02ea) (w 0x29457b40ad838e 0x2643d5807d015a 0x1bac08d40a5801a 0x36e1fe81bb015b)) (q (w 0x36c47489f70fe9 0x1340e381af02ea 0x29404c80490ffe 0x245c0564049801a) (w 0x34c0d781750d1e 0x29426483ce814b 0x12409f80eb01a6 0x3418d800d0132))) (q (q (w 0xdc4188a890093 0x2c6401087b7000a 0x17a424b40218092 0x86c1ce40498366) (w 0x1efc0858815036e 0x29c0e381cd0dd6 0x15c348816503d6 0x15e0ba81d3127e)) (q (w 0xad204cc24d0261 0x3c28180d1049a 0x840248056814b 0x108c068830e80af) (w 0x5940f788d302ba 0x13241f0869102ea 0x126024802100ae 0x15e05480e30569))))) (q (q (q (q (w 0x2ca024c08d0091 0x2940858c7100da 0x2082036c30908ca 0x204c00280490fa2) (w 0x1843d58005006e 0xf82024c005006e 0x5d40d980a70132 0x1243d540618d22)) (q (w 0x3c18481a68093 0x81c0e986911772 0x1364251409982ea 0xc1c11f81cd02d2) (w 0x2660d780990242 0x7d4234814f0325 0x2c1c3f740a5835e 0x49436e80a50f76))) (q (q (w 0x843d58099035e 0x86024831b0092 0x1eac010803715ed 0x204c54480218092) (w 0x2c643d58005006e 0x3403380218042 0x57c1fe815c806f 0xb40d983e10093)) (q (w 0x33b418680210012 0x20840068005006e 0x12fc07d400985ce 0x41c23281cd095a) (w 0xdb4348805d03d6 0x2600680090042 0xde01080930121 0x130c0d984591079)))) (q (q (q (w 0x12202ec02100f2 0x1264b383e10bd2 0xdc18680210972 0x83c11f81b080cf) (w 0x24fc26d81ab0846 0x41c23284ad027a 0x7bc01b86910042 0x124048c16502ea)) (q (w 0xdc186805d00ce 0x340048821000a 0x6cc22c8a0e8013 0x3601080790986) (w 0x6ac21180ab0bcd 0x33452e848d0542 0x23a40e0827f0616 0x5dc1f084b908ca))) (q (q (w 0x5940f7859d0b3e 0xa1c0108175029a 0x2084002830d001a 0x83a006c0190012) (w 0x8e40c740198066 0x7cc030800e8067 0x21ec2ce817703a6 0x5940f7808d03d6)) (q (w 0x241438175029a 0x12e40484049801a 0x64038405d8042 0x167402e83e102e2) (w 0x5d40a6816510f6 0xc3401b82870042 0x240068049000a 0x22fa004c2d1000b)))))) (q (q (q (q (q (w 0x23a409e8009122e 0x5d425c868f08ca 0x3600281af0042 0x3400280070581) (w 0x454292828c801b 0xde0d786bc8033 0xdc28080190845 0x5d4042816503de)) (q (w 0x8402c805f000a 0x19409d400d801a 0x6606e848b0ee2 0x36002800d0635) (w 0x360068b190009 0x3400480a50009 0x2e415f8172800b 0x2634781750b8a))) (q (q (w 0x464006c03104b5 0x14c406284ac8043 0x2ec01e87b0806f 0x208454c88168093) (w 0x1243f94059800a 0x17603e81788093 0x1fba02fc6dd00b1 0x17c02c8087000e)) (q (w 0x5d408e405f800a 0x10dc004815080c3 0x46c042816501f2 0x260d7800502ea) (w 0x16402f80611032 0x272c4034065809a 0xe9435e800909ce 0x184032811b010a)))) (q (q (q (w 0x1640d7881700be 0x1440b4009800a 0xa1c14e803280b3 0x17e03d809a8067) (w 0x17a42788a3b152d 0x18607e80a1074a 0x204a032c0091511 0x19e0328005010e)) (q (w 0x205c0ba8061015d 0x12942ce4071800a 0x35c49181350c6e 0x1540d084c702ea) (w 0x8d400781850056 0x141b181a9004a 0xcc03885c700ba 0x2414385c700fa))) (q (q (w 0x2082015c06700ca 0x1440b87bf0346 0x1ffc01580651026 0xac0048b188057) (w 0x1436d89f10013 0xac00484bc8057 0x8604680208013 0x1b6a015c11f1625)) (q (w 0x33c0ee4033800a 0x78c04d4055860a 0x1b7c02c405d8192 0xdcc40980599042) (w 0x1640194065800a 0x140b584bc8067 0xac19040338066 0x204a015c30106a6))))) (q (q (q (q (w 0x19202cc8170cd2 0xce01980091a42 0x8043f740658dba 0xcc0328007800e) (w 0x27b407c4065800a 0x7d422b81af0236 0xcc0328817035e 0x2ee2002c0050012)) (q (w 0x1e40d2848f01ea 0xf43d54009837e 0x19604a84228067 0x19e04b81cd0331) (w 0x33ec28f82af14ed 0x1c607980bd197e 0x19dc12383b519b9 0x4a40a1407b800a))) (q (q (w 0x21e3358467010b 0x140c21180950109 0x2edc043848f0a1e 0xcc033408580f2) (w 0x19e41080850fda 0x1c2042c4690385 0x20641128015009a 0xe443df87ff0f56)) (q (w 0x5c07281e5000a 0xe0200bc06719ea 0x1d1c12e82910c3e 0x1b9c3748045030e) (w 0x33a4047816113ea 0x89400a8a6d1936 0x19dc2d988e7043a 0x82c02f4045800a)))) (q (q (q (w 0x205a02fc1df00ea 0xaec2034017802e 0x9a44398285020a 0x77c03a8153011a) (w 0xda033c421000a 0x139c08280830812 0x21cc13d806b10aa 0x96c09588eb0902)) (q (w 0x4e41d2811304d2 0x2c0ef8153011a 0x30414b8067000a 0x21cc20381048017) (w 0x108c134809b0bc6 0x1edc3fd800b074e 0xa5c0ef805f0dbe 0x1efa005c00500ea))) (q (q (w 0x1ffc01bc7ab008a 0xe4400588210fda 0x1fe43f6400b802e 0x2c4108b550ca6) (w 0x228c12a400b802e 0x9b4175823714a2 0x1d414b81df06b2 0x72c5c280c6808b)) (q (w 0x30ac49e81b903b6 0x1eac3df80c11506 0xf9c27887ed075a 0x2c00b8821008a) (w 0x2e4108017049e 0x32c0a4805d001d 0x8440074045811a 0x17602a866d012e))))))) (q (q (q (q (q (q (w 0x18202fc0550089 0x1d403e894f0cda 0x1ffc01f87be80c3 0x1eac002806100be) (w 0x7dc4a740618056 0xac407406780ea 0x17c03387cf007e 0x2c00280610f6e)) (q (w 0x67c0e4400b802e 0x1e426180d90282 0xfe40b80178196 0xfc4108a991511) (w 0x5b2005c9f10016 0xfe16d839901ca 0x130c03c80cb03cd 0x2e36e800a80bf))) (q (q (w 0x1ac439806304dd 0x77c12d80a904d2 0xbb4005808d02a6 0x4244104061800a) (w 0x19e3ff808b00c2 0x28405180570005 0xc4c2f4870d09ce 0x71c0f081cf145e)) (q (w 0x2c3db831112ce 0x22c0308a4d00ce 0x24a413640618fda 0xce41b785a10436) (w 0x22c0cd83650ffe 0x1843f6806785da 0x77c045802080c3 0x1c600582970043)))) (q (q (q (w 0x1fcc03880670091 0xda024c0611096 0xde3f687ff0722 0x27d4362829308ed) (w 0x18845368c9b044a 0xda43e7821d11ce 0xdc41f880f0f6e 0x14005858b0fda)) (q (w 0x12d400040378092 0x1ffc02687bf1032 0x2c2c581110722 0x2332026c0050cfa) (w 0x13ac279801d18de 0x1b141be837b0c3e 0x29b411280150002 0x212c41a88050f8a))) (q (q (w 0xe442c587ed009a 0x444024867d0016 0x636e8005006e 0x14c08b866d05c5) (w 0xf4c3fa80e1001e 0x2c1f187fb0fe2 0xd6417681670cfa 0x27200ec0050116)) (q (w 0x7b40548063057a 0x77c0a9810d011a 0x1f443d54037800a 0xbb401480371042) (w 0xb400e83590116 0x8200ec0010016 0x212c3f987b1007a 0x2c016801d05da))))) (q (q (q (q (w 0x137c059401d8002 0x1b40858c7100ca 0xad400780b7127e 0x1a4c23283e300ae) (w 0x14540bd4021800a 0x138c26d8a510106 0x96c16e88a300d6 0x7340ca8123026e)) (q (w 0x82014c097060e 0x86005805716fe 0x119404682b70051 0x1b400740298d26) (w 0x11c032848503a6 0xa4010850f0a06 0x2341f184650d26 0x2062010c0050016))) (q (q (w 0x12c4a4402980f6 0x2aec014883f10aa 0x1eac002800b0722 0xc3c04180b502aa) (w 0x27c211806b074a 0x4840918137051e 0x8f404b8307039a 0x23415b832900ae)) (q (w 0x2052014c00b0992 0x23ec03d402d8016 0xb4002881907ae 0x19f41c8869710c2) (w 0x4201bc0050652 0x14643108181088a 0x30c445e8b830ba6 0x34b402583d71292)))) (q (q (q (w 0x2c01b883f10aa 0x1eac00284e70cfa 0x162c3df80210052 0x14000801d0016) (w 0x4401988208023 0xf4c3fa40118fda 0x2062010c0050fe2 0xf4c131402999ba)) (q (w 0xe1c16a8029107e 0x66c15b83a306de 0xf8c610835b0222 0xd12014c0050016) (w 0x1dcc32c8cdd0ec2 0x13cc2f786210622 0x28bc4b3849509d6 0x19f43e1883703aa))) (q (q (w 0xce002800b0b16 0xf8c610835b065d 0x20fa01bc0050016 0x8401b800b0066) (w 0x2c1ad83e31842 0x40088029000a 0x1ed436e8817003a 0x6aa000ca890dba)) (q (w 0xe640fe401181ee 0x600089f0803b 0x1b02006c00d013d 0x4497811f029e) (w 0x32010c00100fe 0x2c017808d056e 0x2e000805d03b2 0x16d434b818d0f55)))))) (q (q (q (q (q (w 0x1ffc0058225005a 0x401a80050042 0x40158a8900ee 0x4bc005c8130003) (w 0xc008400d8f56 0x1f41924003801e 0xcec00d401181ca 0x3400580510022)) (q (w 0x3e2010c0010f56 0x20c4014c1af0a22 0x9a015c0010042 0x6c013c0e500fa) (w 0x43d5800d0056 0x1bc410f847c805b 0xde412c80ef001e 0x2e044d481c701d6))) (q (q (w 0x39458281e9024e 0x1eac3e785b30596 0xb40148001000a 0x1eac010802b004e) (w 0x6c0064021801a 0x1f414c87aa804f 0x9c014c00b001a 0x43c3e340278002)) (q (w 0x2062015c0050f86 0x2cd4076881501e2 0x394139802b13c6 0x31541cc84710cfa) (w 0x17d45fc8a2f0d2e 0x143d5858b12ce 0x1cc014800d004e 0x6a015c00b0042)))) (q (q (q (w 0x340c12f401b8002 0xb5c025801b0596 0xa42c5802b087a 0x84039800b00a2) (w 0x164002800d0f56 0x2ac247401b8002 0x144419286bd010a 0x4c2010c1af01ca)) (q (w 0x52404d80a90076 0x1efa014c0e50036 0x20418740098012 0xa421180bf08ce) (w 0x39403e808b02de 0x6c05b8177001a 0x139c00482b50f7e 0xe6c16382cf082e))) (q (q (w 0x39444c8bdf13c6 0x2c0288189004e 0x1440108821001a 0x262a004c00d0016) (w 0xa6002864f067e 0x32004c0090f55 0x4600580510022 0x11dc11482251315)) (q (w 0x2cd40bf88150096 0x1efc16589e314d6 0x6c01f80110b16 0x2c00680270012) (w 0x88c34a4009800a 0x193c34c81330d9e 0xf5c2d8867702b6 0x243d5400d800a))))) (q (q (q (q (w 0x444004c00b06e6 0x435682e68023 0xa2413a827c8037 0xc3c246800f0262) (w 0x119425c813d0202 0x17c1f1808d0086 0x2052013c0050012 0x4ca015c00900be)) (q (w 0xfc42a8844307de 0x54c0ef83a50142 0x16c4046808b03ae 0x1c32016c00507ae) (w 0xc4400f8b7502c6 0x1eec0ad86530626 0x16c41eb8519005a 0x11c433b88190056))) (q (q (w 0x6c0088005004e 0x4041878002803f 0x10c23284b9027a 0x14004801707c6) (w 0x24037844c8007 0x1ecc0f08940805b 0x30a019c01107ea 0x1d4c37d80330046)) (q (w 0xb41eb84790047 0xc40a85b1036a 0x5c23887ed0116 0x240028bf917be) (w 0x8c1eb83468007 0x6d410984790f7a 0xc3dd858b0f86 0xf8c2388bdf17f2)))) (q (q (q (w 0x240088005002e 0xe005801f0036 0x28bc27381fd1031 0x9c40c40178012) (w 0x1a5c0ad4017802e 0x1433b85b30a32 0x194428f854c8037 0x16cc33b815b001a)) (q (w 0x335400d800507ae 0x16cc01583d70a32 0xc00b80050cee 0x1fb41658012801b) (w 0x400285b31026 0x2406c8003001a 0x940d68cb08007 0x2400087ad0f82))) (q (q (w 0x1efa006c011000a 0x32c2009c009025a 0x2401281ad06c6 0xe240094017800a) (w 0x37c006847101ce 0x5c00880090006 0x36004800301be 0x34541eb81fd100d)) (q (w 0x1ad40e3804f09ce 0xa412c8b150b32 0x2ef41148223055e 0x1400480df119a) (w 0x11e403486fb0022 0x2fe45e981b514d6 0xb2c4f1818317be 0x142d98677005e)))))))) (q (q (q (q (q (w 0x2084001800d0016 0xe2006c2d10007 0x3406f80210a22 0x7b2001c0030012) (w 0x374098800f01ee 0xccc1cc826b08d2 0xc253836d0f82 0x2d72006c0090002)) (q (w 0xdb40f681ab0262 0x22c0048003094e 0x2406c800c8027 0xe642348018801b) (w 0xc1b6801d0666 0x92419480198012 0x34124832906ce 0x6e000800300e6))) (q (q (w 0x1534221851707c9 0x122c1d2845707e2 0xf5c001836d0922 0x12f200ec009000a) (w 0x20a400e84e7145e 0x209400d88011842 0x342d9807307c6 0x2400080031062)) (q (w 0x364001831b000a 0x18ac1c5400d8012 0x28d4407805b05be 0x1234273813113ee) (w 0x3d43f68bb90916 0x22c00981c701ee 0x2400184a706da 0xca41b380188027)))) (q (q (q (w 0x66000800300e6 0xd1c00183990039 0x162c3e180190f7a 0x11c403983e30026) (w 0xc6c00280110006 0x278c09b40118006 0x142c1b3817d032e 0xfc407484430276)) (q (w 0x15341eb8517093a 0x3433b87f10fea 0x1cc00885b30492 0x3740078b7d04e6) (w 0x115c24883a51166 0x24001836d0916 0x9f2009c0050002 0x6608181d10c72))) (q (q (w 0x6400285b302ad 0x24c400781310026 0x22cc06e87890922 0x44253800d06da) (w 0xc1cc80090006 0xcca006c00901b2 0x3406f8003010a 0x178404440038012)) (q (w 0xe540ac8015044a 0x3600282cb0b66 0x5aa008c003102d 0xc33f40138006) (w 0x4c00584bd002b 0x60018001000e 0xc2002c3e30009 0x64400440038006))))) (q (q (q (w 0x4e06b8008800f 0x22008c9cb0021 0x3484004401981aa 0x12cc00888188013) (w 0x108427387f70162 0x1c14280190296 0xa040a3825b0562 0x1400183a5001e)) (q (w 0x7a40468045013e 0x19bc331805d00aa 0x40ec8013064a 0x400980168007) (w 0x1ffa003c7bf000b 0x1c4f18bf9001a 0x20840058003002a 0x1efa003c0010012))) (w 0x2458c800b0082 0x1c00280030002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,Z1851,(R u120 Z2783 120)⟩,⟨(R u71 Z330 71),(R Z1072 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨Z523,(R u121 Z1265 121),Z2361,Z3382⟩,⟨Z765,(R Z1577 u29 29),(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4063 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u101 Z1901 101),Z2824⟩,⟨Z386,Z1129,Z2198,(R u121 Z3132 121)⟩,⟨Z575,(R (R Z1337 u94 94) u122 122),Z2392,Z3472⟩,⟨(R u78 Z800 78),(R u128 Z1642 128),Z2643,Z3868⟩⟩,⟨⟨⟨Z156,Z4113,Z156,Z156⟩,Z961,Z1957,(R u128 (R u120 Z2903 120) 128)⟩,⟨Z456,Z1177,Z2262,Z3225⟩,⟨(R u78 Z626 78),Z1384,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u65 Z851 65),Z1752,Z2676,Z3984⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,Z999,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨(R u78 Z483 78),Z1219,(R u101 Z2320 101),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u7 Z722 7),Z1432,(R u121 Z2523 121),Z3663⟩,⟨Z881,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2736 101),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,Z1859,(R u120 Z2790 120)⟩,⟨(R u7 Z339 7),Z1089,(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨Z531,(R u121 Z1277 121),Z2367,Z3388⟩,⟨Z777,Z1586,(R Z2593 u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u37 Z1908 37),(R u120 Z2834 120)⟩,⟨(R u1 Z401 1),(R u7 Z1143 7),Z2217,(R u121 Z3143 121)⟩,⟨Z581,Z1341,(R Z2408 u39 39),Z3495⟩,⟨Z809,Z1724,Z2647,Z3943⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,Z970,Z2029,(R u57 Z2920 57)⟩,⟨(R u78 Z467 78),Z1187,(R Z2274 u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u78 Z696 78),Z1389,(R u128 Z2464 128),Z3609⟩,⟨Z865,Z1756,Z2683,Z3992⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4161,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1009,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨Z493,(R u120 Z1224 120),Z2330,Z3321⟩,⟨(R u71 Z736 71),(R Z1443 u124 124),(R Z2537 u97 97),Z3670⟩,⟨Z885,Z1819,Z2753,Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z912,Z1869,(R u120 Z2794 120)⟩,⟨(R u7 Z343 7),(R (R Z1102 u30 30) u150 150),(R Z2169 u122 122),(R u121 Z3040 121)⟩,⟨Z546,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u78 Z2374 78),Z3415⟩,⟨(R u78 Z785 78),Z1606,Z2613,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z943 u3 3),(R u37 Z1914 37),Z2843⟩,⟨(R u65 Z424 65),(R u71 Z1158 71),Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z591,(R (R Z1362 u28 28) u155 155),Z2421,Z3505⟩,⟨(R u1 Z821 1),Z1729,(R u60 Z2655 60),Z3951⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4141,(R Z164 u3 3),(R Z164 u3 3)⟩,Z982,(R u120 Z2054 120),(R u57 Z2924 57)⟩,⟨(R u78 Z473 78),Z1199,(R u37 Z2281 37),(R u128 Z3240 128)⟩,⟨(R (R u78 Z703 78) u94 94),Z1393,Z2488,Z3632⟩,⟨Z871,(R Z1761 u97 97),(R u120 Z2692 120),Z3998⟩⟩,⟨⟨(R u78 Z293 78),Z1020,Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨Z500,Z1229,Z2341,Z3325⟩,⟨(R u71 Z745 71),Z1558,Z2560,Z3696⟩,⟨Z892,(R (R Z1839 u44 44) u164 164),Z2770,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4057 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,Z916,(R u37 Z1885 37),Z2798⟩,⟨(R u71 Z365 71),Z1125,(R (R Z2191 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2383,Z3425⟩,⟨(R u78 Z795 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3824⟩⟩,⟨⟨⟨Z87,Z4107,Z87,Z87⟩,Z950,(R u101 Z1937 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨Z444,(R u71 Z1169 71),Z2253,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z595,(R (R Z1366 u28 28) u155 155),Z2437,Z3525⟩,⟨(R u65 Z843 65),(R Z1737 u33 33),(R u60 Z2662 60),Z3980⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨(R u78 Z479 78),Z1209,(R u101 Z2311 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u7 Z713 7),Z1425,(R u57 Z2499 57),Z3645⟩,⟨Z877,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2710 37),Z4002⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1049 u5 5) u29 29),Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z514 u3 3),(R u57 Z1245 57),(R Z2353 u14 14),Z3352⟩,⟨(R u71 Z751 71),Z1563,(R (R Z2566 u58 58) u178 178),Z3742⟩,⟨Z899,(R (R Z1844 u44 44) u164 164),(R Z2776 u56 56),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,Z1853,Z2784⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1073 u69 69) u93 93),Z2145,(R u57 Z3013 57)⟩,⟨Z525,(R u121 Z1270 121),(R u78 Z2362 78),Z3384⟩,⟨Z768,(R Z1579 u29 29),(R Z2589 u122 122),Z3753⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4064 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2829 u39 39) u56 56)⟩,⟨Z387,(R u7 Z1135 7),Z2201,(R u121 Z3136 121)⟩,⟨Z576,(R Z1338 u122 122),Z2401,Z3488⟩,⟨Z801,(R Z1653 u94 94),Z2644,Z3940⟩⟩,⟨⟨⟨Z157,Z4132,Z157,Z157⟩,(R Z964 u67 67),Z2011,(R u128 (R u120 Z2905 120) 128)⟩,⟨Z460,Z1182,Z2264,Z3226⟩,⟨(R u78 Z629 78),Z1385,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u65 Z853 65),Z1753,Z2677,Z3987⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4156,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1000,(R Z2086 u33 33),(R u121 Z2938 121)⟩,⟨(R u78 Z484 78),Z1220,(R u101 Z2322 101),Z3317⟩,⟨(R u7 Z723 7),Z1434,(R u121 Z2525 121),Z3665⟩,⟨Z882,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2742 101),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,Z1865,(R u120 Z2791 120)⟩,⟨(R u7 Z340 7),(R (R Z1097 u30 30) u150 150),(R Z2166 u122 122),(R u121 Z3037 121)⟩,⟨Z535,(R Z1282 u93 93),(R u78 Z2368 78),Z3390⟩,⟨Z778,Z1597,Z2594,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u37 Z1910 37),(R u120 Z2836 120)⟩,⟨(R u1 Z402 1),(R u7 Z1146 7),Z2218,(R Z3155 u93 93)⟩,⟨Z582,Z1353,Z2414,Z3496⟩,⟨Z811,Z1726,(R u60 Z2649 60),(R (R Z3944 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,Z971,(R (R Z2034 u39 39) u56 56),(R u57 Z2921 57)⟩,⟨Z469,Z1193,(R Z2275 u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R u78 Z699 78) u94 94),Z1390,(R u128 Z2475 128),Z3610⟩,⟨Z866,Z1758,(R u120 Z2685 120),Z3993⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4167,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1017,(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨Z496,Z1225,Z2332,Z3322⟩,⟨(R u71 Z739 71),(R Z1445 u124 124),Z2541,Z3689⟩,⟨Z887,Z1822,Z2758,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4050 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,Z913,Z1870,(R u120 Z2795 120)⟩,⟨(R u7 Z344 7),Z1121,Z2170,(R u121 Z3041 121)⟩,⟨Z547,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u78 Z2375 78),Z3417⟩,⟨(R u78 Z787 78),Z1614,(R Z2615 u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u37 Z1915 37),Z2850⟩,⟨Z436,(R u71 Z1161 71),Z2222,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z592,(R (R Z1363 u28 28) u155 155),(R Z2432 u103 103),Z3506⟩,⟨(R u1 Z825 1),Z1732,(R u60 Z2656 60),Z3953⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,Z983,(R u120 Z2056 120),(R u57 Z2925 57)⟩,⟨Z476,(R Z1204 u56 56),(R u101 Z2304 101),Z3263⟩,⟨(R (R u78 Z704 78) u94 94),Z1421,(R u57 Z2490 57),Z3635⟩,⟨Z873,(R Z1763 u97 97),Z2700,Z3999⟩⟩,⟨⟨(R Z296 u69 69),Z1021,Z2122,Z2999⟩,⟨Z503,Z1235,Z2343,Z3327⟩,⟨(R u71 Z746 71),Z1559,(R (R Z2562 u58 58) u178 178),Z3699⟩,⟨Z894,(R (R Z1840 u44 44) u164 164),Z2771,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4058 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,Z917,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2799⟩,⟨(R u71 Z366 71),(R Z1126 u94 94),(R (R Z2193 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1316,Z2385,Z3427⟩,⟨(R u78 Z796 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2620 u179 179),Z3825⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,Z952,(R u101 Z1938 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z450,(R u71 Z1171 71),Z2256,(R u128 Z3186 128)⟩,⟨Z596,Z1368,Z2439,Z3545⟩,⟨(R u65 Z845 65),Z1749,Z2663,Z3981⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z480,(R u120 Z1212 120),(R u101 Z2313 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u7 Z714 7),Z1426,(R u57 Z2503 57),Z3647⟩,⟨Z878,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2712 37),Z4005⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1050,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z515 u3 3),(R u57 Z1250 57),(R Z2354 u14 14),Z3353⟩,⟨Z754,Z1571,(R (R Z2567 u58 58) u178 178),Z3743⟩,⟨Z901,Z1846,(R Z2777 u56 56),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,Z906,Z1854,Z2786⟩,⟨Z334,(R (R Z1075 u69 69) u93 93),Z2156,(R u57 Z3014 57)⟩,⟨Z526,(R u121 Z1271 121),(R u78 Z2365 78),Z3385⟩,⟨Z775,Z1584,(R Z2591 u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4067,(R u65 Z62 65),(R u65 Z62 65)⟩,Z926,(R u37 Z1906 37),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u1 Z389 1),(R u7 Z1137 7),Z2205,(R u121 Z3137 121)⟩,⟨Z577,(R (R Z1339 u94 94) u122 122),(R Z2404 u39 39),Z3489⟩,⟨Z802,Z1712,Z2645,Z3941⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R Z966 u67 67),Z2022,(R u120 Z2908 120)⟩,⟨(R Z461 u14 14),Z1183,Z2267,Z3231⟩,⟨(R u78 Z632 78),Z1386,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3557⟩,⟨Z859,Z1754,(R u120 Z2679 120),Z3990⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4157,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1002,(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨(R u78 Z485 78),(R u120 Z1221 120),Z2325,Z3318⟩,⟨(R u7 Z725 7),Z1437,(R u121 Z2529 121),Z3666⟩,⟨Z883,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2746 101),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,Z1867,(R u120 Z2792 120)⟩,⟨(R u7 Z341 7),(R (R Z1098 u30 30) u150 150),(R Z2167 u122 122),(R u121 Z3038 121)⟩,⟨Z538,Z1288,Z2372,Z3412⟩,⟨(R Z779 u14 14),Z1598,Z2600,Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4073,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z938 u3 3),(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨(R u65 Z415 65),(R u7 Z1148 7),Z2219,Z3158⟩,⟨Z588,Z1355,Z2415,Z3500⟩,⟨(R u1 Z814 1),Z1727,Z2650,Z3945⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4139,(R Z162 u3 3),(R Z162 u3 3)⟩,Z973,(R (R Z2035 u39 39) u56 56),(R u57 Z2922 57)⟩,⟨Z470,Z1194,Z2276,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u78 Z700 78),Z1391,(R u128 Z2478 128),Z3612⟩,⟨Z868,(R Z1759 u97 97),(R u120 Z2686 120),Z3994⟩⟩,⟨⟨(R u78 Z290 78),Z1018,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨Z497,(R u120 Z1226 120),Z2335,Z3323⟩,⟨(R u71 Z740 71),(R Z1446 u124 124),Z2548,Z3690⟩,⟨Z889,Z1825,Z2760,(R (R Z4018 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4053 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,Z914,(R u37 Z1875 37),Z2796⟩,⟨(R Z360 u136 136),(R Z1123 u94 94),Z2185,Z3105⟩,⟨Z548,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2376,Z3420⟩,⟨Z790,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2616 u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u101 Z1932 101),(R Z2858 u103 103)⟩,⟨Z440,(R u71 Z1163 71),Z2250,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z593,(R (R Z1364 u28 28) u155 155),(R Z2433 u103 103),Z3519⟩,⟨(R Z833 u145 145),(R Z1734 u33 33),Z2657,Z3954⟩⟩,⟨⟨⟨Z181,Z4145,Z181,Z181⟩,Z989,(R Z2059 u103 103),(R u57 Z2926 57)⟩,⟨(R u78 Z477 78),(R Z1205 u56 56),(R u101 Z2307 101),(R u128 (R u120 Z3292 120) 128)⟩,⟨Z705,Z1422,(R u57 Z2493 57),Z3641⟩,⟨Z875,Z1765,(R u37 Z2703 37),Z4000⟩⟩,⟨⟨(R u7 Z304 7),Z1022,Z2124,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z509,(R u57 Z1239 57),Z2346,Z3328⟩,⟨(R u71 Z748 71),Z1560,(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨Z895,(R (R Z1842 u44 44) u164 164),Z2773,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4059 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,Z919,(R u101 Z1891 101),Z2806⟩,⟨(R u71 Z367 71),(R Z1127 u94 94),(R (R Z2194 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1328,Z2388,Z3430⟩,⟨(R u78 Z797 78),(R u128 Z1639 128),Z2641,Z3854⟩⟩,⟨⟨⟨Z152,Z4109,Z152,Z152⟩,Z954,(R u101 Z1939 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z454,(R u71 Z1172 71),Z2258,(R (R Z3209 u94 94) u122 122)⟩,⟨Z597,Z1372,Z2444,Z3547⟩,⟨(R u65 Z847 65),Z1750,(R u60 Z2667 60),Z3982⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨Z481,Z1213,(R u101 Z2316 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u7 Z716 7),Z1428,(R u121 Z2516 121),Z3651⟩,⟨Z879,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2732 101),Z4008⟩⟩,⟨⟨(R u71 Z320 71),Z1056,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨(R Z519 u3 3),(R u57 Z1251 57),Z2356,Z3372⟩,⟨Z758,Z1572,Z2573,Z3745⟩,⟨Z902,Z1847,(R u120 Z2780 120),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4042,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z907,Z1857,Z2788⟩,⟨(R u7 Z336 7),Z1076,Z2158,(R u57 Z3015 57)⟩,⟨Z529,(R u121 Z1276 121),Z2366,Z3386⟩,⟨Z776,Z1585,(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,Z928,(R u37 Z1907 37),(R u120 Z2833 120)⟩,⟨(R u1 Z396 1),(R u7 Z1139 7),Z2214,(R u121 Z3142 121)⟩,⟨Z579,(R (R Z1340 u94 94) u122 122),(R Z2406 u39 39),Z3493⟩,⟨Z803,Z1723,Z2646,Z3942⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R Z969 u67 67),Z2026,(R u57 Z2919 57)⟩,⟨(R Z462 u14 14),Z1184,(R Z2270 u124 124),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z651 u69 69) u93 93),Z1388,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z864,Z1755,(R u120 Z2680 120),Z3991⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,Z1008,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨Z486,(R u120 Z1223 120),Z2329,Z3319⟩,⟨(R Z728 u143 143),(R Z1442 u124 124),(R u121 Z2532 121),Z3668⟩,⟨Z884,Z1818,Z2748,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4048,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z911,Z1868,(R u120 Z2793 120)⟩,⟨(R u7 Z342 7),(R (R Z1100 u30 30) u150 150),(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨(R Z545 u67 67),Z1296,(R u78 Z2373 78),Z3413⟩,⟨(R Z780 u14 14),(R Z1603 u93 93),Z2606,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u3 3),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨(R u65 Z422 65),(R u7 Z1149 7),Z2220,Z3166⟩,⟨Z589,Z1358,Z2420,Z3501⟩,⟨(R u1 Z819 1),Z1728,Z2651,Z3948⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4140,(R Z163 u3 3),(R Z163 u3 3)⟩,Z976,(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨(R u78 Z472 78),Z1196,(R u37 Z2278 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R u78 Z701 78) u94 94),Z1392,Z2483,Z3613⟩,⟨Z869,(R Z1760 u97 97),Z2689,Z3997⟩⟩,⟨⟨(R u78 Z291 78),Z1019,(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z499,(R u120 Z1227 120),Z2340,Z3324⟩,⟨(R u71 Z742 71),Z1553,Z2554,Z3691⟩,⟨Z891,Z1831,Z2762,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4056 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u37 Z1876 37),Z2797⟩,⟨(R u71 Z361 71),(R Z1124 u94 94),Z2188,(R u57 Z3106 57)⟩,⟨Z557,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2382,Z3424⟩,⟨Z791,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2618 u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4106,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 Z1936 101),(R u120 Z2889 120)⟩,⟨Z443,(R u71 Z1167 71),Z2251,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z594,(R (R Z1365 u28 28) u155 155),Z2435,Z3524⟩,⟨(R u65 Z840 65),(R Z1735 u33 33),(R u60 Z2661 60),Z3958⟩⟩,⟨⟨⟨Z182,Z4146,Z182,Z182⟩,(R (R Z991 u28 28) u148 148),Z2064,(R u57 Z2927 57)⟩,⟨(R u78 Z478 78),(R Z1206 u56 56),(R u101 Z2310 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u7 Z710 7),Z1423,(R u57 Z2497 57),Z3644⟩,⟨Z876,Z1773,(R u37 Z2706 37),(R (R Z4001 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1047 u5 5) u29 29),Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z512,(R u57 Z1244 57),(R Z2351 u14 14),Z3351⟩,⟨(R u71 Z749 71),Z1562,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨Z897,(R (R Z1843 u44 44) u164 164),(R Z2774 u56 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4060 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R u101 Z1892 101),Z2817⟩,⟨(R u71 Z368 71),(R Z1128 u94 94),(R (R Z2195 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1336 u94 94) u122 122),Z2389,Z3469⟩,⟨(R u78 Z798 78),(R u128 Z1641 128),Z2642,Z3866⟩⟩,⟨⟨⟨Z155,Z4112,Z155,Z155⟩,Z958,(R u101 Z1941 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z455,(R u71 Z1174 71),Z2260,Z3211⟩,⟨Z598,Z1378,Z2450,Z3548⟩,⟨(R u65 Z849 65),Z1751,(R u120 Z2674 120),(R (R Z3983 u29 29) u93 93)⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨Z482,(R u120 Z1215 120),(R u101 Z2317 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u7 Z720 7),Z1431,(R u121 Z2519 121),Z3661⟩,⟨Z880,Z1799,(R u101 Z2734 101),Z4009⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1070 u69 69) u93 93),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z522,(R Z1256 u29 29),(R u78 Z2359 78),Z3373⟩,⟨Z764,(R Z1574 u29 29),Z2586,Z3746⟩,⟨Z903,Z1848,(R u120 Z2781 120),(R (R Z4034 u29 29) u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
