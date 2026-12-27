import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2285153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564659515436) (lf 57349) (lf 57349)) (lf 3837174995301750325284) (lf 468418346611146760) (lf 132507192090855)) (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 1450033) (lf 132505178579089) (lf 1153061708313116862)) (node (lf 7896026205551422750854) (lf 35737953558553) (lf 1826911) (lf 3309887)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 131407143297191) (lf 14362402902))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 10994736881380184383522) (lf 876611) (lf 508967238012370992)) (node (node (lf 3288473609) (lf 688207) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 50583239802948) (lf 3285391)) (node (lf 1269787) (lf 4501284809600976371738) (lf 140202699612375) (lf 3211601)) (node (lf 123708011454617) (lf 292768064666468384) (lf 8121098345) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 216197523944275980) (lf 5436448781) (lf 1007715)) (node (node (lf 5570224147) (lf 15435874388) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 123709622509769) (lf 3277079)) (node (lf 14832345243) (lf 35738356211759) (lf 141302345490593) (lf 3285391)) (node (lf 3020234789) (lf 811075) (lf 128108541313192) (lf 12483526714))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 909391) (lf 999516)) (node (node (lf 47830836387863) (lf 16107110512) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680295) (lf 14967087323) (lf 3326247)) (node (lf 10805829783) (lf 106115691405495) (lf 6980124740) (lf 12482723847)) (node (lf 100616656707747) (lf 98530627489893313900199942) (lf 131957301805228) (lf 102265856147496)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543371820) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3837174995301750308872) (lf 128107668971721) (lf 140203907735727)) (node (node (lf 1433745) (lf 1597560) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 132506252353681) (lf 141304358772929)) (node (lf 30788473266198) (lf 66524279136281) (lf 53332690001951) (lf 3227973)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 127558852591782) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 12214501430) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 1679555) (lf 132507191877809)) (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 97318524526761) (lf 52232641372183) (lf 3178761)) (node (lf 102815008792731) (lf 104466155389082) (lf 53332690051105) (lf 3227987)) (node (lf 1335331) (lf 141300197744801) (lf 8121032745) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125901) (lf 14832771277) (lf 811059)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 123159866687688) (lf 3244315)) (node (lf 1302559) (lf 69823350956063) (lf 9445746397716005191888) (lf 3187075)) (node (lf 1368103) (lf 5167980613) (lf 7449960491) (lf 13423050824))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431853606) (lf 1958095) (lf 2089087)) (node (lf 84023517438318590189256710) (lf 279253966913945638) (lf 1810525) (lf 3326251)) (node (lf 14966579355) (lf 106115691372719) (lf 6979878948) (lf 548871)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 62129856929839) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (lf 127554691580040) (lf 8560226109437932765320) (lf 9372026984762365821102)) (node (node (lf 1433759) (lf 13893173320) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 5704933395) (lf 141304291655872)) (node (lf 10805780631) (lf 66524279021593) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 88521223381137) (lf 35738356260913) (lf 8121032807) (lf 1106040))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 1925327) (lf 141303419314385)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 132503030849705) (lf 51682885550102) (lf 3178765)) (node (lf 102815008776339) (lf 4094124077) (lf 53332622835744) (lf 3277149)) (node (lf 3422871587) (lf 140750441922720) (lf 62129453998121) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 129753983303820) (lf 13758931085) (lf 1007723)) (node (node (lf 1253509) (lf 139652339056726) (lf 1253509) (lf 1253509)) (lf 8855301943827363070096) (lf 1794139) (lf 3211553)) (node (lf 6375612447) (lf 69823216705583) (lf 9445746397715736690848) (lf 1277959)) (node (lf 56628003282983) (lf 5704884293) (lf 15906726059) (lf 14362574934))) (node (node (node (lf 112711552835717) (lf 1695939) (lf 112711552835717) (lf 112711552835717)) (lf 16040468655) (lf 62127843385361) (lf 69827176546366)) (node (lf 100615985504407) (lf 105015642742935) (lf 6510321749) (lf 3178813)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 56631493189671) (lf 13422362631)) (node (lf 6715398561535624495238) (lf 44535120453701) (lf 69826438324327) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 139649520484396) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 647245) (lf 62129789796432)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 51132995625029) (lf 3195139)) (node (lf 119307817394327) (lf 33539064487979) (lf 140202833862875) (lf 3260747)) (node (lf 123705863938193) (lf 35738221944865) (lf 62129454243913) (lf 92369177608216))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 1053962173398220994) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 122060287959190) (lf 3260687)) (node (lf 981886983952621714) (lf 35738356244535) (lf 123710025212065) (lf 3318163)) (node (lf 24741763391523) (lf 1597507) (lf 128108608430249) (lf 139648178307096))) (node (node (node (lf 110511187435657) (lf 13893107776) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 1695823) (lf 8523833435)) (node (node (lf 17044108140563) (lf 139653010145376) (lf 17044108140563) (lf 17044108140563)) (lf 3959840803) (lf 6241869851) (lf 3227941)) (node (lf 6375596055) (lf 96111964126363120197550110) (lf 811043) (lf 11543085063)) (node (lf 88858040197222780681601030) (lf 109964384813188) (lf 132507057627309) (lf 1278072))) (node (node (node (lf 385041) (lf 14362894422) (lf 385041) (lf 385041)) (lf 12819226791) (lf 101553901350691461298487312) (lf 140203773386943)) (node (lf 118209782145171) (lf 12282282134) (lf 123709890977949) (lf 3309885)) (node (lf 53330676293663) (lf 140200551866543) (lf 468430992672604198) (lf 1695879)) (node (lf 1384489) (lf 44535120437257) (lf 110621361578709332567834702) (lf 11275272232))))) (node (node (node (node (node (lf 155655) (lf 11543273516) (lf 155655) (lf 155655)) (lf 3837138962656239321096) (lf 128107668906183) (lf 140203907735787)) (node (node (lf 9961593105864873607174) (lf 16107044931) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941189365801) (lf 132506252353737) (lf 140203706269886)) (node (lf 1253401) (lf 66524816023607) (lf 53332690034775) (lf 3350935)) (node (lf 10625756950164884619280) (lf 9371810785588751548590) (lf 130857454854342) (lf 15033171975))) (node (node (node (lf 2483134469) (lf 109963377180726) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318601250) (lf 876635) (lf 62129386946608)) (node (node (lf 5435957257) (lf 1695828) (lf 5435957257) (lf 5435957257)) (lf 91880723694654925561987088) (lf 6174711876) (lf 3293443)) (node (lf 32437673615379) (lf 105015911211163) (lf 9371950412022486253726) (lf 3244369)) (node (lf 123708011454609) (lf 292768064398032928) (lf 7584161865) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 12482936890) (lf 22541666164741) (lf 22541666164741)) (lf 270242368941539340) (lf 6241755205) (lf 1007699)) (node (node (lf 369322658980085779) (lf 16107044948) (lf 369322658980085779) (lf 369322658980085779)) (lf 132504104607913) (lf 123709622509721) (lf 3326231)) (node (lf 10805813389) (lf 35738356211743) (lf 141302345474265) (lf 3309935)) (node (lf 2751766533) (lf 1614019) (lf 1925227) (lf 12886179904))) (node (node (node (lf 7379454317793297612932) (lf 131954281152576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 1712335) (lf 999484)) (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 34638307680279) (lf 14832853147) (lf 3195179)) (node (lf 12819112095) (lf 106115691405487) (lf 6980124708) (lf 12483354682)) (node (lf 127004935774371) (lf 98531217785703672605851654) (lf 1957999) (lf 105564391079976)))) (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 96768366002312) (lf 128107668906121) (lf 140203773485287)) (node (node (lf 1695889) (lf 17046683715) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 8265082710607389065360) (lf 141303419248833)) (node (lf 30788003479560) (lf 35737953443865) (lf 69825498701855) (lf 3293509)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 130857387475110) (lf 16107044871))) (node (node (node (lf 1155205) (lf 117659958689846) (lf 1155205) (lf 1155205)) (lf 129204227498147) (lf 1794253) (lf 141303419347177)) (node (node (lf 9731940489) (lf 15034081376) (lf 9731940489) (lf 9731940489)) (lf 106114751783085) (lf 51682885648454) (lf 3211529)) (node (lf 120407194837147) (lf 12550750362) (lf 53332555735073) (lf 3342675)) (node (lf 2617548835) (lf 141300197630113) (lf 7047028777) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 96768634470540) (lf 15906513101) (lf 679987)) (node (node (lf 1253523) (lf 126458199326806) (lf 1253523) (lf 1253523)) (lf 8855301943827497320616) (lf 123159866687640) (lf 3277083)) (node (lf 2214846491) (lf 34638576148527) (lf 8302034753247350751392) (lf 3219847)) (node (lf 30239321546787) (lf 5704851525) (lf 7181459499) (lf 1278031))) (node (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 11879702699) (lf 1712209) (lf 69827243663423)) (node (lf 84023517546408279781031942) (lf 279253966913945622) (lf 53332555817045) (lf 3178801)) (node (lf 12819095703) (lf 106115691372703) (lf 1892455) (lf 1597447)) (node (lf 100617059360931) (lf 8486430125394151096454) (lf 69826572574823) (lf 11274936360)))) (node (node (node (node (lf 1204359) (lf 126455380754476) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 8560262138234951729288) (lf 9372022478413690945710)) (node (node (lf 1695903) (lf 13422461000) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 6107619411) (lf 141303352131776)) (node (lf 10268893321) (lf 1531963) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 106113677893785) (lf 35738356260897) (lf 7047274569) (lf 17046683655))) (node (node (node (lf 188423) (lf 12214796342) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 1794243) (lf 141303419314353)) (node (node (lf 14026940553) (lf 16107823216) (lf 14026940553) (lf 14026940553)) (lf 132504104607919) (lf 122610110881991) (lf 3162383)) (node (lf 120409073901723) (lf 4362575917) (lf 53332488618016) (lf 3211615)) (node (lf 3615787041520735256611) (lf 1153027620231053472) (lf 66527500509225) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 129754184654988) (lf 15906611405) (lf 1007707)) (node (node (lf 1286277) (lf 126458870415456) (lf 1286277) (lf 1286277)) (lf 3959873587) (lf 6376104027) (lf 3244321)) (node (lf 2080595991) (lf 69823216705567) (lf 9445746396616225063072) (lf 1278087)) (node (lf 56628540153895) (lf 5704818693) (lf 16040943787) (lf 15033663584))) (node (node (node (lf 112711552966797) (lf 688195) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 62128917192721) (lf 69827176415294)) (node (lf 118208171548823) (lf 104465886920854) (lf 6510321741) (lf 3195197)) (node (lf 1318945) (lf 105015911309487) (lf 61029808136231) (lf 13422878792)) (node (lf 8486285992611741450374) (lf 57729259987013) (lf 61030076833839) (lf 123156577386536)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 876621) (lf 62129789796400)) (node (node (lf 2214731789) (lf 131954818023496) (lf 2214731789) (lf 2214731789)) (lf 35737416572945) (lf 50583239802948) (lf 3219847)) (node (lf 10805780617) (lf 4501284810151336230954) (lf 140202833862871) (lf 3293515)) (node (lf 123708011454621) (lf 2398355985748246003744) (lf 66527500755017) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 33538124898341) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 17047347326) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 118761685827734) (lf 3293455)) (node (lf 10805813403) (lf 35738356244527) (lf 141302345490649) (lf 3342687)) (node (lf 2751766563) (lf 565315) (lf 132506789159081) (lf 11275567144))) (node (node (node (lf 110512261177481) (lf 12885590080) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 663631) (lf 8523833403)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 6376087635) (lf 3309861)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 6913024035) (lf 11543830572)) (node (lf 88859811084653856798556166) (lf 112163408068740) (lf 131957302051020) (lf 17046929534))) (node (node (node (lf 647185) (lf 15033172035) (lf 647185) (lf 647185)) (lf 16040452263) (lf 123709085556937) (lf 140754603065566)) (node (lf 118209782210711) (lf 104465886920854) (lf 123709890863261) (lf 3326269)) (node (lf 35736342700049) (lf 140200551866527) (lf 495453140528185382) (lf 688135)) (node (lf 22542605918217) (lf 468418346611163204) (lf 110620845065368920025317422) (lf 139649252048936))))) (node (node (node (node (node (lf 286727) (lf 13087637548) (lf 286727) (lf 286727)) (lf 3837174991453258285064) (lf 119310502125705) (lf 140203907735783)) (node (node (lf 1187975) (lf 16107724912) (lf 1187975) (lf 1187975)) (lf 35737416622125) (lf 123709085524113) (lf 141304358904033)) (node (lf 18143619768329) (lf 31339772715033) (lf 69825498701915) (lf 3178821)) (node (lf 10625756967207516225552) (lf 9371810785588751548574) (lf 130857454854310) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 12214460470) (lf 4630814725) (lf 4630814725)) (lf 96218878664867) (lf 12175328519692063703106) (lf 141303419363565)) (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 91882494582086001678942224) (lf 1761367) (lf 3326211)) (node (lf 1270064574955216914) (lf 12752216234) (lf 1843297) (lf 3260753)) (node (lf 8265006124671624773776) (lf 292766964886405152) (lf 7584161833) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 270242368941490188) (lf 6241755149) (lf 1007667)) (node (node (lf 1237139) (lf 983124) (lf 1237139) (lf 1237139)) (lf 132503030800529) (lf 119311441666201) (lf 3162395)) (node (lf 14832345229) (lf 69823350956087) (lf 141302345441489) (lf 3342703)) (node (lf 3020201989) (lf 1630403) (lf 7449960547) (lf 1278019))) (node (node (node (lf 1207006482650996740) (lf 12885884992) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449468967) (lf 1695943) (lf 8188035132)) (node (node (lf 47832446984211) (lf 17046683768) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 14967070875) (lf 3260715)) (node (lf 10671579287) (lf 106115691405471) (lf 57181181870116) (lf 12885426183)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 62129856929895) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 11543412780) (lf 1204357) (lf 1204357)) (lf 127555161366694) (lf 8560262142083443769540) (lf 140203773452463)) (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 5839167571) (lf 141304291786976)) (node (lf 252219172996694024) (lf 66524816023593) (lf 69825364451415) (lf 3211591)) (node (lf 123705863954585) (lf 1581121) (lf 1908841) (lf 16107233392))) (node (node (node (lf 1613957) (lf 123157516910646) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 1925325) (lf 132507057856689)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 132503030849709) (lf 51682885648406) (lf 3227913)) (node (lf 102814874558611) (lf 35738222026797) (lf 53332622934096) (lf 3178845)) (node (lf 2885984291) (lf 106115624206496) (lf 66528037642313) (lf 10201235480))) (node (node (node (lf 79791760533807327459983364) (lf 12483231802) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129754184655018) (lf 14832738501) (lf 67076786634802)) (node (node (lf 1286291) (lf 131955757547606) (lf 1286291) (lf 1286291)) (lf 8855234388183685070992) (lf 119311374549144) (lf 3326235)) (node (lf 2214846487) (lf 34638576148511) (lf 9445746397716005191840) (lf 10200743943)) (node (lf 56627600613411) (lf 46734143692805) (lf 549499634860179498) (lf 1695900))) (node (node (node (lf 112711552868493) (lf 1695811) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 62128917192781) (lf 69826438225983)) (node (lf 100615582834835) (lf 252231819058266134) (lf 6510321755) (lf 3211569)) (node (lf 14966579351) (lf 140200686117047) (lf 61029942616135) (lf 1105987)) (node (lf 127005875298467) (lf 8486466157489704943750) (lf 62129856897071) (lf 13892911144)))) (node (node (node (node (lf 1335431) (lf 131952938975276) (lf 1335431) (lf 1335431)) (lf 127555161366664) (lf 8560262142083443769480) (lf 1974385)) (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 35737416605713) (lf 5839151123) (lf 3162371)) (node (lf 14563877015) (lf 34638710399027) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 123705863938201) (lf 35738356228129) (lf 7047274537) (lf 17046757502))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 1925315) (lf 9445818464107210014928)) (node (node (lf 11879587985) (lf 983119) (lf 11879587985) (lf 11879587985)) (lf 106114751766697) (lf 122060287959238) (lf 3211535)) (node (lf 120409073868947) (lf 1423172670715281452) (lf 123710025212113) (lf 3244383)) (node (lf 11476983971) (lf 1153027620231053472) (lf 132506789404873) (lf 131951596797976))) (node (node (node (lf 110512261111941) (lf 109964048269376) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 15906480269) (lf 1007675)) (node (node (lf 85772108710020) (lf 131956428636256) (lf 85772108710020) (lf 85772108710020)) (lf 3691405347) (lf 6241869907) (lf 3277089)) (node (lf 6375596059) (lf 69823216672815) (lf 843875) (lf 11274616839)) (node (lf 56628540137507) (lf 97926090784102505085681668) (lf 130857723322538) (lf 15436316774))) (node (node (node (lf 918820095555379332) (lf 1597524) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 101553310987325458780586000) (lf 69826371108926)) (node (lf 118209782161559) (lf 12752183462) (lf 6241820749) (lf 3244349)) (node (lf 35736342749209) (lf 105015911309471) (lf 495453140528414790) (lf 1695751)) (node (lf 8486322024707362447494) (lf 40136939708425) (lf 69826438324271) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 745551) (lf 508967238012370992)) (node (node (lf 5435957261) (lf 13422755912) (lf 5435957261) (lf 5435957261)) (lf 62126769446953) (lf 6174711890) (lf 3227907)) (node (lf 14563877001) (lf 4501284810151336230938) (lf 123710025162911) (lf 3342667)) (node (lf 106113677861009) (lf 292768064666533936) (lf 66527500754985) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 33538393350181) (lf 5436448837) (lf 9445818464106941382832)) (node (node (lf 1812127763) (lf 14362001492) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 999917878962077846) (lf 3326223)) (node (lf 88521223397517) (lf 35738356244511) (lf 123710025179297) (lf 3211631)) (node (lf 3020202019) (lf 581699) (lf 131957033582792) (lf 11544002604))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 647239) (lf 8255266875)) (node (node (lf 47830433718291) (lf 15436021862) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 8255168603) (lf 3211559)) (node (lf 3468267126628559306774) (lf 96114251527134608588390430) (lf 7181459491) (lf 12214255623)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 131957302050988) (lf 94569274638376))) (node (node (node (lf 385055) (lf 15033983072) (lf 385055) (lf 385055)) (lf 16040583343) (lf 132506252353741) (lf 140754603065534)) (node (lf 6715326495144419672198) (lf 104465886920854) (lf 123160135155916) (lf 3211583)) (node (lf 53328528744465) (lf 140200551833775) (lf 495452590436827174) (lf 1106004)) (node (lf 26940786663433) (lf 468414498119122952) (lf 110621361578709332567638062) (lf 100067101294636))))) (node (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (lf 3837174995301750325256) (lf 119310502109321) (lf 132507192058031)) (node (node (lf 1302673) (lf 983107) (lf 1302673) (lf 1302673)) (lf 62125695688749) (lf 132505178546321) (lf 141304358904001)) (node (lf 252219172996694024) (lf 66524279136297) (lf 69825498701911) (lf 3195205)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 15435874311))) (node (node (node (lf 1122437) (lf 13893025846) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 1695949) (lf 141303419363505)) (node (node (lf 5436088337) (lf 14362992726) (lf 5436088337) (lf 5436088337)) (lf 91882494649641645491191824) (lf 47834326425623) (lf 3350935)) (node (lf 1270064576834289691) (lf 12752216218) (lf 53332690051153) (lf 3342673)) (node (lf 8265006124671624741008) (lf 141300197744817) (lf 8121032777) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577771) (lf 14027432133) (lf 811091)) (node (node (lf 1269907) (lf 17046683732) (lf 1269907) (lf 1269907)) (lf 132504104607889) (lf 123709622395033) (lf 3195163)) (node (lf 990879889489084556) (lf 69823350956079) (lf 141302345441441) (lf 3252619)) (node (lf 10773096719422698307588) (lf 1613893) (lf 8255299691) (lf 1597596))) (node (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1827023) (lf 753724)) (node (lf 47832447049751) (lf 34638307581975) (lf 122060556427418) (lf 3309867)) (node (lf 12819095707) (lf 140200686117051) (lf 6577225764) (lf 12886007872)) (node (lf 127005338443943) (lf 127008023060679) (lf 69826572574827) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 7969930299079227113608) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 13422420040) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 6107603027) (lf 141304291786944)) (node (lf 30788473266184) (lf 66524816023577) (lf 69825364418591) (lf 3227975)) (node (lf 123708011454623) (lf 35738356260921) (lf 7584161895) (lf 983047))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 1794255) (lf 132507057660081)) (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 47834259308566) (lf 3326217)) (node (lf 120409073885339) (lf 4362575931) (lf 53332622934048) (lf 3244381)) (node (lf 6644080675) (lf 140750441922736) (lf 66528037642281) (lf 117657945423896))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062946280693907596) (lf 15906480325) (lf 1040507)) (node (node (lf 1286297) (lf 14362280022) (lf 1286297) (lf 1286297)) (lf 8855301943827497287824) (lf 123159866572952) (lf 3178785)) (node (lf 4228128799) (lf 69823216705591) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 30239724216359) (lf 4899512325) (lf 16040960235) (lf 1278036))) (node (node (node (lf 95118293049477) (lf 1597519) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 62128917192777) (lf 69827176546398)) (node (lf 118207768879251) (lf 279253966913847318) (lf 6241869909) (lf 3309873)) (node (lf 14966841503) (lf 140200686117039) (lf 61029808365639) (lf 1597575)) (node (lf 127005875364007) (lf 1646665) (lf 69826572574767) (lf 11274977320)))) (node (node (node (node (lf 1335443) (lf 11543707692) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 8560262142083443753096) (lf 62129856716849)) (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 88520954929289) (lf 34638710399019) (lf 123710025195735) (lf 3244363)) (node (lf 106113677893777) (lf 35738356162593) (lf 66528037642343) (lf 10470227992))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 1925339) (lf 9445818464107210014896)) (node (node (lf 14027202705) (lf 1695864) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 999917878962077846) (lf 3244303)) (node (lf 981871590655615122) (lf 1564735) (lf 141302345490653) (lf 3277151)) (node (lf 11409866915) (lf 140750441808032) (lf 132506789404841) (lf 10201530392))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 8707854109071898083468) (lf 8523833451)) (node (node (lf 1237015) (lf 15033368672) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 8255152219) (lf 3326241)) (node (lf 4228112407) (lf 69823216672799) (lf 876643) (lf 11275395112)) (node (lf 56628540203047) (lf 112163609419970) (lf 132507057873069) (lf 16107405424))) (node (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 101553901283135817486237712) (lf 141304358756543)) (node (lf 100615985488019) (lf 12752183446) (lf 12839366271999406669900) (lf 3277117)) (node (lf 53328528793625) (lf 140200551866551) (lf 495453140528414758) (lf 1105999)) (node (lf 8486322024707295297670) (lf 57729259986953) (lf 69826438291503) (lf 131952670539816)))) (node (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609451) (lf 876623) (lf 62129789599792)) (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 5704925252) (lf 3252619)) (node (lf 972865490711134344) (lf 4501275802401721630746) (lf 140202833862815) (lf 3178833)) (node (lf 123705863905425) (lf 292768064666533920) (lf 57731273269289) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 270242368941539364) (lf 6241787981) (lf 9445818463007429755056)) (node (node (lf 3422740499) (lf 15033172052) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 122060220711062) (lf 3211543)) (node (lf 10537361549) (lf 69823350956091) (lf 141302345490641) (lf 3260783)) (node (lf 24741763391493) (lf 680003) (lf 131957033582760) (lf 12215091254))) (node (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 778319) (lf 8255152189)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930775) (lf 6376087579) (lf 3227943)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 6644342821) (lf 12214919222)) (node (lf 96218610196643) (lf 56630687899719) (lf 130307833036972) (lf 100066832859176))) (node (node (node (lf 647199) (lf 15435874371) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 123709085556881) (lf 140754602934462)) (node (lf 7895918115861830975622) (lf 35737953558569) (lf 121510666272924) (lf 3277119)) (node (lf 53330676293657) (lf 140200551833759) (lf 128108608413863) (lf 14362001415)) (node (lf 26940786647049) (lf 468418346611163144) (lf 110621361574202983892762670) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p2285153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ae01d892a9513119c2318a8894bb25b4344851f0d0229742a748f58c2a1a2c47a833713820ba433881cf0b8a1c52549c36d0d0e0ed2548c5eb13252a3e2468a8d81c612b24d9c68b0fa51ae635c8082934300244d086be86b319c430d828b0cde186c0ad829f13660d6234cc69900112a2e3278a7c9513152c4554a8787960ff2542c1d304092a0e30c86230bce0a7c4984a818456093253fc5e30aed29f6278866084df02d41374a7b81f20bda53cc5010ce518a628f854f0c521a02364c2bf055a025a34ec22906490e1609280090d3a1b221c1c38501220e0a38ac4250bf61c543a5873c94ef131c241854a94eb03ec17b4a738a361a0a538c0f5096d29be04b8a6d807600f41794a29908228a2535c22d064929a6327866088931124229863a94c329844924a67826e0c9a532c3670d01298e287850d126129861b38923134d1b3e04186b30e921b3a52fc089010e0e2a52ec46b0bc6188225ec3e70979296e1ad89b39366020a35cc7410d7112a6254857892370af40cb891a89fb114c27e4a59908e213c28388449237121c48d4a578bb218ea1edc3c307b524961b383b2907720ec49287c094ab16d4302863c94a7180c2eb863a94a325b404b82ab0765293e1f384b4949b123424d40ef81de12e2525c1c9041925a617b82f501e225a2524c5e30ce1291e27084b4948b1134224840c9253178c494494587620edc0b5894494870dac1b4809694830f1c2064a3f866e270251ec2c1128928ee1be837f012d28e607a811e946f015c05c4a3588d2118c31e4a338cca28c6321849a945f12342574a2d88de188a515c64f0cc928a63b18096944f174c1194a258452092a511c229036d28860f386070b09287e162850380b6084a249c4930a0612aa50ec64f0ce51a563a4869500111c263a387089437036c08546ad8e8e1ab208dc6050b0502be05780270236018238ec71d084928660e482fc92970be417b82791295285e25c8405097d285619788fc942713c424e4a118c861272507c0df01b6241a4f7c3cb13dd28360e48206941707844974a0981c60baa503c3df0af1281615d82ab012d1bae15186eb01051ad635a8082940715542ba4a01818e04e24ffc169027127f6041871f0e921aca4fdc1e905e927e613c838a93ef043c08480470d3527d623785328e2f1c5c21249f38f7227c606787da93df15542b049ed81ea12ea4f5c529021127a61e585a30ad1279e0bf810893cb15944f1c647093d27861e5894093bf0f2c25149dd866e0bd24edc04b021d276607a82f693af0cdc14083ac822f045c10549d58b7618fa4e9c1e105e927460df82088e331cc4350c4250d421c624e7c1c90af1273603982528d370b4c06d80df00121a6434d86b50106272e0e7834b05d12726025810a938f19042b149c58b6211bc1ff49c381ea0be24e0c1d305d126fe019803505d926f62b186410cc526ee2ca81d3040126e60e9859f040926de1b0832689c7031c2718136936b020c1af89b38d721d0437f49b181e2025a4d7c173073d26b6158809693570f9c2c149a98c0a07a42c249a7858e0acc04b49a5890e025a389c0b504e2025a34bc6970e2610924d1c5550ac526863a58698933f11cc311499d87da16e41f4499b864e139434149998142027c1d149978b8a15824cac48d0959264e2aa857693231914339498f869e0baa4c6c983012e262e0948375064d260e11389829313033c3dd44a1891e13bc250498787ce12fa4c2c7150849260e1b9832493030ccc408497f86060e922e5c5cb064125f61bc837b012d25ee28d867e92f30d3c433497784520caa4a6c363129925d6283867282bf057c4b1c3270656058c4b149738552025a4b8c37705ed25be3dd80cf0f3125b61b78371012d25ae1b082f692d3079404b4967845209324b2c4c7032a047a4b1c275012d258615c821492bf0dfc17b495d83d208424adc3e709752566327866292af1954332495583c20be24a9c36d0cf9104e1e183c5082525461db83ad06da1a324a7c24b049a115403a494d86ca025a4a4c1e5129109be137894b82c6025a4a4c36905e5251e231846508292516157809692870d9c1934447882a104c22383da9283123424f46c78e961b1a49fc2b5041524f649e82b50572218a49ec80105862052371c74b0dc521d643a801c9277120c20a49398efa228c04b493790761d8c00e46e58e821b9249ac169026d24ce1a786728bdb17b42f289318106109435a874b0e2924be17a82f902d603fa496c30b074524ae0b280c901f924a6280866e924f07a42c4438189ce059c1c0492589f613e421c46a98106013c35987490d51248e09483269243038c084491f8aee1924176491d80d2094a35ec7110d4f020c35386bc923701a405c41f7836a07da48cc2bd0765245e0c781a3012d24561e3849e9227043c02080b8922305fc1cf490f819e1f22486c4890a9d242e071810a921307042b149078012020c34c874b0d691a7e004869d8d3e1a72482c08701120e02481c4e90939240600484250d3a1d1c38b48ff891a127247ec6550cc523ee24482c50c791a9600486a70d4923e605282a581060a94375c6b30e921baa47bc1990312025a47ac19b076523ce2db81e9042510d621a801c91e3192417448ef81c612ba476c1d70bda15da475c4ad0c960baa474c5a10b22236a473c5a11061) (q (ReplayFast.packedGroup 6 0x5fc1d24b6b85260a744004b6996ce283c35a850b02ee05725b3c35706aa1ad25b2c1bb0ac52d8e06680d3126d2d860ab810894330cdc50c4b5f808e05ec0874afb86920d1414e8afb0d4e1b7c3938475009616c410381ab03b9007e100801f040d2d760d48b5b819a034c3d24b598d321a7c35a85e90e2d2d5e0258204965b2cb4169881e8ab7156c2bc4b55806600c40864b5388b611843104b51887e10f42514b4f853a0e8a5a6c28b0c45172e2e5864c90e31c7435282d985b221c25a5c45b08be14c20d7c1af04012d2624e8443093d2d1e34c86dc968b1b7439981dd0cb60d3c504867316872cc42884b41877e0eec24f4b3f85120cec1ce4b3d8e66144259dc65b166a2c340844b39853605ec1d14b3782ea05640844b31891e134c24e49a1891a12444d080ea89bf137c5984b0d8cb605645864b35829e05443394b338d9e0612598c0bd07092cbe230845f0cdd2cb61df83c10c992cae32d850b16192ca632d83510bde19c2592cb250c960b6416d8b27893e0f4c34c4b25963e2c8e0dd81c30d321244590c64d0abe127a58fcb110ad20f443834b198fda2c6258ec5e30b092c6e06987409633004400d80190e812c5e1b589a6962b0cdc1d64b138bd619ba588c5570ac513ae24784eb09392c3e2f3861a961b0d4c3394b0b840207242c24b098122021c1674b07958e1f62429c01110a52c162f1867c960714042564b01876e0ec41b58a0495ff072406b82fc959721645654aaf80222aba57ec0330062042a57dc34706921a8a57cc4770d2e1c7a57bc65b067e25d257ac2f505f205ac579c0c501fd2bc61e5840095df05fc3e94aed904e006c00880190f8d2bae13c81f295d3196c4ba4ae78cb62b82572c5e30c352b8e235854e95c317ac3384ac395861e5a56fc6a315bb1c3c1f14adb83a6165456cc5550af12b5e1e589e4956300445584aab80222aaa56ac04702fa043a2d8c04b0b620822569c305021e04240238a0e95a3010c1024acf8922036c0614ab780222ada566c49109392b2e00d801900221daa564c1cf05d12b1e06980cd0fcd2b165478844958703343d24ac1819a1d6a55fc5ab150d2af61ee84b69577276c3e44ab9828e033409c4ab78032006c39f4ab5869e0b4c182898f15520ba2559c6e904392ac600d8019126d2abe00d80190e91271602589c490a7006c4294aa9839e2aa2556c7370a212aae00d80190fcd2aa60e58a0e954f0f342514aa58526188a551c1cb0372081235ec45d0d7a0f92550c2970c452a7e17f83010f312a7604382cc953707041044a998b521fca54bc16501920402530c069049526763278a1d073e0e74332815109a6144405289858d4e1cea446c3b90e52241a444c5530cee152a442c361075a281407882f691030af434583b290fb04a41ba832890f30ddc192405180a202e243ac2ab057621ba438c5590c9921be4a6809702520ca2435c1350865214e00c875a9043089c114872b012d1a6e019869a900b1a1c530415f811a057a00ec78d00391e163c288208f4b1d3c3d247e78f2220123e3c75f0fcd1dae3b387c68eb71df443a47538f021daa3a5c7890e951d263a987488e8f1e543a347418eae1d0239fc75b0e7d1ce63b987388edf11944ce44398ef210e2394c7770e511c0e0178702878b00fc1e243b98eda0ee20fbc03d03ed0fb623283ec87d311941f443eb88ca0faa395c7790e550f9622e83e487c711741f143e188ba0f821f2c3bd07c90f8e1de83e287c30ef41f044398ede10e200dc01b0871004600884388033006421c401d910a0072410c87d00391e963d2801c900b222400e47e7904200723e3c85300391dae43c801c8e97220400e47498f8e00723a3c88d00391d063f3801c8e7f201400e473990d60072395c87100391ca6437801c8e071dac00e4433886600721e2c3c500390ee61dc801c885310a400e43c38786007237dc7030df51ba638186e88dc31c0c37046d78e061b5a366c7030d991b0e38186c28d5f1c0c35744258e721092041c7390105002639c80088e171ce438547258e821cfa38dc7410e49125e3a384968dbf1d1c36f46d98e8e1b62387c7470e1d1c1e3a589848d331d2c34c46f38e961c1a362c74b0de51ace3a486b28d771d2436244978e52125a35bc72b092d109638d842481071aec04146b38d66020a351c6b701050026351800893ef0c1c4fb469b86121a6a4a2c03b1289283e0198a0e8e2b118438a49c986222722223c33311f9057e049815e8827104c22346a980621aa250fc5bb143d20ee420883a934716444d1499d878a26724c7c2d3131d077601a81dc83b300d40ec41db806a076a24bc3bf092d17f623085fc88ef116c23b45fb88c217ea2ffc4610bfd17e623085f88a2b117c28a451188be1442289c45f0a250f561dd83d4809f00c4027404d806201321f2c03707c90f8e01b83e287c300dc1f0447588b611d223cc45b08f103ae01980ea81d300cc0744a218b6e288254ac3770d051c4e234871280bf00e402f406180720182245c463091503fe01d80fe820300ec08040fd807603f20fbc27303ed07d601e81f483e700f40f9460f88d2183a0f8c03d03e10f5e1e183d687b30f0c1ec461188d21842291c4670a450fb61e283ec87d30f141f4461388d2184a1f5c3c507d5018e01c8062944f09dc51340af807202ba271c14109c5) (ReplayFast.packedGroup 6 0x86c37186b4956b178c2f88ab3909227962da89a183da161206cc8370f3e0c4441f88390ec20a7430d80d906a32f443318667074a0e74328865309ea05d4133893081b303640fdc6430cbe127206cc8370c2a1a4c292879f107e20e43b08661177e13bc06c881b053a186c3118b6506220a745c78b5f03f61c7438386a50e42036c4e4847483f72d7c58885e9141e2b4c085839303f60bba06cc79f106e149441f88390ec20b741888b65053a2e3c30d862316be048c06c847502121c8439381750e0e17a4353412386220f2c4e489db093e05344d0400786a21eb41ae86550cc6001c3cb8b5b03520c1c19887a90e9a1e8c32a866109e213bc27a87b10d161a243da87b9156a2ca438e8ab30e3a048c2afc6a506a70f4c0e189e482471c743708b2905b61244091849f0c9a2a0c49880a90146186c2f5855f03ba080a003c655000e1ed43458a7d0f61001e32a8663156a1e5c19886550cc213c43d886890f722d743d487a30caa2efc33084ef0e3a1ba4594821d0dc21c1c3a680070d4a0d4c3d4874d0f462a0c35a80a901462e321a9cb2906a62c343398ae7131e05540ee83210c96127c01280210409001e32a8bbf0cc213bc594871d0dd21c1c00382db0922087424f864d02462a0c35a80a90146157c104412385b60d4c0918320956b195433084f10f621a245e487b886bb28543d0435186ba2d144618beb0d161a1c45f8351118d246e16989c08a53094c0348bee86a3230c4508873062219543318661066213cc276880d0f9e2fb438e82bd165622843be88a310e61dec56a86a706a219cc338852904ca096c087801f0082012c55a88931052246c5f7ca4307592fb65ed8b2b071a2284439877b06222b5404186b30d6a1bbc38282a706222d942ab8561171e1a641ea82db139203043264beb8caa2f8e5ec885a968b2d145f149b393661f5a5f4c34f0ce12f9e0418bdf8dde0a9a5a2c6550cc6198427884ef09ea2f7c1c6831115fa2d045f3868b0d1222c44718707168a1c5a5f3c31116822bf41c688a911aa1c1c38b8687168a23625efc421083e0e341888afd17ce1a2c3448bdf11c52f9e1888afd0842107c1c688d50d0e23645efcb2317b62f7a5f1c655142a2f8c3314b4596762d125f2c0a5021d2f8e3b2885110ae218c18886550cc213c427784f510be1a145f0c86716762f843838717168b1b5c03c8047021e02945be8207171e1a7c16d84910c9a15545a246d78e0e1ccc38e86d706222cec5d2818506a2042408786730086144424680dd10e12f861888bdb0eca214442b8b2317bf011c08780a516fa2f761038557171e158424c864d05a60b6c18c86990b9a1b742f881dc96470c4459d8b2317b70d442fa867096470c4459986b50d46043c02185571646158a5ecc32f0cc52f5e3c9888b12612f563c5888312612f4e3c1887b12612f4614d8bcd82f60e921aeca1517620d7447e4bc782ee037c0864b4d8622195433082d315aa13cc2768bc7169a043a380c5e70ce11ade08581fd05d9157621182d3114221cc3bd83110212043c38080db01c6037c021855d173219341a586a70d6d0d76198885b0caa0d7445f8689118e2d945e48bcc979f0eb453a8a048e331c6427b4bcd965222843bd831116762f2c5de8b3297972284439877b0622042408780d70086011c4fb86b510521b8c34c821d05b602f4190833705ed2f262ab85e70b9a0c5c338435d90b62284439877b0c2a0c4432a85250d1a2b545b2866109e613b41ae8701169b05dc2958b4d12611c06188810f00862f221aec31116ca2b54334885b114221cc3bd8b1103862f240bb852b0c32188c5a685c916b207fc04182db02161c0406d80bd06ba0c825e4c311114221cc3bd810913ee035c5bf8828978f011c0218b99069a0d2c4984bc58fa60334069878497632f045d84bc3808e042a5d8c655177e19845d584ef17622e9a5e0c65514f91a6e18882d317320d3434f869a977f13d43304bbd853e2eee05386229773053c0a58320976f03343de4bb588b6117c29645b18c4616c423a4bb382ae054c19049bf937e1d725d8c31116ca2bf45a08ba905160a7c599814d0296042c02181ff0ac62c443248647018621c25d7c48f09392eb638f8474974f195433084f109de13d45d38bab88b6118430c4ba786222d945aa8b41174d2d962ac8b6497530c44311861b014e2ea40a6814b1392042c23a80430e461a7c16d849101852ea60c28b330da217a43834ba78622276c084810f0086011c06c828b03fe158c588864712622e1443840d98c46186c23a87230e421c7c34f870701b217a43594ba595fa2d04498480990121d644018930974713042a64ba18bca15d25cfcb4912012c5e1db8b1707612e765cd869f13a3010c4e84629876618a44d34b9b8372072c1004b9985d22aa41754a5d866e0ec2528ca5d14a12e5e1b683b0972b0f842bc4b9380962bc25c8c51f0a32025c0348ab8971f010c5c6c1c304112df610481ab040d2c8e0dd8b7d16452e2e03984568d370b4c18886a30d36073c1764b898bd2186a57fcaff040d2c9659286b4970f0d341754b8581b204225c1c73d0bfd2e061b682f496ff0db417b4b7d85b61a7a5bdc61b0c4609944fec9fd08e9214e451885296f30a441044b7788fa153a5bac8b30036004400c801c96e7120c2a74b71895a2dbe06b82f696db))) (q (ReplayFast.packedGroup 6 0x28722afc501172e146c562881a87ff1f04421879f071a21043b18b011036157c4258239066a1bd437b870f057a0ecc19b88410ec61e7c421883f1072198453e84ef09ea211c3508881109e287433885010be22dcc2a7854d107a11ac266804b094a0f941ff455f84720cd437b86f90e3629f41888bbf107e20e43b0866109de10945658b4d0d722e2406f84750216042431181fd029e0bba1aec0d9108607ec06c835d109620dc199884314fa211c06c879f10860c443e087ff106e20fc41c87610cc213bc27a85b10e3a106c4278b651569106e36680d90f8220dc3cf8311108620e43b080070836206c5b185fb0352157a2fdc2d7168a172e0938ace8837106c5b145b181b2210c3cf866109ea13bc3ff8837000e16c44278bdd15660f2c40d883d068a2dcc2808a1c8b632d8c3cf841b10362f741e5883d16e61576280851b1589106e42087630836243451d867e8837005c42087630a36147c5c880ff06fa07ac17e435d81b220dc19987ff0f82210c0fd80d90f3e0c444218837053a188c235861b107e20e43b08007177e198427884ef108e153c2a9850106ba1c1c37e8721083619cc1a385eb16be2bea20dc501108e1e7c188884310821d8c427851b172221142668255151e26541f780e108ea0d7c59c435d9082170c2f3884f0a3e14642d88ab0835f0ec41db82bb12d9036600380d906ba195433187ad06621e6c3cb81af08361ed227bc14d02b214ba20dc7ab0e9e2c043ce82d3060e0af41d9833705d61ea43d186550cc229f427784f50f6222043dc867311ea2c343268ba3091a03a428886c30e7506be32a87ab0e9e0cc43cd8b010f3a0c1c5df89cb05a61e5c3d487a30cc22d7453e84ef0f6206bc17584f70e3a1b34374821d06422ecc20d44f78f561d3c580879d0aba13dc04c829f0c3629442f387b88abb0b4c5d98b0d01ce17243dc87af0c32146c57144f78f521d343d18b24883702f409241af8f561d3c19b834f07661ee414082bb14a1052e19e814b073d036600380d9158206bc20d4421857a0eda20dc31111861df445186550cc619841988b17101a20a415e82d3170e0ecc19b8a0905d60ba44e080db0396073c19b838d11421df445188730ef60c4432a842108362f2c599809912da231c339867109a614442fd87250e6d106e211841b09ee1cbc39684970d76172a210c65509da2b542798ba9126106be18888a30efa19543318331101a2c044148b8705a61f3c330838d114221cc3bd855d117e2d3421087310c4611ac21f854f0e32135432681af166609545948b91118d06be188810f0212010c06d869b155206ba398c38d05022e9c1d9810f066e010c5cc4421969a108c20d8acb09ee10843984b4d808e2ef408744218d72108406f86b78086042a2aec8a30efa0c4432a866306622034580882905a6198445088730ef613b456a8b4d1596157414086b70766037c06d80e3066e2ea635186b9092e1b2c2e5c1250b9515761888ad50c46186c29585e70aba231a5d3c28b0d6e037c5994ac181b22faa091c0d315810366003812301b12e8e16d8b2389221932590c26504b608020a5c14b0639048e32a86630cc20cc427884ef09ea2e8c59181228daf096c38a412386222d0457e8b6506a6048c03d80470e2e043c34f80a505b61244590820882470c441a98b4115fa0e340918b2f0dad048e5a083111752048c5d38ba5101211643bb88a911621f2c45c888191020dbc4b68b9112192e9e16980811761048e5a0831115fa048c5d34bdd8aae15824e5c2d313952f6e486896c97630d2c5cc4ba986222e245d38b8785a6037c5c34b89862227240a689da8843108420f82d317112c8e1888afd0842107c1c68b650aae158424c83cb17522c8c5ed8047021e02945ee4ba98c9a0b4c5d3cba710621efc3fe8835105a1d7c413882311020dbc5c88b72974f2e5c1db8819057a238a5d1c38d17612e4e323857897130d345cc4acb85162e2255cc6030cf51ca606680d30e51294e38b85590d3d0ab63a887c5126103661888655000e198c330832f066213c427784f510ae21443b288010f86217c06c886317c21d9c42c8ab9055a11ac2418b9310a90ab62a78a53055a2e4255ccab90a9e15342358483099a215402589c907fe035c1ee84be9573146428f8acb0b6301cc55c40d986221954331832f0cc213d427784f110be1f0c3b2885110ae2e9c5de80cd01a61dac0d48ba905162ccc59d814d02a2219c4e4899510aa217428d8ba2800f001c3cf88430b6203625fbc4f114552fd6173820697e72cd45f8c0df021116c65f7884b0b622564333884f09e21a244234bef8d161a1c5f6c8471516213a2d8c3110b622f2650886608b632d941c6883f107213c432f84ef09ea211c344884f17920a4c0e08b1f04121c8402385b097930cd437b86e50d422e3e2ab8b0f0bce0a2c10d85cc971b0a241a3839c81b3001c42180d910962e344ac8667109e13c43428846971b001c421883706661f040fd879f06222d9406c884b106e20fc41c87610cc213c427784f5108e1a144278ab59566206c1a28b390ce619c41a28353166e2e6416b86990d4a1ad42fa871c95670c445b282dd107e20e43b08b5f06a6048c41e8ab50e3a1c1c3528b63168a1ad41a386710bc617dc5594b4582ea2e1255ac83f0ec2155c5b18ab50b9a19bc338825f166e) (q (ReplayFast.packedGroup 6 0x3042483c035120d2f2e1df8bca81c300cc0704a6388be298a446c70311191c161dd8704981f003c6074bd791722f5a5eac8b117a92d3e1868b4e855b1f2c156494b992e252a505c01514152f462ec8c429103194c4404b5f86162f42567c30b16bd27be16b8ace8b27164c4f7494798d6251a623c68718f91af601b86bc82bf021c0af4b5b8b6a311a55bc0cf16b52ac64058ab695572104558476f916e2aaa2bfc03d0afd0fb601f876e87d700fc1f64019807e0faa008c8bb002200625d0c48f09221a945d04cc5836a07ca5d0c7110e3a0f845d04c2d808e010c6164cc3844e0c92660c0c5023d32fe116832a803322ec00d80190e8d32f64a683249977034c3a34cb9814e029430f4be197c212ba65bc2c118cd32d61b082f4880712fc20184b8850f0a1c30d4cb398b22ef45214cb189d2277a497cc97125d0fa601f83e8995f290c53a8096995b07941b982f498b30ebc1d882af17dd16662cc85eb18b132ae0f1858499530f2c3964a0b802e282a503c555140d329e1e483cf120132961ef8ca38b262b62650c2f902d60bd264fc64f0cdd32761bb867c9937034c3954c99876e0ebc1b78bee992f00ec01e82f886fb07941be82f4992b031417b4b93972612ba649c1e905f131960648c6482cb0d8417b82f503ca320c160809702ca26da648c5eb0b1e186a494c3e7135624a425a4c8f868e17dc3384c8d8c9e2b82645c1230f9d32265138682990f0ccc4ac43db889e0f6a600c507152217ac0e48c00990b216c14b880c99072fbc1d64c818ed603343e14c7f86c20eba63ec36f18f7182433e4c7996ce1ad463bc50b0ce531d62aa858f0ac531ce41681e1178931c623484670cf531be2e7861298db15542c7857698d7109c231846500521032634c05d0429319e02d821498cb059407f4c63808a043a630c5190cfd317e0f682f898bb009c08f457f8afe0faa014c02907b5316e10680b104212abe3e68aae98b30f7c28385750c8219ba62bc27504f206da62ac01900360f143a9851b097e12d426180fc9503175c5404c538c92158a628c1c90415294e2ab8a52989f0b041578a43012e0bee07882fa8e0b1a5438283d48c1b18341b7867c989b07241074c4b81e2047a624c25b04ae15da5f7c19717dd311e30089aa988b0b0c1064c43857227323b1c76317da212a5f7c187012d2fb62d0884c8ec721343b185a90fc11d8e3b1883706661ffc15c87c10b1a21341068b6303c616444244763909a21043b185a90fc20b0c3e0884317de0ebc1db8bbd033625b45f649a594aa30ec4d24c418142028c3114c3f83260eda389c36d07620ebc60d8712983b30743314c3d8a361a1433d4c3b8c0a19ec0b7867c987327040e986490aed30de0e48210986b0d041a186a70cce13b42798c130e3930ce3998512920f073c0e5890682db05b407e4bcb860a2f2a618c17f185f13c42974c2d95821ad2615c64b095d2fd61828bf5021930a656082ec820f011c0834c27887a24c2612c4ed0ca61992611c4d30e29308619b81730759307e1ce83a517520d040c08930983b19042b04c1b82c20bda602c197030e290c6024c199812158260bc347069224c260ac28d1262304e3288662982317bc2f38930981f01bc1298c0d8496302e2e882369407163c2f58a029523163c5484c098c821982284c5070a1226d2603c3330739301650283ae980712ec25a816d018a03f2600c2f5066e19d25ffc46f0a612fee32b8bfa97fb12342554bfb8cb224c25fcc79f17e7033c3e044b781ae12da5f5c0410502082a5f0c6470ae92f6e0718a090c9612b25e9c1ff021d2f2e3258b98925b05fc4964bbd832e0b041db4bb391da283a5d8c65510352ea61a18179073d2e9e13c827b0cf92e5e24684910af22e4634c870d07c12d761398b5c971304b41934b5d836a08ca4d6c2c513592d160e489dc964b058407e44178906105a580c6450ce126c652182f505ee07bc4d84afb846206da070c0e101ba241a562c1c1052626ea560c2d505ae1a6255ac3d50de61aaa52bc0e305dd120615f848114ad2ace0e9820694bb193c528c3450ce5278e283866e91eb1584323849a910313bc33241fb8faa034c0fd477d8f7e034c3e3474f860a0c2c40e47318b8a19322f6c6230c3611cc23685ec8e5f1234509472d93c61582392c2d3069e2702374c54f08121532366c34d06961a8a003c5a9000d1b0e277871c8d7703343a3469b866e1a02314c8a917a5172e46c889f11a2120c26085528b63225c1f388c8883719541aec4f10cc907ee3ea80cd0e9503660bf84f10a66126c21e8476800f03643cf800703f60d7442183110835157e15d891c883720fc41c866312b2199c32286510ca6213c27884f5172e211c212881b0c52157c3a1884b0a9e11ac30c86230bc60a2c3408a3f0bfd0d7606c835d0c9e213c32986510f3e0c440fd8843106e2f4441f88390ec2199c27884f5108e1a5c38e86b106a2212c20d87ff051e0e941ce89d102ea019449883ff84be090a1a8c29d06a2186a1aec66303f70364421800706ba07ec3cf884307fe1ffc2fd8763108216c44258b1710360c4441f88390ec2198453e84ef09ea211c350871d0c521b2c4278b650382158c2b4864907a62fcc2e586a48c5321043b1855f17b618a22fdc557121116c614986610c4613c423588470a9e14042af884f14ba) (ReplayFast.packedGroup 6 0x21e42d2887c8713112c67f8cbd14461fac1148ced049609440db85d904da2c241c4487d953e1fda43ac0cf0f69112e00a822919da1fac43a887d10f2112c19b869c92ef1fec3fa87f712e717ac30d48798d921764127444b99da08a443a887d12e621e43f5801512ee32f4125825105023244229844b0d1e289466c8d071186238c3278a7d11aa342c0b983a299b3336446388e5061a0e8c0b98d0b1a1d33663278ae11182237418683a314fa05cc68588d2944b21844338c8d10c521d63f58015045233b434e8a2504de21d44b98251025233da648c6c919e121d61148ced049606dc13681f48fd708a4676825119da08a4195812912e61fac43a8cbd0fc521d66768229002a092c43a822912ee006c0db81c90d3a33b41258281065604a44b985d70fd633642d28121066e170c0d4885b1a120264648881d19e6070c361c85110ae1d9406787a113de2f245e586a516921b0a648c87903da219c648886099e70804183886499b31fac00a89770036175c676822919e6218a3f5c9770036175c6768229065604a44b987eb0fee3364683c30d11c1336600a89770d3a08a4676824b04de006c195812912e60e342eb8d09016e1fac461833719b221e4471868f0c9e138c67488d514f2153a66cc22919da25dc00d832b025225cc2eb81b703921a7412582810fd61fdc19b8831019e1ed46818a9f8b5223823f5c38d002a25dc00d85d719da08a4195812912e61a7419b85c31a0e344467f87df049606dc6848cd9050202dc13781c901322a7c3f58d138fde1d543f281210352033c3cc87f90b420e8c0ba89ef17921cb427a84ef0c3600945ac4a9f819e2a7a3f5c3370fd6191417447eb8fde0cdc3f5866109d213c43f980cf11121e646898a090fe1344e26089e90fd11fae3f787550fca1fac0d4864905ae344a68ac5a10ff1344e2b38661177e0f4c27789009a230cdc11481b718ae07d443c8cf09a0f341c4bb801b19da08a4195812912e61a742eb858f053a0e34114832b02520cdc4bb824b036e342462b80b5016e02640fa88790d1e138c68888e519222372688c29d061a0e8c311861b1a16170c688864f14d219cc2f78b35087e14ac26986289a23231c687cce911b1342e2a785530a02148c50e84c1118e237c2c9889e9a0f1a743aec3370e0b185465e8a23045233b46848d070e0a1d72681c3a31a030bbc082820699eb16941a9470585fe026414e85a503520e8c311861b036e33d40e481c31a0223c417782070c8a0b5c2b08033029a19841dd843d07f2340c382475d802a08a4192897d0132169467f8829036e0724419881f0eba2094067879d1a16343627a8bc89a170c2c14e8b4f02fe05d45e4820709de188c02584750e421c7c3838acb0d65341e65e8a2319da08a46838d09849606dc13682ce9a0f33fc65e8089010e0e261c4869c9a0b012c1034d0389de2d62680c2ff05d133fe11481ed036d33f60f682f499f71fbc2d488c499f3035c0844cf788a6051a477c48d11dd33d610081c9036d2eb634b8bac997b005465e4cf390ea092a676cced0d39288e0f18a2292e7005451282b712e533c63fb87fb191a1fd2677c64f12e933b6114801500d225344be832b02ce263462b83888b1f163c2ca85a511b5163e3fb858f0fe93366114801518ae092c43a8388976303840844b4d869e0ba24bbc12f12ed030e06e80c291cf20a466988311066239c674882d033633645d88835169a1f7c066877d0e5a0f2c4118ce5105e275e2f58ae113ae186a672c1e30b7206dc1068585055e174c3084bb199d22ec44164cd999d220b4327883517631d7c413819b0d120ec40d783670ffa206c5d88cd78662198a5a6c8330ebe209c41a864f14fa20b40cd8b4d03821ff406780cd0efa29a42748007197b08a443a8a6119792d3666988311066239c41a864f071a20943ae881f019e03343be8cd70f3a06a453e8a69105a13a427a84ef06a6066c0038b11169a0c4c38e83590d4a304459a8b8499ab0d9c1924cd38ebe209c66a8bef032e334c4a6827519b13376112824a99a7337440d8cd5033620b4413875f19a620d432d8ce499b333543af8827030e269c0cd882d1036334c41a865b19ce33643fe4ce78286092a66ec75f104e33545f78ce7065208bc66e4ceb8c7a112c31b4ce78276335666a82bd19cd335666a82c719cf1d7c4138cd3076e20d43458ce699d313c45e44ce7905a193c672ca7d1051338e19b8a1c99c308c41954cdf8b4e32a266ec0cd0ef933563af882719ba206c4a68cd5064d3376413875f19a620d43fe8cdb8662256266cc33106ba20a266bc311019e1e7266ac94d0252269c1d64cd38d0e32646668187134d334633982670cdd041e0be8106999f020c3a14ccd876e0ec4163896c99970b0c1db4cc989d21982663c12f064d329e051810e81d71ae436080ea98fb13cc3334c6b99420bd40db8275070d1b3e3678182986b140454a4ba79322270254dc5ab15352e5e5d382fc963b072458e45d5845a175c30085d496a704bc27345e1806a2d4a2eec3bf172d10b601e803f0b0d0b462ee842d0bc10b2e165808905a121c61dd887086b32cbc1ac4c1585423052541cbab15052dee1c88c3496a72d4c5bd45ed96a617b25cbc647172d2e761828b9c96b311845ac4b99860a2e62616c0311859310e1dd8ca68a13117c2844c1188c2)))) (q (q (ReplayFast.packedGroup 6 0x22ec4a3800d1166118c23485430c6a1a1445d8959001a22cc23184690a8618d43458859085e10c4213832f18e118ce07682f88a8722dc2a1863311563244413830310f20ccc4058431085e109c3ae8aae90f321e44ac88ba8ebb150c62c875c9923150c2178431084e2f9c199832f101631c65558aaf18b30034610c7790126022c06680d31042326c1284be7823a198a532c0d3104128fe0b9854e90f30034459846308ce11a4342863b0d020a0419b839c8c6700342a181a7117622cc45b863310f2228c51ac4f10ccd21e62178431084e0ccc197880b15562abc3bc80930116094c126806f019a2082319c2810c6621e43f682b910160ccc51a83030cc60474413487988ce11a43408337085e10c4213892d10f1277e0e982ee928f321c4054543801a22cc231846910b2150c3f685bb0586224431d868b11561d3c45148758056094a3a7c4f113bd150e42c88b30e9e22ac3458c710a851d3e45b8875104e216451288b3085e10c421389471556299445d874f015e1eac61080e30b1a21645128875104e22cc218842f084e251c5558a651176193c05787ab1842229c62c8671147e2f9c2fb825b115e081c2da804b11212f9e06f858d10da11646168be70409316605787ab10ea209c2c68859144a22cc218842f084e251c5558c59040a012c44885b5134622ba62cc58d1166216453288bb18420d5406f8be797ce2b5443684590376283a5f3c77508b2007c0df8ad517cd3086436845905da0bbc1aa8357185a042a5d8c46508ce12fa5a6c4a70af11d3e43a88270392074c3a788ae947f119423382eb01ae12fa4a3c827128e22ec3438c70928f1194233834f131e2ba406b8b4c90eb216443a88ab1146047453e487591661a2c4a385438fd622ea0fbc50712ea308429740af885e10c42138874801b22dc006854310b20c3445981f70c5607e40578cd9115e28fc5d888ba944b10bc218842714492a7e0e089a28a8722cc0fb862b18b207dc459862b0c9e19842a188a2929f1c7437d83348a8713a4217843108c6119c2138a7d0a8622aa4a3c46708d2253a0fbc8b3128e07dc2188463084e11a431e82bd0bbd251e45b800d015e22cc2328947117628fc08d88ae947f2164186842f0862109c54f86450caa04745558827147e0c9254fc42f0862118c23384270cc61984648832f09d222ac5558aaf0d0a0cac09d854e928f003445b8859061a16a4436846508b2118c3278b65153e15544d18c8f0ac2070c1e38c911156228c2c98891128e130420884c7114e01043d5810b159e038254fccbd115d29963438a64823b10bc2188467084e11a432a864f15562a5445d400d91662a7c3f6800d0239253e1b68680823b0ae423484630c7a16ec44885b719ee22ba006c7ed11662a7c05782b9001a210432a86610cc60cbc42c868b023a22aa006c42f0126022c1258c9b129e003409b832a993704fc1954b09852a24c254fc431084e177a51ac46708d20e744ac83370d0222ea057c431084e02bc2ef47eb8c9e10bc218846308ce109c33084e90a872abc27ec19b0a9d047627888a2815f33c44598247015e28d408e81f78d0e1a2c45d88ab034f193c648411d848e28d412487eb0452047445b88a30aaa119423185910b26158444883c7128e104402e842f0862109c0d385470a8607da0d3c42f0126022c218842709fa069c0fbcc9b155d04763f6859511461554232808b08c6164c2b08891078e251c208811d004e017a057c8b30fd633c42b5862b19e602bc42c81f7176231620fbcd03116502be123862b0ad633cc676882703ee092405787ed03a6299445d858d0aaa22dc2bb89a316ca070c54f4a6588ce11a45324a9f8c9e17dc3308b0902e62a7c68387aa9a130b5c06d82ec9a0f21b422c8ad299db119c2348a95117633b46818bb18fda193c2c6856b10da1164217843108c6119c21388b70b822abc64789a316ca198464881c309d222ac3748549098205cc0ca88a70f562b3c5d84d038b76224467bc593114533ce3158247045233cc45b8cf718fe216418787ab019603443954cf7904e07dc18180af10b133ce45b87ed060e0c34676882699e322cc4578cbd19b316342da8cd899db31fc42c4cd9912232a44514cbd88d211942c14c9b828e04b464d4c9194fa228a62ccc7111752d3625f88a6961313a42178431084e0ecc1918147155d2a7e2178431084e064c55747eb812a10c44208237046a005c00782470eba1fac42c4a25862221e63d58875819e2aba3f5c6550fd5215e1698b4c8fd7228c53e88ab0d160edc0cd81a101a902be622893f0b7618ac05784208ebb2854420474f88ca11a42c54705977a253462c46c3994232b404b4389889633fc65e8a2307121b0c3f187df06061fe2361c389089633fc65e87eb19da08a43a78251019e176419287b50eba1e821c4c44b19fe32f45118015045233b43f58389064a0cac19b897d06f621e45128a9f0d8620c4431824b036e0a040e48d0310e91b0e00a822919da1fac2258a23197a33fc1c48325065625f41bd8a25153e0264090833703521c1412581b710b6215c428881d0502072410080cf03861e843618acb141e0bba54fc01510f2026419b87e30fbe1fdc12581b7050207244788d130ac5289600a822919da1fac192837b10f2112c511887d1a2a00541148ced0896288c3f5832506f6) (q (ReplayFast.packedGroup 6 0x1cf42fe4d1784160aa415b809697ef141c5fb41a582c606941c34bef97de33da68ac0d10f09344e2aa8c4897df340c08a8bee9a23033c3ea4bef97de342e685850719b1343e06580d10ea5342e0678bf70f9d2fbe5f784c505ee00646718d078a0212fa50cc4ab0c86191c3398a190af1340e06787c299ef033c3e94cf3819e1f3a66cc0cf0fa12fde5fb84f119b133c6352825295d70be457582f699db0c9417a8cc584e63312672c39d073e0a6c3674cd9943a0e4c29743bf877a0efc43b85070955334665981f2999b0f7c3e44cbd806600dc2584a438072290a659c2fd036a0c92657c06b003507ce17e832504e607ca64dc27d07d932663e787d10a0e2652648c0cb14b303443a4435d8c9e28746778a59117a0cbc1ae4c83865e106a4eec1e913ba25d256fc45d15bd31c60198037145e1dfa62cc1bb0d3d31561478200989f05e42974c21819e1f62602c0cb01a21f9a5f7c0cf0196034408a82f903da1d225f3ccd10e2a19ba5e7c1ef06e60bf25ddc1e918d5263600b898c976313e427d89b092bf03c44af48af83d222ba2c1c19d0316025a259c67b0966160a58bc8170bb2175c3b74a898a4219ea455ca25115523ce42c88f294df0adc1054a65812e1f3453a4a57992e1f3436d41a581120692527c3370bc614043404a4380b2025a51fca7b0fcd28f628b801087db162c1f68584947716dc30285868c17182c2c5416582ca00f465a4a058b42169c44d4a01898215424d8ca250d22006c3a949ad8b6a160a4d3c605187926962608a4e931b07b4497497d853a0e924b6c5b5023525a62d985af1135258e01d803f0975254e3048096929b006425a47138e26254a4a5c59311a525160ab810c922f319419347058c0a16120b6c16d0969145629984d30a29003600687048d8700343614389801a0e22225c00d089523de0068a3c9177003464c48b7801a3332294c00d0a5122ce0068c82915f003462748ab801a31520b2c00d02c9229e0068cae914700346594891801a3012442c00d134921be0068bee835f00340d7486d801a26c242cc00d135921060068bce904f003458b480b801a2812402c00d10dd006e006801a8fdb003444247eb801a290a137c00d04dd1f360068a3a8f5700344be4779801a25b23bac00d12891cae00688048db700344b446c9801a29ba352c00d0d9113f6006894a89b300344d34469801a245a233c00d12c51196006898c88c700344a64097801a025a22cc00d11ed10c60068a3d074e03ec179442f85020852213c5a50ac50d460fe810c859f14bc21f853082970084354409586122822045c6a50e210036451800d1176025442c83510caa1f34330800d1176025442c846308ce13a427888ab0d1213f2006c09510b2022c00688b70b421854334814b0d1a14943278661114613a43e6819b1512033c06680d30e5a1cac1e58499112213046728a0b115e209c2f5855515c231b4170864c8297228c0a58a8b1155052e04a87eb10b1025604a88b68013002436d81c6812b052c5f38827001a21b43ba84590b420c0c33186450c8219443298561012a199c2218341068630544988bbb0749052e00686150862109c2ed832f066621044058c210f99022e04587ec823b0c741ce814b0cca136460a4095801a2f9c413886d0eea116418185a105d60e741cf8c1d0cce0534150828d088624c2049c3df0955022e049880b011621643d582cf085e10c42138095065e2abc2328aaa812b00340458859053a229c08e8827059e10bc2188427073a0cdc19c83271555024e006808b10b20a7445b88a7023a209c2d7886d0eea11641998c070cce188c1d28c130cc60d041a1843f014e194c498408b8862022c405800d116e16bc23482cf128622ec149861b0bd622bc04a8a01116608ca045c4690f5628043bc808b012620842178431084e28960698aae940311a4167832a88d322dc2178431084e210432a8aaf0cc213a44518a7d140222aa08ec11d08d2216433187ab059e10bc2188427065e0ccc5578aab10161196232832a88d3228c08e8469117629a453e84e911560b3c45b842f0862109c4db8aaf1403066c4a3c0cf000d11a6233846906da1a0a453ca25116d1eae2178431084e1a42220c29d07390b3e218842f084e0b3c5574351886210bc2138aab08ce11a41b38682859f033c217809314021eac167842f0862109c5578351064a00340fc86150ef20254049808b1712034c09d8821059a0eb21a8c325085e10c42138aaf17122164006829d042e22dc18885af10da1dd422c842f012604dc232880b0666304c12186230cce198c5b683510882194c38c44658ef2024c0458a64859f1eac00681f90c2a025404583370646119442c82cf001a0a7445b8311085e10c42138c0710162abc09f824a88cb0cdc45b87ab06220034232846906c20d9c413892b1176193c57088af1762162c45381c914ad22ce2328469036a162a3aec4e911fd1a460668aae836715640d94543836a07c20d3c4e9147d02be06b84b0801b22dc00688b308c611a42a18639015e1eac0d38311061e1fb41618858834f02bc2348463001a22cc2a186350c721d740d388ab0f560a042338469057a0ae442c86910fda24b443cc3370d05069e45587ab10f2216434381a7117521e6405828102fe0ccc1d2475d88d2118c00688b30a8618d4345868510b2) (ReplayFast.packedGroup 6 0x81c01880a3182d356e693833f109525de199832f12ee20522c7c56b0b1e1fdc6ad88150fae256419789779a4e212a0f9c91703e5163e2b5858f12b2193c2b586691aee35d44bb4d778bd60a7430d4d7587222b826b9c39f0ce205d40bd8c109ae334443d94d6f8796168c3964d6d8ac22f742ac88f10e0e1b740ed4d4b82ea352a393c04d0e4e11d2225c7d50896204a6b5c0d30ea51b3e0a886ce9ad305343674d6787760f042b04d65844e358e22c81469ac300c45a889fc9abf2fbc3ce4c17853a2c3c60b49fd808e012c4fe4927924e1ed26aecb8d073e0544672444b889607ea6adc58f0aaa24226acc5b703d2356a6a9c5bb10b2319c0f2820c98cf16ec42c8c67012d30860f0820c947f274c51f4a7180aa0c3c075cc8701d62562360cc210f6d015602a8a710d822fba538c055142f1e7418187b692cb01e40c1405580aa354c5ec8965142e29c26abc64f0ce129265ec8a1793da193c68881e914920fb24f6c0f513da255450b49ed898627b24b2c0551aa6323453885930ad62f6448784c700ba032c493893b07d603d44aa896514b124ee2dd893a94e3355c02a49cf81ea29c417c83dd139d355e610830d13112b0e27a8706812712340494927819e1f5a02ac7b71a8e1e6402a87b303d2325c65089270f6a16dc6ac492783d20be406b80f90f4e16e449383dd07ce28bc3d740f98b5a32a202acd470f322f646ab87b5192e2b0c2c987a70b76356c0f081e500aa2584643879a80ab130402a805b01f21e92561ca0b190e1e6c2c987a70b76258402a8ac29ab732846acc859041903e604b851d01f1355e3278d5315c1299e21b8a669aab070463a4d53871e25626a8c027005a105a6a7c0cb14da033c06882f705ea0c9c19280f1036a10cc09b4bd9990e2f626a6c25b0549352e0bd86b497b32a2c4088a8b0c9e1f4c6968bd9108d2c7642b8b1d0ce10d461a882ee9a9334bc4234d4786160c343db4d458ffa1efc06683890ef92dbe5b781089a8734c43cf4d3d866603ae1978d3c806700cc07540f981f212e2563c817158e1f626a0c04b0b66082269fcb1b0fc134f63ec8d3b902e2b1c4264d399a661e5a563c389158d34de3cb8d358f3e0ccc699c79b1a630e2455b4d2f8fa634b61c48bc49a571f1406680d3077134a610b83209a4f0e2400ec0cd01a6007258dc7bb0fba0e240668b1a9a4b034c3814d23821e00842514d2195822e6268fc0a1021d02fe05f864c8acf0f041dd85669a3b098c2bb47278d5e1c9a584cc131611346e021810e97d7043c5f583a28cb319642828672983f110c2b44ba986062ea46098b09183d02be05789f09a2b032c0688746815f02bc67b40e98fb20c0c1cf40af99e602bc6818c2117de0d140818303174e284c278864b01d1342e06787bc9937168c2378aa099330344627c0cf0e9103a61a28c6d189e0ba407482ea989f142c6274c6d83020e8c05485328d830c0c610467581961d22074c4fd093a190c07486710d82099435c44fd88c2117c33a44a985fe0d142ce84a909f915ee192857b0655315619787fe97f730445fd867081d3123424880e88af7059c09b44b783a616742bd891f07ba12da4c9c1d31325314658082e8940f070c5034bf787ce12f406b8bf6989705cc14d83a2980309941744bf785de0bac0e486450ce2178c2c54bef819e1efa5d3c033006a0bba045c08b07c52ba63278bbf18212b661478c068d7f029c36744a983a616745d389df11e212a227ec34503a627045d389df18720b5416b81590bee03a435f86c109fa1a62543c0a51a3928662f181c90b0d281e1e9856493bb0f2c403495d8c9a19ac2bb4599868a0cfc40d44fd8d720a6c00f435d83a631520c8c297074902be4f88d0303222fbc1ae803900ae02bc56c81e90db6328464d8096815f032c5f7819106ba017400c89ed008202bc46b88d3117e225c464859107be2a1a057c05d00ae014c01c84fd015e28643f381e10d8502be36d8337015e1d2c0f086c315d22122057c507015e243a27ec0530ea6044c4aa435d83222fbc1ae84fd0b72257227ecad909fa22fc44b89e1119113f60f48ad905f2035c4ee8cd886bb16645f781910196325c1ae84fd140e235446b88d30b2e17ac63681c904160a0430d4a0799b234445fb8c01118513f62dd84fc86bb03d44f6895506b9166600c8bef0322032c4f6859911a622fc44b88c907be28bc06b89551a2916665f78191003227b464b8a0719b234442cc8c01113516662838599015e2382503ca0709fb085442c82c501e213f46254a07940e232c46089e11131281e2c68cd9019e1f2450380f1194a21646284a0785f207245034c5f932a317a057c59b07be02ba4eec507095a190c4ee4af78b362bda62fc4b107be224a575c5bb15d52bde1ef8507015d286657b884c815f02bc50c4aeb890e10520c8c19119ed2b6607a84bb18be285e065835d81a20f120c8c19117de032c06780d10faa0d7464c80d718be32421aec0f50976317c1e2419199ee064468141a58aaa1654484419183220d742b58bef01ea12ec00c80cb019e034417c82f7078a07ac0d28387023e05bc50b419198422fbc685856b01ea12ec64b82f905ee2bac1ee8019039207ac1ba80971486047c0c887bb0b3a2b621aec35d117a2bdc421435d97ee346c1ae4d1d815214c268dc33f10892fbe5f789f09a33))) (q (q (ReplayFast.packedGroup 6 0xcdc1a28349068e0e4c075830f1a36193c59781f907122f645678109021e276c06b8041019a093c09484a9078a1ce4241840b0ea600cc260849108cb2454207440b8b522d045b280e0849f03341c480d306520f143e3873905fa120c01e8cc5078616d420841f18c9e03ac1878bd90206287433885010bc62bf4225840b16a6033406983890e96175436b80d303f2093c195806907120f14113846503e2162a127c1470332062441086a5049d102e32786710bc60e245ec812f025204b4254874b0baa102c36bc439085a29c42da83d8881704a4254812d0c9e19c42f18a1d0a0207e4352813b027e093c4108489017218e42a5840b00c51596250899714a61c5c62c85648953002c0378cf08897193c3388a1d191e17c4075830f0c9e2cbc5ec8525159e2cdc35c8d450e6e13d447f8b4288270ccc62a43738ed21c1a19fc0cf0f59015602a8d80815f120c2dd863880ab12a45fc833f0896104c057805501d610bc199832f06e6169c4878d3f066613f21b9c055065e0ccc217852506e623e44878d3f09fb01742dd80cf12c21ef21b9c32f066615542c98d3f121e131c2dd805d12760f7461b857880ab149402a864f174e13f450e867106e60e72254cbf9067e2fbc209444b882602bc2178bef01d616a46b3852501d601542d487a909fa2e9c2548ad9065e23e448784c70c9e19c450e8501177e25942258bf70dae1f4442281950baa2ec453b46d78a4a03ac02a85a909fa2e9c25488f9121e2874280864f0ce22efc246850f0dae155c2fa8661140e19342748ac114ee312c35a4965898e140402a85250f7a204c0ca8bf714ee203c27c84fb0dae170c55848f98c9e19c45df8a1d0796265c2508d670ce235b44c486d789fa01546b6850d0a1e1a8436b87150daa25941d144a981d612a41de8ada8f532e9c27e8b8d073e357c672441388261d343d187a90f2e35b469a88f893132cf403e8714882701543d4874d015e14943278ad915c61e6c3cb832f1a850dce12d86ce867f104c1b9833f131210ba6c1c01300161e924c4c9891a2102be334838d015e2f643d6433f86e60cfa209c37308252cf65978707167a2f9a6c0ccf30f5935fe0f087e69aeb15cc1774d5b8ff2282c58340bd817a04226acc5d1065535461698a089a6f12fc49584e695ff2bfc0854d31865e256267fcc9303d216dc62d899c985723ec04b4b8b81c62e2a5f9c3330ff92eee4f6880c971730ac5044b3f8e9207b43ea4a7188fa17645c54a49879e0ff250cc0e31602286417749ed8f9e273e1c4812293130e3433480cf019603443dd87490b6e07a45dd8c5b0d850cfe2098bd90a4a29c44c48669071a0cfc06780cb01a21d240f68c6a867f212419f832f167e356a4c4cc871a22033c06580d10f7a33fc3a44413885e1ecc64b84131ab21e62209cbd914e21e5c32787a90e9a1494643879b1a621e7c19f832f15c50dce3608d3706e610bc5ec856b131227b41f584130b26243a209c4c70b763544209437397e6193c2ce81f91492323c2b58bd9192e33b419b837306ea19c433980970be202642808555177e35f44e780cf0f8a298c3e849cf8986273a5f9c64f14e216745ec85251aea2cbc2aa8d7d15c60cfc5f94d7594e22cbc2ce8bd90a4a15546be8d7515c535f601b80350af134de4ac832f1a6d34d61978d349af71b843a24d7989f21dba0a5c30f0212042c3968ca902f6052a25ec4c109792c065808a089aef130400c4d73945e0434025804715bd35b630a842e9abf053459a864505d531462f781cf18a1054e0aa815313220baa6adc4fd0f0e212432d86730d9f0e7c1ce80a50d9d2e862468ba096130a14584441380ba104a4fec45b13f9345e2d38ad692fb0c344be4b0986662c225d4c33317512fee27e8bfa896f0c1c25b49fd806227f2420ca6d10812b261aa8ac88d7f116c35f4a538782294a361cc970d85264e2ca899295d7005468b48b78d0e22da56fc03715bd150e02d8aea84e709cc2a14d3380ae082a515c5af040d267601d80fb012d25de56082ea8b1f0104085442f885e220c458878b0b1e07e469987d712ee23e6327867114e22f6429288f9073a096c4ce48f9945613bc27a864f14e22874338839d073e143c12d8b0911f134ce21787d71ab6321c40a442f8c9e29c42178d33165e28743388bbf0bce17bc69c8d449abb0b545074d45966e2cc45d24d3982f60a841d14d338b1e0cdc19f8d330b321f044e98b629a6710bc5388c87068a0cdc4ac839316de3512347cc15179910be2c78669071a1a3c5fc842f1a6529261978bf2885f1b042d08a710c9e2f6433885ef143a14045df8ae1165e07e46b38a6909d213bc5248d5f1ada0f2c48784c700ba153406781730faa0e8c2dc842e9a6729c45fc864f0e9a1e8c3d48d330f3e0cbc5158bbf1ab934ce3cb8c871a652fe619b833f068a321c6af8bf91a9e34e236dca6d0db53576277839d073e2cd460a458f8b1e1f5c4bb895897a72efc33084ef0dae155c5e98562982f25dc3eb4ae39aba19ca2c7c64f14e22b8c2c787550fca321c5df8b1b0fc20cfc1978673166235ca571c58f12dd112e22588488b1f163c075864f14e22efc14e85a9165e19a41c6868f17b2305c33983a30a0205cc534862309d22b8a60bc29d161e305a6bac3371a9d305e1a38345053a29a46b38b650c4613bc38e86e103ba) (ReplayFast.packedGroup 6 0x144c5178733077a1c1a099c8d714e6233a000c135074a000402882950266199c6098881062613d45b0813c828b1a1433e413d86be26d41b986fc82670cdc1a18b551102304c33382950d4e1cec14b805109e213d4314851317ae2c245ea8a8f026621da000c001061e2b1a000c001026b09641d240059102304c0958930800300045634003982604ac5d2400196c20c4c0288001159e2d544da8001062625fc14d8b550212043c68d8b4101060b9c17181ff141e1b9c609821f036500061898051026a0d7c37f813d0d72000400180050eb21d4406680d30712223209ecd1f074904d64bf8b55021e2d0444080a1054a04ac60a41338d0a25ea095c4f50ccd02fe3ed87d30fae1f544d387d080a301444ac405f8c9e2cba028c05100be01de19787c080e30894673405f80a2104c2178bd9065e1d8c03880770572017c00a812b027a02fa095cbd105722a0400d812b027e092c1128ca9145220f424480c380b602e2057c1df036d01de038832f00a2104c075842f17b2040c3f0805f002a093c0038189027a01da038c0eb00a20cbc3278413085e2f6402f8015015e0ae4540883b00e2050c05fccdd08b101c6075830f082610bc5e882b91502006c26881f9002a193c1978bbf10721d8c5ec85251ada19a41c68103028e01a405f859910360e0c50e86710a022cdc2f180710186035c0b88097044a077c13f40c381d60c3c50e8b370c9e2cbc0a540bf801e0784105820d0b760182057c01502061f8466480070312050c03bc4590d4a337202fc32f16c60146028805f06661ef202fc051085e017c0968129024203ac1878bd90c9e0ccc06984e3027604c439f8483002a01dc3ee88590b76354c3fe834514a219c428085e30a9602bc1ed80c280ef03ac5ec830f066604c424183ef0c9e2efc40187590a4a35b45678077143a19c42258501166e2cc42f188130a96279426087fd101e01c456f8b8a80ef03ac187864f165e0e4c1a3810909222b3427780be80e319c42fb82650bea0bbc0718b3c80bf014402f8a6909d235642ef8455028e034c5ec81990666033439f801508cd017e069833300a203ac217805f0fba193c5ec8077019a04c439f801519c201c419b86710bc602bc137814709f213ec558407786660144075842f00be1f74327830f17b203340a181450e7e00546708327066e287433885010bc601dc23e84510a9604c405785bb018621641ba87fc8187130440780c30082242a098ccdf100d030e2608411101e0f745c5407789ce006a02fc0d306662f64066873f002a338402f807118ae11640a384f909f6006a038cce1002a331c194801b045e13ec6b1405f828a0ccc066873f19c200540758acf0b520d4c3ac864f165e2f641c68327066e2874338844b0a02178c4098c5700be01ac2738ab080bf0cdc0fc8077012e0b2423e83750c721ff42da8bcb13ba127a028c0eb085e0c3c5ec8d6d020608e40f887cb0ea2193c02f85d70bb22abc03881350266035400586a501861eec015824b044e0c8c04b8099091201440b98131143a19c41d18b371a9904c6075830f068a2dbc3df40c38bae176455780710266040c09a80d500161a9409080eb061e29a4277864f0ea21f143e58bd91ada16a4015824b044e025c24480270e5a02e424c8173021202fc3b48670817f03ac2d483530c9e2efc5ec85251ada0d241a380c3017d01c62eb85d90491017e0f8842f0206017c3dd82b904a60934113822d04a2019c06a8013026204d404b806d155d019e005806700e2025c0998aae84a31eec15c824d045a089c129864f17b2040c12880d5077211f419383370ce2178c05786390f92163465443b9802601d45578087064e0cdc50e850118ce139c65887c884a31eec15c887480bf07c4217810300be094406380d484a3017c3278bd9001600ac1288253045a1a940998aaf08fa1b5a02fc0eb0b520d4c3278bbf0ea21f2c5ec8103077211f43a580d50176017c20b83c70951105e2508a530ac1017e08187cb0f8a1d441dc874b01aa02ec00980eb17b211f418785a906a607e43278bbf08a201b402f80c5068e2874338844b0a02178c2b287d507961f242da89870c72105c20886350fa21a942a383dd02e20dd45c587be868f03ac1878acf0b520d4c1a28349068e0e4c084840b00651d2e5ec847d0c9e01c436bc02d0953332422b43b9997e09263278aaf064e0cdc50e85011992139a0f8c0eb085e2f641c481f10bae17641dc8249025e04a40968a2508722c64352813f0496089c4108459091202e402d86d6849303ac1878a6909d2193c597838904722f646b680d3019a12a43818337143a19c4124814702e60e8c0878b3704b6028415243b98bb2175c1c480eb0c9e0ee4097812d144a1c0c1e285a90f5219c42f1844b19521d2c4d687388f5304a42eb85d9025e10e4352812d144a03ac1878bd9072604fc125822710421164244891281872cbc32486470aae155452980c316790ee6075830f14d213a4327838917b235b406980cd0e060ee42d484a9066e19c4124814702e61da61d1844b17a50926124832a8953331c1948439049235920f8c1f1049f13a453441f1871210bc0f8824f025e04a409684a90e822f4415c824d123a08b421c8820849f193c1c480eb17b2034c12786710bc603343a082b9015e1b5e66f8738849f0cdc19341f183e2)) (q (ReplayFast.packedGroup 6 0x22aa1cac12b110230521c9c39d072304ac4408b08871f041457f42a182f60a841d243838b4a0dce0e0820086bf117c0d943478afa15dc1fb83e08653194c328834685fb0a04147863b0bb2205a03fc07f11b9020622c84fb12190006000808100a228544274081942a02020d9c45d01872ff4452408183660b74061830f00020cdc028838d0ec220fc040884702fe13c451a87630a6630c4280815b0cfe1a0c34985e30c0a21242aa85770392098c17e89b501ae028c086408183660cdc53680c300020d7c194826704b202043b184130f820dcc30d884a86e71a1412f867d18c201a415f860304a61764555408194da02044258bed0c35020618781030d0a097c4bd867f0cfa31840438489108a1404302860317fa212441d8aab074a1f041ef806b02e620f400380810fc10d7e061830f0677053c5b04329800220fc3b081b3066e014453682dd01860c3c08189b5013205ec12f884b05420ca43b1833b108a0d7c1b986830bc6329c31043738a02150429b851f132a001c04b80d70fc2079417e435f8cfe140428f8995012e035c5cb433b8a362b943414329907220fc3b0834884bf1a1433f867d0a3e254a0d9c1b304be0ce4641882c84bf06cc061830f00020cdc1c68761107e20e440d884706820d0c618850104be1d8c19486930cfd0ca628083370d06178c30288490aaa15dc17389e684bf05fc2788533061e2db44408665146602a43288c268367030c19b832918e206cc197865506760cf419c88810cca2cb441287bf09ea0d24418835f0ffa1a1433f867d18c2147c12f435f861e304c5848bcd126106ce0618329061e31c40008337107e20e440d884506820d0c071835f109606cc1a4435f951e1404342867e8653030c19b897b0a361a1434185e3142a0ca21a4c30f1102304c09583478d1e24c2194c0010ec2212c41f883910360d041a1832907221d8c30d4329825622046098c15126205ec4bf427f82062bca061c0010185097e3af86090c061a9404b8aed00d2176412940c3942a2132040c859018501fe0f68b0680f71fe40698a3e8003000419b807b115205fc5a5407b80a222e422e845f17fa229420f841d0832020403f807b08c2116c4bd86851162097c40487cb0d3a1ca212fc2970c3d09462728934843f20643ed81f18712000e06986ba80030004199833700a2000c0f8406780ce094a001c3370002087c0018327018e0cdc19283330f7a089c116869d064e14941c9838d0e92019c61785010d0619fc34986250c4e094a11fc77d19f225c210fc001066e087c001852507260e346178501047d092606988ff0ea508fe19386830cfe1a4c3128627027e094a10fc33700020c94199821f0ffa08fc0da82f4847f2e24128421f866e0004193812917120484001833307260e3c1a08343043e0944401875909e200540d4809701321ad44f78d230d31087e5c48325066608bc128400380020ccc19b805103e20cdc0008325064e0ccc1c88103000609243de87bf0fa608b41138ac7043e146c4bd8a950d0a178c11f424986660924408869d178909265c48325064e0ccc08180650d3a089c3be8ac7026a129410fcc6512e104d66b5821f0a36178c54a4065864e01942528c6504bd019609a8324800700040018337071e0e44081832705ba24ac19987bd0fa60c94116822700ca1f4407181b387260422032c51b12f61a0c3ec86850bc6183c3eb84bd0f9216b430d4003866e0c9c09d833700020e3c1c983410686248419381291712331c08182dd12560484192833313de000c34e8bc5004735ac28d80d3078a12fa001cb551302200c407851b0d0609dc2e98a27156200540d484fb012e026423f86a30a961a7c260810f008a201a000c33700a2008c0f8833700a20004011832703660e5c0bd81750626040c0018065136a09541338249094a319413f89710f7d0b2654a899b126909fe5c4825f0d3a25c43be425f97121ff4659825181a61cfa124c17f064a087c57787bd0f7e1f44116851b12f62a54342823f8fae183c4fd87bb0b5e186a10fc325026a1a745e28b890d3a0c94116877d1ad625ec10f86850c36007210fc51b12f62a54342860f13f600742d78b1a826b204440787fd0a361a0c0b882f480cb1d643a8869d17123492001c001072a0d04440817b02ea000a011c001072e05fc0bd817506260cdc0288065094a31c44408c13025604d44da825504be04ac609888102f6087c3e28022843f0c9c5c48103094a31941928239043e29b4659823301a610d210fc12b1826220440f802280cb00041cb817b066e01441928217043e222c032421f866e0c9410b821f00020e5c0bf817b047e1f14032423f866e0c9c0818b89047e20ac6328cb31ad508fe19b8325042e08fc43d8064847f331c19282170472146c34185d3144e006c21d8b411102304c011421f80020e540bf817b02ea0cdc02882dd06822204609812b0c520ab45eb823f198e0c9c1928129043d08fe43b877f1261087e28d86830ba622ac21d8ba4836706cc56341f190321f6c34e8b89197506ce000839702f605d402881b306261e3c44389b504be01964408c130256008e34b86b1048608fc0118064836700041a0878f1a96221c4408c131586199a000c33700020c3c0a5813c82e3174c5ae414b864a0bd40da8b06827b0c3c1808832826b01441a18a8f01c6) (ReplayFast.packedGroup 6 0x278448e87390723319c2ed4131820604c44b8837713162e244e980ff0a360d7a098c0cd02610d7e6448324828301ec280851b151e07c2098c07b01a6051403d8bf3026601ec0d3852500020ccc09883ef02820de41bd87ab08b2319c04c8485102a16845e484e909ea222426081f101c62a3c08482ef166e0e642f04141864a331c19381b5046208bc00d8129028204fc23d809718ce316c168858d08ae0f1c396430b89f613e406980cd02820514670801a84bf0de419282770d0507c6199880e834f004c0058015028b0ccc39f41339a7a01ea040c4e9179101ee028807b01020c3c472408180a201ec44588b90f26020423e88e28103014403d81450ff6020444588b90f260ff446f86150fb6106446c8133095220640ba8bd11102304c1f688d108f2227c4d28b5b14790516028807b111622e43c98001034d04ce028807b111622e43c98001095205d41c940e983e22062040c05111ca01ee040830f00f628d446b407b81020c3c081830b00f612946ad813c80f71494040830f00f604f418587f908820df409989fb0c1e174c192839a80f70204187813d0616040c6ad8081061e03a4185813d0ff20df464b810314ca33fc04381450fb201ec33b8c6702cd0516040830f027a03a446b84f1028a0ddc4ab884c82cf133c4a6414581020c3c07488d70cfe140461840e9827a0c2c18787f906fa325c12f80e904fe021c63340e98ff2325c12f868506fa233c28d81668103020407481450722106402883db095205d41af888118260fb62468b4913c22d0438b87070e1e1ccc1f1851317f90e460408419072203a4000844b10f622a43c184a907fa05d40bd88d3000a18141ce82890fe607a41f6444b810205140748685091a040c254817306be31c44408c1308962ff41de8b4913c20ff4228cadd0e2d112e280841f083b13a4333414581d21dfc4528877028a11f4466414581d221dc04088a50efe0ff4465841911920e44302814506ee23f4422439181d20e4420c8001119221ec4548783105a038c254817502f60014177825707390e4604080e90832000402884a902ea05ec1af8c71073a22041c8841d0ebe207c002847d07fa09541448831105e1f7c3428605187616dc6154391800202041ce828101d21e0443b847d07fa001446688cb08f20954342888511290bf6529871701ba1c3c070c3e3145d0206040800111c20bf4070839108830ddc1cdc8fd10990e464fd84410ff10bf604080e911c2040c46e80e111fa213456381a51ab5038607488cf0fb2000441983f71aa234ea040c45101c203a446780810b6a09fe4f0889c8103020441980e10c0a268458340e18f220204419825f01121a1407081679572059a070c0e90f220204419825f010e038433c827f05ed038607488cf11ba14044f0889d0a321e44040883304be122404c8887116a1a1422587f905fa2654000839b020a16544a083d316fa081c0e880e0810303a446780011aa21f6442680810693140454740818f221a1455c867b0cfe182404087aa8237025c3d58c7a81d303a408d84190721046e074851b02360f6c29b89a5140a198c3208d670ac20f2c1a4453791b622b43c3887f08f90f6e00085550b2212a40ba8d7d073a22041ed812b1756359c60a43db8b2215546be888311620ff208dc11b01d3129430a80e907b6106443d88a90f060ff44698479112e16c44b64479883200041e585a7110228cc27a839f182605ec38b86970e1e1c7c1f2847907f50ff600085550b2212a40ba817b073a312400243db88a203a6074851b134e138c342897b06ee30f4304851b157226742548173121a13a44ab883a82cf1f64040c79108b202046bc890c81d310640748167072321ec454878308fa23520b3c51b01d212941c889a5072a28141fe8001073e05ec0ba839d07b61f5c40a88fd1a4e059a1cac8e11ade22721c8c0e900020e544748391088220c444188b111b630e44e089df073a2d7c1a9825b1ab90e46474839107fb198c3228bab1ace26fc23e439180020e74441878b1162236c6898390872b03a408dc0010f1e22d4443839511c103a620c8001023603a43f9887b11521e0c0d3c4a902ea05ec00282890739046e30a8419094a07e407481a70b6e181408d858507ba16c40e483fc81d300044d380e887fb000446b882d0b4e0f2c25482ef020a0ff20d3c4190a6e000446b887b11521e0c2aa8591073a31241c840e98d0a30f44bd8609034e1304233896302e6116407487be834f182428d8685094a006425f803b02d6025c1cb84890f7e1f241e580e9034e28ca29bc41911a5148624389d484bf1f3412f44e389c612fa273c4bf08060062271cd77097112a6000839e8923148469b441180b6104223ec0010729119e34284830a3628021a4c001073e05d41ce889d111e1dc444d828d069111561bb82f4872300041cf839d02ea05ec1c882a485fb0a0417e828f0c761dbc2eb881688a3000448888d6889716ec47d441f96e613342a6441d894a31c40718b8b151e0bbc22e851304ae26121cac39f073a05d41ca416780020e3442288390ec220fc20c8847073e0e740b98175072a212c3428c3d083a25ec13e8167120a28a220ec51b0cf61f0430183b91076139c5554419800224421fbc29707390f6e44082970256304c1428bd4877313ec5bb439788b2243427c80810c06))))) (q (q (q (ReplayFast.packedGroup 6 0x199c32986550e3226d422283fe817f289c19240458066000440688730ef622841c6806b117e1a144618c85088e0ccc1fb897f06820d0c022406780ce0004406833300de01ee47e884280df0ddc33e82f502e20c92033c0330002203419988730ef622841c6882900d6019c6428447032205d41fb8341008b352c371804480cf000445f8829101a0ccc08188c300ce210c1698339141222f428d89a715720e7c3e781730772119c429801909f21242033c001118622fc414880d0666040c03388bd01c601bc0b986670cc613a43218b03083d01be0008921117901ae199817f12fe0a545bd891080cf1294000851b12f630f41bc837b127202141cb87ce80cb038c3e8406383d228ea028c43f0e31011660986670cc60ca42228243048a06b41114033918a0006000807b00a200cc197884e8067000402887db00a2000403d833301d1000603d8001061e04f4019832f109900ce1bb814a80470b4c04a400180f6008c03b8023026601ec00083330f7a00cc1bb898314d60c9c34e80450f76018c57787d307462d3c61882810fae140454a867f0c0a1894668806701921d22031c13300f60ccc3de8377064e0114081852500c604cc1bb80450f7600043eb8b4f0b5e0a741c78b390f961f1457f89c900ca2f24565862309ea13bc5d6406582ea0a746b0862280c70ddc34e868512f619f430281f2808b0ddc4fd897105ea1f5406481c90b22155453f82c8806704cc022803319d21f4a022c7bf0f961f1403d80010f762ce42d4835300c60b5c16a804502ea0e644838d00808b2ce41d18289141e0d42019c07b0f7e00cc0bd81750f961d443e283330002011403282ef05d6042c32286490c960b5c16a8bbf093a127c2778021120225dc5ac8d4b04ba1732032c07b073205ec0ba852502661d443e2800101ae038c3e8851b00ca04d2022c7bd03f21efc3a887c50fae0ae402282ef05d6042c0e4864b05ae010424f820f0042163403540458fae1efc06b80e30fa2269c1164033826601ec00083a303f214941998051021e04244cc80d701be038c3e8851b00660a3405f804500de1f2205fc7cb03f2337c35440658b2e16b43ea84bd0f9100ce3e587510f8a02fc152825b04ae23c417483470c961c3424f80211581008e03d802300ca0b742098133065e03f43f080d9108e01ec1978001125a0a242788acd186205fc59c883f13ce04c459b803281b301ec19780230266104c03280fd0fc2040c06c81730283020400340fd96c607844aa8ca101ae163c57540d9826601ec011832f00ca000408180d90fc22d3c42580fd108a04c603d832f00020e8c1448d1b167220fc205810881fb1a1428d8c3d12f62ae4304837f107628a40cc800681b300045b181e117d5019603d8023082604cc03d8001065e206c3b08839107e1d8c03287e116720d4c690806317961c8432282d705aa2efc20b83cb107a04c45a780fd01b2211a098c00116722f2c08181731206001a07ecb39107e20e45a783a310960a0414486850906283c52a89df1091019603d832f00ca33a4423406580f60cbc40d806502661d8c000838d026205d40bd83991036157429288390ec203f442581358c46337c3968b51072504c6099807b065e206c00083a300ca15740fc8763107e0e3407e884b1a720a3466f872d0212043c01080df0d5103f63428bd1157219ec555883b0c120e02037c4c10971019603d832f0aba1d8c33f86830d0a178c42580650732186a032c00107460a04032806f181e09dc125406b85aa0024629406580020e8c03d832f107e20e43b08239019a24dc0d48109021e037c0718999108a146c4bd86830d0a178c60b828d0106283c373802104361284251849f09ea197c32385cd1749018e0008b391731008e0318023071233a45e24063804601ec67489808047008c0318239071203340328983026601ec4c5837705ba1494081823f12e20e6407f84a50269019606683890472040c032837b01fa1494099800100a2034c3be8b1b0e5234ac38183c50b520d4c59c8bcb1a42127439984ef00d62a3c3a9851b097d01ae59b851280cb03341c48239064e0c9409082730efa04cc19282170002034c58d87291a561c0c1e285a913de0d4c59c8bcb1732127424f8b490c8a192416a84ef078e0f2c48087390b9a178c33e86830b161a1429f853b0b7e1032031c52500f6040c03182dd06ee0ccc032406380f6008c5f9814100f6069c081838d00d61eac1bd825f08b22fcc00080d3019a051407e830b026206dc19581c903ea04fc17780e303e212fc25c84bd134e15fc2c08063059612cc2a280b882630c8c118814716a632ba035c25f08b20c94663832706be19fc1188129001e1a1400d809705960b4427d806b08fe152c05c8457080e018a011c525026601ec081813104720e24066802305ba25c41be83771316035c07f84a502120e6409a4023804604c2116c51b09c5008e06683890a4a00040698d2b0efa1c0c011837906f608b401c803d04162fac1088281057205d40bd858d003a2f24654872d0c4613d41c9c5e107a611d41748ac10e4108b61c48433012e0e4c15b8a60804703341c4877d01a614940008103064e0c946638129125608b41c98039007a10e41058beb042210ec5e8828102ea05ec2c6801d0046038c4f085e105dd0e4e1168227071210a441088ab056e) (q (ReplayFast.packedGroup 6 0xf401c820b007200f4275828105861e342d082110eda00bc2dc85ed03f5098e00a8d8308f60c2417582ed002a002c00987851b061d6c0be877702ee05fc3b3847b061200f401c876d002a002c00984f1159a098c20d83310e7e24fc3ab86b7120d098e27881770eee05f4017826302fe29a452d449188fe1294265448f934600942b0447f891e11fc248878108f60b7401f8c0289230054005801311fe1d6a247c01508fe360c00580130f0a258c3c0847b0612005400580130eb62a3c07189ea87fb0c241fe447f802a004c0058c4e88fb13a44a3447b992e1d7a23cc00100a911a63458b7288cf031c18542519af617fa05fc67d0cfe02fc00b8251064d116632a8cd688af09f4309444b8932193214fc473053e188a223cb8715aa272c35e89c4888b0ad44a8444187fe304c4ac866709e61c1c5c141198b0604644a4443f898a28e221cc3b707620aec231441986c2274a159c413032e21bc23182b288270ec41db82c708c5102e24380890b7618f46378520880f1abc3a2438f866e0baa0fdc7d503f60e3a1ffc65309da19821fec17717e10fb61aa8c5087b7196c49943b983820d421c9c39309e629a21c9c64f170e0d3c50e86710a0a2b54608437f87260bb41bf80790516061400f8ac10da10e4e131837f97862cca135c0df02120cec0a888ea84af27f408741fb83f62372109c2570d7907ee460826b06fe1f540fd85a911d21fd4161821314fa234a109c19b0d160eda0fdcd7103f620bc135821307261264396439389de13d4184837f066e22b443f87870726193417585590aae036c48083d3093d0e4e18484f109de0e4c1bf8337115a21fc3c4878705aa0b5c17282d3164e21241b3846311be0264338899104ca1ad40a8810887270c2419b887f0f0e0bbc17480df01b6038c16a82d3164e212439983670a22264446f421383f620bc6b887d504d60c2456683370f1223fc24e84a31196192c24783d107960f4c17582e91132035c0e483930fea29a446f83710ef223dc5de805b0cee139c109439386120cdc32582e9115a21fc3c381cb07710dfe32a864f10920d9c46f426b918209ac3ea819b19d2234a159c2b3075d09ae1d883ad11ba1f54460878906fe234c345868911be193c13587f5056a23dc40986630662248c424426b91b623a4460837f0faa0a041c688ad10fe256453484e909ea13bc5878623084a1a5c37c871f128e07e41898325066a09ac11c81c113d20b3404c847486ff1f541c688ad10fe1e242788a7d0caa2124193812911ee0dfc3fa439187a61a7a0fdc39303f621241b08391136e0bdc6a78c64878b0edc1d8836b11ed07ee1e281fb0faa0e4446e80cf0f660c4450587f4878b0e441ed88d303f60f143fa8d1114150f6e1c888cb0e5e23021e2c65507261e241f688df078a1a2c46d8b2907b60bd417b81c903d6035c23488dd0b5e0e44465839310fe1e1c1d6828111822efc58782070c4626540518a6287b70e44465839310fe1e243c383370fd6287433880990a1a143c57488c0878b0e4c3c483c50fd6068c1db878907261fac46e82bb07b50f161c9878907890fb61c9878906da1a241e2c2f503d611a41d8439187260f1417b82f511ba0e443fa8cc503f607ac192899d10921f540cb884107b7204c198839887230f144e981fa82cf0bdc4ce8a7511ee0eb40d189d314f626dc1928a67026e0944119842b02ce0e4412943c587260db446f83611092195419b8a790f120e4c1b583c50fea23dc3f58d110faa07ec45181e1041a082c02d81670d1616f21e2c8dd07260db446f8361109219543c487eb066e344446088ad10fe1e1c2d48353143a2efc3ea819703f6001c59881a909d22b341dcc23512010e6e1998c1c873316a41c04393872621821cbc1e11a66295a1c9c7d5019e230400087b2871f0e3c06787b2871f218400088c08707202c04b8069181a157a028cc130cc6199c31186530a5601421c0c1c1137908fe184859b07be08fa1bfc5a91812190c32886530936242433383d1129d0d7e674885a86a330242b1434780ba16e41084329982604ac440871685fb155c2aa82fc861713944ff42cb85160a7c35c42c9876e0ebc0ce8462822304440628b24854b0a7c10342a18cb62fa2024c04902fa043214ac0e3091a12bc54782ed1412074c0e7815b17862b7a146c59f1a0909de3d5811b0cfe09760b48326848b074c4ef899305da099c616423f81c62e2c5f08a4f096108d6328866084631c24391422d890e18f210dc235036d083e28384b083e70d8c66141f18cce13cc38b41a78b6e1c120bdc48d0116143438b89010e1e03941f184ae811712344ca84ab01ca022a0bac2930705052e2db89a8828b23f441b41358672246a099c41310020cc441b40ff82c203fa098c1310fc60c443d04131861e0c343cc411d865e195408e40fd87be166c2bc40d9829e2512064c461199e17f2033c341050a301a022c66900020e3408188a10ef620341998067008a20a406488bf0d2605fc06c837d117a132c1d28295050a244419b89fb05ee23041f580d711fa0cdc4da85090292317c2a186c881b300cc0bf80010666325c03d837d14ca021c1bb897113f60bd406b88c10392354c449859b021a155465183f50ac103260008045101a0ccc439877b114219a41c685250d0a230c642819105420fdc0ba8c130cc6) (ReplayFast.packedGroup 6 0x78c1f58c44834f078c0d3443183da2e02118c43d07aa08c423a4121978a235c46a8121112e16b465488be8243235409087f310220a4c46b85af19ee1ec418888a910f6186c45f81c10bf606943148351164217fc2778b1f0e79048646b88d50b421f4c357843102420dfa357ccf70f62235c184830f105a217c0f085b117021a32090c5550352235c4088cf70f6222a443d878313461ac40e2823d06622604311861b108e217c2b0843d0bd6179445f88d91286004c0b281210d5e2402218c8d508621ac43e9881106622604423885f196e118c19380af0252025a358c8d70b4206a467b87b1115221ec3c189590cc6236432086550ca2194c42385610ac6199c0128443117e0114480885f1286106409086af93de20b2218c7d3002e33dc3d888d706120c3c416885f03c208342d88431125d1ab6007801701a91a962dc83af033a15aa349cc4708fe136425044b186fe12c2031c06309c601741f4468f8b2a15922fec2670bf9199601f867c8c730c143924369838227a20c5c36903161362314c5af038215a41e882930b5e188c0e0878310f6345c1008209121215a45b28c410c820f4c2f08475166a1c8c356869f170a0132313ccf70f61187e30f87d28c4300fc33d461f819e183c3d8461381c60c3c1a28b8b16020bbc1ee85e3039215cc1f5808e8c1f000445f460d80ae047a305c857131e076c06d8b468c0f118c19343698b160ebc1b485828c0b148402b857e8c03072458a82e88beb08f430d42fb874e0bec2df447188e21af22efc3ad064e04a42df45d5876209b40b080b5012d08be1ee83e711de2332057c22f015d15ee102823d040d0f1600b8229071215ea168c23905a1057e231809702be0eb2005c00b0789046600581188873002c21c42b380160aca209c00b0825059e00581668707002c1c14277801609da164c00b0591046e005811a8ba7002c63345c38016354a282c00b0a09160e005858289c7002c27145c180161c4a006c00b001910c600584308b7f002c47b45bd801622ea2dcc00b116d14a600585288b6f002c45945b58016229a2d8c00b1145166600588908943002c2504595801621ba0d7c00b035d11ee005847a8b1f002c42c458b8016209a2c4c00b10d5161e005880a8787002c1e14433801610ca21ac00b086910a600584288b0b002c402458180161fb22bfc00b0fd509be005826e8afb002c3e6457180161eaa2b5c00b0ef11596005872a8abb002c35244d980161362231c00b08c5025e00580968ab7070468b455987c2156a2a3c35300262b344804545903a1efc669883086bb16741ae45438f4a00043ad44bb8526186a208c5bb090e10420b6c16d0975115e304836f0d01002e0058790881715ac22b43478ad6102a0b3c56b02cd07ee1a381fa8297052c0fd41a7834e07ea273c56b09cd018e03181fa8a832c740fd453f943207ea29dccab03f514de64981fa8a4327ec0fd45138ad633b2284cbcf03f5141645781fa89d726340fd44e58ad6252a271c8f303f5132e30581fa898b33f40fd44bd8baa07ea25cc98703f512ce51181fa896324a40fd44a98c1a07ea250c88503f5126e4d581fa89232d6c0fd447f987607ea23dc86d03f511a62d881fa88a32c2c0fd442d944207ea20fc95b03f507be0f781fa83cf079c0fd41e383c607ea0f6c1ed03f50f9e1f381fa8813181c0fd43f38c0207ea0f4c1e903f50fae2db81fa86ff16e40fd42e18ad61702124c5b503f507d62b581f48143162c0fd408f8b0e07ea046c58903f502162b588e8807f18140fd40398ad60faa017c56b0b7900662b58018802b0cdc48d401389de2eba005c085011e023449c803900161e044b184c119be1dca005c0150026002c017876b000200f655b8748805f1234252803908f6005400580130e92066c0678d830612038c54784af0a0202843ae802f0e8e1a242a6854f099a10241f7803f049100be01c800b002600543a480cf0eba02840cd82e10d161e346b780390016004c00a874908f6033c6c1830901c61d74327819b01420b843458bbf151e143424684af049200bc01e42e188f600546c18a8f0a1a193c280848d01c612bc18484a50072153420f854f099a10241f78bbf007900fe23d8a8f09a614043b984690f1a038c24680150016004c27a803d0e8e1a242a7846b0c32178c216868103f60cdc6ba403d8f1a11ec071808f007e00f43b687770cd2193c1f98b0105c21e241f185870e1a18442e18706805f11ec54784d30a02002c00980150e92066c3b984690f1a123407184af071a14943b68777005e1ba4344879509ea193c28783f316020d5417087890b721d5c1bf8d7285c3247c17085710c990fce3b687770bce17ac2284249802a002c0098749094a0922131c6f70669028600a800b00261d240678d8308f62a3c280848d01c612bc01c800b002600543a4819b093a127c27483f30ee611a42d0878c8073002c00980150e92033c01c403b840202841024039811a02140478039002a002c00987850c96284c49c4039802a002c00987850eb600e42488781007e00ec6838c2e8427012c542421180960c246a089b90426081201cc47f099e00546c18263020a11ec06d800b00261e140bf876702ee05f4184876d0eee1d6c01c87570b5208441a981bb120e2e645078259040d084623d876d0eee08141a98aa88073))) (q (q (ReplayFast.packedGroup 6 0xb4507445d805a1aa2207cb41091a2d24531409181222a720c5c18b0b150b9632482e50af10eae242840e80e316541558070870b16a439642fd805a16a42788a11046a2efc2a3422b871214a41d6836b0afe01a4125822b0bb610ac229845e85cf0eac03842258b32085e1d883b706d6161a0c2c0cd01a6033c227845d0ed60bf43f1886502620d7c01687a1002616a41a9876510a20e2441b82e7103a19540d48385042e01f412a8185039207b42aa8ba3189215dc14685f30bba2e7a0c2c1a910a21e843b28af519420be4635809701ae146c0cc810b0212012c0c288550da61304242869f0a9613a45664217805a1e842d4876510a20e2441b82e7103a0e1432a8461036e2bd465082f918d6085c112809701ae146c0cc810b0212012c599885517721304242864b1206152a230c02d0b520d4c1c488370caa06a4428876503da07ac2aa8ba30d321ad40a48097033205021c2c0470216043c06b80a5141a0be2173c02d0b5219540d482d306a62e1c4e5801315a62ccc05280470216081c06d81c905ce0e1469481b688bf04e40a342fd819e11743d0844f019a034c3b5886508c20e2441b865503f206a442887650b42117c43284610b420e2441b81a903c600b432a81f910a21d94009872d19522efc1e9885506fe023442e82fd174600242b14461871220dc32a886503f224f4431846107d6078c1064461835221443b2859108bf15544d1872d17460094004445d819e113c067800101a603343d2838908b728543cf444f8f36000440043fb8a36130c25a43d991ce1efa1ebc18f012d06ce2da857f03ca0bd2061c4850346048202fc1e113a632842bf85bf00b6082a016c02d09ca22d2016c8b508c222d4450845d08b600b41fd888e805b00b44508541090500b6016859f0366223a016c68b00be092401683d880bf228422f845d00be0f5c014844f0982030a227c8a108be117420a83e70185017e344844f0c6a00fc02f41b38d16120c12488a108be06cc206c3e709821032344c8b50d161a24230468b8a822282230c46111611a26307805f80be22e22cfc8b50b3e2282272c59109c91186230845b0b421862272c55509c91a1618889da8c53146c55c4627890618fa2cfc45d08b60fee2d383fa8603025c26c84090c790a56182829480d70c04035414582660512109c59f0425187e1b3868e8aa3058c60d44578d0e115a292c5250d19132629284c8899f1494267448b8a4a122a090c5510241152e2a581208a9f153c090454d8a9a04822a4c5490241154e2a98120833f067c09041a3834604820c4c189024106360c68120831f063c09045178a2e048227cc4f9024106860d081208a7b14f409044c389860482260c4c10241131e2638120891312240904485890a0482241c483024114e629c81208a6b14d4090451d8a3a048228fc51f0241146628c81208a37146c09044fb89f60482307c685024106560ca81208333066409045b98d1604822c2c6890241066e0cd81208acb15946238594811b0f9c046454189e22ed21fdc3cb07f5139622e84610ae9111664288c283e3304c0f84319869e15020b3c33b18ed04860908d490c4e040c45f844511aa0c6446c8d6d10be0c4c0b387f3024222a443d878311ae1a343e985b914d220b42748599000d0c6646b85850caa111446a88bf02ce1fcc5df85af115221ec3c1855519ea198c2728b650cc22e8c2b08ba109de193443883190bca17322c2c7d3019e111446a88d7117e059c3f98585105a22a443d87830f6216e632a85af062633d45b2866109d2001c0b989f68b0b187c42f84311789111667b8444893b0e741cf82891ad1111646b844511b222fc3d8800110be127409082bd0fa616540a18121049608945e2449d893a059c3f984a1849e001a24ecd2f0241111645f87b10242000442f82bd0fa61a1c2de41cd893a191c00984a3046a0f2c2a38707039a1c345ca42a98d0e1a920b3c12109421f4c67b87b102ce235c184830f105a217c5e282b50b62083403884450c5614a20b3c8d719ee1ec4250830918e5045e15b82a9012d03fe2c181e5022e252206ac1e903ca0ad406282f101aa0eb443a802b01fe092c0b38c0a894312843e944a9856a0eba250c121094234b442344a18caa033c3d881210c3e217c15a887b0f062f1445f81a900e20eb419b84a1042e06d449f820d00821634087810b0026053406b8955105a0b4c06d8321070a0f4c39644a18242187c42f82b5178a01c41d6824b036e01a40e481e10ad620b442b88d880e301c42ca446981da25c2139c05714ad077e2dd8c68824333dc3d881210c1e217a090c273108e077c090881119b623642c281210d0e235c0ef88bf10221fcc23f84a909b212842ad889684e7077c234827303da2f12139c4690392235c67b87b10b721fcc18888bf102222a443d882d04e60c9454c833703820d4c629803b173111a62dc8cb5105a235c3f981df19ee1ec445f812110222a640e0855b0c52225c2348249011916e60ef81210b0b16b45e241df917e048446b86b10b7216444238ca90fa62f1444b85bb196e31140da81df0b0916e62dc86b1024222fc62285bb09ca225a2dcc81106621ac409087d3178a25640ef88d90b2a16e235dc1c918891ac63f981a510211abe5ce8207008e1a8a347c687188e1a3c05f46298622314c2ad82948b5b) (ReplayFast.packedGroup 6 0x1c440680b5118a0064039885b00c60ccc64388c719e61eb402280e482232b5434740fd8c9e0ba43388a1d039e308a072c3990fdd01ee0e480a080e701c440680b500e62564463861f00f501ce19887cf0566210a031c30d061e0c0c3f787ad00aa20a4463895f0a6e03d4031406b8906146c061845707ae048200cc8c5003201c454f880c8033039442d80fd016a006444987ef0b7623142c8855500d618f42f186bb0aed01ae072885b01fa01ac00c8893016a121c03940e580d61fbc67987ad118a01c407240fd80d61fbc67987ad118a02d403882c310b60396187804480d71fbc05a88c700d60b0c07e885a80d733cc3d688c50fde02d400c8893022203944148071101a1dec439811d03aa01ac42d41d5918e01c4406895906621f3c0068842823b02d400c8893118e16ec24180fd0c4e18f442d85cf0816050a088c2c5068d03f60388c871019039646380b500e22034643885b058601be2bf83ae803302d41f780e5117a01bc41480fd10b618dc3f7801905861c4a00cc3ef01ca22f403780190222133c601411180de20a407e885b016a0fbc07288bd0c6e1fbc1618019076e300c088853d097d03f60378829118a01c44068303023a1fbc0ea80fd0f590756462859100de20a418183ef0032039445e8071101a15543bd887302060154463833300ce198c2b0865307921b441fd411d860607041ae40fd901a321c02288c680df01c440680fd10b60ccc6438663118e1954037884281fb01c440681a50fde16c43e740e5918a1554072811d118e075442d836d01fa0bd20eac0e5023a231405a861500e2075440640fd839203f20eac8c707be0fbc2c885550ef632940e4845505f20bd442180d7066e15f42ba832d18be12bc04c82650c96190c18e831b02aa0864064411d80e2203408e8c8710b5047646280e5016a2bdc2c587ce81cb231405a8071101a20a408e87ef01ca231c0ea885b058608fc3d682c912b20cc4421423f87be0fbc2c8830901c62e2c5f0866d18bd0756309805481cb2314414811d0fde01c4406877b059a075411f87ad0552216c1ef85910aaa0ccc2b086631826190c32986bd01ca12ba154c0b505860aa2166c8c50aaa03f208ec1d3194902d64628071101a230c08e8843016a20a416687ef067e231c1c9885b088a0d141818c06872700343e7433f918620a416687ef0b420cfc42d894306ce19fc1d781690b7d0cfe4618071101a0a5c30d8b0510520c0c19b839d0e3a1f3a166c071101a1dec136c26d04eb0c1c56282930382168409186230c36082459085fb0ad211bc23680210bfe0f54385874284db0c1c14981c10b42048c1f68623041224242b4846f08da11cc010864107aa1bcc35c40b5823a210c038827506c231fc1d88551016a16fc166826d05e909d608e884311861684038880d10b6111430d85e3193a321c463424d86e215ac2df824783460eda0b1c57f0346002a091c5a10245050e1d783b1031e16fa091c1c1052608242b48623188200841fc8230823b01c422c880c815b113427f4075831e068c2c380738ad60eba038c8c513da210c32a8be300e201cc08e88c3057a094c210802b015a050c03a411d80e21f3c08e87ef09520ad45de824d02460eda08ec9ed108619543e7822510521984274877b10e60c1c08e83b70336064c3d685bd0726231a08ec2ab0b2a251a039c07100e610ec4f688430f9e058c414811d10b6210c32a866109d2033c4e682ab056a165400387ee823b0b4c3bd8873067e0ce408e41638f9e27b44218655044a2f8a091c16304e901ce4f68843024601c412980730f9d048e4618655057a2f8a038c8c50f9e01c42ed885b035e16f40c3858680e3176c42d89ed1086231c3e782251052033c3d6830910ae072409181b700e2091c1db45db93da10de50a8842885710ac21b85da8e8b0f9c523472b8aba18ea394c18f0346025a213c6610c82109a19fc30f067d1c7638e833310191c764e7832f10851c4e61f87ce882b120c20a46378aaa23140fc82e111260c1c0e9859d0ef6264c48485e3101a0af431b871316ca15842688a89118e193c2f886bd05ae193406082ec8e33074c0258213051a2a8c0df82830522117a38bc19b07651c4e2ec85d710a509d613a80968c4f16ec31347098a3619fa383c51f0cf209762c7863c822f045c1bd825d0d051c1607a81a1023e01642bf89d88b17066c2c540298906092426083e7060210342a98415148a00a2180c5b90346063c180470387aa1bfe38484b48dd72ad4027469b8c1e0a042ae839d0a3e1a6a374c6f307a907c604f86a4805b00b40f8449d805a12720e6c02d03991abe01686ae888300b42204051805a01420bdc02d02f50b2e01682ca865300b41944245805a0912371c02d15f10476016811c80d700b40354417805a105a36bc02d1201001601680048d9f00b436746d3805a2c22368c02d17511b360168a528d9300b437546bd805a310a35cc02d18f11ad60168c148d6700b448346b1805a296a354c02d17651a9e01686cc8d4b00b459946a3805a2da2350c02d17311a5e0168b668d1f00b4498468d805a21c2345c02d163d109601684248d1300b434b45f3805a1a822eec02d0e0d167e016871c8b3300b43534547805a1ae22a0c02d0d69020e01680828a5300b435944e5805a2aa225ac02d0e2d118601686a288bf)) (q (ReplayFast.packedGroup 6 0x902089c4c702250ace307866484e706143de421b850216da0f2c0990afd07860f08103089e20320f0cd0b0f35030606080e3092d00ce2c2803280af16e4019c7290769002e583800b0ff2015c02f889d0b262312005c00b0065015e005805700671edc019886480af1fe40af80571139057e0f4837f05ea0dac2bf85bf0a05015e4628d6f00ad04560f4820c80af1fe447083eb03d232842c7820c801f16ec0af400b83c21fe4005886501d6239407a84a5001e0df4139805703d207ec31983e904361f9a02bc0f5094a00e40058865118a123407588e514ae015c0f28c0512aa0e5c05b811508c909ce005886501d623942348d7f08a9086e265821a83cb164c44e400f801e30120f0c7f9180a002c43280eb11ca09cc0f08a6f14ad044e1788279012e290c08941df820601544af89f083672d24598819f8bba30ca0afc05d098e105207ac0cb19b203d44aa8c988227067c08f405380a6085207fc6410aed00ae02e84c7023d002e015800b07f203fa015c1df03c200ac60240ed8c2a1492015c02b03be07942c181b301da044c0af88d0836703d430681b282bf295c1b682c10759044e076802b03be07942c1811302be03c417885bf0759057e5bf815f023d044e07682b303be07840e4811301ae2dfc68a411387be166c5c940ed8566077c0e482df05c6035c07881130b7e08542c680ed07be2e4a076c1df03ca0b8c078809701da0b7c0f081c9056603442528039078610d421984290e7210445488b7485c7077c0f28583005631740f082e285bf077c0f2858303c200ac16f811f18ba032c02b81b30ea50b7e0ef81e101ea343a0efc2fb0416015c2bf811305e504662dc88e080570464159802b0b72131c0ef83ad0afe015c017821483bf0b041d386da8057077c01582c103661322015c2df02320b0c21d857f00ae082c10a81e10c6228dc01582e38196313a0efc1df05be0b0452b852485bf04641d6836d0a490ace0f485050c0a082a0c6c19f031a025a125c485024109060f1808c82cb02742dc819b0496120c2a781650a0200645478241000e332c3cc424b813a16e40cd84a50032033c266854d0a022a3c125833108421e6a125c09d0b7200640cd8241094a1e7c2668a8f0a021532120c09d0b720aca0edc17b0f2e0c243e78a8f0a1a00043278bbf013a25643e1864f01c6042418e817303b61f5a107c3010a9d05ee0bd87c303ef040c02a417b813a25640d081db0fae193c3e78bbf03ee0cdc1d682810b422c3c30d85eb02f507de04e89590342076c3eb864f0f9e2efc3388ae10bce05ee3a887c501a2032c4a08749035227841e9817a83b70e342dc842103560cc43de41ab8f86104c3e04163890618d204eccef0a0e058c04e82df132902762838163013a2ff20b1ccf30f5a0c24071820f013b141c64f8cef05c612941df864f03ee0d541a78345068e092c04e816309e613b40d584a70c9a0be42e283e30e1e12d20d5ccbd095a0bb424a857307c61c3438886c50bba1b842e48663066a09040d581db037e1a621a3c50705c60d541ab8adf06ba15b42b9834683ef07dc54587ce83ef111467783fb081619ac1f783370a0e0e4c21d82c3032616540fb84f10f5a038c62f842c872712941df83fb08161854677834f06aa29a427884ed09e61fbc42185b30726273c38a85fb10191116677834510b613c41e58a4c88770b0c1d6440b8a0e327a1fdc6690a4a29a4278801887f30abc2c1439399de141c18381d30b3a0e4a125c24b0a5d0f5e0ff82a7037e2a8c34c439386ba0d1c171c64b05c612b21a3c34705d90d76283864705f212aa1a3cb4d12b90be6320856f13c5077e16181de813b026c04e85308497029c2964237840e15ec15341638a0e2a1a06ac29b156503163dd87cf19d208dc06a80c502c508de35681e112aa044c0788aea81ab1d2406880d482c70be429b8b7f05ee07243ed8163152226ca06ac2b5004e00ac43a820b0496079406a85d112d608da19fc313000d0cb603a81ae83e304240f8810a863b1d443e280e304d60424085809f0d4a30441aa86708637193c50e867105d6179c0ac85f315590ba65e484f509de0d3c1848095170e28741508b430bce17cc39b42e783d232d2166c5ff0c390b2607180df08c2117c3878558858b2b044bb82e901b6072c34c42a9846a2d9433086410ac2281c1e886d684b3073c2d48311040209642d4831118a60ba2152c1c315a108fe02382a48433000c3fd4165832a131c2a9415f80ba227a001c9f10f72000c08ec001118d000e00688670fb6231c2d88165109e195400180cd13a60e9c1d48a7d0b7208ac0af400d918e04744f887b90002219c67487db033600341db884f056a057e22c8818823b27c43dc8835023a0f2c44f800110ce1f6c10c881908b2213c0af81b58b7e0b04094860682bf27c43dc800110ce000c5e484f103360eb462b8459109e057c09fc05b090a02e4105813f036a0caa10cc9f10f72000443388e50fb60c241e983d10f260ad400182e700262f241c483ad0932213c19b865505a60bac32680db0d99047608e87db13e21ee4000886711ca128c4a084e909e2066c0ea88e30b72172a0eac5a10e59047666f88e481cb16e421040b583d2328427140738bba3462028c33300a101c60cc809680a301441d2406b89d2001a031c4c100d50116274854e8033) (ReplayFast.packedGroup 6 0x5f408280830a82081c10286ef00d6220c1eb406b8c2e01ac296407383a608fc2988bff0c2e007c1644065860e074c09a807300ca1114681858500310196039830703a6215c4c988c703a60b4c17689c1066e04d42f1845900be019442d407385ba195459682d3060e27041a6833703a60bb442b89cb026a264c2f1844b00e62efc22c805f087e01940c2c1850f8510fe4c985e503a6167418387b9047e004c5eb40738caa0cdc169807300be113419c87db11c6066c21f444d8bc60194226886280cb1614340851b0a3e161c38b80650f2d01ce198812b18262204039444b8896113c0d08585035e116402f444f860e04d4681444d8bc6183c210868110ba14042468bfd0ade1932225c30703a6111642b89f086730ce44bc40e581ca017a21fc5b9123110ee28a8530886b0294342443381062f7a216c71115aa166209bc589026d0936146801f1721050e2c2824d0285015602a87a08603120c124830085f70bec17b44298902017a210c60f0a361a0220ac3d114622efa208c62304b61862206c6870d250fce1f9876e88171ebc00088bc82a31804106414d82a2053447543f986660e7c1d283430da50fc6241860f0a910efe14b833300ce301c1d28c130256220419b83430d061a3c2f18cb887430ccc51a433b866630940338c7d0da10cb619d81f085bf13cc33042bd8ae21a0a154c4850a950a162d581d9879623d20e8c04b0b562bc2019c51f00650736235854e838f0d9c33e41b1857a017a0c0c04b0b462afc238840082ff06b40e340a7814e186a0bcc4f1159a0ffc15440c5890615a44d183c704921032006c7d90caa07e400687bf018a198c198805e801b19543e2800d0f2e198c198805f0f9e29f40e687db0b0a0cb2006c7cf0caa0c4c53e800d01e703e43e4400d83420b7402e802b02f2021c07987750fa216140bd800c82f316fc1db820b075a16144fc40f585d21772016c5a702f20a1401681c1061a0744100402d8b4e0efc1e5802d02f20a142aa83b5030205fc60380f5060620a20c0c333074105e61df83c9077615542d38d7d05be15d42bb83f107ea10440bc86dd07aa0f7c19989bd0da206f40ec41798b4e0efc2aa82df0aea0fc41e483bb1afa0fe40d886df0dc2102c2cf83df02f2060423043df87be14ca205c555082906c62d385551afa0efc1dd83c905be15d41f883f907ea10442bb83cf0362193420585dd082b17344d1823b18250fe61fc86510bb91046147830d1535102e26d84d50a5906c60d88ac103b10fe626e84d70a590b7e64d83bf07760f2416f43df89a614c21eac1790302150216fcc8706660ffc6098072805b0efc1e483bb0aaa169c6be83df194a15d42498265034a1b4419989a3005a06f436f82de878708f44d143bf8aaa169c2b040f58f5a03d43f743b584ce3472038c18900e10e9e14c899e872f130428d8709018615aa0a9c17706ae054a1c9c17d1882043a162c5a90612074c4c98adb1a120f8438682c50d322b0413381bb05da00ec16443918b4230721aec5530cee152a178c60f0c51017e02f880c85d7165c2f642e98b8e1cc2165c341180105761a182ea82a7037c0a9850b02b909ce1ea8021021d065630c825b0d9105962ff84250e85029e2b08bdd0aaa17fa031c6510ca612d202fcce9014e09cc0b281951032193c1c6881700c6205402f87fd10061d643de80cf0f360734534833509ea13bc37a86f70be6155c0ea835d0895073616982e8832b16140a1856b177a1ef20c7c61b05e218620b2c0a700c6205440b888103f2200c3de80cd01a61cfc0d48c130256198c2d081d5096a271c1e986d9038d018e031881902ca11e44004165814e063c2dc8cca80c7017c3fe8063101e123413981650e52068422b879b0a022a320b2c0a704e60b0c30783b680c7183c28d8063089e130c5e484e90a9a06543de40638c1e018c4038cdf102d029e3de80cf014d05061408206814f205c02f87fd0fba2f243de84f109ea13a405388150f36113c0cd80070aca20644ac81650399029e40b805f0ffa1f7418388030eb216bc5e484f10f7a342c3cd844f0002066c0a083130722304c56583350dee1bc405380df0676042c175804305aa0b5c34a40a78596151c3118c41014e043a1c8cbc909e213d40098803084a1be4189800100be1ff419a895910320d9c2c2867f0e121404547880e870b0b5c591435d8c960b5416b8391093d073640788170206113c2dc81cd09d21ef40cd838513ba120c2608552839b040c22785b9101e205c2d488030eb2128c0e6802913b90d1e337867106ae144218ec5b306222d5a0f0c58303c10be611a86d683c3290c21f418f83361ef205bc5b90762063c1d740818c9e0cdc2bf86730ce20264286850f15d1017e17c805f03c215fc0cb87bc80bf017c0f082f906da20641b087ff0cb629f4406405f83c20be45db8361102e203404085b9102a1ef406780d303aa2f2439f89dd09d2017c00387dc8103078417c836d10320d843ff865b0afe0cdc40683b7016e19cc28080810a9d0be664a82f885f717541d7416182c2025a0c7c18f09b10be640681e1102e200c3ac82f50f7a033c069873f13a607b40f587dd0b3a144c2ca87ff000e195427488ff177e0732179c08700c10bc605486c8806716fc01942e38aaa17ac501856107e2186216fc5750af209940ec424186fe)))) (q (q (ReplayFast.packedGroup 6 0xb2461486ec8023086447280110b52222c3c9801480231f6c47280030ff6047443385b90b520c443c9858b106a231c00883cb050a012c27a83531436105a152c5530a9e145c266413f8b520c4416281d3054900560bc88c68023000443385b903360054472831111161e4c44f813f0b96234427d84f90922004200ac8e50002219c188888b0f26049407482b9002a213a0aec4630346104a06ec0dd01c1039e073815c87071e9c000889286fb2a4c2dc837d14fa231a1bec64f0caa213c1b083ac86b703b43fb431f80360c7a19cc81d105200043ce431f8d2228942a141818796060208bc32f0f85017e08b805e80eb01d402f42fd8e56017a112c22500bd08e634d805e812308e404842f9878a017a10bc21700bd0ba6259805e85cb12f402f42cf8872017a05fc239017d0afe1c1805e83e707cc02f4133847204ca0a2c239028905c611c817085771a7402f42b99232017a0d7c1af00bd0ade420805e856b08e45b542ab8b0e017a14ac58100bd094e11c8a26846f157402f423394d6017a117c93f00bd01a6034805e84570afc02f42298556017a111c22900bd086e15a805e842708e4119406d80da017a0dfc25300bd06ee2eb805e8373176402f41b5856e017a0a8c2b900bd050615d805e81fb004c470407b87ce068407e83ad050201ec10040fd83420cdc1b1846306ca19cc52184850a02033c056854a81b327044ef80d7157a0b92056c3e70e8a02b41d5404788b2088a00fc3330731004e0098926803b011c5bc40138fae03b43fb88c30002218c00f883101fa050402f85a906a6220c3c5822502a2238c292864f177e007406c801303522b3417c4151886200720a0c00110c603b43fb831102820cc43eb884b0b520d8465a81c1039207bc10d8200828303b41cc87f681fb03b43fb81a500be268c07687f71186220c3c581bb05fa2f2406cc8c30002218c08180ed0fee13a43eb801d03360e24003401f9186000407687f70622220c3c580fd03a6264c092801f00960a3412d84350866037c06c89de803f1e2c44180ed0fee049418881d30b3a34244c98141138223c417782d50af2038c06f83e1049a1c3412d801f0d3105063c5888301da1fdc092831103a616744c982670282037c00f82c9008e2f94103401f8002346c00f80a5086505060e98d0905da0b540a086b70d31049618881d30b3a34244c9812502a2081401d8b2100860b244ef82ed158205020a8c1d31a1206fc0dc86990e1a054447882ef0af2038c1f041518372074c68481bf0d32099c0a082ed01be117c14886ae8283099c37e870d00021924169857907c22a3c336815b06b504960e9804b04261c641468aa3037e277c14882830d3e036423040fd9186000443180ed0fee040c3eb81250282066c0a884e9000e349c02f80fd036a226a0e6c04b062215ec33141b581da156c3fb40fd89ea13bc07687f711c6193c18888830f160fbc09f85a9121217ec32480fd06ae2cf20a8c14101da1fdc46187d705ba0c4408188830f16054444d813f045e233426080cd02d9054607687f7050a230a0a0c1b51185049646180ed0fee0c440a8889b0096049448588cc824b230c07687f706221f5c0a8889b0096286c4b4800110c608ac0cd85850a3604941e68aa7080213a40e641258002218c2c2851b024a03b43fb804b0622220c0a080990ad61c220a0c6a1066e03641d986b3028104961698125109508ae07687f71186054444d84f105090546000886301da1fdc18888830f160fbc09f88cd02a206d607687f711061e2c2d4817882a316141cb413f81c60a5451782d505ae0f8c386890b00861a62092c3670cfd04161bb852081eb259c02f40338b0a0db41be80330cfd03b63eb80cf0f6a03b407a88e31186193c53e819b020a238446181b5075a118c00e8cdf027e226a082c8e101ea0e3447180cf0f6a212c082805f127a0eb400e80cd01a60cdc62b822b071620c452f816b02de0c241698a0910ae054446681c90806018449f410581ea336c47140f5819e1ed4461800110c603d40a181250209089e2af805e826b0cc420d412586ce177a07ac17301ea218c2ca819b118630bc280825f020b2f0442540ed81da218a07ac0cf0f6a03b600088c281931b3c0ad819e8183089c02f405d8416083402e802e8107195c3804073952e0404043860680d701945e08cf30b3a074c1e0806505a60c1c4e0834d066e0b744df82ed10ae272c09a899300d61ee419c8d090caa020c03980c10a4e1982060c0e3087614cc1ef87350e6613cc27880c101e9020e0e9859d060e05cc0be81050106150410382050dde0a041eb80ed076501ae032806b0caa29f43d6406b8b3a074c1e0806505a60c1c4e0834d066e0b744df82ed10ae272c09a83131326178c68482e90d021404039817d020a020c2a08207040a1bbc1eb861500d501ce0e983c1069a0b4c29882cf087e01cc04185290a820324377871f0d8e108c32e85c908ee04940258237063d0ba618382d313820cdc4c985e305d2140434142e980ca0c1c0e98d090b3a0f0416989c1069a0b744df82ed139604d4189835f0d0e01ac29784f105d10f061de83c10af10ba62ce82d3060e2704032843f059e14bc0e982ed01c6342416e89bf1396264c27682e8887f011c5438bf485d30d3416986a70d1e125c174406b9326074c2ce830702e6) (q (ReplayFast.packedGroup 6 0x1eec07c87c903aa13041f3837f1481014e277864f177e12d40008b9d05ae036c196831a80730d9c2c280be8057003c00487c50f2e00ac3ed8039006e1f0a01cc333052e22040958c13180e0e9451a85f3084a053c36a8743030601e42ff8cb8806f11643e08367017e33a42c2402b8fb2003c22c87c10c2a1d44217864f12b21f0c5df8a7d0cc213bc2d080f90f9200ac2b4856307a61b3405d800f0f8a1f642d0868b0e66131c30a842f0f86193c00480d10e92006c3df81db068e1f442f1824100f61eea015c7d9001e16840d08009038217d43dd85e301960b9c1bf802b093601ca018c51f0555003e01887c300121f5c00787bb07d611e43ed80370c1e28543e0862108fe199408d84890e0d00de00787bb00621f0c000879700121f5c1f581a7074205440298674806300243eb800f0f760fac16180310fb600fc343863d0cca15ac059821480631f5c004800f0f7616b40188c910f2d00c63278a7d0fae00c43df800f0f760b0c00483eb00ae00e401b87c080af193c2f184090ce20cdc02b40398b7218f42448463016d00de3ec83090012193c3eb800f0f760fac18c4031801e1eec3eb82c300120fac08a400f8fae00243ec800f061a0c4418387c30f2e1efc23d8089010e0b1c0ce8a930fb6193c0188337031616e43a787c912ea07843e84031801211ec163819d0759003e00787d7001200c405b803702e606841808abb0f2d00de2dc80370b720eda01bc7d90b520e340d8826f07020cc40d54031801e13c43eb803114d21f6a018c4f10012103414287c8801f1f643eb80090f8611e42d487db007e00c4007807705ca00dc55780390ae20af4193832502d2030404b4039837208ac03681be806f1f5c3e187d9001211e43ed85a90062003c03b803709e208d420a80010f2e01943df8117007e1f143a884d1133612d421285dd066e1c3c373874318da17e447f83e500720f5415683a30a6613dc37182ef03fa2afa01cc289039e09a410081ad044100de172803f0c1e188413b851908522aba007c7d90fae16a4018800908f21f6c01f80010f2e1d4451a860f04720acc19b839d05120a6c367849d132a1f4454482f1001e1124557400f8c1e1084261851b066e26bc2a6400999d21f6401b87c300021e5c3e2875100ba1f4401c80630f7e0c0c0bd800900be199c331888109ea191432880e70bba067c4ca80d7010a1eec007802b0fae05cc35a83a4810b1cf4181899303a6270416585fd0a820a744be809f1455002601b87c306661f64000879700ba1f4403187bf02f61f6c50a87c1091a1f143a880d10b2215544d18bc9091e197c326838501960b543a4800904460aec0fc81b706f207d2031c05d0fa200dc3e180010f2e018c199807700cb07dc02187da80c71f642c880370f8611e43ed8a150cc61f0422a89710392035c07f89950bc630d202fc0370f8611e43e287c9199a024c51786670cc622040ac84f50ca2067a02ec05d0b261f2202ec0370f8600043cb84c30fb21f143a880650f7e0c0c50a87c100ba0ccc02f80ef00c61eec27e80cb010a03442aa89a3091e1d241c281a9001103be280851b14ba1f6a031c7d91326178c2ce830301b20cdc1a286830fb5017e3ec84c30c8a193c3ed851b04be03bc0c6805f0f7612dc4e085e310f1017e068802b0e92035c1c782ba80bb1f6401b87c300021e5c25280650f7e0c0c50a87c107de130c3e2875108f2199c33187db09d213d432080630a360fc438787d707c2165c1df85790aea07240e985e30f76017c02e406583be276408989c280870ddc19380cb057603444af813680770cd437d859e806f010c01d80370c9e1f642c88a7d0342256419889d70f821f5c2dc8412808700ec01b864f0fb2164453e81a101ca275c3eb403b806e193c3ec87c50ea21e5c01d87bf03b629a402185910aaa268c2c98561070a123c09f849900120b5432640438fb200dc327879700761efc33187c50ea20cc409287c10f76010c2c9833706c60d943e48c8d0ba61f5a021c0370c9e1f642c8895914fa02dc3eb85eb0bea31d201dc03b0f820d8401b864f196a072453e80b715221f5a01dc7d9006e193c3a885910aaa2e8c2b086630cc22efc1e9849909de193434683150be219c201bc7db19d2161401b85c10f7d00de01b81430f7500de3ec80370f2e16143e2875100ca04943e08075059d00de2c281a1035e11643e08367076100c6199838080370d84262401580221a1c0d88015003616f4206803f0d0e071c1c683050c2a00c42b586810a021f243e087511a822e1c4e58a87086500c6182861501321f243e087511a822e1c4e58432803700fc34381c7020600c401b83710ad60dbc04c801b03861f043e282d30d41006e01f86870852071c0cb8227057e06ec00d800709c2188201bc6870cc900c634383370cc900560d880110d0e0e3430a8993006e00ec01880148077178c0e9830503f218541f7804b051a0b845e3825b086618f46758099091500c601b806b0b3a264c0d880110d0e18540184037806e2b6a018c5e303a60e34182803113820bb419b815704ce0ecc34086b102e6140421f4031860a074c324857900622f1c103825b085a10cc1f080e3020d00c60e986490af20b5432583051a120f040ff824d01c612b44ef815b048900562ce81d307820c145908205007608040188043054e) (ReplayFast.packedGroup 6 0x22062c86510a21d942d481c106a62c440ba8863121229a40d28d0d1a2e13bc42a85dd0d9a031438680dd10b905d60e085a9062200741a989e9052605d407889c716ca034423a85e10e462cd45c2869e835b140406b84b882c709240b1412f84460be4097832a8357047c00141a78bc6056202dc05b090a01a405c41a180ca32020cfc3dd07ce23bc42e419d86aa045a0cdc1bb05f9051e50f86c28013051c0044189831200220ccc1990011065e27d800880d301a4004413b827600220c9c197001106360c98008825f04bc004412982520022096c12d0011062e3348524830f19a41c341838cd20e2a0bdc6690c2105a6334852280071a0c00141618cf6000a0aec67f0005056e33e800282b31a0400141578a3e000a0a8c5850005053e1bc8002829b0dec001414b86e2000a0a1c36f000505061b38002827b0db400141378c12000a095c603000500fe01f8002824b19e4001411f86ee000a08ec6870005046e5a081b2822f2bf40f841158b660842023c0470439044e2aa848e82172e9c4bb41058b72083a080c14f029903fe2d784ba81ab0bfc06a40f587761c0a079c5a3145903c62d28aa481df169425d40e980421baa073c0ed10f9033e09e80ce815316a4054400d88f20032069c00d10b5033e40e830910c901d618183f680a30bec17a402d8ae2000a006c8c501a6003400f87ee801b0034414830300a2004c06980cf0006006403a860e801b014400980cf0006052c06988730b22039c0168333073626f40078c25004a0032073c0510026033c001860f0031014606985a100a20c3c6c04051852e21cc02840d3977610da067cc871776033a068c43d0ad1033e6988842819b183c00140cb8a36000a05fc2e9017e0be410d842b01e902fe11181f303ea06da047c40904f2023a014c5b9005101fe03f8cb48177061c00440b38982145c09040398b7200e2056c331109902a62d5889c813f13e4004409384360eb2045c63f0c760b842044089917a038c4144085953e164c3f4408185ea0bdc0f7816080e301c4004407b877a2ff443b4077851e0ad44314075918a20a43bd8873067501ce075886480af015c3f1406d8e820196069800880c70334004405f871a0176015813080af00043f74043876a056c0c7401188ba042a001c0090086219c47280030ff6015c00888c680af010c46380030ff6239402b85a91212190432481c10ad22d9441a830711161e4c1e98a7d019e1ee400e82590d42117c196405790ce015c01588c711ca000c3fd85a911161e4c0bc821f11ca000c3fd800700b3066c004405789d20024074884f00a719543304043918e00044f940398b160022015c0cf001100462d4802b0072238c0d880110f7203440c5837d03260ea42c182f5019607ac3a440398b5200ac30a8009044a03a4292884f0336195423e86608057222c0e085fb077215a422c84f109ea13bc00483cb109e066c2ee802b06c232d41d6872111c607241408623006f080c6208474806707040ba8b210bf62d9412881dc801300243e7403184f6082a015c5b902ba02da007c3330ccd003622187030666304a004c7d90012003c015800d0f8200c43e18d6d061a0c0c3ed87bb020a1efa018c0310f2e00343e0802b001e00243ec80330f7e0c1c3dd803703f603ca01bc00d0f8200c43cb87d90056002401987bf060e1eec0f180cb006229643cb403386c232d44b5847b019607bc0f680f1064a06745338213052900c600687c1005600243ec800106220c243e187bb05ce1efa006cbc10056003c3ec80310f7e0c0c183800d0f8500c601887db00561f6401b879700020c443e180330f7500de01887db0caa00dc08b8662806f00dc01c4031801e185421787c300561f6401887bf060e003600687ba806300ac00487d900861eec188879700621f444e180cb01a22cfa021c00f0c2a10bc00687c28063003c30a842f0f8600243e28751034211ec22c808102820eb2015c7d9001e185400487c50ea200ac018842f0f86010c3e08bc100a61efc07c87c900ae068423d84c702821c141d680810fa1015e00787d90c2a00c421787c30b42193c33084ef09d2010c3e0800d0f762f045948bbf0f8a1d443cb8007167605cc12b8a8280a71f6400780310c9e198427780430f822f045df87c503b60b4c1a7831a808700ac0078615006210bc3e2831300ae193c5df895914fa198419a84ef0dee1c6c2f98bdd0bce2c3c1e58619015211d2018cce90fb600ac01887c300021e5c02987c10086002406880590f760ba433a405980021e5c3ec800f01f21f2426385a10f7e002414e8b6519ea186c31185e308d6017412f8683057a06341bd805906ba047c66080ad0201017600487c50ea21404077808b0fa1014e0188a150f8500c63ec800f00621f0432a866109d200ac5e080390b0a00343dd8075000d00e62c281a1035d00c60158cd5018233a41b385850e5219fc0188924805711643e0802b00021f0c674805300721f6a029c7d9001e11643e0802b00021f0c02b8ce900121f143a8864f14d22efc27780530f7e0b9c65a87bb03922a941ac823f039a11d42f386890e3d015e00785a10fb1014e3ec81db001e29a4277864f177e256467487c50ea2014c11e82990d16314c34b831a80a71f640ed87d10056003c5348ce900121f143a8861b0c46179c2f7846b00a6))) (q (q (ReplayFast.packedGroup 6 0x18fc170809500bb13043f8405b80b6000a016c00300ba1684016405d8006016c0a88337028204f40a187e10fbe0b4c04a87f10032337c3f484c10185016e0a8850102ae032c15587f1008a0cdc09e87df06122f6a023c01f0006054402380510006054402d815d02a2055c155804480b7000c0a0814b0286000c0a8838d00d2151400981fd09120bf405b8206808f007c02385a9000600b60a8802d0089011e00f8027020616a46b380030286068c0a08151071a006400384e90075009e013800302a200ac028879c808b01641d9402792de011400f8003008e00ac3d1805903820c1c0a887ad0ab60ecc14089bb004e1ed40fe81f0804f07042d4842709de1a2c10485fb19ea009a023c003028200ac0234045800605440228210805b0a04155861b02ae069a00fc00302a2007c02883d8803f007c001815100321fe401587b700b600b446780e3060a0e34113884d1aa20d2c1a6811680b7070444e80a915ad007e0018151003e0144419402d8196054426080c30286057200fc6c10006054400f884d05a600b4065815d000601160a8814b0556076a018c139085606fa016c7f90006233c02c8151005a0cdc1d982ab02ae0572016c3051411007e0a08220800b09fc46740038006034c00f802d005608cc0228383000a032c2608031000205c4023c4590f3d00c600083330e9a1e74067803101da0334241841d0a9100c619980010b4201d40c8834106861afc5504005800600ac069802d000208cc199840b000a198c32a80310f3d0016000804506661d343d1879d019e34340338329182622041fc84250e1e032408086e717fa1b4c00283e30136268c12181bd008d01162d383cb073500b6001801f0056034c1198001142a337c3cf8383045a06640da805a800700ac0018239005a0514018c11f122e06aa016c0cb02e20512001c239003e00ac3d080cf10ca2074069805d10aa0114066845901da20dc2d08bc909d2075424c800310ba038c547826b023600b408b400381961304001854b02e606240cc810f012e0104018402d8bd20a1a001c0cb08d6121430c85e3005a000a026cd0d159a23d41a882350cc20f4c0de86530dad011611c802b0f422074069805d10aa013442e886508b22a3c41b850102ba0cdc0a7814d012a025c3228199090a0114330404d8196130402f804d0289017e0cc824a80bb337c4324031829e000c1388030809b032c0b0820302b9009e355873d009a01e405182cc803f007c01387e300be1fe2013c01f00ba21940158d46803f00ac00f80570f31007e03b8027003e07ea060c00101a501de01581fb004e1e8403b80cd0b5207040698a9f007e156c42a8483049218f4140845080ef21443b2807710c6034c05cc5a90382186c4d18c5300660d4c00e820116421a84272832c804f00ac0fd823901a600043d1874d01aa1ed4095802702e606240cc809704aa03043cf832f073e0e9419e829b0009009e003812f040a08b411b80690912037405c80c7004e150a095c00101aa1ed406684e9013e065c18f812b02c2102c52683cb0706120c0cd815703e503560008a150f3e08b40cc80d5025e037406380650a8503560008a150f3e16a4274809f032e0c7c0ec83ef044a035419c41d98b5207643d34239830a034a01dc03b0ccd08ce00087b681ab0a74311861b1ace306411a866107a2191432982cb0bba1c8439e84750bfe310406a422d8182081404b403b9832198411a83d10ca6195401d420384fa053404b41c7823a071c101422b86c2024c6568728845304a42df422780b205440a083b0844b047c11942238282056a0c6c11d031a0ec41db814b09b1073e2a781370c75041e25a81070506073c6848b9c820f088c4e88b9b0d1e1b5c06d810684470a441ff868e83fb178c0fe422181820814155809703260eca10fc117166a042210ec64f0b322ba439d83468433165c4b9421783260eb210ac6070252025a109c18306fe0bca037c2170176064c155806e84230ebc1d882290e51083e02c83b0840f0164031854f061600220d5c11f05ed05c608f81ab064a05c417a4205829a0812060c14f0181081609483268407050c0fa41158096036c06f80e30612081408a8a490d6507fe09b82d083eb00fc08e815a80a304f402840c181820c920ddc43d01e904de12780b783fe03340b0809f08a613a405b89b1037604dc007885c826f0334101813703e305640ab84d8816f02dc24180cd03ea18f40f882c709b2050c0ab815883eb07c43168137819a080c09b83b2816f033405b82070b22169c2d4803f03ea1fa2103c207019a07fc0b088950eba224a103c0cd040e0f2c00c420789d223d400c41618196058205bc0b703f7231401581fa826f16e429c81370e51080e27485b914d2052c0a184d9048d02de2dc80b70c5a076a05bc5b903fe13a4101863d058e02dc5348142840716e431781da83ff18942748bc9003107f64c9803e83f71edc000886483ef16e416181da8287052c0a18096819f033c50b87a083eb0fac0b0815b0a6a05bc12e41f3819a058209bc13702b107c627488ff01a507b62d483b882630784098831100721f7a0f0c30706121e620e8c89d0ff207443db41df807e047426c814b02b5076e02c83b6839b09944cb8714838f092411641b987921a3a0d9c65b0642137c33941af8796075443240dd80d2) (ReplayFast.packedGroup 6 0x130442e8003018a015c01f85bb0206033c19c804101c6143c0cf819d0a7d0116001824f008a0044001802f0002031402b803f0b7601c415881e7041901160088003005e00040628057007e120c2a585010082338c29040418002040c19c8a8f00e900fe01780030022000406280570eca2144039864f0aaa25644d18a69026608ec0de81c509de13d400786d7070a20742e1837500f100be360803f00561e640e085a9005e1e9c56b8d80805f004401785b90032004401780410492120c360803f00561e642d487a30006193c0f684e909de13d408285010bf62f9a020c03f00561e640e089a30d8100fe00881f7005d00f664380028023005400880128037023c0c3401199d2019c0228011002a0e34001864f00c6019467d88730ef61fbc3ad8a6903820c4427684f31346116442181670bf6041c00d85448023019c00a8045071a33a4001806300ca21cc3bd875b0b5a164422c8843083215141848153002100ee1ed81ad131d00ce2f986d70d96049c4f7402f800600ac02a402d869e272c15086590e290056001864f14fa2312008c00312b229a427984ed08b2193c53e85551346044c2b081bd0476003c2f985dd01ea1b5c3658d0901b6049c0eb80490d45003e2f885cc80070134001804f005e003c008801500760e342d483110066359c031806515fa20a43ad813d05ee04bc06b8843139204240bb802c807716a41888d6700c601941fe8afd19d21d6c097884300d600b4025890b088d0056027800f002a011c08e8012802b0134001804f005e003c0088015002500ce278803a805f000c007804d009e00441c6803d004e0d6c6748d6707fe1dec017803f183208d423780f313ea0f242ee8411014a1bb4151402f871a1dec3f7802f00c601943ad803307b20c240878393008208bc0f1855500ed013e0088003118a13c456380531099013602280028077359c01d402d8b420c4432a866105be0a7c1ff8b6502f200b40e1804f009a0a2c565861b0dae098413382db017a0c82027c17d0a561044026c68f0a821ba45ee402f82ee00ba01fc5a10076017a017c17d0a56016a016c5a107fe00b40178b1102fa1044347403d823a06c40514033827a274a00ecc530ac626fc3664011807a00fc0018011003a00cc18880458056030201fc01d000600f42d288c509e20ee200ec04d0026000c026803d0022003c08e803f0446011404a801d008f0e340288544803b16a40e083070772359c2fd845907fe13cc3cf8761107a00740838177008d011601f8044809b238400780110006231408e803f044604d4426404583be071a01ec003008a003c008807d009e0e3400180a7023a0d6c013802b07b233a406083091ace0ffc3bd804d08de03cc2088619007a1104279823d1622059203ec13d0a41013e0088003118a1d3c44e804f0e5e233a027c7f904822c1a019c5a90382109c27880ff04ea00ca026c04d074e0ffc22c80b7017206f40e280c3047a188c236804f00fa09946848b58809f188c236845f01362f1c074804e81870e446098c7d01e902e602683a707fe271c588802d005e0b7c2ee81770822150205bc3ff0c3211b401781c50bea0e4460980f4805f0d44295802c802302dc54f8003016e003c01580b906b616444d18459037a07141d38011005e011667487ee805f33a41ec8045108500462c8800306b603046b385551afa0c24008802f0fdd030667487ac817304742c880a70fca1d5402687ee816f003c0d287f908b221340a08327025216fc09d83ac814f028c16085bf028602ec1d840a3875e0edc0c98142808b050465689b7025208542df8216805f0d6c2c885550ac2000c007838d11da1aa4008809b029205dc5e385bf008a01041f783f5005e3134651409b8d62042c2a04045808a043427980e8802316442aa874f002102560c6800e802323b435483fd0021013e0538407009d01e64e981a0809b13c4026407580ea217203bc8ed07fa1b24175407584820682033cce901a5017e1ff85a118320d4411a802501ea0114236817d02ee016e0ca8622807b11bc1ff85a10a66306411a817d02ee06e2007c00f018200f2023c5a900960454086404587fe14cc11a81bb183100b61ff83510ad2158c27985570dfe09ca007c03d01a6000c278800f005a00ac22d403d86be000a016c12f00c6019401e40278b42039a011ca09119d007e23380dc8007007c0018151041d007e00f800302a2052c2df81da803f009c0018151005a007c01180510fbd008e0018151004611643f0814102b9008e28080cb0fe22a3c3f7401f805a009c00f800302a2008c023815900b601140094047803e009c01680470006008c02285010196017c54f81f480bf16a446689090c8e2dc202dca9f007d011e0018151004605740018023008a054428080cb008e2a7c01f815a808f16a441888cd01c612b43238908804701140a8814b0286068c0118a9f0026122401f84d9039d008e0a5813d02820cdc02280cb008e1364425883100462332023c13d0196049419b8045062207042d48a9f18a6242402381c707d202840e4831d11e2208a023c83114122332022c15101de178c0ad831108b20a4c1c68141027a20e43b0881b017209b2016c027003e000c0a88047005a0d6c0d8805b008a000c0a88337028204f40a187e10fbe068c24482d30a9e04840e78137007e)) (q (ReplayFast.packedGroup 6 0x18c03283ad002a29a43ad81e309d2002462b820d0062084a009c013004e000a009c00100b200940728012804b000c32780250b522efc02c800d0cc629a46b38b6509d213bc019802b067d00ce00082630002000c3728b8f0be500be4c7834f161a06ca012c003004a009e000800d030900960008059004a03941ad40258056016400080030c9e009c01785a10c2a0034534866309d213bc27a80f9004a0cd41898b2900621fa401983ad0502186c2f583ad05560adc17b84eb01ee01b2019c755000629a4274805900020cdc2bf8a1d01060264242801f081e01742a540318002086c04980630afe0dac034803101b900be30a800100060f6418481e104360eb40318065066e1e940108c570306021c014822f041a0184570837e8053000c0e48a9103c5009e0158003001a193c33180010b4229a427784f5004a0cd401380f900521e643a687a7002a057a014c0030b422ca46b3864f001a000457e8b3b043e063c06b8ae903ca0bda013c003001a29a4001864f0cc600042d084ef09ea009419a8313004e0f62012cd670002000c37a86f70db217cc2ab8b1117ba179c2e6802502fd009e001800101f2009c3cc874d0f3e1e9c10d801510ae0dfc5254027800203e457e81d5002a0f4c24c80270fc220f410d837f00c6019410681e3126d009e2d080031ace193c59482d90c15008600080be803b120c31d863f0bc6264c124401b856e068c040401786c20ea400340158006168432780010aaa17ac64680431625004653480028013078c11740018022070400080030012185401383fb0056005c3d68ad70029005e00080090c2a009c00180111ace0a4c0e08311024600d410040158056000c00086150012009c1fd801100522a940f681c1183e2d946b38d5505261eb43a684ef002a1a2c36e872103ba00da008c0010012004400b80f90fdd005e0178011071a000c32780010012185401383fb08b200fc07c877b1ace00a442182e7105200ac3d6830900c6019410f875b01be06a4057821501321a94631845e802300ac01780030c9e00040048615004e0fec00887e50eaa1fbc3cc8a690cc6016427784f506621f840208029002e1fc402583ad050202443118b0f0bba1c3439083e308ea28bc04c80d701c6025c28487de802f000c000861500120fec017802b00221fbc0ea83c70082193c33183310fc201643f484c107ce005c65a836112d603ec0f783ad012e02c41d54017805e00ac00887e90006000430a800907f613043cc864f005201041c687df03c2087c06b841e8023000c000861500120fec1c6864f0036224c3d6801d02be20a433183090662210c01480110112087a008c05906fe004400b401d8036000c000861507f6008200dc00300021854004802707f60e34327801b0ee221a43d38a690cc6016427784f50662011c0ea883d00520f4c17388230612007410f401b871a000c327800100121854013804506620164023815f07b229a427784f51ace00a40ea83d300360c2410f8afd003b038c06f80db043a007414c81bd0065006e0018001008a0cc402c80470052193c3a6879f00361ebc02580490759012e19b8463010619cc04c840e8037000c327801a80930b041578214808f000c327800100122b8419b83ad05020862022c959000500ce5878032807b062c00c402f805e000400180d3001a06ba017c03d0056000c033864f001a215433181330052010402285210a6e07a41ba802f15e5011602a80cf0672087c071801b10b90106001864f0012000433183c3043100f601e87e28053000400180090c2a009c014403f8002000c0048615004e0b8a01ac03502e900be1bf808c805317bc143401580020a4c0e0800300121854013826d060e05d407882090ad2034400a4021800600240008615004e17ac2aa89a30c3600a430c401b898212c200acc4100421c9a004c015113a000446283690ff2005444e88c500061d3c075886500b2006c53484e912b202b458381e3015e06dc10a82c1075a082c19180ab001100a62b081c5053208c200bc64f0ce2178c24d4015800603ac43280010052355466d884d002a01fc1ec401580062314014800100561edc6aa83ef002a233c01f85e701c6221c3278040802b0b7400080030052336c42685a50526355400a802b0f6e0c1401784c107ce05b40508017025a094c1954041977e198427785dd0e1a038201fc0ef000100be0e483728053000c0758865002a016400086150ff2006c1bf8459109a2c1c0f1853b015e2bec0bd401b800603ac43280010c9e11644268ae100230cdc58a8229064d000607e8011000216e400c802f003600a40018103002200040fb813114d20e3401c854508b2193c04284ef09ea00fc0e085a90ab62d941a985670bf600743b88be713de0554019403f99be1fa2014c8c50022000400d889d079607dc3fc81c1015215a200dc0030036004424180010b720e34017864f007201640fb8545003229a468684e909de154c2a784c10a0201ec5478a1d0fe20d5c2d48a9f0bf62cf200dc8c50022120c000802f007220cc0fb87f9034a092401488cf00360d24082401b802200042dc81ff032e027c1f981628003034c0018073003600bc0008cdf10a9006e069803f005e000c0088001018a015c2dd8045008214840f480b51942051c202801a808300bc0008011008a) (ReplayFast.packedGroup 5 0x12034c000800910e5000600a8003001200043f7864f0022198400480190006003400283110ef6040c27484ed09e6006c0038017108602ec0c98b2b012e020412a800f02210006008800d02060004002800300de062c000806f0436002403280630eb63084505800b0c5601a40df400f8aaa000c3278c130be2003c18b8d56802300340028015000600040048829013a0c2445e80110fde086c009801b1086215c4c783db0392035c28084e70419004e0048015105200443f78013118616b4645401380120014001861500790046004800d02060014184800302a6027445e877b071a00042d480130022074c09f8993051a0fbc2fb8433150e133c280866d01b100461c6800d000a00243bd8309002616a4001809d117a004427684f30036210c16982a10076215c01681cd1126072c2e483cf005d006e00480011775005600488c48027001400183070c9e16a433183ed05be2d941ff829f00662cac1a78bfa801b00246c0400b8afe16d40f582f4801333a4002c009118a002400287f9000200ac0058003001a219410d8059158e076c0328b07162a0eb442681190052315c117820d0306021c0308ae706fd0016004800500561edc182883300022b1c0098010800b00ac004800500022b1a002c0110012001441980138002000c006800910ca00e447084e9109a006c00a80128037000c5738b451521005600a84eb160d005602c801b098215fc00f82a880270024001800d10ca00e41ca4005801200045638009109a000c0068865000a04643db80151ade004c44e4015801221341698003069e0034432800502320b743db805900021fe410d8065160e0eb462b8029030608bc106808702d605bc0308403004500160048001158e00243db8003001a219402c8001109a0d3c1698005003a2c5c00a84830166008a00ac009109a0014000801d162e04dc00a8003001a219402c82a508d6009200ec009002a000c0068865000206c400e8003001a00244328059000206c41d9801503f20b74012846b0c7618fc01082e1032e027c1f9402180060a942a7802102de05a2012c1f903a10086001800d0012219400081b10a9e022c28e8182800b005400487b701fa0014009c0210026233a010c2d300060d3c504400585a6000c00a8ac90e4a00243db889d000a12945c38180802b000c006800910ca016400087f904360eda009c0090d82000c31c803a801300ac00980011776002400980d300b2128400140098056004c3f780090002004c069822b03ee018c03280210eb5002600987ef01a6000410d80590ef6000c00681f71186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2285153 : (runProg 6 (evenMask 217) (s2285153,get4 s2285153 0) p2285153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h44 h50 h54 h58 h59 h62 h64 h74 h90 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2285153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z992 u148 148),(R (R Z1844 u44 44) u164 164),Z2833⟩,⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2053,(R Z3262 u123 123)⟩,⟨Z545,Z1400,Z2382,Z3611⟩,⟨Z778,Z1600,Z2639,Z3924⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1048 u5 5),(R u37 Z1883 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),(R Z4114 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,(R (R (R Z2142 u10 10) u58 58) u170 170),Z3324⟩,⟨Z599,(R Z1473 u157 157),Z2420,Z3690⟩,⟨Z803,(R (R Z1630 u64 64) u160 160),(R u50 Z2658 50),Z3945⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R (R Z1099 u54 54) u150 150),(R u37 Z1909 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z402 1),(R Z4135 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1225,Z2254,Z3427⟩,⟨(R u74 Z685 74),Z1558,Z2471,Z3823⟩,⟨(R u50 Z877 50),(R u37 (R u1 Z1678 1) 37),(R (R Z2697 u114 114) u124 124),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),(R (R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z500,(R Z4162 u124 124),Z500,Z500⟩,Z1352,(R u101 Z2304 101),Z3506⟩,⟨(R u71 Z736 71),Z1580,(R (R (R (R u50 Z2562 50) u54 54) u58 58) u178 178),Z3907⟩,⟨Z945,Z1787,(R (R Z2805 u114 114) u126 126),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u148 148),Z1861,Z2841⟩,⟨⟨(R u71 Z321 71),(R Z4098 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,Z2057,Z3300⟩,⟨(R (R (R Z569 u10 10) u44 44) u140 140),Z1404,Z2389,Z3635⟩,⟨Z788,Z1604,(R (R Z2644 u113 113) u123 123),Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4041 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u101 Z1890 101),Z2895⟩,⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1209,Z2188,Z3351⟩,⟨Z628,(R (R Z1497 u94 94) u125 125),Z2439,Z3701⟩,⟨Z811,Z1642,(R u50 Z2662 50),Z3949⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z1112,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4140,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1229,(R (R Z2270 u106 106) u124 124),Z3445⟩,⟨Z705,Z1563,Z2482,Z3866⟩,⟨Z917,(R u50 Z1724 50),(R u37 Z2716 37),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R Z1151 u151 151),(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨Z515,(R (R Z1363 u59 59) u155 155),Z2329,Z3525⟩,⟨(R u71 Z746 71),Z1584,(R (R (R (R u50 Z2567 50) u54 54) u58 58) u178 178),Z3911⟩,⟨Z952,Z1813,Z2810,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1020 u82 82) u92 92),Z1867,Z2856⟩,⟨⟨(R u71 Z330 71),Z4104,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,(R u57 Z2074 57),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u74 Z573 74),Z1414,Z2404,Z3651⟩,⟨Z795,Z1608,(R u50 Z2649 50),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,(R u101 Z1896 101),Z2902⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3372⟩,⟨Z637,(R u62 Z1509 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u1 Z825 1),(R (R Z1655 u92 92) u94 94),Z2666,Z3953⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,(R (R Z1127 u82 82) u94 94),(R u101 Z1938 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4146,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1234,Z2276,Z3470⟩,⟨(R u7 Z714 7),Z1568,Z2486,(R Z3897 u14 14)⟩,⟨Z924,(R u50 Z1729 50),(R u101 Z2736 101),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z292,Z4084,Z292,Z292⟩,(R u71 Z1165 71),Z2030,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z525,Z1384,(R u62 Z2341 62),Z3598⟩,⟨Z754,Z1589,Z2610,Z3915⟩,⟨Z964,Z1819,Z2817,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u37 Z1873 37),(R (R (R Z2880 u54 54) u64 64) u184 184)⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1198,Z2122,Z3319⟩,⟨Z579,Z1452,Z2411,Z3666⟩,⟨Z799,Z1620,Z2653,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2908⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,Z1221,(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨(R Z651 u69 69),Z1554,Z2465,Z3756⟩,⟨Z865,Z1659,Z2683,Z3959⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,(R u7 Z1137 7),Z1958,(R u57 Z3117 57)⟩,⟨⟨Z494,Z4152,Z494,Z494⟩,(R u57 Z1253 57),(R u37 Z2285 37),Z3491⟩,⟨(R u7 Z723 7),Z1574,(R u57 (R u50 Z2497 50) 57),Z3901⟩,⟨Z938,(R (R Z1762 u106 106) u114 114),Z2795,(R (R Z3977 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),Z2035,Z3257⟩,⟨Z535,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2359,Z3603⟩,⟨Z768,Z1594,(R (R Z2618 u59 59) u179 179),Z3920⟩,⟨Z970,Z1831,Z2827,(R Z3996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z993 u148 148),Z1852,Z2834⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4095,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1183,Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨Z546,Z1401,Z2383,Z3613⟩,⟨(R Z780 u14 14),Z1601,(R (R Z2641 u113 113) u123 123),Z3925⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4038,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1049 u5 5),(R u37 Z1885 37),(R (R (R Z2885 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),(R Z4115 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1203,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3325⟩,⟨Z611,Z1487,Z2434,Z3691⟩,⟨Z804,(R (R Z1631 u64 64) u160 160),(R u50 Z2659 50),Z3946⟩⟩,⟨⟨⟨Z155,(R Z4056 u106 106),Z155,Z155⟩,(R (R Z1100 u54 54) u150 150),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z4136 u106 106),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1226,Z2256,Z3430⟩,⟨(R u74 Z689 74),Z1559,Z2473,Z3824⟩,⟨(R u50 Z880 50),(R u101 (R u65 Z1692 65) 101),Z2700,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z191,Z4075,Z191,Z191⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),(R (R (R u62 (R (R Z3180 u54 54) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,Z1353,(R u101 Z2311 101),Z3519⟩,⟨(R u71 Z739 71),Z1581,(R (R (R (R u50 Z2563 50) u54 54) u58 58) u178 178),Z3908⟩,⟨Z947,Z1788,Z2806,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1017 u82 82) u92 92),Z1864,Z2843⟩,⟨⟨(R u71 Z322 71),Z4101,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1189,Z2059,Z3310⟩,⟨(R (R (R Z570 u10 10) u44 44) u140 140),Z1411,Z2392,Z3639⟩,⟨Z790,Z1605,(R (R Z2646 u113 113) u123 123),Z3931⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4042,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1056,(R u101 Z1891 101),Z2896⟩,⟨⟨(R u71 Z361 71),Z4119,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1210,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨Z629,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2450,Z3706⟩,⟨(R u1 Z814 1),Z1652,(R u50 Z2663 50),Z3950⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,(R (R Z1123 u82 82) u94 94),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4142,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1230,(R (R Z2272 u106 106) u124 124),Z3446⟩,⟨(R u7 Z707 7),Z1564,Z2483,Z3868⟩,⟨Z919,(R u50 Z1726 50),(R u37 Z2719 37),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,(R u71 Z1158 71),Z2011,Z3226⟩,⟨Z519,(R (R Z1364 u59 59) u155 155),Z2330,Z3545⟩,⟨(R u71 Z748 71),Z1585,Z2594,Z3912⟩,⟨Z954,Z1814,Z2811,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1021 u92 92),Z1868,Z2858⟩,⟨⟨(R u71 Z331 71),(R Z4105 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,(R u57 Z2076 57),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u74 Z574 74),Z1447,Z2406,Z3661⟩,⟨Z796,Z1609,(R u50 Z2650 50),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R u101 Z1898 101),Z2903⟩,⟨⟨(R u71 Z367 71),Z4125,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1217,Z2201,Z3382⟩,⟨Z641,(R u62 Z1515 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R Z833 u145 145),(R Z1656 u94 94),Z2667,Z3955⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,(R (R Z1128 u82 82) u94 94),(R u101 Z1939 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4148,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3471⟩,⟨(R u7 Z716 7),Z1569,Z2487,(R Z3898 u14 14)⟩,⟨Z926,(R u50 Z1732 50),(R u101 Z2742 101),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z293,(R Z4085 u106 106),Z293,Z293⟩,(R u71 Z1167 71),Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z526,(R (R Z1388 u89 89) u92 92),(R u62 Z2343 62),Z3599⟩,⟨Z758,Z1590,Z2613,Z3916⟩,⟨Z966,Z1821,Z2819,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1044 u5 5),(R u37 Z1876 37),(R (R (R Z2881 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z336 7),Z4110,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨(R u74 Z583 74),(R Z1469 u157 157),Z2414,Z3668⟩,⟨Z800,(R Z1627 u160 160),Z2655,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1081,Z1905,Z2909⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,Z1222,(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨(R u74 Z679 74),Z1555,Z2467,Z3757⟩,⟨(R u50 Z868 50),(R u37 (R u1 Z1666 1) 37),Z2692,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z186,(R Z4070 u106 106),Z186,Z186⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57)⟩,⟨⟨Z496,Z4158,Z496,Z496⟩,(R u57 Z1254 57),(R u37 Z2287 37),Z3495⟩,⟨(R u7 Z725 7),Z1577,(R u57 Z2503 57),Z3902⟩,⟨Z940,(R (R Z1763 u106 106) u114 114),(R (R Z2800 u114 114) u126 126),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4089,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),Z2048,(R (R Z3258 u123 123) u125 125)⟩,⟨Z538,(R (R Z1392 u92 92) u123 123),Z2370,Z3604⟩,⟨Z775,Z1595,(R (R Z2619 u59 59) u179 179),(R Z3921 u106 106)⟩,⟨Z973,(R (R Z1839 u44 44) u164 164),Z2829,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z994 u148 148),Z1853,Z2837⟩,⟨⟨(R u71 Z319 71),Z4096,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1184,Z2055,Z3298⟩,⟨Z551,Z1402,Z2385,Z3632⟩,⟨(R Z782 u14 14),Z1602,(R (R Z2642 u113 113) u123 123),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1050,(R u37 (R Z1888 u5 5) 37),Z2887⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1205,Z2170,Z3327⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2435,Z3692⟩,⟨Z808,(R (R Z1632 u64 64) u160 160),(R u50 Z2660 50),Z3947⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,(R (R Z1102 u54 54) u150 150),(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4137 u106 106) u124 124),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1227,Z2258,Z3441⟩,⟨(R u74 Z696 74),Z1560,Z2478,Z3825⟩,⟨(R u50 Z883 50),(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4076 u124 124),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z509,(R Z4166 u124 124),Z509,Z509⟩,Z1355,(R u101 Z2317 101),Z3522⟩,⟨(R u71 Z742 71),Z1582,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3909⟩,⟨Z948,Z1791,Z2807,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1018 u82 82) u92 92),Z1865,Z2850⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,(R u57 Z2067 57),(R (R Z3311 u124 124) u126 126)⟩,⟨(R (R Z571 u44 44) u140 140),Z1412,Z2394,Z3644⟩,⟨Z791,Z1606,Z2647,Z3932⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4043,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1058,(R u101 Z1892 101),Z2898⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1212,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3353⟩,⟨Z631,Z1502,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u1 Z817 1),(R (R Z1653 u92 92) u94 94),Z2664,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4062 u124 124),Z163,Z163⟩,(R (R Z1124 u82 82) u94 94),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4143,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1231,(R (R Z2273 u106 106) u124 124),Z3449⟩,⟨(R u7 Z710 7),Z1565,Z2484,Z3895⟩,⟨Z921,Z1727,(R (R Z2722 u54 54) u181 181),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z289,Z4082,Z289,Z289⟩,(R u71 Z1161 71),Z2025,Z3231⟩,⟨Z522,(R (R Z1365 u59 59) u155 155),(R u62 Z2332 62),Z3546⟩,⟨(R u71 Z749 71),Z1586,Z2600,Z3913⟩,⟨Z958,Z1817,Z2813,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1022 u82 82) u92 92),Z1869,Z2859⟩,⟨⟨(R u71 Z332 71),Z4106,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1196,(R u57 Z2080 57),Z3317⟩,⟨(R u74 Z576 74),Z1448,Z2408,Z3663⟩,⟨Z797,Z1612,(R u50 Z2651 50),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),(R u101 Z1899 101),Z2906⟩,⟨⟨(R u71 Z368 71),(R Z4126 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1219,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z644,(R (R Z1521 u14 14) u26 26),Z2463,Z3753⟩,⟨(R u65 Z849 65),(R Z1657 u92 92),Z2679,Z3956⟩⟩,⟨⟨⟨Z183,Z4067,Z183,Z183⟩,Z1129,(R u101 Z1941 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4149,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,(R u57 Z1250 57),(R u37 Z2281 37),Z3472⟩,⟨(R u7 Z720 7),Z1571,(R u57 (R u50 Z2490 50) 57),Z3899⟩,⟨Z932,Z1734,(R (R Z2748 u113 113) u125 125),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4086 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),Z2033,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z529,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u62 Z2346 62),Z3601⟩,⟨Z764,Z1591,(R (R Z2615 u59 59) u179 179),Z3918⟩,⟨Z968,Z1822,Z2821,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u37 Z1879 37),(R (R Z2882 u54 54) u184 184)⟩,⟨⟨(R u7 Z338 7),(R Z4111 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1200,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3321⟩,⟨(R u74 Z587 74),(R Z1470 u157 157),Z2415,Z3670⟩,⟨Z801,(R (R Z1628 u64 64) u160 160),Z2656,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1087,(R u37 Z1906 37),Z2910⟩,⟨⟨(R u1 Z398 1),(R Z4132 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,(R Z2221 u123 123),Z3390⟩,⟨Z680,Z1556,Z2468,Z3820⟩,⟨(R u50 Z871 50),(R u37 (R u1 Z1672 1) 37),(R (R Z2694 u114 114) u124 124),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,(R u7 Z1141 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z497,(R Z4159 u124 124),Z497,Z497⟩,Z1341,(R u37 Z2290 37),Z3500⟩,⟨(R Z728 u143 143),Z1578,(R u57 Z2506 57),Z3905⟩,⟨Z943,Z1765,(R (R Z2801 u114 114) u126 126),Z3980⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4090,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),Z2051,(R (R Z3259 u123 123) u125 125)⟩,⟨Z540,(R (R Z1393 u89 89) u123 123),(R (R Z2376 u106 106) u126 126),Z3608⟩,⟨Z776,Z1597,(R (R Z2620 u59 59) u179 179),(R Z3922 u106 106)⟩,⟨Z976,(R (R Z1842 u44 44) u164 164),Z2830,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z995 u148 148),Z1859,Z2839⟩,⟨⟨(R u71 Z320 71),(R Z4097 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1186,Z2056,Z3299⟩,⟨(R (R Z567 u10 10) u140 140),Z1403,Z2388,Z3633⟩,⟨Z787,Z1603,(R Z2643 u113 113),Z3929⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4040,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1051,(R u101 Z1889 101),Z2894⟩,⟨⟨(R u7 Z343 7),Z4117,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1206,Z2185,Z3328⟩,⟨(R (R Z623 u5 5) u14 14),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2437,Z3696⟩,⟨Z809,Z1641,(R u50 Z2661 50),Z3948⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,Z1106,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4139 u106 106),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1228,Z2267,Z3443⟩,⟨(R Z702 u94 94),Z1562,Z2480,Z3854⟩,⟨(R Z885 u26 26),Z1712,(R u37 Z2714 37),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z285,Z4078,Z285,Z285⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),(R (R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64) u190 190)⟩,⟨Z512,Z1358,(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨(R u71 Z745 71),Z1583,(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178),Z3910⟩,⟨Z950,Z1799,Z2808,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1019 u82 82),Z1866,Z2855⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1193,(R u57 Z2070 57),(R (R Z3312 u124 124) u126 126)⟩,⟨(R (R (R Z572 u10 10) u44 44) u140 140),Z1413,Z2401,Z3645⟩,⟨Z794,Z1607,(R u50 Z2648 50),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1060,(R u101 Z1895 101),Z2901⟩,⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359⟩,⟨Z635,(R u62 Z1504 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3745⟩,⟨(R u1 Z821 1),(R (R Z1654 u92 92) u94 94),Z2665,Z3952⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,(R Z1126 u94 94),(R u101 Z1937 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4144 u124 124),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1233,(R (R Z2275 u106 106) u124 124),Z3469⟩,⟨(R u7 Z713 7),Z1566,Z2485,Z3896⟩,⟨Z922,(R u50 Z1728 50),(R u101 Z2729 101),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z290,Z4083,Z290,Z290⟩,(R u71 Z1163 71),Z2028,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z523,(R (R Z1366 u59 59) u155 155),(R u62 Z2335 62),Z3550⟩,⟨(R u71 Z751 71),Z1588,Z2606,Z3914⟩,⟨Z961,Z1818,Z2815,(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4014 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z1870,Z2869⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4107,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,Z2086,Z3318⟩,⟨Z577,Z1449,Z2409,Z3665⟩,⟨Z798,Z1614,Z2652,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1901 101),Z2907⟩,⟨⟨(R u71 Z370 71),(R Z4127 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,(R Z2218 u105 105),Z3385⟩,⟨(R Z647 u69 69),Z1553,Z2464,Z3754⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R (R Z1658 u92 92) u94 94),Z2680,(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,(R u7 Z1135 7),Z1957,(R u57 Z3116 57)⟩,⟨⟨Z493,(R Z4150 u124 124),Z493,Z493⟩,(R u57 Z1251 57),(R u37 Z2284 37),Z3475⟩,⟨(R u7 Z722 7),Z1572,(R u57 (R u50 Z2493 50) 57),Z3900⟩,⟨Z935,(R (R Z1759 u106 106) u114 114),Z2783,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),Z2034,Z3247⟩,⟨Z531,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2351 u14 14),Z3602⟩,⟨Z765,Z1592,(R (R Z2616 u59 59) u179 179),Z3919⟩,⟨Z969,Z1828,Z2824,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1047 u5 5),(R u37 Z1880 37),(R (R (R Z2883 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3322⟩,⟨(R Z597 u92 92),(R Z1472 u157 157),Z2418,Z3689⟩,⟨Z802,(R (R Z1629 u64 64) u160 160),Z2657,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1098 u54 54) u150 150),(R u37 Z1907 37),Z2911⟩,⟨⟨(R u1 Z401 1),(R Z4133 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1224,(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u74 Z683 74),Z1557,Z2469,Z3822⟩,⟨Z876,(R u37 (R u1 Z1677 1) 37),(R (R Z2695 u114 114) u124 124),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,(R u7 Z1143 7),(R u37 (R u7 Z1973 7) 37),(R u62 Z3168 62)⟩,⟨⟨Z499,Z4161,Z499,Z499⟩,Z1347,(R u37 Z2291 37),Z3501⟩,⟨(R u71 Z733 71),Z1579,(R u50 Z2551 50),Z3906⟩,⟨Z944,Z1773,(R (R Z2804 u114 114) u126 126),Z3982⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4093,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,Z2052,(R (R Z3260 u123 123) u125 125)⟩,⟨Z541,Z1399,(R (R Z2380 u106 106) u126 126),Z3610⟩,⟨Z777,Z1598,Z2630,Z3923⟩,⟨Z982,(R (R Z1843 u44 44) u164 164),Z2832,Z4001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2285153 ok2285153)
