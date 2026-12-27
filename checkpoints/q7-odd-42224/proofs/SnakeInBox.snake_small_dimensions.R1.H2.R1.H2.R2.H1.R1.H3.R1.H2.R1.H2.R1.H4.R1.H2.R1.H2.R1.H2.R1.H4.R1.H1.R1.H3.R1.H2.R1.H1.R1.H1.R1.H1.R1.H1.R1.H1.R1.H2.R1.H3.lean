import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13892780056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 121510330671253) (lf 206716307161192)) (node (node (lf 14027071633) (lf 15302311990) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 123709890978005) (lf 3195149)) (node (node (lf 2214813709) (lf 136353669906516) (lf 2214813709) (lf 2214813709)) (lf 1135012671898730668) (lf 15503777959) (lf 3375425)) (node (lf 24741763391523) (lf 128106595147913) (lf 139104127590605) (lf 3277175))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 103915460010125) (lf 15101272277) (lf 8523833435)) (node (node (lf 29138736029701) (lf 136351925076026) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 17114603743) (lf 3375385)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 132506789404873) (lf 3490121)) (node (lf 125906229502117) (lf 7315497029) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 11543371820) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 123709622395033) (lf 139104060407996)) (node (node (lf 10256632915856606773254) (lf 14227767363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1396180759362289686) (lf 123709890961617) (lf 3211559)) (node (lf 2214797329) (lf 106115624304816) (lf 8855486620552901755048) (lf 3244383)) (node (lf 127005875298467) (lf 909391) (lf 62129722695729) (lf 12483354682))) (node (node (node (lf 1433759) (lf 13893009460) (lf 1433759) (lf 1433759)) (lf 35737416572945) (lf 53332555817045) (lf 3227907)) (node (node (lf 88520954912905) (lf 14227767375) (lf 88520954912905) (lf 88520954912905)) (lf 104466222637210) (lf 15906709733) (lf 3375413)) (node (lf 123708011454609) (lf 125358554316997) (lf 68727060930605) (lf 3506539)) (node (lf 10920940892388331929608) (lf 132506252353737) (lf 1085497268139327664) (lf 16107044871)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 1053944579064422562) (lf 118761551593620) (lf 25233924200)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 132504104607889) (lf 139103322218709) (lf 3244303)) (node (node (lf 6241394709) (lf 126458870415456) (lf 6241394709) (lf 6241394709)) (lf 106115691405471) (lf 62129454243913) (lf 3506497)) (node (lf 24741763391493) (lf 8560262142083443753096) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 1122313) (lf 15302197288) (lf 1122313) (lf 1122313)) (lf 8707655931444491223180) (lf 15101272265) (lf 2072701)) (node (node (lf 5704425477) (lf 109964048269376) (lf 5704425477) (lf 5704425477)) (lf 1387137825643986964) (lf 17114587295) (lf 3490073)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 128108608430249) (lf 3260747)) (node (lf 30239724216359) (lf 14027432133) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 3020005381) (lf 15302230060) (lf 3020005381) (lf 3020005381)) (lf 16040583343) (lf 1794139) (lf 1720444884832141422)) (node (node (lf 12282224791) (lf 16107044931) (lf 12282224791) (lf 12282224791)) (lf 104465886920854) (lf 8302034753247350751392) (lf 3375401)) (node (lf 6509830161) (lf 106115489988768) (lf 7315742763) (lf 3342687)) (node (lf 8486322024707295297670) (lf 1958095) (lf 13577312604388730732592) (lf 13422362631))) (node (node (node (lf 3288473613) (lf 126455917625396) (lf 3288473613) (lf 3288473613)) (lf 91882494582086001678942224) (lf 6241869909) (lf 3318163)) (node (node (lf 972861642219094152) (lf 1867983) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187765) (lf 1892455) (lf 3506485)) (node (lf 1335331) (lf 15503794375) (lf 13429788191944845393964) (lf 3260783)) (node (lf 1044931881915957412) (lf 8265082710607389065360) (lf 1007699) (lf 16912449543)))) (node (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 59926403964965) (lf 14564253847) (lf 16712007896)) (node (node (lf 1677893651) (lf 109963645616186) (lf 1677893651) (lf 1677893651)) (lf 3959857203) (lf 1135028616763703500) (lf 3358995)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 57731273269289) (lf 3195205)) (node (lf 95119098552483) (lf 1925325) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 14564270233) (lf 1711436586065690716)) (node (node (lf 12080840853) (lf 123158187999296) (lf 12080840853) (lf 12080840853)) (lf 12617949348) (lf 1585320401457348688) (lf 3440925)) (node (lf 14966841503) (lf 21475368992) (lf 136904835899593) (lf 3211601)) (node (lf 56628540203047) (lf 15906480325) (lf 140203773452463) (lf 11274616839))) (node (node (node (lf 253969) (lf 138550008840236) (lf 253969) (lf 253969)) (lf 35737416622121) (lf 6376087579) (lf 140203773386943)) (node (node (lf 10330320810210796666888) (lf 116561655005256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 1013430876934635680) (lf 3506473)) (node (lf 53330676293657) (lf 1613893) (lf 1941739) (lf 3473761)) (node (lf 26940786663433) (lf 62128917192777) (lf 132507192074449) (lf 14227767303))) (node (node (node (lf 5436088337) (lf 139650057355316) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 6510321749) (lf 3449251)) (node (node (lf 3959676955) (lf 16643981391) (lf 3959676955) (lf 3959676955)) (lf 139100906021045) (lf 13208400242012188368934) (lf 3424567)) (node (lf 10699336765825203077155) (lf 57729796874309) (lf 139104127639781) (lf 3408241)) (node (lf 1044931881915941000) (lf 1744981) (lf 8523817079) (lf 94568200896536)))) (node (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 11068532859376786292772) (lf 14899937430) (lf 8389615723)) (node (node (lf 46732801122323) (lf 123157785346106) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 12913153249393756454942) (lf 3227927)) (node (node (lf 2080595991) (lf 16913301628) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 66527500509225) (lf 3227975)) (node (lf 125906229436579) (lf 5436448837) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 136903762026697) (lf 16980476092)) (node (node (lf 17044108140563) (lf 136352327729216) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 1585320401457250336) (lf 3391779)) (node (lf 6509830175) (lf 106115691421873) (lf 136905372803241) (lf 3490133)) (node (lf 96218610196643) (lf 15906480269) (lf 62129856946281) (lf 12080021511))) (node (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 14832853147) (lf 140203706269886)) (node (node (lf 1261025489527685128) (lf 131954818023496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414197357163462682) (lf 1925351) (lf 3391789)) (node (lf 123708011454623) (lf 117111747322053) (lf 68727060930667) (lf 3359079)) (node (lf 57727112224777) (lf 101553901283135817486237712) (lf 1085498367919587504) (lf 1867783))) (node (node (node (lf 10805715081) (lf 109963377180726) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 68725718556749) (lf 3547567)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472877) (lf 15638257831) (lf 3359035)) (node (lf 11476983971) (lf 12101532530700077006856) (lf 132507057823917) (lf 3359091)) (node (lf 58827831894059) (lf 1531274456545771540) (lf 8523800631) (lf 105563317338136))))) (node (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 120960776315076) (lf 206716307161192)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 139103322218715) (lf 3244301)) (node (node (lf 6241394715) (lf 138552693194836) (lf 6241394715) (lf 6241394715)) (lf 1135011022429913260) (lf 1071984270166769830) (lf 3408193)) (node (lf 29139809902627) (lf 119311039013061) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 1237127) (lf 13892911144) (lf 1237127) (lf 1237127)) (lf 130304812884133) (lf 14564368585) (lf 8523833403)) (node (node (lf 46730922074117) (lf 138550948364346) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 15101321375) (lf 3408153)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 132506789404841) (lf 3162443)) (node (lf 1026919682631049378) (lf 5167947789) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 13892943916) (lf 900812294652502150) (lf 900812294652502150)) (lf 16040452267) (lf 136904298930329) (lf 2089087)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 11437512780695877238806) (lf 123709890896033) (lf 3227943)) (node (lf 4362346521) (lf 106115624304800) (lf 9150634525732254580904) (lf 3277151)) (node (lf 6715398561535624495238) (lf 1712335) (lf 13577312605488510992464) (lf 12885426183))) (node (node (node (lf 927837191354318982) (lf 116560312827956) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 68725987057755) (lf 3252619)) (node (node (lf 119307280490633) (lf 14228774996) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844155546) (lf 15906676933) (lf 3391797)) (node (lf 1008894837821472912) (lf 1630279) (lf 62129722466349) (lf 3195245)) (node (lf 10920940892388331913224) (lf 123709085524113) (lf 1007735) (lf 16107233392)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 120960574849172) (lf 16712007896)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320616) (lf 139103322218701) (lf 3260687)) (node (node (lf 1279039888104259596) (lf 131956428636256) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 140200686117051) (lf 62129454243881) (lf 3522881)) (node (lf 29139809902597) (lf 876635) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486540) (lf 16711950553) (lf 1711436586065690716)) (node (node (lf 5704687637) (lf 12885549120) (lf 5704687637) (lf 5704687637)) (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3522841)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 136905372803301) (lf 3293515)) (node (lf 56628003282983) (lf 14832771277) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 5167751181) (lf 126455380754476) (lf 5167751181) (lf 5167751181)) (lf 1450033) (lf 6376104027) (lf 1720444884832141406)) (node (node (lf 819742003801809030) (lf 16643981379) (lf 819742003801809030) (lf 819742003801809030)) (lf 12752183462) (lf 1013431976714764448) (lf 3408169)) (node (lf 6510092321) (lf 565315) (lf 7449960491) (lf 3375457)) (node (lf 1384489) (lf 1712209) (lf 132507192107241) (lf 13422878792))) (node (node (node (lf 3288473609) (lf 131953475846196) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 8389369947) (lf 3326211)) (node (node (lf 972865490711134344) (lf 15435874383) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187757) (lf 61029942616103) (lf 3522869)) (node (lf 2617548835) (lf 1035941177416278150) (lf 132507057873125) (lf 3285391)) (node (lf 8560081976655523119240) (lf 8855378520966094717072) (lf 1007667) (lf 16912539772)))) (node (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 59926672416805) (lf 14966907031) (lf 16712007896)) (node (node (lf 29138736029715) (lf 12482895930) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 1826911) (lf 3490067)) (node (node (lf 2214846491) (lf 15436906598) (lf 2214846491) (lf 2214846491)) (lf 140200686117039) (lf 66528037642313) (lf 3227973)) (node (lf 99517145063587) (lf 1925339) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 139649252048936) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 16711884953) (lf 208915598770268)) (node (node (lf 14228324501) (lf 15302393920) (lf 14228324501) (lf 14228324501)) (lf 12617949332) (lf 12986944728738600452128) (lf 3490077)) (node (lf 1318945) (lf 175926222913568) (lf 136904835899561) (lf 3375445)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 8855513644349823500462) (lf 11275395112))) (node (node (node (lf 385041) (lf 139649520484396) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 8255135771) (lf 17114710238)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 1892581) (lf 3522857)) (node (lf 53330676293649) (lf 46734412161093) (lf 1958123) (lf 3490145)) (node (lf 57727649128487) (lf 53331750363153) (lf 132507057856721) (lf 14228185172))) (node (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 132503030849705) (lf 68725987057741) (lf 3457285)) (node (node (lf 3959644179) (lf 16644694136) (lf 3959644179) (lf 3959644179)) (lf 139100906021037) (lf 13208400238713586106406) (lf 3473719)) (node (lf 11208532131) (lf 44535120437257) (lf 139104127639725) (lf 3457393)) (node (lf 32438747504683) (lf 51132995624981) (lf 8121147495) (lf 98966247473176)))) (node (node (node (node (lf 188423) (lf 105564391079976) (lf 188423) (lf 188423)) (lf 11068532859376786243596) (lf 14497136790) (lf 8389615707)) (node (node (lf 1677893637) (lf 15302344762) (lf 1677893637) (lf 1677893637)) (lf 3691405331) (lf 12913288357382577569822) (lf 3277079)) (node (node (lf 6375596059) (lf 17047519358) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 132506789404901) (lf 3260743)) (node (lf 99517413531813) (lf 6241787981) (lf 61030076833839) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 119311307448473) (lf 16980345020)) (node (node (lf 30238247673875) (lf 138551351017536) (lf 30238247673875) (lf 30238247673875)) (lf 65424633159703) (lf 1585320401323032608) (lf 3424547)) (node (lf 35736342749209) (lf 106115691421857) (lf 132506789159081) (lf 3539285)) (node (lf 100616656707747) (lf 663631) (lf 62129856946225) (lf 12080701492))) (node (node (node (lf 1433745) (lf 12080144436) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 14967070875) (lf 3162371)) (node (node (lf 1261025489527668744) (lf 136352864600136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11585104749883086422042) (lf 1892515) (lf 3457325)) (node (lf 106113677861009) (lf 125908377215173) (lf 62129722712109) (lf 3408231)) (node (lf 57727649128457) (lf 132506252353741) (lf 8892402629997261095088) (lf 1867911))) (node (node (node (lf 11879456905) (lf 12214460470) (lf 11879456905) (lf 11879456905)) (lf 132503030833321) (lf 6241820749) (lf 3178761)) (node (node (lf 12483543195) (lf 15302557780) (lf 12483543195) (lf 12483543195)) (lf 139100905971885) (lf 131407277777095) (lf 3440955)) (node (lf 1368227) (lf 114912455614661) (lf 139104396091597) (lf 3391859)) (node (lf 10994736874783114616866) (lf 1531270608053633044) (lf 7986798647) (lf 10201096216))))) (node (node (node (node (node (lf 1327238) (lf 123155503644696) (lf 1327238) (lf 1327238)) (lf 129205167022243) (lf 990910679573102740) (lf 25233924214)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 139103053766869) (lf 3162383)) (node (node (lf 6241345557) (lf 139652204838996) (lf 6241345557) (lf 6241345557)) (lf 106115691405495) (lf 1908841) (lf 3440961)) (node (lf 29140078338083) (lf 8560262142083443769540) (lf 139104127393965) (lf 3408249))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 6936768500368374268044) (lf 16711885013) (lf 8255266875)) (node (node (lf 46732801155093) (lf 139650460008506) (lf 46732801155093) (lf 46732801155093)) (lf 169328347856932) (lf 140202833862815) (lf 3424537)) (node (node (lf 14966595743) (lf 136355548954736) (lf 14966595743) (lf 14966595743)) (lf 7084410014100092207262) (lf 136904835915977) (lf 3195211)) (node (lf 1368103) (lf 7315628109) (lf 140203907735787) (lf 3383707))) (node (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 136903761928345) (lf 69827243663455)) (node (node (lf 10671562903) (lf 1867843) (lf 10671562903) (lf 10671562903)) (lf 1396180759362191382) (lf 123709622460577) (lf 3309863)) (node (lf 6509830169) (lf 869299194305052832) (lf 1925227) (lf 3293535)) (node (lf 8486285992611741450374) (lf 1695943) (lf 13577312605488510992432) (lf 12886007872))) (node (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 6510321755) (lf 3285391)) (node (node (lf 720660063086346376) (lf 15033172047) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366643761306) (lf 130307766132933) (lf 3424565)) (node (lf 1008911880453079192) (lf 12027628456416746422278) (lf 68726792233005) (lf 3309933)) (node (lf 97318121824393) (lf 132505178546321) (lf 974931) (lf 16643981319)))) (node (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (lf 26941055131661) (lf 14967054535) (lf 2040040)) (node (node (lf 82814444134824463330082835) (lf 105565599039546) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827363070096) (lf 139103053717709) (lf 3293455)) (node (node (lf 1279072873855795220) (lf 136354475212896) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 106115691372719) (lf 66527500755017) (lf 3547567)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 9298240007367613317292) (lf 3506553))) (node (node (node (lf 40133852209157) (lf 131952670539816) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488437388) (lf 15101272217) (lf 208915598884972)) (node (node (lf 46732801122309) (lf 13893107776) (lf 46732801122309) (lf 46732801122309)) (lf 169328347742228) (lf 1843297) (lf 3326235)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 175926222913568) (lf 132506789388489) (lf 3342667)) (node (lf 56628540153895) (lf 15906513101) (lf 140203907735727) (lf 10200743943))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189365801) (lf 6241869907) (lf 1720444884832075870)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 12752183446) (lf 1013431976714698912) (lf 3424553)) (node (lf 35736342700049) (lf 581699) (lf 13355992209000642732074) (lf 3408225)) (node (lf 26940786663461) (lf 53331750395977) (lf 132507192107217) (lf 1105999))) (node (node (node (lf 5435957257) (lf 136351522422836) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 53332555767885) (lf 3350935)) (node (node (lf 972865490711117960) (lf 16107044943) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472891) (lf 65428391780391) (lf 3359031)) (node (lf 2885984291) (lf 1646665) (lf 139104396091627) (lf 3309935)) (node (lf 1044928033423917192) (lf 6107603027) (lf 679987) (lf 17046757502)))) (node (node (node (node (lf 78582687194285503361908741) (lf 98967321215016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416781) (lf 14899937478) (lf 16712007896)) (node (node (lf 46730922074131) (lf 13893058618) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 69825498701915) (lf 3162391)) (node (node (lf 2214846487) (lf 16107995248) (lf 2214846487) (lf 2214846487)) (lf 140200686117023) (lf 66528037642281) (lf 3342661)) (node (lf 125905424130211) (lf 128657491869900) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 98967589650476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 123709622493385) (lf 139104127525053)) (node (node (lf 14228553877) (lf 126456722931776) (lf 14228553877) (lf 14228553877)) (lf 12148048020) (lf 1585320401457348640) (lf 3522845)) (node (lf 2214846489) (lf 175926222913568) (lf 128108474212521) (lf 3391829)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 9372022478413690945710) (lf 11543085063))) (node (node (node (lf 9961593105864873607174) (lf 100067638165556) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 104576584825608357357961242) (lf 17114710206)) (node (node (lf 1261025489527685140) (lf 15302459464) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1414162721943142426) (lf 1925349) (lf 3195179)) (node (lf 106113677910169) (lf 46734143692805) (lf 16040943787) (lf 3514795)) (node (lf 26940786647049) (lf 62127843385361) (lf 132507057660081) (lf 15033171975))) (node (node (node (lf 10805715085) (lf 105565330604086) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 6510321741) (lf 3482023)) (node (node (lf 6107389979) (lf 16912449615) (lf 6107389979) (lf 6107389979)) (lf 106115557138605) (lf 108203214782563847118569510) (lf 3506487)) (node (lf 11476967587) (lf 57729796874249) (lf 139104396091621) (lf 3482023)) (node (lf 32438613270563) (lf 51132995510293) (lf 8121147447) (lf 100065759117336)))) (node (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 122060287819926) (lf 8389615675)) (node (node (lf 3556974613) (lf 126456320278586) (lf 3556974613) (lf 3556974613)) (lf 3959840803) (lf 15101321435) (lf 3293463)) (node (node (lf 6375596055) (lf 131956831289446) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 136904835916005) (lf 3342663)) (node (lf 125905692598437) (lf 7315529805) (lf 69826438324271) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 11543273516) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 136903762026649) (lf 139104060407996)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 123710025212121) (lf 3178789)) (node (lf 53328528793625) (lf 106115557105825) (lf 136904835670185) (lf 3359067)) (node (lf 100617059377319) (lf 647239) (lf 62129856913457) (lf 12214255623))) (node (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 122060556427418) (lf 3187075)) (node (node (lf 119307280507029) (lf 138551887888456) (lf 119307280507029) (lf 119307280507029)) (lf 105016045559963) (lf 1925283) (lf 3522861)) (node (lf 123705863905425) (lf 125908377247941) (lf 68726792478765) (lf 3424615)) (node (lf 10920940892388331929636) (lf 123709085556881) (lf 1085498367919390896) (lf 15435874311))) (node (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 8389369941) (lf 3326217)) (node (node (lf 14631026843) (lf 126458065109076) (lf 14631026843) (lf 14631026843)) (lf 864795044787683500) (lf 131407277777063) (lf 3522875)) (node (lf 1400995) (lf 119311039013063) (lf 139104396091565) (lf 3539315)) (node (lf 102816082665643) (lf 12544200348022960848916) (lf 13798732086666477748278) (lf 109961363914776))))) (node (node (node (node (node (lf 872488965) (lf 15302066200) (lf 872488965) (lf 872488965)) (lf 1053937981860438178) (lf 120960776315028) (lf 206716307161192)) (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 123709890928845) (lf 3211535)) (node (node (lf 6241345549) (lf 15302656096) (lf 6241345549) (lf 6241345549)) (lf 106115691405487) (lf 66528037642343) (lf 3473729)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 9298240007368016167084) (lf 3424633))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 14564368537) (lf 8255135803)) (node (node (lf 3556941829) (lf 12885450816) (lf 3556941829) (lf 3556941829)) (lf 169328347856916) (lf 17114587355) (lf 3473689)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751483038) (lf 136904835915945) (lf 3244363)) (node (lf 30239321546787) (lf 7315496973) (lf 132507192090799) (lf 3408255))) (node (node (node (lf 3020038157) (lf 123156845821996) (lf 3020038157) (lf 3020038157)) (lf 16040452263) (lf 9150593986187708924056) (lf 14093884496544902529118)) (node (node (lf 12282175639) (lf 15435874371) (lf 12282175639) (lf 12282175639)) (lf 105015642742935) (lf 1013431976714764496) (lf 3326247)) (node (lf 4362346513) (lf 106115624206496) (lf 7449976939) (lf 3318163)) (node (lf 8486322024707362447494) (lf 1827023) (lf 13577312605488242360368) (lf 1105987))) (node (node (node (lf 1140957193) (lf 15302295604) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 68725718605909) (lf 3293443)) (node (node (lf 972865490711134356) (lf 1867855) (lf 972865490711134356) (lf 972865490711134356)) (lf 104466155389082) (lf 1062977070777794724) (lf 3473717)) (node (lf 1008911880453030032) (lf 12027736546106338197510) (lf 13429734148749316948012) (lf 3211631)) (node (lf 792726454291169416) (lf 132506252353681) (lf 974899) (lf 16644104312)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 59926672416811) (lf 14967054487) (lf 2040024)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 1008927827197329612) (lf 3326223)) (node (node (lf 1279072873855746060) (lf 138553498501216) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 106115691372703) (lf 66527500754985) (lf 3178821)) (node (lf 10773096719422698307588) (lf 1794253) (lf 1957999) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 16711885001) (lf 208915598884956)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 53332690051105) (lf 3391773)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 21475369008) (lf 132506789388457) (lf 3178833)) (node (lf 56628540137507) (lf 14832738501) (lf 140203773485287) (lf 10201653272))) (node (node (node (lf 13691617421) (lf 136350985551916) (lf 13691617421) (lf 13691617421)) (lf 35737416622125) (lf 6241869851) (lf 1720444884563640414)) (node (node (lf 18143619768341) (lf 13422420040) (lf 18143619768341) (lf 18143619768341)) (lf 12282282134) (lf 1013431976446263456) (lf 3457321)) (node (lf 53328528744465) (lf 680003) (lf 16040960235) (lf 3440993)) (node (lf 57727112241189) (lf 62128917192781) (lf 132507192107185) (lf 1695879))) (node (node (node (lf 3288604689) (lf 138550545711156) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 68725987057749) (lf 3416479)) (node (node (lf 1269787) (lf 16107823216) (lf 1269787) (lf 1269787)) (lf 103916399665325) (lf 13208400242012188368966) (lf 3408183)) (node (lf 2886000675) (lf 57729259986953) (lf 132507057873069) (lf 3342703)) (node (lf 1044931881915957384) (lf 5704933395) (lf 1666398940255895602) (lf 92369177608216)))) (node (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 11068262641749675245580) (lf 122060287819926) (lf 8523849851)) (node (node (lf 3556941843) (lf 116560715481146) (lf 3556941843) (lf 3556941843)) (lf 3959873587) (lf 69825498701855) (lf 3211543)) (node (node (lf 6375612447) (lf 16644866168) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 62129453998121) (lf 3211591)) (node (lf 99517413499043) (lf 1679437) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 123709622493337) (lf 16980476124)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 12986944728738600452128) (lf 3359011)) (node (lf 4362346527) (lf 175926222913568) (lf 136905372803273) (lf 3424597)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 1974385) (lf 11543830572))) (node (node (node (lf 1187975) (lf 102266661453876) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 14967087323) (lf 17114579134)) (node (node (lf 1261021641035644936) (lf 126457259802696) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1414197357163462698) (lf 1876131) (lf 3309867)) (node (lf 123705863954585) (lf 11953832472922519257092) (lf 1941613) (lf 3539297)) (node (lf 57727649128485) (lf 62128917192721) (lf 1085498367919587536) (lf 15033491552))) (node (node (node (lf 14026940557) (lf 12214362166) (lf 14026940557) (lf 14026940557)) (lf 106114751766697) (lf 8389402717) (lf 3514795)) (node (node (lf 10404369013426501148690) (lf 16913129596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472885) (lf 13208400242012120989734) (lf 3522871)) (node (lf 1351843) (lf 12101532530700077023240) (lf 132507057823949) (lf 3539313)) (node (lf 58827831877675) (lf 1531274456545771588) (lf 8523800679) (lf 102264782405656)))) (node (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 14899789974) (lf 8523833451)) (node (node (lf 5704458261) (lf 131953878499386) (lf 5704458261) (lf 5704458261)) (lf 3959840787) (lf 140202833862875) (lf 3326231)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 136905372803303) (lf 3424585)) (node (lf 125906229469349) (lf 6241755205) (lf 69826438291503) (lf 3506557))) (node (node (node (lf 900803498022609030) (lf 109962706092076) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040468655) (lf 136904298930377) (lf 139104060407996)) (node (node (lf 10256524826167014998022) (lf 13422362691) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1396180759362289702) (lf 123710025212065) (lf 3309861)) (node (lf 53330676293663) (lf 869299194305052832) (lf 9150666052579048063176) (lf 3211615)) (node (lf 127005875314855) (lf 778319) (lf 62129856716849) (lf 12214919222))) (node (node (node (lf 1433735) (lf 12080242740) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 1810525) (lf 3195139)) (node (node (lf 88520954929289) (lf 139651399532616) (lf 88520954929289) (lf 88520954929289)) (lf 104466222637226) (lf 128658297356450) (lf 3178801)) (node (lf 123708011454617) (lf 125358017413317) (lf 68727060930637) (lf 3457383)) (node (lf 10920940888539839889416) (lf 132505178579089) (lf 1085498367650955440) (lf 15436144742))) (node (node (node (lf 11879587985) (lf 123157516910646) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 8389369933) (lf 3178765)) (node (node (lf 2214813717) (lf 131955623329876) (lf 2214813717) (lf 2214813717)) (lf 1135012671898730676) (lf 128108608413863) (lf 3350935)) (node (lf 1351717) (lf 128107668906183) (lf 132507057627309) (lf 3252619)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 2039929) (lf 10201194520))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3c05b8b2d81aa0cb4595c9750d492ca62198a02964f0a444d543778a2e0f441bb4b25818e0b3a591c5fb035a0afa590c5f50c0d2c7e00d801d058528162f585e714092c760d6851103bd2c6e4a382a4963302941564b17860a0b8258ac45901f92c4e0ad8283068d2c4617482b0961f25243164b0d80fe018a585c35d08052c262f88604960f26043ca4b0584e6018a581c4db00092c061888a8c95ff16a43294afd851209d40314afb8626195257cc56d15ef15ec1ca4af5818e1062579c36908292bc62f886028e4701fc11f80628cbb1974391838c95df031c5434aed8f26197a575c6170c592ba63c4879a95cf04a407d41678bf2164c285893e82cb059402c81668c9f029415385ed07f5193632785e30c992b9631182d695c7179c2f5864a95c314643044adf8f361cde3c4873695bb17e41604adb8bd618ba568c1fd15a1170e2c985c295b3155c31f4ad781660aca56ac72507192b4e14b82d895a30c5c16f46b38aae18da33bc6770d652b3e0cf82b485570a441554acd863a0c7c0314acb916615d445b4ac98942195a337c66f0dc51a7e2f386048cdb1a7c1c6866d0e590c261838308958f0c7416f4ac58a6e182a561c7050ce319c43c38abe8cdf19bc3c28abe95830f8422084d0957f17d43024abd86260c540314abb83de05cc0f84ab98a7a2ade2178612956b0c141664ab394a21b8a558c79b0c65089e4dc83fa83ff07fc1134aaf85f218ea556c507155720a4554c4d310552a9e1d78360954b065c15b4aa3832e287a357c7990d5d19062be86409543155c2ed4a9f8a0e2a7652388069537066c13d81f0953315d44adc63709aa256a54bc3b1075e18da54ac19b143d2a4e4268a918aea18da547c5830c6d2a362d48654951715f431b4a89855a25b64b686e28e371dac38d4a8786d2106a542c5f5149d2a0e23e8a818c3a18ba53fc5e90c5d29f622b863694f71b8c53cc66f0f0a181253bc19b144529d621c861094e702cc15a4a718f8a25fc4594a6f86221952536c1bb00090c26184806294d702d40744a63837a298a534c23d14cf048c0314a6583760b3a531c30d0591298605a80e494bf09c40de81ee94bb19d437346b58cf21ad236dc7750db5296e3db897f10912966138806294af295c4334a3b947628a252bc7bb12fd29560f881ef02e6068a529c19305612946337874d0975293e19a869d8e0a19c43c386048cd319a434e49df88e2277a526c4bb0ce21d3a525c477021d29262be8638948f134c4044a4592ee0cd24d1c6710f0e180a385c33513461c2a521c4d310d11b663cc86d894831f8c0024a3f8fce001251ec43101d5277e25d89df0e6928ee51086069473117c2034a3784ee066c0f34a358f760012519c8290f6625fa518c5830c7128be4a28702945b1edc0024a2b90921f6c0c88004945311c41ff46d58f261b52513c807144b1ebc4bf4a2385ea0ac2510c95d0f09287e17d82b09337266c3574a1d900e1fcc40782fb1437160c31f46158a62185250cc5070c05285e3e988e300c528563e2800494271f040024a119166057c4834a0f85ee18ea506c535033e07b2505c907123628262508652940f0a142ef4a0593820cba4e2c5711389280e28e860a940314cc30a46958f221a524ffc9d30e9527f64c086c8825704ac07e49fb875e0d7a4fcc4250c1d27de0bb82b08ddb1bb43d286a093eb01541c686870f261c924f9c52b0c1527c62ba863893df124c32b49ed8a5618324f5c489080d27a628e860c93cf12d44f2c7090ea71d543a949e3896a27863cb89df8f321d324eec9950ee1276e0d082b0938319243d1c9c10f45276617b82b28def19e437b49d788e2052c25a49d582960cca4e9c7a50f451d763ae87890f5127463c48786939f1d6427849cd89e2261c3c14127824e032a4e5c2571393050c19b49c78f521bc63c486f0938b16041ca49c38aae18e24e0c7a50e0126fe33c86ea937b1b8c4ddc7990d4526e639c86e8936f11f431749b582fe07c24d9c3b7009d1de63bc85ee93630a140aa83468cf7015401a86850f2219ea4d7c45f0c651c7638e868f80aa19b434749ad88ee12d24d5c187054926a60bc81c8934f05640b08062934b1bac4d1c6070cf21e3a4d0c1510661267e4a7879a8e7319dc39c422d85220a9a115c22d045605d4104499d932e0cc24cdc7990e0526660a883310c5e265e38189958f321e5a4c9c96b0c19264621e860e931f0f9c266498d93021e0a4c5c14b12f5262607d845c930f1e943ac49858bf6095c0d6832d057e260e38089818f4a1bb24bfc4d7000925f629c860c92f7181c4bcc33112ef1e1c4bac7890e0925ce087810d009225c607980f112df000402a865f0f261a1a4b6c66f0e060cb24b5c52b11a91a0e2f283f88cc7043c086804d01e61a0c330c0010cc619824b4c60712cf1e1433786e3054d259614882a492c70a3c1524961851e0a9a4afc6790e1525763cc873492b7120c245839492b3016402d832492af023c15b495580020e34330877f0e4d254e244863692a30bdc31c494f8ce21b92335c0010cda19aa4a6c62d1297180c4a4c7970f321e124a3c785128b1e64371494380aa09a434287910dbd25060c98004927f06b4278493d836216542784475879e11d425d493b9106141c442493986b6100a49bc913126b141c48a4933909e2494498c25f065d) (q (ReplayFast.packedGroup 6 0x115639e8454871b1cac1c641718d6e05c2346c6bb02e11a2635c8170811b1a4404646858d26023202ac68d00a919ce34280548ccf1a2402a40158ce60052000c66700012e1e5f88c1e95bb006c5c3472587821c9233dc0190cf524f62fd893c941b10bc54349a9852e2b72391c03d141906de00e81b6836700740d941b5803a06d21ecc3bb07b10d5e1a583568b430f042d045a38782168a24dc3bf093512661df8498806b006401a4367803e0d9a1b2c01f06c9030600d80c0817f006c05f43c987922ef21f5c3c90e4501060108040807f008401f43c387860faa1f4c3c307d1032e01180ca8b6709044d441c7804a071a0e2c025038912ae1e485b2838700940e141c9804a07221e3c3c7095516d61e485b480870084021478784862eea093c023024d1cd63c387850f121e643cd8735191f2e243174c8d90f2144c4424c8b86220d1a644c4a109951a2e345805495db00045768696989311f46244c878c0a1e1c3c4879b190b11bc3174c83814a08b232fc65f000132060d681de98ff145448a4c7d8c3a2c3a63dc61d14f218b237ec70d0df931e61488b3894d30b6437086f98f4a1be203fc07f14d131de2f883f317a131d630b85f114f218aa639c5f317f11af624f86568cb700040c7865b0f221af21f9c29112ce0fcc30e82910c0a1de43c14c3788fa30da638c5190c0d19be147866f054d31be25083e10852131a636c28104de018a5f0c5f517c2187414785f50c0a259c3c183f30ef31e943bc4c6b88de2f82392c38d0b421c943c9876698d3274c3c14bc38f0e185c5e14c6789261052064c0c90599319630386eb8f1e1e1438687990dd61cd45c2cb85054d2ba64cf82ac94c3008c0108a6095bf2b7c31747598f4a1d6427742c98046009416447c1912a1f02372cae90dc9318e2d2865498ab185c62a8af098c3145459c4c5f87560ed42ee4c5d8be6286262dc35118b315e42734c578c0e31564a4863098a702dc20f4c518a261802627c30b05bd313601180270835312e2c785d88653016c02c8328989302ac5e94c47815608b227ac1ad0b2613d2622c60317ca2ab2621c6170c5d10761b4841c987b30f444e4c41909630fe26988488d171dac3454c3d89a6226a61dc28f16452ba65748a80987315fc2ee4c3781562f1a61ac0ab08be2f1a619c5f5051e02ac4b349cf8f4a273a618c0b70585288651086048403080416f4c2f85521b3c0ee4c2d815630ae2fa8c298c061e3c38686eb12c12ac622f86030f0e1e245584c2786a2023c1fe4c2589a620a2611c8811843134c44147df8fbe00124d9c9b317e92f1630b8bc4983f177c2f083b50a9e0e5260ec91d1837134c48a4c198a0e144c46b4c1789a6246a60ac4d3100d2d1e2f88b469827134c45943af875e0eac1c24c11816e0b42607c20505c93036187830d00c52dce2fa828f16e5302e0c38828981300940138502980f0a3c4d54c0589421052601cc030a3214344154c03903e143c46b4c018f6614643e54a59850629625ffc42d15e92ff6190832300c52bd62508af497f7031c0754bf9979222ca5fbca790c652fd601b808297e70c8c5ee4bf187920f0c2ef4bef8c5e17a41fb4bed8f0a18225f5c56112292fa6011800497cf134c4404bc187a21722371cbc113561b8c37287990f121e143cd86050bc618ba5f2c5150c052f8e269890897c329e45404bdf859606f40318bdd81860b325edc90917b3134c4834bd7837e0b3a5eac5e70bca2eb25e9cbc5054d2f4630b85f1179f29e43174bcd89a624725e5c023004e107a3e0c7c100c52f2626988b4978f2f044b382a70bc62f163728bc395d218ba5e0c5e714f22b6a5dfc0b7092610625dec4d309aa16d25ddc555040d2ee601d81ee976f185c3254bb58f22196c00047138efe1c4a5d9c1bf176300f40f74a2194420fda528c9230bf6222a3cbca510f2d2ebe13b8340975b0a9c4dcc9b907f12eae4af8330975318143c287990e6a02ac5c28966974f18745d2c4770c5d1cb6396838c9747260c1984ba1814a1aa25cfc54f0bbd2e7617782b68d531aa406d4b9b851e0b0a5c6cb8d013a1aa6354875517331ba41534b978fda25fc48d4b958846101a5c9c48508b9299e16782cd048a299a53cca790f2d2e464bc8604971f06f41654b8d813a036a526ca4d0f0d2e2e23783f8971317a41fc4b87817a02ec4b74b858bda0fe252ec493083d1b3e52e86ce970718c456fcadf07f12e06215860e96ff27742e44b7d84fa09b40314b7b828a12ea5bcc58f0bb91a9635287890e9e2d62355c7890d4919e633c86aa96ef097c52246878d0e01525afc25716bd2dd605782b296e72c6c3034b71928e2c9a5b7c7050de22c8a5b6c5250c152dae222860e8ceb19d43674b69931a181a5b3c7830c0d2d960df82ca96c7052c522ca450c111b363c486cc96c3068415b4b5f948a2b825aec09f169d2d6e4f284ba92eb0cd44ba86cc96b30f4425d47278e4e0e325abc143066126ee4dd873496ab031c20d4b5382a203525a8c4330c1d2d3e0a28b4a969b0d441ff4b4b8066036a5a4c4430c1d2d1e2f98922968b031c1664b43814a0fea5a0c5f30a1a181a4b3c9670c092cfe14285e081bf037c0f34b3d8a76178259dc1bb05952ce64b386088e5306240f14665871a19943944b37816e2a1a59ac1a9057d2cce30480d50f1a2cc63aa86a8965f) (ReplayFast.packedGroup 6 0x4e434786370aae040412d8cba82031b9c36d86e10df2086410d81f70202012c16c86270e59114e65e8901101a228422980a5197e08b265eccbd08a5332e215860a9993095c663c9450e060cba662c70306612a2e545889e997b0a3c65e8cbf198702741534cc1814a0a9a65fc9450e062d5a65ec28f100602ac15386e1128a26043818b23065e20241318cbb995a202a65cc525156d32de5918cb59242134c48c4cb3964624845018918966f10bc59b4cb1832e0ac250ec363082d1b5e2a5800180021b5c0fd4453943a114a657c5050aae134426583cb0ba617242508928995b147c30643f582a20fd2648cc9105810fd6019851707a22d2c1bc83f5097532ae4c08b229953095c19744538572114a352c14508e21a945ae4ca58bf20a5c4d48c1f992e0afa50ecca9194a287460f8cab013e050c19887050d562d2c21788dc9957027c0a18b570e0a1aac5a5863b05f610bc42e4ca98c1e3296495886d19472a8c51f4b37966e0352341c09f01b60354015802f194611c425d83ff07760d2c64b8683057d328e46188e51222325c5f84c9d977e12d260fc86312061a2617d863a86ef00cc1bb4453983e114c3448815106220bc64e8a0f103532763f7809f02862d5c38187050e122574355875301b610bc215881f104e11c425d837307fd1a262298c1f0d12213c42888350fe220dc6578caa8d13114c60f868910aa221c44487f5195a2bfe04f825702860cdc38286ab01b600cc21788788d13114c60f8689101e1fdc3f9880d195210bc14b8257065e1c044c08b230df22f74384875313a61ff457f842b10092bfe40487fb08e2052c25d84b5079a0f44249880b193a2bfc4084c9d852e17e43118ae50c9212540fb87248d13307c34483711939325e0d48ca286e33264217837111ba1fa446688f50c1a141464b842b121d325e019809f08e205145a786a10d461a9c4c086f90d5e19d40878bb5008e32c21b8c42b194a32cc1b88033192d0dc60a28471013e036c35086a30d4e1aac4c086f90d5e257433a874f021e0ffc25a84bb008e0d2c1df8a0f10ba1ee41b84cb3828a11c404f87c3114e22ac4548033169e1a8435186a70d56260437c86af12ba19d43a7810f07fe12ec023837186e22ed4658cbdd12e532964588a0f10c91a2612b8caf119623c4450809f02861a2419787010e061c144ae86ab0852036c06a890d194a11c43414caf885e1a22229c453193d32b650788749957283c41d4ca9941e1fe2653c1f312dd3296017802b052e260437c82bf17ba328e0d38adc99430bdc4334c9f8c1e327645c892b141e21b264dc35507fd326644688a3141e215a64bca0f10b90b5604f847107fe0d2c25d83bb00360b525dac1a70302077a1dec3bd0e3a0d9a229cc1f08a620dc44388170fea095c4c2c143066e1c14355809f01b600cc43c8615110123ae2fc88c78c46192a346c5250a62244a229c4530d1a20bc30a88288d1b1a343f887f7101a095c14b832f0e0226045918b6d10111a3604f81430d1a20e414b8b570e021c144c086ab1646035459b884a8d1b050c04f8257066e1c1435580d5016e1a344508773150e247a346c09f0286095c19b87050d56035406d802b00321c0c4ae868d11d60a6446348eb911e02ec04f836d176a1c3c46385ed07f20fec23d8356918f050c4c28b6d11391a360a1809f04ae0cdc38286ab01b600bc01580d50e021be44c082970ee62f7446381a7030207d434648c78c16149447588c715b9114e64b8813103220843d8881d103e1fbc5ab809f02861c0438187050df2257435580d501b600b401882d502d21d1216ac0bb013e0a5c3358add03e60b5416b84530bd218941fc847b0e59325e3448c9710191a2604f814306621c04381870513021be435580d501b600ac019802f117e233c41f889117ba0a5c56e81a7030207d43444c978fe21fdc12b8297065e1c044c08b231926202264ac51f0c15324e5018806983f225c4318903183e21f2648c0b71419307e422882510060a5c059875f13b222bc0a1898509b623f25f8c5f9057d2f7614b81a903e60afc2f182d6977b230c47287d512dd2eee12a855913e92b561f385e08f4b185c3c1878f0f0a274c4af8995176e0cc4197862f022e112c24c806f0f331a3c3a44191832206ec16782cb01860c5c031803704f2079a3c9c30505d60cfc5ee8b7c8f230a3c3bd82a7128a1bba3c4c03907ca020a3c0c293052a19823bfc6330c5a11ac23f86190e4d1df622c82e48ef70a3c1604775851e0afa3b9c29713091dae3eb80048ed31fac00247638f5e00123b0c7bf00091d7e3e980048eab1f6c00247478fda00123a2c7b300091cf63e580048dff1f3400245b3804e00121e2c0250b650dae1e2836a86cf0ef41b34365877a0d921b3c34d06cd0d961a683648d8f1bfc36346ad8dfe1ab233ec6ff0cf90e363a3838c80ab1d1c02a40018e8e0002395c7470e891c863b587688d871dfc36146998efe1a6238cc77f0e311c7e3c98ad48cbf1e4c32f47118f261d8a386c7930e211a063c986808ce71e4433946d38e1a1b4a36ec70d0db91a363c4868c8d771e2438f46918f321a42344c7990d111a163aa86848d731d5439040158eea005235bc7750ee51a4e3ba875e88ab1e9422a41718f4a05c2046c7a5011917f63c085fc8bdf1df42f746918ef617ba2a6c7610a99))) (q (ReplayFast.packedGroup 6 0x10bc46c438392d60e0c44d4a99830e21224b5c96b04ae2a3c549496b814a25ac0a88383112a227c54c8898996f006c00c80d6995f32dc657889a997710ac4834cb784c602940a1896a99671b3c0f14caf84c60e0e052838292d7327c547896a993f25b41164c9d82a2326651783309927327406a49858e02274c326496b907222de0c38a888707331c11640d3802a034c1c1885b87ea21aa32ec3d90cba1cba1faca9110cd0e0e1c1860d0c760bdc45b852b11650e0e1f483f507051d4612b884887eb183c306842f0c760bec0a183f504ae2134295884887eb141419b87050d561b345de803312d623621c1c63b05f620dc12b898481a700541f483f50706215c64988350c1e183412d8505013e217c42d842b085e2194069885c87070fd431d82f711660e0c306466d8da619e45de40d3828a11c401983d109761d5c3a886b50cf21adc086810f01a617242e3808b01e203d41d380c10a8e19b2648c26313910fd61fa83e8983f16042b8886097bb098c197486190c20e525dec1e303c205fc0d282b5059e023c05b80d695ff153c25543f584c616dc307860d085610bc0a183370e0a1aac57f83f509d20e0c2a04aff91a6027c5a543f587ea235c4f488d4930b2bfc4c24b3784c6054459b4b5b92ba283259bc3f506692c760cc8a14941b027c23883f88d77188c03b43f58e121d4c38286bb0d560fd24fbc9d300ed22864058a91100d227631186f5865e1e8c03b445380ee2a721f4c60d0753201c1c1c4e10c6d0a8e5ad83328203164438f40778bee164c324401588a6005448188bb101e228c49582a3020224bc03b8b37121d0dc6269892080ef203c48188a3095a0dc449386f502fe061c428891904fe15e429585d90bc2139c30585a50b5a135c1d4838304120fa403b82288deb029414b82a90dce19d437a88dd112714dc55b46f580662c7465a4371901e240c14b8cb7014a1bbc37986f5128a19d459882a90306062c48c814f11ea2334269892106e200cc46e888f885e18521b8c50b035a035c0f0825315b9040614b86430bf20dc44878101124e32dc31186ef0de225143d48b270c9221442c7827f123215e429585d886e3188c2fc82970856132c249864b0f561bdc65942a3917621bc30782a305ea0dc442842a390de27dc3b44101925e23d446687e902020a5c65b4101852e188c4c082a2802b114c080888d1142225c3fb8c99155e20e40c3828f014a0aa437386db0dd22cc437089811126223c00a88a50c6e155c6668b37113205142388ba101aa2f540158c1e802b2c8c44e8aaf1072224c44785f905820afc64881a9034e22440198b4b02822b7402480148203114c0808a0d1171190617c8640941b0a5c557884f141e21b459386e113022c8c4e3c91f12e3134c48b4721892a125c4fa414f805e053c06d46838066145c0f145d389a6247a151c471028a271c2fc86a10e661d2c3418475096a12ec37884950f5219242c8849707ae27d2080c45302020a8c64f417183ea05c216ac575120d02361f780bb01190a8e14b8cbf0e4218ec31b82f90aae0b543e888c111c221140c3809d163e0a8c37786e116461be447e8bdd0ba6096c65688fe8ba70a5c04e82a30dce1b6c37086f904360864023804903ea2b743bd85e312e20b6216ac6370aae18ec17c8297014a330437086e90dce260437c8b310db62c8c506818717ba0b5465785d31976178c3c88775034e2ef4666c259008e086a5dec0bd01763334024842b177932ee35b86db05b20b5c07880f303ea32ec12c820d199b10ac666401586aa0052666cbbd005600541aa842f11a5174e31b860b199a13442e98c89125133364858c95121132ee2ab821b008e01246664caf99821ba43a98739014a05142388ba1096a0fe400c83bf069e32ea16ac29719821b844c086f917ba061c37386b70db602942ab825b043608640fa82d5008e012466682d90bc61e4405d80bd195d333607880f3195f2ef42158caf0c150b5614b8cc10dce1b6c0c3825b043207d410d86e90ea61ce459886e10df202940238049028a0b5406a4a0d90a628344238b3788563222506cb2310962d740a28b37107d1c8614b85f90c461c845578845030e2c7c37786a30f4e2c8c4d4864b11fa02dc2498a0d11a202745a788f90856132a58fc945013a0a8a390c6230bf20a5c5578cc10dc21ba44c086f913a62cc439c87531646192c3248b1f188217e43ba81a9135202f414b8b230c46190c57282d903ee168439084510e861a0c24c484390862bdc4264b1f8c4617e414b8cc10dc2274c32583bf13021dd40d389a9017a192458f86e70db619d437487530e722cc437c89c70b222b9416c8451199a126439f87430daa1a2c0fd8259005e011c0c381e30b72086a666c2970c861a0e25681450d0532fe14b88af19821b844c08b23116a27a44594cbd87de0fe264fccbd193e283c431883506e2183a64fccbd115e20ec1b88c9e997b1a24649caaf10b1271e2fc81a90b2e0afc4e3864882031fe450787f3155e1fc414b880313561b8437c89810ffe1eb43fd8b2317ba20240558101197611c46494cbb8dd219dc37086f9021a043c07880f5008e012c34789730e5a07d431282d682032abc3f88187052e26ac3708981164620240808c93900a10ac64941018dc2260414b8b2310121be455787f117ba1ffc3d687fb0292) (q (ReplayFast.packedGroup 6 0x257c4df88070c6e160c3f88b270fe60bdc65487f880a7005402981d9113e2a4444d41d9912a1454304878f137e18ec0ec88571a1e2c64446818719d2226c41c88991a16256a0ecc51505ee0bec446883b1489014e029821903b1216e521886688db1c4c23642198be218143c789bf0432320c42d42198c760bdc10c8636828300bc0a080da843317c410c860491df15f42c286d88e2715d42c086d991de0e52236c91511d22bda0ecc09f00a61b64287851903b218dc23682911906259c37485e50e722834389857512522364485887188523222389c9151236244c2d48a0a8e1b15f438946d980a6076431b86090f1e26fc641846d90d615d443341d98c7618dc17b82fb08da2b2c31b884d0aae050c3868337149e1c0438187050bce178c2f286f90db2257435583f901b6076410d810705b12136426857510911c3612b8a931091172638185e516b511b631b863b05ee182410cc78f12be2d5c56540538432027c2f885150c121e0c4e986230e1a33643c2895d0f1e19e40298cb719b61a3c3a48ced0be21454304878f0cf21e0c4e98cdb0c461e144ae8cd90e1a014c652814508d9086628a86090f161adc3c789bf12be344431d8c83043221c42e48636983f02dc16645c9990621942ab8d1510b20be441a825b0b920f2c68b84cc84331454304878f137e1e343a986b50c6e320c43381450432307a68bc4a110c934562ab82631906172443283cb099a127c65488350b0a15cc4304d118a2a18243c586b70c7618dc17b82fb0aae20ec2e485c50796163c6888cf3117a22c4689c4a10999344617b86090f1a1d4c52288bd028a11c425a84930ca520ee12d8263107529160a18a449a1f0be458c8187107134363c0872695b32b642e24d0b8b06226a684c149097504062e4810107ae1a1a683c29105b134160a583309a0717c4680c51519ff098c67ec60319f71e3c4af832e83bb077400481e099f300cc0ef4cf788c212d267ac01b003203621cdc39b07320ffa679c5150c1233c63c78cef92be2f7266fc0db03b7076c19b47138b062452388cb310e120cc22b4c71306ad1386339868b0e5e1d0c1ec849b09710e7e1d083fe836f094c3c586b70f1e1b4c01983d103c208dc2e3407187f20e7c1fd40538be218143c78679005e036c038806f029e014c3c2895d194a1e0c4e98cdb196e1e2c35b86d30a2a17240f085c703c6151c2c9816b09c217b414b829f07f606dc009865f0d8113860b58ca513a6188c2708cdf0e22197c009818907fe0e942b44cdf8e7e33ba22ac3ed01ea11a466f845499df188c676c64b19d7337c24c4ca5869e0d2c1fd446d81b600ac5a58cb7130232942364ce982a2339e28a82631489339609d833099c709441974cdb8c46045c66d80d499c309840a6833499bf0fb422583f899bb0fb4230849508a92bb657680c099b7188c08e864a822f045c325470d87820efc323446d81aa036c0a7802b0d0e1a2c386869b08da03021e7c4970c9504062e485c5079e040266cc6230b2e1922270c3ef0ef111b61f783f907f611b41ab4015802a20c4270882e9047208c1ca44e18c1a18dc270882899af14ac4144cd58e062682669c2f91515005600a876899a30c3c57e4ccf93da24623b4c91909ae1da221fc43f0c292f0628b8bc0802b00542764ccd8d6e1b9a659c493195f164c2fb8646993f0fb423083f8985f1d4431b4b1f82ee28fa3a8c575122d13b606989168433027c238810d096a03bc249845c81a7135c51f4015802a034c44b880310fa0864431829109da22bc3068751155f23fc547c9ed11f51d4643188fb155e211412d81870a6223443418b1f0d9513b644b880309da1a2647f8a9111f513b64318263013a050c64f43e991fa0e0e26988fa8433183410c88ff0a5623ea10cc8030d12211430685050c760bdc12d88af02860cdc38286ab0d9a2ef401988d10a6223ea069c01507d2034c1c184ed0ea2183410c8187153214ac42642198432227c295889a84330a4466086e90dce2cc433a8a8f19660a4466086e916621b9c33a8a8f0a0a029446a803303be035c10c8880951f1414052852b0a62221446c803303be035c10cc1a5016e0b3a05cc18716321b9c36d86e9199a086c10c804b009202e2545c34906860c3c5be44ed87d20e0c3a884ed1516096c4244a8b87d202941c1875109da2a6415686e70cea2a644b5c68311232354359c42f0c1d1a1620882ce89db1d44306851d09da092c12d883b107220dc425829119820d1c370831113a61a12276c60d0a3a14c428280a509da061c41d8839106e20fc42582910066330437086e90dce274c598867501ae078405b81a505a20c44342c6bb10a513b6306851d0a62141405284ed11221a0c2f7c6cb128a0ab2276c0a50522330461786e90dce26fc33a86db0d6e1a0c0f1883f119e22fc46b802b005e1acc00e8291043608642e2804b017213b431383ed0bdd02e6052829103ea07cc0fb87270e5a198434783ef01e602e434248ad915a0e523a8ca8f0c760be44594383814a32bc1c1896b15161d440528a8b1532331c58c4cb38a6e2452545c5050a5614c444f884d11b208b412b8187006632ca4b5c96b151618da65fcc9904592a2e2be891492d702942958531113e2364148803302861aa21c1c96b0706095c42481431516029411686e916622d2c31b860b0afa) (ReplayFast.packedGroup 6 0x2b6c3178cc10bd226e26a8c657081e0b322cac50b0b2a171a53ac53d14e915662ac8d50977709545dd89f51aa3186431649e38c2e164c32345978b2e16444fa49e193c618ba2e1c9e10c5d14261e885090b85353e0a289ac9a9b149c2814d4b93a6191a68acd150e9912e61e884b89a8b106c6a284149a93161431f4d479a5a26826a2c12f0195350e4f284b89a7f187c69f4d4184aa0cd269fc62113e934f605b84169a7712142034d398afa0bec31c4d3784ae0cb211fc5e10bae08fc2da4d35813a2d3a1e4c5e10bae08fc1e449cb8bda17944e54d338a4e1832698c3d10a2e171a697c14b01560cdc696ca2f054d34a6242863a9a3f10e45b64d1b8b1234661da863a9a2b25741fc4ce988be18ea4dec2ad137a2d3a672ccab0dc13386212860a85870b0c37680d699bb28bc6604cb78ae60e52649c14307f226ec06a4b6f84c62dbc1974c8b83320ac249ec93d15b931f60a280d493072c8c4c1833493f727ec2034a97952e0d7a63bc13f0661318e0a88ba098731adc38342a9884a1052113c0a1044e036c351894512ba0aa40098b42844f00240058226960b0a1c5824be183360bbc158464f928a25743274a8b8dba1aac3828c908e3b2e045454227844e0aa2277c4f109de06ac38e4a8b95162462565cb310ea6324a545c90f0a5614c4299892711ba1a94418471d8e3a0d92522c3e1071127761af8402933317ac32443df85320a6c32f428185020f7c61c4957815e2e7247bc31b18c5238e57589dd0b891d3e355874e900318b44cf82a48fa70ffc64f835313e91b963728c828ecb09fc17a83488e53068462c46ad8d5a1cb236ec09f02862d2a083c2f5020d1a465c08908826b03c409a810c8acf21742928868853f11bc4cc402f805e143c61e802f0a1e0fa4017850f053e2a7216dc0f519b90a7e00a802f05b60a7a270c47d17a10b6e2878180853f143c28a8c1d053e0b6c6948604889b17d45e743f38f361cdc1fb42db8bea17c447487db1226241c48d8d1b11010a7e30e846f0c5e1e6c39b89d1042f18140e8c5e514190606269811389ae1f7a017cd17002a187401781130f5e200c3fd87ad0ffe20043f982910c121e3c3c289bf132a08b41528a810c5a0264056818308de119c23c83f30cc2201463b8be10be61c9c40887f51012156468d880a822700bc00a861d1a3e1f4446088e110c60a4430487830f0a345437c8995089a18b2083c343069209f455e402f805e289a082cc690c95026e08a811d096902460898330805f005468f81d1005e18243c289950f061be447088c10fa2187463e810703020bd43178845074a026c048846b020a15743968ce90cd506063048785132a187431787d311c623fc549887d052e041c30487830df2187408282d8820f31f447f86090f0a26543c786790da61b743c186f91302238446087d10c3a138447c8d2d0d220bd43178845074a0504235855d0ace1cb4393887d030209340838729053d06063c78679028223843e988e30fa223dc347890502222bf4645410783e6093416d872901e6041c3308181042d1a4647f87d311c61874549887d0c5e0a5c1d2844d0282159e59a8d2311c223043e8846b13e913863048785132a2e9a226c61d0a920b5a017cc7d0ac223ec42281a105ea255c47187d30ac2211417a8a8b10fa18243c289950c3a18bc2af85590c121e3c33c86d30f0626043c288e111821f440a085f51a460a5c30e802f089a1a420e8cd1f002a22bc56588af0c1218743c289950c5a18bc0e882571489074647d88af0c121e3c4af8ce50fa223846708ce300aa1d941d286670f06274c37c88c10ace0e2c2a38549196e074404d8091020a346433041d191fe18243c7895f19c23394671878d0ea619e43c1898709c223e46968143148a036c0e884f103b1138647087d102a2036c01984e09a5b1f4c47185f10bea17cc482887d1a3623f2695c88109ae1d8237fc6ff11cd34a63c289951505044e08982d89a4f045406b4d2584661c9259ac2971669348e14b80bd0581347e3048785132a005430e8d1f0c5d34862d286529a3f11f400a4d1d8f1e257c65446ff89ae1bfa68dc5a9131d346614e82da9a2f226c26b8a12944706845114d15852218743c1878f0f0a1be44df8995045a0a94540862d012602840c183a50cc21c9c22782d89a2317cc0ec4d0f8306197a685c5470c9133b614b8b2299d30a740fa82da871b159c1c687649987330c4834c7d98fa18222cec59d0c91336e26b874699a3135c5204cc389ae1daa65bc5f10c9123de3c78679028223dc347402f852e00bc4fa825303520782652c4d3168d00be017802b1395325e23c855f0c5532260d0819914592dde1a7834b07ed2b2e1318a44802b00540298819159620c4556882d152220a257bc97916112b2e41287ef106218243c7895f137e2d5c40d8a0f1906205214fc29d053d2a4e1a48cd106851ca6015872893970afc64b82c0931f12844c78bfd0cb124a66548977161123de3c786790f06274c2f88cda9143054419a489586220b2a029c0530ed10a7e14f86608d1323dc1ca4053802a014c44b88950a2a1a2244ac8030c7618243c7895f137e2254431889f8522330a44ac2f705f622bc4e58844911b124c325483b82862dda0ecc4d311f9014e00a805303b21fda10ccca90fe1076631d81d90a2a22820ecc6090f1e)))) (q (q (ReplayFast.packedGroup 6 0x1a463488e28952f2a5c20146918bee38dc348882b0be2388a71bc6911c6b35143064b9995962e626a2c5270a3a20a2348c5f10d2238c25e2cbc505491b3e21189388d2327e434846a5932a356a348c5f71c5238d436788fd1226223c34886a511ad1b3e1c184d30d9e38a45c5cb81120d1b3e05285e7054e02943678e290bf217943748b310e722e2c6a2845f197202940e580cd123223545a588811b9f04cc6e746cf8d9e17dc5fc4e358bee38a471a891d13da244a71ac60d13d2147c48a4e33838228fa718c5f7138d38be0a18b8c9c5b14ac6654e27929e1c145ee46cf9c4e17dc71486cf1212332c489852b1a5a2472367ce270d9e10ac5ec4e2b8bee174a367cc95140634b448a41e38bce1b3c0f14d2d8bce02746968c909c5317dc2f889c699bb33744504e279c4e05442f3809d0d520a9c0ea896c9c4f179c64e82a49c4b1a640604be989b6108c5f48a869c47247c710cd571225387e4bc860891d323a419a4e1d814a351a684c3d71a11270e4e185c49c37049c20f4e19807a27ea70bc507139b164c4e68e1691c7097c4714e178a0e2bc24b7c16b12dd385630e8e148abf157c23f86329c2b15843164307860e0b826f0cde10559384e57d878101320a9a708c45f1885383e2c9850b04b6238e2b088e298730f441514a3185e628c2474cc390b8d1f3e3e7897f11d138363c786049c17061c1564e0985e20aca5cec1a11739381e125832e9c0b06b415e4e0388ee2f425f8c29717e138061768638983f307c06a4dff85ee2b5a6fec305068537ee2f9894c9bf30a3c5f842098e3e093c12e868682fb05f41044b69852e2da45f84b0f961e35c26facdf51bef248c578891e9beb35c42c9892c945f23ec0528806858b28bc4b042bd858a179c15e4df3986a22ba4e0c61713822f726f8c0b7166537be4c089d314ce2efe5df864a9bdb21ac13188149bd7209c131890a996f161465b4de990d601dc4344de7922a145c46a4d199a3218e26f2c5e30c59378e4a2899515b60a9a6f0c0a70f0126f604e89bc9bbf10e449c4d45814a0fe204ac0951979010e0218082958b0dac20d49cb884a351456289ca8c5725744ca862a9bbb1a2c34d80c095f7062c0c186608387140c26d8a6f15f6070a6edc5770ad61a226cec6ed0581324e59b892697772b8c591497592ea0782533c5f90ef5272e64a836a8d0b121431b458d813e324a0c8c0030321161e2938684811b0254046428d8b0e0e442c6428b8516016c146493f84ce2eea3e9cd9d0fa5165e1e0859691df0d3c4e5484d8bf624fa0dbc517036d115631384548e430efc39040538396014a2cacdbd14cd0ef6129859482430c8c09042db8c4e0b6a0b8c29d02e1023614d808c803f007c1de4843908615cc47747138ae21c4a386c70d109923ce479839486d7009c1b54dd9888229120bcc1790389324e23e8c928d9f1b3c1524dd78ae618e25d1cba30ee93756178863a8827039c20480e900f20d6c02043878826103c1c34307860e0b940ba82069ba72cec51f437f86fe107a6e8c1bb147d0dfe1bf84189b9f18a400a830505da0d0a6e6cb3b0ea9297e02d803f14bd032660680c900c506560ca87de85970c141654317837a0c5c1654baf85f22eba6e5c4d310cd37266de80048d0b1a143084dc787a6054c25d4dc5859e04b41654dc38262107a6e0c6570ca6092425583910726153c247863694db29b4167479787a21e5a6dfc4fb0ca51036206865297df25744ca8bee935f26544d749fb93f610226dec023004a0b3a3cbc14508ee1e5a6ddc553095529b60128a6c9b7317dc2cf86489a2b052c2388d149b6f294c3b54db5856236ce0c98a2c9b630bc41704daf8562064c3b04dad87620d826d5c8b504be212a6cbcd97055536a6010802503dd369e18283409b4b17e41e786869a2b345425a4da38a9e16d26d0c25f0fe1367e01e81f09b3b0d3c1a583fc8143028401680da83f31c9c0fc866693d710844f54d9b83820b3a6ccc04101d5365e374894f0e721e6c647407b83d201ec0f64d95815602744014d4d8c2e2e92342c1bf0d0a35326c9ca91161b117c5d641058be2041458449c591e6271208fc11f16192be64798af88c572e243154d91963618226c7c1a503cd36361e884b085a3030c1684d8b818e109c20d4d8988ee02745e34d6188d63582232c465092a12c26c3caf112922baa6c2cadb05492bee2d88afa9b070da42188b54975311c45d4469f8e061c144a289d10d3e0a9a6c0c369180935fe36186669afb08cc11884f09af7025c1534d798b5228226bbc423082935d62b6863887d70c441a1834102420faa6b9c5a90ca604c432a4d718be6143c30147978f2e18ca64ccc99054d35be30c855d0c5929fe4ca895d08de29fc5c547a3976e1e8c4d04d5b854e356c317475d80ee059e3ae81669adb054423784b49ad7115c5c34d698b522a3428184db048a070a4ffc64b13fe12d26a2c4251a8927f60f089fd0589359e382832e87330e644fa41cd851e257c4df86f7039a0cba6b2c4d309ae07226b1c5270c21358630d862e9abf157c31941cd857e07341524d5d895e2eda5b7cb6f0b26098c5024b7f84b62dfa6adc08f1471356615682a501421e02562c4391589048609082cc9aaf14cc3064b7f96fe18ca6aac5610c65354e23789b9814a26e43d0879b137e1cdc5c249b9814a) (q (ReplayFast.packedGroup 6 0xd7652c8d45027a02942fa85f303b60d74484887f121e0c4453786570b5e129c1ca85810c6e117c5ea435d9a8a04f426980a50be6179449089c5141a24744ae851517d9007e1bb85f50be6182444088d5003e0d7225cccb70c7912a66528d4486ef146446a413d9a8a04f468888fa86bb2c0448a41e389b61d520dbc35d0729007e3c686b90f1e19e40db801f06ed04f652c813d1a8a241c2fa85f303c612a448981db122a16a4537888089531454304878f0cf202745a788d483c717cc48981db0846070c5438c7f016e0514599413d9a8a17cc5f1813d0be6134c5c688d6829f160431b413d819a0a8446f401f829e2d2c09e801e83870da42d485210385076e6a285f3155635142f98bf91a8a17d425c8a590bce149405281e3178e1a7c59c845f0a32076c0998871193a300c60088790b52263a0edc5e703b61aa21b8c42915e5078e25c8d450a4a12a42f98a5912b612840f189150ca616a448941e38be602940f18371138b17942f38d9283c7029464e892711b200cc5ea81e308be1c3431b495b9a8a149425480a50be6256c25c842914b2128429280a50bca179c4e283e1161a131a4e2cd450a4a12a448a495b86e217942f38d93179914966a284b914b234b44ad89c50a4a27ac47d84a1084210546bc836a93d717cc0ec84a108421054269836a8a4b23fc46c84210a4927162f985e30bce27141f084a10852131c267845f026618bc3d0879b12be26fc4e88d51066d271647f89c51239256e6968d450be612e452c895b124235e4493495b8be60334150895a938b10d46c0495b8942194c05888fd0b5223fa058c0b113d5254e2148d808f3315d44ad46cf8bc6179c24489530c7627142c186bd093e2e4c42780ef05ba26ac5348d1689731b3c2f98bdb0d9e31cc25c87991c3a20923ccc6cf0972179c631879911f5318e2f985e703b21e660a880a518c62ce434f81da8d9f12e40ef88b9121a387448044b983be2aa436788b30d9e35143cc84b9120d25e626d8c4d000912e60a88cc70be6244c0a889191b9e117c2118a870972101a367cd450be61e645f185f3179217cc0a886cf09a625e446b4dcf8bc6179c31787a10f36257c4df89d11142354615281d70c111b3e2f9835b09a6248421186cf0812117c0478bc69a8b077c48b81df09a6247c2fd88871b7a25fa5e9c40908be023c5e9479983be1e64554c82f105217cc5544b1b96362b8266ec1df122d1e6666e87991a8a17cc46b88b512120544570878f0cf238fa6a2c1df121a2e3446d4cdd89a6241c3cc84d3171622cc0a88cc791aa25e64bc8ae0993b146428a88d89717077c4b84799819a0a843cc88df10511e663cc85f3171622d44848c6192262e660a884230bce0d6c367840908be023c5cc4b8b8f3217d452c8423019a0a841b48a87016e237c5c588b3120e05445994b8b8a0a31fc4408a8d0b520b1c2814b33813a2cca46fc42311170d6c71e479983be245c38dc6cf0d4b123424284d511e5149657086a50f0912a605285e718c11186723882a86cf2ff432b8655095216b403141df8d22183c23081df06ce33745c088b1121217ec2fe887e86cf077c4f48b8a83bf0d9c0ef84610c1e27e438d87990bfa39342928e4a8f3322ec29288ae8e371a4449789050a4b02942378bd486cf14941b381df0c1e27e42fe81d11c9517f61888d508a4b11844fc81d1115d0d9e34881df08c2183c45e89230bf6222c4fc842f11be14940e583668a4b1a4448280a5019a179c419803317aa2e8422f8dce86cf1a444198d571235077e2f285e713d227e40ef88fb014a2eb4237891883bf18a4306852513f2149c4f48c9d0a3e13a423085050bfe1e6437486b91a8a1a4448a837706ce1c6c2fe82b903be22ca1f5c3eb14dd118630784611976183c23084251aae27b421585e711f237ac6634cdd8856244264ec60d13d2149446a446188c227e46ab8c9d0f33179c66088fa88c3118435988d51c9220a2230c1510c1a179c4f6853113f2118441688ff11b200cc5d044618bce1e6469684608f33207c468826319b9118641087b108c2209225cc6a5016e1a8c04780d488c3054405286910bca179c63182a7175a00c4374894f08c22cc43a987051c4612e4450811d093609543cc4e518d4a1c0c5ee4e4f8d22246a54cc5fb11ad07462f38cc10dd21ce40e842bb921217ec43f41e3830e095c0f141df8bca179c46a803311f6029466086e90dce2eb448c8881166219d422f80d70c760aec17c8a9903bd393649085fb1111392e43e85fb11f938762f38e1c998f331c6604e49806638be2f38e2e9c8f17ec40b4e459226390e2fd8880971b051401985e7171939062ef83cb1a851a962f185e7128a1a9271fc8d7013a2d2a71ec0b108112a5e2428a969a8705446a183309c7722142fd891c9533302c54c881289cb10142728636974b178c5d24a598d222e5a3e7c7cf14b132de3e78cb6823f1f3c08f40c98f9e0322083c7cf020d2c163e78b04931f1f3c4c74a938f9e2a4a669c7cf19a52df63e78b7c83231f3c0c843958f9e0e523c9c7cf0f2530363e78c0c80ff1f3c03f4bfd8f9e2ff2566c7cf15992af63e78abc97bf1f3c5ef4c6d8f9e31b22cac7cf0b292bf63e78afc92b71f3c4ad49a78f9e269a184c7cf0611018e3e780629c731a4460b4e3784aa0cba714c8750bf622d2711c0a516a5) (ReplayFast.packedGroup 6 0x118649785f7124102e62bb856b11e501f605c807d110e17ec4e340b980fa007c05c8525089e10cc5008e44889f1fd42fd880883bf039c07680c5006e018a05cc07d03be02e4219844f0a4a38a4230836b096e39342728e3b13e63912272c43309ca170c2198e508b87392c2e1843e896f10cc30584b71c7614ac72244b78866182c348836b08c216dc2a084b709cb301415d44b784c610cc30585e707a2389c153808f096e34bc72544b788661394154845f0926052c19b89e5096d1a4654c88788a4b01f4292454985e618e2292c0b91652078a227c07d032a223c722443f8bc632120cac4d303c502e600f87f50bf62a7203ec01f00fa203405c80c71ba20b3a05cc07d117202e40ca892b003e20342f185e7122e10fc6248900887f109c6c5881106d506564178195122d0ef626e88f2832b007c40683bd120206540c3884f0b0618dc22f80ab17a906560ca8925080b02ac4e243bd9b161c6c1b541958bce389c15240b992e201f603e80b90866149205ccd5706e901f60ef807d169202e41ba842b087e0dac60240b98856280c1ba842b094206546df861280fb077c00f82a1089e01f405c87f880fb0a8403e83750173065405c836a832b10cc5aa40b99322031c2198dbd059a10145fe407d832a1af400f85e50bc6179c3f78805101e01f4405852b0c161094401846f0c5e1e843cd89bf0e6e0a944d583f702fe316c3f8407d803e20243d687fb0ffe178c03e8425085e200c3fe846f07a202e4317813f02a61e843ce89bf0d6e15241de407d803e20243d687fb0ffe178c2f3869106d61ff41e88e27054e023c03e880308de152431780b90f3a04fc0a986b7077b0ef4343407d85521024253807c8d23007c2f188110d22200a408c5e30bce24e41ad8bd28d7b007c5a8880716a2007c3f788050d7a109440186cf101636544e246cf8bce098c69746bd803e179c305852b1016389c15389ab011e1fc42c18d950d0a01f4204469188de18bc2e1ccef0f41113e306851d06ea10cc22745498bce0a9c15280110132343a0efc1df0a9215c652885f70bf2220a2a4cc170bf22f9a293c8110bf21fd2292c0c70836140e30885270a7a0daa27fc5471a4912a60a58cbe83bf077c48b8e2b1259113e59284ff16a910461b58b54880b00e453543f387e6310a1eec01f1829077e0ef83dd122617dc48d43dd83be08441bac01f100d084621980c70c22106c27f8b2483bf007c26980b1032b10cc063888f158902c640885f7101100be2fb8a9c803f08446a285f3122608446a285f3005e1a440ef81a30942007c06682a10bca179c058892106ea23f40528cc116721ba44a785050e721e6c5a18de506a2155c0ca84e686eb108420a888b06d502c61088d450be617d4441802f0d22077c0d184a1019a0a840588653159223f419080a517aa271422f84ab0ae218da1b8c6bd11e50b4e2fa8be6842338e45c58211005e179c250837106ea16a4269835d05a50dd6504802e85a703345178b38842300bc210897883d7023c20241d186ba18220d1cb47125900be00f8a5903a217cc2fa802f0346220c1888b3b0fbd068e0e8802f0bea068a017c1d10be62f6c0e885f3005e07ac47e8e1d116907ae0f58e1d182507ae017838283a300bc0ef890d03a22402017c21103d617cc484802f0bea220c52c83110bce02740a282a70dd22cc460f421183be296401781eb003e247c2fd88870622374a0f5cb8b0bea00bc0d1ca5917ce007c0df8894805f35142f98bf91a8a17cc01781138226244a03ec4d5036d00be6a285f517ce29640d185a9003e148c2db807d037e2fa428184d3120e0544017808f0bc6179c47388c513f61044169889b06621c0438186f9128a265416c82d7054a18b4317844f042215241d2838c83470f746a2407d80fa31cc6a2407d9a8a17cc254807d1242242463088d703462a4448941a382a2179c22f809d1c5e2ce41538375156501f600f8a590bea148c2d48c0900fa21fc3298d7309262c14720407d803e296429185a918120a840df84db09a624641b382870bbe176403e857d034607aa254cd450be60f74484891d02a212a460c8e1e8953179c5cc8937013a2ce21eec3dd17b111a6246839487bb05442698be91c3e0d760ed891485a70c6c16941db8a2623520e1c385027b0d641ca40b98bc6170c5ac402f8bce326200fc01f03be2aa200fc1db017200bc00f831119ba17d4440401f803e2b2405cce4f005f070c2fa81db003e12a405c80cd005e30d409e402f838617d40ed801f095203341ae83f107ba0c4418583130f7e269c01743dd803e2b24254435d8bea033409ecac9062204f443e41c383b6007c25481df0fce070c05285e50bc6179c564831106160c4c55e88871a2e269c2fd822d123e1b8425086f90ca60b642d780ef161a128468983dd08ba23ca0e1c1df019a240409ec421094210645648311062a032a05cc01f03b602e409e81c30bea2b241888880838702e466e413d83b6007c72780b9817204f42fa85f315920c44610414f8916053a09ecca50173077c348892d12561b3c48080a503be1f9446588f1138a2f54492845f08d218dc31d85570b060bb44278d1704b602e200fc5e50bce04f4052801f08fa2eb200fc35d120e35142f9813d06ba244c52c80a503b6007c1ae8a591a8a076c0e18c7f1a8a04f405285e71671))) (q (q (ReplayFast.packedGroup 6 0x21fc3ea890d0c0a1e0c3c786d3118623940ee459f8ec2206c219843107a722e406e88af08e221d4454851914760f4c0a488b31156229c3e180dd10ea22e430287831302261c4e988a90a321e343a9859f13a626043258ac515c619342588d8d0c3e188415f83cd0e490f4e45788a90a3228ec302878d0ea61e0c4e98987130211c425a84bb07a62b3c4594a3b81520d5451d4acf8f86229c455859f979206b4591884d032a0f7c2cf8da48ec31d842198ace9603188c68a8d17011e3822567c14b15ee20ba3b0c4330ec127ae05589608ec31d844d38901125611c40a5899d933a310a3b0c9ab13d61d8421880cd159e1c0438286cd122e2c04269829a96031f9446588f1023a174a567c14b066a095c651884e857b006c00e82bc93d726ac48089eb10d91d8606e888710fa052c5d48855086221e44408b5f106e0bec6458760869b0d3441b41e383c6244a34dcacf10910a6e601891f0a22236a0eec8d30a322f6c08ec987130206b45918ac51c0a213414c829b023a167c05f86970d36077432f4af583321d7a579c197147d2b3e0cb87548e4b06a43924ac59302274c5dd42619612143c130434d85f62d82130c78f0da61e0c4e98987130206b45918e05109a13cc14d8ae300360f042cf834d092e02fc34b869b07be0776345826103b925060cc874481d303a401e80af056a067c4fd40e9815e03a415a802312812ace5008866889f031c532844e947328e45e84aa994ca16ca54cc47d12b629b63d08c4294d714ac4834a69890a12344884a59815e27ea528c2f3106927966778776938b098c44e44db89b6135c48949a38f1e180a4c7c26102a6293a4adc95f137e256c45bc8b7052a35ea292c4771bc505ee292891681bb0374063841b018e16cc0bd82ce92e726746a6492d85e20ac2491c18719920ab22f3c5e71175244626a8394917b125467b47d397561d5a3acc50512f51c862c987588e37252c31746cf94ba275a34fc0af159e22ca322c69f065d16662f489e4866719246dc85990e41065632284f081bb03740b4c0c714d9037621980dd125a065406e89231066143c45e898b122103760b48a6b02d2271406e88af015e0ad458e88b281bb06540b488b51036143c45889c50c021e144ca80dd1176185c64240dd818e10c406e82cf059a0dac122898e82d3330c1998a69066605a4367432793461ea20b4c33302d220c423781950862300c5e1860082d311c419989c502961ec440e8821032a20ac063843114b2037416782cd1806207c17d8819048a18044098623038a0c9c3c1878f0f1a05a402089d30d6a1d4c0478972866710cc1998a51032a271419987d316121e0c3c789d312be109c481871b17a112be25783308fa72944213843114b2300c17d8b6304ae2112199c333138a06544d388f10fca247c49584310c2e11bc06388db059e0b341228c43038a1e543cd879f02e6274c39b87531b722edc3248dc7056a125c2cc808f0fa5296606382cf059a09140e2817305610cce4e2819514b211c40a5891f0fca232c4788431018e236c06e82cf059a345c1228623064e071402081691546023c427825706661c04381870913a61abc3a989739b72371c4b94a598862300c4c540dd85e20acc15880dd059e05cc6e449c5938a2964535c433117129664e28a5908662432202c47d080929664e28a59086621b2534c433105d29664e289eb08662946213890093d7052c23880ab198a09064a2895d170905e6120817893cb297432549c5938a21644588427175222ba4e2c9ab10ca244447288c30faa209c584878f12be26fc44588b712b7338c4ad49ab8fbe18124d3c14b15ed263e6e1832692f306fc01e85291c0e07ba4adc33111bf04dc0a38666916f2bec408488b852a025c4b348119bc20a923efc9771a091c6e6ae83308d9f109c41246bd8b6e1c32348cd1d0c0904fe09f84b48bcf185c643437586ea0ad22b1c0c71c660b3a020c059024601040724525833228fa21fc257116d10160558617189217b456f40898c2e11bc31787a1137e1e544e982a5055a022414980ad0cbe1a1c24b8bb686eb064c51f42d38bc60a7a03eca53147d007e169807d0be60dd44848b47003e20242fa8bff11050dd603e82d30be617d4441801f1012031c5a3837500fa17cc169801f101217d44418405018e29943ef440580fa17cc169891300fa17cc16988b50a4a23f42b1891d105617942f38405124211bc21f86e30f421e6c42589bf0e6e274415283f70c1205fc1a8850518b1158e169807d0be6158c47e85251225158e169807d0be61b3c415452580fa17cc169801f1012109c1eecc4d12fd0dd618882cc85a70b4c1ee80c717ae0dd2227c5b31b150dd6612837505a70b4c03e437587ba0dd42fe844e86eb134c292807d0bce0dd4213843106ee2ce405588fa8a4b14941ee807d0bea134c4408af5089d1496609852509a60f7403e85f5110201f42f38aef06ee02ac59c452589a60f7403e85f51102241c063807d0bce360c1bb814b0c122ce43c6808f0ea623ec20c8493080e117c25a444f80fa17c460b421b8ac6012c10d407d803e113c406807d0a4a247c2fb85fb125a221c2fec3111689149622789708a03031c20d8501059d13960ad815500c5113e03e860f0866007c272844f0a4a170e2fe860e8a4b2d4405844e596a20f7225bc3cb06f1) (ReplayFast.packedGroup 6 0xd36044818b07a508261c1834d01ba1074104890f0952167e41385879aae241a254c9c1120e164c5f1441d8ffe1fec3d68805101e185c2378c430f2a1e844c089d312be26fc324864b00ee2f742c7849710121fbc2c387f512c205244b14383869a0374254880311f205441c188ff083a345c31183310e021c244e987530c92163c47d852b0aea175c1e584bb08be2a4220ec8f902a2027420e82f3108a10fc4be8824883b27c447d4383895203741a688f9100602740a88383104a341438189450e02274c699859f054d0e0e47087d1070623f420e84ef8a1613ba2cfc5eb00ee23f2254c34d01ba12a4402859f0fee242c43d82f30286226443b880519061ba459880a51696224c469487b900a1fdc48588470286029421f887792fa209a43ac94f0e0a24c22cfc4a910ea167c483487581ba12a440287f782860cc4380870313a6251466085eb00ee2f6a254c4a904c30374104c151014a0cc46a387010e061c142f585ed051e0a4c14a89d3128a2574355864b16862c64130820916a6125c0098aec8d3f125c2cb44af84821d32254c4af01ba1a7c17987f71b2a12a23dec9c5148d1a7e25780dd0f5a1fec3ff8a49101636540a584711a0a1c0438189d30d5e25144ae810f055a0a9c00685eb0bda0a4c14a8ae30c920ff433584950b220e8c39644af869a037425787f08a0727c440344af9b2a052c23889230fde25f455c880b0d261ff21a6c34d121a240423880dd069a20344868901014a090466a4399852a0e621a6c0dd069a201421ec60508131e3c4af8b56869b0374302878f12be2ea44d0880284c30d3c1a588c116861fea104c01b0fa2388c3d641cf98ee0824197414980221dec042814881bb03745cb41b7830a197c343815304ba2a120a4c32f06621dd4037823112dd037606e8cc2820b1aec3d589bf01d302ac15340b5816a039a06ec149095e03a434f84af01d2216406e8875020a06dc4fc88b8836f109c14788bb0c2e18143c78785137e26540db4105895e052421382a901ba03a443a88b9051e073c07484af084e102413080e9095e109c2038485091a22b426a89fa81d312bc0a48105084e03a2082c4af132210f41a6886f020a21b221ec43d095e05243de80e8887b295c2578149069a10f4154c50315720aa420d8a01025e2a5c1e3434d8f7a0d3425780cd1356232c3f2814b17463414380898114ce1c243a98703128a258c4b0816b0022023c04b865f080e1a5c22f813f017d1ef621384ae8bcf06340c2865e895f179c45784af029221dc48084330f7921de4818105820a2c222f3cb51095e179c20989a71255208e1478c488d4b092c2ef45e78bce22e2257c4af08661a940a484af0f7b280447d46a58f7a1a940a484af140222ca3dec433095d1a961a68149095e10cc6b1814b14762ae4559836b18ce229a09fc497027d0e6604c839880e7054c19a8073097512be2578a708d27097c61c44af934e13b21adc3c1077e19321a6c0dd1a550b9654a885483bb0bc46d741678f02061415241498292059c48341958d3202fa0b3c2e50292209c06e887f03ba0d345018909032a059a1a6c9f312150b960a489070292033447288c30faa037443f8827116224345f1811d8a1e35c43c1878f0da604720e6c1cd1ae109861ad88b28293052453841cf811e259a0e6c98d187506de6ad88ba82530b7c09482e482931a4c0e6814903ba06dc130882f1062073c40a4261836e05240e681dd01ba0984209892a84c303341a68261196a104e0a58972869b222442a81cf815e28e20dbc149039a07740db882f102a02bc2038485091a208c0e784d91055073e0a5882909d202bc204835b180625ea0dbc14903ba07340db886d122e02bc3528406836f03740a481cd03ba03340e78261036e1f7c301837710ce244c0578a8706d2101c0628415090a0f1a0dbc1cf019a09843ef8ae1148602bc2038409090a0d6c0db84d911ad073e42a8881015e10240a5835b10f22d7c1a641058c2e1e3c4af8bd1095e04120e6c1cd135620ba0e6c41301ba1ef40a58ba3039a0cc43c78703128a258c48b81cf0c05104e0ee814901ba1ef4147814b06621c043818981128a299c15380b7011e104a3dec8870f7a21dc43d895b0f1e35c461148ab8b26273a453c471029627fc2f48b009087165c69f864890370fbc05f47c3813232f23aec8d7111e244a379cb5910b905263498148825304a407e44ef8b26098c24b833511d21c041e883d7130e13ba349c1dd0c1d13ce5018880883b098c2c98985066906560ca875d0bd62c8a0cac6f10f521bcc34981ad0a16065403b41678b26059c32643f78ada210a1e9c61708de18bc3d0895f19c626fc3338e1301110e661f78bac829307745628149103506a61b18d3c829322bc45c80dd0c0a1e343a9878512ba1e0c4e98987130221d43e188a71156052424981a9116a10741e941a9835a143c70280b7143a13ca0a4c4710c962b8c25a84b10bd2187c31082bf029204e41fb81a907312b3e0d68bf0933308c41198999057d160e2c181ff0e892b164d58ac5122d07fe0cb81fe958b26ac0694a3b81560b1616283309153097419a47618c462efc4d4441d93a626041b4841d016e0b046338ae280db01b425d41dd884e0772234c48508d1077621981dc8e4b2a8c002459f93e2242a0eec59f104e10c406688b101ba)) (q (ReplayFast.packedGroup 6 0x27c06a413b8f061e3c4c0895f137e299c19889610e6e258a074c5930a0e180c3c1878f13a626fc32485eb01d1012e1938927101e0e6c49580150096222465a85930a0e180c3c189d30c9219342f58493085a04ea025c04b064e203c22980148c3f19343108498864f0e6c193892511da1f842e0c6050c2e1e0c4e986490f1e257c00a84ad065e08cc3d245b984d6018a1ecc077138d0d2e1a586028783213c0c88a3e86972f9c49d43278c2e0e6c32189b70f2a1e843cd89d312be274403b8649065e16f430189711bed0b265a287ac83170b245ef404b8096249c418839b1a0224aa025c04b03162324476882d0fc22a620c5c39b03161ec440e8821105e29e430b8aeb1886325c233834b065e0cc449f85c1064e045a1a5c7010e0a274c4e886490b72180a0c5c617073600542568bdd13821c043818705078216444e9899513a22edc6218c9717ca119c46587e50e3e062c39f81170931062e1318617066e1c0c4ca85591886325c0c58467015a02643938afb0ead012e0258cb5009630740258731155506ae67d8be480970e6c1a583d910621fa446688f51256249c28582631ae2164c3c1878f0f16261c4af86b70b8e17141ce84a90c3e1884278871f0356012c19b43d98736185c1ec882d11da23244928d710f06274c5878d0b1ae21e144ca878f12be185c5878c43074a119c654838c87b3185c1cd872f095220ba1a5c861073600541ec88310fd2233447a892b124e203c437850b04c635c42c987830f1e1e2c4e9895f0d6e1aec2e385c511460f2c1ce834b10a234dc09b81470266338c69f8caf092610b426743d990c20e6c30b866b105a24941ec8d708cd7164c1cd866b105e205428388e30c06204c3c1834b13a61aec40c466b8b26185c1cd850b11c619ac30189f70f0519ae436866b109d218648c89150c2e1a1c41448458a66332a421c89d1a2d1c860a1809f165906a62a884de8277260439081a90581012e09d804a8ff70a3c66047f796562d5a3e1c2630f851fd617886390c7634642b6848307291f4641a85490b0a15cc31d848310c11f0e6b387bd8d561b345de47a382861c4436e479f85ae1e060b781b48eaf25144ca82a50ab234323a5c03303c10f4e009878083170cdc544870303160f4a39bc11502911cc613186170dbe0cba397c6170deb324436fc997136d041614881048d3f185c343c2630de919ae4e2834b1a2d179e0dd81e88ba72be4479859d891618da2cbc03d0a760f846ec8dad06c20e4411f4503806e03b2277c01509de2d242e944ef802a2d2448b44a980ee31a462e4453818e2aa42294495828e22a2229c42d16a910760c9875487d318041ecc785132a26da1ebc4670c5d0e6e5c080148707067c4a04197832e0dce0cd8db2832f065c409404b829a1a1a00accc30c860cac1f8804b00290d2e17789da8333006c6ee4197832e1d12025c64306560fc40258198866b2f846da4015802a1da2044c0a30111066600a80dd0826203a039c58f154101b6297891680a71abc351404b8c2e0a7a00ac0dd00a601cc036819902ca005454a8d3312fa211c484890b04be227468b82f11b6d0056413809f02860cd412b832d0e0a1aac5a588d315ae0bc444c86230286209c12b832d0e061abc38089d30faa230c31480150c92117c1048135021e183407a8047009614dc2cb890a866b211c17d8ad6833301b44868053027f1024584406d80a6054404f84711a0a01b4384875302a204fc0cc406d8e0a1c24355875300da036a151c26707ae0a8a09fc497027e27fc3a6833392ba2e220ccc4bb117a1c04381870513a625743558cf506b6036c1ff8b8907360d2c0cc426180fa20ba104c337133604320ccc3730412066210cc4d5122d06661ec87310e5e1c7c339861f0b3901ce0398a5680a7037403987f30332202c130805312fa1fba029c80508e220143d687fb0c52140c178821902ca345c02987010e12052c311863513a61d4c4ff86490976224c2c783cb0ffa175c6e383cd0a3e0ccc404426181ba203406e89a71009086617d821883330374402847100e6098406e88050fe61eb43fd87ff0332023c1c187ef0296229c24a849715721ff45ac874b0eae1d344e9895f12ba0cd46a083ff04ce0d4c421438380e6098406e880701ba01cc3f9838305620bc43de8d168707037440287ad0ffe06843f8814b114e1a4c27787fd197220220ccc0dd100e01cc13080dd100a1fcc0cc82fb0fe2052c349888f0ff9066615b81990ec5098606e87f3101a18143c7895f070633a440686050f0a25743c7895f0f06274c3f9838304c20fe42f4845284c3023c403880d0c0a1e3c4af8bdd0fe61fbc0cf826087070bec6d0832e84c30adc3f9407380e629c2104c6490d3e192a039c0dd070601cc40188f91206185c47088c10fa226843d187010e0612544e98945132a19245758c430a8e0e9439687271ab208241c68185031a19ac3c080931a8d082630b807707d101ce1c1820900e60984487834d828609a623e899c84c30e0c104826100e5022601580da80e70374402880f08de310c3cf87530f361cdc3d0895f0f2a274c30b87ad0ff61ffc5db8649092e0d340e5832f0f8601cc11980890d0e19cc36f85e704d10d362378c430f2a274c5db84970f3e1d4c3d0895f0f5a1fec3ff87ef19c601cc1a643d3928a378c15384671a19) (ReplayFast.packedGroup 6 0xe6c00f8ded066d05be648882e817f159c6654019803217c421e8012805f3674310401980260064017882f019a0fc40598374809710a41b54019805e0064009839b0bca17dc5c08143009632e4699881f104e0f444ef8a0c8097050c4158909152a2ae4238884b0d26235a017c01304c600bc2f886050f1e257c4e4402f805e190c05f80150bf2012a05fc02f017e17e45c08886817f00bc1cd818e805f02fc2f8802f1c6102fe68080be81d30ffc1d1810e817f02fc0178970817f00bc131891f108600bc48f80150032004c074831905e2142c2c987e7017e18fc245848311e603f4607800481d30064178802f1b6203bc00c801304c6247c2c9850b028602fc04f863f08be082205fc2630aae17143bb895f192100be0098263073617942fb80bf170232e401788d311422d6c38140bf9702242459b875c80972f9c2b840198b6e012c2f885f7138e006471a80190b6e012c2fb8e21105500662db804b0bc60064009402f8026145c01987c280331bd438e860c802700bc00985f10bf2190c00c8571110e10cc2794019805e004c2f885f7017e006203ec07d110d02fe5a8802f805e004a03ecb510033158c48f401380fa1a7400c832f066238dc68b813701d2004c03e82970c4605bc3c186030a0e16f432487ab0dee1bf44d482d9020a022c3628669017d05be4c086f913a60af41ad88df0d861aec082c2970c461e7c5f840e99a0601f2009c07d0032004c2db804b036621cc3c1878f0c46274c4af8649065e098c12f85bd102e20dc07482e480fb0064009839b110e345c3f288cb11e20a5c311819d00fa1c0438189810df2274c3578bf113520b5c16c8cd90d7619240b7808b0a9603d40da86c10d861b5432f871f11be07ec024847b0152043a03ec19d073616dc0258933065e0cc4082886d05f601f20cec39b0026063e0c788868033006438289d10c0a06720d9c0130b6e0d2a0cec0190e062514009839b110e27ac1cd8013110e16dc025886d05e201f40c7cb6f138d006600985b7003202ac1978331020a063c3d587a9137e27444b0834a831f02ac07485bd0c9217ac32240e98156004c0748af10f1e26fc4b08c22820b04dc12a82670156004c00a84ad0736221c3f288f112c21a3c370874913a604144e34019802616dc025839b065e0cc4125826304be04dc397807d033a1ea44e88603031e0cd400c419d8b6e012c12f872f04aa099c00a819d03660cd400c835b095a2bc43c18981057a1a3c3a4810510b506ce0ee8854833b16dc025825f04c6092c0c7c8151026160c41441058b26187c03b407d905e01f44364013831e16dc00981050e021c144e989d10c0a345c35d84ee820b063c0d985b700260cac197824b04be041415185050a0e144c1bc82c9033a07c4269803d18310a8e57887830f1e274c4df82a301560a9c11685eb00ee30f2151caf10f06274c12f85b700960a8c54a88570c46372c6f442a390721aec62041058b6e012c009832f04be06cc1cd8d17109e2a544368105138d06ce2db801303660a8c197870513a23112151c5b70096098c15188190dc2251431189d30f0a19242de8602854716dc131825f1032204c1518c471bd90a8e0cb8a1e83670e6c41785b70026345c311868709de063e0c7839b101a16dc0258af119e206ca0dbc18d036d054e0a982a28eaf007c6f74737803e10f22ccc5e50b31160e17985828e6317e45b442a9884a0aa235fc01f1115010609680408c8b007c4b345bf803e1e420ffc2ef03fd0ff62118aee87a7007c5d443c1803e1dea150c01f0ee90a6e00f8be4852b072c14d41918aea376a00cc50710b5004e009804b07360cac00c818f0782141c14a80ab0542191428985070a0a092c6d482c9032200121bcc505126e2ecc1ae42c9849636ac5d9883e8543097c3224295839618143c7895f065e097c3ab885a831f0e6c54f880c80330e6c00c851515590066193882e8027012c14a8019073600541f8832b0782180c3c1878f0f0a1e344e9895f137e257435c835b065e0cc4125825f02661cc415080ab14c20ab4153817f0bd601dc32485bf0e6e0bcc568801305921f7418c81bf00c600dc0f34013937e02ac15382930bda0ab44af8331026e0cbc12a826704be072c02a88df0d7e063c004837900260ff21bcc8c512260f4c4bc837911a91cde61f8daa8e63072c39787570fa11cbe1788a5087831cc403e886d01561cbc1e0473185e20bcc436884f01561cbe49883d98e021c0c4e98945054e17ac1ec401980961cbc1cd87310e6e180c3c1878f0f0a274c4af89bf0da625741ad832f066200641318255103a204c46f87571bda02ac1e982a7105217b41feca1b08be0ff23abc19712591cde321882f109e098c19787030e0a25144e88ca310da02ac1538917140a134c6fa47318736097c398832f0e0a27443018b1f12591cbe1cd82f105e61cc44278813106a210441e87b50e5d1cc61cd825f065e1c144e88603105e21b40558922852b0a540d9c7ef07362034301878f12be1ffc3d682b9065e0cc412f826704aa04dc3f8866703662a543f94295873633fc40640998132007614a82a68033006400e87b104c614540f041b38d8602ac30187830f1e26fc1538293036622ac54e472f8a2a256c4d1466b94a61d521e9c81107a60a9a193c50b138d012e193804b073610f449546218286))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2236c71308da15b448a44ef8aa20e52208c12306490a7e4a2864f16320d440bf841118b2211a0a8c86502a20a7c198861d0e12345c3a9831b13de35b2233c4290831118643687fb110d1036198870513a22afc23043bf90da23c4465888711b6247c00f80a5029b1fec14786e10d522604016c031005a0cd2067c511035a00cc0f089fd0d921b2c36680bb1302261c4ae87051646213419685ed0532053406783f907f601c4233835515ba166c4aa43bb992a147c2d4840d1ad10ade15b83bb077e350a269c7d316b11256299875488c3182430285f3110635e44a98c8c856f051c0a8846f053e0cc42f585e30c361c04381870913020adc3a982c10e8635b405e849a88b724ac53f890c88a71aac310444b816e1882220c143013e0432209c09f0cf2036c04f81430cf21ad4310810d021e019c05f4411830e167a1fbc57b07290f762aa824309550f5e68c86390a9e23ca029c151013e18840298364877b064448c43a18af616721cdc6570926275a1b7c90d19ce209a1b2c47102190d6e052864485c313dc278836f06c90b4e125825705a6020a095c2e10cae116c095434b88f2159431942b7932a059c4ae862f0c662fbc5bb8619074219920cec4791abd059e30d83d6828f04fc069413b853a07d4572401583260ada009c0550026334409d801500a904ee1de87eb12fe015208ec4dd072900563cc801480e7185c3d087ab15d601cc32440ad820a02b40c682ac820b059c33040b18a760d2a02ac8fb002624540588881002a01544248105077a246469c814710cd0416009891511ce23143ec8807020a246469c886701a6256c3d580130be204ec4f58603129e0ddc382839a820b034c2f8811d03390156058888101a60154619886680ab00540698807016222041ad8829077a2464009891511ce1f6425686430fea226c02a84e9020a165c1eccb4111a9041614b862301a617c43c1878f1302257c1978331049e04dc46f8699020a26a21adc92901a5015606980130be2188c02a414781562584370894f1302274c3828146857b02ac322414781a60d6c15e85f1065e0cc40a381371332250a1dec4e101a50e2e58480d2816300541c588070162034c2f886050f1e239c46287d912be256c654886707532124551875487370cbc12b83e108820cbc198824b02662b042678483092619342c783f70bb90e2e06985f10fb2239c2e0891886f302ac1bac2910c890d3622f8bd11231005606985f10c860cac06e801510050d2e01e8a9a866b0afc16081b1035e2b72172c257105d0b4e01d882e8593098c12f882f152a213a154c2f10c7d0a8e12582570bc214ec417417b877a28fa069c2a302f6034a151c17b122d08ce6a6809d15d105ee307842f02f5076621c860e836b188c078849715c60b620d9c199018207cc34b82d7053a197a0bdc1b302f6034a0d9c91702f706cc0bd81b51702190c15441b582f6355c0bd897d11f6004c1cd85f71a6624720bdc1b502f60b24119882482f706d411981b513da05ec0da8b8105461e8c47f88f904c6145c1e8815111d2164c0ec41b5836a20a2164c013073620b42fb8cad105506d64fc81b502f60b243d188fa859323441cd85f7195a235a162c5f903b906d64fc81b48547234400988d884d3107c093845c84cf2bac62183a5089613fa12ac5650aba1cb2104c46707da2b7a0d9c1b301a6245c0d9c2090366134c32184610736240c119c42507b908260d983dd084a0822108c25712e90826104817b069a104c47c420983662114716821104122092108c013073617dc60e42098c2e23fc34381d883f7050c04e82c483bb274c4c08760836727e45c081b311f624640bd82d3120d06d647d80131229063e29d8b05157505ee0bd801901a505ee48b8019831e26440c7817b003106ce1cd88fa82f7007c321832b036500660bd801910c5063e0bd81b50fde063c5008806836b1fcc0c781b5101e007c1cd8803100e29a440389f3101607ec4028a47003e0e6c40182630b26279469881dc83f7007c1cd880309120ea430541b5831e201c269880713e606d440541dd9bbe1ff20dac69f1011063e3f9801f07361094401417b836a00640bd81b5132200640da818f10fa190c19585f9036506d600c880313f220320d9cb4901b9063e0d9818f00322d44480891f084e14020d9ca9d031f0064321832b0bee289c06e8b4902f72404057817b056905be3af84d711f502c6229882880fb143446a401982de17dc2fc801900fa203200cc16f0bf217dc00986430032063c65680b10866184429b8410831f202c108891c820b206c3bc405583661c0424a8331065e04dc127868f00aa1d243b786c5031e1eac37b86fd0209063e324818f0c9506ce14b89810df2274c5f88ae50c9208dc2a581050b421b1c3b7419d8c2e0054256801304d226dc09b81470f2a1e844e9895f0c92192c19782330d1601543a1876d031f16841c5849882df0e6c27640198a4e221c2b8888508663252009c01302862bdc00c40bf8232022c0cc4019817e004c04f801902de007c1cd83d916ae004a0b7c86d073617dc6998868817f004c0a18019017e1cdc6738814817f0064009816f0e061c144a2895d0d5602fc0098019013e21b441782a7122e17ac2698687123d02fe1cd85e5003e17dc506881510ca1b7405f416f802600640a185b702de) (q (ReplayFast.packedGroup 6 0xbc3f3836700ca243423888cb11e21f9419580cd02ca027c0a183f10c72019c479844900e202dc31080530d462cc407886af12ba09040878b8907fe21b41d1805080e3106420f80f7088e0df42f040678496019423888cb11e21f9404f8143072e0eac1db80830052036c3518b310d5e25741208365021e04d45c4886d01ea014617d884f049e0854106854d13e900d612587e7001600b4492800706ce2434238832b019a059404f814307e2129c57c848f0c720eac1db8c5f0106194401480db0d46090443682fb1ba60b94427400780162434238809f0286051c01a892506621c0c38287090d5e2574355875306ca043c1ff862101b62d6425a809b08ea001c228849b0ad21d0201ac971110e002c4868471119623c404f8143123e17ec01a832d0e021c0c38289810d5e2574355810f01b6001c03383350bda283201ac00b005a014432985ad0cae0cac1258035064a04b420f80f708320dac1be87510bc100d6005802d00a200d4329865706561f9c0668165159a0c7c038857d0b9a213c065841f06d6013c16940718fce002c01680510cae2b340a186390a920bc442783bf07ca0a8a01ac91f00a2221c2fd800b005a00bc4868471119623c404f81431a3215ec1d583b700e20cb438087030e0a260435789450d56043c23080db000e019c178803480e300b432985ad0cae0cac0668165049617840388325025a03da038c887123e17ec3f38143044e2b3417884ff01060e041df40518016124c48684710286279c5ab40359a2e0a5c19a402f8c7618dc57c84a708ba195c16e8ae6805b243404f845b0e063412005c09f028600b415c802f017a33cc1988b910e061c142f286af12ba1aac4e883fb00e2188406d86090016144c1ab870f0e2a1a5433e803500a2019c060808b021502f64b8802d005e16dc05e406d88962f5a017c06d005a00bc2508ac90ca60c8c18d80bd0b5e03a436c8483131103a60a78914817b2b2419084a11b76194a036c02d005e0e842508d21072a2b2418d8323017900be017804b124e00b402588cd11ea1fac3f482b9013e050c2508ac9141235e41b38d2106460c6c2c78921114605f4344819d08be01b42e580e90f1e1e144af895d065a0fe42f68b89022103a649083f107be03a2088c143022103a62f986071682143c46e8831085200ec522406d8be6027c0a181f900da03a45c441f98be6027c0a185ed07f203a6399873b130e257c209832d1afa092c2828ad480db027c0a1806d04420cb438186af12ba03a20bec04b02fa15dc48c417d872e012c49085f300ca233447a87e9013e050c0fc845f02fa01b4312862717121c9c399873b0e32261c4af867908260cb406d823105c105f602588cd11ea1fa404f814302f901b6032809f02860884036832c8443050c1258ad50a0a181c088c78302221e3a0fcc921094231bc46e836b16821e3c33c8c530c41012e0a18b910bc613da017c925005e00b41d0804b09422b2469083230ba602f6241819c805f00bc492404b91ee0c6c1b8402f8fce00b41b383e715920c6c1908d7909423484495802f0bda163405b804b083d00be4958d170c3a019423e88cb11e21f9415c8143017a0cb401785570c621e543d081118df2104c11782d6805f092c49583f106560334017830105fe04441108a72817b187423e809f02861c0c05e86af132a043c1d38630805f11f404f8143049600bc2f0804501ee043c05b84530d610676250898882fb17b414e83f90e76257c33c86b508260cb406d810f049e001c331411195e605f411440f7883e0dfc1b5402f84961784017822b10da213c21f89170a5e20ba05ec61d08fa027c036c7010e061c1437c86af0d560b5c09a862112ba0fe404a83ed1c4a07e2017c24b0456213c12b8260805b050c206806d017a2b2425086530492050c195888701ee345c1e1832508be122c241811111e60f5c2d7891f0bf6221c05e891f052e232c478809f028600bc5d6886d05f6213c3b9825f065a1c04381870513021abc4ae86ab057e043c1ff80db0362019c007802d0cf503de23383d705e60bc4427846104be25b205ec143017a2e442f185f509ee222205ec143110e23c4465892b08fa0cc427b87010e0617ac2f186190c3618744c086af132a0b04220819d017a02ec35680f688cf120c22e82dd0c7501b6036814308ce13c44424467828635e423388830be62e42233c14309e109a63038783130e2132025c04b083101b6066892500da12846bc8d210ba6120c637836b04d1089e44385fb119623c43f382f1159a21b42308065051e089c3708981066901b6492806d105e24ac23e8887141235e42c7891f013e050c01783f90e661cec4c3895f0cf2337c426406d9256050c0368d170c3a13da036c06d110d0f7e2718dac80db072c23e8925119623c43f387e5013e050c5648a091af20c7c566858f123e2c1403285fb005e16341fc80bd0e661cec4c0898712be19e435a832d01b6043c0368943000e06c419a82e107be1c5a036c47d013e0fe439989810bf6019446588f100da2e0c2f58049066900be48f85fb094217b427f802f06d602dc233406d8aae01b456a44ff8bda107c05b802e89ef1b7c19843c38c6e2b2425083c30246194c124832489e70a3c148887287872b24250887112b2194c26685cd078509a6253826887870eb41e144f19586) (ReplayFast.packedGroup 6 0x2320b2c477179d054e2fa894c82a311c45bd410386920d0c18787ce8027001c009406780ce3412049c61d052e1e0c3c787850df2257c4ca82d90662040c3174091852e17d44af86f70dfa0cbc19882bf05ae0244118806f03a635fc3c0401d812600720a7c03d0a5207b20a6cd6f0696059c393414787660d8209ac4771aa904761a4834102b60c2208dc62305b22b9407880f3194d0466219841a810f290426b891480230be4524400180e2004457282d90c92152c0b6808700010216038801113522fc45728649010a05ac36b41118abe020a085c2fb14b503a620183590239037631186488147028c64d40cf8a221d2a065ca9111650306132825313e902fe4ae8995191d02f622b839481370f942ef408b8c2e034c2f887830f1e1e144e9895f132a2edc324832f15d616ec133408985b2046c32540839ac20cbc1988137127d01ee4d380d280e30b5c11a864880db0e3c1c9858880d70e3c1c9858a80d311dc38d40678e061c144ca89d1174a1812029cd6f10910146317861d1135013630e87830f1e1e1437c895f132a0b5c048832f0c5a08bc1078942808b057427280dc808711dc5ac403589aa219a018c09d12c100be03d85b903d100b65d389971a0900ae540899f0459001e0a380071236001c0a38cda801f214c5518746800f014c003802b001e32b46998cb9017a11c40a1809f0c1a01c446c881f04c600d4597849309fa194a007c007001e00bc0168031085e11c404f814316ae2b2c384403188e2027c0a183310e061c2412087530de621aa017c02b013e050c1f880cd005a00bc03380b70e222d4a017c143013e014c007802f000e00ac1f8860f0c1a355c38e8dc1094e103c53281a909be18dc1c8848e805b001c0078053005a1acc05e402d80a6161c003400f80560ae40298007013e050c4be88930062010c238804500a2003c19687030e0a0904355885d0dba2052007c471013e050c03586af12ba090408783ff0f72217c40a8069001e0e8c12b8251009a219c41a867f146200b2035c893013e050c351862101b601ac036885d103e233c0ea8251163202fc374867706c901b63518621016e1d34125847111260dac0a186dd19ae20a42ba85e107962974259405188e2027c43788dd106209043518b4e808b354c0a8404390ca234c413890714d61b7414f86a28063014c0038893005625f419580cd02ca027c0a183f10c1e1834033852b1b7a02dc20786210d461aac3578705065a092c4838471021e01141b386530ba2010a015c02b000e0144018806d197211c40a1807111b2207c467815306621c043818705130225743558a0d011223bc43c407188e2050c2698c1a80db00ac699800680a300ac0298007006232e469980bc806300ac003897d077500ae018805302860fc4015890900e211c46e08493006900ae036809b0062014c003814307e200ac6e0888f011500ae0a1809f005e014444488f5119a243c493850b04c606b4238815311421c844ba89830e0200ac14c8987127901b604d803100a6050c1f880831b82124c03680bd91a6209c545890a8107050c04f802f00a2020c649890e813700c40298007013e050c1f8860d1aae00bc38e8dc10117124c483806d88e200d64f383308063001c0298893006a27b448988d50062219a01ac06d000e224c01a89ed1a7223544898143110220a442480330a2206b4108403580a6001c449809f028601c40418035005e2462041c8d310f20adc46e40719212220c15b8920806b001c295806d11260dac029809f028601c401a802f111100d6003852b013e050c2fd82b7006a20c40c88b4f006614440d686a112ea261c1258c4b109901c604f88c311ca1f54487887f0576209c23e80cf0dba095c351884712ba2d343944031813e050c038847104821a8c31080db014200c4440809f08e20904377828f05422eb40d781b1069e239c56e4071803e230c472814d10fd01b64be8006806b129c27f841f141a02dc01a4067859a0b3c19081c502e629ca029cb81000d0146017883080971bb4591402f88fa0cc427b83330e0500b668b81350ce5002e1f28b3c800f050c0058007005a0cc45c88705009617cc2fa86ab06de2424036887e805b002c003802f005a2d5c382804b0d561f5c31080b700a6014454685a917fa2f5c41386dd11a614841f282d50bad014e0058b57000e012c5ec8052805b050c016890a80a300bc04f8b570e061c14025895d13a224242f986070a0a143c41389071522014422f819f04822192029c00b000e00bc04f8b570e061c144a2895d13a2012c15d890910fe181c3fd85050a1e21944138907033e242c028ca910aea139c22f8b4c80971c144e8870312ba085a01ac9bb0c4100be0258143121e00b619885c91721001e19580cd0016059404f814307e21f9c4868471005a001c01785b706621c0c38287070e121abc12086ab0d6e1d4c087886d0c42036c4eb84bb008a0b241cd80b70052124c1e58bfd0ca63704041858f17ae20bc14582fb064e270a017c971124a001c15c800b005a243423888cb11e21f9c3f2809f02860d9c032802f065a1c0438187050df21abc4ae82410d560d940878b8907fe21b431080ef0232022c1d1800f01821a5c340804d0366345c18d8db0805f002c0168925005e00d43a88007001600b432b831b1a2e194c2c78d210496))) (q (q (ReplayFast.packedGroup 6 0x62a1dfc01f14f6258a10ec0c31b3105d6158830b189e0d0432a8175043a1e1a1ddc9f91bfd0eae1d583b382aa074a1d8c2990ca50bfe21182fe85bf2dc4301411b8276046a09bc137066108e6176830505be2c5c0018da7023f08e408f43ab86de0d04186837e874f0bb408e43a386ca0d1a0a4c0b7078103762c9801f01ba31a450c4113837e044a012c02502910e86222834e873702bc0d44397851e33944b0428d83f204740aa836885070a0c5fa410384160a32001c003020508be001822e844f000c11341f9800607e20d8c0030361011600180448707000c392411d80060472017c003005d063e001818e8697000c1a5438180060faa1bfc00309c9077e00181de86fb000c3e7411f8006047a064c0030191041e001810686e3000c582436f80062a4a1b5c00319a50da60018b7c86cf000c3c943658006303203fc00300fd0d660018bfc8613000c566425380062af2103c00318d9074e0018afc8233000c1844117800625fa031c00300c5045623e863281771e3c3c289bf132a258c4b0877f031a025c082405f88ee2fda02ec1871635006e00d8aec80af125c08b84b48047027463e40058006001200bc5ad06261962001c0030046005c24a8114804f14c43aa402380ae005c0138023084a106a02bc00300ae1d8c00b80270046046202bc05700be017450b80030e8a074c3b5801704a60d64447873d006602ec51a828f028a2e8205dc0030e8a005c1ac888f0e7a00cc103851104a606b40e989ed1482015c02f805d142e001c50a876b144628b412d81e101761b421acc0030ea9005e00b87e686af17c4069400b89d2002a0a7c4e907b9044e0a7811286ab13a457f40f789d203da1a7cb6d02250a56274829486972c0c089433587fa044a199ccad02250cb66cd8112864f2d9408941a389d2068a0bcc4e902f108fe274823e864b347c08943239a66044a183ccb902250c062748c0285ff2a1c08941c18382044a17dc36902250b962d5811285c313f408942dd8b62044a0dfc1bf02250b56274854085a713ec08942c98a3a044a15dc52302250ade2948112855313a42a142a38a42044a14fc4e90789071e27481c6838b13a40e2429d89d212aa0e4c4e903910a662d48112851713e4089426789b2044a132c4e90b690946274853e846f13a41b542358a36044a103c9e90225074e00b87e7085631320d3c3b1076a100a08ac0170c1a1f9a05dcb3116b902ce0c3850f16e500861ea85c6802f094c2fa80170f7618143c789bf000600844f5875e804b0454198401780ae017c02e8017142e00860d384211899005e0d3802700460fc400b80070f5e10b420b84a1046a1fb200bc7c5034e008402e805700be005c3e083f101660ba415940218042008c216815f01d5005e103878313a6069c12985f5004e008c12888c70926005c2168416802f094c2fa82070f06274c0d3878504a2231c06e895d0f1e19e44c084ad004a00843e6801700061d8c04f8d2303a610a43e58bf1017608dc6758a2d0e8628dc34581410f650946001874709422f2a05dc78512ba1e0c04f845504a62604691829713a61be43e387cd002e26a406e88c715ca04ec05d8ceb0a961d0439f86610e3e11ec05141d3804e008c602841703a61fb2103cabf04a5069e001828b0ebe094c2fa86050f1e26fc0d389eb0f75069e001876b04a617d43028785132a0a74132826712ba1e0c37c898105320a2c3af8471189a081c509829705660ac40478c9f07f22e241f784310f960d4c1aa87db070606840d387b703ee0b5a103c0030ed6094c2fa86050f0a265414e826512ba1e0c4e9898105320a2c3af847104ce313402f805d053e023c64f83f9171217b41f784310f960d4c1aa87db16220e0c0d081a70a8a081c62787ed1c061fac1838b1504a219242c887e2834f094c3e387cd002e25540d382be853f000c3b582530bea18143c28995053a0994159429d80061dac12985f51356285214cc00305161d7c3b582530bea009c0118299142a18143c687530d9d0a66001828b0ebe1dac12985f5053a1e6c14c87eb0c0a1e144ae8a29011e02ac4ec87ba853b19c4129429980060a2c3af876b08e2094c2fa82990bd2288214cc00305161d7c642876a8517099c2138c4c84cf017402b805f04a6099c14b87c100060a3c3dd85f50ec618143c687530ed6009c011841f092605144d684b50fd6117c6ea426780061d8c13382610f75099e1458003142a099c27882528517099c12985f500061d8c302878d0ea61e144ca876b04ca0a2c001876b004e008c20f84930c76353c3f5428b80061dac12985f50c0a1e343a980270046117c52e84b484fb00cc640426780061d8c0a2876a84cb000c17482f714262e9c3f54261813a1912129cdbd0f7d094615485750fb508d600180130ebd08c62838dfa845f0bb408e834305060c22115c47d048108a66f18784844f00f4063820914c61392000c623000108865ac874f1a69085e17c8dd6842b1d345ac4211807a10c407640438296010a107c26313a908360c38b72841310c45fd41f986920d0c13e830883db186c10441d58ac22dfa0e9c493118d06ce18282de83630d0c1a482890611002e1f2805b0a76177c6d1800a8353109c203419d803e18120bec47d0e6a2afa088c785132a1e3c4af811082db11bc5fb41678c0a26bc3c2408d81e6) (ReplayFast.packedGroup 6 0x5c27f8474845b123431b42278842100a0f2c3fb07be101a0dec50b09e9068e0d6853e823702dc07b40ff87fa12b2075c049008e0a5c08d40e78a6a07c2072c4ff068d002e0058364819b108420a4041861e0d941be8bb8801f2fcc1eb80c3059a003c0668041015e015400984d68083048c00780c3019a0ad402080e70876004c57a8054801f2fcc061800f120a02bc1668123008210c4073400f81860b345f9883301860c6445280e5001e17cc196400f98d61a44007892e81cb04c409180c301ca10b410e40e58862106201bc15d006d037e3c789bf12be1e0c37c833101be03fc11640df8c46341a000c965000208b2001c00502ee000a01bc9b308c1000e0de80df006e03ac0728003037610cc51f40e58346000c0d2834b0be60b4407282271c2e2362072c34b0a1a0b440d180df037a00dc072808f01d6000c0d2844f085a07942f989cd11fd07961b682370a1a17cc0f242d1800606ec1e08746834700dc1e0828503e214bc48d834b0782037c00181bb037a00dc0728285078a07c4282852f0a7228fc0d180df037a00dc21680ea8347068c11b808f098623ec0f2c6010f061e144e9895d08e216641fc40378006037c01b81e507450b1e01e8a3c837b000c0de82c68007037c001841106fa0ce416842c781860b1c589806281bf145c06f44c3846e362a05fc47d017d10460f380df006e0e8a1acc3fb0c7d09662108258831b35bc0c684d2829b05740ab8062813318143c78785137e265404c814c85fb082c17e43098ca6195c1ac83090492104212ec25d049e130a2aac0b70a7d15361ef854787c211822a1c3e10bad145e138837e89d72aec3aa43cb8bb200f455d83ca86af00f421d80ec853f057c1a3428b8f06274c4c080d30c2e0d5c6fc8649011613ac01242258006145c0ac837d068107e60df82ca80eb0bac0fc827704722ebc08c807500f208940f381f1053e0a2a2a0c119068914fe00f8b9a8a6f027400f847d18c914ce147826081930d945c780c884130f845c342058842101a094c2050251044629d83e10711011610480c7008a1652056c111157d026604c80ac820b0634082452987f618da293c9d115e1148e2c0851c8a43185c300871b00d21e0c22f83e713a6223423a451f886a0ec2095c2e902550a1e0ac84410901002e143800a8a3b104c31b451b98ba0d2a28bc36502c2000a289c0f301ea134a0cdc19b037e0aec13d81e88a23024c55f4121862204841b483408a07187428a81528a0310a423344ff82b2058403144fd98d2191a13ec4d11345062647d8a8f1202143c2f9818916cd09662158414849b0f9c2404189930213f443184ff19da225a067c1ad006609f40678bb50312093412c81c489ff0ba4645875e89fb260461d44fb87ce111c1d144f987ce177227bc5f50126180a278c94b174d127629d849c89d311dc5e244e585d607e41a0816102310e361d285470719135e26b875e875f0b942ed421d80b208721c2c0c702be03ac01cc03906ca2d12196c32d0e8d0d861f0848885f70f84151842905f612241c28461075e0d82244c16102b21222271c451127103a6074800483870bec6bb82a30385137e2158d2089bb10d41ca40258dfe009208dc6ff0235024637f809082231bfc08840bb8dfe02ea0a6c6ff0299030637f80c089b31bfc32e404d8dfe0132041c6ff0105095637f825489a71bfc4aa41b78dfe06da0e7c6ff039d066637f819889a31bfc4ad44cf8dfe237a080c6ff0201133637f89f4871b1bfc1c644cb8dfe1c7a264c6ff0e59131e37f868e898b1bfc39344c38dfe199a0e2c6ff15b905ce0b981c489830f6c23044af82c20d920a8c0ab07a211c42578150897f02ac43e43ab87560dba25ec34306920c3c1b444b5885200f40af80eb068e03141be438585f610a41c241c387c20f7c22d82fb04ce070a256c15f01cd12ae228839484a70f9c12944a585f635da040c4730102119a251c413092912861f2860e893f104c31e43eb87d6183a24ec3e10bc1125e1fd8406892b114c1ca448f87f618ea245c46708c204940b0848980c6074c17285de890f10c40af846080e3188c03840898c46022213ec51104f904ae185812a87bb14ec1ee428382b60a0a022c05b0089068e2fb81a282c712b40b14483895a123a1e3c4ad078d12062678cc288f713246614475899a330a239c4cb1985119e2638cc288c31344661415d82ba330a0b0c1611985055e0ab8cc282b30564661445b893a330a229c483198511462408cc282bf057c66144218842330a216c42d198510a62148cc28897130c66144498982330a223c4c519850f9e1f38cc287c70f8c66143e187c2330a221c4bf198511062518cc2886f12946614435893e330a215c4a119850f6e1ed8cc28837121c66144138916330a206c4bd19850ff621b8cc287f7122466143eb8886330a1f2c42b19850f7e21a8cc287bb0a145d843d781a62e5a1e7c3cd08e612ea00dc4dd00090026584878f137e007433c878313a6007c011809d028a191406d82ad12c217ac1498009079e006a146c2eb05190f5621389fa84f3143c0d6873084d709e4135806281bf0dfc0de80df14c50216148861d003e2a040158bc50f2a260437c89d301090096147801f0c062dcc59c87830f1e26044af802505810f2e12381c8878b14ec6cf43c382b6140a1e0c3111626)) (q (ReplayFast.packedGroup 6 0x9561d8825502dd0c2626f84a3061211d2021c4df1522148c02143bb90b237cc45d43b384be245c49a870a872f034c45c43838aa215e21bdc4d3083e06bc61840398bfa00e207ac76d0e561262078c1d3053d009e30e86fb0f360b5c16c863103e603d40788026808b147c5cb40398072011212cc2f9042e096424a863a86d700440434337899e0cda1b3c7050f36020e2af808286a3114c29843338896177a187c03d0a7615fa186c2910c3a135a164c25b0ac22f02161c945061d086e12d8187043509fe1ef85190a8d09662098590831306240df40e9884603a212ac25908420dec11b42278be6141c10ac25f19f907be0af8366839309ec24e418383060a4c6c841b185f20dac1bf830d04da0d020d6c27709c90486210822708c20d4425b410788b611d2013c4c704a9004600881210c19004601380110942041c2db89f913da2abc23781ef14d9062608c81610361041e4498992802327b43078cbb13da041c4fc8ccf13da16dc0c48a7116a2201c557889311aa004435e81c9035a295a008cb510022201a0f7cb51100e19e45ae4011802218e417b8a570393061c4de41ad96a218341dd871c804f009c4f6891a8313009c13f411d85d2062408e8289023106261a183b30239009e5a889f902de009c53889f9000e289412e41758ade0e520b9c09d0a4904ae40780071205048629585391051036e4fc825c804f27b401340cf839207ba013c643118a2d44403897d1052036c52b80270c1e04ac199860d1126345c28288d5006604844408e43035a0a5c4e5818907ca027c0678b5c8243225419989f914de16b40b98a7281b7183c2128b51145e25f4414832b0c860ccc1cb80da820f25f441440db94e227b406d85c31235036e4f6888080971004553404388a622b2016c02d00860bd41eb402d8586010a013c04305ea16343a380430c1a0bd42c6802705921d52013c043005a0bd42c6860d042a041c090802702ea345c099808f05862354414888100660a5c02580da842b1654021ca7113f205bc003804316a2202c29a89f902de001c5a8858b0941010e02183830ed1010e31484a113f205bc003802d011e08545a88042842b052c2378007100e183c22280bf042a23522c5c043100d0f5e2c68754805b0f5c2cc858b021600b22c5c58b0ea900b65388599005a246212ec25d11f5010e021880e8b33322415a402d85de345c01684a08b2f15cc1ca425d84ba22ca1ebc2f5056509fe2ff83d6841709fc52d406d841601b2205c20b081500de10580368243048452d459594ee296a2c8cd4914b513962728a5a80eb01d452d419b8336296a146c28d14b509ae1358a5a897b12f452d458d9962296a10bc21714b50e0e1c18a5a80d7082c03540538416014a25cc4b914b5162e5528a5a8023004452d402f805e296a058c0b114b516265d78a5a820f041c52d458792ae296a1b4c36914b516163208a5a86cf0d9c52d4207840e296a100c20114b5160e5688a5a8b032a6c52d457f84162952137c26f14b509b61368a5a809f082c02745738ae6296a2bec20b0b15087e10f8a5a8af3082c2c4427784ee296a2bbc58514b50c0e10583028adf15bc52d45758afe296a111c22314b50bce1798a5a85df0bbc52d427b84f6296a17ac2f514b50b0e5118a5a819f1a9c1618675019d0cb654189491641084e0678e0483c300cc19681e1042618b205dc0bb0c0507fe0ff8a5a8ae31874411456988da18e22b3c2490539159614b82bc8ac72fac63d43f980820d720aacbeb15d504a6242848d05da0014094839480c301840aa81de83fb07f452d43a787f20e9a128c1e703d200f412845498a1e17d4301829719561e0a102c0af040914fe0af85178eca296a266c51715210c3e4ca830e88cb0f4423284cc8a6b34e452d453188b611ca0acc45b08ba11cc0ac80fa810311cc04083088a330f8415184888017002c020406f894618da026c29715860cc4197806f009a2afa28bc45308262442273c6eb16810a061408a5a88d3034c06f8b088037006c23441a18af2296a021c0431aae1fba021c04313da202a021c4770ff2052c13181a11006010c21c85168343052c19b8703132a04d452d84770c66155c56d87090ea625746978a83136e2d6452b8d170bd21ff40d08b9d0a62309c27340438ff2341438487530086202c4f988068087010c3fe8615100d145e61c87fc839f0f840e744fd89fa1802175c42d14b109fe13f82eb0689144e22b84808a1735ac24044f587c2121a271c28f09d1135e2b08800898706b41a5425d800e201a0e4cabb039106560ca825c839f0534240416d8bea05b430285650aba1e3c1e0895f039d12b614b8ae486f70fec201842b082a0dec233436b86d6296a23cc27f14b5118e1758a5a8653152452d423d88c60dfc1898271068104b61a18349065204b411e806285f30be452d446386860d2418a837c8867227c44d438187022e5a0eec42103b904ee31182d90276144a208c9450f0a2bc2205c2671a3618e21fcc517045d059630e81648783186c2318bce86c30fec1b0854c87470f7c27140e7807a039a02ac00700a909a62fa850f04d10e7e1f0843109010e1623c839e865b146467c41bf868606fc1a0431988620e120dfc15903a5047e58b811f036501060df82b700810c3e2af8d61116e156426242d1803e102c0478968802f) (ReplayFast.packedGroup 6 0x16b45cb43a38b4a2e5a14cc299172d0c6e18d8b9686df16dc1d943618be214820eec5f903b9077e0ef80d285f717c427e410f88e2043a0e1c1c305f5073e21881ce80170c4400541bd8bee06f21abc6170c910ade15b80d2823f0cf408f40e7833e039a05cc01101710d4601684ec82b30ddc0ac4013802605ba00cc5ff00310ce619c800713f205ba19cc73709d90b6e21a8b96855727e448b421b901a004440541d7891a16420dac181118a1f6401283bf03ae052c5424187814e025c269410188e202ac12d8187003e0a4415586e10dd21b9c37c89d305b61d4c36d86b7036a01c40808d090436156c232400193a61be4148801f0001043e04f8145021d0c0652b83d302dd0ade2f888c683fb07f45cb41ab84ae06aa145c20f05861c0a0fec1fd158d09ae6e2826a84e3034c2f8828b0c0900d61d183df09aa00d41ca423d88562e5a117c169110104b6433823f000622045f5801f0fb2231407680ba81ff19ac433801f06562844001888102520524321891916a2245c117812d058e0d746158603011e1e3c07f89bf13d623ea0a4c0031102219c0948b51122e0a3c00f8617189223ec11e8e0304e20d746158603011e1e0c07f8981029109c61428308847b000c440886702520a3c0658915050a0f140bf84e90611032e01e861700062204433828f0c86312447d832b0b6e032c11e8a1106fe138c13889b4847b00f40018881051e0d5c0478755054e2aec4a782770f360552094c23d172d03b63aa80dd926a136a065c53d122e219c15b803d0602023c62e8785132a2e5c06e889b086203b406580ab123204a447d430190ce14f448b8505000630ac44042d9807a0a1429d84ea85af08ac0b2423f96a2245a115c5f10bea2e5c2fe8880825304a40d44229813a382a0fac8fb002e31fc616886683e7095c3388d66838b138447d413b802e246430b88fb0be20fa2054c0171232185c3ec88c505d214fc23e889b00a20fcc56f829701521e541a986f913a60b5c09d854b0c91011e2f485ed021e0b5c02381f503e6071210cc291003e008c0388198840b0d9419c83e70bc1080e26186f717e107ee214845b090106ce3188b07159d06461b784af037d063e17a858c8313185c0c384d682b3379c093c011122d041e2368191124d03e6055822a80a7072c605861701a617c426887a10f563844029862d188635841d284c50c962044249894f08f61c140998d3681c30ba40c440cb9a9a057a05ac09d04522bc201ac41b1615005e008803508a62a4448b8017172e0384513803508a6032c5078a9108b6117407780b507ce0c042ea80f9024e1064223810705da150207cc03508a6032c05a83e708b611740ac82ed01f206cc03182030009056605a80cb0602175401a845309f60562083c867086613cc37086f91136188c16c40b583f60864065803508a602d407081070266116c00b8b970be2289c50785851522081415d8a0f031e181c3c78679023603520fdc219019607ec01a8453016a038408384ff08b6117400b8b97144e283c2f885851522122411b820514be386a10cc1fb006a114c08380cb1522141403e8488840b063c303878f137e08144318e0b104908164338c0b163107ee01a845307c2116c280418f813e027443140e1885a00d4065815f06a102d6065803508a62a4405a84f507fa2a5a05ac03508a600445488917006a114c54880cb141e005c5cb85f1144e123c17680b50c09032e10280cb006a114c1fa40cb819600d410c85290d7a114c54881fb144e0ff454b8407000a153404780e10266055c21f818f105107ee0658035047e114c54881fb1101032e01a845301950c0601a827388a618da11fc03508b608fc51380c7085a1062102c205047f00d4229801715222e5c00883970be210f44594205806a114c51382050433005c5cb803508a62a4402a41df89a21e3c6b84035899a00d2037c431093a09cc1b88441039d00d601a81df072a15ec03741df802e2e5c2b6852900a905ee0a6842d03bd0156459804380aa23ea01ac011006a14140218af904320a142f083db02f50866008804315f200d441789c70a0a005c0088295122e0f841e44043806a141400b85b700860864180808108da0f8426a823e843306040218035043220a417d8376843314141fd8a9101020d841bb88288103143c414404386960a1401a85050b6e143423682550bc223541ed8910806b005c5cb80810ada08642f88d7505da00d451384d50086254443340b58f1e26fc2198866806b0204133815f010208646ba82f905da15b42948391002e2e5c216803507c20a1c0e985dd0b4e018c0278788806b15b44a880b5076200d442a84bf09e615b44a8864510a900d62f8856d12a200d442e80ab185100d601a83f7815625844a38b40816b031c05a43b189aa23ea184c15f06910956142849c8433020400882188103004404088f3082630ba129c09f08a90576260839481030fdc00b8b970be20e54209849f15220bb40408a2700862a4465040818826057c21684c080872694219401789be02042bd84dd02ba010c00b82530cad0576040857b09be1252040c4df00dd010e040851d008502062bd80438086137c1ca843508a60202021c4df008610d41fb8043081a18da021c0430892194c2e686368087057402188b282bb0c2426f8255000e289c0ae84a308e9)))) (q (q (ReplayFast.packedGroup 6 0x1adc41480e30086034c00b835918fe24542ab82630b8a164c1a5412b81a6182408cc0810695038e05e8a2705e2042c51981431a6e1c0438289d313a2226c15b84930086034c3048081094902f6021843b015e125c021843b015e34ec06985f1025e02044c5409981a617c44bd40958326179a03fc15f0026000c1d580c7164a08746cc807f168a09140e983e708aa0c4410285dd0722099411a407f82be004c008821d03a603c422a820518be0aa41708b2480d708f4240403f8026176201ac29f060604641f380368027111c04a80bd0aae117c63a8035012a11440098457002e240c45d803f02be0e7a01fc095017a155c22f8c75006a114404a80171232004c45d81a1017a005c46e80950be20ed422f803f10de02ac3758c7110620a14184829f0606013c08c83e7050500d622880bd012a155c22f80170b6e00d4035817b18ea00fc48c807f030100d62288095017a155c22f8017006a01ae63a8902806b025405e855708be005c0bd8099101e30d43f980e3037e01ac0f880350102315204cc3e1012a02f42ab845f025605042ef82750131050663a80170a5a2462095c0bd012a155c22f8c7508b217c400b80e310de04ac12482431c1a26fc44f82e7114504ae1f0809989fe07ea04ac0bd002e02640a083a502ea115c22881cf012a059c0954095828202640ba8451017a005c07183e1077602540fd41758282173c2e582090131050624a844682630efc1d981d2824f22040f988b2820f0c841e4409589fe0c4c04a4099876a049c2b58395092a049c05e80170b6e038c14c807f013215ac1da839508a205ba03fc8dd020e01fc4374099817a0a642f980e3024e068409888bf0f920262098c0bd0aae14342f98ab0824f02f400b819f1232235447d8a0b01c60a644338b4101f21e1204cc09910b9033611e80cc81af08f41f940bd802213b205cc30b07d10256221846509fd01fe22f8451120602ac27340358ad60ed40718035007e02f41df403581c60ed400b83e1006a14b42ef827509fe07ec248406b87c2038c035852d0bbe074c03f813108521202035c03501c607c40df801100d60254040891680d70ed400b806b0321025622f855701c607c451980e1002206fc00b8095093a0c4c05c8c550c2e06cc44340b99256222413c88a2812b00d41da801700d500d601a8451076a071c0ba403f807e14fc1da801708a6124423a856b095500fe2ab845f002200fc0b78451012a31d405c8916812b005c01f816f08a20ef201fc1bf0bee038c2ab845f002e00442db81270342088c01f80951256232c10d88db105e185c019809f0c562e0c31886ef0eb61a8c36583ef0f36084c06b84010282221c0cc8d7d0f7902562fb855708be181c23787830f1e1e1440788cd11ba26044c386790da6257404a809f106200cc10984010282035c44481991afa19b201fc285007d088e093856b037e155c22f80170022141414a822318ea143446e422381c60ed4008882f050a0ccc2444127837e0044093807d122d049e0df85f70aae117c00b812708de24620dfc1bf046a005c172855708be004411142e5876a099c0228394838f005c2a8857c837f067c07183b5002e06fc2ef81c708f101ae03584908447246463a8916837f067c1da8017037d071e248818100d506fe248844b0726116c28b419f8aa2067a0d9c1b31a2d059e14c85f30aae059a0bdca27000e05ea0cfc3b50955038e1da854f002e12640718191033e0d420c8c2f50321067e0d0819f037e02bc5ba8223056906fe0df81a1002e155c0218299123217cc0b341bf834222ca0cfc54f076a071a071c1a10b9e153c2e583b5002e038c0df819f048e0b920dfc0e30342153c1da855708be06fc172c49d038f0e54228825c837f163c00b801104920b941d281c7072e0bd40df40e38342173c2a785cb0b1e0ed42ab845f002e004427680e3048e0b941d2819f038f020462a81c681c7173c2a785cb076a005c0a680e3093e067e0cf81e8893f14fc00884ed034217342e785cb0aae117c28580170b1e0ff424f8299105209a444041c7906209a444440e38a7e004427681a10a9e0ed42ab845f002e038c0e383950532114424fc04302f731d445d40e3829a17342e583b5002e16040bd80af01c6144c248449d89fe145a24cc1170af9067e0cf857d06e5125622b83f2891307c414280170a2e15f401fc52f033e00fa23ac01708ea0ff42484315862a0c4c031447594b212420f8c53b07c2281a025c431007a08440258110807f177c0f883e7007d11be30b8c5688cb0e941df445b830215f222ac15f002e0d941f3848108ae12441fe831916aa2c9411b81c10b65114e00b811700d5112618883e8888f0ed4277443f89c2246221eca4d0c0904be17f812f094910de15d8b3e81370a8c04d4435884208f420c442b8546150a20bc7a1137e00c207ec0fd05cd103618d83c8878f069c4ee412f825e0f1a203c3e5082e124c4f1823c880300cc6938b4a800326fc00043839a320e0c31c43f587e6159c1f44371874a0f22092c3e10a9a14ec233812505b60dc45cf813c878f190c1e342658c8609921f9c653172d0fa632b8b96879319545cb43bf8cb22e5a1d9c437172d0c7618e8b96863f0c7c5cb4315862a2e5a189c313172d0c861908b968763129c5cb42dd85ba2e5a185c30b172d0c461888b96874b) (q (ReplayFast.packedGroup 6 0x2c049801b05d20bd40078917011a07c429d8255000a153c55d8193007607a412380e504ca0c52046c89b11aa08dc5a08783011a23ec21082c50199023646a8b410f0a26544ae8783130208dc44d82970bea187431488c50fb210fc23e809f014602341298631070a157411e837a806724545f582308017220404980071166006c174889b0c3a0bd40078917015a17c40058b0917a2138463d878f0f0a1e3422f88fb0aae2fac33c86d3132a1ae403d809511aa00cc0f081a5024204cc19d8c1101b102561f083df0a9a119c19e84930bba163c17d407b8a1e09fc1bb400b910202b4049801b001e245c00388b310520344282800b064e24d41428094801714140078917000e22cc005893507f1002e00388b305ea18a40078917038a002c102810300f5034600789170be2220400388b305d2226c17a86010f0a265470a891501a20cec1b0836481a3001c4598829050a2204064c34702c20322056c093047a001c22488b2813331fc2878167053204c2049c0071166006c174889b0c3a003c48b8477028a2e9c4f0879b0926274455f88810892003c048ce03122d01ce0b2889a805b0d041a1826d09fd00a648a8beb0a05006e00d82b0801f12840078919002224540168029105204d43ce86b705922242035c01117d624543cb805194ea2352014c00f123200440168beb0bfe1284014823f100d00a600889150f2e2ae446a401b82ee1d52007c00711660bdc00883830059001e00389170656036c0038917002224541f5800f02961c243a9899102de183c2388b59088a2352007c007122e003c008891504be27541f540078fb2003c00d816f00522464035889b08fa01443ca89810df21e844af800711020cac12e8169195220a2003c61d000e17d414b8ad3065e04dc16080f3032901ae014891900360cac02a825d02de003c46287d900d622040b6842d047a01cc48a80d707d2092418f814d049a018a039c7d9118a00a448c806b015a2202035c32b003601ac414805506363732035c01b0656015412e800f024e00be18d8b448053003c01488810bea1a7404c40298656006c12e800f02d22c944148ca90e0a27446b881c10ea9006e01788070052006c007806b047a0ec4033891901d201cc0ed883a80e711b431b406b805200bc4038143003601ac5ca8e1f00fa042c1ae406b805e201c0a1808f000a01ac21184db046e01f46f8841e80d7050c20c80b70e220352017c01b073500a600d813f0736201a00dc01b08a2106c1ca80290aa6035a014c01b07f60d3200dc06700362462007c06b06e6003c0168917012618a4039889b005e03b415a808f015e001440381bb028609ac0f38029059e02dc3fb80d0805f01cc44d806b0396024c0168917118a1f64282802f01222202017c373000a06ec6e2802e812318740268ac30106141c04887a080e7024c0358373001e00b448b834b0b0e00142f988070286019c4bd83310a0a24d403e895f04f60f841ef807303fe004c092840281631444440406b80d6201c0168917105210246b881e280d7003c057869b0569003e049832b02de097402a8141122a04bc1eb82ef08fa226c54087a10f36257c4e880b1001e2d141908d0500c605341f3842d00d502c6016891701620f640cd412f805a245c049816f065601540a0814711360bbc440812f032e0abc047817c825f00b448b88810bea18143c7895f065601540168917012605bc0a0814711360bbc0fe8881122a0cbc198824b0296059c59087830f0a26044ca8045164617ac4db40458532099c02283c9072a0c7c0974167839614141bb808107c20a642ef4147910217d448a86290fb201340768ac318d615242828377065e0f8414c86a482830cac12e80930c5200b448b81411136051c44080ed158614140ed8515065e20a40cb824b1b3d051e0a0889b01260cac12e816f08fa2a043d0895f02d22f7441441418eaa0bbc2c6409387522462045c8c5028e220404580931136099c1e48045063e0c740a04147918a022c13383f3008a041c1d98141872a04be140806282571e6c282852681c70c540714043885a057c2ff803d058e136c062804306fa09440dc806307c60a0c0278147076e0e1c23d410b85320fca081c013020503b648c84f71101039e1ae891681c70a641e440df86220f2206ec311068d010e00180e70e4608ec6b2401592320054076804310cd01ee21083c6808701ec021408785e6038a021c017010e034c2f8801706ba180c3c7895f00860ce451383fd07f6037c44d893101ba0012076c0d3002a17c4021810b07be005c1fd808701da219c00280dd042a034c02183df002e0fec00280dd126a31fc414812f011e04aa097c1e5008504ae19c8a2710ea2584156888102fe044a06ec2f3097234ec04780dd167217ac25484da8217005443380d30fbe0672076c86708d2226a00ac0151232034c07680990e0a274403d801703a103b606985f101da26ac00b40ed81a617c41ae898b0216010c076812b03ae0e52095c57306b103b602183fb01a60d741c789dd07fa18242048a2681c7075c19480bd9a52165a04ccd05065e005c12f8086802b246405e807b0029025604a8004802b034c00b80ed002e021c00a82f10216226c12f889d0695005600a8043015e289c0a18098802b005400240bd923202f4513812b0f1e257c4d0812b0f16) (ReplayFast.packedGroup 6 0x235439c86b7193e142431d8d1908be0e541cc83ff014615142a78353006e134c44d8185035e05c2027c4a1122d00de18583c8804f08fc00d89170646003c002886705f209dc2b985770b120d241ca81231a52096431d88fb145e058c22b805b00f2009c44d8037110200ec1c04037800a219c15c85bf0236033a013c2f900ea087c3be402388e2009a00dc00510ce007c414801b0046201c01b81190093181c3c789bf045100de414800510ce008c403801b1816245c008891504b6183c01b88fb08722354341809d0bdd00de008891504b600144338b190dce19d44b54023800a219c00d8829003e08fc08c802305da0b7c44d4023905208fc08c800510ce006c00f8023110200dc0ad83650c060d043c789bf164e047c44d4037800a219c6fe834311360c442088b268047001410688668037003c0028867003e0be42b98577072a34a447d801b145e008c08c860119d21baa011c829000a219c00d880705f2003c2b98577072a34a451788fb122e18ec12c845f08ae090435180231a6a02dc46a830701ee2ada00dc00505f2003c2b98577072a34a447d88670362220414782bd047d003e0028867003e003c00d8e01042e226c01b8829164e25143c281190c0500de00288671c02226c148801b006e010e1308806806f001443380371c02226c00782170036000c4408047122a0d2c1428043061e2c843c789bf12c2023c1ea40478006220400288670522007c213851b0f061e3c4c089bf12ca25840bf808f1c3201841be8d8f057d010e282808100fa0a1400183cb07b900de47d801b001e0e4c1c8800510ce380431b889b09060a44055803706b6201a01bc017122a0014433801f02be0a9c4a2878518a2235418c888103ea20a42df802d816e0b1a00dc917001e18dc1c983910556120c250400f80360e54007822d11f5003e00d8395000a219c0558e0111360a4401680370086003c48b40439c02226c28e803b802224542388623000a219c14880ab003e0a9c1cc82410dc21a8c3a687a716a21be468480570432201a01bc02d11020014433801b072a380444d80ab089218dc249845f082600dc48b8011122a09043a68b510d66201c46a814507a212ca01cc40f14c500de002837910cd00b6002886700360e54700889b052202ac68c863705f2117c20980270c8a245a013c00510ce02ac46289eb0dc21ba45a886f9166219dc39c8807028a008c0878a0d0092011a00dc27300362204013863905f20bb444d868511f600144338565122e23143ec89eb0dc21ba45a886f90cee201c075810e804f0014433868511f602ac00d8881004e245c008863708ae0fd41f985bf0c1a02dc169841e804f1a1447d800510ce02ac00d866f1101006e00d8a7d0891006e31c8273000a219c17c82ed11360a4431b848511f602ac00789170022183c30689150a0a006c40381511121006e0088915000a219c46287d900061114414810111a9003e002864510cd001e25e84af0059001600388b3000a246417b801a800b001c4598027122a00140078785132a00dc09a82f4806f0f5c013800f0f0a265400281351229003e0078917004e002e28d8914800b00143c28036800b0014403800b015e23ec23e8755004e245400388b3132a35540c74037800a201c0138915001e245c00388b30456314446a8be5105219ac17a8005100e002c057800f122e009c3aa800711661074021400b800e22cc002880702be003c48b8027122a08ac15982f505d22fac44d8e150f36274400588810a0620a41088c5111a9002e00388b305660bd40138915001e245c174889b1c2a1e6c4e88005100e08ac0058600804f001c4598005100e024c070889b006e20a40018881052e0a14184853f001e245c01386170b6e08ac16c88d505d623ec23e8a8301521c6c3ca83ed00fa1be44e984ad00e2192c1ab808903ee03d42d04037800e22cc00288070126057c01b8027001e245c115803b11020d941f3804108c200e403f404187fa10c40ac813a8077001c4598005100e024c070889b004e003c48b827903860564175832d11f500de0028807006e2d144404037800a201c00388b3006e0a7c013800f122e11dc30b844c806f001c4598005100e09d41bf82850512074c013811d113600dc2168441018a073c6cc4037905200144038d4d0f422d141018880804f001c4598005100e047444d800f122e23143ec804111020a5c01d8829050a023418a806502b6145c04983e717ea00dc1fe843111f6235423e804f004e0ee44e88b41086d024e00388b3000a201c08e889b001e0b5c48b408d800e22cc0208881007620a41428005100e047444d800f122e0b5c14f4041800e22cc0028807023a226c007891704560c4416680c302ca03c201dc00f122e001c4598005100e047444d8549045600a407185490c3a0a2404d815902a613c42ab84f88053163c13482988017003c48b8007116624d463f835d105201041934005801e245c00388b300360bd4174889b0126002c0028029013e155c056808d00760a6406b40ad87c210a40e1828704d2074c5bc409f9136003c48b85f5001e31ec48b4005800e22cc00d82e91136002c00789170bea0bd441485630016024c00388b300360ba40078917050a001415d803b012b0a642ef83e701c500ee44d8629087e2c2447d81dd0f05001600388b3050a))) (q (q (ReplayFast.packedGroup 6 0x5441480091232001443388c50fb222040058917186e23ec00b83df00ea245401483e1003602cc1f082a30856004c245401b88f21774009856f0aea006c2334017910220a400288670016245c14788d50042201c02e80168043007c01889450f0a31c200bc8811052002448c800510ce002c48b8c3711f60ff400a832b142223143ec8075122a00a423c801708a2317c01f83950552099a005c011122a00144338881002a20a40048919118a1f6416187710016302c6038beb04b60c344a7889b0f3600dc08a858f11f617142828ce0801720a40028867002224543ec88c50012246416186ef1102005402c88070016008447d8325034602dc21a4021800a219c00489190062253c3cd8a83113608f405c400b801224640088915000a219c440801500b2201c018894f0f3615646b088c50abe132c3b384c910521f6416187710dde007c46a815900e223ec67082d50016226c59a8d230b46030401084c68017118c01b8039001501c623e89b880b3002448c800510ce264414688fb0ae2226a00ac829000a219c0048919118a1f644598339100e0054038891700ea245402c8c0b00f20564040843107c20a64215801308c2041c0a6407984ae007c301870b0f1e1e144df89951c1604246c240598fb22314002886700122464038891700ea245419c8807003e016403c860302ce09bc10383b3039d01e600288670012246419c88070f0a03e447d80c7086901663ec88c5000a219c004891900ea245400f83770c061e1407c88fb00b2002448c8299011501d614d82c30f0901c6002886706720fac4034015916620a400288670012246446287d9110201c448a8011122e049c00a889b004a02040b3826f008901c613183670586253c38188b71c6e0cda036c33902d2201a032c00902aa2462030c00510ce002448c88c50fb209c4459405b800a219c440828f001224644148c0b180e06244a289150f0a004448b8127178a30dc578845f00f623ea02cc2370199011e14282bb0129005e230847309820f9c16d8017072900ee113834a805f0014433828f180e0174370894511aa26043c28d710986155417f401787460c541e44015801202c448c400f84ee0cfa000c78300021e3a005c30b07d20d141d98368801300244598005001600ec18080470c5200544338339100e003c02c8017110200bc17e40599a5215a200bc03b008e002445980050016219c46287d9002e093c00f86050d7e1e3c4af89bf18ee06dc4b140178016002445980050076052c433801f149d003e01d8047001222cc0028867001617fc00f814b06de0d2a005c047000a219c00488b30672201c00b8915001e016444d82910016220402d8c7f03b6141c414811302fe21d4152405b801222cc0028867001e011c00b8915003e085202cc629001222cc00a8017000a219c19c880700b620a40058881063610340c5832707d201640a782db01f9002e02d8829001222cc002800f008e005c48a88670672201c46287d9004a14140ed8507086200f4133800b11f614a40368579027a0eb41c4400b800a219c4f589450f0a002a02dc009116600140078047002e2454433801f0355011e00488b3000a00ec0238301029618a400a8867003e016c48a870d0d0a18dc24683950746018413d87590bb1018600488b3000a00ec023830100c2226c0a588670672201c00f882900ca22044bd8081066a0dda032c5490369016e0028867001222cc023803b0672201c0328829045e001443388c50fb2016c0124065803e083c4bb8be480c3001401d8047010e0c02023c629001222cc00a800510ce0ce4403804711f60fec1fe848f0a520bcc2b98577072a0b6c22e847302ae03ea023c017122a001401d88670156011c44d8c7900b7141c1a54047808e20a431480091166005400b82f300b6220418d840d0b06080414e832680b7001443380ab0cde00ea023c00510ce02ac1f88017122a18a400488b3002a00ec00f8be518fe098c0fa878b18f2220435b889b0636103417982010b1e128c56c403b922e0024011c8b3000a219c19c8b51100d006e16d8394801f0014433800911660ce440383eb122d00260028867118a003c00d80230076016c004880700060e9c440889b0aca23ec2138061008e24542368285061e2a5a030c05b00460014433803b003623140048807074e226c00188810aca23ec0078427034e0be405e405b800a008c00d886700b6201c03088810472015e02b889a80c3008c02d8807000a14cc433405b800a008c00d800f10ce000c1d384f3113604a417c863500b623ec030834b050a15ec187807d06be0b42030c0471229016e002801b074e219c00184f3057a008a01dc0230036003c0028867002e00ec1768635113600b44038057813a0dd2016c00510ce000c0af8881005a023c05581a911f500b661585bf005a0d7201dc01704b200144338023003603fc1128881100e007c24788fb0ff625143c28601126a102a01cc2dd09fd008e48b8023004f27e447d4023809e009c00d891706460044007805705da226c01188810076183c22480df00720d5202bc04f047e201c00d891706460dac0078557000a219c02b8881047218341c0889b0a7a0a4446a8cc1199a142202bc04f047e201c0028867014a003c48b8011004e01b400d832306d6155c46287d90ff62ae437086e90dce) (ReplayFast.packedGroup 6 0x2c5b588071aa6076447d400b8022245441480091232000423b800510ce23540058807028a0882005c0010022245441481590012246423b800510ce23541e881d5000e23143ec8991051a23ec44d80ab0c3a02fc0f68adf1b2e1d341f78afb097612c43a081390935001e462800510ce007c0048919000220a445987d9051624540088917000e0db40a5847700be263c1e08bcf087a18641ce84d8800f1f64462800510ce002448c8001051624540088917029611dc00f88d502b201a41e08183178e10f430c83cd030d000600489190016185c0098001009e001c00a81f9060a003c01982850191003e1828463001e0c5c27f4015800a219c0098001000e000c4038057009d001e00080130016001443388b300aa0ce422788068003002c0048919000a219c46287d910520054003891700ea245400b8807080a23ec0008229129e25143cd878518862bc422f807a800300040028867001224640058829000e245c00b8807080a23ec1ef88c50fb201d448a83e1002a185c00f8479006e119c03d849315e2361c05a878308d60e346a54017800220a400a83190025001e00a80010026002c0048919000a219c008842f122a27e430988fb0d1a11f41f58e0f100e001c37284631135005600080091232002c30b800510ce007c46287d91166015419c80d303be134400d83df100e01d43d087ab0a0a31fc5758c431c2235841f0855700a60e34323849308f6055c0a68207075d0006009800b001224640028867118a1f6446a8001002a22cc0018807013a005c48b8bd116121afc322847f08d61e3c3c28291052626fc33c899511360ab40c683050396118c32d800f0266028200bc00510ce004c00080151166000c403809d00122464005861706d627e419188fb046e02fc1f284150f4e32ca00ac00b001224640028867003e23143ec80d307162f4435f87830f1e1e1423f846b13a626fc4ca8aeb002a005c6b784c5020a204200bc5b700410056002886700160ce400c80148003002c0028867105205640008017100e08a44a280250f0a2bc448b401780021f64462800510ce002448c800b1052056400d88b3002628441f5891700ea24541d580410606087418280f080031f64462800510ce002c4148159003622cc0098001100e0274012891716720a4444d8305002d00960048919000a219c4fc807111f500063ec88c5000a219c005882902b2006c459801303de226c1f5891700022bc200dc01f04fa034a009c00b001224640028867110201840098025003600b44038031129e1e6c0328aeb0aae0952016c01b004a002c44080610656002448c80051422032c48a804b09e9006e440800510ce00b448b8039001224640168881000a219c0058617104623ec030801300360094142814907fa00d2016c01300162204002886700220fac0328417100d0096009805b0015004e005888100c200144338013004a2ae448b803904ee002c0048919000a032c48a8a2b078900960098881000a219c012802d007314cc403402d9102001443380091232002c00980250fb22314030814908c6226c042845f0c2e208c47d83fd065628442308473005a0f6c24988eb0f5626fc1af81eb12c100960058061000a219c0048919122e06b444d83eb100e00c403886e103ba23ea009c00b110201840048919000a219c46287d91052004c0128917186e01d447d891508f20f8401b807b090e30ac04e8806806f0f8422f8451188604ac5c340258016002448c8617000a219c00f88c50fb2004448a8823058623ec377875b0f4e0c940d181bd016e0d8c2034013800a20a400588810012246430b8867003e23143ec81590026245c0a9807515e21e0c3c289d3132a310c6b08021871a0d5a009c0050016220403080091232185c433882300b223ec403842500621d5c370400b8016004c01088b3004a03741be83b3089100961888b8f09fd0086009800b000a01b44334015922e0014004891910ce007c3028785132a1e3c4af88c50fb2020c48a40139102001443384a1122e0a3c02188810042005400988b30016002448c800502920c0c18584b48043005400988b3000a219c25089170016235400d8047046e0fdc06688fa8037001443389170012246400f88c50fb22fac07380ba802b001443384a1122e004c459800b04ee19bc459800b000a219c047809d0156201c47d8a1107fa0d1c1e18314802700144338339100e128448b800b002a23ec1fe801b004200941f0823d00de004c2334025918a001443387d90942245c012807d03c5008601d8914803700144338339100e005447d83fd0016006c01081c9007a004c09281108043006c46a8021047a0fa2010c4a1122e23143ec80091232002c0e585b7009a226c0028867063a009428680448037001443380091232002c0e588c50fb224541b3894f0de225844b18097014e196c0b582a0802b001443384a1122e002461b89188017001443380091232007c46287d91052005400583110942245c03a8099122a006c0108049100d00861d580f10606030c55a401b918a00144338009123220a425089170fb201d448a801500160c4404c8479053e201c29b88fb002e0f7c1f083e900360b6c1d283a309fe0e5420d815c802f0014433809d118a002448c87d900ea245400f88d518e21e3c4df867908662d2c099820a8017)) (q (ReplayFast.packedGroup 4 0x423b800510ce002c48b836b002222040018807028a05cc6a9874d11f62d64028400b801e001c0008009123200144338d89100e0524009812d06060c2c58989b10016018a009c005001224644338007000236244038149003e118c0394011801e00040048919000a219c00888071aa6009a008c011000e002448c8005025a0162007c00912320004459802300ce245a005c31d06e1001e00489190002002c048800f11aa002448c800510ce00040058d4d0f421ad44df8007105211dc0098807028a02740188229021a00ac440842f01de226c182846305960d3c0bc82e28027003c46a8011122a002448c8001001635343ca89d30c2e01dc1d0400f8012246400288670002002c6a687a10cf220a469a88071322101447d400b9052002448c800108ee0014433800b122e1b8c00380091232000400288670016245c6c48807002a2204188800f118a20a43ec8075122a007c23c828d068e226c1bf84f1074a02040094015801e001c462800510ce002448c88290016245c3ec8075122a00041e988fb005200bc23c81cd0027026c071400f800e2314002886700122464414800b122e1f6403a8915000211dc00f88d502b2181c27886e307822f3c5e381830f1a226c23c8619030e1d4c1858463068a04cc1e7400b8002002448c800510ce) (ReplayFast.packedGroup 2 0x45c0048919000a219c000800b1a9a1e8435a89bf000e072c46287d90006201c1198d89028a02746a9801d122e292c15388fb001a0a4c035865a8007003c0048919000a219c000800b0c2e001c0018881104623ec4c880908017003c00380091232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h107 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,Z2161,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4044 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2356,Z3373⟩,⟨⟨(R u14 Z654 14),Z4137,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z1550 u78 78),(R u113 Z2636 113),Z3614⟩,⟨Z865,Z1854,Z2796,Z3855⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1119,(R u107 Z2250 107),(R u57 Z3117 57)⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,Z1288,(R u107 Z2414 107),Z3432⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,Z2679,Z3658⟩,⟨Z908,(R u37 Z1911 37),Z2829,Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1167 71),Z2267,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z519 u43 43),Z4085,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1364 u28 28) u31 31),Z2472,Z3500⟩,⟨(R u14 Z769 14),(R (R Z1654 u92 92) u128 128),Z2696,Z3753⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),Z2872,Z3908⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1199,Z2330,Z3321⟩,⟨⟨Z583,Z4114,Z583,Z583⟩,(R (R Z1496 u89 89) u125 125),(R u113 Z2568 113),Z3563⟩,⟨Z804,(R (R Z1763 u66 66) u97 97),Z2768,Z3808⟩,⟨(R Z995 u28 28),Z2054,(R Z2911 u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u69 69),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z395 1),Z4048,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1228,Z2367,Z3385⟩,⟨⟨(R u14 Z665 14),Z4148,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1582,Z2653,Z3618⟩,⟨Z876,Z1870,Z2802,Z3861⟩⟩,⟨⟨⟨Z141,(R Z3993 u50 50),Z141,Z141⟩,Z1125,(R u107 Z2254 107),Z3158⟩,⟨⟨(R u14 Z458 14),Z4067,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1312 u28 28) u58 58),(R u107 Z2427 107),Z3437⟩,⟨⟨(R u71 Z745 71),Z4164,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,Z2683,Z3666⟩,⟨Z922,(R u101 Z1932 101),Z2837,Z3883⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4011 u50 50),(R u14 Z264 14),(R u14 Z264 14)⟩,(R u71 Z1175 71),Z2276,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u107 Z538 107),Z4095,(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1388 u89 89) u92 92),Z2483,Z3508⟩,⟨(R u14 Z773 14),(R (R Z1658 u92 92) u128 128),(R u37 Z2710 37),Z3757⟩,⟨Z969,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3915⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4029,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1205,(R u14 Z2336 14),Z3326⟩,⟨⟨(R Z596 u92 92),(R Z4121 u50 50),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1527,Z2594,Z3569⟩,⟨Z811,(R u107 Z1799 107),(R Z2778 u50 50),Z3822⟩,⟨(R Z1018 u92 92),Z2059,(R u57 Z2924 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1083,(R u107 Z2205 107),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u14 Z441 14),Z4053,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u57 Z1242 57),(R Z2380 u78 78),Z3401⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,Z1586,Z2657,Z3633⟩,⟨Z891,(R u101 Z1892 101),Z2808,Z3866⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,(R u7 Z1135 7),(R u107 Z2258 107),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4072,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3454⟩,⟨(R u71 Z751 71),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2687,Z3690⟩,⟨Z935,(R u101 Z1937 101),Z2850,Z3899⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4015,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1187,(R u37 Z2291 37),Z3257⟩,⟨⟨(R Z567 u28 28),Z4105,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1392 u92 92) u123 123),(R Z2487 u128 128),Z3514⟩,⟨Z777,Z1712,(R u113 (R u101 Z2732 101) 113),Z3761⟩,⟨Z976,Z2028,Z2891,Z3921⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4033,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R u14 Z2342 14),Z3333⟩,⟨⟨(R u14 Z602 14),Z4126,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1533,(R Z2616 u49 49),Z3575⟩,⟨(R Z833 u49 49),Z1830,Z2784,Z3827⟩,⟨(R Z1022 u92 92),Z2117,(R u57 Z3000 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u30 30),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z450,Z4058,Z450,Z450⟩,(R u57 Z1250 57),(R Z2404 u43 43),Z3425⟩,⟨⟨(R u7 Z716 7),(R Z4156 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1591,Z2667,Z3645⟩,⟨Z899,(R u37 Z1906 37),Z2817,Z3875⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,(R u71 Z1158 71),Z2263,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z494,Z4076,Z494,Z494⟩,Z1341,(R (R Z2460 u44 44) u64 64),Z3479⟩,⟨(R u14 Z762 14),Z1634,Z2691,Z3713⟩,⟨Z944,(R u101 Z1941 101),Z2860,Z3903⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4019,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,(R u101 Z2311 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4110,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1470 u30 30) u31 31),(R u121 (R u113 Z2525 113) 121),Z3528⟩,⟨Z794,Z1749,Z2755,Z3784⟩,⟨Z986,Z2034,(R Z2907 u128 128),(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1220,Z2346,Z3339⟩,⟨⟨Z641,Z4133,Z641,Z641⟩,Z1541,(R u113 Z2624 113),Z3589⟩,⟨(R u65 Z849 65),(R Z1844 u44 44),Z2792,Z3833⟩,⟨Z1038,(R (R Z2140 u44 44) u58 58),(R u57 Z3012 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,(R (R Z2164 u105 105) u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,Z1225,Z2358,Z3375⟩,⟨⟨(R u14 Z656 14),Z4138,(R u14 Z656 14),(R u14 Z656 14)⟩,(R Z1551 u78 78),(R Z2645 u123 123),Z3615⟩,⟨Z866,Z1855,Z2797,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3989,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1120,(R u107 Z2251 107),(R u57 Z3118 57)⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R (R Z1309 u28 28) u30 30),(R u107 Z2415 107),Z3433⟩,⟨⟨(R u71 Z739 71),Z4161,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,Z2680,Z3661⟩,⟨(R Z915 u66 66),(R u37 Z1912 37),Z2832,Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4007,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u71 Z1171 71),Z2268,Z3211⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,(R Z1365 u28 28),Z2476,Z3501⟩,⟨(R u14 Z770 14),(R (R Z1655 u92 92) u128 128),Z2697,Z3754⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),(R Z2880 u64 64),Z3909⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4025,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,Z2332,Z3322⟩,⟨⟨Z587,Z4115,Z587,Z587⟩,(R Z1497 u125 125),(R u113 Z2573 113),Z3564⟩,⟨(R Z806 u78 78),Z1765,Z2769,Z3811⟩,⟨(R Z996 u28 28),Z2055,(R u57 Z2919 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R (R Z2168 u105 105) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4049,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1230,Z2369,Z3386⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4149,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1583,Z2654,Z3619⟩,⟨Z878,(R u37 Z1885 37),Z2804,Z3862⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,Z1126,(R u107 Z2255 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u14 Z459 14),Z4068,(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R Z1313 u30 30) u58 58),Z2432,Z3439⟩,⟨⟨(R u71 Z746 71),Z4165,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,Z2684,Z3668⟩,⟨Z924,(R u101 Z1933 101),Z2839,Z3886⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4012,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1182,(R u37 Z2278 37),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z540 u73 73),Z4097,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2484 u128 128),Z3509⟩,⟨(R u14 Z774 14),(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3758⟩,⟨Z970,Z2011,Z2886,Z3916⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4030,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R u14 Z2339 14),Z3327⟩,⟨⟨(R Z597 u92 92),Z4122,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1528,Z2601,Z3570⟩,⟨(R u1 Z814 1),(R Z1814 u97 97),Z2780,Z3823⟩,⟨Z1019,Z2060,(R u57 Z2925 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1089,(R u107 Z2214 107),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z443,Z4054,Z443,Z443⟩,(R u57 Z1244 57),Z2382,Z3408⟩,⟨⟨(R u7 Z707 7),(R Z4153 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1588,Z2664,Z3635⟩,⟨Z892,(R u101 Z1901 101),Z2811,Z3868⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u7 Z1139 7),(R u107 Z2259 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R Z4073 u50 50),(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2457 u44 44),Z3456⟩,⟨Z758,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2688,Z3707⟩,⟨Z938,(R u101 Z1938 101),Z2855,Z3900⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4016,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1189,(R u37 Z2296 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z568 u44 44),Z4107,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2516 113) 121),Z3515⟩,⟨Z778,Z1723,(R u113 (R u101 Z2738 101) 113),Z3762⟩,⟨Z977,Z2029,Z2897,Z3922⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1215,Z2343,Z3334⟩,⟨⟨(R u14 Z605 14),Z4127,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1535,(R Z2618 u49 49),Z3577⟩,⟨(R u65 Z840 65),Z1831,Z2788,Z3829⟩,⟨Z1025,Z2124,(R u57 Z3001 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1102 u30 30),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u14 Z451 14),(R Z4059 u50 50),(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1251 57),(R Z2408 u43 43),Z3427⟩,⟨⟨(R u7 Z720 7),(R Z4157 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1592,Z2674,Z3647⟩,⟨Z901,(R u37 Z1907 37),Z2819,Z3876⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,(R u71 Z1161 71),Z2264,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,Z1361,(R (R Z2461 u44 44) u64 64),Z3481⟩,⟨Z764,Z1635,Z2692,Z3715⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),Z2863,Z3904⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4020,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,(R u101 Z2317 101),Z3317⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4111,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1472 u30 30),(R u121 (R u113 Z2529 113) 121),Z3531⟩,⟨Z801,Z1752,Z2757,Z3786⟩,⟨Z989,Z2051,Z2908,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1221,(R u14 Z2347 14),Z3351⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R Z4134 u50 50),(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,Z1544,Z2626,Z3593⟩,⟨(R u113 (R u65 Z853 65) 113),Z1845,Z2793,Z3835⟩,⟨(R Z1046 u5 5),(R (R Z2141 u44 44) u58 58),(R u57 Z3014 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3953,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1067,(R Z2165 u105 105),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4046,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1226,Z2361,Z3382⟩,⟨⟨(R u14 Z659 14),Z4139,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1580,Z2647,Z3616⟩,⟨Z869,Z1865,Z2799,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1123,(R u107 Z2252 107),(R u57 Z3123 57)⟩,⟨⟨Z456,Z4064,Z456,Z456⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2418,Z3434⟩,⟨⟨(R u71 Z740 71),Z4162,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1600,Z2681,Z3663⟩,⟨Z917,(R u37 Z1913 37),Z2834,Z3881⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R u71 Z1172 71),Z2269,Z3225⟩,⟨⟨(R u107 Z526 107),(R Z4091 u50 50),(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R Z1366 u28 28) u31 31),Z2479,Z3505⟩,⟨(R u14 Z771 14),(R Z1656 u128 128),Z2700,Z3755⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),(R Z2881 u64 64),Z3910⟩⟩,⟨⟨⟨Z334,Z4027,Z334,Z334⟩,Z1201,(R u14 Z2333 14),Z3324⟩,⟨⟨(R Z593 u92 92),Z4118,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1498 u89 89) u125 125),Z2579,Z3566⟩,⟨(R Z807 u78 78),(R Z1787 u43 43),Z2773,Z3816⟩,⟨Z1002,Z2056,(R u57 Z2921 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3957,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1079,(R u107 Z2201 107),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z410,Z4050,Z410,Z410⟩,Z1234,Z2372,Z3388⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4150,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1584,Z2655,Z3620⟩,⟨Z881,(R u37 (R Z1888 u5 5) 37),Z2805,Z3863⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,Z1128,(R u107 Z2256 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2435,Z3449⟩,⟨⟨(R u71 Z748 71),Z4166,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2685,Z3670⟩,⟨Z926,(R u101 Z1934 101),Z2841,Z3895⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1183,(R u37 Z2281 37),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2485 u128 128),Z3510⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R Z2722 u49 49),Z3759⟩,⟨Z971,Z2022,Z2888,Z3919⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4031,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,Z2340,Z3328⟩,⟨⟨(R Z598 u92 92),Z4124,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1530,Z2612,Z3572⟩,⟨(R u1 Z817 1),Z1818,Z2781,Z3824⟩,⟨(R Z1020 u92 92),(R u57 Z2070 57),(R u57 Z2928 57),Z3938⟩⟩⟩,⟨⟨⟨⟨Z61,Z3981,Z61,Z61⟩,Z1092,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z444,Z4055,Z444,Z444⟩,(R u57 Z1245 57),Z2385,Z3422⟩,⟨⟨(R u7 Z710 7),(R Z4154 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1589,Z2665,Z3641⟩,⟨Z894,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2813,Z3873⟩⟩,⟨⟨⟨Z164,Z3999,Z164,Z164⟩,(R u7 Z1145 7),Z2260,Z3204⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4074,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3458⟩,⟨(R u14 Z759 14),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2689,Z3708⟩,⟨Z940,(R u101 Z1939 101),Z2858,Z3901⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4017,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2299,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4108 u50 50),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1468 u30 30) u31 31),(R u121 (R u113 Z2519 113) 121),Z3519⟩,⟨Z790,Z1727,(R u101 Z2742 101),Z3763⟩,⟨Z982,Z2030,Z2901,Z3925⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4035,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,(R u14 Z2344 14),Z3335⟩,⟨⟨(R u14 Z609 14),Z4128,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1537,Z2619,Z3578⟩,⟨(R u65 Z843 65),Z1837,Z2790,Z3830⟩,⟨Z1028,Z2135,(R u57 Z3003 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,(R (R u107 Z2221 107) u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u14 Z452 14),Z4060,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1253 57),(R u107 Z2409 107),Z3428⟩,⟨⟨(R u7 Z723 7),Z4158,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1594,Z2675,Z3651⟩,⟨Z903,(R u37 Z1908 37),Z2821,Z3877⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,(R u71 Z1163 71),Z2265,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,(R (R Z1362 u28 28) u31 31),Z2462,Z3488⟩,⟨Z765,Z1646,Z2693,Z3733⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),Z2866,Z3905⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4022,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,Z1476,(R u121 (R u113 Z2532 113) 121),Z3534⟩,⟨Z802,Z1755,Z2762,Z3787⟩,⟨(R Z992 u28 28),Z2052,(R Z2909 u128 128),Z3929⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R u14 Z2348 14),Z3359⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4135,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R Z1547 u78 78),Z2627,Z3596⟩,⟨(R u113 (R u65 Z856 65) 113),Z1849,Z2794,Z3841⟩,⟨Z1051,(R Z2142 u58 58),(R Z3024 u43 43),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z3954 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u69 69),(R (R Z2166 u105 105) u122 122),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨(R u1 Z392 1),Z4047,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1227,Z2366,Z3384⟩,⟨⟨(R u14 Z661 14),(R Z4147 u50 50),(R u14 Z661 14),(R u14 Z661 14)⟩,Z1581,Z2652,Z3617⟩,⟨Z875,Z1866,Z2801,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1124,(R u107 Z2253 107),(R u57 Z3124 57)⟩,⟨⟨(R u14 Z457 14),Z4065,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3436⟩,⟨⟨(R u71 Z742 71),Z4163,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1603,Z2682,Z3665⟩,⟨Z919,(R u37 Z1915 37),Z2836,Z3882⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4010,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u71 Z1174 71),Z2275,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z529 107),Z4093,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1384,(R Z2482 u128 128),Z3506⟩,⟨(R u14 Z772 14),(R (R Z1657 u92 92) u128 128),(R u37 Z2703 37),Z3756⟩,⟨Z968,(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3913⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4028 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,Z2335,Z3325⟩,⟨⟨(R Z595 u92 92),(R Z4120 u50 50),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1499 u89 89) u125 125),(R Z2593 u122 122),Z3568⟩,⟨(R Z810 u78 78),(R Z1791 u43 43),(R Z2776 u50 50),Z3820⟩,⟨(R Z1017 u92 92),Z2057,(R u57 Z2922 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1080,(R u107 Z2203 107),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R u57 Z1239 57),(R Z2377 u78 78),Z3390⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4151,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1585,Z2656,Z3632⟩,⟨(R Z887 u50 50),(R u101 Z1891 101),Z2806,Z3864⟩⟩,⟨⟨⟨Z158,Z3996,Z158,Z158⟩,(R u7 Z1132 7),(R u107 Z2257 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z482,Z4070,Z482,Z482⟩,(R (R Z1335 u89 89) u92 92),Z2439,Z3452⟩,⟨⟨(R u71 Z749 71),Z4167,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2686,Z3689⟩,⟨Z932,(R u101 Z1936 101),Z2843,Z3896⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4014,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1184,(R u37 Z2285 37),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2486 u128 128),Z3512⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3760⟩,⟨Z974,Z2025,Z2889,Z3920⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4032,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1212,Z2341,Z3331⟩,⟨⟨Z599,Z4125,Z599,Z599⟩,Z1531,(R Z2615 u49 49),Z3574⟩,⟨(R u1 Z823 1),Z1828,Z2783,Z3825⟩,⟨(R Z1021 u92 92),(R u57 Z2074 57),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R Z1097 u30 30),(R u107 (R Z2218 u105 105) 107),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z446 14),Z4056,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u57 Z1248 57),Z2392,Z3424⟩,⟨⟨(R u7 Z714 7),(R Z4155 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1590,Z2666,Z3644⟩,⟨Z895,Z1905,Z2815,Z3874⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,(R u7 Z1148 7),Z2262,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R (R Z1339 u89 89) u122 122),(R Z2459 u64 64),Z3477⟩,⟨(R u14 Z761 14),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2690,Z3710⟩,⟨Z943,(R u101 Z1940 101),Z2859,Z3902⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4018,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,(R u101 Z2304 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4109,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1469 u30 30) u31 31),(R u121 (R u113 Z2523 113) 121),Z3524⟩,⟨Z791,(R Z1735 u50 50),Z2753,Z3764⟩,⟨Z983,Z2031,(R Z2906 u128 128),Z3926⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4036,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1219,(R u14 Z2345 14),Z3337⟩,⟨⟨(R Z625 u5 5),Z4129,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1539,(R Z2620 u49 49),Z3579⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1843 u44 44),Z2791,Z3832⟩,⟨Z1032,(R (R Z2138 u44 44) u58 58),(R u57 Z3010 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u14 Z453 14),Z4061,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1254 57),Z2411,Z3430⟩,⟨⟨(R u71 Z733 71),Z4159,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,Z2678,Z3654⟩,⟨Z905,(R u37 Z1910 37),Z2824,Z3878⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4005,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1165 71),Z2266,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z515 u43 43),Z4079,(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1363 u28 28) u31 31),Z2465,Z3495⟩,⟨Z768,(R Z1653 u92 92),Z2694,Z3752⟩,⟨Z952,(R u37 (R u7 Z1973 7) 37),Z2869,Z3906⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4023,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1197,Z2329,Z3319⟩,⟨⟨Z577,Z4113,Z577,Z577⟩,(R (R Z1495 u89 89) u125 125),(R u113 (R Z2537 u97 97) 113),Z3545⟩,⟨Z803,(R (R Z1761 u66 66) u97 97),Z2767,Z3789⟩,⟨(R Z994 u28 28),Z2053,(R Z2910 u128 128),Z3930⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R u14 Z2349 14),Z3372⟩,⟨⟨(R u14 Z653 14),Z4136,(R u14 Z653 14),(R u14 Z653 14)⟩,(R Z1549 u78 78),Z2630,Z3613⟩,⟨Z864,Z1852,Z2795,Z3854⟩,⟨Z1054,(R (R Z2143 u44 44) u58 58),Z3052,Z3949⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
