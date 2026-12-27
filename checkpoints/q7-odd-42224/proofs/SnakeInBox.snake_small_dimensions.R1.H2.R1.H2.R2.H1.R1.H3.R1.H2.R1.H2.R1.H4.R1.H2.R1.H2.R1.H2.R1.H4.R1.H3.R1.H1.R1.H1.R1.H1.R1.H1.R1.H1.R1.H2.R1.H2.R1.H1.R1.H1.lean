import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 13087752250) (lf 2113570) (lf 2113570)) (lf 8707655931444491223180) (lf 1712209) (lf 140203907735727)) (node (node (lf 14026940553) (lf 1966292) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 119311307448473) (lf 16846250171)) (node (lf 10671579287) (lf 96114251527134608856825886) (lf 15101305041) (lf 3277079)) (node (lf 10847144912193109418018) (lf 1468229559387799623) (lf 128108608430249) (lf 17046757502))) (node (node (node (lf 882795696314450053) (lf 14228652096) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819243183) (lf 1728595) (lf 1007715)) (node (node (lf 118207768879251) (lf 138553766936676) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651925158) (lf 14967070875) (lf 69827243663423)) (node (lf 123705863954585) (lf 140200551833775) (lf 8634112179769926238370) (lf 3350935)) (node (lf 26940786663433) (lf 8560262142083443769540) (lf 16040960235) (lf 16912679036))) (node (node (node (lf 110512261177481) (lf 16913031292) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526761) (lf 1098997070630109380) (lf 2056419)) (node (lf 972878685320454294) (lf 105016045559979) (lf 139103053717709) (lf 16980517089)) (node (lf 12013854883) (lf 106115557171361) (lf 9003074085041039229124) (lf 3342675)) (node (lf 6789194545579406164104) (lf 1794255) (lf 13429720636300764741676) (lf 138549740404776))) (node (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 9076798002144061571222) (lf 1144050110474928310)) (node (lf 761889) (lf 35738356244535) (lf 140202833862875) (lf 3293443)) (node (lf 95119098552483) (lf 117111747322053) (lf 135805726957799) (lf 11275395112)) (node (lf 129205167022243) (lf 14832771277) (lf 139104127393965) (lf 139649520484396)))) (node (node (node (node (lf 1597573) (lf 14228602938) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 12396576851988690042896) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551858214) (lf 6376104027) (lf 8389607532)) (node (lf 14966579351) (lf 106115691405471) (lf 6913040483) (lf 3178789)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 132506789159081) (lf 12483493946))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 14698586323) (lf 811059)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 1810525) (lf 69827176415294)) (node (lf 1008894837821472912) (lf 9371806279240076607646) (lf 55531981545509) (lf 3211591)) (node (lf 26391030841352) (lf 8560262142083443769480) (lf 16846282987) (lf 102265856147496))) (node (node (node (lf 1155085) (lf 14228717640) (lf 1155085) (lf 1155085)) (lf 132503030849705) (lf 52232641470535) (lf 1859763)) (node (lf 1269787) (lf 9224227824150620029082) (lf 53332690034775) (lf 139654890127584)) (node (lf 1351717) (lf 12953526449) (lf 9003074083391570215076) (lf 3244397)) (node (lf 8560118009301034123400) (lf 1925339) (lf 139104127639781) (lf 105564659515436))) (node (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 417827) (lf 1777753) (lf 8389615707)) (node (lf 2214846487) (lf 35738356211759) (lf 140202699612319) (lf 3211529)) (node (lf 125905692598437) (lf 125907571875973) (lf 131407143297191) (lf 12886007872)) (node (lf 1053944578930204834) (lf 15906611405) (lf 9298226494919463764140) (lf 109963377180726)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 123709085556881) (lf 16175194349)) (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (lf 105015777091735) (lf 6376087635) (lf 16980599021)) (node (lf 4362346527) (lf 140200686117047) (lf 6913024035) (lf 3326247)) (node (lf 127005338427555) (lf 396360752573235268) (lf 1925227) (lf 1245263))) (node (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715651750) (lf 14698569875) (lf 2056437)) (node (lf 88520954929289) (lf 106115288604825) (lf 68725987057741) (lf 17114587327)) (node (lf 2885984291) (lf 4362584096) (lf 55531914428452) (lf 3195211)) (node (lf 128104447402149) (lf 745551) (lf 1941613) (lf 11274936360))) (node (node (node (lf 112159850864772) (lf 126457259802696) (lf 112159850864772) (lf 112159850864772)) (lf 132503030833321) (lf 423386749323591750) (lf 16980549845)) (node (lf 120409073901723) (lf 106115557187757) (lf 53332690001951) (lf 138554573062336)) (node (lf 3020202019) (lf 1614019) (lf 61029808365607) (lf 3244399)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 132507057823949) (lf 13892943916))) (node (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 6510288969) (lf 8523833403)) (node (lf 6375596059) (lf 69823350956063) (lf 436900847076180048) (lf 3162383)) (node (lf 1368103) (lf 125908377182341) (lf 9076843046387410583718) (lf 1695879)) (node (lf 59926403964965) (lf 663631) (lf 69826438291503) (lf 117659958689846)))) (node (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 132506252353681) (lf 16175177937)) (node (node (lf 152835740385303) (lf 138553498501216) (lf 152835740385303) (lf 152835740385303)) (lf 100617327796375) (lf 16846135515) (lf 16980353213)) (node (lf 6509830161) (lf 105015911309471) (lf 15369789603) (lf 3309873)) (node (lf 8486285992611741450374) (lf 396360752573218824) (lf 7315742763) (lf 15033630816))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605737) (lf 121510599237829) (lf 2056439)) (node (lf 119309428007063) (lf 1531963) (lf 123709890978005) (lf 17114833089)) (node (lf 11476967587) (lf 12953575613) (lf 130307497681093) (lf 3178833)) (node (lf 128104447402121) (lf 1695949) (lf 68726792429645) (lf 123156577386536))) (node (node (node (lf 1216014783430770704) (lf 1736783) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106114751733905) (lf 122610110881991) (lf 17114783927)) (node (lf 270363) (lf 105565801365676) (lf 69825364418591) (lf 3219847)) (node (lf 55528357437477) (lf 1613893) (lf 56631426072614) (lf 3252619)) (node (lf 129204227498147) (lf 7315497029) (lf 132507057627309) (lf 125355869110316))) (node (node (node (lf 5436219409) (lf 14363033686) (lf 5436219409) (lf 5436219409)) (lf 12550824083) (lf 123709622509721) (lf 16980598971)) (node (lf 10805829787) (lf 69823216705567) (lf 436899747296051232) (lf 3293455)) (node (lf 56628540153895) (lf 1630279) (lf 128108608659657) (lf 15301927012)) (node (lf 130304007577771) (lf 1712335) (lf 140203907735787) (lf 16107618358))))) (node (node (node (node (node (lf 1106053) (lf 109963645616186) (lf 1106053) (lf 1106053)) (lf 8707709976289488486540) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 11879587985) (lf 16913170556) (lf 11879587985) (lf 11879587985)) (lf 34638307680279) (lf 123709622395033) (lf 16846119099)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 15101272273) (lf 3326231)) (node (lf 96218610196643) (lf 127008023060679) (lf 132506789388489) (lf 11275534376))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 6107619411) (lf 1007699)) (node (node (lf 100615985504407) (lf 139653278580836) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925142) (lf 14698569883) (lf 69826438225983)) (node (lf 106113677861009) (lf 140200551833759) (lf 1876069) (lf 3178821)) (node (lf 26940786647049) (lf 7969930299079227113608) (lf 15906726115) (lf 17046896766))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 1098999269653364932) (lf 2056403)) (node (lf 972878684850667656) (lf 138001394393259) (lf 1008927827197329612) (lf 16980517057)) (node (lf 15235080355) (lf 12953559217) (lf 9003074085041039229092) (lf 3244383)) (node (lf 8560118009301034123428) (lf 1925327) (lf 132507057873125) (lf 139649252048936))) (node (node (node (lf 1433735) (lf 15034081376) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 9076770979996205891734) (lf 2056315)) (node (lf 50579682574348) (lf 35738356244527) (lf 140202833862871) (lf 3326211)) (node (lf 125905424130211) (lf 125907840344261) (lf 128108608413863) (lf 11543830572)) (node (lf 837765199746654370) (lf 14832738501) (lf 9298240007368016167084) (lf 102266795671606)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 12396644407632502292496) (lf 9372026984762365821102)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 34088551858198) (lf 6241869907) (lf 8389607516)) (node (lf 14966841503) (lf 140200686117051) (lf 7181475939) (lf 3211559)) (node (lf 127005338443943) (lf 1646665) (lf 1080992019110461640) (lf 12886147136))) (node (node (node (lf 1122313) (lf 16107700288) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 14295916691) (lf 679987)) (node (node (lf 118209782145171) (lf 16913399932) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 68725987057755) (lf 69826371108926)) (node (lf 1008911880453079184) (lf 1581121) (lf 59930162274341) (lf 3227975)) (node (lf 26391030824968) (lf 8560262142083443753096) (lf 16040943787) (lf 105564391079976))) (node (node (node (lf 1207006484530069517) (lf 117661166649416) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132504104607919) (lf 52232641470487) (lf 1728691)) (node (lf 1270064576834289691) (lf 9224227824150619963546) (lf 69825498701915) (lf 139654890127552)) (node (lf 24741763391523) (lf 12953526433) (lf 9003074085041038983332) (lf 3309933)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 130307900350637) (lf 13087637548))) (node (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 53332287348809) (lf 8389615675)) (node (lf 4228128799) (lf 35738356211743) (lf 8265145767599913156766) (lf 3227913)) (node (lf 125905424130181) (lf 125908377247941) (lf 9076870068535266394310) (lf 1597575)) (node (lf 1053944579064422562) (lf 14832738445) (lf 9298240007367613317292) (lf 12214460470)))) (node (node (node (node (lf 1597603) (lf 16107651130) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 132506252353737) (lf 16175194345)) (node (node (lf 945853788618670227) (lf 125359358771296) (lf 945853788618670227) (lf 945853788618670227)) (lf 135802505339063) (lf 8255168603) (lf 16980599005)) (node (lf 6509830175) (lf 140200686117039) (lf 13060772241828668530722) (lf 3309867)) (node (lf 127005875298467) (lf 360328107062231048) (lf 7449976939) (lf 1695896))) (node (node (node (lf 92918464454789) (lf 1597519) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 121510599237843) (lf 2007267)) (node (lf 119307817394327) (lf 105565532897448) (lf 6510321741) (lf 9408965512754617893054)) (node (lf 6644080675) (lf 35738289045536) (lf 486444291670442020) (lf 3244363)) (node (lf 97318121824393) (lf 876623) (lf 68726792478821) (lf 13892911144))) (node (node (node (lf 647185) (lf 16107765832) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 423386749323591702) (lf 16443547861)) (node (lf 120409073868947) (lf 139101174472891) (lf 69825498701855) (lf 3162371)) (node (lf 55528357404707) (lf 1630403) (lf 61029808136231) (lf 3285391)) (node (lf 96218878664867) (lf 7315529805) (lf 132507057823917) (lf 14228488236))) (node (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 123709622509781) (lf 17114833147)) (node (lf 4228112407) (lf 34638576148527) (lf 436900847076180000) (lf 3211535)) (node (lf 30239321546787) (lf 7822338331541218279556) (lf 9076870068535266164902) (lf 1736839)) (node (lf 26941055082509) (lf 647239) (lf 13503516619794991923246) (lf 123157516910646)))) (node (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 8855446076609906966728) (lf 16175177905)) (node (node (lf 152837887868951) (lf 139653010145376) (lf 152837887868951) (lf 152837887868951)) (lf 105015642742935) (lf 14832853147) (lf 9335178535360133824700)) (node (lf 6510092321) (lf 140200551866551) (lf 15772475619) (lf 3244351)) (node (lf 8486322024707295297670) (lf 119310502125765) (lf 7449960547) (lf 15302066276))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605713) (lf 9003002018649834406084) (lf 2023651)) (node (lf 119309428007049) (lf 549473243359494186) (lf 139103053766869) (lf 17114734817)) (node (lf 12013838499) (lf 12953575609) (lf 134706081112293) (lf 3211601)) (node (lf 97318121808009) (lf 1679555) (lf 68726792429613) (lf 125355600674856))) (node (node (node (lf 1187975) (lf 1736911) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 119311441649815) (lf 16577781975)) (node (lf 6241394715) (lf 138551150198956) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 6778331173) (lf 55530505183301) (lf 60480052314150) (lf 3187075)) (node (lf 129205167038635) (lf 7315628109) (lf 139104127590605) (lf 126455380754476))) (node (node (node (lf 9731940489) (lf 15034122336) (lf 9731940489) (lf 9731940489)) (lf 837769598262853778) (lf 119311441666201) (lf 17114816747)) (node (lf 10805829783) (lf 69823216672815) (lf 15101321437) (lf 3326223)) (node (lf 56628540137507) (lf 56630687899719) (lf 128108608659625) (lf 15436144742)) (node (lf 103915460059301) (lf 1695943) (lf 132507192090799) (lf 138550679928886))))) (node (node (node (node (node (lf 1204357) (lf 12482895930) (lf 1204357) (lf 1204357)) (lf 8707709974640019669132) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 14027071633) (lf 17047388286) (lf 14027071633) (lf 14027071633)) (lf 30239992635415) (lf 1008925627905638600) (lf 2072701)) (node (lf 14966579355) (lf 106115691405495) (lf 8302034753247350751392) (lf 3244315)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 132506789388457) (lf 11543969836))) (node (node (node (lf 1237127) (lf 123158187999296) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 185823505596499) (lf 1007667)) (node (node (lf 118208171548823) (lf 16108011622) (lf 118208171548823) (lf 118208171548823)) (lf 9076626847213796245654) (lf 16846119067) (lf 69827176546398)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 59930162520133) (lf 3227973)) (node (lf 26391030841380) (lf 8560226109437932765320) (lf 16846266603) (lf 94569274638376))) (node (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849709) (lf 1098999269854716100) (lf 2056371)) (node (lf 7969822190145161576584) (lf 7010609527555859234970) (lf 1135030266232520908) (lf 16980385985)) (node (lf 15235113123) (lf 12953559201) (lf 8707908163813707907236) (lf 3318163)) (node (lf 8560081976655523119240) (lf 1794243) (lf 139104396091627) (lf 100067101294636))) (node (node (node (lf 1433759) (lf 15301640271) (lf 1433759) (lf 1433759)) (lf 450611) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 1302559) (lf 35738356244511) (lf 123710025162911) (lf 3350935)) (node (lf 125905692565667) (lf 125908377215173) (lf 131407143526567) (lf 12214919222)) (node (lf 1053937981860438178) (lf 15906480325) (lf 8855504637150434525356) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 123709085556937) (lf 9372026984762097385646)) (node (node (lf 12013723795) (lf 16107880534) (lf 12013723795) (lf 12013723795)) (lf 30239925518358) (lf 8255152219) (lf 68727664902236)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 6778806307) (lf 3227943)) (node (lf 127005875314855) (lf 44535120453701) (lf 1080992019110232232) (lf 1597592))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 14698602707) (lf 67076786634802)) (node (node (lf 118209782210711) (lf 17047617662) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719513) (lf 6510321755) (lf 17114816751)) (node (lf 1335331) (lf 35738356162593) (lf 59380406698052) (lf 3342663)) (node (lf 97318121824421) (lf 647245) (lf 15772442795) (lf 13087604776))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 47834326425623) (lf 9224480056518695862450)) (node (lf 102815008776339) (lf 9224218816401005428890) (lf 53332690034719) (lf 139654889996480)) (node (lf 2751766563) (lf 12953460897) (lf 1892455) (lf 3162479)) (node (lf 1400875) (lf 1679437) (lf 139104127639725) (lf 109962706092076))) (node (node (node (lf 1187857) (lf 1966159) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 6510288983) (lf 8523833451)) (node (lf 6375612447) (lf 69823350956087) (lf 9371954918371161129118) (lf 3326217)) (node (lf 125905692565637) (lf 117111747289221) (lf 9076870068535266394278) (lf 13422878792)) (node (lf 1417261) (lf 15906480269) (lf 1957999) (lf 13893025846)))) (node (node (node (node (lf 873787397950718084) (lf 138550948364346) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 123709085524113) (lf 16175194321)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 135802102669463) (lf 14967087323) (lf 16980598973)) (node (lf 53330676293663) (lf 140200686117023) (lf 15504023779) (lf 3178801)) (node (lf 127005875364007) (lf 396356904081195016) (lf 7315742819) (lf 1736856))) (node (node (node (lf 110510650499205) (lf 1736899) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622125) (lf 119311307530437) (lf 2007251)) (node (lf 101715094462601) (lf 105565532897432) (lf 8389402717) (lf 17114833137)) (node (lf 3422871587) (lf 35738289045536) (lf 59380406452260) (lf 3293515)) (node (lf 101716168335497) (lf 876635) (lf 59930565189677) (lf 14228455464))) (node (node (node (lf 647199) (lf 138551887888456) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 396364601467912214) (lf 17114783975)) (node (lf 119857371898002) (lf 139100906021037) (lf 69825364451415) (lf 3187075)) (node (lf 6778298403) (lf 1728707) (lf 60480052543558) (lf 3309935)) (node (lf 102816082665643) (lf 5436448781) (lf 139104396091597) (lf 117659287601196))) (node (node (node (lf 3288604689) (lf 17046683727) (lf 3288604689) (lf 3288604689)) (lf 12282388627) (lf 119311441764553) (lf 16980599019)) (node (lf 6375596055) (lf 69823216705591) (lf 436900847076114464) (lf 3244303)) (node (lf 30239724216359) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 14362402902)) (node (lf 59926672416805) (lf 778319) (lf 13503584176538449985582) (lf 125356540198966)))) (node (node (node (node (lf 13221601413) (lf 12885549120) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 8265082710607389065360) (lf 16175145169)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 135801968320663) (lf 14967070931) (lf 2089087)) (node (lf 53330676293649) (lf 140200551866543) (lf 15504007331) (lf 3277119)) (node (lf 1384489) (lf 110514274869385) (lf 8255299691) (lf 15436284006))) (node (node (node (lf 92919001391241) (lf 15436636262) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 990910679573217476) (lf 2023635)) (node (lf 828750302635278472) (lf 549473243359494170) (lf 123709890928845) (lf 17114734785)) (node (lf 15235063971) (lf 12953575601) (lf 130307766132933) (lf 3244369)) (node (lf 128104984289445) (lf 1794253) (lf 59930162339885) (lf 126455112319016))) (node (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 761883) (lf 138551351550124) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 6778363941) (lf 178125984563269) (lf 495452590436827174) (lf 3219847)) (node (lf 102816082649251) (lf 7315496973) (lf 139104127590573) (lf 16107536428))) (node (node (node (lf 10805715081) (lf 15302557796) (lf 10805715081) (lf 10805715081)) (lf 417829) (lf 123709622493385) (lf 17114816731)) (node (lf 12819112095) (lf 69823216672799) (lf 15101321433) (lf 3211543)) (node (lf 10846928735012546469922) (lf 1468220762757857351) (lf 132506789404873) (lf 1966215)) (node (lf 6936768500368374268044) (lf 1827023) (lf 140203907735783) (lf 139650191573046))))) (node (node (node (node (node (lf 1335429) (lf 13893058618) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 53331750363153) (lf 9372026984762366017742)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 34638307581975) (lf 1794139) (lf 68727664902236)) (node (lf 12819095703) (lf 106115691405487) (lf 1859683) (lf 3277083)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 128108474212521) (lf 12215058486))) (node (node (node (lf 1368199) (lf 125357211287616) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 14430150867) (lf 811091)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 69827176546366)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 59930162520101) (lf 3342661)) (node (lf 22542538801160) (lf 8560262138234951729288) (lf 15906726059) (lf 100066832859176))) (node (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 1761367) (lf 1859795)) (node (lf 972878685320454280) (lf 9224227824150620029098) (lf 1826911) (lf 16175079617)) (node (lf 8338730055520019054755) (lf 106115288670369) (lf 9003056068993060733092) (lf 3228003)) (node (lf 8560118005452542083208) (lf 1925315) (lf 132507057873069) (lf 102266124582956))) (node (node (node (lf 1695903) (lf 15302516836) (lf 1695903) (lf 1695903)) (lf 483379) (lf 9076798001593970114710) (lf 8389615723)) (node (lf 2214846491) (lf 69823350956091) (lf 140202699612375) (lf 3178761)) (node (lf 95119098552453) (lf 117111478853765) (lf 127008828350631) (lf 12483354682)) (node (lf 1053944579064430763) (lf 13758931085) (lf 9298240007368015970476) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 34088551759894) (lf 6241869851) (lf 8389492828)) (node (lf 1318945) (lf 106115691372703) (lf 7181492323) (lf 3309863)) (node (lf 100617059360931) (lf 40136939708425) (lf 1080992018976014504) (lf 13423018056))) (node (node (node (lf 145138219352073) (lf 139650862661696) (lf 145138219352073) (lf 145138219352073)) (lf 16040583343) (lf 14430134419) (lf 2023669)) (node (node (lf 7896026205551422750854) (lf 139654889193596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 8389369947) (lf 17114718399)) (node (lf 2617548835) (lf 4362584112) (lf 59380406698020) (lf 3162443)) (node (lf 92919941079177) (lf 876621) (lf 9224444023324234498218) (lf 109962437656616))) (node (node (node (lf 112711552868493) (lf 125357748158536) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 52232641372183) (lf 16980549861)) (node (lf 120407194820755) (lf 9224227823600260169882) (lf 69825498701911) (lf 139654084690112)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 61029808365639) (lf 3211631)) (node (lf 32438613270563) (lf 5436448837) (lf 139104396091621) (lf 11543371820))) (node (node (node (lf 2214731785) (lf 1966287) (lf 2214731785) (lf 2214731785)) (lf 3959840803) (lf 5973401673) (lf 8523833435)) (node (lf 4228112411) (lf 69823350956079) (lf 1843297) (lf 3178765)) (node (lf 774711505958748292) (lf 125907840311429) (lf 8781695141208057757862) (lf 1105999)) (node (lf 59926672416811) (lf 1695823) (lf 69826438324327) (lf 14228570166)))) (node (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 132505178546321) (lf 16175177961)) (node (node (lf 47832447049751) (lf 16107962464) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841239) (lf 14832853203) (lf 16980484285)) (node (lf 4362346513) (lf 105015911309487) (lf 15772459235) (lf 3244337)) (node (lf 6715398561535624495238) (lf 396360752573235208) (lf 8255283307) (lf 14362542166))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 121510330785989) (lf 2007219)) (node (lf 119307280507017) (lf 105565532782744) (lf 8389369933) (lf 17114833121)) (node (lf 11208532131) (lf 4362469408) (lf 130307766132963) (lf 3342667)) (node (lf 128105521160359) (lf 1486246157188972620) (lf 68726792478765) (lf 117659019165736))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 423386749323493398) (lf 17114783959)) (node (lf 119859250970779) (lf 139101174472877) (lf 52232909938719) (lf 3195139)) (node (lf 3020234789) (lf 1859779) (lf 60480052543526) (lf 3342703)) (node (lf 102815948431523) (lf 6241755205) (lf 139104396091565) (lf 123156845821996))) (node (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 12550824099) (lf 119311441764505) (lf 16980599003)) (node (lf 6375858207) (lf 69823216705583) (lf 436900846807679008) (lf 3260687)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 132506789404901) (lf 15033491552)) (node (lf 216197523944275980) (lf 909391) (lf 132507192090855) (lf 126456051843126)))) (node (node (node (node (lf 13221798021) (lf 13893107776) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 16107995236) (lf 100615582834835) (lf 100615582834835)) (lf 7010591510958326464662) (lf 16846151899) (lf 69827243663455)) (node (lf 106113677910169) (lf 140200551866527) (lf 15772442787) (lf 3326271)) (node (lf 26940786663461) (lf 128106595131529) (lf 7449960491) (lf 1966232))) (node (node (node (lf 110511187435657) (lf 1966275) (lf 110511187435657) (lf 110511187435657)) (lf 11215841098488869093392) (lf 1098999269854716114) (lf 2023603)) (node (lf 972865490711134344) (lf 549471593488007194) (lf 139103322218709) (lf 17114603713)) (node (lf 11476983971) (lf 12953575585) (lf 130307497435301) (lf 3227987)) (node (lf 128104447385737) (lf 1925325) (lf 68726792233005) (lf 16107503656))) (node (node (node (lf 1433745) (lf 14362992726) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 270349) (lf 1564735) (lf 123710025195735) (lf 3260675)) (node (lf 10773348923201055662114) (lf 178127595208773) (lf 131407277777123) (lf 1245319)) (node (lf 129205167055019) (lf 14027432133) (lf 130307497500845) (lf 138550008840236))) (node (node (node (lf 11879456905) (lf 15436775526) (lf 11879456905) (lf 11879456905)) (lf 409636) (lf 123709622493337) (lf 17114816699)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 15101321377) (lf 3227927)) (node (lf 10847144907794660253730) (lf 1468229558850879559) (lf 132506789404841) (lf 16912539772)) (node (lf 8707709976289488486564) (lf 1958095) (lf 132507192058031) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183a1c3c353070d288e1148a22820b0ff40824a6d8cb60e0c2b546f78dee0162535c09b0daf000436b86fc94d3196433f86b28443131c359408381060882533c519028d2996314852e8da702ac15142578002057c369875b0e11091612b824500d5298e0b8828c94c3075c1634a5f8d020b1a218c09d0862024a0ecc1d9028d1cc61db85f30e621d743a74a5d807a031a52dc65f015a0a8a52cc025004602f252bc0a708bd2956463806b04e20094013829e918f201c4634a5384e2294634081db058d1a36332868c949f056c44f4a4d8ba61512525c1410c99292626c84d51209291e28a865b0ae911962e981690a890ca602f805d0651117e22f863d08c9291601580be8def1d4c37b4a43850e1152165c44f0ab10b161658645058929060ad87d8893709944de44998932126c1644a3f901a205c267880a86ef0d441bb4a3d84ca237a51dc0a108c1256615182a10146256224bc497092a117251cc30f061a01aa51bc15d02ae1eea51ac26511d1249612c892486470c84191806a9467029c062454b807a02222a2c54b0c661512518c5bb113d28be0c586050ad928b64bd88e89457160c2a049b1807626c2514c6650d15289e28a8a10918f1d9c03548018cfe20044634a25812a131c2304a238b560792510c1d7028d287e12e80410391287621184c908a1286e33286a894330d7450bc723142b1d6c36980008e4b1d643924a13812a1152375c7590dd5284632a85fd0ad524c61558930941f118c232842d09d90fae1f58050941b19ac505c4b50d151cde39b83b69413109c2204a078b621a6a502c2650519280e31e843a94030a8c0da82a893ff109c23a843e93fb12ec25349fb880e0e5a495c2a5054608ac49544458c96110221ec43d0c6a11124fcc149038127de31c82a093eb143c28888ce93e70dec2ac49f184a6090c03546f38de601624afc5090aa9235e33988770cea210c44288d712be190c318836b088527be11c833693db190c318844293d7102402c87390eb61bc24f4c0a10125279e0c682a093cb046c19b49e387ce15224f0c5770a85277e05582a48e671ccc1db49dd814e118a4edc1710349276605382a293af0b7c15049d5814e0abc15149d38af6150a4e8c0b10381273e0c282a0939b0dac2a442f382ea0bcc14449cb844a04fc0f549c986d2151a4e3c6210a5d271616a81db0409270e13388e8933714542bd899a938326a40b581c70a86151c1f2801906e523be09088ee937f029c15249bd82f20a224ddc57b038526e629786210d1126de08080d4936b05e40d349ad897626b24d9c271060a0b2238ec49b01a90c0e02c83030dee1d4c38e49b182d6071a4d7c36b087526b62148442935714541b285790a8d26a6329816b06e2151a4d3c5f70a3615aa4d2c4df085a11724d1c0a300d526860878330933f0bb4197499d885210ea4cdc1630a852666124806a932f170c4cac5170a81264e01c8367074d1cbe2fe818d0ad91b5636a872f076d2646284852e8daf1d7436b498f871216041c2498d85921284359498b8cca1a224c4c5a10c1608bc11482c6930f164c2cd852c820b041425084ec80e70e540398390930b14242ab49838ce20aea4c0c6250d5125fe17a828a92fb17bc352497b8c4a1a2a4b7c1d512dd25e6254844292ef0d942a049758c821a6a4b9c5190a8525c639883b692df0c5c163496d8cb20a8a18fc31d063e01aa4b5c2f5105d25a633c867f115d24ce183893292cf133c354496586360a8a4b1c189062e0a7a4b0c647087d257e33a8677079525760e481370395256e18282a292b30624035495784a205a40e5495582c6071a4a9c5150a8125462ee8542929f173c2a1494d8cb20c8c151494b831a071a4a4c3830cb6118a4a3c6650b761a224a2c66b0d15250e15189418c720b2249fc65306ca151a49ec18504e60a9249dc185038124e62848530926f00541a88353074d24d60fe81ff07da0142499c30900d524c60c4892992520c34497c63f054d24b60c28273053d0886110892b81fa01aa494c30d053d249e123818903912496123806a924710a421f4921824e02fa48fc653123b191c220491b870615c248cc919049a094441549198f92096c3ee49178902030a41ac8350029245620983a892271dcc42d806a922310ac049490f90021d9c00a490d8d6e2092485c7af109e16144294909820a0352483c2f50d51241602c83b70de61d74398490386b21102480c4bf087d23fe21384628093012410348fd823613ca47dc5150af615b247cc42708c123de0bc855691eb109c22e48f38b621a22478c42b087d23be092806a8df7108431646e580b21b9437d48ed896a13ca475c14904fd23a60ab827e91cf057413f48e5827e066a471c5d30a852386132828891bf056c13f40db857a1a2c06d83308dbb10c432646db80021b7436d48dd84ce09fa46dc26504fd2366216846691af12ec26083ca91ab0b7c469c11b066123461588123007a02f2467c3b70e6e1b8e00086e50dc5233633586889197016411f86f10eb61c52464c0590de61b6636c86d70001231e33d867d079523162bf818d0391230e09c81e5078f0f1c00a48c18c520a2245fc09709a20bac45ec4530c560a2a45dc4ad099213ca45cc8b908da11c442548b9910e11bc42648b788da1e5a45ac87908da21ea459c365087522c63f8846d0fe5) (q (ReplayFast.packedGroup 6 0x26a59dc10f018d2ce61128b3894c309dc5304b39827e07924ccc25d13312cde13282ed0515256e138895a966b192c599c637087d2cc604680ae965f20f41f18a9693470ab451c82a1054606544d14b2d8846233a595c65f014e23fa594c1e1028d2c9e139827506a12c9639984d70dc109b613686d89647194c1b2891d0a8d2c8632b847f163f138c47a491d8c66247258ec4cf0d492b062288ac10d492c6e2dd8aba963308b40cb4b178b3618b258ac6350a8103d607480f509e5039e172833101ce0af2589c2110e610bce13582f29623189c2ac4b0f846e0bbc1974b0d8afa2c2e32e851d032615b2584c21b12092c1e3798b05829a1b623a5c26b13790ede2e083b70e952c0e44f88930d76228a580c1330c5925b6188896c95ff0fc41fa84f0829f14340a74afd8a2a15e42a14afb885a19320a5c14b02e6069257cc5190a912bde4398013001200443d6483590b620d22eacaf30ba92bd62eb85e1154d2bce2e785db154f21bc0098009002200522eac89f10ce17540098009154d2b8e2eb8ae295e31f742e787d895df0bf417d86f295db29c4399414f829e14ba575c26705792ba635c86c511352436486882e95cf2b9445686c111352b9635b86b5112d2b8e2ee889e95c30d541ab864c95bf0fc41fa84f695bb1b1456dc6c3112d2b66360886c95af08dc171832e95ab2b4c41786b510552b4e35c86c311592b462ee864f0d3503b607580ed0d512b3e1fb83f50d492b1e33884d3158d25d64ba854895971ecc5654acd85ce1aa2565c009002600443a24ac9881213da563c2f90d5128ae1b18a2a958b0d8c2bc8540958719d42e4869a906b002441a4aa5903e2a92520c157148102b6056846295830de42f6856a957f0bbc17886e08dab102436a8738957b19c41738966957705642974ab98b42182255bc7ed00260024008875c815b02b4276845c956b19c44b34ab392ce1fc2555c40708062aaa1bfc6e10e560dfa558c179155f14242ac4a9d80122a72556c1030216129a555c4cb09a62412554c7d10fba1754550c00915412a9e008874c954b004c00880090eb52a8e01688c88e27167c0e8c0010e260742550c01100261d0254fc239065d2a760098011121d20d600988349537151c2a183e506e52a66080808b015d2a5e3188643087d2a5643088c8836b05c41468095017e06d40604a938c06146c2d749618c662582548c573012a02fa547c6b10a092a0e21484e115052a36127824114a92a2e13881d702c206140a3863b054a0a84051831700d600f412781c0950f027c42180bd12c600f40354243860a0b441568a89069e090c4f880a3150d2a2612682b1069d2a1e138829f054618e432e82c703ae0662528c27914a2004253fca7f10c52a1645b879895071a0c2534a81913611b44484a7f88da217a53ec78f08de1e5a53dc79908e21e3a53cc45f08c2196c1c34a778ca6145c3264a7584f209dc1e24a73807e105c04448b38ca622ca538c2690db529be1f483e5088527f634188370591263e138831b0cfe0b1a4b8c0330111250631f894091cb194c2a4484384f210ac04e80cd012521063478689095e12dc3338732907f09dc166483d8c62190c220483b818e02f423b80ae907318dc32584428ae70994145456f8ade18ec2b9483781a60f1241ac0110ee520ce16f830b10ee20c62678a1a90330d442214709803a01420afca150db61c2439985b902bd00563be80148f971ddc3e547ad8efe1eb23c6c75f0f191d763b2875c8eb71da43ad47738ee620d23acc7750eb11d4e3bd87528e9b1de43a647478f021d1a3a2c7610e891d063b187408e7f1db439f47e78cee27f23b8c3fb131d0f2e3b883ca8e431dbc390435380520d4a3b5c02711c90e261fd8388870b0fec1c2438787f60e1a1c0c3f307010dfe1f9837e86fb0fcc1be43cb8ed60f2a009c0130795002600483ca802300441e54015907e00523e5c83900291eb642080148f1b1e3400a475d8fce00523adc81900291d6641b80148ea720f400a474d907600523a3c84300291d163d680148e831f2c00a473f90620052390c83300290f161e2801486a70d4c00a435586aa00521ddc3bb00290d461a8801486af0d5c00a471f8e421c7a388c7210e211c0e39087028ddb1c8437643b78e8a0eda02cc74500b100063a280008dbf1d4c36f45138eb2144a212c75908491c363ac870c8dff1d6437f472b8eb21caa39ac75d12e11bc63ad86f08df31d6c3a645138e8e144a212c73f08491bd63a08424876f1cd41db40598df20162378c6f100b11b8637a805880031b8400046df8dbe00024acc2af12b1270600489c08e630fdc398498987fe26224c6c6831319250e1388942943f162450f4a2f8caa28ba4fec42913f9264e2408992938b17344e2498f86a6263a4b7c27112dd258e138896292ff09ac4bf49578b0a255a493c2ab124d17d61fb85f488130fc420445f387ee17ca26ec3f509b9136e1fa84da88170fc42054a69863629a24d5c653135526b632889ac86e70d441b940478046011a022c023008910761fc841c883f0fe420f441b87f2106a057c025015d239611288e48333009c0cc460987fe18220cbc027032d066e013819a89db0ff4276437586a20dd2303c3ff0c0d182e1ff860a8c1b0ffc306452186ae1482275c3fd09d50e261a98388870b0d4c1c2460f87fe) (ReplayFast.packedGroup 6 0x2bee33c868315ed278e33e865715f50fb61f689e297b7004c5ed4bdd8f8a055c3d34bdb802200241e5827b15c12f6633385b30d112f5e0ae8b84978f12b426584f2854f03dc17f4247856209641238a3900d6028c1534917813e245a4d1c0a70cbe11dc47f400180021ffc4d188011029268e40980010ffe268c5e3880c97ab05540af4bc7896a1a2c33286bd102d268e40289a3102a2e0c0aa86db108216e42d98733173312bc5cc4b8384fe1894134897b0db61a2425784b717052a460ae8a8d8b7609fc31286889347000436287fe92971ffc400c6c310251d9e32e89a28a530d6421e438192f609fa000c809000214a40a4815b02aa1ea41c088110b021e2424080430a1a1f8c13286db0ece203408d850d0fc6201c4028b4106620cdc16f82ed05d208cc40b86e1038a1954036818b036a231c40980ff0bfa200435947678a5205240ad87a90702204400085810f12010c28687e302ba1f1c240876713422a42286c2af12950e06294815d0f8e056c3d48155029200041c08805178e203428687670f111436286832e8ecf010c23e88070ece0b7c5ea87e3055e2f5c0e08241151a23bc5df4bd7855e201c3b3818911de031a5eac2ed102e1aec4094bc78a52056c3d481550292000408d833704661e240218bc708da202c5e787e304ca2d0436f87010136204c146858902e207125e7c04309020abc05380c2978f010c08d833704660cc41078bc7179e16244094bcf900a072c15787e3168223225e3c0430466046c03c881309f2162425a81cb17aa20525dfc2af014603125c5c2af11892d9606380fb01851c5e157818d0392031c06180fb133114a6000838b070209fc1348a150e4614c4297817f87b20d72000c381100600040bf84710a5105fe38b800110060e0413f85310a5e09a41ac835b0db620243c48625100a05fc406811b06622cac25484b5095a10f440a873308ee164c4058813163a2f1a595c20f09f213cc03c80f70dc11c5e000838113ca14a6406827f0a620d64404878902ff11fc21e84a9097e25ec40a400190060e043b3815b02aa05fc2a68387101200044f2880d100a0cdc1978111022e1e2423f85290fc62cac405837b0aaa156410d817d0e1f1c3437045298db60cdc1978111022e149617486e0800320240aa838100022014234846f08e2202c406878916562c843f1881705da1432000c80902aa201400086db0f121c64292807900e20e641cb83590a560dec4058b6508ee11043288841102914961c08393179114361988111022e23241c9c211041a155a0bfc15b0f5205540a4880510220e4c119827d00021b7c36d86d90f121c3c380817f0662044408b86f3041a204c470857f0fc6063415781c282ff20443d4820f02fe143432a865d177e205a286c20f05be1e2440182330292201428687e305da0bac14688170dc2026c03c807108de204c1cc852b10821ad440a450d831a0abc15382a10382027c1398037121d0e4e1c9881502b605740aa88050db60cdc42080e10b662e640af439393ca20340aa8805066e045c19786db157e2f3a1c0c6290a12143438b852510062f4c13f85290db21ca43748381005e045c038833687030e641c9846f0701149628488110a4a16045e987a88a4b149440a862910262e2c406811b17a61ea4198833704fe08cc0a487890086072c5eac2af0fc60bb45e34bd38c52237a5c5c8130a4a1b0440a47178a4a1c5c40a45258c421a242928b8a8e2f14343148bd302360cdc03c86db066209fc38b820f17912f4e40986c110192e2e314827f0a4e2e2a5e8c1550db12f3e35b8816979b09fc31485309793056c5e44bcb82aa1b6a5e4c15d047d2f1e35a8816978b15dc28a8bc38c9e15025e0c5f70a3615b25dfc2ed0fc52ef628388e4944f15dc5134b8b97161a225ddc383165525de329897697472edc5dd868b0d1e199c2df8ba2977712ac2588b9097732c442284bb585d20bac37286f10e2a2ed425584b10e6e08fc5dbc6670b6e1a225dac6f10e2a1a2c34786670cd224142df823e97671ccc09786da976317bc4824baf896224125d6c37b08ad05ce0ba817311912eae5c3868a86e70f7c1b94ba985da2382597c265165e0cba5d3c571174b05c44704ba397322e425d0c593119d2e7e3328a0a973b18f42204b9b89562e66334868a972f1a2c34483db172b12ac3994b2f8512067c13f4801965e2002522c10f14892e4e087834e97230cbc19b8b4105d204744824b8f847a2e3608e8336899313442648904971718842964b8986f611525c3c4a9087d2e16532827e970716cc3994b81810a0e8a5bfc36508792df617782f112092dee0b8855a96f329c455f4b6d96da1f1a37fc6ff013114d60ad853496ef131c47a4b7589521a2a5b9c6f70e0202625b8c4cf09a20c0a5b7c3590a592db60b2816d121d2406328890094b7117c2318a0f0c96042c52d4b5596aa15025b4c66d16d12dae213843a96d319bc4824b6780560e5a5b2c42710112d8e28d864c96c3110400c80c296bf13b45aec4bb087d2d6e1b3844096b3189c2aa4b5782b626425aac01f06e52d4e08d84f496a30dec2aa4abb957618a44744b4f899e13c25a6c16502da0f1a5a5c5150ae12d2604a84c714f12d1e221853f0d35253e2c2894e968b12042204b4381aa0b3a5a0c2eb167f04541984b3d851a0a2436f80f30e02))) (q (ReplayFast.packedGroup 6 0xfec1ff8c6d10ce2d5c35e86c70d8621dc431887318e621ac0ad80670cba15ac283852e80cf17ac0b8819d07f60f04034806707860ee41ff87ed032e317c007814302822a742b586390cb62d0c419885e98e7219c0ad899110cd2d5e1938c6d10ce06742d8886f07f60f040348c7315e6310c63f887716ae21ac50885eb0a3a065c63d868898ff21bc1e0832718da31cc5798c75188531ce40f88670b621f440ac8239132221ac4ed85ea98db0c9c2d8886f0782174c57487d110e631cc40f8c6d04720fbc35d88630d1231ec5d187ec98fb09a44644c7b87820f0c1fe83b907fe19ac3328a9d14d221da193c86f064e174c43383c115e6310c2d88c6d07de1aec43186890d1e2f64312866909622ebe13f85e98e6e055437143278f6616c443783ef07820f0c1fe83b907fe1f442f48171175e207c193887313161a245db868f10ee19ac33486bb153a218c53484b10fda2e44470869184762ed2193c86f0bd22ebc3e8835d0b620f041e185d50d6a1a4434b8171064e06340ae899110d50c9e43b881f078201a403383c307721fb419382ed0512098c13582c7153931de11d8904975f1af443b86c318ea21ca2f4c7d110de31dc2f44b7185be0b845b886b28bd31f4443985e9103e16c41e083c307fa0ee41ff898b0d1221dc3358a9d14d22ebc3f64c7790de31ec43583c1078631dc2ea4c6f8ca2216a1aec86f07820f0c1ae8af31552175459c85b118fa185c2f58c6f10d531f663b886b18f715fc2f54c778b62201e0ae899086bb16c443783fd07fe21cc403835d0fa217a440f8baf0fda29a46364baf87de31dc11a823b13161a3c3448bb710ee19a435d886316822eba63bc99f18ee21da63cc2df065d31de1f786bb1746218a2f4c5b118e50d762f4835d10dd31ce35e8c6c86bb174c433850910e616c41f7852d0d1e1a245ec83d70cd21ccc392835d07de26e4296868917b205543348c148bd321bc4358c73100e219c43985e907fe0ff4534887718eb16c44c54c738786174c2bb8b390bd517a63f6887310d621bc40385b10bd21ecc2bf8c6d0bd605c41fe83ff0cfe195435982df0d12189414445e987860ee429185e910de201c0eb886b00d206740cb86170bd531c625a8862900f201c4394c5f84d6317a403c8070cd623ca637cb570f6531b64c5887698d708bc3064c699822308c0354c6782b62272512ca250d513196111860a98c7285437346d78dae0262527ca4f0f7d27360b285df139931862e585df00252ace55987f293f700b44fd4c5f85ea0a2262ec4bb09822ada5bcc337066209fc11e8b7898b70dc441c41f184ce0afc13f81f10d1120fe0f0883e98b31b6c2df873298af1aa410d86a498ab01643aa483f8d0220fa629c5c30a8531460ea81fc94bf169c52f4a3b885e28ea627cc110542051c1138324989b053436d4c4b8ba2170c57b4c49855a0a8a623c9811379311605387a0988717642e38af69883076c2e385f70b5d2c563238b14987f194c48e8540987b25dc61dc3650902247260fc15d0fc12a1e0058a86938300344e040d38016034a594c51f16512dc633f867b0cfa2a722f5c3fb07fe15ba2f1c5e3077e17aa595cadf16551c5e2bf871695570fd45554b4787ea2dc2264c3f509912c963278b4695170fd45924a4987ea2922543c2af150d25d632789748153002c05440ad8cbe02b24e0c2af151524ae604892a936326c44e0492f8af624ba069c68301a5265632989948077161c01d4bf58b0e2fd2603c659180d277632f89dc93c314544f0494f8c9e253a594c27716512b1628a8ac4945717445154a8389722a0a4f4c42f13d12aa65798aa893bf197c4ef4bc58cbe307a57ac5cf17892b0e3278ac295e7173457a4ae98b922bca486cae912192bc65718af0952719ec5494aa18fa22a8254ec80715392bee3408afa8e130f9c384477180521dc21c4c02907110e1e014838685c70cbc19b82e3023a1b824fec877001227f261cc13f033130de31685570b3a17d261ac1d5058d30ce08780c0953718bc31d8a9a98632d940574c2f80fa011a616c2e106610f761ee80e2960b2c1413f4c2b829a08f44644beb86ca11024fec877002600443a34101859e04045a140d381a609e40078005079227f45f582cc96b32d6422a4c298c7618bc2a14c27831a19745a54c25860a09c415049b18b0e26c24cac3650b0e26524bac3710a9225d428b84bb098200225a5c57b16950e160148384808b2f8402281c6984709c40c483170541308628e81870ad9307e21780ab08cd3076203811d09f1306e20384f6983314244f94c17880e0e6260ac35b119d304e26789670c461142608c2a5020e0a82607c6650d493036254868e9817110421f83e306e930260128027054909860e18be104c1301e0c483210541301631085589807070c00b81c89803093c0198bff82ce072a4e7c273139d2ff6323844297f72c4422a403b80760da41d24bf982a21b6a5fbc2ef0be21a9a5fac03b17e705ac0e54bf185ea2ad25f7c27304ea1d6a5f6c6e50b6616e439b4beb844e0792054c275147201ac05482a297d3010c0e5432d823a0cb415d8131041623225f3c27303260a925f2c1dd028d0b0e161820697c709cc1a94be1838601fc0e349df84ea277a497c51502d6058c1a98570853f24bc14f4bdf86f6133c2aa86210d49240621384731201) (q (ReplayFast.packedGroup 6 0x9d421780ab16e2024a5b1c67516c52c9657a85cf087227845928ac3194132ce28e8cb299c70abc053847713460e1c02180c299c30e54039802e994b029c23b89a316c20d4a2ccc6370c920634652859899bf268c3da4cdd898232f266dc0a708ee030266ccb75088532f600480131979335e23b882099ab11dc43d4cd38cf619f40094cc78ca6331a494c2ad198606544944083855e06340418b4b17c60a92668c4771109333e157818d053d33360c682469997063412381c8999319f427386b2998f0dc42204cc586e205b44724cc38246047c0354cc1814e256a65fc1510db12546327816912a132f6008878c9977030406380a5007a01aa549c1db152532e601e8125018d32de4cc88c4996b19f46434cb3832615c2658cc09064625624aac18512a932be02f812a995b29dc6434a17942e0d7a655c87908d62122654c031018d329e01f806a810700dc157818d053e0a9464d8083017932962bd89b0994700dc0614b138b262c4a650c677190d1dc62ba87710ad9327e2bf85fd0add32762e48548993719240c6857118062f8a64cc67b14ed0e6e21f839b0885325e2bd8515135216643264c8b8982322a64ac31b04e20aa22ccc18d17c62d2a15fc599057d324e0c4806a9237321c2a340ad815a246a648c4c1097627f25f1c27517c5323e0088014991b002400880130eb1322e008800900261f2a4bcc97912893226004816e990f0dc41b583cb190b004400983509907004400980090ea532061b585df0a8931fe1b3835092cb09c44b24c7d90fe21e44408383144d31ee1b3843c98f319fc138864c98e70094013829e98e305c416f829e98df04dc0cb4c6d8bfa15b2634ca3714821e92630c647086e1522620c2790f9530de595833091c705a428a88e2953b109c54e406780ce31a2492c06712492f6e0338c6092eb019c4ba424780ce091a5d1c06717b502a603380a894b7019c52d471780ce1c5a3b3c0670ecd266603389988013019c004401180ce0042528c06714a12a1e0338a8693e3019c4f849c180ce2702009c0670025090e03382429473019c51c408380ce020a191c06706450c7e033831e92b3019c4ac4a5580ce2952122c067048924ae033892a941f019c50748ef80ce23ba499c067126501ae033806a971b14542e9897696e30414230453386da10f2294c5290a652bb649789ba940f281c296449f893e1932551c51b0d02310254ec475116529fe329843e93b32bc43ef85d3115527563e98ad110f90f4627983d109ed21de2eb869a90e70b9c198486f812a21ae13882a4815b191c1c1847511ea02b424a896090cf0b5434d486385c20cba024c04901c5216e32f827113a91cae395837c908f12a4346481f8292236a3f6c15511911f461bd84508f6704bc4644793989a1c3e538827e87ff052446e43fd896e1a3a1fdc11909ed0606387818087f312a451443b988560d5212ac13f032d01a604a845680cf1e4c1fd83ff07f2019c43780690c3e095436386bb077211fc42d43b990e621dc40f823307f20ff451483370952043c282425587f621cc1ff83f900ce21bc034861f108e1fb412a83b9103e096c3d987d110c60fbe25a8a2c87731f44431823307de2e8a12ac86f00d2019c1fc83ff0c3e0fec42387ed04660954128881f0d9a1ecc19783b9147a236c433814918510ee61fe83b907fe2dc242fc09f0549211e4398c7b1416218a1fdc06910de0ffc1fc80670d86207c360861f10c60f0e11989e4864f197c4ec4069864e21cc03486c110dd050617088d280d30504193887310de218c42380690fda1ad443b83c185da234a034c87307f60f04034879287830f0c1e083b910de218c35a887710d62a7442f82d50cf2019c2548c6f0d35217e431885f099e29fc47e4a6580f22412435c3ef065b099c56388dd05ce19c4197832d0661211e0a0886f0fa2218c1f783c107860ff41dc83ff108e1fb4435886702ba09fc46e862514ca2a742de85b514d221dc538873309961aa455f899f84762e32435c3ef0b0a1ecc0ab88e9047227bc19781a5023a045410b8c7c908f099446d88e902ba31b2193c14110de21ac3e8884710c62a444338585064e1eca423c86f07de30dc548887710ce16142c187b3108e2c3c0ab88e9047209a419781ab05e22a8a435c14103da21ac4cf8aec98db219c2c287b2933f216c61b88771316267c3f684ef03da2e641ed866510de0fbc638827f14e21d0c399859318da1a9c35282f109b531c61ed886f07f60fbc3c989a310be31b45a1c5e9076d2bb60a081ed18e221ae639886310de0ff41ff868f0d1628a44bd86630c4619a43338c7b10ee09fc3f68b4115da0b7c17486b30caa195c435885f14fe2d0c143817908aa1ecc1bd8589108d2bb61f788e115da04bc0af4c73986e28a443b499f87de30dc43b866505da267c35486a7131628a4198859304220f6c24480ed00ea2412636c5950b2616cc43385830aee211c5a8886a986f1aec4374b57846631e25a1c3ef0d1625ec3108623051a156461b844f0eae13cc08e86e495db2d041fd83ef06620cbc4de811d046e21ac4828a270b72219a147c179051d20ce22685588bd7056c5c1435d88ee23d20a0c141103d0c9e1f78a2d11d22edc25584b115d9050643786c710de218c35e86c310ee2e7c43940699346216a033c86f0c2e0c9c1ae85b110de) (ReplayFast.packedGroup 6 0x133c08d8bc7066e0cc427b83d107c625f6177807916d225f4482440983320b6420484cf09960fd415784691a1a222c425811b06620b7c17786a3053e05c42ab850f155613e425989f48813066415782d908d210244348851159a09c408d8c1b066e0f8c1988abf114a0b7c177870f054601640a4863b0e32253c5e4889c881306642348d0d090a102446983e302362f1c17382ef15be13dc1e888031016101c5d88bde881311a415789630812002c5438843021e01ac03687ed86620bc417787e787a22b7c5b486e5178e1a942f78736881309c432882af0502342416f82f105de24b463982a30c7a344c01b80bd021e2b7c27984f707a212a4221835906e20db43f68409025603fc07c87e7066e002403c85910dee1b9439b87010846345604c84528813067403686f10dce1ce40178d0308111fb64258889080e1fb449c4d139032344625488fc9a130abc6848d0f934202f2684c2af12c6008c01b803d00d60c64496873f1a121d62686c4771a17046c439833110120b7c42d4d0986f6304a681c37b072920661aa8818992731cc649829e8d3f188434f8556959b20443388acc848b174c1228206985709c416382a1044a30e20ccc199185620bc4128cf9973e20b2615c19905b233e444d889510c21ee444c866517ee30aa67cc19905b20a042348cf90f8622bc61bc11b096a27943c98c3699f312642348d05090211dc5b18d0307ee33e44344d0387c62e7c2678d0310a934165cf88828dff1bfc55f4cf997be21120ccc2d908d20a040cc881d105e20944148cd71046133c410848110360dec5ef8c1b08ae11442f8862312ce03cc5b94cf38c9e1a6c2e786ce833333cc0cc80a7012a0b642348cf910ea1f0c454889113ca221411e82370902215c3c9837b0dc2134422b4cf98332029c04a82d908d233e43de87b70f6a133c2408bad0f5d33e61408199014e34120ccccf305b211a40cc88750f8622a408d8793066e0cc4442823d046e11dc24086e11122215c26880f317592c2611c89c3153e055c4f781a5022a04740bb8302827f04fc67c419983320b642348d090f7a1ec43db87b50236133c24087af18362f7c1f1833111760f442f78b089a1306641408d059a0a2d8a683c3d10e6d341623484cf066a0bc408d89e515be08f467b4335899e259c60986ab0cda19bc08d833496c7217408d89e506621e4c5b14d03983633da67fc4350fa90cd61f9833507a233fc11b837b0e613406317863919d933fe19a83d109ee08f436a4ca78046329a67dc5cf0b06150a650c8d50545186e30d86190111066623b8199164b09c4677419988ee1ed423b819919de19e465082d51649328632f88d5027f0aa409f82c683330b6423d8477033233ba46cc15b16f106661c38ca10cbe19e446982df055206640328225059e041446c80d499f30aa41638225033108be117877096972e645db89ef0e6e044408b86e485b311a416c82af169620bc4128cd710df208c267818d0cba33f4311867108a621bc3ff4b4b85b22d2c3bb8cfb19aa0e14674889681b3099c33882e710e6036415e4b4b85b233e467d838516961e0467488ac969719740c68cf919f60e145a582af023621cc19882df054209c4000880e99fb133c0c6865d12ce1a9416f85ed054219243b84cfb855e063432e80430b0214340e48149046609fc197826313ad33e6157818d0cba029c4ef8ccf054a2f9c16f832f066208cc0878c9b017a15fc4c3c03700290b6632e846905020b6440e882f0f5620945cf882d0f26208423b84810ca2208c40d84cf183633dc0898ac7178e0f4427b87ff0e6609c433c866d163a259c079845308ae10841c6864d130e14544134cf78f2633d462b86e09837046460d4cf58c4a188c58284530dfa026216cc2d919e7226c678c8610f7233965878c2b8f26290419b833116c708f455f4a418222045c37049eb85aa2b4216cc2d9090211ec1c58469110a0f8c3da8b0f10f22164267811b066e0f4427b823d13d528de25584b10b261cc21f1c2f1167d0dfe1f9837e85b30a0416c846907c621d43e18857115e046c47684b513ca0cc407b8c1d046e283418143e387c612665cf87c087c72e7c08d888310e22de44f788ab0292056c450865313b2278216cc3e309320b640f68a3710ea29043e14a3788d233bc328811b15be21cc3d4800116f2203c57888130292278224cc2d509321f0c21a87e0893312643d887b50f4a194408d8337066208ec55f87bf0e1e05246728a3689332c94328843509312c963e98435823627ba1f1c3e3086a1f0c43b87a8886b10d443a8a41902e275646988dd15ae27941728c2a886b33bc328811b10e60004409880f15ea10d4592487785ce234a1f1c65d04e219e41f187c3023622144f7865109861f8443b88ac87c719e41f184770ca20e14261869b0d9e16c430b86110bae173c2b7856b02e2141c4ea8c690a5e1eea4eac499148208e40d244c38ca212ec260843316c619341e58009002600441ab44998f9e046c5bc814902b631a43ee8af113c10f8e33c88590f6a046c5bc89ef0662056c3e989d505be21f424c8ceb15a20f8c2614cef90b20cb44044ced8d36175c367446789da119a5f3c65d17cd33ae57a86ce99d30abc0c6865d0afe15c432482a5182202dc65b4ce798ae1cc43524ce58b9e2782650c42f0156024c0828bc496e3)))) (q (q (ReplayFast.packedGroup 6 0xabc445885d1172279408d8233065a202c19887ed04e20b7c351895900da00f438c8abe941f21e459284cf19561ec611f809519411266012802700c2018c639886b064901a60348a54866b108422840fd81820a7c43580fc85ff029c52d402182320cd401088290f56126417f8cf90ffe270c3e482670ca209fc0a4815b104e17744f0882a85ff20a467c82710572197440e819905021ec441184cf08da283c3e48a37104e056c3c982ff04fd28de16a86790a2a33cc67584370735283e23684cf0f2623a417fcc690e3618ac4c08c5705fe201607984528f63194432e80a7084e12ac230831916bd12664108335866a008424c87b7099e1ec43e08665131628a451b8c0e8f630cd424c87b708da133c3d8819905022014328811b09ee13cc1f18331066e01e425482ef0dee10fc38084211a29201619a87b489330cd401087bd0f620cb43d484990332046c19887b505be12aa19ac3350236234c19b83e3161e0b9c11e88050acf1e4c37043358042046c0cc83350ace11b456f8ce48acf046c19882df052a0e74255885d19c912ae32e8271014e0aa447f84270ace0e6a1cec85919c90a564348ce48043008408cccf11049008614a87ab004215340cc839d0f9e208c26788210ffe207408c8267105a2514607898b04fe270c25884ab0bde056c1db47cf8cbe029c52d8cd1018633dc1c3439d852a1eac0cc802104e2334441182b9103a0a043e742958d9a0a54677854d033219441ce8a0e91b30d942c183a0852b0664010827119a2236419a87b70f821ec414a48d9833200841388cd111b21ec44be87b691b30084138819919a233bc5b1846d1172217467f8b79023623644444b63804206641388cd116c633d608d8adf12f933be67a8cee99ef00e45f14cf5804206641388cd110f2335642c897c99a3197c05380c3018201f4495402180421eac4108cd10ffe0464506882c958f133c22941198ffe2b1c1338671103a15340cc82810ca20e7441184cf08da2c742f7827f19ee053408c86e3178e341a668c02119f20ae401087ab104220742a68199050219441ce88230f9f11b426787930e3631a462b8967163a0bfc2f78113178e1f3a634c46d099e188c336866f19ea114c39984b301e92de62ee8b710d9d0e76053839c96e3160c61e4acb84d20f6450c402180421b32522c15b11b900860108a45014e283a522c0210a9a06646778651073a283e08d8873100a25f4405439d8cbe23fc213838708c210fc2208495073a13b407f80be873719e4328864c804300843da87b10a9a06644be87b7014e126413886790ca20e6a4bec11b099e11b419b83e3066213dc1e888bb12f90e6e32f8b7111fe109c014838707361184326844106c20d9c24a83570a3e2b2a14ac665099e11b451484b109562fdc60783e30bde241408e8337052301e427b41ab8ca62faa010c1ab014e027c05180b505220a5419a802504e219e4507846d116a22e467f885d0ca20b54530896f02362de4570806b029201341b38020941f02545b184cf08ae114c1f9862308462c742f7879302361f3e1e88732835706ac19ac11b06620cdc11e8b9f10e21e4c55f41ab833206ac1408a0f0f9e0cd423688b51172217408d8b790292056c444888d0b062c8a19ac2d50a9a2d8c267833518e23444680433585be0cd23e7ccff11a61f3c267846d02360bc467b823d066d283e33c854d0cbe291416a896f18e20b7c18c8a0f070e329c4d080be948b1f4c3e7811b11fe19442138b79070e11041b28c68835708e40ab89ef148a06aa657c23d0dc131c633c82d5027f09c409f44098c962f8c4ee42d98e9e17d20ccc409105e226c16c819919a222444548469110a120442b86d708d222a4442848110ae0dec1578095014602dc22a862b0c4e15640b888eb0f0207044cc88ac8daf0dec157828102360cc416f829f02e21564313851108a2115426886d697bf162445640fd81fa32bc1924b7b83120702204c409104a0b6444a8199055e0a045bd8095014e028c05b8bb1110e20942348777033a21341bd84550c4e156444b8171133207040a48aaa96f7225466a8b7b1763120443d4b7b910e11a443082af033a0a04426837b14aa135426c8aab159a0cc4197810f022e02f40158397072a0f3c4fa8559072604bc54a4acd85be1a8c5bd829e955709fc312862904d22fdc2ac8a738db21c2c0be4a6582e23062204c40914ca133c66b882294cb102416c882908d2299404a80a7104620842408bad1035299620482d910520664157846919ae208c410848110360dec52ac4510c46189c3548c710ab128fe0b5894e881310243664a3798ae28da204c199055e0b642348409012a0094053809f014602cc05b8a3f090221e42678453157a188c40486a904e20b7c44085891332072c0e4895d053a1dcc4ac801b14e528fe0ce8469147e0ae433c823f07ea133c445811b13ca08cc19882df0d461c6455f806d047629543ea82d512dd1c663878149038205c42ab85110db508fe532886910a2222c08d833708a60f8c1988c1b0c560bbc55f805904fe1c645fc823e94cb1fb422984570c46108c1f986a90d4a2fdc08d82f10bde0cdc27b83d114c91fb6425811b18361fb251fcaab147e0fd41964aab959a2aac35482e710062eb44054aab8c4619c4229880a88130b64234840908f6120443c887f10b2) (q (ReplayFast.packedGroup 6 0x25416480d501f2030211fc2d505fd05d623684cf12ce22f414788e10d5608fc311866d0cde025c0ba8451080a0fec1bf49a196921aa2165c7ed084e008439587ab0fca159c16582df05ea1ffc4c2c651087e12ec26089850cf2331c46d81570f920b545308a510eb50b2e01087e5084e111c328843f088212a4165881b06ca261651e8826859711c446d814d0db215cc37e82ca90e70b1c43982cc8eaf147413b839a880b17cc3988757080a1b924b4c4cf08da13ca45acb9f0ff521ce08180d490df1eb457d8af70dbb09e436e47ed8f9e20823f3c17913091f3e1ce87b48acf159c08c47198976322a2b3c71908ee120423480210e5620743f287ab1046206c2678c1b047e0bf417d85668e7b20743728757099e12a425d84c109e22a94201859116d217cc58e423f899e306c45e896713021aac11f8097051208642598b688e57008408d872b0f4e0bb4198472b80421cac1768b2e8e571fac672471990f61c5638a8820847f1aa462389810d5613c4336866f0512100c11f4715878200843f746d78ca233cc56186430cee12ae6438442879f00741ba42ff91d21f22165c0f501350b062b8856b026e2c62147c179188e0a3c46082ca852301d4148423f82ea1cc20ccc62d0d42155a072c2ed05ce1f8a042cc0b003e1102010c02101ca0abc417889b0236021432e818d066e08cc19882df199e273c150809f0e8e098c01b89f904fd0216010882f03320b04072889b05fe08fc1c48043055e031c5b2812b010a2f7c1d442ff9152046c1578857070e268c448833105be0bfc31b862f0ca60a8453288a285ff046c238833106f6279436b809508aa10843158627087e09fc2ac84a9025e1b6c59540e580421f0c41782c10332039444d887502360bfc5408337171e08dc11c88ad0fc20cc43c98b2b0dc212a425a82e5115e205c32885d705aa25a434d42ff8236197443a80a71776109c42b846108e227942638b8f046e0cc43c988ed05be1b8445782e50956205a072c021105e1f0c160819901ca2a044488021105e226c43a82ff0716046c19b83310f262e3c11b8b2b0e7a1b8425984d11591039614087c3113621d44548b090fc2197c053842708c2041408d833706621e4c11e823705be1b8407282e509da205c3418271059e0aa40ea8c3885ff0084417889b11520b0443a8857070e11c44d1889106f627ec08d833706621e4c11b86e109a203cc22b42c180422212117cad7160d03f60c289cf0a32313c1608146804300840cc80fd079e0bfc117818d0cba20941578b3b10e60cc438c880c845f063432e8777055e00dc01e8715013e028c3e5806b045e273a38ac65d17ce0a9413a87ca879f03f43bb8021055e06641e7887b047e0e2438a88b8879f2254412877710c20084157819d033221ec11f888707120f3c426871596f2027c05187150d9d0f3e140837b00d22aac26a872b00560e541cb83cf13ea15542ac85ef17651cae034837b0e5602545ac86a316760cc2395cacd1342031211fc2af0f9d03f63668021055e066407e823f05fe208c236886e847f1da401082af033220a450783891046133c2368069103620845bc809f01461c54415406986f601a207ec0fd047d14360c6865d0af624bc28640fd8332008417f80fd0e5508be28e822e81fb11b407e472b831a1974157811b10ba0cb440583310e3309c44eb40fd899e066401082af0cba0bfc0c68cfd0c46114c04a80fc85ff063432e82af014e0bfc4ef893d19460d4a11fc23f0c9e1944317863700420abc0cc887d116a029c17f82a506f205c452a471580861caa11fc23f00421c6423684cf0fce21a408d84f707c60cdc198807905de2afc378870f0e2a2f223f3c4cf08da0abc5af472b8b1226644c98b628e3328dc11f872b0cbe18f401082af0332222c08d833704661c6402187e7053a07242c486ce8e33046c19883370a460abc45c87ed0d461c64592c03718151c661198719170e2caa55ec0430dfd08fe395865f071200840cc8a37047e010c55e86ff86ca161c1d3423f8cbe22e432f819d05022c94434888b10a2133c60d811b047e0f8c37f8330964b33d432f863d0c7e18ec157888910ba331c196811b13ca202c198823305be31cc592803d181e027c051829d0eb201ac0b18be4981f0abc4968c9310861d62592c63d198e197c15787e7013e0a743ac8163038128de395865f10f2335443f47b18046030a395c19900420abc3d88a37164a22d424c872a96f3010c3f3c2af01851cae1c48043055e1cac434888b065a133c236811b000209c419884f705be10044e782a30746027c63f472b87160abc28487e708da2174196811b00020cc413882df054225640b8806d0ab21cac55f47e78a120abc3f384cf16bd2d8e4ae89368fcf0abc42e83e3065a046c4f2880b06620e4c13882df054225640b8806d0aae1a8c3f348b590f2133c43f88b516bf01a41f9897c964b283c0104a55955e21fa51bc7b100420abc24c8199070e0bfc51b8a5511a60b9c00047b180420abc24c81990f62283c1c48a5b157b2274432897d1111296e02182af0b0e25541d483a706d224dc593809f018a02144954a0f855e06643e747b180420abc24c8199070e0bfc51b8a550f622af440747b1833a0abc5078a550f62192c13a827311a6331c173890e94ab0abc0ce82710f63133c45c87b0946f) (ReplayFast.packedGroup 6 0x19a588c65916212ace32f8ab2939b194c4e6404b841e012a202c3f7080903f613980fc969309cc62748b1855e22c23f5cc090fd52cee1558cca930b120c4c243c1877e0f0259bc65d192d2c662138ca4810715ec04140679812019a122c00304892c461578cb0961319746664b078c7e326a249c2d509252bee2408b5a959b193c67d4ac988ea2eea2ccc63f0b312ace1568cc0955718d463048e38aee238a540c65918f129962bb8b8c939b14644e64719897e1c62072c64f01c9295632b8cc8946f196464a49658cb22592512c65d1965276629189d88baf175c6214a0f8b9e312a1e7c3e7079d0956112825493f300f40e049e7822e0cda4cfcb370662267c46d49d78cba0a824dfc65f137d267e07486ee930b11e41c28ce8916b0e2445a4333822e0cca4bec079122b01c41cb433384760cca45ac589122922c66398cb912b1207632e89e6848b05b412247ed87a613e23f5cc1113320702307c2290c1d1ece10b85568e7b1784552472b8bda187a212ca71084a18b238ac15b02ae0eda249c5cd03b607fa248c5170a8506de2f0869a82e700843ca40e3989a236a010c1b701c620bc01087fd1136124445784b5113621d42498173114609944738a3d11b61a3c5ec86d797322f520b9c65302e512ae32186830d0212aa2a8cb41176e31dc5c8417382e6226a249c8751682236c4a2868b0cd21bbc174811b00960cda0b9c469150211c42138beb10ad00b601681728923008407187fd105e226c43a8551110a194408d871505d60ba417088170cf21cac248889115021b5c19b449185c2205c3288875084e1244238885716b6194446d814907a211041b0836513fa228c1e08c1e89230b8417482eb0236099419b843f11b612a4279804b165612442498b010db51cae071882f00421ff4442871505c2205c33c82e905d6226c08d865110ea11a423b833711221b5e46d88bb0dee012c36b87e08e2b234c44d47078dde236a37bc1510db2267c37946ef865e0cc44708075041a1eca2a8c0e3105e226c01087c30ffa21d408d8b2f05d60ba40f9c3370f2632ba0dbc0e3110903d633282ed01ea15cc2258a1a81eb0994176862d1752154435340e381c6209401087f305da236c5d4832f066204bc106811100ea2a52072c5171939038e0718cf901c6039441184cf0e2a194401087e5103a046423681f3036e0bd417e82fb0ffe03d440d86ef0842110421f83650952209c27884f300ee0f52377c0210fca0994236867904fe010c328845108a60de404a86ff017e209c087815d09e61f2436bc4a908d70b5467643d18ca210a45ae41b781c60394411846d00421f94267811911c2259c35581710c4617b422883790aa620a42b78581036d07ce38a848101c606de40d80f581c600843f280e5104611b42678265103a1c5413f80f505ea0bf417d87ff036e306c37983d50e7a1b6441381510dae0b543e441b786f6115c2288287162103d626788e10ae61aac097809704321b6460d86f281cb06dc071871508ee109c32880210fca0464220843f09761304552867501ca010c5ad836501862d9441380a101aa0f443ad82df05ea1ffc0f08277059d039638a8651084e11dc21f84c101c612ec55286750042046425487e5088e09943b4881b08e209fc072814905ea1ffc07a81f318161d6c2e4851713360784594894f0b5e060c30641b78042038c3f2871508ee109c32882650232110421f84bb09822a940db8b5b06ca209c1e882f50ffe23ac1e088e70f910f4622388db029205540ae87c907821ffc33883d108d620a432d83830a362e9a235c2650a1218b435484910dc61bd21e8c58910550f062e682d503b627140ff824f00a106de010811901c61c543288477084e10fc25d84c1154a12a43f2844704ca1da440d847104fe052407282f50ffe03d460585c90a2e07cc2a1875b036e2ca20f9c42708ee09e4050846b13d103d60a48651084e11dc21f84c109762a942208cc7003a209c4e2815d0f9103964708573025e03d453540e38042038c1e088b481c70f0438a8119004226140f980e30fe222c439584cf05e20bbc07287ed05aa1fa43e2811b07a1038e08d80e308e21fa446982f105de039416a87c507a31fac19b823b0dc20f543fc870f0fea05244a78365123d038e08d842701c507ce0108715130a1fac08c86ef0fe222c439584cf05e20bbc08d897d03e60cdc3fb8647084218f41e8829106fe11421e8c4cf07a21fac60d8b690ff215fc56046ef80421c544c2842703e611c43f488d305e20bbc072811b084e1944220843f06ca31743fa87eb066e08cc1ea806d04761c243fc87c50b8a076c10143d58de61b845e8870e83e7046c071c6510fd60cc419b832d05e20bbc5e38b87009713e459580790e1e1bdc37887070dde032c07183d503e6012a4c2c0210fd61c54328846908ee12043f887e9065a133c3f1867907c61cac17787ed023613cc254869b19e633b42d887f517ae1f123f6c7eb05aa1f1460d86f30dc232fc387472b87c61fc426787eb15661aac197862304220a445b984528acf08cc197446b820a29e217fc16703890b2e0b48c2882eb0904628411982ea0462147c46b06f62ee211fca250ae505d63958cf90e560b2c411846d099e00843d587e5103a1fb42b38265056605d416f82f50ffe08fc4c286790c961084214842b08a6))) (q (q (ReplayFast.packedGroup 6 0x12a4224827f04ce2044255887e88931a1463386630d1216c43188641029215242248811150a21fa224c6410c621a1463386630d1216c40a4854906b205340ab868b07b612a429186390c861914434826710fe0d9421f8c9910a211a445480f1042a112431685950a261d242e04449829a055c1ed848b189a1b8c1db86e10dea164c03984490d49319e44e8c67114e21a45c14bdb95860dc44d6800896bf2f6c57c4b0788e221fc5b8885093f70d9448f897693a722744348c671705267e245862c91830bb44cf459f8ba60b6a147c17906f60a3c4f9855b09a21444460821b0b3d12ae32984aa934b14544e946d78d1e16ec34586670dad10b6216845d134a139c01049838afe2c1c40e48c9885e0284231459f93f623221dcc62d08462cb460a8b5e81370a3414480f3013507461dc879c826308544c186a70b3e04c40e84713842a0bd462f89830d4e04bc3894a038c5e280a665c4b7119d32163f1827e86c30d9c1b08c8498d324241624c61971a161c55e89a902c60d4a39ec73d0f912f261e58013001200441a8835508752dd632883d1087e18f46254a138c96108450982a4969309cc5a449a185ea268239ec5cd0e79116622c8384950b1a045e446878cce16cc34345ad8d0219321dcc79118d21e540568b750772240453e43b98f2a02b45ba84bf0ca22a143af879508d202b45ba84bf0b020ee42d6818d0cba09cc28e8c210f2a0f4421e8361199632f42d5814696eb1e843328b7518c114a613f86290a5131863d086650b5a19743ca84690a9a1e443448b1305ce28a43c483db04e22e6466a879b0ca6318266acb8317b217a2630c51516c62dfc326842714f92c4e3328a1b0d4e2c4c1974a8588d210fc21e842b06ce1e321dcc515135622cc4d48163077102b605685ad8f0e05ce1768791133d02b62d681730f321e5434e865d186a16040c680ad0ae215bc3cb8a850c9217b42678b1d0d56188c16f8c6108a531a667287829827133c22b45ad82e61e64195879106f20e0c3cb8a85099e0cb43c484571826025416f82ed0f0e197413885ac82e71e643c88a7b065a1e243c7879506561a7408d8b9f11a60f8c19b8bc70f42012c32884a908d61e140b9823b0e1e2afa235c67908d502b632e80ac986b1e0c5ddc79119c9275e13889d6894f196463443078d121a2c1ed8bbb076d0be63188637060e30d2078c2f9057a03c4354417382ba1e6c3cf8cd50f4205244a785cf0b0a18ec32086470c92146428b854502a21b0c23884ef0d3a1d7c3c8878b02e60cb46568cdd06e21e2441b84a7098e1b6c4698c1b157d337625d8cdc99ab055c3c14cd3976e1a3c2588732999b099c4734c7f8cb2263c18d8a8118fe26325fecbfd11c9332e3cd8a1f86b205245e642f78cb20a8450f8322842b0bdc15d82150d4d33262bf8c6d8caa31b2660c5df0b96004265fc68110e532e62398b6a86ff114c228809706fd1cbe32c857f0e5d28462bf8a10986330c406147b1804a1ec265ac023006e20623a5c2e10e9513fe27f86b29933110c64c8cb50c99082e11c87be83df19ac15d80e7065e1a2410581ef119532ce09b813b054132c60928cc3004132be1eb852c98ab0fdc62a85f499570ba411a832e994b063440e86490ae1288632586471441328626382908923172c24846d384ea1b4a64fc9610a8532762c4816906ca293264dc095098e115a5eacc8717a9325e0c68c9e992b058c0e14c8f8e6619a45cb4c8b82ba236a63fc519144531e60978256963f12a454e4af38b76201a554c473163d08a618e82c704521aca2e2caf3155217143ee4ae9885a139c23045ad854616b415b47e384ca099c3f145d595d217542e2889e874b01041d24c77895225ea634c31b0541318604a85ac98a7203417087f298a30b843fd4c4f8b5608a43044c4b879600445704c4790ba2412622c67b0cfa00246698c8e921312844844c438cb229a44c68908987319644e74c1f8b562ce25aac5bf0d1d09be567866510e1073e13781cf13051f3e0c181468e2f2d542a1469f8db629c40a8827e873b1e543e78c0f073a21f442c8c1f0d3e267c3f7469f8f6a0abc42c8881065e0cc4087811702222964465820d04221a9c35586710d3e000438b887e983f21f442c815d065e0cc43878235148122d600580030f191f3e16f82ed0fde1e54173880904e221f417782f1181e220460f88b50f9d307e13888590f2a212467287b5055e216c1ea881d10f2045c43f846f066e0dec4be4c0f8d3a0cac0b94c0b82b62f4c29847578eae0e6c604c27906a52f960a886e317bd2c4e4c58a2907b612245894bdf8b7e16dc39b44198832141253bc68114ed2f5e378873908152f562e8854097a31a0c3264bc98d06321a5ddc5930a1e15524d0c671134225fa5a4c14703ae2d225dcc4891767108c2284ba78a2e314a5c8c3cf06ea0f941004b8d8b0e2c8a433c67910cd27ae33c89ea970f0dc421e49e7847a279a512c5150aee27842a08a2516f3007c1a848b589060abc021885b103a22d25b9c429190e10f25b1c6430d021a0c643843a964b12dc345498580862c9238bc65d130a063438b803d00cd2d7e2dc852c96bb311444745ad8cba063415445218b5a05142904ae18012004c5704b5b81d203b4312828a81fb058c07e4b3b8cba2cea0f8c66b03e12cde3298b3681071974041406784e2) (ReplayFast.packedGroup 6 0x1e0401084bb0c2a2dac54e88c706b21de41698509140d039e3b280e70cb21e04149800d0016000c11780d90eb50aa62f083ca81cf039c117c765001a0bfc013800d004a0a7c19f8a591169039e3b280e7001a002c001875b0d3a12643b782c30f19039e006800b00061d6c3b28027004a039c14f82df045e22d2073c00d0006002c3a380e705521adc3bb42a9801a1d941548761055e22d2154c00d0006002c3ad82930ede2752073c77f01ce1da41548765004e0094208829f05be0c443c087750046009422480bd001a000c005812710621f2a208c765001a0bfe15688b481cf003407388b4845f008c0128d0e81cf1dfc0138765004a0a4c3358023001a000c00582ff0f9623740a480e70ec20abc0e08b57053d039e13380e70ede08ba17fc05b00c601843bf82930eca244c23f82ff0ec20abc3d842ff88fe19ac13380230ede009405f810f01ce2b5c0f942a9801a000c005877305fe1d92149c76500c6018402d88c705260aa217fc029001a268c45a42a9801a22d40128027146e1e04006800b000609c415483050eb621ac3b782c3855e0b0a149c765004a009c030805b00c6231c51b800d05fe0c1414984108893003445a44118822008445a4411801a0db445a847f0f610db6006800300161dca17fc76500c2016c03188c718e600940138a370f021dbc006800300161d7c15682af0eb60b0e6728760806700cc17f4295914a0db444a82950d8e20a214ac411052a204417386b0852b32541958c6b05860b7445282950fee21a443f844911b6313459789e705d61492224c7bd18d6229c3ce836d112a11fc282889d02d216142e986f50ca629342248aab1852150c25c86491959141663588a710d213ee5ec8b9911b61b5c0aa8cca852b0cac63582c305ba229c3ce836d112a21a413882950f7a270443f847f0a0a2e6425484b709f6335444e4295914a0db444a86bb052a22a2282cc6b114e1e741b68895145222a432c88b085870b0c43f441992120b22161c2c30fb6144c3fb84191916227220cc419114a32543ce836d112a11fc63588a70ef61bd432984fb11e209dc28c82c7059204e40ee890911de14cc282451385861f6c20c8c950f3a0db444a847f065631ac453877b04e2144c37a865309f60b1c16488f10a3204e40ee890911de14142998c4f18861b2a299c61d0c32150a289cc6b114e2a4444e44198952229463588a706da225435d8a291151104663488a8858731ac453879d06da22543bd841905860b7c43f847f097a31c418f812508222a3a161c87f18d6229c3ce836d112a1dec23f84bd0586298427d85330ea6210c13c82c70592075404589d311de01ac05f803d0f7913ee3ce836d112a11fc3298b8711e21d4a20ccc6b06561e741b688950ef6144c27d8c9510fe11fc63488a90d962ccc17687f704e225bc52982c911de320c06884b9083201aa634c36d18d2225264ac2df06da22545998c698d762292599cc6b18e2229a358cc6b1626229a27dcc6b114e13ec16f86b118e113ee1b6889509f613f42898c69094212741648b3310fd31a66418a5103b631a2638cb13115131ae1b688950d822292633c2e70261214608f885097e7010c0538a331262330a1b6c36d11491c4e3388712958f11b45634bed85ae19e4121896f198504c63388130971b10e40634b478d0a1b42306c3c910e619242d78c6b0c1a0b14032871c96470c1413882c6960f12d43474ae989de1b4249dc163127502ce66180b312612b462408abc94ab0b5c5684a3388f628ca4fcc481171925ce328886691170a6c05e4851814602f2348c03717e517660c28c948b8f109c23b843e881f1204591436d86da20a436186bd114e2e7c454422f971e08ba1b6c32b09de0db4454879d081e204450685d8881f2794469820f10fe046c2e3840f0d221ef43c98b2b096a1762348c7f704e20ae45888ce300da222c5a388ed0bb31ad445345c788da222c20787f710fe1e7467187bd086a1f6c053865910d2279408d88d3046e0b7c0f982e5102231c42e388a7160e274a207c40f065613bc1b6c69d06d9103e45486b510fe2d0443488a713ca046c469840f13de1a42207c869114e036c08d897308da222c17482df0f3a099414087db0b8e176447587db08e2214423488a70f3a08cc2778869160e274c3de88cb0b12010c03681c50ed6080438483ab087a103c2624973896a2e64025490782e2299a383c58312ed185633889068c27104c23e88d88c1f0abc139818513f22c42300c2e116821bba2ecc2df114a295430986150d6a229c43f88a505be295430084e7090e195c434877b08ee2ba447a80a7014a0e1c3fb806b194e0bac174806d07560d9425a889d17da1a3a2e3c5c70bb2320c3088a548893174c3298b8711e21d4c0b2897281b719ac170826b01b50f9e13580e70e0d0db6010879c858719e445386430c6221fc16188a508860efc1de86f5113a11243de86630ef60d641f283df06c20db434485bb0fb62f3412881490c3e2e44356860e85871bd444e84490f7a198c34485b10b7622943ed858904a2319c1ac83e706da2f340a482c31721319e331868b095227b237ac4490f7a1bd4408867f150a319c2c288a498cf22a4318864118ea150237ac8a504ce11243de85850c62190437a88eb0a851bd633188f28a271a0c3408c8288931a1463386630d16)) (q (ReplayFast.packedGroup 6 0xc8e0018322863f000c18f477b800625623bcc003126501ae001806a8eef000c46147758b622c1a3b5c6b9115616c43b5477194de2a9a3b7c69f10811dae35f8b07112d180605382ad018114f632884bf197114e6328812d0c022b7456986b90d3617544918429113e26b429c864d06ca214c29e846915e21dac40989890f3e171c4468385099e1dbc3df815711b61fe41c382ad00d11dbe158876d00d2002a3b6c187059d1dae32889c30f7e1e7c2e382b1111a133c5f887f900d20e1a300c6510d3617544918429113e26b429c864d15c62bc4436882b0ed6204c46e879f08fe225c36786010cb21fe23b5c651124611a4415842910da1b643cf85c708fe223444b86cf13ca31fc11a823b0ff222fc37944d38cd61a244a281f1091e2f7a076c4d301da13ca38cc47508b91836001878d06560eec1e283c70d3a00843b9865109de11fc38c8bc888cf197c4ee80a708f2119a1d2c589082e0e922a6c54d0c1914862a68520852b275c14a476994220a523b3c9a5052902b605682948ecb260c14a472f8e5e0a523b1ccc905291d8663682948ebf153455c4757994a0a523a9cc9705291c163ab82948deb2e2c14a46d7934e0a52365ca2505291ade61082948d63207414a4661984e0a5232ec54d1855130e26182948a1b143414a413f8a9a04fa160c2c10529196e56482948cab2f9c14a461996120a5230ac8fb052916662cc82948c132a4c14a460791c60a52302ccb70529180e66782948bff24a414a45fd92a60a522fccb37052917de59d82948107020c14a45ab8ee20a522c6caed0529162e53282948b032a8c14a457f925e0a522beca6d052915ee5e082948af3278414a457795ea0a522baca27052915c656082948adf1d9c14a456d958a0a522b5cafd052915a658682948acb2c2c14a4563948e0a522b0ca2f0529157e4cd82948a6726ac14a452592920a520c8c191052906560ca82948317062c14a451d8ad20a5228dc5630529061e0c382948327064c14a438387060a5228ac5ff0529144e30282948a0b180c14a44ff8bee0a5224cc51d052906360c6829488bf195414a44498cb60a52208c57f05290f2e2bd82948713160414a43878cba0a521b6c57905290d2e2be8294868f15343b543418a9a18220cdc54d03350bfe2ba8294859f15bc14a42c38ada0a52154c57105290a4e2b58294845f1534303412b8bfa0a52074c5610529039e2af829480c7159414a40618a360a5202dc515052901262a68388805315342c540278a9a0e1a012c8c50529008e2bb8294801b15342c6400b8a9a1982001c0e906560124073802700c6018402d80230ede00340018025001623043a389130ebe19fc23f80bf021e0cc416f812b005208bc14982a909fe18fc31e82cf087e076c25f82dc8553000c14980e701d2002c006876f11821d1c2fc877c8527009c02480e701d2000c005800d0ede23043a3805b00c60184489875f08fe008c01280bf021e0cc416f812b005208bc541828106561ec4159819d0cfe0f2c25e843d087e321c325863d0ef20b3c27f84fb14460b543bf422f950619fc4a082c909fe192c21f84bd058a16ac1e5412b81ce0a04074832b0ebe009c02d806300c2244c23f87b1056606743b786510ca61dfc27d877881d31da4013806300c2016c011802512261d7c23f892080930034001800b00921dca065c0e90661012600680030016243c073802700460034001802500161d7c23f80bf021e049c616875a80530184005812a804f0034001800b0ee6039c132827f029200a43bf82930092112423b877509020034001800b0f96009c01180cb0ec623a43b082b10382096c3be40cb81ce0034001800b0196243c5f886b90e8d032e00180cb077a12ec4d689eb06e900a6073826504fe05241498049089211dc3ba84810eda0034001800b0f96009c25a8b990d1e1a2c31082c30e8200a40a6812f02aa1d844f98779056209344dd877a8053039c117826504fe2e6425a868f05861a2c333800d0006002c5cf874700521dbc0af828f147a0aa43bd42c38ede2f92149c44901ce0084006800b000608bc02484770eea12043b687cb0ede0a4c3b0828f0ef6039c0148a3d05531de4513877c85270034001800b0f9608bc0738049089211dc3ba875b117e0994240876d0ede0aa43bf827f0dde05244f2819d01ce009c011876f04662ed40e2840700e21df41cb857f05250aa622480210d6a1df2024c00d009222d2149c37b052904ae06a871d12450126006800300161dcc0248021004600943d8834b017d032e06589730b9a0aa2065c05b000613041f589c5079501260118025017e043c3d880e7045e09941498775001a000c00587cb00c2016c3b7827f029204ac45d82b106820d1c3b088e90f261d0438286b90efe23b450684b51082134406585b100910a4e0308029004a0a4a117c061005200340018025001611a41b6822f0f961e342368775052723fc22f862f0cae13b424a85c6845f003445a836d045e1dfc23480e700521dbc006800300160a4c3ad82c3033a23043a38b210eea11bc27d876d157a1de2161c29301ce11a414082b30f610a4e2348023004a2482117c00d0006002c3b9822f0d821df2117c65108d2039c031806100b600a40068003004a002c3e5878d08da11c43ba876d084e23fc22f89490c72195c26384ed052a) (ReplayFast.packedGroup 6 0x123e053848f082d15c602185f6891f0db402d81f9131616c44bb887a882f0e1c44381f90cca218445c8385128e224c02d86610f72055c44b827f0d12008c31582690b6e16fc2b884d5119d07c63cc83af0fe607e43eb85e3091e07c404f88370f72055c44b8417070a15d4460441783f2027c41b87b902ae105c460ca8d1125105e04f80a3112e04ac2b487cb00720d2c3b08369032a01ac20b8bb1075520de24788c11126198441b850c91832a440fc4753855e1d4c302883780860e120f8c3af0fe61e640f887d68bc71e641d787f30fae178c247c0a703e307e4430890912ca20340f8894511ba2edc466848f02a231622f1c5e30f321f5c0fc8bb11522224c44b804910f6178c1d787f30cb21e643eb8583106e23644c9840f082e05bc191890919651bb62c189fa8bc71e641d787f30fae178c41286bd112d178e0fc884d15e6224c484868510c20cac36888c10f7216142f1814910f61ac4329888711722e9c1bd88c70b6215141ac8c8719c2121c3768bde8bc7213448488dd04fe203431585e312ca221c45c8095171123060ab823913b62302484c861055a0abc41287b90472055c54f879313de279c0d2821702221b82477c9a310f5231e0fc8689119a188440688bb91761562460c15711d2237413184a7101922fe1bd8c04917705c4391c271094d1b1632985850b86145c53b8ba70a8210ac0b1886a875f1f5c45d8897117e1b1446088c70f321ee443d86530b0a148c0fc88ef110e0124568884d06f6236c0a481510d3e1b6450a87510dd21c8c670835906be151c1d784b70a0e28a42aa88fb843617d2477c6530b0a07e42138477118a009c46d88e3029212a45d38a291136195c2208497190d231e43d84690d8a1f5c4638a7b1172109c47184a90ca607e443088db17562edc34781510cd23162471c6530b8d231e3628469118222fc3dc8799118b0d943298ad11187282402448c1917e1ee444b87d70d8a07e4460889b0cca236c34481490b6215e4329887a9183016c2c281f910c215d446d814902a21b8c43d84d30ca626a4299880d174e151c29c838513c6321a362c6c50fad22fe51a87d6917709943eb8861051622ec46d8149112e22fc0658824917f2384645889302e2096c2c281c305621e6245dc7d7146a1ee23b0c02300b61d8245ac6650d4d22c602d864c914f0e0c46448a588220b3a44cc4750a49178620885e10ec920ee4e1880c8b1b0e1c0c685f9085616323e7c5c913291dc60918a5c8d8b322c44946998d320d3a186c77d0ef5091e2408c6081030ac40c289cf048e0c343be895d106201ec040854a83f307e436288988e63142429646ef89320e1c139864c8d8b2b6c41246b1979e009c4d145358d6214d22f2c9a30f3107e644c8ae50bc900ce22f864d131a0b2416380630a2603440fc803300d5084e1728111066107de10981f68d630d644d646af931e148454045e5865600843cc45e384ca099c3f9880d0636216a2f0c25b0efa00f415881c9053623422d5c2b10b4f0cf440e857381460a7a29cc27718810c2616f8ba484b30abc35842278c6e18cc22f818d055e0a9415080a70d5e16aa0a2c0a300d5032e06586ee828709dc0ee87ce827b09642a540d38ed6001c4524041801e075c4394007902620ac3b58007044e22b418480d30c8e194456e8679006216c40208015027a26cc16487f905be15cc44689e90f3d04f63de87708083148c09e8143028a126416389910ef20cf419d8a4f03860704020802881a7227c57185d50a32034c00a43098ed622b4409882b000e089c45480310cf20c2457185d501a614e400a43098f3e19444548add0cf200c42d88309111a169c3fc830516460ab444e85a5167205744c882948b4f16c4132857305be239c2d2c0310cf20b243ee85c514c21ef2184c427061219322b9c46d099e15cc04b88e112ce1aac31086230cde19b410c84510aa610143988caf09e10c2623b8449140614245b74227806222b42d883c90b4a168c52f82df114a19442ea85c515ba05744c881e5111a271c4b341e5884e1124326403184ee09e400a40079056001c01883c903ca17142ea8005079232fc0fec26311cd07962d28b230ff209940f28371003e00742f181fd049a293c13f41e5915a001445583c9197e0fe441c4031800e20ac45280050cf22c8c0f2833b0ef20c2419f879f006220ea0f2c679058e192c16288a90ca2110c5378371003e007455385e501a21e740fe4007905622942d388a90cf2001c00286c5077a0f942f081e500ca089c06a88a68d8b169c4548651154e10a436285b117b6110c44f85e506b200741b381d503f2106c29a87bf0f3e20c42a58779151122a626084bb154d229e41c82c8914b22b463a88aa8ed71dac415400380062fca44ec00317d902ce00180b2912b000c658436180060d8217bc00305ed21fe00189a090d7000c5bc486980062b82365c0030d9520de0018a5a9033000c40c461980061862418c003198520a60018cba8c0b000c30245ff800617fa2fbc0030bed020e0018082903b000c49242478006091a408c003164d1fde0018b4c8adf000c2b747db800626623dec003106d1ec60018a748f3b000c4f8435180060d421abc00306ad0f1600183c48f03000c49b43c780060f1a1aac00306a90eee00183ba8eff000c53c42438006090a3bec0031471))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc42e885904de067c480801c83370fcc1f8839106b221640cd8790833f11c40cf419b87ea0fc413781a1033600720d0c65107ea0fcc23f853d097e217419a843a833f0fd41f8819b89e2038456f4105875a0fcc1f881050a1214440cd801d033e21142388a170721067e42c81050a122194310850710da1c1c2d885cf0d1221c20cdc1050a122194436819f033621620cfc105033e21d431383f5004e211408c885d0cae2aa442c419f820a1884567419b8ca60d94309847d118505de35d801c823311bc3e8410587e60fdc2aa40dd95be2cac2588b94815b13e427980790991012e20184b109f10086010878b004200743c887a3020a0cb43c480dd0f42303c32880ad02362f1c46989e507c6012c10784a9096611ac3c2823b120a1b845b485ef0a1e2c742124105804203743d087a3181e194400e8469116e29ec2138beb181e007445b8427015a1e443cd8173065a1e1c3c483e311a62794138865f0cf20b7c107839b07aa148411d82c705aa1e1206ec01d00422e7c3d1401d90c207e400e87b901ba17ac44940dd820a07c443d8653112e03742e9857902da052429c8118820b21ec0f88653112e03742e98579004617f40a48105150a046646e880c820b21ec0f88653112e03742e9857902ca008c2fe886b0856052402d864d070e231a06ec105110e00743dc889710f6218406e882502321e4c520823702ee0694197814902b6086c449855b0aae0dec28385f7109903760fc801d0f72225c43086bd113619940cd819f101a251446683db04ce2e6406e82bf0e29067e0f88897003a1ee40cd815b03f21af444d8665065607b443082b90f262104514871b0e920f6c2e085930b2a155c35286a702ee05e4153419b83f221840cd8b831125066e0f881f911ba203416888970d7a226c43d8a2904fe12a413284ab0fe61e644b7883104850466082888703f200743dc889710f607c43428861104a1b3419b8331047a08dc3cc8119033605240cf815b1126174c5b8884d121227cc1ac8bbc83371a740fc8105110e00743dc887b10c2069c46e827f11b605c4406830304c618ac4bd87f3146e129c07980f7095202e4229819b087a22e41b288928233068c0d0827f0c4a18a4134897b0d12155c25b84af1741041643d8373004e17943cc87f3003a1ee40bc8265051a02540ea889306e6009c43d842708ee041466388ff0f96195c08c41d5803a1ee43f98373109a056c0ea893886e707e400e87b910f611d41b9889310c217aa1b9c1f1112e174c376887a823307c40b288970ba621ec3298af9003a1ee444d811918be126c40682df0a72075c54282d1058d041623b84271192028431f8657122204143bf41d5936a0e3c558419b82b624e41ac8129887a31dc13f40fb8c5e2e7207cc24f048201aa06ac83103122744498401d81aa007441281f1112e03e444981690ba621ec3cc82b1118103e60fc80d5101a218433586890b7216cc46e8b990bd1035600e882503e20b440cd80d5060a09c415581d501f204a4035877b0c7225ba07cc0fb01f2250a0eac01d104a048c3cc40d58fe6066c00e882503e20b443cc811f1062048c19f81d5058a07c40ea801d104a0b4417c8265049a09fc43d814902ea24d4384800501aa1c7425184428337007441281f105a2066c54487988337007441282df060a1de43f9879904ca007441288d1012a0a2a00ec32b03f22d1c0f888ef106e243c0f888ef0ba616140b48a4d06561e64010825107ce0074002800f06e6244c1a3819b0402017c3844913855e1b421b9c5d30b0a05a452682510256181c30f865306e500760f888ef02d2161452685d30f3209441f388611226255c15787f301960ba4175801d03ae1f2c1b8887a803b07c4100801d0e121f2c036812d1529244e0f88037007a1f2c0eb87090401243e0f888ef02d216142e98c29149a0d641958799004209441f381c30ec207140158037008602ec05a80271212118c4648a2106a9242642688871172340a065c26511b6032c14548ef8f32224c47782af12121fca477c32b0f3200840f8825107ce23bc41d884d12121fcc138831b094e0c9c12c81711832221a484c1f9033a218427d48ef86561e6401083e703e205240b081670f961b44463c8db0fe51b4604f896487cf07e4406866b0f32218436882af0fe6314c1f34837993a21ea368c1f90d0a0cac41b86d0907716245f4483783f2203433587990d1216c441b81f110f62304449826710752306128865312ae16145d3803d149a070c384885f9396080241dc80d03f22e64335868b0d120f6c4308bd9175d20de1ff880c8faf09d442f476380b61c1a392c387184917de2c1893e8bc712640c38762891f161c4e44417843e31ba1d7c03d03950d7e091856e83e31f5c0fc81f111360d7c4a3889286bf1f5c1d7879903e20d7c44d81f90cca123a1afc5230fe6226c010835f082e0ab41c3808312b620ec3dc44178fe6226c010802711de21343f982ad03f2218444388b900d201ce26a8bb7131616fc399872517be1c0c26c809906f62d642f8807314910d7e15681f90cca218404a80a7110e105c4a38893091e213445c837b00d213545ac85ef0be2262c2df873314921c94039c35f00e5123e2478583112d123e0fc86890b6230f443d4417814e105c24785e30ae30e242b845e3912607e43dc8bd31635) (q (ReplayFast.packedGroup 6 0x34c34d88a90a9a076c47387dc858f0b1c1ebc6c30f3d0b1e33c82b105a61b0c16382c91102034c2908a990d3619342548433186613ca10fc0430902031a016c4cf08da22f44b386ab1302025c311866f0cda0a2422882190aa6101427883fb043e0dfc1d886e707ae0e64016802e87f7133c23689670cde1aac33688bd012e260414482190c4611442a9840507f501de03b84f08d7f0bb40654053937216cc13f8a7100a51aee155818d0e491a5601084788d271a4c4dc815506df1a2431086670cd214b434783d706de2862349ca910ced13ee4578a910fc213ec33bc3630ceb16e42d98b990a0113ee45789b902aa19d442b84fb115919d634486210cce19a41b7852c89f7056c3e188af03da1e8c3f082510b12010c27d87fd055e072c4ab814906c6228a27dc7e1033a221464e84fb114516666488a548b1b086453942618b0e24fa111c387031a17e405d83cb0b1a1664608842b04461f6c07c857f04c119ce33386890c6716542c98b508c2b00844564613895222ca306c58907e60eaa2fbca33014e12cc495430d882206342bd42d9857a0b620d4c1a9061917be0ae8bcc8a1b2d045c78205046e0ba419741a984e609d43a340838106027c28640558b1201520a5c2e1019501be11c8179066e2a7c65581a902960bac03785028bd71de416345e9898e0e6c23888fc8bcb11bc267806885cb0b9459f441d88920e0c24b43a987e60ea202fc05f08391786237837b183205c45b381c081770e1c05d45cf87b6164c181456380b613fc5d389970b861a042d78581026204e44354551894211ca29ec653174e246a29cc429087622ca28dc38f087627f2270c449084e1382281c6db0409014e0298c8e8a03014c5a144fd80a617aa065c053019513ee02984fa80e7014c03944d380a6134a277c0530edd0a3e029828e8303014c0c044ed80a6334a1dcc05307710c1e029830689d7014c36a41ef80a607ba252c05317bd128e02988ce893f014c5eb449d80a62df2016c05300590f5602983d488cf014c37b445b80a6232a1f6c0530e290ede029855083e7014c0f943b380a62d2a1d8c05316d10eb60298ce48743014c52042e380a60b8a1b7c05318290d8e0298b8286c3014c5cb434d80a62ed21a4c05316590cf60298abe8653014c482430380a60eda15ec0530e690aee029873684df014c372425f80a61bca02cc05300b1087e02986f0840f014c399420580a61b820afc05302bd073e0298840839b014c4fa413d80a60c0a044c8dd101501fe03f814904de19e4044827e82630014007816e8177063430a407f84de19dc33a883504de19e403f808984ce202203fc6410c9e176c2a4836f07be0fb4098826f11ae19e403f86630c86191432088090f2a04f405a80890fdd02d631c8645061901fe34a807e811325fc17a8c5f012a0af415d8171019207340a38093077501fe10286410c9e176c2a1854906de0f7c1b183ed026209bc46b86730cee19d433c86630c72190c32286c315ba003413f807f01121e542b7880917ba03c4389897f05ea073c55a8a6a8113017c305808909661e52044c05300ba11cc036827f0f2a022410382ad017602d45ee8461070a0bfc0b888e118be2bbc58287a8840f01741a782df0652259c10387b71016270c3ea4207937e146c233407f869a0d2419e8c650f2a081c03f80c7017a11fc04a845b064e158c5318bdc840f011c12f80c7017a087c23f845b05fd0816320864f0bb6150c2a4836f06c60fb4098826f0ce619d433c86390d860b5c1038205049a1e74129834d069231944e5800d008e1e5417f8385014a02f2098c26f10420d8413788d70cf220243da826711ba0b9c4e1813086c319044a7826f11010a16552801100260024306426f8cea19dc64386430c9e1a4c22141a3802632220cdc629050a27ca082c49d093d015e25184a50c99014e029885880ab0fcc1d040538336015c1b384eb00aa217423680530c66041424c87210f2213ac24088f109522bfa02bc0530c8e18cc5a2879080ab014c323863308ea110423a80530c760414030838306c22582029c86d0766014c02b8055075a0ec427581a308da311c238826f10890d8624b836084df04141a5857d04de04ac43a41a3834621c427584b515fe13ae137887502ee21b2272c127018109be0d1826e89c70db402d897689c30e0c38c419b8336211226fc39b14ad0856338821481e319c407840eb81d62d6a264c3bd17a9035615880d4898b0ac42f044bf8902231225ec2b10ee112e623d88a6827b048c09e4003855a000a259c05f112911962c284648957120463d40218d860082242c4ef0d91120e27786cc88ff13bc242447d89de131223cc4ef0d9d1076277841c883f13bc20f441b89de106a239c4ef09d9049627784ea803b049400e412182420072235c4df003910ee25c801c824f049c00e442588e6007220ac4790039104e241801c881b140400e43f78a0600721fac41500390fce209801c87e3139400e43e789c200721cdc4e300390e3e25e801c86e7103400e433589fa0072196c6c700390afe23f801c854f12fc00e423d8d8200720fcc6bf003907c623e801c80431ad4360802083ab17244bb41a78c9e176c2b641a395b2068c01086b510d9068e361886c834311241c182a8833f194c0b487668337067c00e886d03361aec43a419b8336) (ReplayFast.packedGroup 6 0xcc01888ab02362794469820f00c6214c23880b90f7e01bc3c981f30fba2cac17284a913d6204a05cc8d305be27941198033006222ac05c80e70fba04cc4ec89510ff230a432482af075e1dea073c06310a6039c05c847113ca08cc469811b110200c445586510476054436d82e306fe2cac19e8813168212a445687f91226183c1578cb50395039e0ce88d305be279410788db11ba09fc3fc881304c618a4134885b04b229cc4f9888c81732794019814902d205ac0b188db11ba1c3c3ee80150ff2204c1bf891307c622b2031c03311021204207814903ee236c3ee87f9010601ba019c89f0066322c3fc88e704d218a41318ccd1026057408d89e511a601bc4f7820f05be1b8c3cf8a730e4e216c12c85ef0a5e223460c817e8067220401888ab0ca20cac3ee81330ff2234c16f8223102619e416a82710592294c23c88a90cb21a6c2e285a50852015c4c6843f0d5e039c0318033052a28dc05c82b68447227c46989e5041e08cc09987f9110200c4455865110ee084c52288dd0f3e22b422d87bf02920abc307806d00f22c443258275002a2c6457d8037111a214c0e085e10319014e34584b10d1216cc0298bcb06c100c6195868515d200c20c1c37b111904a6329816b06e22ff2018c79f11020afc01882290ca6060c3df82230ff201bc3ee83ad0f262e6445681cf0cb2153402d812906d60dc44088c450c9a10ac21b835516e605940c981d882531e4c0e785b11102194c09485488a9b214c440802713462234237863306f6081c1ecc3d907a60e42111ca350265060e0c182290062214c440832b09520e3c21d8aa70a9a1fe415782230d6222341bd8a290d16251445686211176204a111c2230b5202ea2a6c5910266236c27781510b7e10665cc84a28307220411486530062214c15f832b170e23c421e8a97087e248c2e38819190e223423783990ff2099420c8183036a148600e812100d510660b18b2901b6204a1ccc63d055e088c0c2837b142508a6349889e806300c43fc822900de22040418a91113d020e0218bcf15a20124041422991021f7411482dd113e05a44fc42dd87320d8a114c881057e1efc114865306ca1e4c0e785b1025224742a441299102052409442298f7e13f444f41f7835605940b680df88560d52037c7bf04162a7c4f781570f26037c0fb83a0806304cc440822900620e6c456894714522c7c44f403184520cac342813303da0b74440806f0d7e036c456881308be00c433f85210ca6016c2a6864d063a10ac20c452184ca153a114c13306561a140f682dd04ca220429086bf115a01bc06d845f102600c433f82290a9a153e473889e8a9b0afc1b686530a7214cc02d89770c9a16c4215868f10e612a4255877680df04cc4408a9100de012444f8ad10f7d148644082bf084e148432b88ad152228a4309889e8a432204213832b0d0a07b416e82bf147611840528a91113e22cc29c8cc709520e3c38e8aa7002a251441f881285c7237417281510db60dfc1714493803a01aa229c881057e1e7a1bfc23b046a0812099c88111b604cc0a5881282670dfc29183c10f7e095c099812f175222b21fdc0e10d150f063c980cb05d20bac1d081f2826705241bf87dd026622ac4ec89eb05aa25d41e088a882670dfc291819d04ae1e7c1d8814913f2214c29187dd0b62067c0138b99026604bc4f98557111a173c32b85e906b90ec6329868f039e12a425a86db057e04b421f88f1170e0d521bfc265113e0dfc455827f0733055433a836e86ff052c40986790fba0b5444f826504fe032c440879f02920b7c17682e905d6194457383d513ca08cc0388079092622a40db88670b8e2a9c2d2888d135a12ac23683590732214a106c20d08b50bee24c8187034100c631b864b15f600c2143c2bf1245092e153843c81a70afc15388f080b30bb4589400b973e114c1bf826508da002c01682fb05fa0bd417684cf105a205402c83b105a209fc3ef814911ce055c0a886db11421f0410289f91836215202cc00b005a0bb4416837f04ca11b4267810f106213dc200827f029222ac12580d300b20fec3e082b1107621541bd89f3050e304a069c8ab0496052428a848f0f82056c0ab88a113b2034a247c24b056210440c581c28763002c01682ed105a114c1bf826505be0ec413f8149115606643e0815b02ae22844ec86530af10ec6005802d05da20b41d8837e88a7002c68243b185be016445587c103330ac40cc437f973e002c3d0419984b60d3a069c0230c3d016601684cf08da0662005c69d0d2a11b401682ed05ea002c17d82fd1002133c33c82d30d86114c278807700b21d54440865101a61a6c45485910be62c7431183b108060dfa229c6c305a619e425488810ca2034c34d4451812a030a219c16b091d01de03b84f2880b016c2a142838796008c3df400b805a133c236800b033305e41fd81990c560a0c229419983320a321fdc4cf0c4e0fec2284199906606621fdc6210a9e2c72005c281005a0bd417682df04ca252c00587ab0d861efa005c00b0ca22084163c6c31101002e33c869d088e002c02484cf08da0b1c1fd869505a60f5c361888101a62b4434d8853115204642108a7687f7192413b827907f620ac51f875a87f70b4c361888101a600c40b58974858f1a740058695058e1b0c44f827905a619e434e86c31102))) (q (q (ReplayFast.packedGroup 6 0xd64435881102720a5c05a8311187102d61578917000600cc0158149056e048c41880b50efa24c411885ed045e0f24080893911462224407867116390ade157821e852f0abc037422983d6162444042178092007c4408481095601bc25e83a307c2107a0f5c02b00660abc10b822903d60adc0b5802904161af40538885052e21e215bc02b036200cc15787730276058c4df802910f21af444282978bca0cb20f5c09f03d508a61118229056e0a5c3a386bd00290a5e019802b02c2058c01486bd052d0ade11482230066009c4d1821700560adc3ac816102c61f540148889128e1b0c44742b7855e01bc01982af0bc908a610b82af041601bc019802b02d600a435e816704520a5e45187e115a62bcc4574229806600ac0b5802902ce009c4d182af0bca22243ea89470d862d72037c12700dd085e0158849044608a439f816b042d08a60158163042d088e04f820a842f00cc01389a3109600ac15780290d7a215c10b862f0c7a021415f8b9f00c5085e01980290d7a215c01389a3109600ac0d882af184a200c3eb82170e7e273c16f877d097a2ad415f4217805600cc01486bd10ae213c0b387cd128e1b0c42a420b855e24c441880bc83d724c441882af017a06e601582af035e00f43be829e81ab010c20980c4805700ac06a818901cd060e23781f681cf20c415784bd028a030206ac02b01ce00cc15785ab137e03540e08043006e00f4588877d0ef60a7c1a7863b013e028c03581830d0a06e4105875883730a0401980e7055e26fc2d581c1008600dc01e8b110efa1dec31d829f012a027c06a834f0c5e028c035802b030606e4342863d03d61cfc105c143028e074c16d41eb8cca00cc15785e50d160cb4254843f110106e6104819d1122215c3a3837b08de04b40a18147102e074c33587e117f61a2c22b817d119a122438884a483070cac0c181a995aa22ba0c1c62f0c7a018c5ae8699087e21e2031c06310aa05fe361885280c7018c2f280b3865a22aa031c5e515b900ae05982af005620742d580a3036602f2015c02b01660abc1a7877d007a222c0e0402b855e0d0c015848110762202015c0e7055e0ce41938343006602cc234817f0056027c05180b70382072c0b88189030a06a4014806b0d7a1b0c30e854b042e013410580630306213c42b89470f99060e60c85e51145018e5cf8890805705fc07382af06720c9c111802b08fe0cb456e806280570afc19c82af053e039c151863d0c5e25b44968931064e0d0c01980b308d202f4468802b006e085c0dc86990d86110c1ac885303060e520dcc06b10860b6c0dc844306ea2e441df81ea837301ac0dc83eb077e217a111c33901ce0abc151863d0c5e25b4496893102fe0c9c1a180330d2e018c196861708fe072c01b803d00d629bc1ba84430372085e3ac873f0bca1d1a0dcc093019e11f20bfc3390686039c157817f038617640e58691031200f405b806b0ef618ec3178a9b1852151c34b835100c6210c2cf417f855e0ce4059817f053e06e405e417f82fe161407382af06720c9c1a180b30066027c05180b7038224ec0c4829d11020afc3298129171a152410b86990c82145c24283410d65085e24a81248253194c0948818841702545ae885503ef0dec4f9862708a905fe2c280e7055e0ce41938343006616c434b853b0a6e018c05180b7038205c40c4829d0ebe05fc15f848503ee190c331867b0cfa29bc3448af683ef19343598429024905fe441884910f222fc344406392da121403140e7855e039c0bf81c101aa0a6405e41a9865a104c014417f81ce0abc428881c81cf09d41398037007a010c39f80330c7e0abc0bf86bd065a06a42f280e682ff09d4139898681cf1d64358877280df0afc0634063857e2202019c619098a15c435d88130066223403182590ade0b7c18888ad156a220415f84bc80c700cc1c28661113e18640c682af0c6e192c13a8273002a00dc0e0814910d6059c3ee8a8d11562204042883901661a6414b80bc80670abc44080a70bfe336a018c32b110200c4455865100660a9c031806f04ce039c3fc879f057e034c0bf888d03ee214c23788e90f7e10fc54b88e7113e2e1c1cc801483ef00c4455803311021e7c037806303ee333444f41f7854e0afc5bf417f806622043cf8031115604ce15380fd8ca2171a073c031115600cc35f8ae680df00c4455803315ce1afc40987f9006222ac0198679110204cc0738ae5054e194434d8063065610fc21e879f0c7a10ac1ac806f055e05fc5c380fd002905fe03185ef113d04ce019845281cf00c4455888101ce0f442ea40e78b6200c44558063110200cc153815d0a51018e3cf803311020afc09987f90fba00c445582a70ca2018c409867905aa25cc13881b70b9a2dd2031c031115600cc13388dd18ce2b9a019c03111562204019879f00c605fc3ee81330ff2046c4f288d305be083c07387bf03e60b9440982d513d6294c45440e7833a161c1e588530d6211c444680e706f625f422d417f93ca07dc0bf88d283ef22043cf80b90066018c1e5858710a611c407382350ff2119c46d417f91021e7c05c803300c60f2c2c3885308e2039c1bf823b046a0a0415786b1111a179409e8bf911b9039e5a081150ff20cc435880f301ee2eb444640b98f7e082c5c789ef11d22a7c0ab81a5022a09a410b850280c7) (ReplayFast.packedGroup 6 0x192423d8409086621f2015c04f004a029c30186b1005200aa027c025055e197c053893d0006018c3ad827513be1b4c668818d08f6009c02740638006029c157803719ae030a027c2af19a21054053842f01262f1408184a10aa2259406b402580fa19641578025001e09cc0c28063094e202c44683ff0fd50096043888900fa0abc01280ff031a0214073804f06a20d9c43c404f81ce021c03e82af04ea027c3688b11129a00f409083bd01ae244443c402581ce021c03e8659055e1f5401282750da21f5c588880b007a093c09083ff009d04860028375122e0dda027c3bf07ca013c42f402581ce21ac3ea807d00c6223403e800310460abc1288025107600a2073c0e7111a10442c4808481ff048425380fe824309c407fcccd1015039e07380ff010a01f4588805d0ea6223207fc2af04ea09cc3ac8121180203fc3ea412181ce0e1403e86590006208c157832300521d5a07fc08703fa2222073c88d00fa0abc0738b1105ee0e94024818c81cf18dc325827504e61d6457d8878810f021c0418878810f0e14330808580fa000c014882280772fd4043803a80fb000c448887900fa0afc5cf8695111d01f60018823112203644058879055e039c04f8a87018601f404240e7912203644058879055e039c05180ff0eb200dc063810f09660cdc03582330312308c0e0886b01f503fe06c880b10f20abc4e087d501fe0cdc1988233047608d4178803107aa22242c285d881ff043c15780c701fe00f403540ff830a09cc1578c2303ba18ec317863d028e058c4c240e7855e039c49682df18660cc2073cca30eb100ae68588848053009c15780290d62029c4b2802b0067202450680e7110500ae20a84de80531a7405881390d3a02c4031865900560abc43c827f029200cc4f284710236234c014823305be198c31081c102e2155c2f686b3098e23b4090403380c60abc15f8b65006500a634e80b102762c4413987590c8a1924191887904fe0524097880b00c6196415789e514160b8c119888f0faa07040e58081053201ac05e80ff0d6600843af8cc5005104ee43c827f029204bc405819d00da0174019821305c62794469820f08b504be1578965014604bc019413980c60abc13186250c52099c588880b094e05c42ab867f0636196415785ed0d6604bc00e8335018d04be5058121911e039e010803080670afc019803080c700dc01e80630eb100ce15787db00661d6401b81c1018e062424940cd86f611bc5fd8b5908aa0864539862b025e09fa05bc31900d502c601582af04ea027c0588b11016e021440b88dd013e09d400182af0502067444286b1122222440648171025e0a7c539810304120c92064c9f31832144412b408584ea021205bc27501622c4404f82af016e205c042c963010a01ac04983190c7a0a8a05bc27501622c4446e81510dc6134c05ac615115d02c604f82af007a02c425980bc8163027c13a82af0cb202d4151402b8056000c40d809f04ea0abc42480b110ae196458882a3007a02d616f8d0e816309d404f89110192000c40d82af0d3a02c44018a8709660212058c67105ce2baa042c0cd12c601aa040c24116f5018e1398b10805700ac429403384e6183c12e8b1080570674015890b00c6008416e885480570abc015803d04ba072c4ae873f02d6059c42787cd1522008442a402b8006206c157802b0102028c09080bd018200dc01982bf0e7e0e741398b1110ad0206015800310360abc3ed806b0312070c0e48c03029200cc39f884f04e6058458887cd10ae0e744a38939057e21541ac824a8057000c40d802b109e0abc1e180630f9a01bc39f818502c2070a037c03717fd018e0ae85ef04fe2b2c4c8402b8006206c157802b0e7e0f0c348403380560abc01b803d0e7e09d404f8033029206bc14f88491222040c035831711ba200a019c03700561cfc424809f04ea00f4157891100662804649863b019e14f2019c03d055e00cc08181c3031201aa019c09f04ea0abc3ed81b31822040c31e809280570abc139818502c6299c2ec821d0fb609440518c11053e18bc18c8ba703cd000e15780330006010c0dc80a7005600f4037813b02c2058c0d781b100d6301c0df80810c7a02dc317808510f221f444280630fa501be015800303760abc0dc80b1007a1df41a780b7014e027c04a81af036201ac00b8043006621ac3ac83c70e7e0dec2378b590bda08c43b981fb03d203ec6124003800606f403780b504461dca05ac00300de249c418802b00660abc00f801b0416039c05180a7103a01ac024897107ee11fc1d2821680df06f44938831005600cc15786b1044602d4435813902d6006c0b3820b00de0254051881d00d607244b8817105360a740f586bd08360ef41df83e1024a0d044f686b283d707ac44888890faa251c44782298d8622320f5c1830f9a213c42b8063928e018a0dec02b055e04dc2d3895c83630c3c2b94139805604e40d685aa827302d415781c902e2088c01986b10eb21cfc0c18095041502d601986b10092088c4938831055e12044c98bbf0f0220744ae4003806600ac15781b103d6000c2c48049042e08a42408917016a0e8c09c84bd0efa107c1dd83e11406273a09cc0330006012424083a3055e245c1fa83730efa103450189cf05420f1c1e28637179102d615789170b0e162401581b1037a)) (q (ReplayFast.packedGroup 6 0xe343168135155d08663a8833d0be9085e60e84070417122427b420981ee0bac27b838d028507f6284815d0a6107ee10d87b283d31a7c27641dd960a1bf404d41bf818230bc061404f8932064c1c38569009d06f6010882a81ff058c090405380a61f4a057c42b084e02ba05bc41d01fd014e05b87e10fba014c35e87c881ff112407f41bb80162b7205bc0b703ba1f7a05bc0b70f8a09940dd87d9131616c413f8a29029212a40de836503d106f63298bfc837702dc3e28265037319944c585b30b7209fc5148bcb0a4e267c103405380a61f640ee81be80a7014c3c241b1884e109421f40538fa606c40ee87df03721f3402984a9145206ec3f041b983620afc1b2843d036206f41c78aa10a2e06e438387dc837306f40d8838f1542170c3ee41b18fa606c43e681b9095207743ef81bd0a461a3c34585970cd20c0c1e6847c836307743ef87d30ca606f42918365036212a43ee8583132e2a841e68b9914161a3c333830283631f743e981b10f0906f60ee87df03f61f4c3ba81fb090e148c0ee87df03fa1f340de81b909521a2c34786670236012c18141fd8fba02dc3e2858306ca207c2a241fb8fa610ec0dc87cd03d707c429c41e983721f320f3c59d162d0786175828a83bb00843ee41c98a3209dc32641c780b6151c2a480230bcd06e63c2805380a61f7207ec1e110e5014e01080b70f8a1f7c0dc87d904ca28f413f815501fa014c5ec866902be2c1a07ec0b70f8a03f43ea87df03721f6413281bd04fe071c3f08155147a1e941c58385057e258421e83590ed20dec6318ce0838f0554332898b17b2149c1dc41b98fbe03f41c583850ca606e401185750fc22e7c15f843f087a248c31e836b0dae2a820dcc52301fa1f540de837b03722e6433983d9060503f647187d901fa06fe16e87de837b071c0de81bf0fc1071e23787d50f0a071c07e87de838f11bc3ea842708e211a405b87c5037a1f84332843f0c5e08fc17687c9065a1f720dfc47109520a9c51487de837b11c40ddc1770fb906be0af836e830b1c4c46e410b8cce19a410340d580fe042a05bc7dd035e02dc06a81bd030a1f843e987a5037613f43ec40ff884e11d407f41bb8fba16c433286850ca606ec0df81c70b060d9458a8cd8838f148c3e68027038e1f544d18784838f11bc1bd863307b20c0c26a8bb2837f194c02d8763004615e42a081490262237436587c7070a2a140f241bd830a262c3f041bb8ca61f7c325827504e609c43a087c706e225e20c2c1850fb906e61d88784830b1af405bc7d30fba06bc3ee81850fb2194c3c280b70f9a160c1b28481132e2dc422085d108522a8205bc0b70fba06143ec86530f0a0e2c345897b0d1e199c334827f0b620c0c0a48579004e268c3ea846f06f60f620d8c6530b060d9424088b3132e247c21484c9154102de05b87dd0f9212d41d681770fc106be01087de830b02dc3ee87c909fa0eb43ef86b50fc102de05b878482fb1b64394870b06fa050e2aa8559043205f209dc5850c7a10a458a86c5190d03260a48404816f032413887a5055e04ec3ec80b7030a050c3ee81af0fc21b44588874104ba1a420d7c13b0fb21e940d787cd01061f4a0d7c1430f4a02dc0c4818502e2032409d87d9028e009415785e50a4227cc28387d3150e26a43a041438f4a04ec0a187d8816f1e9409d87d9016e050e2c287dc816f04ec3ec87a5055e03240d7863b0c5e26c40d880b70146027c035874102c6050a05bc963016e0a7a0d8c7a5055e04ec3ec80c9035e18bc31d89b104e2129c01e84b312aa1d0454387d2835f0abc3eb8067007a2f844aa816b0e81051e1578387079606343eb80670afe2f8209dc7a5055e032413887c902761f340218147031a0e2412c8b570391051e3d2813b0f9a010c2918025088e0abc3e48049028e1f841ce8481035e06c42c487dc836709fc5e68acb170906c60e38a1f074d06be02182af122e00942238049030a1d043ee85891325051e3d28025088e012409d87cd00860abc06482710cb21b4418d8b11139e1d0403e87d282771e9401282af019209c4140813b0c5209a40a38387031a019c608803d0c0a1f7209dc7a5004a0a0413f814902aa04ec2848147983204fe2c68b5082771e9415780c904e21f241c3818d04b2019c16f803d0ace0702064c7d30f8e099c3d28785004a111c09d87df027e1f6404187cd070a1984064827e827f1f1c33586770d11032663c80c882771f243e3813f10ee04ec3f0413f8f8e1f2457280d90fc104ee35a87dc82730c6c09f412f87120bea090c51904c1042e32788b081ff0e0c29280ff11e9040e03085ac81ff042423940e782f2281206bc4bb133903560018784818b029c23b89a30cbe109c0138b6108c22f8c19389bf0bee08ac0858ca6810f0afc272408580c216ba014c589005101f62408367170232a2031c2511075013e1c282fe80570afc153843d06b224e2014c04308260ea2012c01d00520b7c469804e803b00a4012865f014e0abc20a802b081226fc0c4818d003a24ac03580d50216009c52b401d807a0074062402b804a105405382af194500a6012865f014e0abc193864b0052105423080c107e200746494029804a0abc193864b0056029c3018509053e05c402786b10a4615641bc89dd08f60e740148884805700ac01280a70c061ac415783270c6e) (ReplayFast.packedGroup 6 0xd42032c2b100ca047c41440b788ee11cc0358065084e1dfc050871d12820b141ae81df00120d4a052c0a508e21fa43f78787016e1e9c09787fb097e1fd40afca91096a0d8c343868f173205540af412f816e1e9c05287ef08da1fc421384710fd211a4328812f18ba1f3c3fa817d120624e20bec50902aa05f2097c65113fd02de23687f10fde11c43f4812f0ff61944052842708d202dc220412f8fde11b43f8842708e21fa423484fd03561fd205bc35906ca1fd40ad8938814b1fbc23687f1084e11c43f4878708d20e0c224852509720294135875d04c204bc653819103420bfc1cf8513016e10f2135c99306961fe2097c4690f0e11b43f887ef08e21fa406287a7025e0db43fa815b036504be234878708da1fc43f784710fd203143d38383074e0d641b28c0b0fe9031622484b90706010c1c4812f13261e0201fc0250f6a1edc3d78427014e196c01f8b61018a10244b641dd85b228340ee82e102f209ac3a588dd02ae056c02981a908da0a3c16788831142215424082ca859f1ae40de41dd85c205e416c826b137a317c0ee82cf115e221446e815702b6014c0d488a308da0a3c03f859910ae145c240824a85c31d2c3c582d9141a1e8435c817918be1e8a0b9c1730f410b66167817904d626f462f874b05c20b640ee42e185b22b7445742d9921a07e441642cf81ea05e462f82f30cd62e64344868b0b2612dc16c41dd85c225aa0d4c26503b903d607a844703510b2e61d824b86ca194c13f814911ca03ec41e85cb051503d6167804901ea06a60bc88f70a22099459e40f583520b9417781790596092c1968177103603d442b424b8352092c0bc841307e62364502849b11ee1f9c079862105ee0cb441342f785d21a2c07081f285cb0b94177c88102f20b2c3f3889f0352214c1b281eb05ed0596177865311ca33140b280df08810bde47b8a3511b6141c029814911ca0bbe2e585df154d0b960d4817902ee039c47b855b0c42113c3528884859f01240d4824b02f20b3c44788ab0596215420983f30fce228446c8882859f0b3c0d482d780622b7441542cf835208f2165c37b0ab50af65af8052835305e40d4846d11ee18a4238855b06fa1cb415dc703013506a60d488f70a221b6c28641a9857623dc28785110c4218a4283817904fe313436c86fd01360a3c1b086fd0136002c13f814911d227640d482bd11561ae441542bd857a21543838882857b1b0c566881a857723dc31087e70576282c45042bb8fce09f6010889e8497092c51e879a8497074429187a104ca23dc47487931732188428781cf164a0c0a0c2c26b0309091602a878a83a307441eb878a8413037c13a864c83df295402941d180aa1e8c35a879e81af194406b40d184d60b84198886300ea07ba026c67f0592263406887bd068201ac0268244833f04d40ae81b281330d2c2be405581321e8402a813b8d3a0aea04cc66514160152039c66517ee0bbc589405582e61e8402a86650d1612bc4c5879517761e0c33b879f13160f6c2d880530cca1e6c18185cf193a0a740cf80730d4a009c3cb820916ed01ce64e819f0ce61e3a02ac1730f4201543c382ed19560cc4088824a80ab05cc3d0898b0b7e01543c18b0f0765015606c878904e20a040b987a100aa262c2d8879f128e1e6c332868b09521e5409d81d10f1e29fc2128209070a1984039837b1436115c5dc82f101321c0c25241d183e222ca0b9c23d0f3d01563cf8021186a1e843cf81d108d21e5413e879b0ca605cc3c382bd1412015215ec5850ca611a41b2837106d61e3c53e802708e2197c47a88ff08d602ac65e878d02c62e9a13ec1d113160af40dc827d12710af6295836280ab11a453e8049116e0152090c4270856037c1c2857f02410aee1958694856f174c029429d8b0a0b2a0ddc1bb15a50a6e2bd84ff08920e14167429782ca014a145c1ab16fe192c215842907d221a2137c013001200441a9426189320d5a0b4c16900a509761bd8822849f1344402424b865e08ec5db826f173212941fe82ba84830dec23786210c46290c4f9423f973632ac1db84b116a900fe053862f0c6e0ab4624896d0bee00fc3be42318cfe0c7c359407798ae01dc12f422f949a014a115c095037d08961688052844712d45a9421d85a20be210cc2bb025a1b8a0f1ca2303c6089416141fd85ae014a0cdc00307ad054e00187a2827f0b4416b8814805f142411c8235005e054c0fa852d0a1211bc60c813f06f615540fe8219043a079c0cd8454843b18ac22586db05160bac102421986f611bc22b86db012e08120fec35b08de0d2436d8a8b0fa100be49c8219046a08e41bd846f13220e5c01785b506b61ba437581fd1516108c3e84219826a0d6c20587390df21cec11a837b0a1215544c8849f0b6a07f42fa84d70cde0bc43544217884a23d2105c7b719be1e0a104c795084a1e5a0fec5b50b7a0af209ac13511a5050e01289a30f6d04d64f28235023611c44f781fd06b6142409a820b07c62d0407b84f7071a2abc2aa8143132216d415e874f11f5050e0a98a72826b11c42848143026a0822105c1fd13ca08d411d820506b60ca42da899102a61b6a104c38d0aa9050e10584f8826b11c410b83b50a120864386820918aa1a8c35082ed09e613dc245838d0c5a2abc09a8142841311c428484cd041213cc27b848d0916)))) (q (q (ReplayFast.packedGroup 6 0x74e2ea8a0f1155073e4798578836f223c00587fa833709c45e8419586ca18d45158429132e3232063c387000600644188123032a15bc324864b05fe0aa466385150b1d00661568ca9018e15bc00c863708890646329838f135d063e35b876d02a711241c241458a1616d429741298d8606443fc41078fde08fc44140e1835e20d2066c09f037d02c624e85bf131502b621384750355014e00587b680a32a6416682c5020e2cc200ec7a3110a01443e1801d147a228c51a8265015a215c2408c3b00a502b602887c3003a28f4451865304ca09fc0a48a35115a0c5c18f40518162228c0ce824b0b0a02b44578051003a099413f8149110a194c15f83b1037616c428d8c9e816302b427d40af8ca60d94123842b168902b65738051833a014445780838042092a028c6930d0a120c451801d110a194c132827f02920674125858517360a04158825b0d22072c0e1803d03d20b2c15b82cf068e014200ec885016222bc00e80e1105e02bc3e187fd0f460094236808310ae282c08d89e511a612d4333804b041e02b2041c0af0f861ff43d180b1115e020c066412185be1d92058c0e10d2a007600e87a2805719841e5818d00b60e1c2fc89a902410076058802b00fe193c05787c30ffa000c00e8885054e020c15f80d310ae2e1c2378747073210fa015c8a3016202bc3e187fd00561e8c094881711ba052444282af00060a9c32882bf01a604e421f89610312020431e82e5196904a60158885016219e43288161054e06dc17981df050e27f2015cccd102e1e8c0ae8885015e1f0c3fe80b1055e0afc0158139070e308a058c7a3115e02c4066c693114502c63fe80af0f8604a442b80b1102e22140a3801d055e0afc09c8963012a0332094c0b1102e1ff405787c3003a111c15788af0826010c09c8c23070e1a4c02488850dfe228a058c7fd015e1f0c4578693114602c40418884816302bc3e188af0ffa000c4178693114619ac00e844710ae0e1423786610d1612a434488850b620afc3298a97087e02c41cc81288273148406380c1007a0512070c0af0f86054c3fe40b5831e074c53340af8ffa02d445680af105e038425a832c81c302bc41787a3070225143458157102e198c1218225040220c2057c8ad0d26228c0578237065e0cdc07083810d1605240ab8621110a194c0fd831e815f279c3c981cf17321a4c45183a1040a27bc198821301de205c02e82bd040e12a425a85cf0b22165444282710f46194c15f8b8716c623c43a38b7303ae1bbc14b89070aad017625b83dc808f011c02e80ae80032914000402d844a194c57c81d704ee2a142f5802d0335022e4c586650d4e286c24485ce809b080c138867f0cb2080414182c90272013404589b6863f0adc2bc4319884e22620a6c14d04d209fa18bcc4d01ea05e424d8751035223ec2cd89f2861f090c138835e857b1a2c4bd868f0cce0fb413f405f80be187a14ec297057903765db869f01b907a60f48bb70d3e05f41b041e1856e30fa04bc09703c1038e07182048497001c3df41bb8b0a2e9a028c0510375014e125805282cb0594029404d809a014a0f6c29d00a501be037805283c707b40f1413f827e014a0e3c1ed038d0206040805280c7018c02941b7836e014a182ccc500a50106020805281f303e402941a383da068a098c1ed02610bee44e805285f3182402942f78b02014a17ac58b00a50bce4b98052843b087402942ef9982014a08fc11f00a50b965a4805282eb05d402942e18922014a16dc46500a50b6664e805285ab07b460f42d190ce014a167cc8100a50b2e3038052851f175c029428394c2014a135c9cd00a509863fb805284a7294402942518f3a014a126c9c100a5090e12180528407294c029420192de014a0e9c1d300a5076e0ed805283ff07b42f341df8b9a014a0ecc5cb00a5075e0eb8052839b0934029416f83da05ba0ddc20100a506e61018052835f177c029419b83fe014a0b6c1ed05b5059e2ee805282c30b54029415f82ce014a097c16100a503260b6805281430944029402d84a6014a007c3050cb9001e3cf8031000e22ac016876b1056000c3fc8265001e220413f81490142194c3b340a1800e22ac018882b00061fe45cc826504fe067444f8c8b02aa2f640d7402d915a00c441580030ff209943328881001e067434481b90b62227c1418653019209fa007c0a111561e7c003c031110220ac016819b0ff206ec44682d30d7219e415c80070ca2003c34d40a18f3e04bc05083b111010286018882b033a227c0af80a103f222b2097c0311056067405088ad025e057c0fc412f8f3e00c441580a1115a227c44084bf025e214c016830b05622e64345866703f211c40be805312320c0c1688b93009505f62df869f021504be25a81f881431e7c018882b00061fe413286650372227c4408653173228a45cf84a9096e0afc21f81cd0df500b605b80a1016e05f40978813005a2834455402d91021e7c409812f0ca2076445682f5005a2234213847710fe06ac4c2845112fd076635c80b6832306ec446417d85621e7a097c0b70142204c44080b70f3e0ac4043809503f225fc456411f8a3e076207ec3df0bf902de018882a81431fe4001879e801f12ec26082a70ca219e416980a1001e09dc07e801281430ac42138477097a11040328779016e010c57d80c30142) (q (ReplayFast.packedGroup 6 0x16c4179832d047a20b40a9817101d61fec40380b081d70bb4144832f06620ccc11a80eb04bd054e4038411114a054c2bd42f3847a16c4039824701c222841478abb0f8106061768180848f0aa42d88846803f007c3d54073855216c44c5843b00e5085e123813d042d07b63e080f50ff507560f681d500d50bc60c1864102ee058413782928133258404c40cf8022033c21842e78932292a084c31902121382145c82b047a20b20f7c427084a04f412380ed0efd007e3c5819d105606f441681ef0516023c0c1812b05e20b9c00f84fd104d007e011805b0ca61d8c14982c3006e15e42a0838500be007c5f781e485e306f4416877503df06f4416882b0552199447981bd105a20ac27e8827011e016c011819d0ca600dc2bc8149017a2a9407e81ee85cf198c0de8a0b105907be46e87fe832f07bc0d6819685bb12a454b42cd8876248a15ec107035a007213bc4630213042413b42998d3a11e2145c69d090509de34e847284631a74305401d8d6600720fcc1f90039089e282801c844313a400e41ef863a00720f6c31500390756189801c83a70c8400e41cf89ce00720e3c30b00390706188801c825704ac00e41ad863600720cac6bd0039060e22f801c82ef19f400e41618cf6007209ec657003904e632c801c820f19fc00e40ed88ea23e203bc0ed00ed01a62378068812709d4049403f855a00fa066c6530515001600280cc8207191c0ca402f847600ba07ec0230ac500b614b802c80fb0abc09c4035806a01f207cc6830db902163408084816b0a5c05a404184ee0102077c51703a902ae28b80aa81c3148c0e940db856e07b2069c07f03dd02fe32880d281630e1c18640af835a105a047c0171041022e61d80ae80bb0094330844707090156110801c809b1e4c28640378ca60efc264401b8046145c27f82c2802f006c3f780170296202200bc2cd00361fbc4f28b4111b6005c019cbf906fd005e00d87ef059a236c46989e5002e046c0198055003a19fc04585230656095c288817b0aae17b401b88830077008405b403785be1ed4166811b00361fbc0458055003a0cac25a834d0d1e02dc03c85b109ea07b4110403389360bac17481f280370b3400b808b00aa007414080370f6a006c01982b9063601340b0888317362e3c25a811b13ca234c15e868f046e0174077813c806700cc1664031803a1ad4018401b806e006c3da40378f2a023c40482cd01160abc01284470076192431b827504e61dcc0b58037086611fc0618b6505320b8c07c81c08077022c00b82cd00aa007432c8b1111aa00942238049055e0a844e782a302e2025404f803a811f015400e8659002e022c138831b0f2a244c3bd885b055e0094024872312ca273c0b8809500771dcc0c1803b1091005e19580b7011602c404780170c9e220c2918055003a15d463e837902ee12d408d846d143a2c1c34586670fda0c0a058c08b002e193c44182dd00b6015400e832b109202dc011812b02ee11c4506811b11da202426380be811f023c40480b113861ed2058c08b002e193c441880901b61fbc02a801d044e1e52047c08b002e006c3da864f00aa00743ca81470656041c058401b80aa007419580b7047227940bb40178116015400e832b016e1ad44418017101219ac46e8149039d005e19580b7011603f41b682dd00b6015400e845f002e0adc18f80e10bfa0a5c36e886a802f0cac02a801d011602dc35a80fd00b628ac1b682dd08be023c41a86dd02061ed411c82e706d2071c2a0801700360cdc087823107ce04141388106846304ac22f861b04610b9e02a801d08be022c02d82dd01fa0cac05b8a2b011e20d436e86b502560db43b98565020e05da081c05b0866178c3b9408f80aa0074045832b016e1ad407e836d011e158a070c0e101920a5c3b982ef0ada0be441a40e186da15ac17080e0817f117c53482c30d660c243f7408f81fa022c02d843306da015400e845f0a0a1adc3b980bb0fde1584441810701b61e5429084131012010c13c8103011e02fa07ec2cd065602dc04580fd0f6a016c02a801d0ec20b2c39781710fde279411d86b511060d3447040fd8116016c17380fd0062008c38b8435056d0b9e02a801d065604ac05b40fd93ca022c1958233047202dc15b802301fa187a16ec08b00aa0074195863100fe19ec33e88350d5a0b345748761004617440b884050bfa05241ef861f046606b40d287b4859b0cac02a82c9803a02c60bb80b68117022c16480b110f90b2619580b700aa0b1635a801c81632a44441408b90fa0cac05b8055003a0b7435a888280e708f4441406f814210440374055873a0b341958055016e148c16486650d1201cc2d8868b05ce02c4162808b04e20b7c17883ad0f6a116c0f6806d0ef502c616486650d121a2c1ed8073047216dc11d87b5004a292450d8b9901610b9e16483370cca0fea172c23d016d0b3635f87ee851309b414442c991060084440408583b60212162c8090ce21a2c173839d0a46022a154c17700390a1e18185c10cd21d2434586db09162c0212ac65303d607c41b283f30b0623644cb826f0992191c0c8424787360072062c481018908fe1018b9f04270cb444f4203803a1af444f41df8c8a27da05ec429057e10ec21f407b80f602f2055c1d90609024e055842700ae024a02fc41700be31ba0ebc2550b5d) (ReplayFast.packedGroup 6 0x1fec01087f8821300d451e8028806b00d4078c6c3049500d60598031173e00d43e040dd80420a62068cb9f0f4102060e88080818b02cc4b48030816702cc062804d1105031656e808f0167031405980d1006200bc41682a70ca200a4021800105a216c429a873c81a301bc062c0b309fa00a2020c6810081021e04f8086816701341258031005e0cb4145404f809e092c44186c3011d026e24b809784ee117203bc57d01a206841168230808703740218031005e0a2c037c32d15ba22aa027cb9f0061010e018802902ba239c0a28b850c4a09a42de804f0086128a027c4710365010e36c84cb095a01da018c04f027600a40af80430061013e018804f00a9019646d87fa80c3060c03082270585018e09282d5057901560ca88aa809f2b4c0184043832a092a018c031000e04ec027802900860154162882c80ab16ec583404f808600c409d8029009e015454887a0809f013c018405582ba2a440cf8c8b0ff60abc0c688dd025e2052021c0310086013e162800680870194018819d027600a402687a1011e001c02187fb055e0094027805510aa06cc0a4806280ab14240848b5106620cbc108811d022a116a027c025088e0abc09c812b009e063403787d70f59010e00380a10f42015428480070f42067413288db019605240aa82e902121b6c36f88550ea21c040218589038a05c4502809b0ab2155c22681e70be90156095818302360674132805510aa0314447846d066e025c0a088d3102a0b7c174810707aa328400e405582360a044f280cb041e0b7c05982eb020e0154078417b81ee116a032c0290d2620b2018c06500622b540324159844e0212032c065009a1f02032c159011e05ec3d0813b0052056c0d9847111be2f343158a7106b2046c4f288d3046e2cac0f984a9049e019421e417b827600a40afc4b512f6237a0acc0290f5613f4416413b83f20b2206eca910051020602687a080e304e40c48070809b1a4c014c02904fa08fc45040298102067413e88a1005212d4413811b0f360134012846d0d1613e419b88d30c4601e406e820f049e116a026c827005209f44508081033a1fd402689e511a608ec1a6404d904e00a413e88a10fea013444f4113823612d42388b9b0d1613e43128667080609fc0f482870d1d020613e88a100522e7c101808081db044c26e4081805209f44508b9f04fa228401487bb104e02041c581211112005c3cd84b5027604e405380ed098e1a3c3c9868b04460f4c0854121823612d4583846d171e2e6c34584f90cce02661e984ea810309f44508029023612d4427847114162e6c0a684f90cce100c251402982be04840ac887d03e21e6c1578043179e0204014860d00920d9c1c3818d0c0a2f8c05182a481030204581827d1142199404c408182420564040815e8243057c4278159160609f4450879b004a0abc51484b7095e262c44f8121176e05d634f8206824302842e78303116a18cc090415f96061eec1d68213104d056658187f504261afc413412f835a0a52040c79b055e010c43e8917082604bc040807c825f04bc0af874c8277209c3dd83c10fe901d609c8271035a01d4150809502e207da019c0cb11b60bac01940d18b4616842be409994621a2203ac139035a0a8a038c1d3054101365a0804d065e0cc403a8158809b1afc02680d1101e041c00b879b05be05d408e833700f201c404c8181034a00742f688db096a1a2c27c82570c4211c4236817b0aba04ec1be41a58c5e18f409e888908da13e42548443087e0d642408c17109d060603c84c70445026603c812b03060074263829109ea11a4238846d0952213c04c888882eb0d344f24159965e2384106832e82a72e6c0f4414f804220b209dc7290e5a09b415d413588da2d3a08bc43706e2204465641118a2e0a5c182820904c104263d0850903f60e2c0138471026a148c01787c105be042460c837b02e2257c2f681110ff60bac46d8bcb040a27942038914822304e415781df053e326c00e4109805e223c09e87c1004a1fec175801706ba131c08d80f188e20cdc148845a8167314440a406d8306089c0b081d705fd01a600189c30f81019e2b7806704c6000c47487c080cf22ac1878815032a000c3e082b90002228413380f1042a23743c98205029201b418f86370add019623b888e806b22840178035036620b40ae81cd02921e8442a882d056220ec455403591060e2c450802f105a00d43fd826511ce09fc0a48713102a04fc3d08067111e109c23b84bd00ca01ac10e8175079e1102033c00b016500d6017882d00061e82017c017021222843d080d9102a1afc3fd83ad0f8200941578447005e04442848049006a01a43518b50806b0abc42a81b30902010c0a4815d122e020412687ad16ca00d4035402f8f421afc3fd83ad0f820abc01280d9102a0cc4197810f00ea019c2848393005e087c42a402f805e01a426c845a80cf0e1c197823306560abc0c68067007a1bd405b411185be0bb43fd827104b1042609d832b05c903ae20e810881c30eb43e040b180e6103430f407385520cb412280eb048e08f42d882a900e60a3c07088a1065a20b400b81110f8216240f883f307d22bdc02183ab06b21cc411e80b119161fea088c1590472264419b811702222c3c54f81a5029e0602075c23d07d201cc1238af70b420384450828f0552))) (q (q (ReplayFast.packedGroup 6 0x1f040368115111e0ab41c38069102a256c04a8ac70c5623a200cc02f006200540368115009e22aa00ac02f00ae02d401882bf024e00641568087070e0cb412580151386064c6128812816b31d4332806d006204540018247070a0164446898b099e16dc2df8b9b19cd016610681310411015e63a802f006201b408a804f048e0e1402d8259061e0ab40308b9f010e016402b403183a200c2015c07f0056007a049c14102c6312a018c0ab012602bc3c580310f061e7c21a82a8806302ac01880bb02561e7a057c1950f3d024e3d08031070e016c04985b1028a05ac65e804d119a1e22049c031070e01b402d825900c2024c3cf40138852037c0d68193049e047c00940ab83a20344122832d0f3d01961c3806d00b6091c08780650709024e02d825900da008c130810f0292093c46e80df0f12081c326408581fa068c11f4057870e016c0788351016a064c02b406581260712030c275102209c4078805987fe0682018c1d100621e82022c2a700da091c0f581f1034e058c5e440318d0a09dc0184041810a001a018c787006200bc0208059056a011451a8782808b087c0c1805b00da08c40b8804502be061c09d80df06a201841c2851d03de0bc4046864c80c308c40c1805b055205b41494059806200bc0fc4041806200bc036826103f202da018c78704ca23ac01840358192093c0b4818300b601b41608353040a043c0e28161044e075c030403182a601b4130879e805f00bc01887fb0d7e20b2018c031005e2e7c020803500da02f405b82bf00b601b4011803704aa2adc119829b09fe047409b80af0eba02c4478403580b601b401a80b68083207c020806d18ea08e2020c23100b2007a018c245005f09ac08b87fb005e00c4020814900c901063fd80410462027651a87c0808301b405e821f024e0afc132805b0472057c08e81c50b4223a43e082b1036a063c06081c30f5a027440e4035804602f411f40318ff60994475802f00b601b405e8185027e20540188af7038a044a018c05b019e01b40b580ab01e201043d6816b04f200d2017c8ab0062207c01740eb81d606ca017c26511d21f04158802e8063002c4478477084e0764224803110fe2054455805b00da008c01b80b305ee00b4437416d8462016c036822f02be168409d81fe822f045c3fc826b04ca2e7c475816c833328d4125416d857e199402d806d04da047405e8a2917322eac0e284b701be164410c40cf80da057c10081c4805f096c036824d00b6008c0b88037005e08fc0af81c30396123c2148187007a20c41a8806b013a210c06780c10c8a10e4556816d033109de0a488db0f0d072634181c884d709ac3cf426d98ea0602135c7a1022f2e7c1964113828a0602000c117000104460888000805300a40894037806e00020c8c191000102ae055800084ab0954000410382060002133cc5b0001006e00d800080bb0174000402d805a00020ddc1bb0001098618f8000805700ac000408b811600020f0c1e1000102b60568000816b02d400040c9819200020b4c1690001097e61d800082cf059c00040db81b6000212cc3050001095e167800082cb0594000424f852e0002069c0d3000106ae0d58000849b0b2c00041c9839200020a3c147000103fe07f800081ab0354000424789c6000203fc07f000102ee05d800083d707ac00042438052173a11fc53d000108e6202800081fb03f400040ef81de000211ac4bf000108ce4cb8000834f069c000423187960002117c7670001016e02d8000845b157c000422386da000210fc533000108765bf8000842b0bd4000402380460002109c29d000108465e18000841b15e400042098d960002103ca85000108161778000840700a4183420185c200020fbc2db000107a616c800083cf2e1c00041df91b20002072c0e500010766663800083a72aac00041c5990e00020d9ca9d000106be4ec8000835b09ac00041a597ea00020d0cb6d0001067e2bb800083372b0c000418d80520c0a0c4c22f00010606472800082e326a4000416b83b200020b1c5c90001057e2a3800082bb058c000415b82d600020aac583000105160d780008283176c000413b86d60002092c53f000104761b88000821f150400041098a860002078c549000103a62a28000819b146400040c58a2e0002059c2b7000102162c280008107193c000408186ca000203bc587000101b6329800080bf0004011865306ca138c24089970199015e08f823105fd013e000838700b6194c011803705ea0adc2a08385060a1b2c40886d7013e244402b8010809b000432984290335010e000805b0ca615240368c86807f00040c1805b0ca6008c15b812b063e00dc02f82c2806b000402d83050ca600b40428a8501be03a432640318002016c271836d05ea01da017c00100462e9a014c523000300040598031173e00ba000c001011e00a4163888280530004059802909fa013a000c109006a02040148043009a00fc17d8001010500fe01f80490052000c15680b30062010c07885e5173e1f0442a800109020894121810f1062031416e820081e300a40a184fd111d00fe014844708ee268c559802700020e2c01f404d810200d4001802900860c3c000804d01e21f0208ac003055a11dc32d80a7000a195458c4035806a0426026882d016603740184035805200d40ad83630212) (ReplayFast.packedGroup 6 0x2e446800b0ff1004636180098022220c008800904aa22aa008c0130022006c004801480370fe400d4013801207e2008c795001209543cf40098022220c00080110012223c02480130902006c2548055026a10040ef88aa8037120410e40198002070409c8107044a197200bc4810102005a008c013003212d451480108033097c04084b50d1e16c40c081490701002600480ad1105005e0aa81e08013004c056847b0012006415680170cbe029c091892b081200e40614019888e0e2c19587b5173e283425a868b12f618843f7800102f226f4146855903f603cc1be83010e3e1cb2004cb9f0011004e3d080190f2a020425a801307021e7c0a48155031100663ca800101fe020403b80190092006c155800704b60e940d2878d04ea2e7c09c80710151006e04084b50f0e099413f868f029216c40744019815a1e5200bc47b0c01004e5168782800b190432480c51895000600280130002005c00f8015865a2202009c001011e001c19680058002023c0028001002306544404009832a001a002c001011e001436180011101001668280018026000411e82d68003005400880010036007400c8013017200aa000c013002a01fc01d8387005e00040cf80b7002a0064009807f00760e1c017800109820044002826304e609d4016800911d60392016c8e90e890016016806d0062005408a8385055a0064009807f00760e1c01784c1098603540238c4b000a031c21081d3078e05240df8193012a30945638088805f0054036802f0c9609cc13a826706a2110a017c013002a0e1c01d806d00220064016807f007e0e1401b80d5005e0b4c19c8044808f01fc0494045884200c41c283871892025456381431386202a01bc03700b20a6201fc03100da016c23b8b3503c900ee1c3807f00da10a425d86ef01aa09d413383c4805f01fc34d819b0282312a016c031011600b200ac013005e0b1400a80b6805f004c0178045002a00ec01f8031017e0afc15382b30087079c036843f1862011c0df403f806202fc036805b046200fc01b822f045a21ac108403f80620afc03682cc807700c40998012806f05040b18284805f004c06e801580260054569402d8022004c01880810902088c10f81a701de035c0d1401d95a6004a00ac01315ba0054008802d005e00743f188e8805f00c423b80eb005a004c00a801100fe00c4036805b08ee109c0f2826311d21e9c43f87a8805b004c011c6c3000d00560098add002a04a200ec0530f4d0056018805b08ee1124213804303b20052008c0130076004c0b3801100420e1c03f806d00b6034c25d800101e2044445440118026004400e82c5016d0076009801105ca004406e80128023004c56986c300221f8c64287f90e26204a008c0d3098212ec0b3807f15ba07f4569805b04b200c401680df002a00443ae800b0eb100464218253002209443bc833b067e076c0dc805100f50056018805b08ee112438280968027004c00a801d005e02dc00dc1830062016c0958023006e0a4c178801b00be0e1200dc03108ee006a017c015003a004c05b818300da016c0958023006e02cc130856505260bc412c811100ca0d4a00ec01303f2004c00a801d005e065401ac24b1386204a017c1c100da00c408a82ad0306016c138804d020e04bc4ad809f0146018c080401d8026015400a8013032a00c4187802e802b004c00a82a9007e02da00ac015002600fc02787fb105a00740a58814803b007401a809c809f015c02780b7030600c4036805b0256008c01b829305860bc41c28477084e079417381e304f628ec22081cf047e2e8c09285ae80af007405b4035820e060c036805b046205c401a816d044e057406f864d0f6209e40e283bb03fe043a00ec107030600c4036805b0256008c14982c3006a015c21481c90086065c2408459003900d602d8293006201b404581710d6e00d41c2404f8eea091a01fc0150026065401ec1990ff1005600980150ff600f401f8815029607e4416403f80620afc0c1805b0086013c0a2816b15ed00f600a8013007a22aa00ac013002a00fc164404f80b600c40c182bf008601b412c8159038a03c4109814901be236c0c88ab6808701b421480f9039207641e2403f8026005405b803d80da093410a803e802b07e40ca8015005f28344094015805e01b402d8107038e089414180150eea0e1412c80359812079200ac015030601b402d8107038e0894141877504b200d406f81490c9a098c13f4035830601b402d8259008603e41e2402f80621204111821f006a10a40d54015830600c4036805b056208c40b88169039a033c0e581c3085205dc01e818b030e19340ea806b10620f14048808d04420432009c02f002a004c00c801f009e038202bc06d00b6008c01b8084809f013c05b8031057e00641c3806d00b6008c12a801b070a0a4c3088058809f02dc00c806d009e017402b801b8046016c01b8019070e00c403689a3014e109c23081d90812041411f826f02de064c00d405d803200c4036847700af262c1c285b100b1013e12384b50b621a3200cc03101160172009c015005e00c4009882d01b220540a380e0802700c4017806d00b62e7c15f898b0b62096403083f9002610fa00ac031005e0ab40018387002a019c3e081230032013c15f808719521eb40c98c2513862052027c0310006)) (q (ReplayFast.packedGroup 5 0x1400a800b0f8208d4013885508e2279401987fb02860abc2f2807505c6205200ac003003202da002c003016e0084000800d000602dc00b8027001606bc03687c110aa010406d81f702d211c4084813b000a00544478477085900660a7800b80060064234800b016e11b400d81ab015a0554081401b801a0004238846d004e212c4d180a502f206a200cc00b07de002c001800d016e005c61b80030002206c25a8b9f14161e4c3478b9b02161d0c20183d9009613c41bd80ec8017002c23684710032006c3d780ad0f6d006e000800d000611c423684690d0a01b411a8025004e212c05284270b8e1afc220813d027610b423e40198006003400087ab046a206a005c00b0032282c4f2862504fe07d45834019801612d408d88d3066e13e403c820f02f623b200ac00106f602cc02080a103ee05a41ac81090722141c200872b16a1002e001824b0f56054c0068003000208d440d804100da02cc0fb816904ae0804005811d02122a943ad8649090e12d45068a0b0d1e1ffc33387bd031a27a412e83d88027047448e8258801f0dec1208202801b000c047800f001a2e645db8011096e05d2008c68b02fa1a3a006c17300220034007811b096a00a43c780ad116e282c5cd833709f22c1c333823b0131003e001800f01560b22007c00f002307443d0400f80060034014878f016e07a43c18121015a1e5a006c0030f15002600181bc800f071448e4003800607e4001806f000e000c0048157131616dc2df827f04d21062004c0010cca00244c58b9914520cb442987930486080c3a188b50d4a0dec07b84da800f092c19680038006001c5694003800e00340078003055a0654455824b096a28b450680191025003e003800f00020cac12587f901ea039c24d81dd029a03cc10d86db0e360c02007c007032900360578007801a0b1c0068007001e0004004802713460ab400885e504510046004817e801f0f5c006cd05000e03440008009055a009c4d18b9f10aa1794447400b819a093c0844007800e0b1c003802300161b0c01e400b8002002404180d30d8622a400687f9103e0802003c007000200245cf88550ff607b43e084710be2126c35182fd1836038a003cd0501a2001c020800b04b60ac45cf87fb036e099423b88db0292070c1a281b48017034400082b1000e010412d806d0012009c5cf87fb036e109c23b88db087e026c25e814910fe18fc31c81c3102a0d1c2f54009802a004c005801b055a000c00480810902097c00880d702ca00040088009010201fc01a82d301f6003a005c00b00370b1c004400b80162b4c004400b802202b4005401595ba0022009c0110f3d) (ReplayFast.packedGroup 4 0x4001808e8003000c0008005001202dc1d682a88003000c00282e50006000400280b704aa009c00387c10f5e002c3d3820b002600342548010801b003400282bf03ce003a009c00d000600041bd846f016e001415f80b30026003c2548c0d12f62e6431983d90a0209fa007c00d000a0afc03688f1003204b440c400b800600040048005016e09543d780270d7e032c10b87b700162e6400740078006003400280b700da02f415f8041000e05240ae815b01be10fc22084a9038a236c1c087fb00fa09242fd80b080130024000800d000600144168015016e0954013881b002e1f944d18823029a00642548a29055100660068001000a01b405e82bf087a10fc0e284210b2204641548a2909aa12dc25140178006001412a882d002a067414082b3002e01cc000800d033a001415f800b01ce004c1154017801a001415f806d11e206c402140158012000c3d58015000f000c05b8041000d0056001800d000a0afc036882d0f5605740ad875b11e212a440f87e517de01f41578a2900e1001e006800500da02f415f81bb000e08fa005c4ef0b6e16fc20c815111b500160028015086a000c0068015016e001400b811b066e0cc411b801b00420034000811b004e002c42a81f3168203dc07987fb13462eb44474005800602dc010800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h33 h52 h56 h58 h59 h60 h64 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4052,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,Z1125,Z2011,Z2841⟩,⟨⟨(R u71 Z367 71),(R (R Z4136 u42 42) u56 56),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1341,Z2264,(R u121 Z3149 121)⟩,⟨(R u71 Z742 71),Z1577,(R u128 Z2475 128),Z3427⟩,⟨(R Z943 u3 3),(R (R Z1791 u3 3) u33 33),Z2683,Z3938⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4070 u42 42),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1163 71),Z2064,(R u57 Z2923 57)⟩,⟨⟨Z523,Z4156,Z523,Z523⟩,Z1389,(R u101 Z2317 101),Z3226⟩,⟨Z791,Z1597,Z2537,Z3613⟩,⟨Z976,Z1865,(R u101 Z2729 101),(R Z3958 u12 12)⟩⟩,⟨⟨⟨Z186,Z4100,Z186,Z186⟩,Z1209,(R Z2167 u74 74),(R u121 Z2939 121)⟩,⟨(R Z595 u74 74),Z1475,Z2372,(R u128 Z3304 128)⟩,⟨(R u65 Z851 65),Z1644,Z2588,Z3706⟩,⟨Z1017,(R u101 Z1895 101),(R Z2776 u56 56),Z3997⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1232,Z2219,(R Z3050 u124 124)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1554,Z2411,Z3325⟩,⟨Z891,Z1749,Z2625,Z3900⟩,⟨Z1067,(R u101 Z1933 101),Z2799,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R Z2034 u56 56),Z2855⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z749 71),Z1582,(R u57 Z2490 57),Z3488⟩,⟨Z948,Z1817,Z2692,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,Z1393,Z2329,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z806 u78 78),Z1605,Z2551,Z3644⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z1869,(R u101 Z2740 101),Z3983⟩⟩,⟨⟨⟨Z247,(R Z4105 u42 42),Z247,Z247⟩,Z1215,Z2181,(R u121 Z2943 121)⟩,⟨Z599,Z1496,Z2383,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z864,(R u128 Z1650 128),Z2592,Z3813⟩,⟨Z1021,(R u101 Z1901 101),Z2784,Z4002⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2223,(R u57 Z3111 57)⟩,⟨(R u7 Z710 7),Z1558,Z2424,Z3352⟩,⟨Z903,Z1754,Z2639,Z3910⟩,⟨(R Z1074 u69 69),(R u101 Z1939 101),Z2804,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),Z2052,(R u128 Z2887 128)⟩,⟨⟨(R u65 Z430 65),Z4146,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1373,(R u37 Z2287 37),(R u128 Z3186 128)⟩,⟨(R u14 Z761 14),Z1586,(R u57 Z2503 57),Z3506⟩,⟨Z956,(R (R Z1839 u52 52) u164 164),Z2700,(R Z3949 u12 12)⟩⟩,⟨⟨⟨Z178,Z4080,Z178,Z178⟩,Z1177,(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨Z577,Z1437,Z2343,(R u128 Z3247 128)⟩,⟨(R u1 Z817 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩,⟨Z1000,(R u37 Z1879 37),Z2753,Z3988⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4109,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1221,(R (R Z2191 u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z641,Z1528,Z2389,(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u26 Z869 26),(R u101 (R u65 Z1692 65) 101),Z2607,Z3821⟩,⟨(R Z1046 u5 5),(R u37 Z1907 37),Z2791,Z4007⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),(R u60 Z2240 60),(R u57 Z3118 57)⟩,⟨(R u7 Z720 7),Z1563,(R (R Z2456 u64 64) u176 176),Z3382⟩,⟨Z917,Z1758,Z2644,Z3920⟩,⟨Z1083,(R u37 (R u7 Z1962 7) 37),Z2824,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),Z2057,(R u128 Z2899 128)⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z4151,(R (R (R Z514 u3 3) u9 9) u12 12),(R (R (R Z514 u3 3) u9 9) u12 12)⟩,Z1381,(R u101 Z2310 101),(R u128 Z3200 128)⟩,⟨(R u14 Z773 14),Z1591,(R u121 Z2523 121),Z3550⟩,⟨Z966,(R (R Z1844 u52 52) u164 164),(R u37 Z2710 37),(R Z3953 u12 12)⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,Z1193,Z2154,(R u121 Z2935 121)⟩,⟨Z582,Z1447,Z2356,(R u128 Z3294 128)⟩,⟨(R u65 Z843 65),(R u128 Z1636 128),Z2573,Z3689⟩,⟨Z1006,(R u101 Z1889 101),Z2770,Z3992⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4114 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1225,Z2201,(R u121 Z3038 121)⟩,⟨(R u14 (R u10 Z653 10) 14),(R (R Z1547 u78 78) u90 90),Z2401,Z3320⟩,⟨Z877,Z1712,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨Z1056,(R u37 Z1911 37),Z2795,Z4011⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4132 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1280 121),Z2256,(R u121 Z3138 121)⟩,⟨(R u71 Z733 71),Z1569,(R (R Z2461 u64 64) u176 176),Z3388⟩,⟨Z926,Z1765,Z2676,Z3928⟩,⟨Z1106,(R u101 (R u71 Z1988 71) 101),Z2834,(R Z4046 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4053,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1126,Z2022,Z2843⟩,⟨⟨(R u71 Z368 71),(R Z4138 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1353,Z2267,(R u121 Z3150 121)⟩,⟨(R u71 Z745 71),Z1579,(R u128 Z2478 128),Z3430⟩,⟨Z944,Z1799,Z2685,(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z525,Z4157,Z525,Z525⟩,Z1390,(R u101 Z2320 101),Z3231⟩,⟨Z801,Z1598,Z2541,Z3632⟩,⟨Z982,Z1866,(R u101 Z2732 101),(R Z3959 u12 12)⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,Z1210,(R Z2168 u74 74),(R u121 Z2940 121)⟩,⟨(R Z596 u74 74),Z1482,(R Z2377 u78 78),(R u128 Z3305 128)⟩,⟨(R u65 Z853 65),(R u128 Z1647 128),Z2589,Z3753⟩,⟨Z1018,(R u101 Z1896 101),Z2780,Z3998⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2220,Z3105⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1555,Z2414,Z3327⟩,⟨Z894,Z1750,Z2630,Z3902⟩,⟨(R Z1070 u69 69),(R u101 Z1936 101),Z2801,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1132 7),(R Z2035 u56 56),Z2856⟩,⟨⟨(R u65 Z424 65),Z4142,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z751 71),Z1583,(R u57 Z2493 57),Z3500⟩,⟨Z950,Z1818,(R Z2694 u124 124),(R Z3945 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z4075 u56 56),Z141,Z141⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z535,(R Z4163 u56 56),Z535,Z535⟩,Z1425,Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z808 u78 78),Z1606,Z2560,Z3645⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z1870,(R u101 Z2742 101),Z3984⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4106,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1217,Z2183,(R u121 Z2944 121)⟩,⟨(R (R Z625 u5 5) u9 9),Z1497,Z2385,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z865,(R u128 Z1651 128),Z2593,Z3816⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),Z2786,Z4004⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1248 57),Z2228,(R u57 Z3112 57)⟩,⟨(R u7 Z713 7),Z1559,Z2430,Z3353⟩,⟨Z906,Z1755,Z2641,Z3914⟩,⟨(R Z1075 u69 69),(R u101 Z1940 101),Z2805,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4061 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1143 7),Z2054,(R u128 Z2890 128)⟩,⟨⟨(R Z436 u74 74),Z4147,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1374,(R u37 Z2290 37),(R u128 Z3187 128)⟩,⟨(R u14 Z762 14),Z1588,(R Z2511 u33 33),Z3524⟩,⟨Z958,(R (R Z1841 u52 52) u164 164),(R u37 Z2703 37),(R Z3950 u12 12)⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z1182,Z2144,(R u121 Z2932 121)⟩,⟨Z579,(R (R Z1442 u90 90) u124 124),(R u14 Z2344 14),Z3263⟩,⟨(R u1 Z821 1),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3665⟩,⟨Z1002,(R u37 Z1880 37),Z2758,Z3989⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4110 u56 56),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,(R (R Z2193 u59 59) u171 171),(R u121 Z2980 121)⟩,⟨Z644,Z1530,Z2392,Z3317⟩,⟨Z871,(R u101 (R u65 Z1698 65) 101),Z2613,Z3823⟩,⟨Z1050,(R u37 Z1908 37),Z2792,(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),Z2250,(R u121 Z3132 121)⟩,⟨(R u7 Z722 7),Z1564,(R (R Z2458 u64 64) u176 176),Z3384⟩,⟨Z919,Z1760,Z2645,(R Z3922 u42 42)⟩,⟨Z1088,(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1149 7),Z2058,(R u128 Z2900 128)⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z4152,(R (R (R Z515 u3 3) u9 9) u12 12),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,Z1384,(R u101 Z2311 101),Z3209⟩,⟨(R u14 Z774 14),Z1592,(R u121 Z2525 121),Z3609⟩,⟨Z969,Z1846,(R u37 Z2712 37),(R Z3954 u12 12)⟩⟩,⟨⟨⟨Z183,Z4092,Z183,Z183⟩,Z1196,Z2164,(R u121 Z2936 121)⟩,⟨Z592,(R (R Z1469 u30 30) u157 157),Z2361,(R u128 Z3298 128)⟩,⟨(R u65 Z845 65),(R u128 Z1639 128),Z2578,Z3690⟩,⟨Z1008,(R u101 Z1890 101),Z2771,Z3993⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4115 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,Z2205,(R u121 Z3039 121)⟩,⟨(R u14 Z656 14),(R (R Z1551 u78 78) u90 90),Z2404,Z3321⟩,⟨(R u26 Z879 26),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨Z1058,(R u37 Z1913 37),Z2796,Z4012⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4133 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1282 u90 90),Z2258,(R u121 Z3142 121)⟩,⟨(R u71 Z736 71),Z1571,(R u128 Z2464 128),Z3390⟩,⟨Z932,Z1773,Z2677,Z3930⟩,⟨Z1107,(R u101 (R u71 Z1997 71) 101),Z2836,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1127,Z2026,Z2850⟩,⟨⟨(R u71 Z369 71),(R Z4139 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1355,(R Z2270 u124 124),Z3158⟩,⟨(R u71 Z746 71),Z1580,Z2483,Z3445⟩,⟨Z945,Z1813,Z2686,(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R (R (R Z2086 u9 9) u33 33) u42 42),(R u57 Z2925 57)⟩,⟨⟨Z526,(R Z4158 u56 56),Z526,Z526⟩,Z1391,(R u101 Z2322 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z802,Z1603,Z2547,Z3635⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z1867,(R u101 Z2734 101),Z3980⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,Z1212,(R Z2169 u74 74),(R u121 Z2941 121)⟩,⟨Z597,Z1494,(R Z2379 u78 78),(R u128 Z3306 128)⟩,⟨(R u65 Z856 65),(R u128 Z1648 128),Z2590,Z3756⟩,⟨Z1019,(R u101 Z1898 101),Z2781,Z4000⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4120,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2221,(R u57 Z3106 57)⟩,⟨Z705,Z1556,Z2415,Z3328⟩,⟨Z897,Z1752,Z2633,Z3906⟩,⟨(R Z1072 u69 69),(R u101 Z1937 101),Z2802,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2048,Z2857⟩,⟨⟨(R u65 Z427 65),(R Z4143 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z754,Z1584,(R u57 Z2497 57),Z3501⟩,⟨Z952,Z1819,(R Z2698 u124 124),(R Z3947 u12 12)⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z538,(R Z4164 u56 56),Z538,Z538⟩,Z1426,(R u14 Z2333 14),(R u128 Z3239 128)⟩,⟨Z811,Z1614,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩,⟨Z997,(R u37 Z1873 37),(R u101 Z2745 101),Z3986⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,Z1219,Z2185,(R u121 Z2945 121)⟩,⟨Z637,Z1498,Z2386,(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u26 Z866 26),(R u128 Z1652 128),Z2594,Z3818⟩,⟨Z1023,Z1905,Z2788,Z4005⟩⟩,⟨⟨⟨Z334,(R Z4124 u56 56),Z334,Z334⟩,(R u57 Z1250 57),(R u60 Z2229 60),(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),Z1560,Z2432,Z3359⟩,⟨Z909,Z1756,Z2642,Z3916⟩,⟨Z1076,(R u101 Z1941 101),Z2806,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1145 7),Z2055,(R u128 Z2893 128)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,Z1377,(R u101 Z2304 101),(R u128 Z3188 128)⟩,⟨Z768,Z1589,(R u121 Z2516 121),Z3545⟩,⟨Z961,(R (R Z1842 u52 52) u164 164),(R u37 Z2706 37),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨Z180,(R Z4086 u42 42),Z180,Z180⟩,Z1184,Z2145,(R u121 Z2933 121)⟩,⟨Z580,(R (R Z1443 u90 90) u124 124),(R u14 Z2345 14),(R u128 Z3292 128)⟩,⟨(R u1 Z825 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3668⟩,⟨Z1004,(R u37 Z1885 37),Z2760,(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,(R (R Z2194 u59 59) u171 171),(R u121 Z3036 121)⟩,⟨(R (R Z647 u69 69) u78 78),Z1535,Z2394,Z3318⟩,⟨(R u26 Z873 26),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨Z1051,(R u37 Z1909 37),Z2793,Z4009⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4130,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1277 121),Z2251,(R u121 Z3136 121)⟩,⟨(R u7 Z723 7),Z1566,(R (R Z2459 u64 64) u176 176),Z3385⟩,⟨Z922,Z1761,Z2646,Z3924⟩,⟨Z1089,(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),Z2059,(R u128 Z2902 128)⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,Z1387,(R u101 Z2313 101),Z3211⟩,⟨Z778,Z1594,(R u121 Z2529 121),Z3610⟩,⟨Z970,Z1848,(R u37 Z2714 37),(R Z3955 u12 12)⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,Z1199,(R Z2165 u74 74),(R u121 Z2937 121)⟩,⟨(R Z593 u74 74),(R (R Z1470 u30 30) u157 157),Z2366,(R u128 Z3299 128)⟩,⟨(R u65 Z847 65),(R u128 Z1641 128),Z2579,Z3691⟩,⟨Z1009,(R u101 Z1891 101),Z2772,Z3994⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2217,(R u121 Z3040 121)⟩,⟨(R u14 (R u10 Z659 10) 14),(R (R Z1552 u78 78) u90 90),Z2408,Z3322⟩,⟨(R u26 Z882 26),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R Z2620 u59 59) u179 179),Z3868⟩,⟨Z1060,(R u37 Z1915 37),Z2797,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4134 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u26 (R u10 Z1296 10) 26),Z2260,(R u121 Z3143 121)⟩,⟨(R u71 Z739 71),Z1572,(R u128 Z2467 128),Z3424⟩,⟨(R Z938 u3 3),(R (R Z1787 u3 3) u33 33),Z2679,(R Z3932 u56 56)⟩,⟨Z1123,(R u101 (R u71 Z1999 71) 101),Z2837,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,Z2029,Z2853⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1358,Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z748 71),Z1581,Z2488,Z3446⟩,⟨Z947,Z1814,Z2689,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4073,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1392,Z2325,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z803,Z1604,Z2548,Z3641⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z1868,(R u101 Z2736 101),Z3982⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,Z1213,Z2170,(R u121 Z2942 121)⟩,⟨(R Z598 u74 74),Z1495,Z2382,(R u128 Z3310 128)⟩,⟨Z859,Z1649,Z2591,Z3769⟩,⟨Z1020,(R u101 Z1899 101),Z2783,Z4001⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4121,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2222,(R u57 Z3110 57)⟩,⟨(R u7 Z707 7),Z1557,Z2420,Z3351⟩,⟨Z902,Z1753,Z2636,Z3908⟩,⟨(R Z1073 u69 69),(R u101 Z1938 101),Z2803,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),Z2049,Z2858⟩,⟨⟨(R u65 Z428 65),Z4145,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2285 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z758,Z1585,(R u57 Z2499 57),Z3505⟩,⟨Z954,Z1822,(R Z2699 u124 124),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4078,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨Z545,Z4167,Z545,Z545⟩,Z1428,(R u14 Z2339 14),(R u128 Z3246 128)⟩,⟨(R u1 Z814 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩,⟨Z999,(R u37 Z1876 37),Z2748,Z3987⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,Z1220,Z2188,(R u121 Z2977 121)⟩,⟨Z638,Z1499,Z2388,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z868,Z1653,Z2606,Z3820⟩,⟨Z1028,(R u37 Z1906 37),Z2790,Z4006⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4125 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1253 57),(R u60 Z2231 60),(R u57 Z3117 57)⟩,⟨(R u7 Z719 7),Z1562,Z2435,Z3372⟩,⟨(R Z911 u90 90),Z1757,Z2643,Z3919⟩,⟨Z1080,Z1958,Z2817,(R Z4041 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),Z2056,(R u128 Z2896 128)⟩,⟨⟨Z512,(R Z4149 u56 56),Z512,Z512⟩,Z1379,(R u101 Z2307 101),(R u128 Z3199 128)⟩,⟨(R u14 Z772 14),Z1590,(R u121 Z2519 121),Z3547⟩,⟨Z964,(R (R Z1843 u52 52) u164 164),(R u37 Z2708 37),(R Z3952 u12 12)⟩⟩,⟨⟨⟨Z181,Z4088,Z181,Z181⟩,Z1187,Z2148,(R u121 Z2934 121)⟩,⟨Z581,(R (R Z1446 u90 90) u124 124),(R u14 Z2349 14),(R u128 Z3293 128)⟩,⟨(R u65 Z840 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2568,Z3670⟩,⟨Z1005,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2762,Z3991⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1224,(R (R Z2195 u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1541,Z2395,Z3319⟩,⟨(R u26 Z875 26),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨Z1054,(R u37 Z1910 37),Z2794,Z4010⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1279 121),Z2253,(R u121 Z3137 121)⟩,⟨(R u7 Z725 7),Z1568,(R (R Z2460 u64 64) u176 176),Z3386⟩,⟨Z924,Z1763,Z2674,Z3926⟩,⟨(R (R Z1097 u30 30) u150 150),(R u37 (R u7 Z1974 7) 37),Z2833,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2061,Z2908⟩,⟨⟨Z522,(R Z4154 u56 56),Z522,Z522⟩,Z1388,(R u101 Z2316 101),Z3225⟩,⟨Z790,Z1595,(R u121 Z2532 121),Z3612⟩,⟨Z971,Z1860,(R u37 Z2716 37),(R (R Z3956 u12 12) u56 56)⟩⟩,⟨⟨⟨Z185,(R Z4096 u56 56),Z185,Z185⟩,(R Z1205 u56 56),(R Z2166 u74 74),(R u121 Z2938 121)⟩,⟨(R Z594 u74 74),(R (R Z1472 u30 30) u157 157),Z2367,(R u128 Z3300 128)⟩,⟨(R u65 Z849 65),(R u128 Z1642 128),Z2586,Z3701⟩,⟨Z1012,(R u101 Z1892 101),Z2773,(R Z3995 u56 56)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4117,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1231,Z2218,(R u121 Z3041 121)⟩,⟨(R u14 (R u10 Z663 10) 14),Z1553,Z2409,Z3323⟩,⟨(R Z887 u2 2),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2621,(R Z3896 u12 12)⟩,⟨Z1064,(R u101 Z1932 101),Z2798,Z4015⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4135 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2262,(R u121 Z3144 121)⟩,⟨(R u71 Z740 71),Z1574,(R u128 Z2471 128),Z3425⟩,⟨(R Z940 u3 3),(R (R Z1788 u3 3) u33 33),Z2680,Z3936⟩,⟨Z1124,(R u101 (R u71 Z2000 71) 101),Z2839,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
