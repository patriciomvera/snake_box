import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 286725) (lf 1368103) (lf 179227241021511) (lf 7315497005)) (node (lf 5436219409) (lf 130303739076749) (lf 14430134419) (lf 2089211)) (node (lf 972878685320454294) (lf 29140413874196) (lf 6510321755) (lf 3309873)) (node (lf 106113677910173) (lf 1564735) (lf 468429893160960036) (lf 123156577386536))) (node (node (lf 13221568645) (lf 100617059360931) (lf 8560262142083443769540) (lf 131407344877742)) (node (lf 29138736029715) (lf 12819243183) (lf 4353854988144777674774) (lf 141304358985951)) (node (lf 18143888187405) (lf 531458844581478422) (lf 53332690001951) (lf 3293515)) (node (lf 1335331) (lf 106115691372703) (lf 4353927054535982596134) (lf 117659824472116))) (node (node (lf 92919001325701) (lf 97318121808009) (lf 6241755205) (lf 2056419)) (node (lf 87421443301523) (lf 35737416572945) (lf 5973401625) (lf 3195139)) (node (lf 4228128799) (lf 106115288719513) (lf 436900847076180048) (lf 3309935)) (node (lf 29140078338083) (lf 4362469408) (lf 7047274569) (lf 139650862661696))) (node (node (lf 112710479093893) (lf 15772000427) (lf 53331750363153) (lf 7986798647)) (node (lf 48930482233367) (lf 3557187603) (lf 6376104027) (lf 3293455)) (node (lf 18144022470681) (lf 1126004373065187498) (lf 6778806307) (lf 139648178307096)) (node (lf 125905424130211) (lf 1613893) (lf 7315742819) (lf 139653278580836)))) (node (node (node (lf 1335443) (lf 56628003282983) (lf 15436677319) (lf 130307833233612)) (node (lf 11879456905) (lf 8707709976289488486540) (lf 14832836805) (lf 8188166236)) (node (lf 1269787) (lf 103366442524850) (lf 6241755165) (lf 3309887)) (node (lf 123708011454623) (lf 69823350956079) (lf 130307766132933) (lf 139649252048936))) (node (node (lf 882795696314450053) (lf 1035927981531660455) (lf 8560262142083443753096) (lf 974899)) (node (lf 29138736029701) (lf 16040452267) (lf 9076798002144061571270) (lf 9445881521099734106334)) (node (lf 414348759850500108) (lf 105015642742935) (lf 12913153249393756520478) (lf 3342673)) (node (lf 2886000675) (lf 12819292335) (lf 131407277777063) (lf 139650057355316))) (node (node (lf 110511187435657) (lf 6789194545579406164104) (lf 14832771277) (lf 1859763)) (node (lf 118208171548823) (lf 106114751783085) (lf 5973286937) (lf 3285391)) (node (lf 6375596055) (lf 101716973658265) (lf 141302345490653) (lf 3219847)) (node (lf 24741763391493) (lf 141300197744817) (lf 7047258153) (lf 1638472))) (node (node (lf 253969) (lf 1053937981860438178) (lf 123709085524113) (lf 17114783927)) (node (lf 144128933447761928) (lf 1482931) (lf 8255168603) (lf 3326229)) (node (lf 18143888220177) (lf 1126004372394033306) (lf 15772459235) (lf 100066027552796)) (node (lf 99517413531813) (lf 1459221259950268420) (lf 15906726059) (lf 99517413531813)))) (node (node (node (lf 2483101701) (lf 10847144907794660253730) (lf 40136939708425) (lf 1957999)) (node (lf 7674638256168252833928) (lf 4228259887) (lf 14765670596) (lf 884828)) (node (lf 120407194837147) (lf 1499191) (lf 15101305037) (lf 3342661)) (node (lf 106113677893777) (lf 11732417495893667069982) (lf 1044961022799544484) (lf 117659287601196))) (node (node (lf 40134925950981) (lf 468400752277372964) (lf 1925325) (lf 811091)) (node (lf 1237015) (lf 8781505959783715651750) (lf 9076798002144061472918) (lf 9445881518900173848766)) (node (lf 121508719763613) (lf 9076653869361651925142) (lf 140202833862871) (lf 3277151)) (node (lf 11476967587) (lf 17114325151) (lf 8781695141208057757862) (lf 123157516910646))) (node (node (lf 900812294652559497) (lf 8560118009301034123400) (lf 13758931085) (lf 1040503)) (node (lf 118209782210711) (lf 106114751766673) (lf 123709622509721) (lf 3227913)) (node (lf 12819112095) (lf 833265998702641304) (lf 123709890896033) (lf 100065759117336)) (node (lf 55528088969221) (lf 141300197695649) (lf 128108608659625) (lf 126458199326806))) (node (node (lf 1433759) (lf 216197523944275980) (lf 1728595) (lf 2056315)) (node (lf 396334361072533512) (lf 12282388643) (lf 14832853147) (lf 3178785)) (node (lf 53330676293661) (lf 12685058221) (lf 15772442787) (lf 125354795368476)) (node (lf 125906229469349) (lf 125907571875973) (lf 15772442795) (lf 125906229469349)))) (node (node (node (lf 2483200005) (lf 127004935774371) (lf 3837319128084159971336) (lf 1648386740300103726)) (node (lf 10403111059) (lf 7449468967) (lf 52232641372183) (lf 572024230805094462)) (node (lf 10671579283) (lf 279253416822489110) (lf 1826911) (lf 3162443)) (node (lf 123705863905425) (lf 12953575599) (lf 61029942616135) (lf 139649520484396))) (node (node (lf 9740061028098951421956) (lf 92919941079177) (lf 5436448837) (lf 2056439)) (node (lf 47832447000599) (lf 35737416622121) (lf 6510288983) (lf 17249059008)) (node (lf 990895282651873420) (lf 106115288719541) (lf 140202699612319) (lf 3244397)) (node (lf 8338730055520019054755) (lf 1581121) (lf 1908841) (lf 109964048269376))) (node (node (lf 95117487743109) (lf 11745468587) (lf 8707854109071898083468) (lf 8523800679)) (node (lf 963870386419851410) (lf 864788446912512144) (lf 14564270233) (lf 3162383)) (node (lf 14966579355) (lf 12685041819) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 55528894275589) (lf 9445602264933595545760) (lf 128108541313192) (lf 126458870415456))) (node (node (lf 3288473609) (lf 95119232770189) (lf 1761491) (lf 8523833451)) (node (lf 119309428007063) (lf 1482805) (lf 14698569883) (lf 3309863)) (node (lf 53330676293649) (lf 106115557138589) (lf 59930430971941) (lf 100066832859176)) (node (lf 125905692565637) (lf 1026932878649892996) (lf 7315742821) (lf 125905692565637))))) (node (node (node (node (lf 141839281831940) (lf 30239321546787) (lf 179227241136199) (lf 13429720636300764741676)) (node (lf 9731940489) (lf 6936768500368374268044) (lf 14698569875) (lf 2056427)) (node (lf 972878684850667656) (lf 3557064724) (lf 6241869853) (lf 3211583)) (node (lf 123705863954589) (lf 35738356211759) (lf 486444291670442020) (lf 125355600674856))) (node (node (lf 11074117765) (lf 127005875298467) (lf 7969930299079227113608) (lf 139654017663150)) (node (lf 29139004465171) (lf 16040468655) (lf 122610110881943) (lf 141304358953183)) (node (lf 51129505521685) (lf 105015777091735) (lf 69825498701855) (lf 3342667)) (node (lf 2617548835) (lf 140200686117047) (lf 4353900032388126785574) (lf 123157382692916))) (node (node (lf 110511187370117) (lf 128104984289445) (lf 7315497029) (lf 2056403)) (node (lf 100615582834835) (lf 11215841098488869093392) (lf 6510288969) (lf 3227907)) (node (lf 6375612447) (lf 101717107875993) (lf 436900847076180000) (lf 3342703)) (node (lf 55528357404707) (lf 106115691421873) (lf 7047274537) (lf 117661166649416))) (node (node (lf 112711552966797) (lf 11745452195) (lf 1513254010118275088) (lf 7986667575)) (node (lf 48929945346057) (lf 3691405347) (lf 6241869907) (lf 3326223)) (node (lf 35736342749213) (lf 1126004373065187482) (lf 7181492323) (lf 92369446043676)) (node (lf 99517413499043) (lf 55530505183301) (lf 7449960547) (lf 1884262)))) (node (node (node (lf 10872832132) (lf 56628540153895) (lf 15436792007) (lf 130307833233580)) (node (lf 14026940553) (lf 8707709974640019669132) (lf 120960776290500) (lf 999532)) (node (lf 1270064574955216914) (lf 101167217918116) (lf 12839366271999406604316) (lf 3350935)) (node (lf 88521223381137) (lf 69823350956063) (lf 128108474179749) (lf 98967589650476))) (node (node (lf 1122313) (lf 1384489) (lf 745549) (lf 1007715)) (node (lf 29139004465157) (lf 12819226791) (lf 8191327264458147414166) (lf 9445881521099734106302)) (node (lf 88521223397517) (lf 135801968320663) (lf 12913288357932669026334) (lf 3277139)) (node (lf 3422871587) (lf 12819292319) (lf 131407143526567) (lf 105565330604086))) (node (node (lf 110512261243017) (lf 8560118009301034123428) (lf 15906513101) (lf 1728691)) (node (lf 118209782161559) (lf 106114751783081) (lf 15101272279) (lf 3326211)) (node (lf 6375858207) (lf 106115288604825) (lf 123710025212065) (lf 85772107743256)) (node (lf 55528357437477) (lf 141300197728441) (lf 57731139051561) (lf 139651399532616))) (node (node (lf 148437157003280) (lf 1417261) (lf 123159329734856) (lf 16577781975)) (node (lf 396334361072549908) (lf 12148170915) (lf 14967087323) (lf 3277079)) (node (lf 35736342732825) (lf 12953559221) (lf 15369789603) (lf 105563585773596)) (node (lf 95119098552453) (lf 13758963909) (lf 16040943843) (lf 95119098552453)))) (node (node (node (lf 4630585349) (lf 10847144912193109418018) (lf 3837319128084159971396) (lf 69826438324327)) (node (lf 1204243) (lf 7449485359) (lf 14765719748) (lf 2089087)) (node (lf 10537361555) (lf 34638307680279) (lf 15101304989) (lf 3211591)) (node (lf 123705863938193) (lf 11732696719620923834398) (lf 1062975421309026468) (lf 123156845821996))) (node (node (lf 22541666230281) (lf 468396903785332744) (lf 1925339) (lf 811059)) (node (lf 30238247673875) (lf 1450033) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 846764701413228684) (lf 9076626847213796245654) (lf 123710025162911) (lf 3293535)) (node (lf 15235063971) (lf 140200551833775) (lf 9076843046387410583718) (lf 126456051843126))) (node (node (lf 42334217805837) (lf 8560118009301034107016) (lf 15906611405) (lf 974951)) (node (lf 819742003801809042) (lf 106114751733905) (lf 119311441666201) (lf 3178765)) (node (lf 14966595743) (lf 864792845495894168) (lf 9445746397716005191888) (lf 105563317338136)) (node (lf 29140078338053) (lf 141300197630113) (lf 128108474212521) (lf 1753174))) (node (node (lf 11678236816) (lf 486413501586505740) (lf 6107619411) (lf 1040507)) (node (lf 88520954929289) (lf 12282388627) (lf 14967070931) (lf 3178789)) (node (lf 35736342700049) (lf 12685058205) (lf 1053968771944571042) (lf 1277980)) (node (lf 125905424130181) (lf 15369609413) (lf 16846250155) (lf 125905424130181)))) (node (node (node (lf 4630683653) (lf 100617059377319) (lf 3837319128084159954952) (lf 140203773485287)) (node (lf 14161240211) (lf 7449600047) (lf 4353854988144777773126) (lf 572024230804963390)) (node (lf 14698111123) (lf 531458844581576742) (lf 53332690034775) (lf 3195211)) (node (lf 123708011454617) (lf 12953575583) (lf 61029808365639) (lf 100067638165556))) (node (node (lf 9740205143287027277828) (lf 128104447402149) (lf 6241787981) (lf 2023651)) (node (lf 47832446984211) (lf 35737416605737) (lf 53332287348761) (lf 17248813248)) (node (lf 990895282853224588) (lf 101717107974313) (lf 1008928926708973726) (lf 3211631)) (node (lf 1351717) (lf 35738356162593) (lf 7047274597) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 129204361732267) (lf 1712209) (lf 8523800663)) (node (lf 1253401) (lf 1466419) (lf 123709622395033) (lf 3211535)) (node (lf 12819095703) (lf 12684976283) (lf 1859683) (lf 125354526933016)) (node (lf 88255274378863047984037892) (lf 9445602264933595480224) (lf 128108407095464) (lf 1835104))) (node (node (lf 5435957257) (lf 130303739125925) (lf 1794259) (lf 8523833435)) (node (lf 119309428072601) (lf 3557179428) (lf 16846119067) (lf 3326247)) (node (lf 87045020344130017658339344) (lf 106115557073053) (lf 59930162274341) (lf 105564391079976)) (node (lf 125906229436549) (lf 1630279) (lf 7315742765) (lf 125906229436549))))) (node (node (node (node (lf 1204357) (lf 56627600613411) (lf 127008023060679) (lf 130307900350637)) (node (lf 10805715085) (lf 8707709976289488486564) (lf 14564352197) (lf 2056411)) (node (lf 7969822190145161576584) (lf 103916265447589) (lf 6510321741) (lf 3244351)) (node (lf 106113677910169) (lf 35738356211743) (lf 486445941139210276) (lf 126455112319016))) (node (node (lf 13221601413) (lf 127005875364007) (lf 8560226109437932765320) (lf 1007735)) (node (lf 15944596496389) (lf 11745452199) (lf 119311441649815) (lf 140204578824383)) (node (lf 144131132739452940) (lf 101717107859607) (lf 69825364451415) (lf 3178833)) (node (lf 3422855203) (lf 140200686117039) (lf 4353927054535982366758) (lf 125356405981236))) (node (node (lf 110512261111941) (lf 128104447385737) (lf 7315628109) (lf 2056371)) (node (lf 118207768879251) (lf 11215908654132681342992) (lf 53332287234073) (lf 3252619)) (node (lf 4228112411) (lf 106115288703145) (lf 436900846807679008) (lf 3252619)) (node (lf 55528894275619) (lf 141300197744829) (lf 57731273269289) (lf 125357748158536))) (node (node (lf 918820095555379332) (lf 15772016811) (lf 1513262256791060496) (lf 17114783975)) (node (lf 18143619751945) (lf 3691405331) (lf 8255152219) (lf 3178773)) (node (lf 35736342749209) (lf 1126004373065121946) (lf 6913024035) (lf 94568469331996)) (node (lf 125905692565667) (lf 55530236715013) (lf 16040960235) (lf 139653412798566)))) (node (node (node (lf 1089541) (lf 56628540137507) (lf 1646665) (lf 130307833036972)) (node (lf 11879587985) (lf 8707709976289488437388) (lf 14765719762) (lf 999516)) (node (lf 87421711769747) (lf 103366241173668) (lf 15101305051) (lf 3178821)) (node (lf 106113677893785) (lf 69823216672815) (lf 1062977070778040516) (lf 100067101294636))) (node (node (lf 22541666164741) (lf 26940786663461) (lf 181426532859980) (lf 1007699)) (node (lf 10182728842672787832836) (lf 16040452263) (lf 9076798002144061571222) (lf 9445881521099733975230)) (node (lf 103914654638235) (lf 7010591510958326464662) (lf 12913288357382577635358) (lf 3277149)) (node (lf 3615787041520735256611) (lf 17114325175) (lf 9076870068535266394310) (lf 109963377180726))) (node (node (lf 900803498022609028) (lf 8560081976655523119240) (lf 14832738501) (lf 1126035161941164210)) (node (lf 100615985488019) (lf 106114751766697) (lf 14564384969) (lf 3350935)) (node (lf 10805829787) (lf 864792845495992488) (lf 123710025179297) (lf 92369177608216)) (node (lf 29139809902597) (lf 141300197728433) (lf 7047028777) (lf 123159664394326))) (node (node (lf 1302673) (lf 26941055082509) (lf 114912656949392) (lf 16577781943)) (node (lf 396330512580509704) (lf 12148170899) (lf 14832853203) (lf 3195163)) (node (lf 53328528777241) (lf 12953559213) (lf 15772475619) (lf 117658213859356)) (node (lf 125905692598437) (lf 15369576645) (lf 16846282987) (lf 125905692598437)))) (node (node (node (lf 1409392645) (lf 96218610196643) (lf 3837283095438648967176) (lf 69826438291503)) (node (lf 1543675923) (lf 4228243499) (lf 1761367) (lf 69827243663423)) (node (lf 120407060603027) (lf 30239992635415) (lf 123709890863261) (lf 3227975)) (node (lf 123708011454621) (lf 11732696719070564040734) (lf 1062977070777794724) (lf 125355869110316))) (node (node (lf 40134926016521) (lf 468400752277372936) (lf 15705260236) (lf 679987)) (node (lf 47830433718291) (lf 26941189365801) (lf 1777753) (lf 141304358772929)) (node (lf 990895282853224602) (lf 9076653869361651826838) (lf 140202833862815) (lf 3318163)) (node (lf 11476983971) (lf 140200551833759) (lf 9076870068535266164902) (lf 1490998))) (node (node (lf 9887797121270329483268) (lf 1342130966160048171) (lf 14832738445) (lf 974935)) (node (lf 963857191877664914) (lf 797232803100295312) (lf 15101272265) (lf 3260685)) (node (lf 10671579287) (lf 864792845361676440) (lf 9445746397716005191840) (lf 109961363914776)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 128108541542600) (lf 139652339056726))) (node (node (lf 1187857) (lf 97318390292621) (lf 5839151123) (lf 1007723)) (node (lf 119307817394327) (lf 1466531) (lf 16846151899) (lf 3211559)) (node (lf 53328528744465) (lf 12684992669) (lf 1876069) (lf 139648446742556)) (node (lf 99517413499013) (lf 13758931077) (lf 9224444023324234498218) (lf 99517413499013)))) (node (node (node (lf 4630814725) (lf 127005338443943) (lf 114912455598217) (lf 140203773452463)) (node (lf 945853788618670227) (lf 11879702699) (lf 4353854988144777773078) (lf 572024230268092478)) (node (lf 981871590655615122) (lf 531458844581576726) (lf 69825498701915) (lf 3244363)) (node (lf 123708011454609) (lf 17114341567) (lf 61029808136231) (lf 105565196386356))) (node (node (lf 84122371432581) (lf 97318121824393) (lf 7315529805) (lf 2023635)) (node (lf 47832447049751) (lf 26941055115281) (lf 5973401673) (lf 3162371)) (node (lf 1302559) (lf 101717107974297) (lf 1144037465621479582) (lf 3244399)) (node (lf 24741763391523) (lf 4362584112) (lf 57731273498697) (lf 125357211287616))) (node (node (lf 112710479126669) (lf 11611234467) (lf 53331750395977) (lf 8523800631)) (node (lf 18143619768341) (lf 3691421747) (lf 1008925627905540248) (lf 3244303)) (node (lf 14966579351) (lf 12013887643) (lf 6913040483) (lf 126454038577176)) (node (lf 95119098552483) (lf 9445602264933327044768) (lf 1925227) (lf 126459138850916))) (node (node (lf 3288604689) (lf 130303739125901) (lf 1728659) (lf 17114816747)) (node (lf 828750302635278472) (lf 3557179412) (lf 9224371956933029675162) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 103915996946589) (lf 486445941139456068) (lf 109962437656616)) (node (lf 6641602578041397330052) (lf 56630687899719) (lf 7315693645) (lf 6641602578041397330052))))) (node (node (node (node (lf 1335429) (lf 30239724216359) (lf 14362935495) (lf 130307497500845)) (node (lf 10805715081) (lf 8707655931444491223180) (lf 14832787653) (lf 8255283293)) (node (lf 972878685320454280) (lf 846777897163571364) (lf 6510321693) (lf 3277119)) (node (lf 123705863954585) (lf 69823350956087) (lf 130307766132963) (lf 1376296))) (node (node (lf 13221798021) (lf 1035923583082487970) (lf 8560262138234951729288) (lf 974947)) (node (lf 29139004497941) (lf 12819226795) (lf 122609976533143) (lf 140204578693311)) (node (lf 414348759850500116) (lf 100617327796375) (lf 69825364418591) (lf 3211601)) (node (lf 6644080675) (lf 140200686117023) (lf 4353927053985891008550) (lf 1474612))) (node (node (lf 92919001391241) (lf 128104984289417) (lf 14027432133) (lf 1859795)) (node (lf 100615985504407) (lf 97318524526761) (lf 6510288921) (lf 3260675)) (node (lf 4228112407) (lf 106115288703129) (lf 436899747296051232) (lf 3187075)) (node (lf 29140078370853) (lf 141300197744825) (lf 7047258185) (lf 126457259802696))) (node (node (lf 918828891648401540) (lf 15771984035) (lf 114912724066449) (lf 17114783959)) (node (lf 48930482233365) (lf 12282405043) (lf 6376087635) (lf 3277077)) (node (lf 53330676293663) (lf 1126003272882405530) (lf 15504023779) (lf 98966515908636)) (node (lf 125906229436579) (lf 1459208065542299652) (lf 16846266603) (lf 2080894)))) (node (node (node (lf 1409359877) (lf 10846928735012546469922) (lf 44535120453701) (lf 130307430383788)) (node (lf 14027071633) (lf 3288719399) (lf 14497235140) (lf 8188166236)) (node (lf 10671595675) (lf 103366442524836) (lf 14832853149) (lf 3227973)) (node (lf 123705863938201) (lf 69823216672799) (lf 1062977070778040484) (lf 109962706092076))) (node (node (lf 40133852209157) (lf 216195324652584968) (lf 1794253) (lf 1007667)) (node (lf 10182836929063844724740) (lf 16040583343) (lf 9076770979996205891734) (lf 9445881521099197104318)) (node (lf 121506840682651) (lf 9076653869361651925158) (lf 140202833862875) (lf 3244383)) (node (lf 11208532131) (lf 17114325167) (lf 9076870068535266394278) (lf 117659958689846))) (node (node (lf 900812294115631236) (lf 8560118005452542083208) (lf 15906480325) (lf 2023543)) (node (lf 118209782145171) (lf 97318390276241) (lf 14564384921) (lf 3178761)) (node (lf 10805829783) (lf 864792845495992472) (lf 141302345474257) (lf 98966247473176)) (node (lf 55528894308389) (lf 141300197695665) (lf 128108608659657) (lf 125358687682646))) (node (node (lf 1433745) (lf 59926672416805) (lf 123159329734800) (lf 16577650871)) (node (lf 396334361072549896) (lf 1499315) (lf 16846135515) (lf 3277083)) (node (lf 35736342732817) (lf 12953559197) (lf 15504007331) (lf 123155772080156)) (node (lf 99517145063557) (lf 13490495621) (lf 16040943787) (lf 99517145063557)))) (node (node (node (lf 2483134469) (lf 100616656707747) (lf 3837319124235667931144) (lf 1648378493627318318)) (node (lf 5570207763) (lf 4228243495) (lf 47834326425623) (lf 572024230805094494)) (node (lf 14698127515) (lf 34638307581975) (lf 14832738461) (lf 3342663)) (node (lf 106113677861009) (lf 12953575607) (lf 1892455) (lf 1409068))) (node (node (lf 40134926082057) (lf 468400752277356552) (lf 1679437) (lf 549504032302579762)) (node (lf 30238650343447) (lf 35737416622125) (lf 53332287348809) (lf 17249059040)) (node (lf 8117414157133615939724) (lf 9076653868811560468630) (lf 140202699612375) (lf 3178861)) (node (lf 15235113123) (lf 9371810785588483047582) (lf 9076870067985174806694) (lf 139650191573046))) (node (node (lf 86321394720901) (lf 96218878664867) (lf 15906480269) (lf 974903)) (node (lf 963870386419859607) (lf 864788446912544912) (lf 15101272217) (lf 3326221)) (node (lf 12819095707) (lf 16845889725) (lf 9445746397715736690848) (lf 117657945423896)) (node (lf 55528357404677) (lf 9445602264933595545776) (lf 128108541542568) (lf 125359358771296))) (node (node (lf 2214731785) (lf 130304007577771) (lf 1522266157846519826) (lf 1007707)) (node (lf 119307280507017) (lf 1466515) (lf 14967070875) (lf 3227943)) (node (lf 53330676293657) (lf 106115557138605) (lf 59930162520101) (lf 98967321215016)) (node (lf 125906229502117) (lf 15369543813) (lf 1941613) (lf 125906229502117)))) (node (node (node (lf 11074084997) (lf 127005875314855) (lf 128107668906181) (lf 139654017663206)) (node (lf 15944596496403) (lf 11879702695) (lf 4353827965996922093590) (lf 572022031244836926)) (node (lf 1286173) (lf 531454995955236886) (lf 69825498701911) (lf 3260747)) (node (lf 8265006124671624741008) (lf 106115691372719) (lf 4353927054535982596166) (lf 109963242962996))) (node (node (lf 92918464454789) (lf 101716168335497) (lf 5436448781) (lf 2023603)) (node (lf 10256777031044749778962) (lf 35737416605713) (lf 48934106505241) (lf 3187075)) (node (lf 2214846487) (lf 106115288719529) (lf 1843297) (lf 3285391)) (node (lf 29139809902627) (lf 4362584096) (lf 57731273498665) (lf 1572928))) (node (node (lf 95118293049477) (lf 129204227498147) (lf 53331750395921) (lf 7986798679)) (node (lf 13745439023113) (lf 3557187619) (lf 1794139) (lf 3260687)) (node (lf 1318945) (lf 855787295240175770) (lf 7181475939) (lf 1245208)) (node (lf 99517145063587) (lf 9445602263833815416992) (lf 7449976939) (lf 1867876))) (node (node (lf 5436088337) (lf 130304007577741) (lf 14698602707) (lf 17114816731)) (node (lf 972865490711134344) (lf 29140413874196) (lf 1810525) (lf 3178801)) (node (lf 88521357631641) (lf 864795044384964764) (lf 486445941139456036) (lf 117659019165736)) (node (lf 8412490009117514285188) (lf 179226167279687) (lf 7315693613) (lf 8412490009117514285188))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fa63ef85bb0fc5 0x1d5a3f5c3ed0915 0xc723f6c4b9098e 0xc6a3f7c49d0c6a) (w 0x1fc610585a10c66 0x1ca3f9c1b10015 0x1bfa3fac1930306 0x1ac16186d90e8e)) (q (w 0xc36686ca8fef 0x1fe62fb868a8d97 0x10b436187450e39 0xb7417e47fb8006) (w 0xc36286c28ffb 0x1b043a486da8d87 0x7fa362c00300d6 0x15fa3ffc0050012))) (q (q (w 0x200e2ae88018396 0xefa402c171077d 0x73c17d480782ee 0x1fc633087f09013) (w 0x1ca405c20b0635 0x1232406c189033a 0x75417d480f89fe 0x204e0e382fa9023)) (q (w 0x150a40ac1bb05f5 0x1b3437148178a0e 0x1b8e38b86cd80d6 0xc7a40cc4ff0d21) (w 0x206e33085a10c66 0x18da40ec3730619 0x170c3e3481f88e2 0x208e23e848c9043)))) (q (q (q (w 0x1f0a412c4790951 0x82c2d048278982 0x20ae23c84ac9053 0xf02416c5190d2d) (w 0x147c2a1482f82d6 0x55404c80d29063 0x159c2e885ae81a7 0x20d60b885429067)) (q (w 0x12ba41bc2ed0611 0x144c246483988f2 0x191c24285909077 0x1b6c3a4871a890b) (w 0x47241ec06b085a 0xd243bd483f82b2 0x13640814841868e 0x211623e809c9087))) (q (q (w 0xfb42c686470915 0x15742dd8580908f 0x1bf63a486fc9093 0x212e3cb82cd0f7d) (w 0x12b2376c7490dd9 0x191c247484d8cce 0x214623d848c909f 0xd8a429c2eb060d)) (q (w 0x77c1834855873a 0x2166165807290af 0x216e165821b04a1 0x1ca42ec39f0659) (w 0x2186150885f82a2 0x218e10b82f10659 0xe7c432c63f0669 0x1ca42ec21b10ba))))) (q (q (q (q (w 0xb7418d439b8736 0xbfa434c65710cf 0x85c124486b85ba 0x21be425825290db) (w 0x21c610b82f10665 0xd8a439c3ed0b21 0x11f424748758c72 0x19cc2ff868a90ef)) (q (w 0x101433584ae90f3 0x21f6340836890f7 0x93a43fc8490fc5 0x10143bf4881843e) (w 0x220e32986550f0a 0x1632442c1e30619 0xa9c03948878ace 0xbdc17a800a9113))) (q (q (w 0x223610d80729117 0x94a447c3970661 0x1ca448c251035e 0x1232449c3a5074e) (w 0x17fc34848958c8e 0x86c1d4832c912f 0x226e1d683309133 0xd8c1b381511111)) (q (w 0x1a6a0a6c14d1113 0xe641cd489d8a3e 0x227e23c848c8737 0x1ab2450c25d06cd) (w 0x1ca451c5310cce 0xcc2452c3af0762 0x7c418548a78cd2 0x22ae1d483609153)))) (q (q (q (w 0x10b2456c37106c5 0x44c42248af8e36 0x22ce1f6858c9163 0x22aa45ac4ff0921) (w 0xeac1b148ab84b2 0x22e603988b7821e 0x18bc34648bb9156 0x18a4317869a917b)) (q (w 0x1a7c312869c917f 0x105c03d84128d3b 0x2306339868a8d3f 0x10b2461c55d0afd) (w 0x1ca35fc6bf0e32 0x109a462c08d0546 0x163a021c04307de 0x31c03948c783c2))) (q (q (w 0x7cc1fb85909193 0xfb42e785909197 0x1d1c37248cd8ace 0x1b9600180ad0d7a) (w 0x1c1a467c08d00e5 0xe54383c6df0e7e 0xd2c1ee439580d6 0x472468c19705a6)) (q (w 0xe5c1b148d389e2 0x171411948d585de 0x82c11848d78416 0x18ac34548d98b7e) (w 0x174412548db8afe 0x202e330880a91bb 0x231e2b385d1118d 0x1a3c46fc62b0afd)))))) (q (q (q (q (q (w 0xfc61f885908d1f 0x238601b84c901d9 0x1c7a471c0630519 0x1cb4364c42d0d92) (w 0x1cb61f985928e3f 0x922472c217065d 0x17442c740f381e6 0x32c1a1833091cf)) (q (w 0x1f9632987e491d3 0xcba475c03701e1 0x32c19848ed8702 0x23c6100823091df) (w 0x10b2479c16b077d 0x195c3db471d8e3a 0x23de067833291eb 0xc1a47cc1f70619))) (q (q (w 0xf0247dc1f1068a 0x87c19748fd82e2 0x2406031828a91ff 0x1aa481c2bb0781) (w 0xddc18346db8db6 0xb441648072920b 0x24261fe85a2920f 0xc72485c1910735)) (q (w 0x21aa486c0b90cc6 0x2cc362490f839e 0xb7417d4911816e 0x158c2b287fa9227) (w 0x245e1bc830e922b 0xc2c48cc64b091d 0x123c325830c9237 0x247e34188d4923b)))) (q (q (q (w 0xccc19882ab10bd 0x2486230841890bf 0x248e23c84cd0919 0xc7a492c63d0915) (w 0x9a41b4492785ba 0x24ae2fb86909253 0x24b617483710619 0x10b2497c0a705f9)) (q (w 0xd1418747238e46 0x24ce283868c9263 0x1244249847909b9 0x217619f885c926b) (w 0x24de332856f0c99 0x127a368c7450da1 0x2e407649398162 0x1c3e3a2870e9277))) (q (q (w 0x24f63a386bd0005 0x126a49fc6730d35 0x6e228dc4730a36 0x974141494184ba) (w 0x17bc134494383ba 0x251e45e82fc928b 0xbf24a4c6730d19 0x22f4409494b8c52)) (q (w 0x253e45e82fa929b 0x253a4a8c5ff0fbd 0xdbc1b1495389fe 0x18e4357495585de) (w 0x11c04846af8d62 0x155c29a80728d63 0x255e06581048aaf 0x25661d983b500e5))))) (q (q (q (q (w 0x17b4197821f0c41 0x19a435786ad0c8a 0x2166169885892b7 0x1df24aec1c71225) (w 0x17043c248219042 0x1ca410c8210b9a 0x10824afc3a1073e 0x1f92210c44d0892)) (q (w 0x13ac25447e58ca2 0x56c03944ed89da 0xcbc063888c92c3 0x13fc4a449638662) (w 0x31606284ac92cb 0x20224b3c1bb1225 0xd2c1ef496985ba 0xdb41ce83da92d7))) (q (q (w 0x25be02d813292db 0x25c632a86570f5d 0x13c627784f106c5 0x23d2405c2dd1015) (w 0x19141af48f58ca2 0x1cfc36f435f86ca 0x1b7e383806a86cb 0x18f425847078726)) (q (w 0x1d1c37844ab8956 0x1ac0bd84b18db2 0x159c33585b682f7 0x25ce05888e08de3) (w 0xd82258c4b100d5 0x17942f486ab0c7e 0x73c3ef49758d06 0x1d340e7875a92ef)))) (q (q (q (w 0x1a0c130836092f3 0x41a4bec2ef12f7 0x13fc346497f8096 0x114c22a82889303) (w 0x13bc27586ac9307 0x19bc068833089df 0x261e0238106930b 0x185c38d87490e75)) (q (w 0x97c0dc471b885a 0x2626341836084bf 0xa2a4c5c25d06c1 0xb3c039498d8bee) (w 0x1d1c39b8602859f 0x1bca38cc42d0e32 0xc0ed86bd0e8e 0x1cde06783308d7b))) (q (q (w 0x15fa4c7c6730d11 0x15ac0dc49918c66 0x218604688609327 0x1e1c4cac5c90fbd) (w 0x26661058232932f 0xe42360c6c10005 0x73436143918dbe 0x1aa36fc2e105be)) (q (w 0x14c42aa436586ca 0x26762ae85a09337 0x25124b6c6b512d9 0xcfc42d49458552) (w 0x2266177889890b7 0x230a455c2ef1155 0x136402148c38b76 0x25561cb89548087))))))) (q (q (q (q (q (q (w 0x22ea401c5bf1005 0xd0c4b148bb85de 0xe363800292c7 0x1aa363c6dd00d5) (w 0x1b8403546d98db2 0x10b6390842c80d7 0x1b6223bc72b08ed 0x1d2436046d98e8e)) (q (w 0x1b763a488ae8d83 0x1bda370c7450e29 0x1cfc36a46f78e8a 0xe39f80028dab) (w 0x1aa38ac7350e65 0x1cd4216406b8e6a 0x1b5e38586d6885b 0x1bea374c70b0dd1))) (q (q (w 0xdd445d46fb8e16 0x1c742fe81da8e17 0x76e49e86c30de6 0x16d208dc11b0015) (w 0xc722d8c5b10c76 0x192c24845b585ba 0x3f426780d88de7 0x190c2474721820e)) (q (w 0x1cce17a83668e57 0x140c28486750e39 0xd7a39ac6910d16 0x1cfe1cd8073021e) (w 0x11f406081190139 0xbdc422474585ee 0x1b2c2b086368e8f 0x147c39186c908ee)))) (q (q (q (w 0x18fc43a44778a3a 0xb24168873e8e93 0x1a0442a487586da 0x22be01f809090ab) (w 0xeb445dc68106c1 0x113c248499f85de 0x114424849a188a6 0x26844c182891347)) (q (w 0xb7c17086c29307 0x45c3428954934b 0xbbc1d6887c92ab 0x269e2b4864c90fb) (w 0x12ac256866b0811 0x131c26187549353 0x12f426487569357 0x26b44138754935b))) (q (q (w 0x1d8426487ca904f 0x26be34284fc935b 0x1fb43e684c10eb1 0x1ec426387508eb3) (w 0xbdc4bd84349363 0x9744c4843492f7 0xd8412e82269367 0xcb419886390cda)) (q (w 0x182414649b585de 0xf524dbc3f7004e 0x26d24dcc2cd0696 0xf541648907018e) (w 0xe5c1b683411372 0x3fc11f8100936b 0x8fe100831f0162 0xa0a4ddc6430919))))) (q (q (q (q (w 0x3624dec37500b6 0x49a4dfc1550132 0x16b24e0c50702e2 0x8da4e1c6650c36) (w 0x1b416a49c58396 0x1b8e371840285ab 0x271e10181bd0465 0x1ab24e4c2031221)) (q (w 0x81c4e449cb8a32 0x273615d83bc9393 0x273e17581e3060d 0x20f24e8c02d0465) (w 0x19324e9c51d0a46 0x15742d149d58366 0x275e330820b0b7e 0x276636386e10801))) (q (q (w 0x160244ec65b1139 0x5ac3b749db87c2 0x1794310476f82ee 0x8dc0dd830a93bb) (w 0x1afc39249df85ce 0xe2c36349e188c6 0x71c18149e38712 0x804058833693cb)) (q (w 0x27a60fa830e93cf 0x50e0a081430d35 0xd4a4f5c2b30461 0x27b6186830f05ce) (w 0x27be17383390611 0x8d24f8c0370465 0x3aa4f9c2310022 0xe3436d49f5828e)))) (q (q (q (w 0x5dc1e049f7871e 0x1274058833093f3 0xcc0b480f093f7 0x20be15d882e93fb) (w 0xefa4ffc16d01d5 0x17c0144a0182ca 0xb40e882369407 0x281e2b58592940b)) (q (w 0xc72504c1730d8d 0x8c24e4c31b1392 0x19320dec1bd0406 0x37c119447f88fe) (w 0x283601b84189417 0x142a453c3a3114d 0xdc20b450b8e3e 0x283e0b983c08e3f))) (q (q (w 0x1f40784a118582 0xb1638082c49427 0xef2482c1f71209 0x27e250ac2b90712) (w 0xc5c11a4a178576 0x1c742b086c29433 0x287631885a29437 0x8c250fc2930e35)) (q (w 0x1932510c2990526 0xc32241c48305da 0x7ec0054a2386fa 0x20062ff8800944b) (w 0x289e32d851f0d2d 0x28a61f6884f0b21 0x1b02515c0b90641 0x2a171c2e305ca)))))) (q (q (q (q (q (w 0x6e2516c2f105e6 0x32c41c4a2f84ce 0x11d43fd4a318cde 0x8944644a3388e6) (w 0xd044af832f0662 0x28de3178698946b 0x28e601680a501e1 0x28ee286852f0aa9)) (q (w 0x1c7251ec1a30b41 0x8044764a3f8dc2 0x223e177888e91db 0x7a41748371060d) (w 0xb741c3831c9483 0x29160da82689487 0x291e17b811306c5 0xbfa4c5c2f51315))) (q (q (w 0xa945224a4983b2 0x1b0438983fe948b 0xaac15686aa9497 0x51c37580be949b) (w 0xe18f831b0006 0xe1405fc167077d 0xd841b7811c8dd7 0xfdc0054a4f86d2)) (q (w 0x294e26c848e94a3 0x1232498c1f11261 0x159c2d94a558c96 0xbb41758a5094af) (w 0x2a528c30b1236 0x2a52cc1e503f2 0xb4c1ef4a5b83de 0xff42cf4a5d8322)))) (q (q (q (w 0x243431a849c94bf 0x123a530c0b90976 0x19ec34b4a6387de 0x123c010810294cb) (w 0x29a62b6864c94cf 0x20f2255c0b10955 0x11e42454a6b8cf6 0x29be1f289a494db)) (q (w 0xc32535c67914d5 0x88c19b4a718376 0x1a32539c2f10cda 0x18ac3444a758c56) (w 0x29e6041804e94ef 0xbf253dc16d102d 0x124236fc3030dbe 0xe2c41e4a7d87c2))) (q (q (w 0xfb42494a7f8712 0x2a0e0e782309503 0x1c72542c1cf0b09 0x29dc2be4a878bf2) (w 0x2a264c882fa94ef 0x1b044d280a105f9 0xcda545c6db0d8e 0x2a44d24a8d81aa)) (q (w 0x2a4618182fb151f 0xf02549c0a70605 0x20f254ac2c102f2 0xf04375838302f2) (w 0x57c1ea4a97877a 0xc6c11682fa9533 0x2a76280871c9537 0x2a7e346868b088a))))) (q (q (q (q (w 0x1404550c6770d19 0x2a9631e848e9547 0xc3a553c18d0201 0x2a6c1de4aa986fa) (w 0x19744334a9b85ba 0x2ab61058aab870e 0x1a3250cca1901dd 0x13fc53e4aaf901e)) (q (w 0x81c10186c494fb 0x20f430082c2840f 0x1a3434886750cee 0x1a2a558c6d90dfe) (w 0xb0c559c6750bf6 0x2ac428085050e46 0xe1436686d90dfe 0x44427e46ff8706))) (q (q (w 0x2ac650e849a8223 0x1ee03d80770a89 0x25aa518c4051461 0x1154033496b831a) (w 0x1ca22ac1350266 0x1b0a55ac1910302 0x18cc2c04ab7838a 0x28c17e4ab985f6)) (q (w 0x2af631988089577 0x106c20a84bd0805 0xccc325884c8807 0xa4c14785a0882b) (w 0x2b0605186c2957f 0x1b1a561c6f70d8d 0x151c2a180810296 0x31c0824ac58522)))) (q (q (q (w 0x52c2a24ac78686 0x22061a188809593 0xf9a565c507129d 0x28d2386c93d0e1a) (w 0x18bc345493d8cda 0x2b362ff8a3585f6 0x14245434acf83aa 0x22f4361868b0a06)) (q (w 0x28c055862f05be 0x2a82543c30305f6 0x29c4a34aa18a06 0x76a569c50715a3) (w 0x2b560e281d90146 0x32c33784cf1071 0x210e061884295af 0x257c03980c70669))) (q (q (w 0xcd61a582d30596 0x286a56cc6430921 0xb744084a1b8abe 0x17fc0ea8a8895b7) (w 0x19d42fc868a95bb 0xb8405082fe95bf 0xddc1a94ae1839e 0x2472571c30d0616)) (q (w 0xd1c1844ae587de 0x214a574c2ed15cf 0x199c23f485383ce 0xaac0dc447f8cfe) (w 0x219419642a7854e 0x219617488ac865b 0x22b60f981e10015 0x24ca47bc2f311ed)))))))) (q (q (q (q (q (q (q (w 0xa841674aeb8ce6 0x92c044824e95db 0xbc4111833295df 0x14bc33f86ac95e3) (w 0x2a401780f095e7 0x2bd626c8492805f 0x2a57bc15501a9 0x2ad41ea4af985da)) (q (w 0xde44f74afb86de 0x2bfe1b9830895fb 0x215a580c9450d65 0x77c52d485785d6) (w 0x2c160f982529607 0x1cfc0aa891f04d1 0x2bec16682d300e6 0xcc4197821b042e))) (q (q (w 0x1cfe177839706de 0x127a48fc09915ed 0x11f42484a1d943a 0x2c1e323849095ef) (w 0xbc44724b099196 0x92c00f825091cb 0x86c1d9832e9617 0x92c57782d6961b)) (q (w 0x5b4283854685af 0x2c3e176830a95df 0x123c246844d07f1 0x145c28784349623) (w 0xfdc58485691627 0x192c1854b099196 0x1a5a58ac47d1606 0x56c1974b178ce6)))) (q (q (q (w 0xf943fd4b198666 0x118420d4b1b87c6 0x2c7e56f8a9e963b 0x16f62de855d1211) (w 0x24261ba81130271 0x12ce24080cf0965 0x2c862b782190b5d 0xf5c1ec82cb1569)) (q (w 0x2c961d4832e9647 0x295a593c2ef0436 0x19bc48f4a578ba2 0xe5c177832e9653) (w 0x87c3368a569657 0x2cbe31d858e965b 0x128e25384a30845 0x129e1b48155149d))) (q (q (w 0x1602527c44708d9 0x10d2598c3e503b2 0x18b43454b338a22 0x2cde1f6848e966b) (w 0x13a59cc26106cd 0x7bc1854b3b810e 0x2cfe0da8226967b 0x4d402f81130015)) (q (w 0x270a5a0c3750276 0x19bc25949c38ada 0x23de33788f68967 0x28ba0a6c06d0299) (w 0x19a45864a2f85ea 0x26ce17a89b2961b 0x28aa39fc33f0e7d 0x198c5304a2b8cc6))))) (q (q (q (q (w 0x1fbe33187ee94c3 0x183a4dbc025136d 0x28ba305c60b0862 0xfd44db460f8ae2) (w 0xd2c02380fc936f 0xfb426c884e945f 0x2d16323858c9687 0x2d1e34185e906d1)) (q (w 0x290a5a4c1170271 0xdd41b1465d8cba 0x1984105831e9487 0x172c4e24b4b85ba) (w 0x2716589848c8b97 0xbd42b781dd1281 0x2d3630385929283 0x1b0a0bec4b102f9))) (q (q (w 0x2c7a258c1cd037e 0x2a3e18182fb151e 0x1a342fe85011079 0x2d3e3398adf1182) (w 0x17f45a8c5050d21 0x2d560e781da96a7 0x2582062c4810189 0xf7c1ec82a10112)) (q (w 0x258627f898e8543 0x15e0c880570275 0xd8a4c4c5e91311 0xa0a5abc685022e) (w 0x1a0c3994b5984b2 0xe6413283608e67 0x1d025adc68304cb 0xcc0774b5d80d6)))) (q (q (q (w 0x1a5a5b0c17516bf 0xa325b1c69b0536 0x79c1864b6580be 0x2da60ea830296cf) (w 0x23025b5c2670e65 0xba41844b6d8bee 0xe661cc835e96df 0x84a45dc39d1175)) (q (w 0x22825b8c6c10dea 0xdd408b86851116 0x2dce05589a49143 0x4d409c808500cd) (w 0x248601a892080cf 0x288a5bac6070869 0x55c0394b7783c6 0x10d42b88733054e))) (q (q (w 0x7744a189bd00c6 0x1c450837505ea 0xa042fa49bd84ba 0x1c2c1db82a7055e) (w 0x15c4399868302ae 0x16c21a839b114a 0x22841ba82f500c6 0x2432140c25d000e)) (q (w 0x18145ba42a785ba 0x1ccc28b8434876f 0x1c4508375026e 0x19cc44e473384ba) (w 0x794303872c96eb 0x7941db828a8e5b 0x1f8c55687b496f3 0x2ab63f387a70f7e)))))) (q (q (q (q (q (w 0x1e9c3ef8a8f0ebd 0x2dee3f386730fb6 0x1cc556c3a91559 0x1e1c0a88b7b0316) (w 0x2dec55687f496f7 0x244c3da4aad8f0e 0x2ab41d687a716f7 0x26f414181bb1216)) (q (w 0x2de417a8b7710c2 0x1c450825d0502 0x15fc3f0490b86ea 0x26f6344862b0ce6) (w 0x2ab63ef88c30fc5 0x1efa22cc51708b1 0xacc43a8b7d877a 0xe0455685f70512))) (q (q (w 0x1c450825d16f2 0x1e9a556c28106ea 0x2ab44bbc78712ee 0x1c450825d16f2) (w 0xbd45bb828106ea 0x2ab45768942955b 0xdd4485873302ae 0xf043de47338502)) (q (w 0xacc43a81bb10fe 0x260c0af828b07c2 0xdd409d89a10922 0x21fe03185170c86) (w 0xa0c2fb81bb0afd 0x2634345490b8512 0x1cb443f4943835e 0x190400388a11366)))) (q (q (q (w 0x9741ba87331316 0x21fe10c89408e67 0xdd403182811365 0x176a140c0071142) (w 0x16bc4dd8491083e 0x4ec31c8643118a 0x260c1ba835f021e 0x145c4c5864310fe)) (q (w 0x2de4399856f1366 0x1c450825d0502 0x262c338894306ea 0x176e140837504ba) (w 0x2a6a4a0c5c91505 0x25043ef49438cae 0x6bc14182b30f4e 0x228412e8b790402))) (q (q (w 0xbd45bb8375000e 0x1ccc43f82810f0e 0x263628b813a9283 0xacc43a838116f9) (w 0x4ea4d9c25d0bb6 0xe6c0c889bd09fe 0x250c3da4a839176 0x1f9c541899f0f7e)) (q (w 0x250e3d389950702 0x157c541c4410e35 0x28844858a8509c2 0x19444de893f0d32) (w 0x1f7c4a186930ce6 0x26541c085970f4e 0x6e40dd82890bee 0x26cc2ed856f1282))))) (q (q (q (q (w 0x21fc3c382f516ee 0x9741408b790e66 0x1e1ba80071142 0xa0631986270635) (w 0xc6619086290631 0x2c8a190c2b311e1 0x15be1b78a5d0736 0x176e17280b3063d)) (q (w 0x1bfa399c2bf1079 0x25418f48a1857e 0x242e560871c91e3 0xcda4a0c1cf0465) (w 0x19c43454943844e 0x26ce2678824932b 0x2b9a4dec4970b45 0x230a52ec36b05d2))) (q (q (w 0x7ac5b24a858bfe 0xc6610583189537 0x24b2556c1790d99 0x18943464ac183ee) (w 0x2a3e0e78a8e95cf 0x2bb601d86d10d8d 0x23ba591c0811079 0x82411a48ef8cde)) (q (w 0xb9c19e830a96cb 0x2df605884a096f3 0x6b25bfc4e10d19 0x11f400541ad8ac2) (w 0x2e0e0f381fb1703 0x84a5c2c479091d 0x2dcc18142139586 0x2dce0c683d49587)))) (q (q (q (w 0x2ca41964b878682 0x136c0274b29865e 0x2e2e05d86c09713 0x1b125c6c5090d21) (w 0xff424d46c58346 0x28405486ca971f 0x26e60c689b89723 0x23a25c9c6e107fd)) (q (w 0x1512474c66f05de 0x4ea5cac5430876 0x13343f54b978326 0x2e6e27a864c9733) (w 0x76a5cec02107f1 0x23725cfcadf038a 0x13c421a48dd915a 0x2e6623c8b9889e3))) (q (q (w 0xbea5d0cac5077d 0x14b25d1c62912ee 0x2aba5d2c54709c2 0xe044514ba78c4a) (w 0x2eae48f83629753 0x2eb610083810659 0x16425d7c2911515 0xefa5d8c56703da)) (q (w 0x19443f34bb38702 0x6fc0a38a8a976b 0x11e42658ba6976f 0x2eee2e687c89773) (w 0x173c2b387f91165 0x13342474bbd8c4a 0xfb45de87d108f2 0x19325dfc6550ca6))))))) (q (q (q (q (q (q (w 0xfdc2484bc185de 0x1eb417882f30016 0x51c37184168f5b 0x12441df80ef07c2) (w 0xdc1e082c10572 0x2f0e32a86530b9a 0x12445e2c3f30869 0x193423f867d178f)) (q (w 0x195c3278bc30f5a 0x11fe23c8177098e 0x1f4c23f84ff15cd 0x11fe5df86550ace) (w 0x2b9c23c84ff1785 0x2efc23f87c70fa2 0x131c32a865302ee 0x1eb63408bc088ff))) (q (q (w 0x11fe5da847f0f7d 0x159c3e3c4790f59 0x11fc3ec87b10f9a 0x19543298bb50c9e) (w 0x2a3c3e7447f8cae 0x11e42668ba68fb3 0x1f6632a86250fb2 0x3ba547ca8f0f89)) (q (w 0xae41df82fb176e 0x2a3c01b83c10582 0x5dc3ec894b0152 0x1f663128629098e) (w 0x18a43ec88090fad 0x20243de47d788fe 0x1e1c314847f0fae 0x1f5e32a87d288ff)))) (q (q (q (w 0x11fe23f87d99772 0x165244dc2ef1135 0x19324a5c3f30c0e 0x13fc49a4a8f8ad6) (w 0xbc400583f70d1a 0x11e432687b505e6 0x193c2b38bbd0fa6 0x195c32a80db0c4a)) (q (w 0x150249ac6530fc6 0xbe45d14ae788c6 0x24d65da8681126a 0x1f763ee86291011) (w 0x2c5d1c3f7091d 0x132c32682f305e2 0x159c47a864f08f2 0x194432a87d50fca))) (q (q (w 0x190c41d47e5926a 0x194432a87d50996 0x24be314892e91eb 0x194449788f50ee9) (w 0x1f5a3f2c9350fca 0x24d43f286b51146 0xe8c3da48f588fe 0x195c23f87e511ea)) (q (w 0x132c5e2848e91eb 0x19f432189350fae 0x1f963f288f50cfe 0x73c31389db0925) (w 0x19543ea84cb0b92 0x29c17f48f58ca2 0x73c47a85130eea 0x24d432886290fc2))))) (q (q (q (q (w 0x132c4dd42ff8fca 0xbfc35a87d71146 0x1ed23f2c47f126a 0xbfc3f283a30cae) (w 0x19f459947e588fe 0x193c57987d71146 0x186c35448f58d6a 0x14c42868b330cfa)) (q (w 0x23d41d189710f66 0x1ad43f286530cae 0x11fc327893505fe 0x1a145e242ff8f0e) (w 0x1aa65d9833688ff 0x1f961d682ef066d 0x23d63ef85c70f91 0x159c4658a2d0c99))) (q (q (w 0x1294395492f8ba2 0x19fc3528bc5066e 0x24bc2d786450cfa 0x193c2e8856714ae) (w 0x129617f821f08f2 0x9bc2808b9f0fbd 0x28417d868b0d1a 0x129417e83c10152)) (q (w 0x8ac312862902ee 0x2ed43eb87db05fe 0x2cda252c6570f6a 0x1f8a352c479099a) (w 0x12963df8653094a 0x24d610f8b0b1459 0x92437980211459 0xbec34681bb09fe)))) (q (q (q (w 0xcb419780d110b2 0x193c10f83a3067e 0xbfe17f86250c52 0x1ed256ec5c715b9) (w 0x1f5c2528bb505fe 0x19543e842ff8cae 0x194c3f144a58ca6 0x11e45d342ff85fe)) (q (w 0xbfe3ec82fe8fa3 0x232a3ecc5df143d 0x218407e4a1f8ba2 0x87c1968333126a) (w 0x1d7a430c0410686 0xf4083493585fe 0x2c2e4d38bc495e7 0x1ca4acc95912c5))) (q (q (w 0x6140394b338316 0x7e42c94b9f832e 0x1a045234ba787ee 0x12342778bc49767) (w 0x87c1964bb7891e 0x28b41994bb98686 0x21861a1821f10c2 0x1d5c5da864f0f8d)) (q (w 0x159c32b87510caa 0x18142c947c785fe 0x25e431482fa977b 0x1a843538bb692f3) (w 0x12b4516864d0cfa 0x11e45d185670196 0x1a9e3e887d68d43 0x19f45dbc67f0869)))))) (q (q (q (q (q (w 0x8ac17f8978977f 0x1a9c26787c692f3 0x133c4bc47c78fae 0x1a9e3eb86a70f8e) (w 0x1a8202ec05d0275 0x133c3e846a1899e 0x1a9c4418ad68f8f 0x28b23e8c0cb1772)) (q (w 0x2a441c649143e 0x25e606584cf14ce 0xbfc3a6864f0d41 0xe2350c6a7176a) (w 0x1b4434fc4170d3e 0x2cc43458b1f0af6 0x171c56b83fb05f6 0x1df426186a10f06))) (q (q (w 0x189c31286290fa2 0xeb435382ff0e9a 0x1f5c3538781176a 0x192c17889788af7) (w 0x32c1a188f70666 0x87c3eb864f126a 0x1f1c3a8457b8af6 0x195c2bd897105fe)) (q (w 0x1896089809c8af7 0x1052313c6a70f0d 0x24d4065834309a2 0x189c10f87d70a62) (w 0x1ed42bd8bb50c9e 0x2cdc20444158cae 0x1294267847915ae 0x10543d982ff0eba)))) (q (q (q (w 0x1e143ee86530cae 0x40a2bdc4150ca6 0x133c56b84090096 0x1ecc2bd83430196) (w 0x129417f875d0cae 0x2c4217fc653082a 0xcda20ac30b03de 0x15ee33682250752)) (q (w 0x30c45846279172 0x1c6c34b464f85de 0x7c02746a196c6 0x1b40a880fd009f) (w 0x1a9e3368af082a3 0x147c28085050d41 0xbea350c9491566 0xae41ca475d9586))) (q (q (w 0x2fe1c580be8f03 0x1d723c1c2e11575 0x5bc36347858962 0xb044f147b382c6) (w 0x1f1e3d983c1077e 0x3f43e8c0410015 0x1f7633986988faf 0x1c8c0b1816f0d99)) (q (w 0x22c65508ab31206 0x289245cc0270921 0xa94113493583ce 0xd8250fc33706c2) (w 0x1ca0dac337036a 0xf024b7c11312de 0x6d450f4a25857e 0x287e03b817c836b))))) (q (q (q (q (w 0x2e82533c07b046d 0x141c47e87830f0a 0xa9459f48fd82e2 0x2aee1778361065e) (w 0x2a561c171102d 0x22341964af183ce 0x2cc61ff85a4911b 0x3f2599c17f1665)) (q (w 0x105a59fc0470316 0x133c3d04ba187fa 0x22340bf87d6976b 0x5fe1a18b3f10c6) (w 0x193c0bf83ab00e5 0x5fe1a18b3f1132 0x18c434d8bad0b45 0xc2a1d5c49b0c5a))) (q (q (w 0x1bd4107464f9606 0xadc0be47d78d82 0x5f61df83bd00fa 0xb3a446c3fd0f91) (w 0x25424f42cf858e 0x1cec30c4bad88ea 0x6bc005473b8dba 0x2f0e3fc85949773)) (q (w 0x1b1a0dac2ef0369 0xfbc57a4bc98582 0x2f361f780289797 0x217a5e7c0810a89) (w 0x217e0818101010e 0x1f1a5e8c66f0196 0x1e0c3c247c7942a 0x16023e3c7c70f0b)))) (q (q (q (w 0x1ec11a4abd957a 0x2f560a3849c97a7 0x40a1d5cb7d0755 0x174c2134b7d8186) (w 0x2202213c04b07da 0xeaa5ebc5d1115a 0x2c421d5c5c107fa 0xc2c0ef81f11702)) (q (w 0x193a5ecc04b0082 0xb9c1a18bd916fa 0x280e0fc8a0296fb 0x1a325ecc0c30015) (w 0x1c0054bdb8ce2 0x12341fb8b8097bb 0x9c2474bdf8926 0x12043124be19622))) (q (q (w 0x2f8e49a830c8c4b 0x44c52386430139 0x18dc34a85a097cb 0x2f3e03e8bce97cf) (w 0xfe2312c2f70c49 0x59c5564be9804a 0x2fae0fa830c955b 0xa3c1498a370635)) (q (w 0x2676105899c8527 0x169440d83fb0955 0x10d2255c20b0b86 0x2ce421a4a37822e) (w 0x2bfa5f6c2f70226 0x55c08e4bef85d2 0x1d0c22f86cc97e3 0xd9a22fc6170e36))))))))) (q (q (q (q (q (q (q (q (w 0x2ac23a1c36117e2 0x12de25b85c507fa 0x2ac64d281c105f5 0x932163c2c716b1) (w 0x212c1464b5983d6 0x1525f8c05f03d6 0x4a4055843f04da 0x1bbc369810b024e)) (q (w 0x2043ae83650db2 0x1052093c547158a 0x193c23e830b03e2 0x20dc42b8a5a84db) (w 0x1f43624415861e 0x1924185443f851e 0xf043c28bc88c9f 0xefc21f88668d8b))) (q (q (w 0xd4103443f877a 0x1b4e5c1848e806b 0x2332377c3ed123a 0x20f2369c3ed0da6) (w 0x25421f475d8572 0x280a21fc0190b6a 0x2a5a41bc04107ee 0x215e3758ab30e66)) (q (w 0x190c3428683178d 0x24765508ad490cf 0x1a6e33d851d0d35 0x280e03c80111515) (w 0xf9a52dc5690b1d 0x1ec0774ad58e1e 0x1cce5598732978f 0x2b9a5e4c2970b41)))) (q (q (q (w 0x274e36689d30e52 0xd822e5c2bb0b95 0xcec1844ae785d2 0x17e43444bf385ce) (w 0xdc2e6823697eb 0xdc40fb830697ef 0x1c6e2f1871a97f3 0xc1a399c2b70e65)) (q (w 0x19b447f430785ce 0x2aa60f48aa891ff 0x2720d9c1b30015 0x10fa066c0cd021a) (w 0x1a0c21a4bfb827e 0x96416c4bed97da 0x2ff601b823485b3 0x24b2504c1651411))) (q (q (w 0x279c0774bff83ea 0x2aa61a48aa893cf 0x244a600c66d065d 0x19741df87fd17f6) (w 0x2fee171831c8cbb 0xbf20b7c16f0781 0x11445f44c0385c2 0x2dde1758b7688a3)) (q (w 0x226a48bc347122d 0x19a43f2489b8cd2 0x15ee177857a8fcb 0x1cb22dac2ff0b69) (w 0x65c517472d8ad6 0x2ec62e88bb0945f 0x28c23d6c6690f59 0xd2459e4a31899a))))) (q (q (q (q (w 0x2fa61ba8bec967b 0x298a2dec65f0b79 0xbbc45b4bed89b2 0x33617980cc916f) (w 0x2f92493c2ff124d 0x16fc4ce4be585ee 0xc1e19e83068b7f 0x21824cec0071681)) (q (w 0x11e44bc48618ba2 0x24be336892e92f3 0x25ba0a8c15b02a1 0xd24136496f86ea) (w 0x189e177862684db 0x49a25bc65f096d 0xba45fc41278522 0x256633489589683))) (q (q (w 0x21822dfc6610b7d 0x198425548618cda 0x189606786248957 0x23fa330c1e91259) (w 0x87c19b4bf98676 0x7ec1854c058cda 0x12c0208b10980f 0x145c2878be89813)) (q (w 0x17d415682289817 0x2f12114c2670c1e 0xd2606c49308f6 0x2f1424540358062) (w 0x122e32186830d0a 0x2a607c1c10ff5 0xb040b74c11804e 0x304e1fb849282df)))) (q (q (q (w 0x28a260ac60f1789 0xf9420b4c178ba6 0x1384239849a9833 0x30762fe8a7e9837) (w 0x1dca60fc4730939 0x18f42464c219076 0x309622884929847 0x2a4425880a10dbd)) (q (w 0x177c2b1859e8dbf 0x30a6342864c984f 0x1c8a615c683134d 0x1404616c6010bf6) (w 0x2076174881c985f 0x252422284e10fb1 0xdc43b247d99182 0xdd43c5476586e6))) (q (q (w 0x352618c7650ece 0x190c23e81b5116e 0x298628f8a609867 0x20c261ac1e906a5) (w 0xcf447744bb8976 0x73c55e483185ce 0x2ac655886c2957b 0x2a6a61bc1d30605)) (q (w 0x2fa254dc00b059e 0x2ce2484c90900c6 0x8540dc4b398d06 0x286e50d858097d3) (w 0x1a420d6c2550359 0x180434842558bfa 0x30ee2f78a449873 0x1aaa61ec66911c9)))))) (q (q (q (q (q (w 0x7ec1864c3f928a 0x1cc28a805c9883 0x98c13384350fea 0x20fe27b883e8a2b) (w 0x2acc3998a0f1079 0x27d60a089f4941f 0x310e0ac84f70a75 0x31162f782a90c41)) (q (w 0xc222b9c5730c99 0xcba61ac30d186a 0x1cc42954c47875a 0x312e3fe87b49893) (w 0x313601f81eb0051 0xebc1b082a90d65 0x4e40428134989f 0x44629c811098a3))) (q (q (w 0x2a2a29cc1d9156d 0x244c0e0891303a6 0x314e45089f8956f 0x2ac262ac4ff1731) (w 0x1a3262bc2fd0142 0x2a44317871d0a02 0x269462b4c5985f6 0x1c7433b8a9e98af)) (q (w 0x3176229860c98b7 0x1ff262fc1e10495 0x1145e64c61814e 0x266e265899a808b) (w 0xeb444d83751755 0x1cda5d5c68105de 0x2c24005473785e6 0x296e3028a5a979b)))) (q (q (q (w 0xa0a631c47b0869 0x17c01489b704c2 0x17c02249b786ea 0x2d262878b48808b) (w 0x1bcc09d814d00e5 0xb1c1fa8517189a 0x5361ba81eb00be 0xf0415f86ff100d)) (q (w 0x1a045d442c782ee 0x1a0461f887c9753 0x14046074c3f8cd2 0x150c62c80a90142) (w 0x5dc0a589f5172a 0xadc4038ab3072a 0x131c0bb83c1057e 0x2e565d483be93eb))) (q (q (w 0x5ac4cd85130ee5 0x2a4cdcb9502be 0x77c0f78b959766 0x12725d4c81d06e6) (w 0x2e426083651892 0x2dfc24e4c0f8eda 0x2e4260867708e6 0x303a5bfc76d107a)) (q (w 0x2dfc2158601166a 0xadc1de442b9566 0x14ac24e4b358706 0x1272295c62d0cee) (w 0x1a2c616847309c2 0x1b34398852b0d1a 0x11ce05c836586ca 0xdcc09a81131605))))) (q (q (q (q (w 0x1fda295c513103a 0xefc03c8383070a 0xd923fbc0ef0782 0xe143e980b90982) (w 0x2cd41e083bf057e 0x303e4b887b516ff 0x1a4c59a852b0855 0x5940b5815f0a7e)) (q (w 0x1a4c60787b502e6 0x266c3cb89710a7e 0x130459a83648857 0x74c54843658172) (w 0xd943e9452b98ae 0x5965bf816502e6 0x25c429f86930f6a 0x2a2c0b987f686cb))) (q (q (w 0x244c1c183850346 0xbf405482a7063e 0x1e4416e80b90982 0x10ac1b2878d0f16) (w 0x22221b2c99b12e2 0x1a044e5442b98a2 0x27e41c086ff179e 0x1f6a37fc793100e)) (q (w 0x1dba3c5c3c11142 0x1dbe1c0878b1752 0x1e5c3b788070fb5 0x228626387da8edf) (w 0x28223b7c3650edd 0xefc3d1c7a30a56 0x16d24cdcb35100e 0x1e2a070c3bf01c2)))) (q (q (q (w 0x266c1c18c530f46 0x199c3b788a10dfe 0x5cc51246ff86ca 0x11ce23987cc8edf) (w 0x11ca3c5c3851401 0x1e2c59a876f058e 0x11ce32b80db0eb2 0x1e4c05c81770fed)) (q (w 0x36c3ac84730f22 0x1bfe1b286930dfe 0x52c40b8ba90ed1 0x5dc1c08693072a) (w 0x201c4fc82b7057e 0x1ec44d889f50f36 0x1a4c06d86ff0f1a 0x14c139436586ca))) (q (q (w 0x30b418f81a90346 0x2a8417186c1141e 0x3c04f86db0d9a 0x1dbc07780eb1842) (w 0x14e32b878b166a 0x20ec029816b0ee5 0x6a655b87a680a7 0x14c442680b100a5)) (q (w 0x2512029c4cb08f2 0x1acc3268369036e 0xefc1c0868105d2 0x6de23c85310cce) (w 0x11e40db816b1841 0xafc0d441b78996 0x6a2139c3850706 0xe1413983c102e6))))))) (q (q (q (q (q (q (w 0x213406981b70706 0x36c26584790a62 0x6a407087a68353 0x21340698053036e) (w 0x11e406d85310996 0x34e5ae861880a7 0xd941dc80530d75 0x14fc0b240538f2e)) (q (w 0x14c32b869308e6 0x20ea029c7b50f2e 0x8da070c4790996 0xce41974165839e) (w 0x17042d141a985ce 0x15ca0dbc65507fa 0x9ce29d84f50866 0x13f21b2c6bb12b5))) (q (q (w 0x9cc1b244738cfe 0x107c1288329043e 0x67c26e808d010e 0x2c42280cd019e) (w 0x7bc0ef848d0922 0x4c459987f5162a 0x2fcc586830b025a 0x2bf433482e70676)) (q (w 0x4c445c81fe811b 0xd96184830b06fa 0x19f432685eb0d65 0xb9c42284350646) (w 0x11cc191c00b0cd2 0x25440e58582883f 0x156c3c387970fbe 0x54c29d84f50c9a)))) (q (q (q (w 0xf841f783eb083e 0x4c4246849109ba 0xcf4334837d025a 0x4b6173808d06ca) (w 0x2a20fc67d14d1 0x4440cf8c51022a 0xfac5db8111886a 0x2c4c20f8491004e)) (q (w 0x2341b2833d15fa 0x19a420f812d061a 0x13744e2447385ce 0xcf4334841f08e6) (w 0x107e173808d06ca 0x444239c5f1133d 0x9c33482e70c9a 0x2bf424883eb177e))) (q (q (w 0xc340468365067a 0x2a088c2e7025a 0x9cc19140cd819a 0xd943348027019a) (w 0xb9c096830d011a 0x145c287812f083e 0xed40a78942819b 0x1092139c66900e2)) (q (w 0x102c08880cd0bae 0x9cc0cf808f010e 0xb9c1b2833d15fa 0x2f82043c08d083e) (w 0x4b4186808709ba 0x2341738365067a 0x23635d86ac810f 0x1932066cbbf13a9))))) (q (q (q (q (w 0x144c046411188e6 0x144c29d83ad011b 0x4b657e86690a1e 0x211419b80231771) (w 0x54c0ac815d0266 0x1a0409683b5011a 0xb9c186866915fa 0x4b627f8bda811b)) (q (w 0x143c09681110869 0x19a428b808d08f2 0x1e52046c37305ce 0x2c02088cadf1566) (w 0xd8445b81b10a76 0xc1433482e7075a 0x2ddc5f5800a825b 0x11ec40e8305025a))) (q (q (w 0x4b6173864308fa 0x21c09d8279133d 0xb9c5bb8a2306fa 0x3340ff4087811a) (w 0xfbc1f58087103a 0x4b4248848d09ba 0xcec046866905ce 0x9c0d94087867a)) (q (w 0x1a0440e87ad148e 0x2342488373075a 0x4b615d8786819b 0x21e04384790199) (w 0x72c0cfc5ff11b5 0x2e5a0ffc5c90367 0x247c00586270046 0x2d5c0668c330a2a)))) (q (q (q (w 0xd841b18a47116e 0xdcc1d68681103a 0x19a4173808701c2 0x21e19e833b011a) (w 0x291c046cc4115e1 0xdcc1d68681103a 0xb9c57f808705ce 0x3361158052810f)) (q (w 0x5bc5508c1d0d15 0x52c59140e18ce6 0x29ec2a3843d0cea 0xa4455086910d1a) (w 0x5dc263850713f2 0xc165598a9e84e7 0x2762191cb450921 0xd9624e849b017a))) (q (q (w 0xd82060c0c101f9 0xcec454426784ce 0x2c1c2c943b585ce 0x2ad412c8398883f) (w 0x141438e439986ea 0x1d2a212cab30d22 0x309c38c4473903a 0x13d6345868d088a)) (q (w 0x300228ac669188d 0xe1c32e457385de 0x147c250458385fe 0x1a643ec83bc8baf) (w 0x17ae3398651127e 0x19322f8cadf01c1 0x311435546278d06 0x2fd232ec68106c2)))))) (q (q (q (q (q (w 0x1a0c23f46ff8cea 0x1d661b9876a88ff 0x22123b4c26b17e1 0x17145fe476b85d6) (w 0x1e36174830a8edf 0x12423c9c3ed1785 0x754437479592c2 0x24e419941d58376)) (q (w 0x10d2199c64b08e2 0x65c1cd47a387d6 0x164a3d6c3df07ae 0x193e1fb81fb0c9e) (w 0x117436080310831 0xc6490883d0db6 0x133c1a180cb0205 0x159c47344198096))) (q (q (w 0x1f3627186368f63 0x164a3fac0a11805 0x80c11947f7876e 0x6fc16f82fa9077) (w 0x10ae089842a909b 0x10aa437c88b0016 0x2ec018442b85ee 0x158c140831f0536)) (q (w 0x169429086330aca 0xff425b81b70a36 0xc62e686550416 0xa062c28a7d131d) (w 0xcc2a38081046d 0x77c18644b782ea 0x14e4548488585d6 0xc0c50180f09143)))) (q (q (q (w 0xf041c5838905be 0x5ac05388f305fa 0x50414b8a1e8713 0xe2e1de8231046e) (w 0x22a63468c2f0d15 0x4da45bc3b7140d 0x4ea09bc3750732 0x1f6434c48b980be)) (q (w 0x256234cc673127e 0xd0c06182f3167e 0x9ce13988048fb3 0xc22473c2e70615) (w 0xce4473493986d6 0xf641d0885891cf 0x199c355493f87be 0x1b8e14786e29287))) (q (q (w 0x228a4acc36b16dd 0x228e1ce86810d6a 0x58605b816101d5 0xc320b4c16916bd) (w 0xba445d49618362 0x11e429d8c4e9337 0x7e00f80909363 0x271633b85010d11)) (q (w 0x49a422c2ed1089 0x49e28387831542 0x51c03c8011175d 0x3ac07883bf0782) (w 0xbf416f830302ee 0x272e0548c3681d7 0x1232182c52b0609 0xa224eac479099e))))) (q (q (q (q (w 0x2ad41cc82590256 0x280e10b8c5e9403 0x2b32507c0411609 0x136460b4a23839e) (w 0xf64168839a944b 0x134c4ab4a6987be 0x29f629c871c92af 0x2172213c4d9084d)) (q (w 0x21b207acb9f01ea 0x74180486d83c2 0xd82180c3e90036 0x41a545c39705de) (w 0x2e7c4da4ab78912 0x255c42e8b9e959b 0x251a4abc04b0196 0x7643fd85038a06))) (q (q (w 0x1fd417e830305be 0x2bc605385f90bfa 0x2d6257ec38b0781 0x6ec4ed403f807e) (w 0x2bfe04a849c93b7 0x2f1a524c0a91491 0x15a45de4b0182ea 0x1b8c1194b0583ee)) (q (w 0x1b8e01b8bf711ae 0x8ca4ccc0371331 0x3ba583c23100f2 0x4fc1df41238246) (w 0xba41b58854827f 0xe74340894290ab 0x17662cb85d89287 0x1752204c5970811)))) (q (q (q (w 0x165c20545d58b2e 0x159e2b387e28817 0x1f8a2b6c56d0fc5 0x165c3f445ab8b56) (w 0x187e2cb861e8fd3 0x1f8a2d6c5ad0fc5 0x16bc3f145b38b66 0x16c62d887e28b5f)) (q (w 0x18822dbc5b70fc5 0x165c11346218b2e 0x173e2e787e2844f 0x1f8a336c66d0fc5) (w 0x19ac3f145d18ba2 0x199633287e28cd7 0x1f8a10fc21f0fc5 0x18743f1461b8c36))) (q (q (w 0x16a62d487e28c3b 0x1f8a202c4050fc5 0x8643f142238446 0x87610e87e28433) (w 0x1f8a112c2250fc5 0x23343f1487b90f6 0x231e46387e2919b 0x1f8a49bc9370fc5)) (q (w 0x165c41046f18de2 0x270e4e187e29043 0x1f8a49ec93d0fc5 0x29cc3f148819102) (w 0x295e52b87e294e7 0x1f8a43fc87f0fc5 0x21843f148dd91ba 0x2c4e5d887e290c3)))))))) (q (q (q (q (q (q (q (w 0x1f8a497c92f0fc5 0x220c3f14887910e 0x20ce41987e29107 0x1f8a252c5970949) (w 0x15ec3f146a78d4e 0x28c651887e28af7 0x1f8a0dac5970369 0x165c55d4b2397ae)) (q (w 0x1b4e36987e29577 0x1f8a596cb2d0fc5 0x2fe43f148ff91fe 0x2c8659087e29667) (w 0x1f8a114c5970451 0x165c4ee4b3f980a 0x19762cb865c93bb 0x1f8a3d8c7b10fc5))) (q (q (w 0x165c62245738ae6 0x1f8e33983048b2f 0x292433b81c516a9 0x22f4346869105f6) (w 0x292656f87f5159e 0x12a24ffc0a713fd 0x50c2a14b45899a 0xfd422c41438a46)) (q (w 0x116610c85b087eb 0x291448f827b060d 0xce40d489891136 0xbbc1b588551336) (w 0xa94566427b8cd2 0x14544c4899f148a 0x28d2183c2ef0682 0x1e9c3c38523838e)))) (q (q (q (w 0x291459581a9067e 0x262433485f70f2e 0x22e24cdc99f05de 0x2ad421a800b08a6) (w 0x2b4c3b989551766 0xc1c3af82ef1312 0x266c340898b1156 0x20344b643078f7e)) (q (w 0x1824217811c901b 0x241457d89850e6e 0xc1c3d3833904f6 0x235417789890cd2) (w 0x1a04455880d0fb6 0x1efc4cf899b04ee 0x27742d5864c84f7 0x226c1e586ab149a))) (q (q (w 0x1a0404d80990fca 0x226a183c66905de 0x20fc25386ad0796 0xbbc340835b060e) (w 0x352183c36f0cd2 0x57400487db1146 0x1ab461f875f15a6 0x2cac3f283cb0682)) (q (w 0x10bc183887d148a 0xdb433486810c1a 0xdbc3b9836b0f4e 0x10cc1838b4686b7) (w 0x1efc177827b06b6 0xd2c409878684f7 0xdb43cb8c610ebe 0x1ed416e836f0ee6))))) (q (q (q (q (w 0xc1e3df836b0f4e 0x40442c80891711 0x1d7c0cd83dd01fa 0x199c351853b18c2) (w 0xdac3d387b5073a 0x269c3df836f0ee6 0x1404d8099060e 0xdbc3408159107e)) (q (w 0x1a4204dc3590f7e 0x1ad43ed83078a0e 0x179404d86af06b3 0x182c1ce827b0bee) (w 0x1efc1b7877306da 0x74c0518ab08137 0xd6e48987fd0e6a 0x1fac62e809b168d))) (q (q (w 0xdb430584d71476 0x66c1ac863d0c7e 0x1d7c2fb83070fb6 0xdbc3d3877318c2) (w 0xe7413d87b506d6 0x11b42ab409b8f7e 0x23441ee82cb1342 0x26c4ae87870696)) (q (w 0xc1c3ed819b09ae 0x18f4630875f06b2 0x1dcc1b687970bee 0xe7413d87b506de) (w 0x26e3df836b0f4e 0x3174306844b0ab1 0x1f6c2f2819b09ae 0xd64183875f0d56)))) (q (q (q (w 0xdb434085f718c2 0x1ed404d836f0ee6 0xdac3d3839d04f6 0x964406409b8f7e) (w 0x13bc21a43cb84ee 0x2b4c3af444b88a6 0xf6c09b8b9f0ee6 0xf2c13b827d0fb6)) (q (w 0xbd43d382a9128a 0xd8c42a86ab0896 0xe744ba86810e92 0x2ad440b87728897) (w 0x9de13b83db02be 0xaa413b89371289 0x199c23c89430cba 0xd7434087db1886))) (q (q (w 0x1efc1ce844b0a32 0x25841a84277896a 0xf6c14e885904d2 0xf2c26b854d07b2) (w 0x5641ae897504ee 0x1efc1ce827b0896 0x10d4229844f0926 0xe74225897509ee)) (q (w 0x165c33242778f7e 0x1a0413b86af0d5a 0x10d213bc7bf073a 0x1ab427b827b9342) (w 0x22ec1af863f0c96 0xe74340897504ee 0x241c4db42778f7e 0xfdc01380210c16)))))) (q (q (q (q (q (w 0xa7440c86f2853b 0xd7c2fb8159107e 0xbdc17a800b073a 0x45c13d429d9176) (w 0x9ec1ac877284f7 0x192c14e86b30bca 0x17dc45d835f0c7e 0xc1a13dc39d0d02)) (q (w 0xd663b9829d8bee 0x1cc248863d1361 0xe745ab868100ae 0x98c55a813a8797) (w 0x115c22783cb0016 0x2d5c087843508a6 0xe741ae83591766 0x2d221acc5e90fb6))) (q (q (w 0x268421a860d04fa 0xc1c3b9427d8bd2 0xd641b1864b04fa 0x9dc35a87db04f6) (w 0x1efc340839d0136 0x2db43f3409b8bee 0x9ee63087a684ef 0x9f623c866b0c99)) (q (w 0x1d0a183c66d066d 0xd66004825d000e 0x2fa213bc09b04ed 0x241a1aec2f504c6) (w 0xf2e53487ad030a 0x2504148807915d9 0xc7c405814711b2 0x112e10582dd05fe)))) (q (q (q (w 0xf6414f814f119d 0x11b6500899c889f 0x10fa05ac0b501d9 0x71c1c540ed827e) (w 0x43c42c413f8782 0xcb21c5c3d506c6 0xf2442c843f818e 0x257c1ee43c98696)) (q (w 0x155e1cd836289df 0xefa2d5c29504e1 0xfc03945e982c6 0x10642048ad6807f) (w 0x20c04586b08c13 0xe7c4af8891173e 0xd2c10b88e5066a 0xcd64af89628107))) (q (q (w 0x87c497847d11b9 0x182e1c383be873f 0x301a351c4cf17a1 0x402358c33d05ce) (w 0x43c09b47ad818e 0x4de43a890704ea 0xfb451484850921 0x109c5c2840a84eb)) (q (w 0x1124214448587da 0xa5c117444d889a 0x80417785148fcb 0x24f228ac62b0b46) (w 0xd1c49c480d832e 0x20fe27f89d49033 0x142461c48559292 0x228e0cb898690fb))))) (q (q (q (q (w 0x2caa45cc34512b1 0xe1c2f548bb8cda 0x22d645a89488bd7 0x233e173833b0615) (w 0x1a2a029c08700a5 0x29c17e862f15e2 0x984302828a810f 0xbf4076831c8517)) (q (w 0x3b616e82ff1226 0xbbc1d686690cb9 0x31444448134863b 0x86c079885c8cbb) (w 0xddc18440f3973e 0x21d414148d985ce 0x1994356487586da 0x24de1a389e891bb))) (q (q (w 0x124a4a0c1cf150d 0x73c549494392a6 0x236619c88d8928b 0x235e46b841113ad) (w 0x2122427c84f0b25 0x177c30148d791ae 0x1a2c2d08739088a 0x18bc31988bd134a)) (q (w 0xf2a301c5c30ca6 0xb8438643cb86da 0xbec181801b05be 0x1ce651a85fd1572) (w 0x151a4a9ca7d0e31 0x14b24aac45d0a0a 0x2f3c2d380ef0932 0xb0c30c806900f2)))) (q (q (q (w 0x1cc438087410346 0x1fec48a852b1522 0x140462d86c9085a 0xf0440382910a0a) (w 0xbfc07580a90fea 0x1c62034c177098e 0x292433b843d0a56 0x1a443468547158a)) (q (w 0x5dc1e0880700d2 0x141454e4069898e 0x12f45c74079958a 0x17342648a0c8587) (w 0x14ae0f687b0885b 0x14b633584050b65 0x1f6a26ac4d50fb5 0x1ad43ed4195832a))) (q (q (w 0x135e26b87da8b4f 0x1f6a0c9c1930fb5 0x144c3ed418f831e 0x144628887da8a27) (w 0x1f6a2a4c5490fb5 0x14bc3ed45318a62 0x14d629a87da8a5f 0x1f6a299c5330fb5)) (q (w 0x11a43ed454b8a96 0x15462a887da88d3 0x1f6a2a7c54f0fb5 0x13443ed44db89b6) (w 0x132e26587da89a3 0x1f6a2a6c54d0fb5 0x14343ed419b8336 0x6260c487da8a1b))))))) (q (q (q (q (q (q (w 0x1f6a0c3c1870fb5 0x6743ed41838306 0x6660cc87da833b 0x1f6a2acc5590fb5) (w 0x15543ed45538aa6 0x14ee29f853a8aab 0x11aa29ec53f0a79 0x14fc237446b8a7e)) (q (w 0x186629f86ba88df 0x1ada26ec53f09b9 0xcfc49f453f8a7e 0x1ade1a089568d6b) (w 0x175a35dc34b1145 0x136424245d78cb6 0x3ce1a580f2890b 0xb0a2e2c5c51331))) (q (q (w 0x198c1b2465b8cbe 0x14e115805286cb 0x154a1d5c6590755 0x2d122a9c555011e) (w 0x159c45946c9880a 0x135436947018b9e 0x1cc6286848c8da7 0x7c452847db88f6)) (q (w 0x24fe0cd81009147 0x2c3a4abc4ff15e9 0x13ec326495983e2 0x13cc5cd44f989f2) (w 0xf7c1d0890689e7 0xc542d144fb87b2 0x1c416a43158c66 0x18e4322833485ab)))) (q (q (q (w 0x20ce10f8832866b 0x26002800903f9 0x1c720fec1af044d 0x11e436442278e1e) (w 0x268c09c46c98cd6 0x19b4326406780ce 0x14343f5496185ce 0x13dc29e496d88f6)) (q (w 0x26161a3810092eb 0x197634281170cb9 0x261e22285df0e31 0x20ca39ec73d0c2d) (w 0x25c17e48338cda 0x14e42bb82e10c6e 0x1a04385498985fe 0xdbc0ca83da9333))) (q (q (w 0xad415e89109337 0x17143b789c70392 0x20f24cfc20b006e 0x67403949a38706) (w 0x2e440d49b18312 0x23ca4dbc20b0b86 0x101427645f18be2 0x14c425449c78cd6)) (q (w 0xf640c4885893af 0xf7a0c4c34507ae 0xe9c4498859033a 0x2c6c05d849e833b) (w 0x1a2c56f862d0cee 0x157432985ff0afa 0x16ee1fe84bd0b76 0x27a60eb83e50b01))))) (q (q (q (q (w 0xeae25e851f0755 0x146429884c31069 0x225e27f8896906b 0x206a500c39b06c1) (w 0x1dc06986db1716 0x27cc0de8ab3070a 0xf044e68b35046a 0x6f615d85c30416)) (q (w 0x1ca506cc2d16a1 0x170452f4a298326 0x21840618b229477 0x25661a4895890c3) (w 0x7600e801b0605 0xd24522c1f10f19 0x29362ff857c9493 0x135a3c6c3490f19))) (q (q (w 0x297e2068be11266 0x2c0c26c88971045 0x1f843c681e90f32 0x171c0cf48979492) (w 0x1e640dd88970f96 0x29243f0878d03d2 0xb4c0878556833f 0x2e3441e42d390b2)) (q (w 0x1b345598aa1185a 0xf043c58b35057e 0x1edc0cf876102d6 0x1e363ba87990f17) (w 0x1dd244bc4ff0fd5 0x8ac163878b0a26 0x1e643db819f0ec2 0x1e623dbc7c10cc2)))) (q (q (q (w 0x67c3e0878b186a 0x11f408980668f17 0x207433081ef1606 0x19e174878b0eea) (w 0x19c1b883730f19 0x19e45c87c10f6e 0x19a0f7c8b90f81 0x23cc3ba478b919e)) (q (w 0x230c599838117de 0x7bc03382e70676 0x17fc0dd819f0ec2 0x7c43f081e90f32) (w 0x177c51d40678f16 0x19d4345819f8bc2 0xb3c45682d683d3 0x220c58c847d0546))) (q (q (w 0x24bc41985d1073e 0x21ca0f7c66d043e 0x2e1c59442d78ba6 0x254a1cfc39711aa) (w 0x17f42fc8aa10f06 0x110458d870c8ec3 0xbf42be86910146 0x18bc31586750cee)) (q (w 0x7444e847758d16 0x1e2e097839883a3 0xbdc2ab811900e5 0x734054886a8233) (w 0xcfc10f88ba8f1b 0x2ae45378c5a8f33 0x1ede51a85f905f6 0x2f4c441c51f179d)))))) (q (q (q (q (q (w 0x177c34548ad8a3e 0x230e541841a9177 0x126c20086e10e79 0x227434e862d0cf2) (w 0x150239ec51f0972 0x1ec46149d180fe 0xfec2d885b90e7a 0x117c2a082010c22)) (q (w 0xa64316849b0b3a 0x1fbc05e88bf0636 0x227433d869d0cf2 0x1ee28f86570972) (w 0xd401c80010421 0x1b3c37c84410836 0x1b64035836514d6 0x117c2dc854100f6))) (q (q (w 0xa641fd859d0b62 0x184418d849b0402 0x2ec316867b0cf2 0x227434e88bf017a) (w 0x147c25c86570fde 0x1364083400194c2 0x166c51340358096 0x26f45f340398c56)) (q (w 0x18c401c849a80f7 0x1ec18f40bb8a3e 0x18d4189849c80f7 0xc4e2e887868423) (w 0x147c25c888314cd 0x117e2b3858e86cb 0x1d3224dc9d10a85 0x166e4208753068a)))) (q (q (q (w 0x263c24d85fd13a5 0x2e40bd45b18dfe 0x118c20085450bae 0x20f439287170c26) (w 0x19e628f86d90d9a 0x20f2165c2cb173d 0x5ec22e80b9183e 0x150c24d85410bbe)) (q (w 0x147c25c8657131e 0x41c6838f070e 0x1a761b587588cf7 0x2dca367c657162d) (w 0x147c367473d868e 0x1d4e5f787628d9f 0x1d6600083870f7d 0x11c432d871b0c6d))) (q (q (w 0x13fc2808505091a 0x84434a838d0cf6 0x195c25c851f0002 0x1d641a384dd0d9e) (w 0x1dcc5f7840d092a 0x167403d469595d6 0xe3c4ec80bb0b32 0x1ee28f8211071a)) (q (w 0x1a54231843d131d 0x126c36c87250a82 0x12e428f87a7071a 0x2ee2838001071e) (w 0x2e4580807b0941 0x22ec36e44638a3e 0xc7c2ce84010e26 0x178c51f84008943))))) (q (q (q (q (w 0x128424b86370072 0x1ec24d85050a02 0x84433987a70d2a 0x147c25c8b170002) (w 0x22b433c40398cae 0x1d6c2d885c90a0a 0xba42398be5011a 0x166c3df83470e96)) (q (w 0x175c28d80b1062e 0x195c58b84630072 0x1a741c683810972 0xe3c3d386950176) (w 0xe628f8001070e 0xe1c01c869d16dd 0xe605d87a70002 0x19ec23884dd101d))) (q (q (w 0x2e4231849d081a 0x2c5c5758001092a 0x1d7c32b84b90a3e 0x126c0bd854280f7) (w 0x2b404b8afe811b 0x642ef87230dd2 0x25e17d82fd1182 0x2ee3b981370f2d)) (q (w 0x2342828501012d 0x1ec06d8b1715d6 0xe3c1c6803905ba 0x12e428f8001070e) (w 0x136c4bf40018cae 0x1a2c22183e8811b 0x4de24287e8812f 0xc5e3258bed1115)))) (q (q (q (w 0x271c20284210869 0x249a1c7c56d112a 0x2c41c7852d0402 0x1fa447a847910f6) (w 0xe3e47a84cd0b72 0x2c12c82cf007d 0x290c5238361021e 0x7ac445403f86ea)) (q (w 0x1dcc015824f007e 0x3bc340887f0402 0x1f9c1c0892713fe 0x1ec05c82a702ee) (w 0x136426a875f069e 0xbe41dc8311096a 0x265c3f485b90f2e 0xfe1c787d311ea))) (q (q (w 0x93e3258a631115 0x2c605865d1211 0xbec0dd8045069f 0x1dcc022c37505ba) (w 0x10063cb824f18c2 0x25ba022c24f0089 0x22941d783b10316 0x10163408375148e)) (q (w 0x26fc06c815b06d1 0x154421a80ff04c2 0x1cac02c846f0a1a 0xfbc22680290852) (w 0x56e2dc80051796 0x21a405e83830d8d 0x8740398075124e 0x1d14167824d0402)))))))))) (q (q (q (q (q (w 0x14e4127815b0016 0x1ff417d80a30376 0x1d7c02580450ee6 0xb74188887f0802) (w 0x1fa42dc87df0f2e 0xe3c3e988f5132e 0x43c167403f807e 0x10d4130828306be)) (q (w 0x2c02f814d1692 0x1a0400383751766 0x2f63b08774808b 0x25dc1c080450ee6) (w 0x1f9c0dd81c503b2 0xfc2c182fb01da 0x1e5c16e82f90fbe 0x135c0d08bde807f))) (q (q (w 0x1cd427f85070d86 0x20d44d9414d8d22 0x16843e989870cce 0x17040d381a3036e) (w 0x17dc29584091542 0x28943e485750f2e 0x1d7c32b814d0376 0x15d411586bd18c2)) (q (w 0x1b120adc773007e 0x3b41c183850f66 0x2aac3f341a78f0a 0x1e1c35e815b0346) (w 0x15d43b980a3034e 0x19720adc019007e 0x2f3421a82f71816 0xdd40038a5b1296)))) (q (q (q (w 0xe0402287e6834f 0x3b63cb80ed0b06 0x2404471808b05b1 0xa2c21a860707ea) (w 0xfdc02f80291692 0x222c1a7424f86ea 0x1c1ba80ed049e 0xfc3cb83b902b6)) (q (w 0xb7448982fd0376 0x10d45b5800a807f 0x25b45d1851111a6 0x32456787df0fd6) (w 0xdfc26b80c5095a 0x11e41dc82f904d6 0x252444b87de818b 0x31433387e7159e))) (q (q (w 0x1e1a062c4d708f2 0x6f420587df084e 0xfc3e98583159e 0x13fc5e587f28193) (w 0x17dc23e86910e86 0x23342b388b30c9a 0x3b626b85cf12da 0x3b40adc8110fbd)) (q (w 0x32433283170d02 0xb7406285830fce 0xee417c826b06fe 0xb740ad40c5807e) (w 0x199418b868101da 0xdfc06485830fce 0xee417c803f04d6 0x252462a87de8193))))) (q (q (q (q (w 0x32429887e710f2 0x1eca062c03f018a 0x27943c281210b56 0x4b44e68903038e) (w 0x77400540c98f0e 0xd0c440884303d6 0x3b62dc81370096 0x4863c389410fbd)) (q (w 0x213c09bc1bb1285 0x56e3c287350bee 0x135c3c3812107da 0x71405e41dd8ee6) (w 0x289205eca8703b2 0x3b405e87df03da 0x1ed43b9879703ba 0x102c43041dd818a))) (q (q (w 0xa2e0258419084e 0x3241458acf0fbd 0x1dcc06287b503ba 0x1e1c4cb8abc818b) (w 0x2b6c01f41dd8fbe 0x77404683430f6a 0x2bd454083e10fbe 0x135c0628513031e)) (q (w 0x144c0c7899c811b 0x2b3c3cb80bd0ee6 0x2f604687df11ea 0x7bc10b83fd0665) (w 0x183a062c63d0686 0x61c039428b83c2 0x85411f8199030f 0x3143da82dd0516)))) (q (q (q (w 0x2c5e287d3097a 0x26ec246885113aa 0xbfc60988230926 0x2343e484d70772) (w 0x2a843fd40c5817a 0x70405186010333 0x244c17e835b03a6 0x17743b9803f05ba)) (q (w 0x7bc2f68832842b 0x1a3428a87e6847f 0x18243e983fd1292 0x1ed41a1823f0b82) (w 0x144c2868435042a 0xee417f84ff0a22 0x85605e808d0f92 0x31211fc1d30ff5))) (q (q (w 0x257401f40c5842a 0x4b4064813e842b 0x1764111413f8f0e 0x28b40f2825f14b6) (w 0x2254428800b178a 0x144c60988230926 0x10f4209428b89ae 0x67c1fe871d0886)) (w 0x102456b87d3097a 0x167c2ff0f92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(1,2393537275542229060697059556999172),(3,11611168925),(4,810742502202318995),(14,4630945797),(15,62870636617056572025176197),(23,3246955748884884955141),(24,31133418919791601765507113),(26,905324691513933977),(28,572010484828921908),(31,35737819324460),(33,1044945627757355141),(34,9408695256640170262685),(39,900812295524974729),(41,77075699496499347922100249),(43,8117436690524915507333),(46,8117490733720645378193),(51,139650124816510),(52,311992930234601781033416589337),(53,222654191878160),(60,119687567288489461315674144),(61,684616968858951735),(65,74357498064845240215560345),(67,55528894210073),(70,905307644183978037),(75,1459233356188786692),(77,17114701888),(90,3247018783885699997704),(93,990898032772218908),(94,1026904834122981429),(95,69825498456095),(96,6789122482486937542792),(98,761192456108122165),(100,756640475083284509),(102,9408659227293394673689),(105,4649079464410648657936),(112,38387305937407403442380829),(117,3579064702804546494484),(118,7416415371482147004521),(121,58337423097463289532391577),(122,8006756223334684565657),(136,15302230123),(140,9224241334948629471376),(141,120407396147332),(144,125355600289821),(145,28110772063615235758661640),(147,240186966313923766180110385181),(150,92363339210797),(155,118760410488885),(159,50778721778963058837004312),(161,38387896309796549945917471),(166,8449297895877536530436),(168,60453338465722317271195801),(173,8449581671034183295005),(176,3246874671996763054100),(178,3837377660034230853640),(180,3246811620502199779345),(183,35736879603729),(189,19344510362924130330935312),(190,29016618026728600356749336),(191,824251651078693014),(193,88521357631584),(195,783714856117338208),(196,77378373754336014509613152),(199,88521223381088),(201,88521223315552),(202,106113677893728),(204,3911052035891749076996),(205,106113677860960),(206,633902376256418636705396236384),(207,4353922552585622577225),(211,8560320669634998337693),(212,9076667383459068944550),(214,6044420535703748113821091779346467),(217,57181383008297),(218,619044375591205962499971268711),(219,463924643527991334),(222,38084963738988908571369513),(232,3837377653436489867269),(234,574459795051730762488013561893),(237,2211045117288815011800500217724932),(238,125355600412725),(244,531483586814730313),(247,75566313199492378200973414),(254,783718705347731559),(255,6778363945),(259,16624242828372074685399044),(264,35666780062882018242256947),(265,30829600855720030204313616),(266,35737819324457),(268,92919941062758),(270,96218610196582),(271,100616656707686),(273,100616522457190),(274,100617059360870),(275,178677753790540),(276,5071186779644190955904848104808551),(287,262470491963585762160642637842),(295,69218087501876930238718085),(298,6778749005),(303,71032730632416633300484259),(306,9224430488882697879727),(307,9224430487233430438051),(310,7969894259285749473433),(313,53330676260889),(314,1044961022396932260),(315,1941568),(317,98959737724953),(318,1126024166086426726),(320,7748204527491295780900),(325,567036991035972443445279268960),(329,4686004453566807679023),(334,15905595421),(336,77378373745326614822183049),(339,391847256133115929),(353,4353895523839958990921),(354,14905257468874591666192),(355,3578961114515022086169),(357,869292046204280985),(359,8032329434375777081998451925532725),(361,75564985015901373666238621),(362,97318323159199),(363,1031448572972048548),(369,216057726263300),(383,974901),(384,11953940561512599298098),(386,549492484410286105),(387,7010587004609114587238),(393,128108473401384),(394,35667149065308140458106903),(396,463904850170945558),(398,1153061704957354087),(400,797228950245154852),(401,1062977070777991364),(406,855785096552431766),(410,9261134820346934010000),(428,9224353924939582382243),(429,486418999882915869),(430,1017909734395904163),(431,104466222497946),(434,38387232132428803246161937),(452,4685869347227119624217),(453,5071080303198994998999723787157661),(456,2361466997901248151568),(458,4648863263041232551952),(460,869289846644121754),(461,12953575568),(463,5071080302594384510736220365832349),(469,55617339782617703767531593),(474,125906363785385),(475,130307497607341),(484,77680605177708426292412569),(485,1153027619828375705),(504,8560320698774203957381),(506,8707800064223880511621),(513,98531291680770756681695240),(514,1148513023272624275),(516,13423403111),(517,14362927207),(522,103366442524841),(527,1062975420906373284),(530,1783484832576913453),(533,9224362932137696141459),(534,360328107062009881),(543,7010591510957521100953),(549,17282053283478733099583598636000542724),(551,633883637795520632512555835543),(552,125357748953229),(554,56825859922511189674950788),(556,8781695123062290407526),(559,1062977070777532518),(564,114912455172192),(565,114912656949345),(566,71334740793953647498469533),(567,114912656490593),(571,172883715516359266454637735780497504747524),(575,16846201029),(577,9224480046622621212819),(578,1031434826929086567),(581,138004079018200),(589,436900847076179985),(593,67405547480326508163293320),(594,14362271847),(595,619035913221158128988615532690),(597,67103352950386161659338793),(600,1787958191875989522),(601,999917328065290387),(603,257520848017082000808675057681),(605,4685909894469454659609),(613,14564384864),(616,119311441272928),(618,14564270176),(619,14563876960),(621,119310501748832),(622,977398780306587745),(630,9076793500193768792262),(631,77378373727311667630702736),(632,8634071634176657293490),(633,1108009768114151602),(634,302093036734698111710867800108),(636,1108009767845380251),(637,77378373745326616365867168),(641,50031336071188),(645,3911142140323983622172),(646,14832853088),(648,14832738400),(649,14832345184),(657,59377185038377),(663,140202699612256),(664,140202699579488),(665,122609976205408),(666,140202699120736),(668,1787984580960362514),(669,1004422578033639521),(670,1144036915529629793),(671,17249058913),(676,141302211256416),(677,122610378874976),(678,122610110439520),(679,141302076940384),(681,9445732885817342435424),(682,9445732885817342558304),(683,9224241334948897964176),(684,9445723876418527690848),(691,15369789542),(694,15772442726),(695,1153027619828342941),(697,855785096552431718),(701,100617059221606),(715,16040419431),(723,141304358510688),(724,131407277252710),(726,9076870068534930620518),(727,9076870068534930358374),(729,9076843043636752203878),(730,34088551882774),(731,9076870065234516426854),(733,31133566489232894025113634),(734,463926292795432998),(735,495452590638030889),(738,3800358072196287201305),(741,3726571101399275610120),(743,128108474212454),(744,128108473950310),(746,128108407095399),(748,128106527785063),(749,531454995149824019),(756,35738288906269),(757,69825834000439),(760,4685927894021470134297),(769,255045873193863281944803196932),(772,968374536541249639),(773,69823350890528),(775,129203757678755),(780,17248551009),(781,140203773485158),(782,140203772993638),(783,139654017663079),(784,131407344418919),(786,118209782194323),(787,1108014716117729458),(807,1062975418490331269),(813,463922444504809545),(814,990912327162675357),(816,12148121769),(818,17114783846),(821,16577650790),(822,16577388646),(839,486445941139406884),(844,572022030707703857),(845,572022030372397118),(846,103915996053532),(847,5354813653491273922465216791248900),(848,38387896309799299060523053),(849,968375087236792473),(850,15369691337),(851,828762947690086502),(852,74355690216362675144237088),(855,1153061708313116862),(856,1031424932129742981),(858,9445602263833748250784),(859,7933005281335363051673),(861,972883633726759057),(862,30224768984008544149979140),(863,213862125879372),(864,216056316706820),(865,218255339962372),(867,217706389553168),(868,122060220735590),(869,224852409729028),(870,224853215133712),(872,3252489),(873,1031434827733975136),(874,3285261),(875,3350797),(877,215507366297616),(878,216061149134924),(879,218256615219225),(880,3252551),(881,17281708413190526589696146536373886992),(882,1254504710997364850692),(884,3350805),(885,53330676473887),(886,3219739),(887,1031443075414065333),(888,8781681621611203313766),(889,14765555891),(891,3252519),(893,3350823),(894,3219755),(895,7181475932),(896,129757741654118),(899,4648867771588662247440),(901,1126000523767685264),(902,2804229396312455528452),(903,3252549),(906,3318111),(908,4021867644610805334060),(910,217710416576588),(911,31435318265738591692202009),(912,55617303037778584379998344),(913,224307486343244),(917,16846094532),(918,125907840114851),(920,120411020476512),(921,3320756242576816054302),(922,26575994909),(923,9076766462650938220691),(924,468429891416006692),(925,4649079464413601824814),(926,58337681405930114869600409),(927,1107991623487529117),(930,10671562899),(931,10335994003),(932,135802438254746),(937,828761848513101852),(942,262470491963639807555462742032),(944,4021845100771057901597),(946,103915995889692),(948,71333560112250490903896128),(949,103366241132707),(951,3800358068347996520473),(954,32644834507255021008297988),(960,311980537269017541606736379920),(961,3557007379),(962,218256615219229),(965,995401632132112541),(966,247727119315181573),(969,1044961021121560698),(970,115461875294316),(972,106115154387046),(977,128657491828933),(982,7969822202790015131801),(984,1062975417483559014),(987,31435797989174198067961892),(995,571992890361061405),(998,4501537032623471943730),(1000,761197407736316041),(1003,16322195845417702990692356),(1004,9408663729242950017171),(1005,14698610784),(1006,69826908110910),(1009,572010482547138585),(1010,2324505951910792298504),(1012,15301681255),(1013,1031445275444134089),(1014,117657945514073),(1016,4058752127206357917737),(1018,3556974611),(1019,8449626719134682554532),(1020,1941626),(1021,3911115109376611991556),(1022,3691421716),(1023,1026915284316102803),(1024,468429893160771625),(1025,486445391383207977),(1026,53330676531229),(1027,53330676531225),(1028,55528894382121),(1029,463904850171043881),(1030,7121267469051036377190),(1032,55528894382125),(1033,29140413947945),(1034,11073396786),(1035,436900846807285789),(1036,106115020243097),(1037,4058752127205888016406),(1038,12148048029),(1039,950326599504117810),(1040,109962437927015),(1041,14765719699),(1042,1108007568621101254),(1043,117661167190105),(1044,35667370430758769427669033),(1045,1108007568621101206),(1046,1004372544080232558),(1047,292758717542408217),(1048,968378385771700377),(1051,8449388001413779628165),(1052,1108004270018969750),(1053,3837170487853496688648),(1054,3911115109377417396240),(1055,14429659229),(1057,7416419880578258722952),(1058,99516138307731),(1059,8707908163813305417929),(1060,56631627382820),(1061,97318120980524),(1062,3557105699),(1064,14765744344),(1065,1031427681110368419),(1066,14429659263),(1067,29319771881897334705340461),(1068,106114751733918),(1069,8560158545546373832840),(1070,869295345141883030),(1071,74356907728502485467472022),(1073,7010591510957722460310),(1074,1126004372595384474),(1075,16846201052),(1076,34088551882790),(1077,30240126828564),(1078,69217792399012145541701768),(1079,75565981140072556815163524),(1080,9076626847213192241302),(1081,1044961022799585444),(1082,7121222428656917520524),(1083,14497120403),(1084,8523653165),(1086,5167751197),(1087,95119098536038),(1090,103366241099939),(1091,1062977070777794662),(1092,9224218811452062122128),(1093,1466500),(1094,109958075703367),(1095,1107991623554752662),(1096,8560118009301034098824),(1097,140200686117008),(1100,828762948495548566),(1101,140200082071702),(1103,14765719767),(1104,1787984580960264210),(1105,1031443074273157289),(1106,17114325136),(1107,9408708773487305965718),(1108,224308560142381),(1109,1126003273217990829),(1111,62870636635070970534658181),(1112,2804197858471418601501),(1114,14094467199),(1115,8449590678241492107427),(1116,12953493673),(1118,753715),(1120,1040492),(1122,131403519107230),(1123,1062975417483550822),(1124,824254399589310608),(1125,1044961022799323269),(1126,125907571605606),(1127,100617462030500),(1128,9445602264932320223377),(1130,1126006022332670106),(1131,3800484182882397790244),(1132,106115154485421),(1133,59380608049188),(1134,9445881521098123100262),(1135,554002134774620196),(1136,328785314464317460),(1138,9076653869361651851427),(1139,106115154485412),(1140,968378385771602073),(1141,3246955742287815188500),(1142,9076626847213795401767),(1143,7932955736791659724953),(1144,4353679326865300561939),(1145,35738288889881),(1146,15302459497),(1147,968375087236694163),(1148,1031427680909017261),(1149,8449478083853298319529),(1150,3579064702804546625565),(1151,7010591510958326489190),(1153,35737148137504),(1154,8449478081654275063981),(1155,106114751766686),(1156,990911776400056467),(1157,262470491963585756112791707652),(1158,391847256133091353),(1159,454893802491289620),(1160,16624427273292065200537604),(1161,3691421732),(1162,3800475185030400983044),(1163,869294244891959449),(1164,14497120435),(1165,972885284001063076),(1166,2211045120613693075150105198436373),(1167,117658147291287),(1168,31435650374687562276347921),(1169,14765711561),(1170,135804451750084),(1171,30240126844950),(1172,619040748813702077668639654042),(1173,1941596),(1174,12148121764),(1175,9224403476630446874726),(1176,1031430430157873321),(1177,8188076061),(1178,125906229436562),(1179,7121289988699245977733),(1180,106115221594290),(1181,3247018800378709966856),(1182,7121267469050499432550),(1183,7969862735735947444320),(1184,55528894308381),(1186,454892702174257177),(1187,6174449684),(1188,1040476),(1189,1044961021390069924),(1190,50581092016169),(1191,6174449700),(1192,15301713965),(1193,269902968419188923580549472274),(1194,436897547534540832),(1195,110514073182301),(1196,1031423831812808851),(1197,633902377326325287181832536233),(1198,30240126902313),(1199,106115691372688),(1200,9224389965831564861542),(1201,74355948493304303560368272),(1202,1810559),(1203,11073413173),(1204,55529028624425),(1205,77378373745322217379700889),(1206,1031444725688246368),(1208,14362787959),(1209,680083678659026964),(1210,1144036911503073377),(1211,125356406538277),(1212,7932928714642730197138),(1213,8043699254927570608275),(1214,1058450378654671021),(1216,1810554),(1217,7748555852247528218794),(1218,7969862734087149789334),(1219,4095668131704727093292),(1220,14647264293610085326885),(1221,1126004373065146531),(1222,923341288442667148),(1223,8523710556),(1224,486445941139071012),(1225,8449410519962276364451),(1226,2056300),(1227,15302197353),(1228,1148518521904537744),(1229,9445602264932790018144),(1230,120957890199709),(1231,257522660704686531363129729047),(1232,15906521293),(1233,262470491963639815252983660560),(1234,218256615301124),(1235,9224480051571094864050),(1236,8191327264458147430550),(1237,109961364119641),(1238,1144024266716463193),(1239,999920078253867162),(1240,106114550341728),(1242,869295345007591577),(1243,4058747614810167648281),(1244,58337681405925716353327257),(1245,16846127320),(1247,117659959255191),(1248,436884899929210900),(1249,1148547113166618726),(1250,7248552027),(1252,292172589650920822259486687236),(1253,29140078239749),(1254,35738289020969),(1255,846777897163530403),(1258,14765711513),(1259,77078097771412606093410400),(1261,887299843281428578),(1262,131407545745511),(1263,55617340025812630112641032),(1264,3911115112128210075664),(1265,1783495275789672464),(1266,29140078370836),(1267,4989943235028163053393220659781640),(1268,3837377684774920232965),(1269,797194311400996900),(1270,7084396500551491420312),(1271,106115490046133),(1272,3837251552646923583513),(1273,468400752277372933),(1274,38084742278974784806428697),(1275,1765480877145907216),(1276,53330676416537),(1277,40877614983828106290012294208568352850),(1278,3246811620502199762961),(1280,9224241334948898095248),(1281,70126146975197199670255779),(1282,3837377657284981891077),(1283,1062975419295498403),(1284,1783461189653897241),(1285,31433584114150981452881941),(1286,1837521980321538093),(1287,70126146975193350909665413),(1288,35736879570961),(1289,3246847647099859902472),(1290,69823350825001),(1291,436884901003075609),(1292,2109588495269298967992738181750792),(1293,257522056869060610790890029060),(1294,292185285143085369019565654038),(1295,29015916919841163728584713),(1296,499956736397221924),(1297,55528894341161),(1298,1031434826929176729),(1299,572024230268117079),(1300,783714856452989024),(1301,391847256132993049),(1302,12282388612),(1303,869287647083937937),(1304,968384433085423718),(1305,3911101602428839280644),(1306,7248191524),(1307,128656551944347),(1308,3246811622151735681029),(1309,4353927053985891147849),(1310,35667370430758769427521571),(1312,101167217877161),(1314,125906430894249),(1315,1126004373065015443),(1317,3173164278886158188548),(1318,468429893160960045),(1319,114912388489360),(1320,1031443074273157284),(1321,115462211403929),(1322,14765719731),(1323,9076829517442761146470),(1324,125905692565650),(1325,1058473471150235812),(1326,12953493657),(1327,68916520093722880313466909),(1330,572022031244836955),(1332,9445602263833815392416),(1334,120960776331460),(1336,103366241173541),(1337,855784545454309478),(1338,811100),(1339,486445941139406916),(1340,900812293914304644),(1341,436900846807261209),(1343,38387305887873854989656080),(1344,125908847100105),(1346,56631627194404),(1347,55528894267421),(1348,486445941139087396),(1349,1126006022332670122),(1350,4990002658265853808806547877462162),(1351,9224480048271284650147),(1352,218256615178265),(1353,29139474292761),(1354,53330676359185),(1355,32040113293503725050454064),(1356,7121298999747529801761),(1357,584364524439556024235174633618),(1359,217711490449505),(1360,745501),(1361,794715),(1362,16577659076),(1363,7969862735736215904406),(1364,815246651652546713),(1366,1842025578270933025),(1367,14497235066),(1368,1787958192144269316),(1369,876589),(1370,106114550341789),(1371,8154348190872022229128),(1372,468429891147571236),(1373,619044375591205963050733863015),(1374,468429891147571241),(1375,4353900032388126613551),(1376,15369412781),(1377,436900846807556125),(1379,65288746528717261757423752),(1380,3579064711051554848799),(1381,53329871011869),(1383,6778429485),(1384,50581091885081),(1385,53329870954521),(1386,1787970838340345860),(1387,118210789040281),(1388,16846127300),(1389,55529028624429),(1390,55530236583981),(1391,876645),(1392,454892702174224403),(1393,55012803315556163010199704),(1394,7969898766733868826757),(1395,1126004373065212074),(1396,869298094323474579),(1397,8523620381),(1399,436897547735506969),(1400,490947888277594137),(1401,7969822190145161535621),(1402,120959769542809),(1403,14765555859),(1404,99517816127620),(1406,257520544789322773185970798616),(1409,99517145063570),(1410,1058471819668267181),(1411,468396903785332753),(1412,1044961018974019717),(1413,75566940555442764048277682),(1414,9408668240540568248489),(1415,101167217803411),(1416,1026939476390772868),(1417,1031432078418583654),(1418,116010826244265),(1421,32040260867454665727688722),(1422,31435650374687562141933576),(1423,217711490408545),(1424,9076870068531105128550),(1426,9076626847213796319398),(1427,1107986675685253289),(1428,57430765657770610398552216),(1429,1107991623554752678),(1430,1031433178601300070),(1431,1112518865903722660),(1432,807172572984498698002851495974),(1434,35737819275309),(1435,125908578615497),(1436,1058449278471872666),(1437,900812295256481924),(1438,815249400431583365),(1439,7010587004609315913830),(1440,125906430894253),(1441,125909316739225),(1443,1067482317055213722),(1445,463901001746030614),(1446,8449626711987856973988),(1447,4685927911613991731216),(1448,7248552013),(1449,6778789965),(1451,986392784616702109),(1453,1058452027922071727),(1456,3579064689608527888401),(1457,572024230804963375),(1458,3837386664484639416328),(1459,1031427680909017251),(1460,55528894341140),(1462,1941631),(1463,12617973941),(1464,30829600855720030204215300),(1466,69825498636350),(1468,100617461989529),(1469,12214247460),(1470,972878136974057625),(1472,14161297540),(1473,125908242833573),(1478,7248388125),(1480,1842001386934575125),(1481,218258830065735),(1482,9408695264886037651588),(1484,125908847091913),(1486,1026932878649893001),(1487,106114550341785),(1488,31435871735624143573909512),(1489,125908578615429),(1490,7099155351487940967603626408411166),(1491,1062975421308838021),(1493,77076917035659105936842904),(1494,4353827965996116385811),(1498,977380085454258228),(1501,13422633001),(1503,17114816716),(1504,1126035161941164215),(1506,128658230165701),(1508,35667370430758769427734575),(1509,120959769190533),(1512,7969961814929763090585),(1514,35666780062882019517390879),(1516,824247802519543940),(1518,95118293090436),(1520,1026939476390772901),(1521,1031427680909017234),(1525,846776247694762117),(1527,12349513885),(1531,328789163828871193),(1533,14499672300780288917508),(1535,12148121733),(1537,3556933651),(1540,8412688190591131132041),(1541,121507645989011),(1542,1053968221651796179),(1544,108312969625746),(1545,125908847100037),(1546,8449590678790778159267),(1547,1031443075413909668),(1548,31435797948640151952490501),(1549,4353850486194484994118),(1553,16577691864),(1554,1026941675816681613),(1556,1108009767845642418),(1557,1108014716319056050),(1558,224307687669805),(1560,103907338846236),(1562,58035376137028565107843224),(1564,6174646317),(1565,131403183644839),(1566,9408695262688423780515),(1573,12214247444),(1581,217710416633932),(1584,30240126771225),(1585,15705202892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd42fb81370b25 0x88c12f41378f0a 0x121c0058c0d03ca 0x28b45df864d08fa) (w 0x159c09b83f307ee 0x1f9c39a8669059e 0x1dcc3e387851542 0x1ed409f87970516)) (q (w 0x3143c38bbb042a 0x36c26b808d017a 0xe241608780811b 0x13241e083bf028e) (w 0x6ec46687c911c2 0xfc11581210606 0x1d7c053816b13ca 0x8b430140bd811a))) (q (q (w 0xbf41e08303039a 0x27940908575017a 0x1d7c0b580a70456 0x1bb408540bd811a) (w 0x49410781470dea 0x4400b85a101d2 0x2afc4798aa1130e 0x1a2c13789470d7a)) (q (w 0x21c0b582ff0782 0xc0c0d287f518c2 0x29c17e86330c5e 0x1f2426a8c16802f) (w 0xc0c0dd80170b82 0x1f7c05e8787014e 0x5e046875f010e 0x9bc07480110d79)))) (q (q (q (w 0x2cfc34580b115e2 0x1ed40d282db0c5e 0x1fd418182fd0702 0x5c47983c118c2) (w 0x29c0b580bd0f0e 0x24ba008c08d0ebe 0x11f448987b508fe 0x1ec4443800b0376)) (q (w 0x270a00bc5d1118e 0x23340d3860d080e 0x222c0dd843704fa 0x19dc33a82fb0a16) (w 0x1a2c3f3862f0ce2 0x5c2fb88c10d22 0x1dcc2e885671612 0x26640c9899c810f))) (q (q (w 0x2a6a05ec8c10fce 0xdd44ce89090306 0x17f438e84df018b 0x21fc3da80bd0bee) (w 0x2b7c5678797007e 0x1fd404387df1142 0x1dcc289808d0ebe 0x1f9450440878022)) (q (w 0x27344f286df01ca 0x3a609681c70782 0x42e3c3808d0ebe 0xbbc03982251649) (w 0x1ed40c181930cda 0x42c3cb803f133a 0xd5400887730a26 0xee404682f9010e))))) (q (q (q (q (w 0x42e5c0848c810f 0xb0c24984cb0fa5 0x2af41f0801d0e1a 0x1e1a090c2ff0fea) (w 0x18dc16f8121018a 0x19dc34684e309c2 0x17dc2fe871d09be 0x228456f8007017a)) (q (w 0x1e5c01f87b50fea 0x1f7c3f48acf0aba 0x144c046875f05fe 0x2f604380110ee6) (w 0x1c1ba865d0189 0x7cc1fb841e818b 0x4964468c1a8243 0x189425a84d50fa6))) (q (q (w 0x4de289800b0216 0x78410b8c15140d 0x142c26f8121026e 0x111406287970bf6) (w 0xb6c16e88bd0f6a 0x17dc3b9851305fe 0x127420d8b30818b 0x1384232829b052e)) (q (w 0x282406e80e509c6 0xef4346817301ce 0x9bc18086770782 0x1c5c3888729185a) (w 0x15d45c886bd0d86 0x31417e80a905f6 0x2f43c382ff0fea 0x2343af8011010e)))) (q (q (q (w 0x1f241fe87d281cb 0x42c2d184d50996 0x144c0d085650346 0x1af430080e481cf) (w 0xbec054812101ce 0xbfc3fa80c505fa 0x1dcc289808d0ebe 0x2f42ba80870022)) (q (w 0x211a062c5f70f0e 0x16e42e087c909aa 0x1dcc28985f7018a 0x31605e80870022) (w 0x42c32381e105ad 0x2c243e484d50fd6 0x39628985b90b82 0x275a073c5d304e9))) (q (q (w 0x4de26584790cce 0x132420983fd0fa6 0x110407387c90812 0x1a440dd850b0876) (w 0x19dc33a87e705f6 0x39434588c10c5e 0x2343af8787018a 0x21c00887730a26)) (q (w 0x2e843e940c5817a 0x124426583e101cb 0x252c21a847b10a2 0x3a2073c51314b6) (w 0xdd432e40e98456 0xbec00582db1212 0x39c0dd81e503f2 0xdc2ec80e90f2e)))))) (q (q (q (q (q (w 0x2343af840d0992 0x2f400887730a26 0x21c06285c30456 0x1f2426a8a80810f) (w 0x1dcc28980bd010e 0x2eac3f340118022 0xd5440386df13c6 0xee417c8af50ebe)) (q (w 0x1dca043c7970456 0x12e454a808711fa 0x1ed40088b990fa6 0x56a043c3ed007e) (w 0x44139875f09b2 0x302c52c408d87da 0x10d42b486050b26 0x2343b9850f0a2e))) (q (q (w 0x21e3cb83ed010e 0xbec00e89a518b5 0x77451a84430bf2 0x4417c87df12ee) (w 0xa542e18212811b 0x3c1388237045e 0x27343728167002a 0x32450b8a951206)) (q (w 0x854115812d0022 0xbec17082df0606 0x23404380bd838e 0xfd400540878456) (w 0x10ac0478085086a 0xdd438585dd0cba 0x219c4ce8719000e 0x140428285f70ee6)))) (q (q (q (w 0x22f4345893309fe 0x15d417d82db0c5e 0x8543da822b011a 0x21600880bd0f2e) (w 0x1c1ba824f10dd 0x13fc3b98867133a 0x2341dc868d1266 0x4405e87970456)) (q (w 0x2e52047c0850376 0x3160038375049e 0x14640628ac30ee5 0x1f9c33483ad0d5a) (w 0x6ec04786710ce6 0x2f43da8797010a 0x21c3e484c3042a 0x4430c822b011a))) (q (q (w 0x52c40b40858772 0xf044028127010f 0x1d7c51287c90986 0x1e1c008827302e2) (w 0x23a43e9408d810a 0x52c3da875f093a 0x1ccc42b89f5028e 0xe0414880450f2e)) (q (w 0x441e083bf12aa 0x19dc31680850f0e 0x23e17f86730fce 0x2f61378b510e65) (w 0x31641b840517b9 0x123c287888b1615 0x11e44ea86671746 0xff446e40c9899e))))) (q (q (q (q (w 0x1f4c24e8bad0a32 0xef404a83810192 0x1e5c0e080bd0dca 0x5dc0b3875f018a) (w 0xee40088619011e 0x2343b980850f0e 0x19dc31686710376 0xbf400c86730fce)) (q (w 0x1d7a046c2ff0c5e 0x4451288cd00d2 0x19d433980850f0e 0x1f24261808c80d3) (w 0x1a60dd801100d2 0x261c35e89151479 0xc1407587f50152 0x1a342828501010a))) (q (q (w 0x23617f868b0022 0x1b440e983e90d3d 0xff454f87190e1e 0x1d7c4ea87d303d2) (w 0x17dc3d885c1011a 0x13fc28085050d16 0x4417f84c30d1a 0x6ec2ba80850f0e)) (q (w 0x1f242e98792811b 0x6ec0428787011a 0x23617d806980d2 0x13fc34585f70645) (w 0x1e1c2e983ed0d1a 0x23e046862f010a 0xa444c387d70b41 0x5dc01789f9060a)))) (q (q (q (w 0xb743198575100e 0x170428082e105be 0x1a2c2fb8121002e 0x234317868d09fe) (w 0x1e1c17f80110986 0xbe04787c9010a 0x275400d800f01c9 0x1704017875f0dca)) (q (w 0x1a2c2fb8121002e 0x1a3427f85070606 0xb8404787c90986 0x1a4046862f05be) (w 0x5e04287870022 0x17e43db8989153d 0x1a342e385050d16 0x7600e83e6805f))) (q (q (w 0x1d7a034c9891571 0x1a42bc80ed1522 0x1c3c28287b5003a 0x1a343458797007e) (w 0x2143c38acf163e 0x5c3ef802f0f92 0x1d84348401d8022 0xeb402287730a0e)) (q (w 0xbec3f387b50376 0x18bc3398797007e 0x5c3ef801d159e 0x4600880850f0e) (w 0x208c4ea834101b1 0x1b4045810701fe 0x13ba00bc493149e 0xd0c12480f3008e))))))) (q (q (q (q (q (q (w 0xbcc17887d0803b 0x61406380fc807f 0x11601f834310b2 0x924079832701f9) (w 0xfe1a1803f008a 0x116453853f09ad 0x1934359847b0a75 0x277426b853f132a)) (q (w 0x3dc124821b0656 0x17dc2c38045018e 0xf1447783cd0f32 0x2a034c03f0686) (w 0x13ac29d40858242 0x14fc31086b28117 0x164c04586410ad2 0xcac26b8085156e))) (q (q (w 0x3dc124886d0436 0x3d43cc80c3018e 0xd0c1e288ef079a 0xd0c0228069007e) (w 0x1d140054045807e 0x86c023806980e6 0x92c5018253141e 0x1161e68343008a)) (q (w 0x3f4517804100d1 0xd0c431885d01ea 0x21e43c74069878a 0x94a042c7c50f96) (w 0x11403480f70baa 0x13641a183cd0f32 0xf541d1853e808b 0x11602280f50686)))) (q (q (q (w 0xf24063823d01f9 0x3d41a1804510b2 0xd74005404589ae 0xcb406180c700e6) (w 0x11c4af89630c76 0xd0c1e482490082 0x2324080403f807e 0x86c5cf83430d76)) (q (w 0x287201fc045007e 0xff42e080458ca6 0x2b1c42c4069897a 0x3ca045c34307ba) (w 0x2344039408d8596 0x10fa047c0c70652 0xd0c00e88590786 0x7601f808d0d6a))) (q (q (w 0x7410d803f011d 0x11c11e84ee811f 0x74046803f0686 0xd0c046808f01fa) (w 0x11c4af832c803b 0xfe00e83430472 0xd0c42e8b9f01f9 0x23e2ea8798811b)) (q (w 0x23a05ec0c30119 0x23a062c01d03c2 0x2f4062800b03e6 0x135c083408f803a) (w 0x21e43c840c58336 0x112423740c98f9e 0x2f2c06286bb0846 0x396205802709b2))))) (q (q (q (q (w 0x129a01ac3430069 0x2174158861f0866 0x65c5cf833512be 0xd0c4218799006a) (w 0xd41d18c3c806b 0x90c6088a2d0362 0xd0c421801d0476 0x2494472800a806b)) (q (w 0x11a44af808b0a9e 0x108c1a188430336 0x1e6435b840b09b2 0x112449288e48117) (w 0x1aec4af846f0016 0x210c01a84230116 0x1adc20580e509b2 0x1e6400e8343011e))) (q (q (w 0x2c42c8890806b 0xd0c26c8043158e 0x102c05e885b173e 0x2a021c7990c12) (w 0xe8421f408b817a 0xd0c0d7889110b2 0x1a4042408f803a 0x21406487d4810b)) (q (w 0x188456c86b2810b 0x10bc21884490a76 0xca4195808508d6 0x1cc12888af0402) (w 0x31405880c710b2 0x7cc01181eb011a 0x2f40218c110116 0x743cc83430c12)))) (q (q (q (w 0xd4047885b173e 0x30445528b2a8047 0xfc07b80c30472 0xd600e80230686) (w 0x20c31e80f717c1 0x7401a81e1048a 0x76011804b007e 0xc2a011c2db05f9)) (q (w 0x2bac3ea403583be 0x5fc3b683431136 0x4040238186807f 0x226401f84d70206) (w 0x443dd403f8686 0x30c01f4043803a 0x1e84173830b1606 0x124a01fc3430086))) (q (q (w 0x226c4ba404389ae 0x120404e84b302ae 0xd0c5e884d10196 0x10426781028107) (w 0x20a042c0cb0686 0x2f4410f84d30812 0x2c17988f70e6e 0x19bc0658871010a)) (q (w 0x217a01fc03f0686 0x16da041c33d05ce 0x13e427e4085880e 0x2362b685f48117) (w 0x1d22047c4cb113d 0x132c41c40bd9652 0xf5c29f89b08193 0x26c41ee40e587aa)))))) (q (q (q (q (q (w 0x135c49f40e78b4e 0x3ae2b6862681d3 0x35448f80711251 0x3560dd845e80e3) (w 0x167c2d18299041d 0x3ce2658a6c81db 0x2a3a073c85901cd 0xa941cf40f585e2)) (q (w 0x2a2c17783d3156a 0x49e22783d68243 0x2722096c5cd13e1 0x170c414413f93ee) (w 0x90406041578cae 0xb9447840c190b2 0x3c00c823282b7 0x19d433b871c801f))) (q (q (w 0x5ce33380c88033 0x15620bfc5190cb5 0x2c42da4017802e 0x17bc2db418581fa) (w 0x6c00980f0830f 0x14e40d6401387ce 0x1b6c36386fd0d82 0xb744938869028e)) (q (w 0x65e26a896c81e3 0x26242bb87cd0e39 0x17e42fe82fb1292 0x4fa0d1c6731182) (w 0x84418f413f8d82 0x66c08341a59456 0xbd413341a789b6 0x1bcc13241ad8d06)))) (q (q (q (w 0x15c087802500e6 0x144c0ca81350276 0x11e426e40258d06 0x3d633780f480af) (w 0x15e24880570925 0xe63cd80390f41 0x4841cb82ef0715 0x1ec3ab4121867e)) (q (w 0x88c0c3899280f7 0xfdc00584070bb2 0x163c2c98bc507da 0x11e423e847b126a) (w 0x61e17386470c7a 0x40e0808b3b0205 0xbea0d7c1831451 0x1a2c558862f03a6))) (q (q (w 0xa6c5e441b1884a 0x15742e38a4c83bb 0x127c0a482c283bf 0x1f5c37c847500d6) (w 0xff42cf829901da 0x44439d40ed8ca6 0x15d42ff8879138a 0x5e436d411184d6)) (q (w 0x13842a2414982ce 0x77c1f1811083c3 0x7a628e8a648223 0x7ae27484e50a81) (w 0x6ae0d582e3041d 0x7ce27384e30a81 0x7ae0f586750db9 0x18dc0f98ab30db9))))) (q (q (q (q (w 0x172c2d083e50356 0x167c20781eb0822 0x15740ef83e30222 0x6ae26186530b8e) (w 0x1b1a0f0c1e10a8d 0x1c8c0f0816702f2 0x6ac37b86fb1566 0x4442cf840f07c6)) (q (w 0x171c26181df0aba 0x70c10741798ca6 0x7842ff88db10ae 0x172c0bc86f50292) (w 0x167c2d0840f0822 0x171c32984c30222 0x4460ef83e30aba 0xadc2ae81dd0779))) (q (q (w 0x44632985c70222 0x1e220a4c5c713d1 0x2b743d4417990f2 0x19e0bc887900ce) (w 0x19a0bcc4cb1049 0x4442068409026e 0x3b2033c9030fa6 0x17fc46d81c30b76)) (q (w 0x5242de83c1057e 0x240c2e384bd0aba 0x89c1f4406780ce 0x1c8c0d086ca81db) (w 0xabc15585ae8223 0x6865c986c68293 0x1aac0ac859706d1 0x1c8a0d5c8a50d5a)))) (q (q (q (w 0x1e5a0efc0550dae 0x14d407341e186da 0x2d8c24d86da81cf 0xf8427f8a7683d7) (w 0x30e20f9c48f091a 0x2cd442b820f8a0a 0x2e3439142119546 0x5f43668aa1185a)) (q (w 0x5f61de82bf1566 0xf72109c52117a9 0x23a10ac19b0b4e 0x894039421789fe) (w 0x19dc5068a96843f 0x1e5a116cab31152 0x190c500422f83ca 0x21d460886f30922))) (q (q (w 0xe6412c81130256 0x1c3c58191156a 0x7ec2e783f0846f 0x7de0fb87968473) (w 0x62211dc95f07ad 0x12aa0c4c5a7033a 0x2d9a0cec673105a 0x56c001423d85d6)) (q (w 0x3c2b286e48007 0x2d2c17e809502ae 0x25616e820b0b86 0x3c50c82911221) (w 0x292a06ec0df01ba 0x1f8206fc76f13e6 0x140427081370d2e 0x11142b1862b0e32)))))))) (q (q (q (q (q (q (q (w 0x267c15e81a0826f 0x1f3c06f8291026e 0x2dc1fd868d0d16 0x169431585650172) (w 0x55c2df87f11036 0x82c2e186570bb6 0x1ac16241378ebe 0x1b2c38880968343)) (q (w 0x204475841b001e 0x23aa040c03700fa 0x20406e81a10776 0x2dc10585c3133e) (w 0x3c50940818522 0x1c5c36086cd005a 0x2dc04083ff0e26 0x170c10580df0522))) (q (q (w 0x65c5828434805b 0x1a5c4d6408187da 0x11e44d481730a32 0x20204bc4b5104e) (w 0x1e5c04b83ed169a 0x1b043c681c90f4e 0xffc11987130376 0xfec01684c901c6)) (q (w 0x2c42ad862b0aca 0x206c0ab85a50fe2 0x82c2e186570bb6 0x2063af81370aea) (w 0x18ac09b85750059 0x176c0ab85650fe2 0x26dc04084c70b4a 0x170c40d875f0cae)))) (q (q (q (w 0x111441e402d8416 0x1a2c551868d152a 0x82c40d81470706 0x2060ab85630c56) (w 0x27aa04bc5c30fe2 0xde448b873d0376 0x24cc04a87710f4a 0xb406d80970f7a)) (q (w 0x55c315820b0b7e 0x2562e187f10702 0x2ba4429864f0015 0xfb44ab4097868e) (w 0x27543d080310f3e 0x1efc27f85f7012e 0x18ac016868d0d16 0x1d9a018c09502ae))) (q (q (w 0x24cc3df836f0d3a 0xc60ab862b0062 0xbec0ad84b1153d 0x82c32b80310ffa) (w 0x55c2b1862b0c66 0x2565d285448063 0x170c3f880810061 0x2062e187f08063)) (q (w 0x25e1a389351235 0x2a7a06ec8b70f2d 0x12e41ff86e10ac6 0x16940ab862b0986) (w 0xc432b85c30416 0x73c007844a8063 0x37e1fe85a4801f 0x156c3cb81bb0fed))))) (q (q (q (q (w 0x38e0ab895d1226 0x2e9c0f28b81091d 0x38a09bc3b70b26 0xc43e483ed032e) (w 0x82c06f85bf0fbe 0xa071c5c30cae 0xb7417d87fd039a 0x82c32b81570aca)) (q (w 0xe071802d01b6 0x8d450f84451161 0xaec481868b0d1a 0x2b043cb40e38b86) (w 0x1f7a071c0e302e7 0x2e0c59b41c98b7e 0x1e9c26d834714a2 0x170c10580df0f92))) (q (q (w 0x72401680310cae 0x5ca06fc7d30006 0x1efc0408387037a 0x37c3e980030f4e) (w 0xc3d340df8392 0x414058881a8007 0xf7415982350056 0x82c2e180810702)) (q (w 0xc40cd80df09a2 0x4160168003068e 0xe0c0ab862b01c5 0x36c1058081070a) (w 0x1f04001802d0062 0x16fc3f04003820a 0x134432b819d0006 0xe016803101be)))) (q (q (q (w 0xb4040c4d10955 0xc406f80030a62 0xc404080de8007 0x23c06f402d805a) (w 0xc018802d0a92 0x1dc03e82348007 0x1b42ab402d82f6 0x1e5a018c9bf01b2)) (q (w 0x2474348407d8506 0x141c54386ff128e 0x3c4874081959e 0x1ba4056400f8416) (w 0xa6414d8868815b 0x38e12c879681bf 0x1e5c425823707a9 0x1e9a082c36f0772))) (q (q (w 0x5ee3df81578022 0x26e20cec01d16fa 0x2b6c3cb41bd86f6 0x2c42da8381037a) (w 0x1ed400887bf154e 0x4c420a419d833a 0x123c2468c09156e 0x15d40ce87a7162a)) (q (w 0x11540aa88588263 0x16d41c081bd07aa 0x743da80b1031a 0x1041b780110f7e) (w 0x40408380110f7e 0x443df818d0d76 0x55445187a682ab 0x135c098c1310fbe)))))) (q (q (q (q (q (w 0x4446787a682ab 0x6f643c87e6833b 0x7c458187df0fb2 0x1e9c5548797033a) (w 0x8443da419d8022 0x1e5c0aa819d0393 0x67600887a71552 0x6f20e6c39d0a7d)) (q (w 0x1cf44b581cd0312 0x24c458187df0182 0x2aa41bc89170f2e 0x3060ce87bf031a) (w 0x8041fe866514ad 0x1b943f3815b175a 0x1f7c0e981c10002 0xbec3e484070fa6))) (q (q (w 0x312c26c84cf1022 0x12d406d811f02aa 0x1e9c16e86570262 0x1efc00e87b50182) (w 0x14fc0744155833a 0x61407b80471126 0xdec4dc896b0702 0x1e9c0aa87971096)) (q (w 0x1ed40c681310182 0x3060ce87bf003a 0x5ea07bc0110f7d 0x30606083490696) (w 0x1f9c098c9511181 0x20743cb805303e2 0x1d7c00887a70cc2 0x1f4a029c7bf0182)))) (q (q (q (w 0x1da40054155811e 0x145c02e4007800e 0x98c21a810f00e6 0xd845ab8363035a) (w 0x291c1e8888b0016 0x176029836f078e 0x6c2030c0611319 0x7040508b91185a)) (q (w 0xb7417d8aa305fa 0x9451b813482b7 0x174030815b0a26 0xf4452380070f2e) (w 0x1e9c060875f078e 0x9dc19f87b5068a 0x176029836f0772 0x9409a8061146d))) (q (q (w 0x1e5c0ad8513032a 0x961b783b90ed2 0x9dc0038c0b08d9 0x552003c3b906de) (w 0x266c030c381054e 0x1c3cb815b0a26 0x94445805d05a6 0x1ed41dc836f04ee)) (q (w 0x14c1a287a7067e 0x1f7a003c0c10ebe 0x11b2012c81110ce 0x145c01287971096) (w 0x1c3428683086a 0x1e9c19f87b505ba 0xdbc1dc8277068a 0xde420a800780a6))))) (q (q (q (q (w 0x4140ad87b4804b 0x1a0409085a70f4e 0x15bc5f7836f073a 0x14c00380c10ebe) (w 0x48431c873e80a7 0x216403083d480bb 0x17409a87b5021e 0x14fc289819506de)) (q (w 0x14c060875f000e 0x1e9a029c0070ade 0x1e9a012c053004a 0x943df801117de) (w 0x15c412f4007800e 0x2c34073895a804b 0x14e2d3833f0746 0x1f9a020c0410189))) (q (q (w 0xed43da80cd0c16 0xdac47d405d8cc2 0xba402e80618f7e 0x3060538c4a80bb) (w 0x17ec1818aa1047d 0x230417082df0c02 0x14c62540e785fa 0x1efc0038773014e)) (q (w 0x39c3f341058022 0x1e9c0538ad3020a 0x29c01180070ee6 0x8e00387730f4e) (w 0xe5c177805301c9 0xa1412c8c4b067e 0x1dcc0538ad304ee 0x443df836d000e)))) (q (q (q (w 0x1e5c42581ed0f4e 0x8e3d380110046 0xba402e816b00c1 0x8e00387730046) (w 0x14e00380c10ee5 0x1f9c02ec6610199 0x105419d87b5070e 0x1a442208ad480c3)) (q (w 0x25440eb857d0e6a 0xdc43cb8a8500ce 0x1efc0b583bf00c2 0x1fa400387731172) (w 0x18601187df0aba 0x1f9c2d3831d00a5 0x2da43cb836d15a6 0x1dcc01187df014e))) (q (q (w 0x1e9c00887bf000e 0x140c4a9405380c2 0x2a1c17085fd0bf2 0x2da402981a31182) (w 0x1f7c03087a7014e 0x194c00387730046 0x123448a881e8047 0x2bac27f850909ae)) (q (w 0x28c0558aa11292 0x1dcc32986730ffa 0x743da82dd000e 0x8c3af80110f7e) (w 0x66c2d3801680a7 0x5e27f850709ae 0x21641238b2f0355 0x169c10a888b008e))))))) (q (q (q (q (q (q (w 0x1d7c1a58041018a 0x1061ce86810046 0x663008ab10031 0x1c641b68a9912a9) (w 0x130c00c87971096 0x6ec34686750082 0xb741a582fb1542 0x28c1ce801d0f6a)) (q (w 0x121400b87c90156 0x1efc02987e70fbe 0x8c3af85f70022 0xb7417e80070ee6) (w 0x8c3af801d0f6a 0x85200bc0110f7e 0x5c2ff80811096 0x8ac02987e7073a))) (q (q (w 0x1efc1a580070ee6 0x5e011875f0022 0x19843cb8a4512a1 0x1d7c00b87a70692) (w 0xd2401a40178046 0xd617480230ebe 0x75c0e186c30e69 0x1c3b98017150a)) (q (w 0x1d7c04989590fbe 0x2cf43af40418046 0x2a023c2e90046 0xd60208047006a) (w 0xd2401a8a410f2d 0x1f9a01ac0230ebe 0x20402980418b4e 0x1c3b9822b0fbe)))) (q (q (q (w 0xd43d380110f7e 0x28c055814c808f 0x1e5c1e580470ffa 0xd2c0038773002e) (w 0x443df801d0f6a 0x8c3af80350f4e 0x5c003877306b6 0x443df801d0f6a)) (q (w 0x8c3af80350f4e 0xc4c06a82fa802f 0x1a2c0d185f70fbe 0x19cc17f80170456) (w 0x23d402581d48047 0x443df834b0fbe 0xb7401140358b72 0x443df801d0f6a))) (q (q (w 0x76c3ba40238fce 0xd456d81c515be 0x2ac3c1822b0fbe 0x2a8416e82fb0ffa) (w 0x443df801d0f6a 0x6ec3d880070ee6 0x1ed416e801705f6 0x8c04d87bf003a)) (q (w 0xd2449c40238022 0xd601187a705d2 0x29043cb8a450261 0x11e01187a70692) (w 0x1234075850d0f45 0x135c58a848f04da 0x1f9c33282e90692 0x5c01187a7008e))))) (q (q (q (q (w 0x297c4a888de808f 0x1e5c0dd87df11ea 0x29041858a45162a 0x1dcc1748349081a) (w 0x12e01187a7000e 0x2df402381c90f2d 0x1e9c1a484d91482 0x8e01a87bf0046)) (q (w 0x23fa01ac04b0f92 0x9cc3df4047875a 0x1742f587e68097 0x443d380170622) (w 0x4c2029c0350ebe 0xd5c3f3879703de 0x23fc0238a41082a 0xba402987b50676))) (q (q (w 0x5c1dc80110f4e 0x11c45c87be808f 0x1ed4003877304f6 0x5c02387bf0f32) (w 0x1a2a003c0350ebe 0xdc096823504de 0xd61cb8aba802f 0x2ba449b89cf0015)) (q (w 0x1e5a023c377068e 0xdf43cb405386ee 0x1861ba879680bb 0x1e5a033c37b0f2d) (w 0x7e43cb408185a2 0x3060fa87968137 0x1e5a066c1e30f2d 0xa343cb40d586e2)))) (q (q (q (w 0x39e142879681cb 0x1e5a075c6070f2d 0xa243cb406380c6 0x4861438796820b) (w 0x1e5a098c26b04d1 0x9743cb414d859a 0x17e02f879682ab 0x18320c2c6050f2d)) (q (w 0x9843cb418984d6 0x68e1648796833b 0x1e5a0d5c27f0f2d 0x9e43cb41ad84ae) (w 0x70612d8796837b 0x1e5a02cc0590f2d 0x22ac3cb405b80b6 0x72649687968387))) (q (q (w 0x1e5a0e6c97d0f2d 0x260c3cb41d5936a 0x76e483879683af 0x1e5a0f1c97b0f2d) (w 0x21943cb41e5920a 0x7be396879683db 0x1e5a0fac98b0f2d 0x252c3cb41f991f2)) (q (w 0x8565a087968423 0x1e5a11bc26b1875 0x2ce43cb423f97d6 0x90e52d87968483) (w 0x1e5a122cc350f2d 0x943cb42478ed6 0x9261db8796804b 0x1e5a125c26b0ffd)))))) (q (q (q (q (q (w 0x2c4c3cb424f94d2 0x26135800884a3 0x1e5a129c4fb0f2d 0x2ffc3cb425786b2) (w 0x96e46c879684b3 0xb5212ecae30f2d 0x2e9c3cb425f84d6 0x1c6135807084c3)) (q (w 0x1e5a09bc1370f2d 0x92c5874047808e 0x99e0668c1084cb 0x2a134c0c11701) (w 0xc32135c2ed0182 0x2e02134c24704d2 0x190c06a825904ae 0x3040668b8084db))) (q (q (w 0x9be0608ae4819b 0x9c637982690921 0x91c00582e9047d 0x9e6003878684eb) (w 0x2a4a116caad0459 0xb743da427b838e 0x2ac400c8a9e84ff 0x11920d8c1b11566)) (q (w 0x8bc06e407f80fe 0x2d604f80b481bb 0xe42141c0cd091d 0xa1634d851d16c6) (w 0xa1e0ea82ef1019 0x50c36e847703d5 0x1c744d282ff098e 0x3c410686168513)))) (q (q (q (w 0x1ac36083910e82 0x7a414d81eb0936 0x50c144869b0a3a 0x2d92035c2ff098e) (w 0x84c36d40f18572 0x7ae0cd81d483d3 0x1ce2106c51f0cb5 0x11ec13642139312)) (q (w 0xee434e89ee84db 0x1fd44e581b08513 0x136443b80968517 0xbac547409787da) (w 0x280404080e6851b 0x281c0aa82f508fe 0xee434e429183c2 0x13fc53a8580852b))) (q (q (w 0x334141848d07c2 0x1dca066c1c90376 0xaec1164195832a 0x27b2116c903166a) (w 0x1763b981f700ba 0x264a14bc87d1161 0x1dca0d6c221035a 0x282c49342218a26)) (q (w 0x6fe0df820310d6 0x402033c0670ee5 0x63c3b941018542 0x80e000877e831f) (w 0xefc479816302f9 0x30c081417d966a 0xa36146800a8207 0xf04550887d0e65))))) (q (q (q (q (w 0x101a0bec17d070a 0xa6659084590cd6 0x35e0a7808f01ad 0x24620a7c221011d) (w 0x2bcc083893d0042 0x143c3b940218682 0xa963398a268543 0xa9e23d82ef1851)) (q (w 0x272141c2670505 0xaae067847909f2 0x992157c18504c1 0x79c4394265868e) (w 0x1d7454b42b18ad6 0x4ee09d8772857b 0x1cc2160cb570ee5 0x9a2161c47b09ae))) (q (q (w 0x9a2162c48d14aa 0x1dc11a42698c96 0x14c43f3407781a6 0x2360ce808c8593) (w 0x2a8456f8b5303bd 0x77e4e08129002a 0x1dca165c3730ee5 0x49c198406180c2)) (q (w 0x49e19c82e70352 0xaf2166c0ab1215 0x12b215ecb531546 0x34633780d10a66) (w 0xaf2167c52f0fcd 0x1dca15ecadf0dd6 0x125420341af835e 0x69201fc03f165a)))) (q (q (q (w 0x2120d2c4c10172 0x1f22168c5670da6 0x1c4cb42d38992 0x9b6174826c85ab) (w 0x93a157c569055d 0x159c11c424f83c2 0x95e17a82568473 0x2320d6c22f0359)) (q (w 0x1324475408d8d06 0xb66314831485af 0x9e2171c64b17c5 0x8bc14842e58b92) (w 0xbae32f8a3a8523 0x40a0cfc655033d 0x15c41144103800a 0xa4e1c682928453))) (q (q (w 0x692155c2f30555 0x173437141a58cc6 0xbf6266882a85e3 0x1f9a17fc6810fcd) (w 0x199c3f343018cd2 0xc5633e87e6860b 0x1f9a18bc67f0fcd 0xeb43f3431d8cca)) (q (w 0xc8e1d187e6863f 0x1f9a193c39d0fcd 0x14dc3f343298c3a 0xcb61d987e68657) (w 0x1f9a199c3a50fcd 0xec43f34335874e 0xd0e1d787e68677 0x1f9a1a2c61b0fcd))))))))) (q (q (q (q (q (q (q (q (w 0x1abc3f343498a6a 0xd3e35587e68697 0x1f9a1abc6ad0fcd 0x1a4c31143598d66) (w 0xd76349853c86b7 0x14fa1b6c6930d71 0x44c3b943718d26 0x45608a87728227)) (q (w 0x1dca095c12b0ee5 0x43c3b9410d821a 0x4be0978772821f 0x1dca08bc1170ee5) (w 0x18c3b943738a2e 0xdbe1b7877280c7 0x1dca0c6c18d0ee5 0x6443b9418b8316))) (q (q (w 0x17e02f87728323 0x1dca02dc05b0ee5 0x64c3b941818302 0x60e0c187728327) (w 0x1dca09ac1350ee5 0x4cc3b941398272 0x47608f811c8267 0x2aea032c11f00c9)) (q (w 0x44c120411f863e 0x47e030811e8483 0x576257815d06b9 0xd6617f831f06b1) (w 0xd9a1bac4bf1275 0x1840aa8257022e 0x95e110849282ab 0x21421b3c31f069d)))) (q (q (q (w 0x12fc20b43778542 0x16c09d437987fa 0xb2417e89a886f7 0xbf623c84cb060a) (w 0xd5a1bec3150869 0x25821bfc3010646 0x134406c43838ace 0x1ca07ec10701fa)) (q (w 0xf7a083c3350666 0xd9a199c195052a 0xc140bc43678602 0x44c09a41798592) (w 0xe26165830c870f 0xb121c5c4510275 0x9e21c6c7650442 0xe460b5838f9206))) (q (q (w 0x132c0ca8c250275 0x2f459343998442 0x47205ec2ef0436 0xd82036c36900da) (w 0x1041ee421b81c6 0x7c072439d8646 0x7e02c84530892 0xd5a02cc2e902ad)) (q (w 0x306410340e58592 0x2dc05c823305e2 0xd3a05bc0370166 0xd8a0abc3230602) (w 0x86a119c061021e 0x8ca10dc2ff0686 0x2c42119c2ff0676 0x3e41bb848f0f46))))) (q (q (q (q (w 0x1408987470482 0x3e611b832e800b 0xbc617482cb0611 0xcee180831f0661) (w 0x8ea1a1c19100e5 0x94c0c0819103b6 0xc8c18081268477 0x15342a5848c824f)) (q (w 0x155c087807284a7 0xe860c883d4873f 0x4ea1d1c05f0015 0xe2a031c37300c6) (w 0xe34110827109aa 0xe96174821a8717 0xd841ab85970639 0x6821d3c2ff0696))) (q (q (w 0x81c11a81a18526 0x136c08081a68527 0x22402741018336 0x226167837e809f) (w 0x5520d3c327069d 0xd240ed415585ea 0xe8a17ac35707b6 0xe8e09a813b0226)) (q (w 0x76a1bdc37b0735 0xcd61ef83d9066a 0x2c379802700f9 0xd7c17b812f0256) (w 0xbfc0fa80e30436 0x1f618f81cc804f 0xdfa097c31f0ae5 0x44c00543ad85fe)))) (q (q (q (w 0xec617f8154875f 0x5ea1b3c2ff06cd 0x2bf21d9c4d7071a 0xb9413c81cb0576) (w 0x36c3ef87bf0766 0x9e013807285cb 0x2641968225066d 0x99c03981391092)) (q (w 0x64c1f084510376 0x27b426a83010306 0xb14122838b04e2 0x88402c817b0eca) (w 0x2663ef82e50f7e 0x2620c1c21b00e5 0x26613c87df03fe 0xda2133c26d0919))) (q (q (w 0xbfc1b3831f01f2 0xe141df40f98602 0x25043cd416382c6 0x956284825485cb) (w 0x172426b81b30199 0x912066c7df02f6 0x6cc196c2e901aa 0x14444ed8490866f)) (q (w 0x193421a81c90ab6 0x7340f681f50236 0xbfc06a825904da 0x1642e483bf0702) (w 0xcb4180816b1206 0x5ec3af816b1206 0x1efc06680990fbe 0x33655082cc8133)))))) (q (q (q (q (q (w 0x2b7c3fd82cd1805 0x2a1c0e281d91542 0x26413c41c584aa 0x7663b2830e8133) (w 0x60e03082330305 0x262122c7650489 0xd0411d4099800e 0x54402780fc8477)) (q (w 0xccc08083d90496 0xa540ca8347061e 0x111c20e8b9c809f 0xd0412b8559018a) (w 0x3f6110819509ae 0xb2417e80d70aa9 0xdd425f812281af 0x132c06b41018172))) (q (q (w 0x48e029812681af 0x3e404480c30239 0x97c17f82ef111e 0xd0419183dd0602) (w 0x2b9a07cc0410336 0x472093c36b05fe 0xd8c1a482cf08fa 0xbfc17483570c9a)) (q (w 0x1e9a0a8c04106d6 0xd1421a424b92d2 0x1844288850d0006 0x1f7a12fc34b0aaa) (w 0xcd2166c2790496 0x14c020819b068e 0xb3604c82cd0ebe 0xc7418a8345069d)))) (q (q (q (w 0xcb6193809885fb 0x26141a482c901b1 0x1043d3825f04ca 0x135c04c819b0622) (w 0xcb43af87df15b6 0xf6a06cc279059a 0x1041a481db03c2 0x188449e425f8336)) (q (w 0x191418a80810346 0x1ed41a0837f073a 0x66c020825f0696 0xf6a12fc099064e) (w 0x1d7a132c19500ce 0x1ed212fc0d904be 0xb3606c80990646 0x1f7a027c04f0f35))) (q (q (w 0xa543d343339446 0xccc027834107b2 0x2640cd80d90082 0x1ed2027c2cd04be) (w 0x97c06c804f01f2 0x3e407e404f8132 0x264020804f0ef2 0x13e3af825f01b2)) (q (w 0x9940e780a710d5 0xf6c029835081b3 0x14c16240fd87ba 0x15342a580d90f4e) (w 0x36c1a481db01fa 0xd5a06cc7b50082 0xc07ec31d05fe 0x3641a586110f6a))))) (q (q (q (q (w 0x1f7c04c8041065a 0x76c4a2826481b3 0x36402083230692 0x1e9c3ef8099009e) (w 0x10402780d90246 0x10406c83ad0132 0x36613c804f0132 0x48e3da890d0fa5)) (q (w 0x2e424e86311001 0x17243da87d30982 0x1f7c28c82c912e2 0x17fc40180fc84bf) (w 0x1f7c020832704be 0xce44fd40fd8132 0x20043d3863105ce 0x130432a899105f6))) (q (q (w 0x72c2e485ff0fa6 0x26419385190592 0x36407e83010fbe 0xc841ee425f809e) (w 0x1e9c4d883390352 0x1044018a890652 0x17fc18081cb0b92 0x97c02083270696)) (q (w 0x364027809901fa 0x13e00382790fbe 0x60a04cc30501c9 0xc7432640d98316) (w 0x1e72072c55b0aba 0xf400540fd838a 0x16c09981130e42 0x1841d882330306)))) (q (q (q (w 0x1e6a01ec5c90366 0xb6c54a8809057a 0x2a840b189a28267 0x201437f8255152a) (w 0xf20b1c50705ca 0x58c2e481b301b2 0x443a7403d8266 0x2b201ec34d007a)) (q (w 0x22f400d87230a0e 0xc0c55c8aa305c2 0x28d42fc85fd1012 0x10d200dc5c9039e) (w 0xd8c03180ad822e 0xbfc61880d900fa 0x77a06cc2ef063e 0x2d4c15c883d028a))) (q (q (w 0x2a8437f83c1152a 0x4ce2838171100a 0x1f7c00d81ff01b2 0x6c3a740d9809e) (w 0x13c3ef803d01b2 0x35413a401b8f7e 0x15436a86e6807b 0x78c00a8437015e)) (q (w 0x42408d89c10252 0x1d4402838103da 0x1d14283817100e6 0x86c01e8093000a) (w 0x9b406a8309048e 0xbfc17c804f04b2 0x18c1fc400585d2 0x1244184823f01f6))))))) (q (q (q (q (q (q (w 0x1d9416284d904d2 0x9ac07d81d8802b 0x136422880150276 0x91c13482c50922) (w 0x7fc00240158eca 0x1600d87bf0fbe 0x1f7c00285c9066d 0x44c0f640058036)) (q (w 0x30400582ff063e 0x4cc3b28247061a 0x1417385c90366 0x1efc02787df0036) (w 0x191c23c8084800b 0x8c447683bc8037 0x216031843480ab 0x9e2057c11706c5))) (q (q (w 0x89c0094005800a 0x16142bf85050abe 0x4e26389c50d1e 0x172401b80b701dd) (w 0x60c03a82bc816f 0x440ff80590f36 0xfac25186c88183 0xdc21a879f08ce)) (q (w 0x3bc08b891f0056 0xc7c03e80b106c6 0x30c40c1811f0676 0x16400880db05fe) (w 0x36c1aa80c10602 0x306263817703fe 0x3bc10080b10d51 0x131c0bb8037025a)))) (q (q (q (w 0x36602c830d0376 0xae44f08ac91079 0xf041df8a111546 0x172400985f90bfa) (w 0x6ec06c84c702ee 0x1d94122830d0602 0x1f7c06d81ff0182 0x143df804f00b2)) (q (w 0x4c139804e8027 0x4b2002c0050f7e 0x9e2009c03713ce 0xd140464005800a) (w 0x2be18f80ae8183 0x3664428af90619 0x12017c687005d 0xbdc1204005800e))) (q (q (w 0xf5c0a988c481df 0xdbc0d3835707b2 0x2aea07dc2ff064e 0x2fec36d410986de) (w 0x21641d0411f8e0e 0x2354177810f073e 0xbfc180833f164e 0x41a087c36f064e)) (q (w 0x4a61eb83df0322 0x41e083818107b1 0x4b629d823706b1 0x9e2099c1810685) (w 0x8ea0a2c7df03fe 0x644013415380ce 0x9e19380670302 0xd8408b819d0869))))) (q (q (q (q (w 0x9c1ea416386c6 0x3a013c067064e 0x3e0e785c911ae 0x141a081cf16f5) (w 0x10d20c5c7df04f2 0x62c3d341a78542 0x2c00f813a8317 0x44c040805b0322)) (q (w 0xbbc46a818302c6 0xc8c03382ff0762 0x1d3c1a881c5003f 0x8ac0a280050316) (w 0x69a0b1c2790fbe 0x2ec00780630182 0x7541ea87b504ee 0x19c0c683b9064e))) (q (q (w 0x1e9c0e78acb0ebe 0x13c3ef827902c6 0x76a007c145000a 0x19c0948081020e) (w 0x2041778182820f 0x2bc03e80848103 0x21603382ff05de 0x9e4115801f06a1)) (q (w 0x4ac1af401f81b6 0x51400f8004815f 0xcc103401f801e 0x594502813d0f6a) (w 0xacc0ed80810462 0x9e457081cf004e 0x514002801f05aa 0x13a00fc00f0fbe)))) (q (q (q (w 0x1e9c007801f15a6 0x3c023875e801f 0x4d200fc005028a 0xf2013c2a109ee) (w 0xbfc19381ed0226 0x11e1b98434807b 0x140a2803d001d 0x20612d87b4807b)) (q (w 0x1604015883b0e19 0x1d421b8091016e 0xf3c1e881bb037a 0x7240498119086a) (w 0x674005811b16de 0x9640fa83a701ca 0xe9417481ed04da 0x14c17f8327024e))) (q (q (w 0x28e404084c70b92 0x116c0b688170a32 0x9e401e84c715de 0x140a2800f003e) (w 0x4fa002c7df009e 0x194416e81bf0f1a 0xf5c0c8839a801f 0x574254401f87be)) (q (w 0x18443ee402b89da 0x13e4a48004807b 0x15ec1d4891f06bd 0x5541d1407581c6) (w 0x30c07440819376 0x1d7c1cc81228123 0xd4413f83d50702 0x2ec0ca806705f2)))))) (q (q (q (q (q (w 0x8ac4a08221028a 0x4d205bc7df04f2 0x734056c063015a 0x5140338221072e) (w 0x9e44a080b7032a 0x103439c40b78fbe 0x1f7c2e481cf016e 0x6541c540b784f2)) (q (w 0x87a072c14500a6 0x1e9a074c307021a 0x2cc1494119816e 0x684502803711c2) (w 0x17240028651028a 0x27f40b087c90fbe 0x2ce16982790772 0x16042fc85610331))) (q (q (w 0xfe40dd84370502 0x140a282590392 0x29404f87df0b92 0x2cc134827107c2) (w 0x51408c805304f2 0x1d7c3da800512ca 0x29612d87a6813f 0x27e05b8145013e)) (q (w 0xf2059c0e50f4d 0x5140f1808d0702 0x97201ec0050ca2 0xf417688490376) (w 0x1e8c2fb83e10016 0x1f6c0f9848f0a22 0x96c1348247058a 0x135408c805304de)))) (q (q (q (w 0x172405b80b3013e 0x9e411581450fbe 0x2ba4141830e807b 0xb92029c053068e) (w 0xf426b80530496 0x14e13c87df028a 0x14c0a281eb0079 0x23626b808080a7)) (q (w 0x19c01e819b0442 0x3f201ec14500a6 0x14e00287df0be2 0x99a03fc07f1471) (w 0x3842f4409f828a 0x2a843ef8005107a 0x9542fc8a1502de 0x1f7c04f80fd1182))) (q (q (w 0x13fc027409f800a 0x9e401e809f0167 0x28cc292865a813f 0x8141f28b1b07c6) (w 0xbac2de83790c26 0x1f7c2e480050aba 0x1fc50d40b7806e 0x27b41f081bb0806)) (q (w 0x1b74389872704e2 0x51412a8adf1542 0xdc05a80b700a6 0x132c3dd84d50f72) (w 0x8ac3ef85c9096a 0xf404f84d70ebe 0x14c0a280d504f2 0xf404f84d70ebe))))) (q (q (q (q (w 0x17c43ef405384f2 0x260402940b5800a 0x27c26b875f016a 0x14e002867304f2) (w 0x5ea04fc03d0f7d 0xebc44440b5807a 0x5141c680b4816f 0x212403a40d580a6)) (q (w 0xe2c0dd83e1035e 0x1d9412289ed04e2 0x8ac0298221028a 0xf402c82790fbe) (w 0x2d406a84cb013e 0xf40c7808c807b 0x1840a280530442 0x1ed201ec14500a6))) (q (q (w 0x14e01e80050002 0x2ed2030c9690fbd 0x13c27f8081002a 0x1840c6814500ce) (w 0x69a00ac0530f6a 0xdec1ea405386e6 0x543af406180ce 0x14c056401584f2)) (q (w 0x1a140eb843480a7 0x1cc0e180e30c86 0x14c0c0819103b6 0x5140338397039a) (w 0x2bc0824015802a 0x76c1cd807301c6 0x14e03381810322 0x44c1a882470015)))) (q (q (q (w 0x4ec09a806100be 0x9dc029406180ce 0x14e1dc80bb00c2 0x36c11581450166) (w 0x17f40354061802a 0x19cc0a2898f0dfe 0x1ae3ef8005007a 0x1c72030c06104f1)) (q (w 0x1f7c2fc802f0426 0x141428080050ce6 0x514052402f807a 0x73c0178a8880eb) (w 0x742017c7df0b92 0xa1441e8a05051e 0x50c25b806b0bfa 0x2b8401786890dfe))) (q (q (w 0x9e42e48075039e 0x1f7c03083110772 0x5401e84c70ca2 0x563df80050ce6) (w 0x285454a80bf169d 0x9e400287df007a 0x141c0274005802a 0x25e2002c005007a)) (q (w 0x28c406581030d4e 0x5600e8341099e 0x9f2017c5750009 0x142b384cb0916) (w 0x13e1938150807b 0x219a030c1011291 0x19346158685008e 0x1f4c23c866b05d2)))))))) (q (q (q (q (q (q (w 0x11e00285670002 0x9f2035c1730009 0x142b382e905fe 0xc345c1864c80eb) (w 0xc74046c2e905fe 0xa542b387b5008e 0x2340024047800a 0xba40898be2811b)) (q (w 0x88414a8195026a 0x232023c047000a 0x159c575831d06d6 0xdc030409f800a) (w 0x23c3e487d300c3 0x14369894909fe 0x13a052c7b5013e 0x27c2b380a5063a))) (q (q (w 0x9e43d38047000a 0x13e02e8004808f 0x9e411583530429 0x36202ec00501b6) (w 0x159c2e888cb03e2 0x17ac3bc409f800a 0x1fe43d840a58ef6 0x1433980a503e2)) (q (w 0x2b650b87be814b 0x17ac3dc80610f75 0x18441787aa80c3 0x1b4c27f82e9007a) (w 0xd4c1788aeb0d1a 0x19cc02e80a50456 0x1402387a701b6 0x1d9404f804e80c3)))) (q (q (q (w 0xb2c04f404f81b6 0x1dec1638778813f 0xd140c4409f813e 0x1ec42c885ad07e6) (w 0xc742b385d103e2 0xd4c3a940a5800a 0x1b4c0478407014a 0x13c06d809f0442)) (q (w 0xd4c178409f800a 0x27e06d809f0456 0xc5c23d84830519 0x232c1088243086a) (w 0x7dc18e85670ba2 0x24ac3d840af800a 0x9cc283877b03e2 0x1d420340b3800a))) (q (q (w 0x29600286d3014a 0x1dec3bc816b02f9 0x1efa052c0b3014a 0x27c02e80a5105e) (w 0x11e02387a700c2 0xb3c286847b0115 0x884040405d862e 0x1860cd84d700ce)) (q (w 0x1e9c0238a5d0ebd 0x1ed42f587be808f 0x5cc3d34081808e 0xa5c165408b800a) (w 0x9e43df8b35011a 0x1ed4002831d0ace 0x1e9c02380810116 0x2c17980e8808f))))) (q (q (q (q (w 0x17c02d895f14e6 0x65409a813b123e 0x22202fc08f00ce 0x16da040c041062e) (w 0x76a044c02506b6 0x5641ae408b8f5a 0x27e2e98004811b 0x12052c3ed0009)) (q (w 0x15a400240b383e2 0x2ee2b58004816b 0x1205fc5950009 0x163c00240cb8b26) (w 0x3662c6800481ab 0x12070c3f70009 0xfcc00240e38b16 0x3a6075800481cb))) (q (q (w 0x12075c1e70009 0x162400240fd83f6 0x40e2c880048203 0x12082c1850009) (w 0x269c00241199196 0x48e01787188237 0x12093c1ef0009 0x1bbc0024129978a)) (q (w 0x4f649a80048257 0x1209fcc130009 0x281c00241438486 0x5465858004828b) (w 0x120aac02f09e9 0x11fc00241598492 0x5861da800482bb 0x120b1c8670009)))) (q (q (q (w 0x2a0400240dd81ba 0x5ae466800482cb 0x120b7c5cf0009 0x1ec400241738ace) (w 0x60e2e8800482fb 0x120c2c6f10009 0x1b4c002418b8d62 0x6662428004831f)) (q (w 0x261a0cec45f0009 0x65c00241a1805e 0x69e1898004832f 0x3b20c3c1870009) (w 0x1c04002402f805e 0x6be171800481db 0x120d9c2390009 0x79400241bd84a2))) (q (q (w 0x71611780048387 0x1209bc1370009 0x7dc00241c984c2 0x7360fc80048397) (w 0x120e7cb430009 0x6b4002409b8136 0x25e04b8004835b 0x120e8c6a50009)) (q (w 0xa4400241d7847a 0x77e158800483b3 0x1201fc03f0009 0x3d400241e385a2) (w 0x796157800481eb 0x1a62002c3830009 0x8044ef81a90702 0x19b43e48017006e)))))) (q (q (q (q (q (w 0x19cc17383390386 0x1d7c13c8bbb0ca2 0x63e1448aeb031e 0x16b411285ed06b5) (w 0x79e33681730b66 0x1e9c1738819031d 0x18044f0418f808e 0x151c0dd8b610026)) (q (w 0x19dc33a88e70d22 0x70c0b684c70d1a 0xce417383310162 0x7b63af81eb8a0e) (w 0x239c2888af70279 0x20417e8129086a 0x9e414481ed0082 0x2f620f7c66d0646))) (q (q (w 0xcc411181ef0316 0x19b40c783230352 0x11c3d382e70672 0x2b60568278831f) (w 0x179c0c441ef8ebe 0x72c5c080051342 0x5ac0b781df0366 0x194090416f81da)) (q (w 0xd6c154806f0546 0x13e442283250b6e 0x394173866d086a 0x1960e581730196) (w 0x101c03285dd0245 0x13fc284800b011e 0x1a2c4a48aa10bee 0x72c173830b0ce6)))) (q (q (q (w 0x1943fc81c880cb 0x19cc0b9804f0096 0x4f2032c75f02de 0xb2c4b089ed08fa) (w 0x1be0b9822102c6 0x1bc047c3910f7d 0x1940f782790456 0x154c03940658ebe)) (q (w 0x143427984cb01a2 0xd6c21a81e30036 0x49c0d680250096 0xb9c3368173009e) (w 0x3ac3af816f06da 0xd6c0f1401b8446 0x13fc3078263007a 0x6e400d81ef1292))) (q (q (w 0x5cc03280eb0446 0x22d200dc2e70cda 0x2e0400281e701c6 0x1a8c5bc840701d6) (w 0x5bc00d818b067a 0x3a4065401b85ce 0x46a01ec129086a 0xf40828315030e)) (q (w 0x13c057804b00ba 0xb9c33681730396 0x124418a81288097 0x584037404f800a) (w 0x4c4036805080cb 0x1c422b857b0052 0xd2408e4029886a 0xa41a28b4706b2))))) (q (q (q (q (w 0x11f40c38b8101c2 0xbfc03a831f12c2 0x19b402e816f02c2 0xa6032817305ce) (w 0x13c18a85110869 0xa407e8b81000a 0x5cc02580ad00ba 0x6c3af82e70cda)) (q (w 0xc5c23d89608053 0x9401e404b82e6 0x23c16581d6807b 0x5cc075804b007a) (w 0xa43af822305ce 0xbfc00240298036 0x62c5bc80eb1702 0x1e9c0c7801b0052))) (q (q (w 0x2e043ca4005808e 0x5ac2fb81c50136 0x93200dc0a501da 0x6440268073043a) (w 0xa8408a81350302 0x5340b9811900ce 0x6f40c181430252 0x19ac0a483d68053)) (q (w 0x6ac26e837100e6 0xddc0ca81810322 0xa8408a81350272 0x40c09480e10016) (w 0x19c0b98143033a 0x5cc13b80ca807b 0x131458e40478772 0x1f243af8037001e)))) (q (q (q (w 0x39a007c2790f6a 0x4a40ed80730382 0x4ec08a810d00b6 0x3c1108195026a) (w 0x384080800b0126 0xf42dc804707c2 0x6c003835100ce 0x32a007c00505f2)) (q (w 0x31843af401b96da 0x1fe40ec403d8f6a 0x14339803d001e 0x11e0dd8b7a801f) (w 0x204a007c00f000a 0x6740d3804b84fe 0x3c00288c10bee 0x26ba007c005008e))) (q (q (w 0x11ec1b78117004e 0x1f4a013c18d0542 0x19cc34684ff13aa 0x9e2026c00f0002) (w 0x1774088404f9776 0x2abc09485091702 0x28c16189491542 0x6c07087fd0156)) (w 0x135c339817300c2 0x37 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(1,60480052191273),(2,835636),(3,169),(4,810740302977589293),(7,869294793842221158),(8,532533),(9,40877614981350711733550390980802510873),(10,968380035038912614),(11,36876074749801035976720409),(12,4538389963632011264004),(13,3914911144083756529226216810913836),(14,106115154387097),(15,9445602263833815416860),(16,65289115526649130328825958),(17,13490266265),(18,8670771446647633502252),(19,120409476505628),(20,4056959816668665336977784993841180),(21,609133300449902632736692101217),(22,2109529069008961982502910709432344),(23,477431043625361412),(24,619034704295329509359746211986),(26,619044375701886427492991172711),(28,7896026217644439642164),(30,100065759109149),(31,900820542130692198),(32,141300197212256),(33,120959433646176),(34,31435871735624143372337174),(35,12215164981),(37,100059115266089),(38,7121262937409902616631),(39,1638505),(41,66498041341764557854834716),(42,4989928379747691700901810633252900),(43,990901882338869345),(44,1466433),(47,544751954708556661015886266396),(48,869278847164842012),(49,923341288441741340),(51,106115556016156),(52,463918595274227734),(53,1482796),(59,20937592543553152504557237182979645470),(60,119687567288489461315674144),(61,7895891080516546781208),(62,1058449278807031852),(63,6815127337913860801816953469739013),(64,986394433548173408),(65,9076770962402073321622),(66,7121267459153082023964),(67,3579064701703625629725),(68,334875403757442232692784696530530963603500),(69,534848434431306759788542763052),(70,1004422574073962593),(72,7121271975398905897056),(74,866596112242148767599620784158),(75,110513872085145),(76,9445858983856384753760),(79,15638012073),(82,1646789),(89,12148088997),(90,1925347),(91,619026845723982586921358491676),(93,1859747),(94,57430913236229549085499544),(95,129757942939812),(96,1062978713132253228),(98,869295893421031520),(100,1108003719121911904),(101,129757540286628),(102,3911052046337445175317),(105,4649079464410648657936),(106,129757943185572),(107,77379369991102685028270176),(108,129757943185604),(110,119859922100268),(111,61026586763311),(112,1613957),(114,1679557),(115,8707709976289287110700),(116,15906480172),(117,12148056227),(118,15839338598),(119,1058449276390440988),(120,3837386673830488252424),(121,120960709066848),(122,1126018118436970659),(123,1572917),(124,477900169719199284180877156381),(125,9445840957362844712988),(126,12148056197),(129,127558517031076),(130,15906725932),(131,9445602261630898765852),(132,5071211525749927400998878525055004),(133,120960775897220),(134,87421577486364),(135,869295344738877468),(137,10403078172),(138,120406926319644),(140,127558516809861),(143,2555875783254224286026481711316996),(145,490950639540076588),(146,60450644876254749206970455),(147,13758652460),(148,15705260229),(149,118760746221749),(150,40878182965573410635873275762281553965),(151,828762947891216486),(153,106114550341660),(155,1017933377050279980),(157,990895282853085212),(158,12148056210),(159,14765719685),(162,129755526758563),(167,14429192220),(168,9224480042223970853042),(169,9445602261082954891292),(170,36876591398278577418453036),(171,9445858996500970266750),(172,15906586668),(173,436879403981840409),(174,2056389),(177,2056412),(178,14765719753),(180,3246811620502199779345),(181,13490225254),(185,1859686),(188,118210788573280),(189,1573044),(190,129753714819174),(191,1004359347591594057),(193,15637749862),(194,1071974922103079014),(196,130307833036845),(198,106113677860892),(201,88520417607708),(203,14698487904),(204,110512261242983),(205,106113677860960),(207,490951190168395849),(208,499959488263700524),(209,106114751782956),(210,423386197419933721),(212,9076667383459068944550),(214,824256600089059372),(215,116011094679698),(216,3579073703406194540548),(218,619044375591205962499971268711),(219,463924643527991334),(223,3837170494450901999641),(225,869295895300423724),(226,11074297900),(228,129757539770412),(230,103366241173548),(231,15235358873),(232,1761481),(234,869295344135118892),(235,12617949347),(236,129755325423660),(237,106114751643692),(238,4353900032388126728239),(240,12953559084),(242,15771672620),(244,7950996747800424300402180851351568),(245,4989950664784203836307859992453145),(246,4989950664784203836338100320411677),(250,1126004373065064492),(254,783718705347731559),(257,7895963138110584709160),(262,4685936918815998361673),(263,6510190637),(267,14429192285),(268,92919941062758),(272,14831845404),(273,100616522457190),(276,619041354936836862716524388455),(278,436884901674197033),(288,8670816489239835148316),(295,1153027619828269100),(297,122609640677472),(299,118760409923612),(313,53330676260889),(315,1941568),(316,40),(317,238715522013962265),(318,1126024166086426726),(319,12214247475),(323,869295343664939052),(324,106115154485276),(325,436898645435326489),(330,106115557138460),(332,8781695124161802035302),(334,15905595421),(336,14832853020),(338,69826371133527),(339,135255098613943),(341,9076816018191838273683),(352,986392784616701980),(353,14698094688),(356,122609975935072),(357,12685058076),(361,13422501913),(363,328785314934104084),(364,3837386676579804274711),(373,495452590436966473),(378,42540367076643057860340826558803214380),(382,1153050709974827110),(383,2056318),(384,16577388670),(395,16846119038),(396,463904850170945558),(398,16576921702),(401,106115691372670),(403,12953575550),(405,122610245099646),(420,122606217838688),(421,1153052361390276734),(429,131407344418943),(434,38387232132428803246161937),(435,140753461764222),(439,12953559068),(440,17248018529),(441,14832738332),(443,14698610716),(444,31435871731112847029248008),(446,138003340689534),(447,9445858987704877244542),(451,990895282853142556),(452,99517749035036),(455,4362444832),(456,35737148039193),(458,4648863263041232551952),(462,58337460022480482365063264),(463,75564985015901373464707100),(469,55617339782617703767531593),(516,13423403111),(534,360328107062009881),(594,14362271847),(595,619035913221158128988615532690),(601,999917328065290387),(605,4685909894469454659609),(618,14564270176),(619,14563876960),(621,119310501748832),(622,977398780306587745),(632,8634071634176657293490),(645,3911142140323983622172),(648,14832738400),(657,59377185038377),(724,131407277252710),(729,9076843043636752203878),(738,3800358072196287201305),(748,128106527785063),(749,531454995149824019),(822,16577388646),(848,38387896309799299060523053),(858,9445602263833748250784),(863,213862125879372),(864,216056316706820),(865,218255339962372),(867,217706389553168),(872,3252489),(878,216061149134924),(882,1254504710997364850692),(899,4648867771588662247440),(906,3318111),(910,217710416576588),(911,31435318265738591692202009),(917,16846094532),(946,103915995889692),(961,3557007379),(962,218256615219229),(966,247727119315181573),(972,106115154387046),(1006,69826908110910),(1009,572010482547138585),(1014,117657945514073),(1018,3556974611),(1022,3691421716),(1026,53330676531229),(1029,463904850171043881),(1033,29140413947945),(1034,11073396786),(1040,109962437927015),(1041,14765719699),(1043,117661167190105),(1048,968378385771700377),(1054,3911115109377417396240),(1055,14429659229),(1062,3557105699),(1066,14429659263),(1093,1466500),(1095,1107991623554752662),(1120,1040492),(1130,1126006022332670106),(1139,106115154485412),(1153,35737148137504),(1160,16624427273292065200537604),(1161,3691421732),(1167,117658147291287),(1168,31435650374687562276347921),(1169,14765711561),(1177,8188076061),(1187,6174449684),(1188,1040476),(1190,50581092016169),(1191,6174449700),(1198,30240126902313),(1202,1810559),(1203,11073413173),(1209,680083678659026964),(1216,1810554),(1237,109961364119641),(1245,16846127320),(1254,35738289020969),(1258,14765711513),(1273,468400752277372933),(1296,499956736397221924),(1302,12282388612),(1308,3246811622151735681029),(1321,115462211403929),(1326,12953493657),(1336,103366241173541),(1340,900812293914304644),(1341,436900846807261209),(1343,38387305887873854989656080),(1350,4990002658265853808806547877462162),(1354,53330676359185),(1360,745501),(1361,794715),(1362,16577659076),(1369,876589),(1373,619044375591205963050733863015),(1384,50581091885081),(1385,53329870954521),(1387,118210789040281),(1397,8523620381),(1411,468396903785332753),(1429,1107991623554752678),(1434,35737819275309),(1445,463901001746030614),(1453,1058452027922071727),(1456,3579064689608527888401),(1462,1941631),(1464,30829600855720030204215300),(1466,69825498636350),(1468,100617461989529),(1472,14161297540),(1504,1126035161941164215),(1531,328789163828871193),(1544,108312969625746),(1553,16577691864),(1581,217710416633932),(1585,15705202892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6c028c95d04f1 0x1416e804d102a 0x622007c7b5001e 0x5f408185e501ca) (w 0x3da00dc18302e6 0x13c2007c005001e 0x14c0e483731116 0x19c13b83270182)) (q (w 0xee40b98007007a 0x2c00d8298809b 0x6c40c181190126 0x56c0e98aa30e9a) (w 0x5ac026891312ba 0x6e002800f02e6 0x222c026c2ff0c99 0x45419584fc80a7))) (q (q (w 0xa841bb800b09ba 0x14a02dcb81062e 0x259c00d40539702 0x3dc002401b800a) (w 0xa2a00dc01b00bb 0x6c3da40659546 0x16cc10c800a8037 0x101c0c181190052)) (q (w 0x88408380d706a2 0x1040b5831d02e6 0xbe40bd82f9007a 0x6e00d8005001e) (w 0x6e00d80510009 0x1ed2014c95d0e99 0x6e00280470036 0x1d42023c5cd0e3d)))) (q (q (q (w 0x2db4076406d80f6 0x17cc0ed80e680df 0xaac04e8435021a 0x39423c8067019e) (w 0x11c13c40718196 0xd6c0c283fb0f92 0x2c0d68223004a 0x19b406583e100e2)) (q (w 0x724177827d15a6 0xaac005407182e6 0x1d60e2800a80e7 0x1d406781130139) (w 0x1bc4d5847900e2 0x140e482ef15a6 0x222038c1730036 0x5cc00581ad0446))) (q (q (w 0x1d617780750cda 0x11f4326815d091d 0x1c426e840700ea 0x19b40b981c905de) (w 0x15a037c06f0036 0x9dc037407181c2 0x272037c0050022 0x1cc06784b3011a)) (q (w 0x1ba039c2f308f2 0x443df80050fc6 0x17a037c75f000a 0x4a4065405f8442) (w 0x1c740dd85dd054e 0x1e1455083030a12 0x9e402f8ad1014e 0x1efc5b6866d02e6))))) (q (q (q (q (w 0x14008806f0036 0xad40548b7080bf 0x71c4268bf70606 0x13c3e48279002e) (w 0x19cc18880ed0fea 0x1400d805f16da 0x9421a40178ebe 0x2e040938223038a)) (q (w 0x19b4177804d08f6 0x2f02012c1730392 0x318c00d866d02e6 0x3a4082801705fe) (w 0x9600d8017004a 0x12026c1c900a5 0x2a32029c02500ca 0xdfc0ab83490b52))) (q (q (w 0xb6c07984910c86 0x2421a82fb0a22 0x5cc06c80cb0376 0x4a43cc82f90cda) (w 0x204191804105fa 0x4413b801b002e 0x1efc012800500a6 0x263af80050022)) (q (w 0x5e0078011850e 0x2400a86a10fa5 0x2caa00dc6730ca2 0x244336800b0446) (w 0x135c0cd80210682 0x3c00b801b0012 0x24011803e801f 0x3e007805c802f)))) (q (q (q (w 0x7d400dc2770099 0x5cc17f832703c2 0xbd2010c3b9063a 0x10417f832703c2) (w 0x3c010817a8047 0x1ed2010c00505f2 0x84002802580a2 0x129a008c0110043)) (q (w 0x223c06180c7025a 0xbbc15382ff025e 0x541a0831d02e6 0x8400883230012) (w 0xd040454011801e 0x4a412b80f90012 0x1040cd82fd07ba 0xc8c00884d70102))) (q (q (w 0x5c00780090682 0x1600280f70042 0xe2004c2030ef1 0xb02007c06d00ca) (w 0x46177839706de 0x2de404180c30279 0x3c4b28922802b 0x5e0e887ec801f)) (q (w 0x7240f280e90869 0x1244323847b1702 0xfe05289650043 0x6c026c0b50869) (w 0x6c31f82408037 0xa8421a81e50016 0xee401f802106e6 0x51200dc0a500ce)))))) (q (q (q (q (q (w 0xee400d81c504ee 0xa6c383401b814a 0x6945b083190a42 0x1e8410580030172) (w 0x143cd874f0eee 0x1940148750807f 0x6c00781d1007e 0x3e00b80070772)) (q (w 0xa844a4807d0869 0x19c01084ff06e6 0x247c0da4017814a 0x6e002836f11aa) (w 0xe5c24881630c7a 0x2840548018807f 0x251c348868d0e9a 0x13fc01f4019929a))) (q (q (w 0x1e9c01fc1d10032 0x6a00bc0a5002e 0x4406e401b85fe 0x29401f4011814a) (w 0x3c00b87a70022 0x1484069400f800e 0x1f4c2ee8001034a 0x2c1c51084350ebe)) (q (w 0x170c3da820b0006 0x12441b982a1000a 0xc340dd80fd1702 0x75c05282e904f2) (w 0x614481d1052a 0x3a008c47d035d 0x184c1c940018002 0x5d4381823500f2)))) (q (q (q (w 0x244436086c30066 0x2d2c2ed80df028e 0x6fc10580031016 0x1432985c30f1a) (w 0x4cc1b886b4801f 0xdbc087833f017a 0x1241cf4017872e 0x10d40188b5b01fe)) (q (w 0xddc325847d06e6 0x744529872b02ca 0xdbc0c680a509b2 0x1cac55280348063) (w 0x9e411580a509b2 0xdbc00280310682 0x135412b40018002 0x1e9a000c001014a))) (q (q (w 0x4018c75f15a6 0x2d8414d811e8067 0xc05c8a390632 0x140b687b504f2) (w 0x29ec3e984bb0a42 0x5b43f685070772 0xc8c0f540358002 0xd413c8aeb0602)) (q (w 0x744252875f0002 0x1e9a019c0050066 0x17dc06581bb129e 0x73c05285070d22) (w 0xcc04b80330002 0xbfc0f08aba8067 0xd600283230602 0x1d7a01fc4d502c9))))) (q (q (q (q (w 0x13fc3d38947014e 0x1260198001007e 0x19cc4c08033007d 0x1241b5812a807f) (w 0x92024c03309aa 0x73c3d3813701f2 0x136c0528199032e 0x600280010066)) (q (w 0x66c00e80f903a9 0x12401f80008067 0xa2000c049012e 0xdc400f402980ca) (w 0x4cc1b8824e803f 0x1ed4014801f0346 0x2bac1a887a706de 0x215401c401f800e))) (q (q (w 0x794077800a8053 0x19c03181d9086a 0x9e0c6802702b2 0x204c4a4883f0011) (w 0x1c014827f004e 0x1d52004caeb003e 0x7400b401f80ca 0x27200bcaeb0012)) (q (w 0x33c259804d09ee 0x2c0728a2d00e6 0x11e4204807100ae 0x352013c0050cde) (w 0x42a014c0bb038a 0x2db4014403980e2 0x13424480d8807f 0xdcc150802b02b2)))) (q (q (q (w 0x102423c866f004e 0x259401c402b800a 0x2b4c01f802b09ba 0x1e9c00085d90ebe) (w 0xae00280170012 0x3d201cc7e30e99 0x11e4000802702c6 0x13fc00c40278012)) (q (w 0x83200cc017004e 0x1f8c40987570c6a 0x7c00c80050072 0x1e9c01580170002) (w 0x1e7c1d587a08033 0xdc40a9401f800a 0xd940f4402795d6 0xbec36e863516ea))) (q (q (w 0x140428285fb0c2a 0x252446082a50972 0x19643be87c3038e 0xae00280011042) (w 0x2b5c1a083ab0fa5 0xac00280010812 0xd042048ad7003e 0x6401380050002)) (q (w 0x1f22004c0170012 0x3c3af40178002 0xee43da87a704f2 0x4a007c0011356) (w 0x6ec324808502be 0xc0419180bf01b2 0x16c1be81508027 0x3840728a2d1702))))))) (q (q (q (q (q (q (w 0x44d580290026 0x1d7c2ec82770602 0xee413c822b0f92 0x14004800f0002) (w 0x1943af400f8062 0x252007c00f0f4e 0x2484230871507fa 0xb41c987070e12)) (q (w 0x130c405829b028e 0x13c5a580030416 0xee43da82790f92 0x1e9c00280db0002) (w 0x1b0c38283928027 0x1e0c05581470536 0xc5a5880b109a 0xee413c87b50ffa))) (q (q (w 0x2400987a7000a 0xbfc0844013801e 0xc041918341003a 0x253401a4019800a) (w 0x1e9c00c82790a0e 0x3c009801d0682 0xf40a740098012 0x3e3d380090fa6)) (q (w 0x1d7c05389730191 0x5c3e9866f029e 0x9e400480010812 0x3e002800f0f4e) (w 0xfc02383e10041 0x1f243af85d907fa 0x9e411580090442 0x40078495104e)))) (q (q (q (w 0x5a43634013800a 0x7743c285270932 0x17843ee86970eaa 0x48c0aa81a1033e) (w 0x23043468aa1088a 0x170c33986530026 0x3c24a882704f2 0x4e00287a70002)) (q (w 0x213406681250a15 0xc0c2fd86010d1a 0x1e9c00981c70a46 0x9e433986530012) (w 0x40078495104e 0x52c294400f800a 0x1cbc3ee869707fa 0x1f243c281a102aa))) (q (q (w 0x1e9c4608aa11292 0x170c329800100c2 0x4ea009c0050ce6 0xdbc00680c514f2) (w 0x9406686e50682 0x252416f82e109fe 0x17ec30082fb0606 0x4c3d381c71182)) (q (w 0x66c06d822b0002 0x3600782790012 0x3e18083230035 0x12c020803d020d) (w 0x9e411583510f4e 0x3a009c009001a 0x8ac02082ff0132 0x4c191800904f2))))) (q (q (q (q (w 0xbac3ab400f801a 0x18cc1b381790c22 0x102413d88130eaa 0x57c0114019800a) (w 0x1f243af80a705ae 0xc043d3800f0032 0x3402082790026 0xd2a007c0010012)) (q (w 0x6dc1c0863102fe 0x12f402282d90636 0x142e0865307fa 0xd2c16487c90fa6) (w 0x1410580030c22 0x402082790f6a 0xe0440582788027 0x1e9c3da80050026))) (q (q (w 0x3ea009c009001a 0x1041a083010066 0x24006800f0026 0xc3460884908013) (w 0x8841c381d70022 0xdac538400d85d2 0x243af85c505d2 0x3e13c8017000a)) (q (w 0x1afc017872500fd 0x4621c8ab31542 0x22007c00f0f69 0x3e007801394ba) (w 0x24cc00cc0090512 0x7b413c401b8ce6 0x6c18083230032 0x1f4a00ec009001e)))) (q (q (q (w 0x80400b800500d2 0xc0419880b10352 0x7400d83231062 0x2400782e70672) (w 0x10b400883788037 0xb9c19c81c3006e 0x170400d8009001e 0x1f4a008c00507fa)) (q (w 0xb4c0088949042e 0x6c000875f04f2 0xd2a000c0170032 0xa7c156839d04a6) (w 0x3ac07e81fd1702 0xcbc00d804111ce 0xce417383010646 0x1c0028009001e))) (q (q (w 0x2da000c0130002 0x3407580fd0326 0x1641c481630596 0x26000817a800f) (w 0x22000c0010f7d 0x27c05f400d80d6 0x1640e6400f814a 0xe3c00480010eca)) (q (w 0xe52008c00102ee 0x4e002862b03ba 0x2008c0110ebd 0x3a00bc01104e6) (w 0x240c3a680b3053a 0x4008800d02e2 0x20f2007c009002e 0xadc15f845d010e)))))) (q (q (q (q (w 0xf042a388050cea 0x26ac3aa89331546 0x5c0b88507001e 0x3e0008011001a) (w 0x240078221000d 0xe4400640078002 0x1e3af8001000e 0x27543d7400f81b6)) (q (w 0xec27f8b7907fa 0x27cc2d2868d0376 0x82414d80130462 0x1c41e8a7f01e2) (w 0x8b4368800f000a 0x2a5410789cd18b6 0x240c0b38aa31566 0x170c329806b0576))) (q (q (w 0x2413c8001000a 0x2c00a8228801f 0x4fc4dd8129027a 0x13fc0218c231046) (w 0x135c46089490bee 0x8ac00780090586 0x2e13c8007000a 0xc1058b3500ed)) (q (w 0xaec2e183bd0282 0x6ec02a4003800a 0xcf41738b790602 0x240c55980030f6a) (w 0x9e415d85c30012 0x2c0068005000e 0x2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h93 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z917,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u62 Z2773 62)⟩,⟨(R u7 Z344 7),Z1121,(R u121 Z2106 121),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z595 u74 74),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u62 Z2332 62),Z3550⟩,⟨Z787,Z1553,(R (R Z2565 u58 58) u178 178),Z3992⟩⟩,⟨⟨(R u65 Z65 65),Z954,Z1865,(R (R Z2855 u103 103) u120 120)⟩,⟨Z443,(R u71 Z1163 71),(R Z2195 u171 171),Z3240⟩,⟨Z663,(R (R Z1366 u28 28) u155 155),Z2389,Z3668⟩,⟨Z811,Z1585,(R Z2616 u179 179),Z4026⟩⟩,⟨⟨Z181,Z1008,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨Z520,Z1199,(R u60 Z2233 60),Z3319⟩,⟨(R u7 Z713 7),Z1426,(R (R Z2456 u64 64) u176 176),Z3824⟩,⟨Z869,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2655 60),Z4078⟩⟩,⟨⟨Z291,(R u93 Z1058 93),Z2029,(R u57 Z3014 57)⟩,⟨Z553,(R u57 Z1245 57),(R u37 Z2278 37),Z3388⟩,⟨Z759,(R u93 Z1495 93),(R u57 Z2497 57),Z3959⟩,⟨Z894,Z1712,(R u37 Z2706 37),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z924,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2800 u120 120) u126 126)⟩,⟨(R u71 Z366 71),Z1126,(R u106 Z2154 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z599,(R (R Z1337 u74 74) u122 122),(R u62 Z2349 62),Z3611⟩,⟨Z794,Z1562,Z2579,Z3998⟩⟩,⟨⟨(R Z87 u74 74),(R Z968 u67 67),Z1870,(R u57 Z2922 57)⟩,⟨Z454,(R u71 Z1171 71),Z2217,Z3258⟩,⟨(R (R Z676 u30 30) u142 142),Z1384,(R Z2404 u39 39),Z3696⟩,⟨(R u1 Z823 1),(R u93 Z1590 93),Z2627,Z4033⟩⟩,⟨⟨Z185,Z1017,(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨Z526,Z1210,(R u60 Z2243 60),Z3324⟩,⟨(R u7 Z723 7),Z1434,Z2464,Z3868⟩,⟨Z876,Z1641,(R u60 Z2662 60),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1072 u69 69),Z2055,(R u121 Z3038 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 (R u93 Z1268 93) 121),(R u37 Z2290 37),Z3420⟩,⟨Z769,(R u93 Z1499 93),(R u121 Z2519 121),Z3963⟩,⟨Z901,(R (R Z1737 u33 33) u42 42),(R u101 Z2736 101),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z940 u3 3),Z1822,Z2806⟩,⟨Z386,(R u7 Z1137 7),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z629,Z1341,(R u106 Z2366 106),Z3641⟩,⟨Z798,(R Z1574 u29 29),(R Z2591 u122 122),Z4009⟩⟩,⟨⟨Z157,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨Z493,Z1177,Z2221,Z3262⟩,⟨Z694,Z1390,Z2414,Z3754⟩,⟨(R u65 Z843 65),(R u93 Z1595 93),Z2643,Z4043⟩⟩,⟨⟨(R Z192 u67 67),Z1021,(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z538,Z1222,Z2256,Z3353⟩,⟨(R u71 Z739 71),(R Z1444 u124 124),Z2476,Z3943⟩,⟨Z880,Z1651,Z2677,Z4142⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1097 u30 30) u150 150),Z2064,Z3105⟩,⟨(R (R Z572 u28 28) u140 140),(R u121 Z1276 121),(R u101 Z2311 101),Z3469⟩,⟨Z774,(R u93 Z1531 93),(R u121 Z2532 121),Z3974⟩,⟨Z905,Z1754,(R u101 Z2745 101),Z905⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z947,(R Z1843 u164 164),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u65 Z424 65),(R u7 Z1148 7),Z2188,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u93 Z637 93),(R (R Z1362 u28 28) u155 155),Z2382,Z3661⟩,⟨Z802,(R u93 Z1581 93),Z2600,Z4016⟩⟩,⟨⟨(R Z162 u3 3),Z999,(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨Z503,Z1187,(R u60 Z2229 60),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨(R Z703 u74 74),Z1421,Z2424,Z3813⟩,⟨Z859,Z1606,Z2647,Z4067⟩⟩,⟨⟨Z285,(R u93 Z1051 93),Z1957,(R u57 Z3010 57)⟩,⟨(R Z545 u67 67),(R Z1233 u120 120),(R u106 Z2264 106),Z3382⟩,⟨(R u71 Z746 71),(R u93 Z1479 93),Z2487,Z3953⟩,⟨Z884,Z1655,(R (R Z2698 u120 120) u124 124),Z4148⟩⟩,⟨⟨(R u7 Z340 7),Z1108,(R u121 (R u106 Z2093 106) 121),(R u57 Z3116 57)⟩,⟨Z582,Z1288,(R u101 Z2320 101),Z3505⟩,⟨Z778,Z1538,Z2554,Z3982⟩,⟨Z909,(R Z1761 u97 97),(R u62 Z2758 62),Z909⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z919,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2776 u56 56)⟩,⟨(R u71 Z361 71),Z1123,(R u121 Z2109 121),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z596 u74 74),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 Z2339 62),Z3608⟩,⟨Z788,Z1558,(R (R Z2566 u58 58) u178 178),Z3993⟩⟩,⟨⟨(R u65 Z67 65),Z958,Z1866,(R (R Z2856 u103 103) u120 120)⟩,⟨Z446,(R u71 Z1165 71),Z2203,Z3243⟩,⟨Z665,Z1373,Z2392,Z3670⟩,⟨(R u1 Z814 1),Z1586,(R Z2618 u179 179),Z4027⟩⟩,⟨⟨Z182,Z1009,(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨Z522,(R Z1205 u56 56),(R u60 Z2240 60),Z3321⟩,⟨(R u7 Z714 7),Z1428,(R (R Z2458 u64 64) u176 176),Z3825⟩,⟨Z871,Z1634,(R u60 Z2656 60),Z4106⟩⟩,⟨⟨Z293,(R u93 Z1060 93),(R (R Z2034 u39 39) u56 56),(R u57 Z3015 57)⟩,⟨Z555,(R u57 Z1250 57),(R u37 Z2281 37),Z3390⟩,⟨Z761,(R u93 Z1496 93),(R u57 Z2499 57),Z3960⟩,⟨Z895,Z1724,(R u37 Z2712 37),(R (R Z4158 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z926,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2801 u120 120) u126 126)⟩,⟨(R u71 Z367 71),Z1127,(R (R u106 Z2164 106) u122 122),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1338 u74 74) u122 122),(R Z2351 u42 42),Z3613⟩,⟨Z795,Z1563,Z2583,Z3999⟩⟩,⟨⟨Z141,Z970,(R u37 Z1875 37),(R u57 Z2923 57)⟩,⟨Z457,(R u71 Z1172 71),Z2218,Z3259⟩,⟨Z680,Z1387,(R Z2406 u39 39),Z3703⟩,⟨(R u1 Z825 1),(R u93 Z1591 93),Z2633,Z4035⟩⟩,⟨⟨Z187,Z1018,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨Z529,Z1213,(R u106 Z2250 106),Z3327⟩,⟨(R u7 Z725 7),Z1437,Z2465,Z3939⟩,⟨Z877,Z1645,Z2663,Z4113⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1076,(R (R Z2058 u103 103) u120 120),(R u121 Z3039 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u121 Z1270 121),(R u101 Z2304 101),Z3427⟩,⟨Z770,(R u93 Z1527 93),(R u121 Z2523 121),Z3965⟩,⟨Z902,(R u106 Z1749 106),(R u101 Z2738 101),Z902⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z943 u3 3),(R Z1839 u164 164),Z2817⟩,⟨Z387,(R u7 Z1139 7),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3211⟩,⟨(R u93 Z631 93),Z1353,(R u106 Z2368 106),Z3644⟩,⟨Z799,(R Z1577 u29 29),(R Z2592 u122 122),Z4010⟩⟩,⟨⟨Z158,(R (R Z994 u28 28) u148 148),(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨Z496,Z1182,Z2222,Z3263⟩,⟨(R Z699 u74 74),Z1391,Z2415,Z3755⟩,⟨(R u65 Z847 65),Z1597,Z2644,Z4045⟩⟩,⟨⟨Z267,Z1022,(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z540 u67 67),Z1225,Z2258,Z3372⟩,⟨(R u71 Z740 71),(R Z1445 u124 124),Z2482,Z3945⟩,⟨Z881,Z1652,Z2689,(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1101 u30 30) u150 150),(R u57 Z2076 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z577,(R u121 Z1277 121),(R u101 Z2313 101),Z3488⟩,⟨Z775,(R u93 Z1532 93),(R Z2537 u97 97),(R (R Z3976 u56 56) u120 120)⟩,⟨Z906,(R u106 Z1755 106),(R u101 Z2746 101),Z906⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z948,(R Z1844 u164 164),Z2843⟩,⟨(R u65 Z431 65),(R u7 Z1149 7),(R Z2191 u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u93 Z644 93),(R (R Z1363 u28 28) u155 155),Z2383,Z3663⟩,⟨Z803,(R u93 Z1582 93),Z2606,Z4017⟩⟩,⟨⟨(R Z163 u3 3),Z1000,(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨Z509,Z1193,Z2230,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨(R Z704 u74 74),Z1422,(R Z2430 u103 103),Z3820⟩,⟨Z864,Z1614,(R u60 Z2649 60),Z4071⟩⟩,⟨⟨Z287,Z1053,Z2011,(R u57 Z3011 57)⟩,⟨Z546,Z1235,Z2267,Z3384⟩,⟨(R u71 Z748 71),(R u93 Z1481 93),Z2488,Z3954⟩,⟨Z887,Z1656,(R (R Z2699 u120 120) u124 124),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z1109,(R u121 (R u106 Z2096 106) 121),(R u57 Z3117 57)⟩,⟨Z591,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3506⟩,⟨Z779,Z1540,Z2560,Z3984⟩,⟨Z910,Z1765,(R u62 Z2762 62),Z910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z921,Z1799,Z2786⟩,⟨(R u71 Z362 71),Z1124,(R u106 Z2145 106),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z597,Z1325,(R u62 Z2343 62),Z3609⟩,⟨Z790,Z1559,(R (R Z2567 u58 58) u178 178),Z3994⟩⟩,⟨⟨(R u65 Z68 65),Z961,Z1867,(R u57 Z2919 57)⟩,⟨Z451,(R u71 Z1167 71),Z2205,Z3252⟩,⟨(R (R Z673 u30 30) u142 142),Z1375,Z2394,Z3689⟩,⟨(R u1 Z819 1),Z1588,(R Z2619 u179 179),Z4028⟩⟩,⟨⟨Z183,Z1012,(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨Z523,(R Z1206 u56 56),Z2241,Z3322⟩,⟨(R u7 Z719 7),Z1431,(R (R Z2460 u64 64) u176 176),Z3854⟩,⟨Z873,Z1636,Z2657,Z4108⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1064 93),(R (R Z2035 u39 39) u56 56),(R u121 Z3036 121)⟩,⟨Z557,(R u57 Z1251 57),(R u37 Z2284 37),Z3412⟩,⟨Z764,(R u93 Z1497 93),(R u57 Z2503 57),Z3961⟩,⟨Z897,Z1728,(R u101 Z2729 101),Z4161⟩⟩⟩,⟨⟨⟨Z35,Z932,Z1818,(R (R Z2803 u120 120) u126 126)⟩,⟨(R u71 Z368 71),Z1128,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z626,(R (R Z1339 u74 74) u122 122),(R u106 Z2356 106),Z3632⟩,⟨Z796,Z1571,(R Z2588 u122 122),Z4000⟩⟩,⟨⟨Z155,Z971,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2924 57)⟩,⟨(R Z462 u42 42),(R u71 Z1174 71),Z2219,Z3260⟩,⟨Z681,Z1388,(R Z2408 u39 39),Z3746⟩,⟨(R Z833 u145 145),(R u93 Z1592 93),Z2641,Z4038⟩⟩,⟨⟨(R Z189 u67 67),Z1019,(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z531,Z1219,(R u106 Z2251 106),Z3328⟩,⟨(R u71 Z733 71),(R Z1442 u124 124),Z2468,Z3940⟩,⟨Z878,Z1647,(R u60 Z2667 60),Z4140⟩⟩,⟨⟨(R u71 Z320 71),Z1088,(R (R Z2060 u103 103) u120 120),(R u121 Z3040 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R u121 Z1271 121),(R u101 Z2307 101),Z3443⟩,⟨Z771,(R u93 Z1528 93),(R u121 Z2525 121),Z3972⟩,⟨Z903,(R u106 Z1752 106),(R u101 Z2740 101),Z903⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z944,(R Z1841 u164 164),Z2824⟩,⟨(R u1 Z389 1),(R u7 Z1143 7),Z2170,Z3226⟩,⟨Z632,Z1355,Z2370,Z3645⟩,⟨Z800,(R Z1579 u29 29),(R Z2593 u122 122),Z4011⟩⟩,⟨⟨Z160,(R (R Z995 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2928 57)⟩,⟨Z497,Z1183,Z2223,Z3300⟩,⟨(R Z701 u74 74),Z1392,Z2418,Z3756⟩,⟨(R u65 Z849 65),Z1598,Z2645,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1047 u5 5) u29 29),(R u101 Z1940 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z541 u67 67),(R Z1231 u120 120),(R u106 Z2260 106),Z3376⟩,⟨(R u71 Z742 71),(R Z1446 u124 124),Z2484,Z3948⟩,⟨Z882,Z1653,(R (R Z2694 u120 120) u124 124),Z4146⟩⟩,⟨⟨Z334,Z1105,(R u57 Z2080 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z579,(R u121 (R u93 Z1279 93) 121),(R u101 Z2316 101),Z3500⟩,⟨Z776,(R u93 Z1534 93),Z2541,Z3979⟩,⟨Z907,(R u106 Z1756 106),Z2748,Z907⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z950,Z1857,Z2850⟩,⟨(R Z436 u74 74),(R u71 Z1158 71),(R Z2193 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R (R Z1364 u28 28) u155 155),Z2385,Z3665⟩,⟨Z804,(R u93 Z1583 93),Z2613,Z4019⟩⟩,⟨⟨Z178,Z1002,(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨Z512,Z1194,(R u60 Z2231 60),Z3317⟩,⟨Z705,Z1423,(R Z2432 u103 103),Z3821⟩,⟨Z865,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2650,Z4073⟩⟩,⟨⟨Z288,(R u93 Z1054 93),Z2022,(R u57 Z3012 57)⟩,⟨Z547,(R u57 Z1239 57),(R Z2274 u124 124),Z3385⟩,⟨(R u71 Z749 71),(R u93 Z1490 93),(R u57 Z2490 57),Z3955⟩,⟨Z891,Z1657,Z2700,Z4153⟩⟩,⟨⟨(R u7 Z342 7),Z1112,(R u121 (R u106 Z2100 106) 121),(R u121 Z3142 121)⟩,⟨(R Z593 u74 74),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2325,Z3519⟩,⟨Z780,Z1543,(R (R Z2562 u58 58) u178 178),Z3987⟩,⟨Z911,Z1773,(R u62 Z2770 62),Z911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z922,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2798⟩,⟨(R u71 Z365 71),Z1125,(R u106 Z2148 106),(R u62 Z3166 62)⟩,⟨(R Z598 u74 74),(R Z1336 u122 122),(R u62 Z2345 62),Z3610⟩,⟨Z791,Z1560,Z2568,(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R Z966 u67 67),Z1868,(R u57 Z2920 57)⟩,⟨Z452,(R u71 Z1169 71),Z2214,Z3253⟩,⟨(R (R Z675 u30 30) u142 142),Z1381,Z2401,Z3690⟩,⟨(R u1 Z821 1),Z1589,(R Z2620 u179 179),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z184,Z1015,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨Z525,Z1209,(R u60 Z2242 60),Z3323⟩,⟨(R u7 Z722 7),Z1432,(R (R Z2461 u64 64) u176 176),Z3866⟩,⟨Z875,Z1639,(R u60 Z2661 60),Z4109⟩⟩,⟨⟨(R Z296 u69 69),(R u93 Z1067 93),Z2050,(R u121 Z3037 121)⟩,⟨Z559,(R u121 Z1265 121),(R u37 Z2287 37),Z3417⟩,⟨Z768,(R u93 Z1498 93),(R u121 Z2516 121),Z3962⟩,⟨Z899,(R (R Z1734 u33 33) u42 42),(R u101 Z2734 101),(R (R Z4164 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z938 u3 3),Z1819,(R (R Z2805 u120 120) u126 126)⟩,⟨(R u71 Z369 71),(R u7 Z1135 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u93 Z628 93),(R (R Z1340 u74 74) u122 122),(R u106 Z2362 106),Z3635⟩,⟨Z797,Z1572,(R Z2589 u122 122),Z4005⟩⟩,⟨⟨Z156,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨(R Z464 u42 42),(R u71 Z1175 71),Z2220,Z3261⟩,⟨Z682,Z1389,Z2411,Z3753⟩,⟨(R u65 Z840 65),(R u93 Z1594 93),Z2642,Z4042⟩⟩,⟨⟨(R Z190 u67 67),Z1020,(R u101 Z1937 101),Z2999⟩,⟨Z535,Z1220,(R u106 Z2253 106),Z3351⟩,⟨(R u71 Z736 71),(R Z1443 u124 124),Z2475,Z3942⟩,⟨Z879,Z1650,Z2676,Z4141⟩⟩,⟨⟨(R u71 Z321 71),Z1089,(R (R Z2061 u103 103) u120 120),(R u121 Z3041 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u121 (R u93 Z1274 93) 121),(R u101 Z2310 101),Z3446⟩,⟨Z772,(R u93 Z1529 93),(R u121 Z2529 121),Z3973⟩,⟨Z904,(R u106 Z1753 106),(R u101 Z2742 101),Z904⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z945,(R Z1842 u164 164),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u1 Z396 1),(R u7 Z1146 7),Z2185,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z635 93),Z1358,(R u106 Z2373 106),Z3651⟩,⟨Z801,(R u93 Z1580 93),Z2594,(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨Z161,(R (R Z996 u28 28) u148 148),Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z499,Z1184,Z2228,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z702,Z1393,Z2420,Z3810⟩,⟨(R u65 Z856 65),Z1604,Z2646,Z4049⟩⟩,⟨⟨Z284,Z1050,(R u101 Z1941 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z544 u67 67),(R Z1232 u120 120),(R u106 Z2262 106),Z3380⟩,⟨(R u71 Z745 71),(R u93 Z1477 93),Z2486,Z3952⟩,⟨Z883,Z1654,(R (R Z2695 u120 120) u124 124),Z4147⟩⟩,⟨⟨(R u7 Z339 7),Z1106,(R (R Z2086 u33 33) u42 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z581,(R u121 (R u93 Z1280 93) 121),(R u101 Z2317 101),Z3501⟩,⟨Z777,Z1537,Z2548,Z3981⟩,⟨Z908,(R u106 Z1758 106),Z2753,Z908⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z952,Z1858,(R (R Z2853 u103 103) u120 120)⟩,⟨Z441,(R u71 Z1161 71),(R Z2194 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z652,(R (R Z1365 u28 28) u155 155),Z2388,Z3666⟩,⟨Z809,Z1584,(R Z2615 u179 179),Z4022⟩⟩,⟨⟨Z179,Z1004,(R u37 Z1909 37),(R u121 Z2938 121)⟩,⟨(R Z515 u3 3),Z1196,Z2232,Z3318⟩,⟨(R u7 Z710 7),Z1425,Z2435,Z3823⟩,⟨Z866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2651,(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z290,Z1056,Z2026,(R u57 Z3013 57)⟩,⟨Z548,(R u57 Z1244 57),Z2276,Z3386⟩,⟨Z758,(R u93 Z1494 93),(R u57 Z2493 57),(R (R Z3956 u56 56) u120 120)⟩,⟨Z892,Z1658,(R u37 Z2703 37),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1118,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R Z594 u74 74),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3545⟩,⟨Z785,(R Z1552 u126 126),(R (R Z2563 u58 58) u178 178),Z3991⟩,⟨Z913,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u62 Z2771 62),Z913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
