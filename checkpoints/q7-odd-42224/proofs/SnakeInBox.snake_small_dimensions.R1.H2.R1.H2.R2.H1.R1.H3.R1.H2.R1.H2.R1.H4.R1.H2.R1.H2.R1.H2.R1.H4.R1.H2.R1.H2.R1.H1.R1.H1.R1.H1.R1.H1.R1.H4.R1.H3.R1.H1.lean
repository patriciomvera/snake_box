import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 15435874383) (lf 55528088969221) (lf 55528088969221)) (lf 8412634141899923931268) (lf 136905372803303)) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831894059) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 14295408773) (lf 116558433779736) (lf 14295408773) (lf 14295408773)) (lf 12550856883) (lf 136354475966616) (lf 8523833403)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 9445746397716005126304) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (lf 12101532530700077006856) (lf 8855486620552901755048)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 132505178579089) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 13892812828) (lf 1253401) (lf 1253401)) (lf 93694038668630720082395158) (lf 53332555817045) (lf 14093884496544902398014)) (node (node (lf 1318945) (lf 16644522042) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 59930162520101) (lf 3326235))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 1925327) (lf 7315742821)) (node (node (lf 14027071633) (lf 1105987) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 51132995510293) (lf 1007735)) (node (node (lf 10268893333) (lf 13892911144) (lf 10268893333) (lf 10268893333)) (lf 31339772715033) (lf 121510733455517) (lf 141304358904033)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 12953575585) (lf 1892455) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826477860678582280) (lf 14832771277) (lf 1957999)) (node (node (lf 15944596496389) (lf 16107233392) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 1540295950055653446) (lf 1728691)) (node (node (lf 981886983952621714) (lf 14228488276) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550774941) (lf 105785658228184424664121374) (lf 3326211)) (node (node (lf 2617548835) (lf 17047249022) (lf 2617548835) (lf 2617548835)) (lf 55530505183301) (lf 1071984270166769830) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 2031695) (lf 125905424130211) (lf 125905424130211)) (lf 927851487757353094) (lf 136904835915945)) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 62127843418185) (lf 62129856946281)) (node (node (lf 1677910035) (lf 131951596797976) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 8255152219) (lf 16846119099)) (node (node (lf 6375596059) (lf 139650191573046) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 6778806307) (lf 3358995))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 131956697071716) (lf 30239321546787) (lf 30239321546787)) (lf 13490495625) (lf 7449960547)) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 8855446076609906966728) (lf 132507192107185)) (node (node (lf 18143619768329) (lf 126454307012636) (lf 18143619768329) (lf 18143619768329)) (lf 93696104730989123407757334) (lf 6241869853) (lf 141304358985919)) (node (node (lf 53328528793625) (lf 109964048269376) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751483038) (lf 13134550210374361710628) (lf 3178785))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1053962173398220994) (lf 7315693645)) (node (node (lf 5570256915) (lf 1695751) (lf 5570256915) (lf 5570256915)) (lf 62125695639569) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 10268876937) (lf 126455112319016) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 1008927827197264028) (lf 141303956250817)) (node (node (lf 106113677893785) (lf 14228676692) (lf 106113677893785) (lf 106113677893785)) (lf 1153027620231053472) (lf 108203214782563847118798886) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 15906480325) (lf 62129856897071)) (node (node (lf 10182981046450943836164) (lf 17046757502) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7084346957107568115856) (lf 15101239497) (lf 8523800631)) (node (node (lf 10477894764999764770828) (lf 16107536496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1417373) (lf 1144036915530023070) (lf 3482023)) (node (node (lf 3422904355) (lf 123158724870216) (lf 3422904355) (lf 3422904355)) (lf 55531042086981) (lf 57731273498697) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 123159530176596) (lf 11611218085) (lf 11611218085)) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 62127843385361) (lf 62129856716849)) (node (node (lf 3691175955) (lf 11544002588) (lf 3691175955) (lf 3691175955)) (lf 11946721428) (lf 14967087323) (lf 25502367836)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 140200686117051) (lf 15504023779) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 16644882534) (lf 56628540153895) (lf 56628540153895)) (lf 876623) (lf 16040943843)) (node (node (lf 5436088337) (lf 1409159) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 5704933395) (lf 132507191877809)) (node (node (lf 31337759285257) (lf 11544100904) (lf 31337759285257) (lf 31337759285257)) (lf 855784546461073558) (lf 6510321741) (lf 1153061709118554334)) (node (node (lf 35736342732817) (lf 123158187999296) (lf 35736342732817) (lf 35736342732817)) (lf 35737953509409) (lf 125909316706469) (lf 3375401))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 7315529805) (lf 130307900350637)) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 14295916693) (lf 811059)) (node (node (lf 32437539397651) (lf 12215222326) (lf 32437539397651) (lf 32437539397651)) (lf 11585104749883086422042) (lf 69825498701915) (lf 1157564758318907584)) (node (node (lf 123705863905425) (lf 15302418532) (lf 123705863905425) (lf 123705863905425)) (lf 680003) (lf 131407277777123) (lf 3277113))) (node (node (node (lf 7379454313395251101828) (lf 3539313) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 8707854109071898083468) (lf 110620845065368920025317422)) (node (node (lf 14295408787) (lf 100065759117336) (lf 14295408787) (lf 14295408787)) (lf 3691405347) (lf 14295834777) (lf 17249018089)) (node (node (lf 10478164982626875768844) (lf 105565330604086) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244527) (lf 53332555735073) (lf 3178761)) (node (node (lf 15235063971) (lf 16644636744) (lf 15235063971) (lf 15235063971)) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 15369314469) (lf 16644735060) (lf 15369314469) (lf 15369314469)) (lf 12101532530700077023300) (lf 136905372803273)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 101553901350691461298487312) (lf 13577312605488510992464)) (node (node (lf 100615985504407) (lf 10469531676) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 16846151899) (lf 2089087)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 15504007331) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 17047683198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679555) (lf 9224444023324234498218)) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 10330428896601853558792) (lf 11274838056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465886920854) (lf 6241820701) (lf 1148555359906676926)) (node (node (lf 53330676293657) (lf 16644571200) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3539303) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 5167947789) (lf 130307497500845)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 14295802005) (lf 2056403)) (node (node (lf 10404369013426501148690) (lf 1597612) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581243) (lf 69825498701855) (lf 3227907)) (node (node (lf 8265006124671624773776) (lf 16107724912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1728707) (lf 131407143526567) (lf 3522875))) (node (node (node (lf 86321394720901) (lf 3473779) (lf 86321394720901) (lf 86321394720901)) (lf 1044928033423917192) (lf 778319) (lf 140203907735783)) (node (node (lf 14295441557) (lf 13087473688) (lf 14295441557) (lf 14295441557)) (lf 1499315) (lf 16711950489) (lf 1007723)) (node (node (lf 14832378013) (lf 12214460470) (lf 14832378013) (lf 14832378013)) (lf 35738356211743) (lf 1585320401323032608) (lf 3244301)) (node (node (lf 15235113123) (lf 15033172047) (lf 15235113123) (lf 15235113123)) (lf 125908377247941) (lf 62129453998121) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1315073083908046852) (lf 15436734566) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1630279) (lf 132506789404873)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831861283) (lf 1958095) (lf 9372026984762365821102)) (node (node (lf 7822122132367603810436) (lf 123155503644696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388643) (lf 136354475868312) (lf 17114816747)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 1859683) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 16644833376) (lf 15369281669) (lf 15369281669)) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 4228259887) (lf 132506252353737) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855654) (lf 6510321755) (lf 14093884496544365527102)) (node (node (lf 18144022470681) (lf 139650460008506) (lf 18144022470681) (lf 18144022470681)) (lf 140200551833775) (lf 59930162274341) (lf 3391773))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 1794243) (lf 7584194661)) (node (node (lf 7674638256168252833928) (lf 1597575) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 1531274456545771588) (lf 974947)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (lf 35737953443865) (lf 123709890928797) (lf 141304358904001)) (node (node (lf 106113677910169) (lf 1597519) (lf 106113677910169) (lf 106113677910169)) (lf 17248559295) (lf 56631493189671) (lf 3408183))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678565896) (lf 15906513101) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 2031623) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 1540295950055653398) (lf 137454121795762)) (node (node (lf 1286173) (lf 15033794656) (lf 1286173) (lf 1286173)) (lf 1581229) (lf 140202833862875) (lf 3350935)) (node (node (lf 2885984291) (lf 13422420040) (lf 2885984291) (lf 2885984291)) (lf 55531042054213) (lf 1071983720075411622) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 2031823) (lf 11611185315) (lf 11611185315)) (lf 1035941177349128326) (lf 128108608430249)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064430763) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 30238650343447) (lf 16644243480) (lf 30238650343447) (lf 30238650343447)) (lf 1466533) (lf 6241869851) (lf 1144052309766652090)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 96114251527134608856825886) (lf 7181492323) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 56627600613411) (lf 16644866148) (lf 56627600613411) (lf 56627600613411)) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 3288473609) (lf 11274616839) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 1728595) (lf 132507192074449)) (node (node (lf 31338296188951) (lf 131951865233436) (lf 31338296188951) (lf 31338296188951)) (lf 93696104730988573316399126) (lf 53332555767885) (lf 141304358887615)) (node (node (lf 53330676293663) (lf 12885549120) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 13134568224772871192612) (lf 3178789))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 1679437) (lf 13429734148749317144652)) (node (node (lf 82814444134824463330082835) (lf 1105999) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446929) (lf 1531274456545656852) (lf 1007699)) (node (node (lf 720660063086346376) (lf 131952670539816) (lf 720660063086346376) (lf 720660063086346376)) (lf 11585104751532957909034) (lf 995415378645057692) (lf 141303956119745)) (node (node (lf 123705863938193) (lf 15033172035) (lf 123705863938193) (lf 123705863938193)) (lf 1597507) (lf 108203214755541699262988326) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 3457393) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824393) (lf 13758931085) (lf 69826572574767)) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320592) (lf 16711950549) (lf 974951)) (node (node (lf 10478164982626875818004) (lf 2031788) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105565599924380) (lf 1843297) (lf 3514795)) (node (node (lf 6644129827) (lf 125357748158536) (lf 6644129827) (lf 6644129827)) (lf 46734412128261) (lf 57731273498665) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 125358553464916) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453641) (lf 136904835899593)) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 11879686285) (lf 62128917192721) (lf 62129722695761)) (node (node (lf 3691241495) (lf 100066027552796) (lf 3691241495) (lf 3691241495)) (lf 1499191) (lf 16846135515) (lf 208915397443676)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 106115691372719) (lf 15772459235) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 56628540137507) (lf 139653412798566) (lf 56628540137507) (lf 56628540137507)) (lf 876635) (lf 16846282987)) (node (node (lf 5436219409) (lf 12214255623) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 745555) (lf 132506789224625)) (node (node (lf 84626873552489231146975240) (lf 100066832859176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465887019174) (lf 53332555702301) (lf 1153061709118554302)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238511067168) (lf 130307766132933) (lf 3408169))) (node (node (node (lf 22541666164741) (lf 3424615) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 5436448781) (lf 132507057823949)) (node (node (lf 14161207443) (lf 15033171975) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 117112149942421) (lf 679987)) (node (node (lf 50031738724379) (lf 12483657786) (lf 50031738724379) (lf 50031738724379)) (lf 12819325099) (lf 53332690034719) (lf 1157561459784024256)) (node (node (lf 123708011454617) (lf 15435874371) (lf 123708011454617) (lf 123708011454617)) (lf 811075) (lf 128108608643239) (lf 3309881))) (node (node (node (lf 7379454317793297612932) (lf 3359091) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 792726454291169416) (lf 1695823) (lf 110621361578709332567638062)) (node (node (lf 10537345173) (lf 102264782405656) (lf 10537345173) (lf 10537345173)) (lf 3691405331) (lf 16711852185) (lf 17181909224)) (node (node (lf 10805813403) (lf 12214362166) (lf 10805813403) (lf 10805813403)) (lf 35738356244511) (lf 1585320401457348688) (lf 3227913)) (node (node (lf 11476983971) (lf 139651399532616) (lf 11476983971) (lf 11476983971)) (lf 117111747322053) (lf 62129454227529) (lf 3211591)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (lf 12101424440460528091144) (lf 136905372803241)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 15906218125) (lf 132505178579145) (lf 13577312605488510992432)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 14698569883) (lf 69826975096895)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 105015911309471) (lf 15772442787) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 1794253) (lf 1941613)) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 981901281160872082) (lf 9445818464107209818288)) (node (node (lf 10330428900450345598984) (lf 13087604776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855784546461073558) (lf 6241755165) (lf 141304358969585)) (node (node (lf 53330676293649) (lf 139650862661696) (lf 53330676293649) (lf 53330676293649)) (lf 11806208975238511067168) (lf 1044961022799544484) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (lf 89462576903014139050622984) (lf 7315628109) (lf 1080994218402152620)) (node (node (lf 15944596496403) (lf 15435874311) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 990909030104334484) (lf 2056371)) (node (node (lf 87421711769747) (lf 13423181896) (lf 87421711769747) (lf 87421711769747)) (lf 12953542813) (lf 8523604059) (lf 3252619)) (node (node (lf 8265006124671624741008) (lf 2031683) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1859779) (lf 1071984270166999238) (lf 3277119))) (node (node (node (lf 95117487743109) (lf 3506547) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915957384) (lf 909391) (lf 140203907735727)) (node (node (lf 10537312389) (lf 109961363914776) (lf 10537312389) (lf 10537312389)) (lf 1532083) (lf 16711753881) (lf 1007707)) (node (node (lf 10537312397) (lf 13893025846) (lf 10537312397) (lf 10537312397)) (lf 69823350956087) (lf 15101321425) (lf 3326221)) (node (node (lf 8338730055520019054755) (lf 15034081376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907840311429) (lf 132506789404901) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 16107044943) (lf 95119098552483) (lf 95119098552483)) (lf 6912811079) (lf 132506789404841)) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 1342130966160039970) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 1794139) (lf 17114816731)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 6913040483) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 139653010145376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13490512009) (lf 7449976939)) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (lf 7449485359) (lf 132505178546321) (lf 141303419363565)) (node (node (lf 13745439023113) (lf 123155772080156) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730989123407855638) (lf 53332555816989) (lf 14093884494345342271550)) (node (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (lf 140200551833759) (lf 13134568226422340206660) (lf 3440925))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 1925315) (lf 62129722662989)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 1531274456545771540) (lf 974931)) (node (node (lf 10805780631) (lf 123156577386536) (lf 10805780631) (lf 10805780631)) (lf 1405158271937331240) (lf 123709890863261) (lf 141304358772929)) (node (node (lf 123705863954585) (lf 1695939) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744817) (lf 61029808136231) (lf 3424567))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 14027432077) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 2031751) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 1540295949250248726) (lf 8523800679)) (node (node (lf 18143888236565) (lf 15302230116) (lf 18143888236565) (lf 18143888236565)) (lf 1581213) (lf 140202833862815) (lf 3416479)) (node (node (lf 2886000675) (lf 13893173320) (lf 2886000675) (lf 2886000675)) (lf 46734143692805) (lf 1908841) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 17046683727) (lf 125905692565667) (lf 125905692565667)) (lf 1646665) (lf 136905372803301)) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 2080579607) (lf 139648178307096) (lf 2080579607) (lf 2080579607)) (lf 1466517) (lf 6376087635) (lf 208915397443676)) (node (node (lf 6375596055) (lf 12482797626) (lf 6375596055) (lf 6375596055)) (lf 96114251522628260181950494) (lf 6913024035) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3277149) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (lf 647245) (lf 7181459499)) (node (node (lf 5435957257) (lf 11275395112) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 696403) (lf 132507192074417)) (node (node (lf 18143619751945) (lf 16644276252) (lf 18143619751945) (lf 18143619751945)) (lf 100617327796375) (lf 6510321749) (lf 140204578824415)) (node (node (lf 35736342732825) (lf 13893107776) (lf 35736342732825) (lf 35736342732825)) (lf 35738356228145) (lf 13134568226422339960868) (lf 3309861))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 5436448837) (lf 132507057873125)) (node (node (lf 10134659219) (lf 1695879) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795094032) (lf 14832804051) (lf 1007667)) (node (node (lf 1269787) (lf 16644374568) (lf 1269787) (lf 1269787)) (lf 11585104751532957909018) (lf 1826911) (lf 141303419248833)) (node (node (lf 123708011454621) (lf 15033983072) (lf 123708011454621) (lf 123708011454621)) (lf 565315) (lf 108203214782563847118569510) (lf 3211577))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289447) (lf 15906611405) (lf 69826438324327)) (node (node (lf 117108257235091) (lf 92369177608216) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 15101239449) (lf 7986798647)) (node (node (lf 10478164982626875817996) (lf 17047060606) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1564735) (lf 53332690051153) (lf 3547567)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 55531042021381) (lf 62129454243913) (lf 3178821)))) (node (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (lf 44535120437257) (lf 136904835899561)) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772796951) (lf 14832853147) (lf 208915397443676)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 106115691372703) (lf 15369789603) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 16644964464) (lf 56628540203047) (lf 56628540203047)) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 10805715085) (lf 12214919222) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 679955) (lf 9445818464107210014928)) (node (node (lf 10330320810210796666888) (lf 102265856147496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465887019158) (lf 6510321693) (lf 1153061709118423230)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047669808) (lf 128108474179749) (lf 3424553))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 40133852209157) (lf 40133852209157)) (lf 31338833174565) (lf 6241755205) (lf 132507057823917)) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 14832804037) (lf 13651140118577370775602)) (node (node (lf 10404368998033204142098) (lf 12886310976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16845889723) (lf 8523620447) (lf 3187075)) (node (node (lf 7084274890716363292816) (lf 15436636262) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1614019) (lf 131407277777063) (lf 3359035))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 1044931881915957412) (lf 663631) (lf 110621361574202983892762670)) (node (node (lf 10268876933) (lf 105563317338136) (lf 10268876933) (lf 10268876933)) (lf 3959840803) (lf 16711950537) (lf 2056315)) (node (node (lf 14832345243) (lf 13087719478) (lf 14832345243) (lf 14832345243)) (lf 69823350956091) (lf 1585320401457348640) (lf 3178765)) (node (node (lf 12013854883) (lf 14227767375) (lf 12013854883) (lf 12013854883)) (lf 125908377215173) (lf 62129454227497) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (lf 12101532526851584983048) (lf 132506789159081)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 8707655931444491223180) (lf 114912724066449) (lf 13577312605488510795824)) (node (node (lf 711652314142883974) (lf 109961632350236) (lf 711652314142883974) (lf 711652314142883974)) (lf 30239992635415) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 140200551866551) (lf 8634112179769926238370) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 1925325) (lf 62129722712165)) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 10330428900450345582600) (lf 109962437656616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558569) (lf 105180088500219139439820828) (lf 141304358969569)) (node (node (lf 87046200935750735069642768) (lf 13422362691) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1441187618644951072) (lf 1062975421309026468) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826477860678582308) (lf 7315496973) (lf 1080994218401956012)) (node (node (lf 46730922074131) (lf 15436144742) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 6376022039) (lf 1859795)) (node (node (lf 981871590655615122) (lf 1409103) (lf 981871590655615122) (lf 981871590655615122)) (lf 1532077) (lf 6376087583) (lf 3285391)) (node (node (lf 8265006124671490523280) (lf 2031811) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1613893) (lf 1071984270166999206) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 1712335) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 10201194520) (lf 117108525670533) (lf 117108525670533)) (lf 1466531) (lf 136354475966664) (lf 1007675)) (node (node (lf 14832345229) (lf 116560447045686) (lf 14832345229) (lf 14832345229)) (lf 69823350956079) (lf 15101321377) (lf 3162383)) (node (node (lf 1351717) (lf 15301640271) (lf 1351717) (lf 1351717)) (lf 125908377182341) (lf 136904835916005) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 11342749859) (lf 16107823216) (lf 11342749859) (lf 11342749859)) (lf 98531217785703672605851654) (lf 136904835915977)) (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 53331750395977) (lf 1974385)) (node (node (lf 30238247673875) (lf 126454038577176) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 6376104027) (lf 17114816699)) (node (node (lf 4228112411) (lf 16644489270) (lf 4228112411) (lf 4228112411)) (lf 69823216672815) (lf 7181475939) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 15638012101) (lf 7315742763)) (node (node (lf 5435957261) (lf 10469212167) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 31337759301653) (lf 125354795368476) (lf 31337759301653) (lf 31337759301653)) (lf 93696104703966975552176150) (lf 6241869909) (lf 141304358985967)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 7084410014100092207262) (lf 13134568226422340206628) (lf 3522845))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 1925339) (lf 7584194637)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 1531270608053633044) (lf 974899)) (node (node (lf 10268893321) (lf 125355600674856) (lf 10268893321) (lf 10268893321)) (lf 1405154423445192728) (lf 121510330736797) (lf 141303956250849)) (node (node (lf 88521223381137) (lf 14227767363) (lf 88521223381137) (lf 88521223381137)) (lf 17248559265) (lf 108203214782563847118798918) (lf 3473719))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 14832738501) (lf 69826572574823)) (node (node (lf 46731190509573) (lf 17046683655) (lf 46731190509573) (lf 46731190509573)) (lf 132503030800529) (lf 1540295950055555094) (lf 1040503)) (node (node (lf 51129237069845) (lf 15436447846) (lf 51129237069845) (lf 51129237069845)) (lf 12953428125) (lf 1008928926708908190) (lf 3449251)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 55530236715013) (lf 62129454243941) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 17047347326) (lf 15369281699) (lf 15369281699)) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 53331750363153) (lf 62129856913457)) (node (node (lf 3691192343) (lf 92369446043676) (lf 3691192343) (lf 3691192343)) (lf 1351829) (lf 6376087579) (lf 25502367852)) (node (node (lf 6375858207) (lf 13087752250) (lf 6375858207) (lf 6375858207)) (lf 106115691405495) (lf 7181459491) (lf 3227927))) (node (node (node (lf 11074084997) (lf 3211615) (lf 11074084997) (lf 11074084997)) (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 745551) (lf 16040960235)) (node (node (lf 3288604689) (lf 1409031) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 6107603027) (lf 141303419363505)) (node (node (lf 31338296188949) (lf 139648446742556) (lf 31338296188949) (lf 31338296188949)) (lf 105015642742935) (lf 53332555767837) (lf 140204578824383)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 130307766132963) (lf 3227943))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 6241787981) (lf 132507057873069)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491159056) (lf 14295916741) (lf 811091)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957843482) (lf 6510338139) (lf 1157564758855909600)) (node (node (lf 106113677861009) (lf 15301640259) (lf 106113677861009) (lf 106113677861009)) (lf 581699) (lf 108203214782563297027211302) (lf 3227961))) (node (node (node (lf 7379382255801213173892) (lf 3506545) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402121) (lf 14832738445) (lf 69826438291503)) (node (node (lf 10537312403) (lf 11543969816) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 16711852233) (lf 974903)) (node (node (lf 10478164980977407000588) (lf 102266795671606) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35738356244535) (lf 53332690051105) (lf 3383707)) (node (node (lf 12013838499) (lf 131954818023496) (lf 12013838499) (lf 12013838499)) (lf 97926681079912863791333380) (lf 62129454243881) (lf 3195205)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749829) (lf 131955623329876) (lf 11342749829) (lf 11342749829)) (lf 57729259970569) (lf 128108474212521)) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 11611185293) (lf 101553901283135817486237712) (lf 62129454063665)) (node (node (lf 100615582834835) (lf 105563585773596) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930775) (lf 14967070931) (lf 25502253148)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 140200686117047) (lf 15772475619) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1695949) (lf 15772442795)) (node (node (lf 11879456909) (lf 12482723847) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 10330428900450345598996) (lf 105564391079976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 100617260679318) (lf 6241820749) (lf 1153061708313116862)) (node (node (lf 53328528744465) (lf 131954281152576) (lf 53328528744465) (lf 53328528744465)) (lf 1441187619047669792) (lf 1062977070778040516) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 7315497029) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 14832803989) (lf 2056419)) (node (node (lf 10404369013426501156891) (lf 1409091) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9224227823600260169882) (lf 6510338079) (lf 3195139)) (node (node (lf 8265006124671624773784) (lf 16107044931) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1630403) (lf 131407143526599) (lf 3391803))) (node (node (node (lf 1207006482650996740) (lf 3424627) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8560081976655523119240) (lf 647239) (lf 140203907735787)) (node (node (lf 117108257235077) (lf 10201096216) (lf 117108257235077) (lf 117108257235077)) (lf 3959840787) (lf 15101141145) (lf 1040507)) (node (node (lf 10805813389) (lf 109963377180726) (lf 10805813389) (lf 10805813389)) (lf 35738356211759) (lf 1585320401457250336) (lf 3195149)) (node (node (lf 15235080355) (lf 14228774996) (lf 15235080355) (lf 15235080355)) (lf 125907571875973) (lf 57731139051561) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (lf 12101532530700077023240) (lf 136904835670185)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 132506252353741) (lf 13577312605488242360368)) (node (node (lf 819742003734659206) (lf 10469629980) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638307581975) (lf 1810525) (lf 14093884496544902529086)) (node (node (lf 14966841503) (lf 131953878499386) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 1876069) (lf 3277083))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 1794255) (lf 7584194667)) (node (node (lf 11879587985) (lf 1597447) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 46734814781461) (lf 9445818463007429755056)) (node (node (lf 84122774184073) (lf 11274936360) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558553) (lf 123709890977949) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 13423370312) (lf 88521357631641) (lf 88521357631641)) (lf 12953575601) (lf 1062977070777794724) (lf 3260721))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826474012186542088) (lf 14027432133) (lf 1080994217999302828)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 6375923735) (lf 1859763)) (node (node (lf 981886983952629915) (lf 1695916) (lf 981886983952629915) (lf 981886983952629915)) (lf 1532061) (lf 8523603999) (lf 3293443)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 46734412161093) (lf 1044962122311188646) (lf 3375425))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 1695943) (lf 140203773452463)) (node (node (lf 14295474325) (lf 13892780056) (lf 14295474325) (lf 14295474325)) (lf 1466515) (lf 123159531028632) (lf 8523833435)) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956063) (lf 15101206689) (lf 3211535)) (node (node (lf 55528088969251) (lf 15302516836) (lf 55528088969251) (lf 55528088969251)) (lf 7822338331541218279556) (lf 128108608659625) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec5bc83bc97cb123c20f4af9866e0cd415b8af897c70cc4133831097c32f5c59f871097bf1b3436887151092169a5eec4ad07c6131c58085a497b717b41f2858d0b96171c1198bd98cc6293a2c6c58b0b1a293a5ebc52d09892f5619f836f05de0ecc5e9ca5f17792f4636584c4979f042c0838778979b089c19b4ae987c62ba25e5c71517932cfc2624bc786c625b25e2c74914b12eee30d8615177628da5e1c70f17832aec3504bbf847a1f025dec10f0dde0c925ddc64314592ee630a85ba976f10142e54a4b9496022a5dac1af0af12c2e3868849961621223cccafb0f311e6e321870e8f2b22043ca476d8eda1e6a3bfc77f01152ece2028bb18b0a171a5d7c4f314712eb61b683c88f6f1f8c3e28b728ed31da43db4bab81162044441877c975309141994ba7842225b25d2ca5704c51ed644087b49747087c4b64ba181c62e2a52bca570f692e7e52b87fc973b12342bc4809901210d25cdc1ad076d2e663db886d0f2d2a5609e8817952a205a574c5850b4921ce2c284ad0dd6131c5748815112e21ca5cbc3e30be616b25cac1b9026d2dfe0678b7e972714bc5c64b918b521b3c2634b8f87c62bca5c6c3e309952e2e0d78b8980ba04f25c3c5ff0b71050e0a18272970b187435f4b83847a0cca416c3f90b79202e416875d886a1d744054b81844e172a5bfc19702c12df641f879896f70ecc5bcca570f292a2e5b0821b15152dde17c8336951709e42dc85bb08d200c41ff41c5838a2a2a5bac5f9091a107a5b9c6ed04620c8a5b8c6fd06de1c3c53483b496df1b9c37b85550a5a1c84597871096db1b343638a9696d718343a486f296d306e4562870e9043225c4104b67839e0b8c1e447558162097413182a701161df43aa87a9102206f402e8494871b022c1c687db8f06217c3ed4b658c2a2d8e10d827896c3086c1fe85ba96bf046404f4b5d86f60ed2547ca8f0fa92d6e52e888696b318cc3714b5785ae027a5aac2450bbd2d4e36b8732900b1d54402843496a3199c2aa8722969f0c941918111046a08cc3bc4b4d8596124c3504b4b8816182c20441dd8dee1c3a0ebc1d7011e07725a4c0ab01520eea5a3c4ad09c51c9620e80ad08311c8e39286c10e452d16380834a96871b1c366872096831bf41b7871114d20ee259fc88d1033220440c4b3d8d9a1c4259dc4af0a4e132259cc5950b71201e4038434966f0bbc1b7834c966b0e6c04f43a184320c421cfc39f0742027a599c20504e52cc62aa872096070e7419a47658eca2c0a597cab3110d2cb613d81ed04f92b462968578909f2b44427438f871e0cd2595c241013d2ca610a827c964f082413c4b258b2216da537ca6f02e11e8e44587a2964718ec35c4b2184222c7e16e827c963b0e9419a4b1b848a09e258cc29505d52c5e1b783b2962b1c1c1ab4b1394c6172a588c6fd0e212c3e53185a8961b1b2c3884b0b90da223a584c2d9042209f21fac3f50b752c1e11e8303066d2c161cb8732960720dc2bc4b01909221b440d4aff84820e4c19c4afd847a0c0c1984afb907e2242157c2af15f3064c04f47a78eda1e9a57bc2d5013d2bd64338845911621123b3c76710712bce25684c68f3b22143ce4af181e22b8255ecabd102d2bbe16c821104e51eee44287ba95db0d8c49b4a6f94de1e8a575c21112c927264e4801695d312b436a4ae7843227aa572c4fb09e22862571c8d113ee027a570c4b901ad29164df88c71489211e4408846931f263c45c801695bf0b9413d4add9422286c39e8a18952f2a5c1da4adb8e3a2b6655988348b5f16bc3714ad78dbe16ea56aca5d0f612b4e2ca85ba95a3225c4324acf8cd2198c566c08b086a1dfc44288068f830ccc19b819b02391dbe3b787c095971fa41de44cf8dba133c2dd4ac98c1a1bca563c5fd0de52b1653483bc95871f9c41ec83f10792b062ba8abf91122af644588369577299c4334ab986c6256a55bcab310c92a5e38f8895952e2252429c88110a51f2e3b687ca956b18542dc4ab3912e2252558c34307751dbe3b78aaf8fbe0eda556c8531102226a555c2f906692aa625c86e2954f15542ba4aa5835a0ef2551c89b0f8b22043e24aa185f2091419985df0bc2165c15d8682953f138c54ec89b153722044124a99896e1b8a54bc8970fbd2a564458792952718ec3874a918daa1c444398a8f912e221a546c5390e212a2e0e8809e8f0f21cc36a477185de0dbc1924061811601843be88830ee11d8e04587630f0d2a2629a8574950f01a447d4a7b8c1a29ea542c7c714f92a0e1ee84c69503195453fc21f0b7129f6087832894f719542dc4a7986d2256a3b5c76b103929de3b2881714eb12b42624a73837229b2538ca69076d29be44587e094db0edc535c71114d31f84533c88b11112996253858094c7210c530c897109d297e3ef8a5d912e1f0252dc007002208920f8c1f10b39296630d86f294af22043f147798006022c3ab88850efd1d6e0b8816b00ee05443bc875980061d6c3ac4a5590da21223f4c76d0fd1294e445881694a3023c04883a6949f000c21a875910fe2022526c6fd0e1d292e3be88830f7929260e581c1013d291e1b4891c948b081c10b801694871814122827a948326444cd899707c6130a222c445002d28fe377810f09c928f6089855706f228ee27186d3064914ce24585330af11496292854f0ae9) (ReplayFast.packedGroup 6 0x20ac42c841f083a138427285c709120f942ad81090b19327e3dc876d192d32766438914993706e41de4c998e020dd45984c9785f2098c13081fd044e0c4419b80d9020a04e264ac22719270ccc19b819b1923033408e4c8f837206b44924c8d92f6005400580131101322e27188210f21322619a8337056e07b41264af595ea1a6a437c83d10dd321e071852f0989321610f895499070cd419b8c81856e093263fc701166131f62c885fd0b7131ee373871e98f30044004810298ef1c046334c7586860ef2639c5db0bbe0ae43414c718e3a2a742704c6f8e020dd4636c3b5112a319a635c6650fdd31a62c887ff10d61a8434f863b0cc216dc2ed83dd08061062598c6e71661319e37286670e3d319637682310bd630fa631c7fd10d131861188c3f8b0a172a5a5c00b187d15660058b4a8aa315442ac8acc98bf01742fc8262820f014c12f40cb8962041c0654c4b8016312a62ec4b10989316e00a8013001621fa62cc0fb01de220a62bc62b011621843384c5597a62e6a629ca5d177931463ff8796989f122c5664c398bee30e2626c6010de5312e009801510d93126559871e987f0054009898e987b0054009887a97b701745ba491b802a246a58ac22d16292d2e00a801311052c561148bce93c30cf419f88ec93bb17f42c889d98b7616e44eac46907fd27465bc813c939b01744ad49c98dd20c8a4e2c535036605aa4e1c9cb13f2234c3bc49bf858618fc56646398cfa165c31c49a78b261b8a4bac301073a2c52236c46d08d2136a4acc9470c86252a49dc7170e1e14a429d86f910111b8637084da9237004c45448f987aa136a466c6ed17b51d560c1875491871bbc61f401791c2005a445c8d5111522164528884910723944414881916a220243fc8bd10fd22a646889c890fb237443e487b915221ea43cc8d910f121de474887690eb22b443a486d916221b241fc8c7107d22fe23f8b4a8893233422448079196201a3eec03f0fb90f5e02783d6879723041e54897857630f2205c47f0815102623f840890672334419440788ee0f3c20344499186112200ac0150891002e00584488027004c224401793b2005a445c9cd002d221647c80169107277400b488192ea005a43fc9a7002d21f64ea801690f7246c00b487993a2005a43bc9e1002d21d649d801690db256400b483f937e005a419c9c5002d201e4e180168fbb22fc00b44438886005a1ebc3d7002d0f2e1e5801687b30f6400b44398872005a1eac3d5002d0f6e1ed80168ec31f743b047a18fba1e823bdc7dd0ef510d64198434811720cc04540039066000a3e7c87f0f9d1ebe43f87ae8f1f21fc3c7478d90fe1e323fac87f0fe91fbe44288068eaf22143ab47eb910a1fba3c5c8850f151dde44287768efb220c3be47b98fd61ee23c2c8810f091ff644087fc8f03222c3c047d791161f5a414c83f1051200641f880090d721b4435485590da21523ffc86d0ffd032e44b80ca8dab21e436a480d90f61b523c4c87d0da91e1643b86d48f0321d436a4435901a10d2065c7890195022e3c2808a8efb1df4045475f8f02022a001c75f00051d863b08002987b1cac31786a50d052f6e1ef8bda8eab11d43aa4b4f8dd62d3a5e7c043179d2a2e0058a8a947b1bbc51e458d87a61632030c04100c12d2e1eb8b4a8477011411d4237808a08da08ac043022908e602282388ce711ec339449788ea125a1f7c3cd07dd19c623d86708ceb11ec33a456188f215821f8c3cd07e1017e020805e880f011c203449588ea125224cc47509311a161ce8c3c87ff0f541ff4071809201c2037c04900dd12a623e84a8823b012c08e411f8096047a126c04d04991a06241868084970134125424f809a093a25dc3d9097510061ea84008d07120c34141f187b607c22cec3db0b3915a624085688acf12042b3440b87ae102a204c3d7081118d6241868480e7012403942b5856a18d2623c667188b16142e44c43842a266a620c3970e8a0f2261fc4ad021e138a3c1c783011530f638387388eaf1d5c0014c3b80c609ca61cc3e3083930de2a687388fb31fac3ec47d5912e1f52157c0bf055d30d62ca81fa8f0f225c3c342d385c20b4c04f4c3387ba130a618c6db0e6930be5e487108663012c0268330980326546004c2d8caa16fa615c55f0ab62b32614c4bf0985217e2018b748f531ea4045440f8ae6103c27047bf90be1efa3d4c77d11061ea2613c2150b7d3096330869e8fb71bdc388454b886e10fc2a5438b87161f6c045478390be1e0a5a9c67916a62fe2611c9990aaa268a610c6570d75307e30186790d7912fe36784bf0b513076241847f0bc12cae19a833302322caa60dc1170295306608284e2982f0db40828338872b0e541c9809e95ef0b8c57b4c158e6e1cd424186db0c660ccc122868098270e8c1d2809e982301a40614afb890611f435e481d903a2bec38b4c0f8e22303636584c298170b8c04f4c09895a1392603c48d0d4130162c885da96c7019c5b14c038b222fe2600c8b9013d18d631a828897ff12cc2a784e097fb1bdc39047f190fe1fc25fdc10509c91dce43f877297f319e42ed4bf7883213845fac8210ff120962ba87678ece20925f9c6e106212fc63778988911318243794765891a1d944444bef94c2221a5f6ca610f612fae37e8be98a6a1c42407c80f08691dbe3b78bbc97cf)) (q (ReplayFast.packedGroup 6 0x37a62dd85b908d213ec1ff4d778fc601746bb4de789ea26425dfc2fd177d37960fb827504f213bc05d806e9bc713642df4c21880a308252fcb7314be0eea6f0c82910ad377e5bb8c811555377630a86f297331f8c1d9426384c62e6409d4ddb842e081c4c7486f8af221bc3504dd99ad2375e10889529bab1ffc41d4c5f86860b1c62f4d939b261cc26e9ca5704c1374653085ca9b9f16442ef4dcd843e254a5d2cba507790d6e1ad89989b970174210435b984615d2011c02300ed0d5e37e896e82bb0d5c1ad815c9b930de46e3c1ab076d37161dc86a11b8721ac3f24bc981c614e45e48d389b8329a43874dbf922e36f61b489549b7714b40dc8dbb0d821b2437e899f091a17b42bc8835108220dc53087e914ce17241dc868d0e2d36ee0dc852d0e2229cc44688910686206441e84c30af20f741f1848d1452252c10c85ba9b730adc15c87329aef1e5409e4b57977a35dc46142e785ce2d5a6dbc3e30b0a1bac2028bdd15e6205440d8a610ffe171c345841895eb2bd42d24db585f20cca1c7c301071d2f662c68bd8830f05ac0b8818700ee1ddc3bf4bd98b96171c1158bd89b6706bc08781369b6308c45b985cd1b5f21543e340d181a2047a6d6c05301c204f26d5c6cd0e3d2d7e1ca8333066a09245af4da9896612d4527455d89ca139c25a8759101215743af4da7821a04243bc4da585e20bcc3ab4c218dda17c461086d10d9e2dcc6bb84e098431bb4118833d0b96216442b87cb10522dcc36984e085c30b842508c209b471c3437c86fb101d209641288c2958b2b1438b4da19b36262a6cfc3651229367638e8ab70d31366e1b189529b33077455dcabb0d352fd65fa841e9b2f0da448a4d958be21014375841d083e0f7424285b70d6a160c6c9c6610b8d364652a888f0e1d217e24685f90e1e363444686610ffa217c2ed4d8f8dce155438e4d8d8e1e2aec34c4d4f8c86353a656c6e710422acc2708cad0e39335e1a08c7e84b70be409d813d020a036419b8d69044e07f412d44bf8a5a1c4444688471032221c1f185f7171a36046bc84c30c92190436986c5096212fc4078cd704021d826a5c0e30a72352c69c4d8b912220f44468819110e20842568d5b190e0d944974d898bbe176c6c3c2b9049536162638d83902e04e26c0c3e30bee35fe2d286cf098535f62ca8a809af70d0c07181ad171135e625785271a921c426bbc8290f9135d62c885df0bb619fc125800903da35ce63e89d50b7535c655b869e95b72b6c2b94d47925203ec6a34d6f922603ec4404d6d81f620fa6b5c52d1a961c326b4c2f906212a961638aa49acf0d041a189709acb34e455f8d5c9ac70bfc17e88829ac3124c0db8ad09abf053c0d1816a9abb12340d78ad0959f1a8434d849309162b3a6a8c3430a5a35426adc52d095a1b9c2aa8bd709c6048c2ba4c7f87020bbc63f8aa31779356639f86f29aaf14b4246870d084235563fe888c9a9f0d0c6a74a738a5a29ca6a9c2ef07022dcc5518c769aa31bf40dc82c7158a1c426a7c6fd058e2da26a6ca670e21352e44688190995352644688190985348e4fc8d229a8f24a4077887c9a8b16445404d43837214b42bc84c3089a125a695cd211a55350629a89229a7f03ec07788a89a7b0bd42c487809a770bdc25887809a731bf45464d378b0e169269ac6cf0b9534ce33b87030e6134c640485890eb134be17a83509a5b0c7c1304d2b9a522b340d3837f076d34a615f837d0769349e2af8acc8f771eec3bf4b91908a294c1f682011721216e1778b728c97192c21a885a9a4b12bc2614d2391a6272c5664d21858a06d41de4d1f925634761b48968901724941b489628a7b202c29e4d1b872e0cd268cc36506c6244268bc92501de03ec4454d158a6e191c3864d1388ea11e42b94cfd85fe22021f7cce507dd337e2c48cfc996332c466f8acc939f257445789571599235e4fe89cf11ae2b32688c82109c9343e1918b15064934360da875e9a1716542de4d0980a608041314d0784c607841304cf599ea177266accb704c119166608cd50c8a1fba682c85d0ce912565d584949a0706e41db491b93ee246a680c49f0b0133fe163895499fb07fc2d34cfb81de03ec4c74cf980ae06d409e4cf783c208ea67ac22703fa0972635c6a118d6124c3bf4cf383660eda00fc25d003e0982678c963043e2872677c043008204ea676c47508f61a7a227c44f089a132a675c3d907b61b8a674c2c10d3e1a8415485a304b9339e23a84790aed3396029802b04c5115622a87ee99c7122c295857288ab131422a84c699c311342bc4cdf87a20f342634cdd857e0dc41da4cdb858a06d41dd4cd988f611e438e4cd783fe162425f878698d71a8434d848b18d5335666085ad07d21fba668c94119a1334e322880899a3002c00a801310e9333e1ba8c76999b199c6384ccb84a616a2664c10506da2aaa663c2f907860cca662c7af0475330e33386e50e39330631e85870b4d32fe55b869a9237002c48d4cbd86ea2e6a65dc8050ee932e64888cb512c532de11381050675316e4d68c5a996b12b46434c3d801630f2659c49f0d7d32c60218041027132be08487588a4314845664cad880632ae33085da99530df41bf875e994f094c1de4ca3892e20144084ba181c614bc6518ba0994b21143fd4ca38f26294c5c64ca18cce101437584ad1006) (ReplayFast.packedGroup 6 0x4c4122840a895712ac08a88f3117226344c9810501a6376c5df898f1ad2394400c80d901f6265c25d89150a0a14e40d684c5103e20643b687a7111a04d40b887110e2e028e051845d00ee1be465d41318dba045447982f9068624d419b8335048a0db44ce813113321cf43a389a3133e1bdc633889914ce077431d86431be2266a098c11511e60d0c49a82f9066e08f47288997066a0db425581b90a5a2dbc6b589a302621cec53a899f103e206470787e9111a38ec2bc4e51897237ac6ed8d689ad7045447981b905f20cdc122899d066a0db411384ab132a22e42968b6f13461cec609899f1ad6264430f806b1c1e15e4242842b07ba130c40f88190fd2223471dc3b90d2a1c5a707c83714a6321c6ddc91506d2254a6b5c99f097a12ac36e840d091a36ec5ec8e689aaf03646b44d2b8c860f8c2f98d6b0262355a669c9530c7617e42f6893519a62672656c6430be62f0a5f7c6f703ba1c4468a863f0a4e34aa556c3ab022a23cc1a182c7076a1f8c72887b503fa317a08ac4f90229217e02d84911cd2318c34f478f98ce2ab42e644118c862ecc5f781dc822b266427d86f109e626444cb852d095a04544c5873f0e92268c611899f0dee1b9c246857315b620d441b866714a626746f98591195904564cc84f3132e14b445c84fb081226443788121116e26344c98e670e76267c24684110d821b2437c86fb022a223441c88690e2e15cc2bc863b0c86191c2ab81bb1336203c4a98763137e105c4ce859118fa176c10a86611c1224d220bc5ed080a19a4707411593221234256852d062626344c98819153637cc5eb84c307ba0f7c404878f082e267420284e109ca155c0638114882f16442ef85b7048a18ec49a87170bf20b1c634888e8823264424684ad0a5a1c44443888d111e224441087fd103221ac41e8df317ae130c2bc80d907ba068442f80510822105c0a58e3b020a198460486eb180a267242fc48d1cd226742c885df0b6e091431d885f126939a62f68405083d399e25689990a5a268c61186f70dce1c44443888d1122208440c8e65907a103c2614e618bca180430385fd0c12267c4c8899b126a123432182c71cc22f0a731c70d157e15ca730c6430dee268c39f898b058e1a844338a670e2e365e4a985351b2d1d9e3b384e09763179c37286671761311e2f38c4697671b9c3338bb29cbf190c4cd4c7583720b1c63a4e5d9ad207f42d38e5b90921c5a72cc4f30de618345204e53846225bc1178227080a1bac2b58e5713160be4199836d072e268c6118e5317f9395e02e85f1080a1bac45b898d13260d0c0dc813b0f221e4c3cb882114c2299c3ff8bff09ca139c20f86cb0d9e155c2b68487091e171c56686250e1939562aa85570719394e54e84e69bdb37b46b44e518fca21ac3f08a670fbe2acc4c582c70d0e22dc4c689930e321bdc0ee87510e2218ec22d863f0c86266c63e899d0bde1b943338c670d3e1c741be837f0a0e2b342488de69c9f31f44cd4e4d8c1a2b4a567c1dd06f629c23d5cac50e2e0b1c16582c31126080c3f487ab1b921df22b8c4131bcd1426163869b0cd21a842c28b4d091615c44218847104214222b8c8b7132616942d3895303fa00ac6b480d906d224540d985350e2e224c3f487a7030e0ee2284c6a10dd622dc4c689930fc6223438b870f0ada14242b886cb09c62b3c0c583b89c9313ec4ca88b91c92073c17c8af89c971b243884e499322101437585e509f213cc3788999132e12342968bd9083e01440a580d91bfe15346118397186330c419a4bd9932e14b42568991080a1bac2f288b7131a264c3fc87fb104229845298c0917fe29045eb84c30c2a031c1ef802917b224d2723c3e31c8b13ac4cb4e439bc2139a720c48d0aed1c8e3918ab71c1131ae63386c90b8d1bfe3f1883910d2226c1dd8723166206ac0dd866b0cca1bfc5668c6b189e116c2b94e1b8f921f14414889b1c352a7e199833706da041454f87229c7f31f470bce170b6d35c62f985911335338e1be866b058635c4391452b8a560f7c6718abd957a130a5e6c2ed179938f625684e09c771a7c163893507ba0f8c4cd86990c76309c4a94c439886254a71cc4190b8e38de53087f899a7085463e463d8c7a334a565cacb108138d60dd83bc9c671fa41da4e3183fa0144717c2bd04e538b64d186671332308c5a88405113e2274414885509c238ae36785c69c53165c3714c4f8926313a713c10f1c4b2ef436984e29c471614710ca610b8d387e30685b708be387635f86b5056218d270dc4e30d962cc270ccdb9074d385e01d83fe9c0b17a42c28e049c2b187c3794e1389f623cc27788c3132d384620285c69c1f213c34f4e0d8e621ccc2a6836d0aee2b0c1dd4e0b8a9a1cc2704c48d0bf21a7a703cacb10e1096e1a181b9058e123402e86a110e21db43dc825a956306e4558484f909e171a702c823104e21143ff88550b52107412b85ca9c07171c42b88531052226c2708e018d96363a6ffc4ad098a13846feca5310452f762f48bdc9bf72c042614bdd880a1bac256858507c62f742d288431096208440084e5083a049427c88f29bf303641884df7835a13146fac817026d37ce25684bd148137c630a82190b7137be163837b0f6e2d726f6c0f501d6263a6f5c0f10202263a4e8c98b068606b44e88aa490df14bc24681b310dd))) (q (q (ReplayFast.packedGroup 6 0x1ffc42a85cb0b9a160c364858b17ba267c3068d590b6e308c31d84e10e1a30c6533882297bb10142468b750cd2016c46687678ece15ca466c5570a9e2b32284c4ad13321014051896f0dde22dc4c68993102a206c4108a610ffe13945ff811116d6267c24688cd08310d6e2cf85851be60a9e2e5825b90aa206a051cda10146096c564899b0de618044ce85850c32264452c89350bca0be418988b7132614244cb84f309d623cc4cc805d0686101437581b912a60da448a853506b61c645ee85cb10b2215c3f482a7107a34841db82bf1caa15d25eec2271ca6041419b45098146096c564899b0de618044ce85850c32264452c89350bca22dc4c6899307c6142447984f9133212b420286eb0a5a396470284bf1cce205427086f514c227462a68d928a13028c12d8ac913361bcc30c899107c618044ce85850bca142440f884d15e616a406c81fd1ad11426051825b14b224d4379861913221db46bd8dba84b7028c37985e5133e2f7449a8cfb04b6264427a84ef0c26181c4cc89971336267429685851cba036453a881b10d6366c284898a84b7267c4e8825b13352c065808af284b7368467d8c3111e62f7449a80a30de6179412d8343133239bc275884d1126265c38783e30d9216924e8cdcd133e2f7449a8c3111e601744a98d6901b230c44798bdd126a0da41b189d1122933ee61888f317ba24d405186f30c86366c4a9899b13160da410f8613068624546b48991154a06b406c8d769863028c37985e509e613ec27c899713222664256848d071a266c563899d080a2f6420c83dd186218ec4a9821f1a1637b2618c0a309f2266427d899109e6265c256838d13362b1c4ce8bdd126a1bcc2f28c31028203cc724891513160b1c4374c3189f2266427d899109e6265c256838d133637346b44bef8a5a37ca5eec0a311122674379861f132237744cd86430bca2f744cb8ae9108e2234425876b108620841f182f915e603646b48269066e1c3c08286c10d9610142724bdd89e6376445c8deb01e22efa5e0ce5713390a9e3f487b9054d2e0632186a096ab1b6c3818705066a0ccc2b3811d0e6e00442ea824d0c361a020cac191032a30c2556c7ff1cd129065e08716871b0f8c2f9840d0c86167c25e852d1482206c40c8a55111a1694364870c854f098469083bd076a0a9c0d3838c882329845c083368727187c304899117ba267208ac73d1345028e1c989991bce0e4c4cc8747133e1cf44d188b9081a102405189351cf604542f685f3133a266c2c88b54822b0e4c4cc873d13461d1c4cf80a3126a39ec45c840d081239e44cb86e70dee26545508ddb133a089c11e8667080a10442e6899b10a208645338d690e2233ec29c8914814739e44cb839313321d2c4c58747133e1cf44d180a3022a23cc45b898d13260b1c2fc805d155a0db417c8c9f0666224c1138dd317dd39ee2f286090c2a2674208899a9cf30e4c738c4eb133139be163805d193d39b60718d9e87270e4c6d04e4f86fa0dfc5664d978bde19a434f43939b2e045447981b91cf2028c18988b7131a264c736899f1ce21c4438b86c10d961bec1c98835108220843f483bd059626fc737810d09c50e4e73887110d921b0438b8e6d133e045447981b90726089c0518313116e264c2bc857509261a4c34586951cde1f7c3f187e514c21ed443585c9133a091472789349ce339b44cf811511e606e4051889311221fa441e83bd059639c273cc56b022a23cc2988e6d133e191c2458717112220f42b98579184606e439f898a9ceb18fc73a4e77858626fc5668e758df21c3a737c3b71cde0ef2739c73f1346308c37b86670e3939c6736899f014604544798313116e264c0dc83b7077a15d4737c2c31ca9393e34d825d0c76190c716c1fd1c9d3276335866515992f86256852d17c10e4e7168393132e14b464e8e6d8ad6045447987490e76262c4d18c23037239ae37b8ac195821c4264ecc9d198e262a64ec99f12a638b41c98997095a376c49a80a3022a23cc0dc82c7077a1f841b48a53193938b67168da09cc32acc5fe4e2d8bca376c49a80a3022a23cc0dc8e61133a38b44c886190c26267c4cd82c70c86381c2844e2d9cc22674375811511e606e42f28ddb126a15ac05188b7131a264c02e8405182e200c41588931142107c5ba8bff091e121c4cf873b0c1a268c611899b17fa07741be837f0c822b3260bc7e90eda0edc60b813a872722e4277899108120be46ed8935022a23cc02e856b01460ccc19b836d020a39ac4c5873f0e920e4c4d1899f0dce17e4716899d0bbe17842cb86829cd706e4728c3b716f204ea1adc9a30dee0d6c71dcabf0e21383e016803704f137c6018803b04f1376e17c8ddb066d028e0518da0826306bc54440a3822a23cc1d58343126a0be409880a3066e0cd411e82411be20db46b480d91bd633ec4cb891506d614e40d68a75103e20643f487a7111a0ee40b887110e2e0af403a86f50c761b8c14e86370519028e08a88f3068624d44c68993020a376c11e8245133a1bac6f88d6901b237ac67d80cd132e24540818539035a006453a8815103e2064410876d0f4e22345a3813502d605c438887170a1e028a6f8c11511e60d0c6ebcdd71269376e08a82f911721f040668dd89ad718242f04cbb8e5612ae15d83a88263045447982f9068624d445c84ab066e) (ReplayFast.packedGroup 6 0x160c33083e3063f190c57a431b84c22b5419440cb86b60174051896f116e26344c9837706f60de4696880310e2032c42e877f09221a8434f841f0c7e101433a40cb9326263445b80a312de0d6c02e8d2d103e15c41a080cb04c21ec452e81571b4a0c6c377832686370d6c051810f12dd055e1ad80e507ca2bca065c79d1326263445b80a312de0d6c02e8d2d103e200c1bd89a306f212f4206834104a208c4114831f0636267449d81390f221e5c3b48c5f01961d5c1008ce5133610742018d74819712c406584c50a1614e40ab4d2d86f20ddc1a0876d0f722c541308d07036a0c7c3bf8c63827224ee06e80e50ead15c61ad80a312de0d0445b898d132617942b8899d0c0e17f430089911336267c02e8643058e24ec1bb837917de2664275899707c6318c24484910efe34b43b687b904c2341c684831f0eae037409c4d2d87c6207c4268d811a6e33362938acc962b0d0458a4c638d42318c2104bef858e01741a081b9091a1a844388b158eda1ee4696813a927715c44ce8601133e0b1c2fe899b0c860d6c303899100ba1794051896f068222dc4c6899317de09846838d0912a633343f087e30fca299c3ca886b0d42124458a8369122a06b449d813301b61d62666c35b0ae22674300899f014625bc163834107692fbe2b8899d0c02267c163835b014625bc1a087b5150b1f8c1da45718bca0d6c051896f068222dc4c689930dda08c42b8899f0c3218344c8899b00ba297c54287e90f961ee466d83230652097c13082f105e6042c10082bf0ef12a162f28571133e18644c8860d13361614051896f04621bb45424a5f8b0a0d6c02e80a312de08c437688b7131a264c52f8a8590b22eda52fc37906ee0d043e587b904be098410081ff058a2f3c3bf8da5064d15c6051896f04621bb42f2835b06820b1c2b8899100ba09843d88a5d14be1b44087832694bf0d6c051896f06820b1c2f282310ae2264402e82610f6229843768bb68ae3028c4b782310dda0d6c1a086131336190c2b887c7111e043c19386cd0e1d15c6051896f0ae20de41bb86131336161432182c7046217941ad8341116e26344c9876914aa21ac5f782610b4a1a8437c86fb00ae113456645718c26266c2c28643058e028c4b782310dda17941ad8341150a1b345b98a5f0f8e06e43b4885510d6266413085cb0ae21a82542c0a312de08c4376835b06822a145f7c6131336161432182c7014625bc11886ed0bca0d6c1a0876910aa21ac13085cb0d4215c45b4899897bb148c38b450994ce1c3a1c6cab31b1d0d6e1ad899109f623ca1adc8f30a1224d45f78bdd06b62674304838d158e16442798e49132e1cec29684ad133e086472c85bb0e2e0f746a4435b9bda10141ad8615014625bc376856b116e264c29684ad1b9a267c2f68ccd1c6a302418c8d770e221b242e586f31c6e37ba71ac823104e294c53387ff1c6933364d18c230dee33326e6c6150ad637326f9c73b0de50d6e051896f0dda10344cd85e9080a13cc4cb852d1be60d6c40a83191bd720846044bef91e6142449a8deb17dd36ee2d28ca5083133ee37d8bff18621c425f7ce4909f22664669899f17de3682669c73b14b12fbe5f78e49014625bc45b898d132637246dd837719f60ef41658cd31caa1c3c38b86fb0a6239da67dc0a312de0ddc24688b7131a264c1d781bb19a6179472a8cfa99a7123473a88b7131a264c37984f31bde265c3fe852d107215cc38b864711992fbe724840d014625bc45b898d1326223444788910ffa2064435883d17de1cf439d8999133e12346698dbb06ee13cc7338997075e06ec29684ad1cbe15cc26186f907be2332733c4f315a2265a72fc48d081a028c4b788b9116e26344c98cfb195a1a742f285ed133619844ce85910812176a6ddc3b7036636ea72cc63b0c86254c4cd82110b71395630d86151cbe267a724c4f909e6399c4cb4deb91e6142449a87df0fc21f8c5598a5314ce1ff46d08deb014625bc71a89a306f639245fe4e538c12186c4ce8667133d392627c8c229c6b10346f78bef9bba2fba6f7c73d0e7626644cf848d19a61c5c2968ded89e6265a669c63b0c86266c10c861519a616fc63e83dd133a101420c4deb81461bbc4b74bef89f213cc4cc8bef132d379e37d87109bb71c44387845b0a4620226ecc7e114ce1f7c55986f717fa1c7c0ee87110a0e189422d880e99f71a845208bc310e2148c29886f90fd233ea284c50911e533ee1da83bd1b920ddc0dd8acc8a13094420680a311721024284899d19f60e364cd84f909e626644cb84ad071a267c3008dcd8de61cec7334cfb8bfa16442ef8d8909e600240f689d88a13028c4b786ef116e26344c982310be21014284898b067a33ec27c899909e6265c2568d770e222cf436486f90df6172c42c88510fd21f2c5298dc916e6130c1bb83df159a364e1628e349aef12b420286ef110e22344108a61103213945ff85cb098604441f283df0b1933ee27989970a5a2f7627c89988f1f199c3c74bd987c62fda5b6c37b067a37bc33382c716d92dd653085cc823f067408f450989f226642798997095a17c420680a312de1bbc11884050a5a0d6c4cd850917ae036426183df07ba2f74413883b09c2139461181051ab22dac4cf8bd9091a2dd456880510342052a5eec999080a17c4051896f04621bbc45b898d1326)) (q (ReplayFast.packedGroup 6 0x55e738899682171de44c584ef06b6028c4b7810f0dde032c49a899102161cfc6698d591112267c72a899d091a101473487f910061fec410876d14ce139c09d856f0e2d042e15e856b06b6264445c8409014625bc08786ef0216032c49a8121116e26344c989a31846055c15187eb133a18244448749133e1a4c3fb84e30da60c9c113827504f6177c6b5802f0b2e1a0c048806e8fef1bdc4118a9b14ce226c0ee868d1b1d1fae37b840509ce20ac4118a9b0eda299c44d813b0e22363c0db85230a6219b4566477989de26440d4c35b0372042c0658935014625bc45b898d1326043c09d87930f2a299c3f18839076e0ddc1bd89a319a6267c1658e410352153c0c141a98e1e1c5c73a86fb0a622b320d1c2cb0307191c4df411599a6267a085c0cb126a028c4b781830da61bbc1ad810b035226640d1813b09d613d43c889971322208425884e3133a157c08a8888835306a42ab8c8b0275068e1ad81a70346367c4c54183814625bc1ad810b031e1e440c1813b035206144cc8b571c89060e051896f06b6042c0c1813a831f028c4b786ef06b6042c065893514ba20845de83790712063c4c589a30e7e384c4c88889133a101427346d1845a08a43bc46938dee1f243e28b7d105220f444d813b09c6363c0db84b30cca327462785310ae515c641084e68a1b028c4b786ed0e9639ca065c95301960d8c4c543ef8dda043c20283ef09ca1b4c36783271b5e172a1f7c6ed1056209c3e58855064e1b442e542638c022b62065c0cb1322098c277899684c7028c4b786ef116e264c051896f04c60de41bb850d0ec61fdc4c6835b0196264427a899903721dfc2b883ef0a5a0d040878327046208a4203893b181237f453a450d86b6015c05180cb132225bc27a899903720d04087813b0f2a1f8c69043ef86b6028c065899112de098c27a899903720de41bb8341116e26344c987c916fa0fbc02b8423821e04ea1f7c1b90a5a1f2441e85790bb21f1c3b487c314ce294c3bf87630fd6204c21182c70916368c321863f0d261fbc1f7850d0985108e0dc852d0f9220f42bc87c314ce294c6a184970d9611443864263819626441ad80a312de0d042118263134515c61a086d305e2369449d8053152a2f5a211cad5133e2a5c4cb88b90ae2100c065899106b6028c4b784f50e7626642058423183e1bbc08782bd1476302256aca97132e15c420180cb13220d6c051896f058e13d44cc8ab10fbe20842568a3e952f032c277899094772ac43f4882a8bb306e429685748ae3032c4c8835b014625bc1a088b7132615c43e187c914ba294c414883d0fbe336c27a899915620b1c15f84ef132e12b44618d430aae2eaa2b8c5d91346028c4b7835b021e1bbc2b88341116e26344c98bbd0652089c118822d133a177c2f085910cc219e44cd899f0c8617d4163869b10e21fa43dc8cdb077634240d38da50efd1766051835b019626444b7834104c713d40abc6f70e32028c4b7835b021e1bbc4cc8c231662228444f87cb10523892065c57106b6028c4b783411172103402e80cb058e0afc4cf8409021e2a5c57a89a30dee094c4cc874702ad094e0dc8b3102761db445041578ae2032c15f82c7133e103445c8409152e2bd44d186f7014625bc1ad810f0dde0d0456a899d04a6176c2ef8661044e055a129c0a306b615c44b78341081a032c163899f057e22e42048a9715aa2674131899b0bee2bd44d186f7021e1bbc2c185d90bc2198438f88a11132227c3e5884510520ca451d82531846391c2d445d9857a089c2ec83290d6e1f0c31d8b5394ce077257ac25101461cec56a899d15b319e45a98bf90bc2166415b824a95ab0d6c051896f021e1bbc1a082311cae0ca44cc87c909d620a42588996952f0d6c051896f021e1bbc163899f00ba0d041b6837b075e268c09d873b0f222d4c52e8821133a08c4202832714bf1b4c272479d8e422b642ba431b8c8207fc52740cb86b610342b880a312de0d0406585f90be217dc4cf899d1336098e2c8835b014625bc45c84090dde043c60185df0bb6268c11386610dee0dec0abc71f15460ca2065c40d0ae20d6c051896f1172032c4cf815706da0ddc1bd89a30e76098c27584091332043c5a98bc084c70944051896f02ae0dec4d1857106b6032c4cf805d081a22e445b898d1326265c69688031056098c4cd831b133a12c6376810f080a302218dc4091ae9098e051896f06f6268c2b8835b0e760db402e8a5f07c6267420e840316a5055e065899f06b601742068571014625bc1a088b908121bbc087831b044e08c44ce85e10cc219e44d186f7152d032e1ad805d014625bc1a080cb132e055c1bb84eb133206e45f7810f1cae18ec32182631c5a26720abc0a312de1bbc051835b12de0d042b8805d081a22e4204810f0636055c113823110e226742ef85e10b2219844cd86430d35055e1a08e3281970d6c02e8571014625bc1a0898d1326032c25889a30dee1ba43ce826106361ec43d987b514ba2acc52987e306461c7c0ab8cdb05e219ac5e7479d814625bc37486f706b601741138231133a1e7431d86431336254c10f8c7c8f3b19d433085e10bba100c2c1859113360f8c20e8ca50b4919d665f871e8a17226442285a4896312f41ad805d081a028c4b7834104a222e420486ef021e0c6c1138231133a35d42ef85e11336) (ReplayFast.packedGroup 6 0x18242eb878d0cea1abc13d47eb8a6a2b023dec6f717d11eae182833305761cac19b80d30f1a2d64341478d8dbe165c199872b0d051e2e2c8821b04120f5c2ef4675809209143048c1d1ad6177c36b86df0b320cdc1998ceb03360aec031809e87330e6412282f9066e012c30487c109f6051c2048b1b0bbe085c10386d719d50e6612282f906660cdc0cd804b0c12222460e80cd1ad2331c108878b0cea09ec3c68d6b073232ea3c6c42508110e66304824505f20cdc0258c1d1112331c19980cd1ad208443c5867504f6066c1cc809f00d610246b58aa10cc21d1c488896d05f20ccc1b686f718f61bdc44c8a670e2214d44b1478b873a0daa33ac2f9048a0ccc19b819b05ce22243048aa10812171627a87508b87248461e458f957a15ca2b7c6f70dce190c2f986750cca19ac3878cad110e12242488ab318561c82299c4050dce155470186c90d9e31c2286cb73177a241a20acbd10e19104e37c86410e1d0fc626386cf0b490e4e11382728717161c698437985c60b541ca809f06b7046419c418f8a52379a0abc7af0ebd049615282a10b91042e2fd8d44804300841f840e98cf21cc40cf8732819700744d040a394ce294c26186cb0e290076051896f06b6007419f8da0815b0c44016806e803b02b437880ad02160144065893501d200744c58749133e190c4a9899b05b22ca200ec0e9015a007437b810b06b6028c4b788b7131a264c1bd81250fbe221c5ae8d0316920edc388899902ae069c22d85270e8e39dc4cf4125803a028c4b7837b02160144065893514ba049411382790196375a092c0a312de00743748a7d06b503a6051896f003a1ba437b810b00a2032c49a835b0e1e221c52e80e9057a09ec113812513160dec567812906510496056801d0dee1c3c443874b1332007437b871906b6028c4b78c23021e1712074c0ad003a1bdc3878891107a223c435888d1032224c3f48887156620841ad80a312de2d744c5874b0e9226644cf850d1ab6265a056c0cb126a007437b80a312de02b44c5837b0dd203a4559871f1ca61bca074c01d014625bc056898b06f6042c02880cb126a0d6c3ef8815110e2d7468183b701d20af44cc8157025a09f427a8af313220f8c62140ad803a042c02880cb126a02b444380e91612254a074c6f7019624d472a870e815b032c49a8889133a007437b810b14c21bcc2f2861b0c2a395430f8e53133e266c4c88bb10826363200ec9a3019624d400e898b0e7e02b466986f31112267c2f286151caa187c4ce899b132203a44cb856f0fd60f8c58040e9814625bc376835b09d626640878405091a2f0c35086cb1a222192056c9a3003a032c49a89a313161cfc3798615133622244ce8585014625bc376861f132239542f282bd021601441ad810f07de1014113827303fa169c421882114be297408580ab06b6028c4b788b71326063c5de82a3071500761c980ad057a042c02880cb126a0d6c051896f116e264c0dc801d05e2334c4cf895304220da413e89150bca185472a861f0a6a266c4c88bdf00aa1eaa00ec993131a22dc051896f019602b408580ab06b606e407482bd00a224d400e812506ee0de408a877f112622443bb87a7107a334c4cf895304220da413e89150c3e14d44c8817100aa14cc03b412586b6028c5de896e81d31f0c52e8a670fbe04541db401d821600741ad81b9015a02ac06580a312de22dc4c98415110e224c44887e9107a37241db83770ec61dfc3af877d00c21ebc3de80e90af2123416640e98f160d6c0858125003a032c051896f131a264c29685350a4614c440786f90dde0c9c2c784b501d1163e37788210f0e28fc2e1858f047110561ad810b0156032c051896f116e26344c98bbd022b0ddc1bc877d0f7a045429185311cee0b3208ac77d0f7a1c4438b86fb03060b32056c10b01960d6c051896f13261fdc3ef87e10fce29745298a67107a22e44cc81b9022a265c29681a90e222cf42bc80e5024a1b043658325015a130c1bb8379082a018208ac8b913320d6c0dc87f70fce20f43f187950fc2299c3ef882114ba042c0658935014625bc45b898d132612f42778991021e28f402c8055026e04540dc8e75091a39042bc854f0a6a14c44048acd0f1a0ddc5de82f301d11fde1ad8c9b072722e44cc410b814625bc1ad810f0fee26fc09c8e45014625bc37787f71b36262c085835b116e26344c980dd01ca0e4c4d1837b076a37643ef876114ba0bc45de49bf8fee366c4c5810b014625bc3ca87e3076a0dec4d188b989d60e4c4cb47f79b36262c085835b014625bc4cc81b9077a108e3f18795084517163748a5d10422acc27184e71b1e1b4c2018661064e089c2e285e11339143645c80cb126a1d2c4cc86f70a1a363c4ce86611ca613bc4c88409091a176c6b886a08fd7032c49a85e50c12395430f899d15d226423bcc84903b906a65338a530a5a2c345eb410b82160d6c051896f021e06a44c5856f1b0615bc53a85391b3d15be736835a83530d6c051896f021e254c0d48369122a06b47284393819624d439e86f30c2a39541c9899a8353254c085835b014625bc08782bd019624d41d7837b0276268c3c8879314ba208453382110ade264425881a9133a2664349c73d111115be0658935014625bc1ad810f0dde187c27a82751332089c2968b3d064d042e4cb810b1ce1)))) (q (q (q (ReplayFast.packedGroup 6 0x1f845338ca319730074652c35d12c1328e5f58c3d9692248a5d5c4ef07322d261b4896096132d245d584ad067e0eb46518643194a08441ae8c3d1611329619f895112ca086461e4ca3895a20740fa833f1756187c3798b490a5a06e439e84ad0e2e224c44688910fd2206441e83b909862b441b683dd090a328c00e86fd194a084451d8b00994b0cfc5d5861f1692254445882f9187a0ccc1228267081610aa651c35d06be32e25a4cbab0c3e1bcc39e84ad169120760718539103a1312645c0e318bf14e46174b4992c6202c1ae8b48988714e44054bab875a0eac59ac6870c3e0f0a212c87901de249a1d6c61f0de610946278c490dce2ec42aa8bab0e9223d409584ef166904ae25683ad025e04ac6218bd6975710946248bb1189e1bdc38c89090ea231ec1ac801d09de285c5d58a3b07022612212c42518be242451b833f0e7a26142778a21142e30f463dc21112d130f617c8a3b1ad21b0437e8c3d003a15341ce868506ba2aac19980cd047a065c15a897498bf10941d5840d09ea334c4868b59141a277c51281b909de286c256852d174e28ec6b486fd0df21bec06c801d03522f5c1af8837103e24bc2bc87a702e2114c0538ca2953f0d7c00e4425953e300c19f84f512fe10941088962980713d44814a9f8dce15546018c3d07622a7a61ec1b90759300e1cd833f187a10943464b51862203fc3888ad98a6a23aa54fc6f7147623c41bd8b6e94772f046b4468d89de25f21d6c52d0759109637b8d6909de13d406c842511aa28442568c2f0a72249468b80ef177d109606c86f7037215545f082cf0fd6248a167c8d101de2efc69f41f583ea1a3470a8c03084a0844167896d0f7f334c4b443ad8aea20d441b882114a62d1c0938a74859f08444b4861f057a2b6410882f909de13d44b18217040e0c4c128874914760db415183ad15560ccc1a28c1f135a046c12087d1013e1efc05082ce94772eac4b04675895a1bac2aa86750cce089c54f4425857a38546018687084a13d40fa8211043213bc0fe896512ce1a54423888d0c861c5c4b1852d12c11de632187790d2919d633386e7134228ec429810511360cd41b68b50884b187c122827b084a17843d58674989f2a8c4dd873b136d31263a3874b136d310e6fe8b469807300c0fa8c3d8422308e2778960983f21fc3a48016980707d470a868d09ea12b4601897f067e26c460cc36506b22d244924c0384222c345f7c955179f0cfc4a84b5993760cfc4c44b0d8a5a12b439f8d8b0fb62d6256cc049009a09ea56ac21112a11c4e10889548d2f153460c46958c8616142f385a68d1b07d41d8c21111dd07d630f86f303ea1c4c48484ef09ea240448183b10e7e243437b85550a5a1a546c786910d1a398a34ac899113e299c41e870d0d2a15ca1d8c1f509ea240c27789010c3e0af413e84290e26019c13a822711ea0ec44778697120e08fc44282ff06ba2b54188499181b22a5a34bc9090dd614b434b89050c861c5c443889114c220f44d0869115a11a5e29685bb0b7e160c31d8717110e2244530883d15a21a5c34885c88e2707d427a890314b21cec3a4890d11ea0eb45b7839b89de24020fac1f509de187c15e827d00ce09d402689910de613d43898aa315b21cec5078a1b144a26ec19f8989047a09046b48877013e03640668be115561bf41cd801c95b301344db8a07146e0cfc4c2823d0482304c55580170236027a551c73f0e9228da389c61f0de60af413e84f503ea13bc0338275009a089c4c88ad9166a1bdc5d88b0d06b21d2400e8a0715461c4a586cb0d06222f0606c8be08e27261411e82410e26005a5d8c9b10e9228825d5c6e70dee15542968b310f3a22640978a76966b26bc3a48a1695b30eb41d8833f15b2007417d831106be040c0668b350dee2dbc57a4b35809a27ec4bf8241166a2aaa57ac6e71422248c2aa85350f392b66373870115b225f4508823d1ad215543ce88a901de350256cc4ad16de25fc5e4823d1a2e35a20fac61f0d0e2b6438c81f507851716297879c8787171437941f595b213bc30f82bd04fa019c13a82270de60d643a58429084a00740fa831106c60d941e181030022033455589510dee1b9c08789bf15461f0c5088d1714ce34e2551c6e7021e0e044df8aa3166107d638c8687009a089c36f82f903ea0bfc2dd888b088a21e44408c730dce043c51d887c8e270c141ca871295b3385456c8af509de2df650d84ad16b30d941ac892f16932f2400e4af58d0e171256cc61f057a09f4033827513221cf439f84ef15b22bd44d789b1161a0c4406c8b2997c21bf400e8b1b86ba2552586c1f505fe21fa57ac33f15ea25f44a884ad06ba2c2600e8bc916030da44894af5809a08f41208c131ad2027c555811b02060da44364ad9890612044fb89ad13f60cfc4bd8d690d0a2b5606c801d152f1bf45f047138e26027a54ac48309021cc253ec62f0c6928fe1b189629477155433389a110ae214c414889b1c02138a4dfc2ef07020caa4d0c5850bce1722389c11b0669060e165816b0e26054c0c1499f86ba25424cdc8ef06ba00724c9c61f00da09f24c8c61f131b01ac13e492183720d0c5c44197832e047248ac2ef16e62d6c38848b98606091c19b48b78dee1b9433381dd1b32221c1d68c488fef14e453a478d86060f5a357c275017609e22ebc889048a) (ReplayFast.packedGroup 6 0x12c0268338832b0e5c2be8c1509021bcc0ca826d0afb026457f8c03060a0472136c397182a12042be8565181631020cac19505c609b404f819d067106561cb86f3079206545aa83970792065460a8889160a1a042238566997f14e440e86cb19571c544468819108e35fa427c84f0d31303e3998731033e159a097c12b14b224246ee89050c86222448385850de6179403388fb025e240c24686eb080a049438786f50d961bf400e8c0f0e6a1ccc2a6866109c237842e34c0f825637744828391181e23d2092c6430b0a221c446888f14c21ff4423886b0b96107c34a86a1044e38c2054c4050dd612345208717110e22344488a610ffa20f42e38125083e15e42b986630152233263dc52d1cb62ba2097c6430b0a23dc45188fd09d624041f18ae9095a1bac20288431096211c6dd882114c21dac44684890922139427085c7098639d40c68669199904ae033873f0e761cf409788fb11ea24244818c0f120a07d430a8219091a14d40d98abf0c7631f40958906981f019c47d848d0c862afc0fac1f511d52fce25c8bf316df081c10b83d8957f14d40d98abe961b294c5338c0e825717b42468579106e20e42028a670ffa1c5c20c83dd02552c260fe8af495a7190c3e0822715a103f65b083fd01fa164c2a3854100152b463758585161a172c0828851066a299c1ce80b7816e1c3a389c04b009a0cda20ac48d198d0ad637e8c7a825f1bc439e873f00ce2dbc3898b83197e2b4c4d8848d117a019c20a83110dbe0bfc17e82fb10fe007437e812f135e2d8420489b30c8617cc5848d8d195626d2097c31105f6007437e86df091a14b469582b51366223444885bb103220f41ee8ad1025e132a20ac48d01b233944d78415106e35746df4ce5820203c407f84d910fe245c6f28cc70b76190c4d94ad3867e25fc24681b9179e2604051831101b233944be810101e21364569888099cb06e456881a9106d028e36f82ff05fa16ec2dc888107ba0ff431d897d0a5a2b440518836979f190c246833f198e244c1b48bce99b70bfc0778310998f06bc29a8abf8af22afc38b4cbf84222fba5c1c9a9067e25da389c2f9170607f41038217043208446638337009621b406984090e2632fa663c73d09fe081c10b821110da12e412282110432081c0fe8cbf98f6328e17c86f50dfa1b8c00e859d073a18dc555819712e931ee4b28af512cd2e0e17c8c030e761cfc1888b83194631ec08084d9197e089c026823d19d60f6c43e883f0e5216ec20285ed155621e40828b0c997f1f040248278994709141cc8369183131ee39e84fe983309d435782ea980709041d1833297071cf407884fe96df1cf439d871900ce313c19f898505f22dbc5148219062213fc5bec8e101e204045df801696df1cec4f788e10e7a28845b78a1708121c4c51785850bd21bac2028b7d044e172c4288a6717062eae1ae8968970700745f58d1e96fb1cec17c88e10f8203c463d831096df1cf425e84fe969b17a42c283e31032211c5c685a9166b0364594c1fd06211fc620285ed091a214442b8a6710021c3c73a8ddb1cd2106432387f100412c6637586c90d96172c6f084e4961b1bac32185850b96214442b8a6710521c3c36584e4961317b45e1870f057a223413e87fd00a239a257ac6431b221a523e8c275005e09ea389c73b048a17842ef87ab0cfe175a20ac52d14a6299c5c684cb082a26cc1ee863b0b7e08544aa468d842609f2345c303170503f65b080fd0cdf1b7426d43f59a6a13921d6c245066d065e067819687370ccc19b819b19750e16372837d0cde1c7a1c1c11b16390d1610d827c825718ec32188ef184e2412033c12b00ce300a18bc21907e9019e0958067121a0eb41cd85550dce0d1454d8b47020a2dbc1b68317155623c21a2c52d0aaa1bdc446883911361c342b9868b1b1d019e09583ad0d0e187c6ac84ef0de6240439e89030a5a0ec40338819111a1c4437e899a856b0c4417d8711016f1bf400e40678a5a12b430f8bd7098603641ee831105fe0bf44428067007a09e413e8293016e0ab417541f586d223ba095c1f5025613bc27a8345056a26bc4d88b2901b21c4c6b443458c3e0eb43438719078609440fa812b06260d143e8861f09ea1bcc27783ad06ca0d641cc801d0e021a3458689f5119e28544918af50dce1554333853507060e1456d84930f051a365088925095a322a095c12b03ea187c27782b5135e26ec379873d13622ca40718dbe856b187c6ac8b7c82570ad427a86e712fe04ac34642b58dee0eb415a8b0906b200741c084f509de0d9457ac923142206bc57a4b098e322cd215ac719075a1a1c30f83c309ea0ad42568c1893430074271c35d12c50ad6374812b8aaa04aa0fac3ad03ea0cfc58482b4859f190c6cc42b589de25f427a8a110372187c37984f507561a1c3a884ef175628543758a1105f2233c4fa89c719460db419a8333020a089c11e82411632284c32185850bce32fc15a81fd042e1a544548843108e03344108a61111a21a472e89a11cea1c3c5a6853105561b2c46684e2856b35a416780cd06d604740cb870712ea067415a8738997f233c4fa821106ba0da46b4801d1246036406686fd06e214d45f588a91786224c00c849309161e9c0c34b198c3e08646b480cd115204740338039011e09f458c85be994713d42778a110772)) (q (ReplayFast.packedGroup 6 0x2b525c1c2e313192d8e1098c3a9637185c5b14ad58bfe373a55cc48d0dee190c2aa8e629507160c3678a830b751f0638987c0912f16442ed8c73087a18bc71f4409809e10221d8c6af00de09e2031c2e300c609f2195c8970bb5049e056812500ce2e0c5ac83b10656222455c8ddd025e049c3848ccc824f17b43728bb3080a2fbc1f181268e1317b4333853286571c7405680670e12002410b832b025e185401683110dbe16ec545803107f609f420482ad049e176c2dc89d5852a18bc32e402d801200b4707803904fa16ec1568591049d0cae38480ad076204945ac806717061c7458d801d13aa18245ac8b8307622c6c00e87010be6190c3cd8751110e22342758ad514ba211c663840912e20f8c373810f07020bbc2d2832b0b06089c2ef4b1b8be6085c17d831106be04045db8cc70dee190c3cd8d2b1119275655c8067170602b41d885f3024a2d6458d897113aa333a58dc12516b21c0455c80ad0762019c5c185f30702319c4eac89d10aa2eca384c0ad076204945ac806717061c244b886e90ea227540978643163600741c08bbf10fe190c2758cc707c6352c5db8cdb016e07f44468847172d2efe37b870f110e2acc63b8bcf0e3d27560928b59015a0ec4033861504322c6c4ea8bb712e200741c084eb198e2efc55c8d39187f2cbc63b49d599b621fc17e8595062216ec2dc80ff13a92f3e55c86610c12166411f85dc8e130ec45ac87090ea22e0c56a812f179e2fbe2758cc6979f185419f8b83097a2efc55c85ed116e18ec2df895107ba0d741b4801d1a962eda5dfc5911ae52b5637b833f12e622cc4bc85f30c8607744468819108e13ac6638b9707c60fc40138d791a6e169465580dd0b1214dc5274709867e2b521d8c985067e26da056c125178a29643a383b1015a2d6466686f70aaa1c245db836917dd2ede489833f122d1c260d787ea88db17a461f439b80222efa056c3b114b21d1c5e2861b024a019c05684ff179e0be438984090c361d1c3438bb71ad20864108846d06be0e6c384843b096e1504620c40109b51c2600e86fd05f21c2428f896312aa06e4554896c8f3b15543ce4aa98aaa2b02384c70918821c2c5548cea988310f422284010972136a384c6dd0b3a136c31ac43d08010e6e122839b0bc111b6389861b07320dac62084b90e1211b426d8401087a11a422f863488db11b42a44709888e1c240f88a9888db10f423684610c6b07c437183550666090413286350d7131061ea843908860f642a484da976f03c407f8877183e222c647887b16fb1bdc2aa87ea815b0be4103823d0d5e02b25a8cd691916351a56bc48f037615e23e7c5e90b0a2eda1d8cad7062604944868a590dee1d1c4818bc511ea019c12882f9068e1f3c6208b7d1132299c1d8871116a214b44804c4185f223fc45288a311fa0db4654868b15560ccc0508241013e046c27f8885179f085c0808d6896fb1bdc3a38b3112052b5e092890d14b21d1c4818bc511ea23c41bd86f716622264533871111de14d41b488ea95a72b5c1884ad18632172a468c3e107ce293a38ec8bd116a0cfc4524411935a23fc19f897a856b0f8c2d440ad815a09e20cac33703360cca093c85110ae294c4148af3024e3022097c9b3067e2602095c6f70e390496092812f0256377403382b50822065466989b7144227bc19f8985111228bc17c896904220d746b4801d1a3e2df45f58535142e2d344464411824a104215ac125056a1046669836312d10ad60958ddd025e04940ca806719a61bcc44489b713de17942758a2f067e285c2c286eb080a26141f182f9056a35a406c8c4115e60e9440a8c9108210ad62f281fd04d216a419b8843020a37aa0caccd314510496097812b1bba019c3438195024a26cc19f8981056a13ac50988d11bba12b417c8c41074a0e74648801d066e2f2411e8425924e03ec21242b589fe0ad4468caeb1ad10ad646c80f102022efc43c4125832a04ac46884eb0c861bcc2f28889025e019c15a8b83199a2f3c20a848d136a245c3758405024a02da15ac4eb0c8622243798ddd05f22b446b481fd04d20844199839d056a0072568c2f90d0e310407f80f102020e946488337047a21ec41f841511152346321819502561bcc2f28889025e019c68488d1118e27b44f384ad103a24741af801d0dfa2bd40fe8d6919b603ec5df883e91a3019c097812b11121bcc2f281950c8634246ee88d1197e285420282f915a62b440088227066e034c0668ca316132c246b440b786be02da65fc3e30c861bcc2f288891a5a32fc688c92906d2259a684cb83198e34b455cc9b5067e260a0cac12b0de617944448687025e019c0ca8d09157213ac68848d191ba2344696cae90dd636dc2028843024e37aa688c64306c60d941ac801d0dfa344469689131252248c0878405095a1bac1778585101934b637e86431a5a1c5429c89609a5b190c44689611a57211c40c83e301c60fc2688c9e719ca247255ccd091572344451f480d89ca20a44064d118c861bcc2f28889091a10541b2891312521bb41ac801d0dfa1014092870e95df01240268aef116134266ee836312c93396256853901c62f2a666c97f067e26c2663c97d067e26ba620c2f918062aac60a819d1921302e414884a96ab06e42468dc4960b1984705457d8dda10140878e430b8d06561cb819504db) (ReplayFast.packedGroup 6 0x13ec4fb8a7311fd374e72989ff0aaa10146b94aa985d225ec4a08a0b15f6281c23e84830d6a180430c8a0313ca2aa44fd84f9187623fa554ca0b12f6281c241847d15f61ad430c89e50c02280c1d58e5313fe2704464847314da283c37b8e271cb129b604e809b0902120c39b8a950e0e0e9a342c10509cd0ba67098a0b1282391c72989ff15f6281c4e088c908e611f4241868513ca17dc1748601183a1ae435a8227057a1d1c4fd84bf13ee13cc47f805d1ba6326a342ca0b1c26281c30c84f509de13ec6f989fb13ee23fc507852d03722aa2174ca031416391c50382e90e8e1cec4fd8a0f12be1b9472b88ff06ba15544ca83751b050ba65058e471ca627fc23e8afb0906281c35d8685012602741d582e9057a250450185eb05f2395c47f805d06ba283c1d5809d013626541d4837506660ed41138dd28d0b024c04e83ab05d2384c21f8441090210dc24187370d0a0db414883691c4a170c4fd8535036629b2723ce5313fe282c50389c1119211cc723861b0c3225044f28343067a23fc4bd8e131ca9396625f89f69caf25047098a0b1ca627fc4e088c908e6395627984f913ee12fc4fd4e479416281c241847d15f61ad439d8a0f0e8e27ec35c8e551c8e250272ac34311fe13cc0c589f69ca7024c57d8a0708fa120c505860d0d72027435a87491ca60ba44a089ad0e8e27ec39d8c05140610fc04d8441086e2a0436b835d06d226541d485c31c2a14d448a897a9ca7281c505848308fa2bec3068e498d72391e16e895e9c8b0dec6c14e3f822e0cda71ac36f19e538ce0dd87628b6b136c2da803b084e1002718c231064138b61b1895e93930bbc4e44e2b9c16283a57dcafb1415382e24084831c152bee5038afb13fe19544af4e2789e613bc47f8c3b13c93856602843f013a0be4199824d002216540f685bb0dc60c4426c84ba95f72bec4af424b88fe027424185db183a16641254afb95f638545034b138b0a10145898ae8961714b45858ae89c2b10fc31d809d0136110423e8481086e120c14c82951c2a283c39d8737152a1af438386010c32280c4f28e2513f60da41b185c3135a0e9c29a8d690e2e31ec06c889313ee1db4279892111fd389604e809b012611f4240836906c613e41d381d51ad2160426b854a9c2b11f42418e1513f61d1c35e86010c32280c4f281dd111a211c57484eb13ed387e16283b89c2b07744438ab306ba0d8c4ca8c9913592bee31d8a071282257c16e8a0b0c362bec39d8a0f03ba221c55982dd0c362bec3a489ad0e76283c3a389fb06ba32644ca4e13887e1104240843709061bf437b8b4b0d0a283a705c3970e6d380e23f809d09061b7c17c82fd0bb6093a602c47f09063012700c1ad17a937de5ae8a6903b937be07d88329bdb06e45674ab58b2a2ad25f7ca2717de287255ac209156937ae27784089bcf13d42044de5987627ba363c89b18cd0ca62fa820107da36da190c3290d8e0c82158c2b10d0533166628ca89bb7199c167482d9456190c51a420d841a19644164cad891a32b26ecc945058e2882598c6f71661375e3438dc50be6251a6e6c6510cb200526e2cdc50bea17e44f54dc5945217dc4f74db78c8616b26d8c4fb081136a64dd873d1361369e4c4873d12fd368e51c8a230e8228d26d0ca2d0e7628a25f2c05b17c927261c089c8972303945c84c5d81ba31726cfc2c9058215426cdc6bd08c61ada67ec2fd19f9366604588609b2f01744bb4d8f8dae1cd26c5ca2d06f626026c1cd031cc21f7a6bfc6f70826077438886490a462b326bcc53503661e726bbc539095a30ba159c195066607ec15983a88f5333ac22284430e1506f63d481bc88470b1c02e834308460eea6bac36d06de1cd438380ca9ae7161437482310bd6172c42c88530f96226c69acb4316e5349e034814a815317b405441838dfa060a051c2f9014532862f68ca098430f3c693485f81c634d23fac2c910bd197e3298e1e891f0cf4610440f80b2123a155c7070e061c145a5418b8a5a1bdc38888871566363c41084ad0dce1554270888d1032130c448883d081e2cc41558b47031611ec02185750ae602c43af87f5080e11343be88110cce125a32dc65b087a197a37fc5550dfd35c61658e769a4f11e46934d0f8682343a42fc5f910bd33a62fa8ce8922b0cf448a48d1879a234263dc5e918f5327623d8c9c919b11e446646d1808a1b426aec6ef1c4d105e37584169ab7010c6d34d458dda36c2615c479185531c63738c708aa311e42a84bbf8dd62efa58dc3d11b512be63898af895172c6c545478b8bfe1e2a1cdc00f07350c5e30b83169a870b046cb4bb38bce2eca131c73b04c5348637d8d7899f30d0c6904c49868633e261dc34118752d8e16d8b6293ab1aa44ea4ae98bd22ba24dfc6e9137d049e0908126976331245d84d3f81fe34fa31cc7030c71312e4af8c4a969726545a545599416156245fc04f117d102e027840a9a832ef469bc7cb0f1134d629c8df6898f1614256840507c6172c12dc25b098d34c61ae896c9a5b10642b684c29a5701945b282ad84fa0ab41274d0981ea333610b8310891f123c0db841f18a3314409d4cbf891a17b420c49158dfa0dbc48a4c3b846230ea651c63b0e2d30ee2f883ee97df1c244f54aa586862a925e7c5850bd2169a5dfc82114c238ac2724bb7860a220a56aca31048a))) (q (q (ReplayFast.packedGroup 6 0x27b229ec6eb145d14ae37589488a431bbc4c144938dd6259a245c4eb0dde25fa241c6c117d101be0378af6890301bc6e6437980de0de207ec06f01f911fe0378b5e85cf01bc173400b80de002a009c06f002500560378014872b01bc1ca42af80de0aba23ec06f18250e7e037839e88e701bc59542d380de0b4a220c06f15f1071603781c4887f01bc550409f80de027a21bc06f149110462968aa88787192429e43bb8bfe0eea1e0c5f30c8636321ddc5910f162a2c1d843178ed2097a174c5f50b4d0a3e18083368517155470d424b94da0eea101c27b04f2084417541cd87be130a09fc7af195103261ee8405197d02760dd82cb0779026e3218b0a81271bf457a406f980a257c1748a0b027e25ec03789ff0496190c1d5868708fe027404d848109060d744ca83a70dfa1c3c4438a5d0126280c4448d6b0c12089c2ed86d70e720a3c5074093827e25ec1ae899506de1bf4177806f13fe092c321870f110e1f541a5834d111a211c0e689c1119216142f386950dda16943c3802b03c60324001c0030f5a080a037c3ab04961a1c174809d0136024c24084831416185409f828b043200b418b835d074e0f0413c814900de0f0c21487390dae16ea1e0c2e90c2a08640168a07013a10dc12781f7156a16ec14a84d904fa10a41ff4317940e0ba430a824b0d0e027422084370cba306455a824e85d307344a0428b851627fc50581cd1282086430a83110dbe0bf417f8e03151620ca145c2e9132a1bf404d813f013a0eac1d3897b049607344a0868708fe120424186430e1e221c52e8ab314160a2c39c8a0f199e280c6b58889044e0a3e3a884f908222722145c1cd1282092c17489950dfa282c23f84830dae1b6c18881fd15ea280c30485da827f10fc2208437027e0ba45a5413f86920f044ff82f9039a250410c831101b2384c21f8441086e04fc11e828b0b860c5c4198101051d0c5e06c8e1301e20a3e6bb89f68517336c6f7413f875604fc17c81cd12820864188809d08820cdc066828f06d203ec1458c3510650a3e17c81cd1282086418883ab06d60a3c707861514150a3e17c81cd1282086418880931066040c2ca81fb062e0a3c0378272827f0be40e6894104320c4407a80f301d60dac419823d0b2a07ec19b828f027e09ca1e0c24b1c26190c387888d108e11cc1e08a030bce161457a85a503fa282c23e89f707c6279427a8a3b13f511f60e6894101f203c4080839b10650f061e08a0a88e7092c70986430e1e2234423847d08e6280a23ec24b1c262c22239c2f9039a250423f8483048a30742f185e50b062ca42d34423880a13821e0c1cd128209143048c1c8477191c38b41cd839a282a0eac2c70769055e0ab823a839b0ba44ca83c113fe092c0ea8a031c5a26b40e68251087e027404d8441084627ec39e8a0f0e160ea45b6897b0de23852211c95f0dfa0f044ff81d51406092c71689ad087e110421b8369043e170c29a8beb122a224c4bd87e91ad22a9447f80f9147627da1e0c24b03aa280c2f78e2d135a0b1c0e688c908e610fc22084370c86376c507873d13f60ba44ca86fd15ea1c3c5e1895f03fa0804449888f0926122c1b487e90f4e21ac2e1869b0a6a06cc33489150772061c6ab897a85d30d744af41d5849638b44d682c7087e110421b8a0713fe17d44af836906ba170c4ca86430dfa1c3c5e188930fd22a9447f84fb13ca12346e141cd9c5a26b40ea897b05d20dec12582c7039a0f044fd85550a56148447f43c19c5a26b40ea897b05d20dec1258437087e11041e085c309f223fc0d684f5084627920eac3c1049638b44d682c7039a026c049847d09021c8c0ea8a3d13f613ac2a58580947b38b44d68437087e11041e085c3039a092c163872311fe06b437985e5077a1f843f18a530f2a1ed464b805d13ca13bc65a89f68e4710dc21f84410b86092c27c84f309f627ec4fb89e5036614bc37fc48d159615e2295cab10fbe29744108d5c8a4338b44d6837b0aaa092c16381cd1382232423984fb09e627944fb85f9091a1c2439184ad19c61bfc50186650f8a1ff454d8a07147a27fc1f184210b1e14ac02d8520952b07f45d243c186d2257a1c7c359019507366e988ff06860d044d6897b1c562a544fd8dd311fe0d0c4d6834112f613ac57d89e500ba092c2fc83c1140e27fc70581a109d627dc1f186e7087e110421b81cd0b86038c5798815103e206c559876d0ffe04d420e810509be2aac1c7836d132a1c0439043c189d627dc4f2824b119211cc5018ca10eda382c0d083c09c1711f4240858106ca152a1e0c4eb13ee10fc2208437039a170c0718135020a0f045554dd3952a370e27c89fa95f72a5427a89fa952b2a544bd833d18092aa61f1864309862cfc3864a95938223242398aa9141e382c54a89ad0dea0d0c47f84f309f627dc4f28a3b097e27fc10f895e95530be4379824b15f6279427786130c0e2aa44fb4afb95f623fc1a18c059c5a26b257dc24b0e12280c50389ff091a155427989f7095a0f8c296858e955327fc33a8a0294db370c34f4a078bfa3012174ca6d141d092e5038a0b090611f457d824b135a1d2435d82df12bd092e5058afb140e11f4241824b0c363922125c9411416281c174897b15521d1c39d89fb141e092c6e98a028497282c50386010495374e1bd86f71c8e282c6e989e509de) (ReplayFast.packedGroup 6 0x21dc1578273042625b2168c4891471031e25a80c709c90816102827305a20b6c04f448986a2163c72384fb09e6171450f89b113d228442448b0716ee089c2488e531ad112460fe8219143a16142f483e3161e1f3a12dc4ad07c6096c5d9448989f627a420284f31422235446989cb020a045c08c81471812209c54d885510d6226c72f8b2d057a0b9c51085ed0cce171c34f86c90b16124424483851856330a596cb2d04f609f4445822704361f3c50e4e5f8c2a186c50e8bb314411b5642a86d48b8b391c27983511c16155472f82f90e2613cc07580f301ea05045558b0706da22a4675887b0dea171272fc4f31ad208440c589609cb31c2450b4bef97de28a2723ce471445395610382171115394e07580f5111530c60e38c3090672acc4194e479c8e26e26efce1306213746108896a990303d418848339042298427086cb0d9e1c8441985ca986306fc04f48f987b223e20e3c069038e052a595c1bf165509e60fe8278940f09b4503833886a3163c6ef8a25129e28cc72984fb09e627cc50d84ad0be210142968351186203640a08c2f17ae2ddc3648815044e3742618c94f146617c46b481fd1bf628b41078223043e21dc1b5811719010d4627d82f906be37bc06583510dfa04143888c311811394e51c8ddf9bbe26c44dc84f31c15377e7298e5509e6284437b8ddf1ad2395e06c80f31aee24926efce530dee39542c784fb13d213cc5088c4303fa12b450f8405128a17c43888dfb110e2874410820f181204146ef4dfb8b0a0f8c6fd85a89cab288c729ce4709e6062c724c5550dee2d243dd892286a32aac5bb82b706a117160d985c49c8f062c2aa86f715f21eec1e84e2d944237646374e2b87c63812640c301051e320419a41bb8dee15543ed8ac119f622440d581bb107a2b34243857287a324b42798922879f0f3c1e8855509c1389e4948405123933362cc8ccd07b532e601d84da8fd715543ddc1b30fd5161e038831086a303cc17c83351972052a142c7d50f0e0d341a8858706e21eec1424e25858a32a270dc1a503621d7a6bcc5551c7930a6021804718112e362978a5317262e3406f80e703fe1d625c6c3e3108a294c6148b8c8b1f0be42c782450bae2ddc08b81411b9a0c422c7c58f144626e46bc892d03662df451c419386ba25aa038c08f0326052c01780709c2703ac07a88829af3163c57c4cb981e60d7c18883a9005e389257cc36912d5163e2798af90b1e384c30086f309e636c427d8cb9144a27a45088925095a1bdc29c8711111a206426183dd07c628742c88b250d4a176a65cc4f309f632e447389df141a253c4f98a1b1af228b425f86fd1a6200726bcc10b12d932e6279818b1933248c5a3c55503661bdc3f54abd8dee35e22c7caf909e636c427d8897157a26ec4d889af1352245c4d989b70aaa12b429783e3091a163a55ec4fb1b6213cc44b8af9157a28944f48a11124a287451084ad0dee14e45544abd89f636c42798897168e27cc50d892f145a28dc25681b30a5e0f8c55e8b9c968f13cc27d8b4713ce24742aa81b30a5e39aa5a3c4f30316285c49185550366390441a8ab3193232e257cc4f31b6213ec17c816301e60d7c1b48def1c2635a400e8e1b0c022be47138225005e052c082880b168e239c4ef8a0d129e27cc50d8a2d0dfa12fa5a3c5551932227c4148b4712c1389e57c86f31ad20be438985910446176c3d481171556052c65d8e25811e01c270dc8971c3628944fc89cb11a627a450e8a211bb20dd42b74e1b92da0dd470d818b13cd386e0c589f5138e233c4a18a17142633fc2b742b18bbe17842cb82b08baf09146d886090bad385637b8d769c2726ec4d88e0b831626ba701c4ad1132227c52988291cc9225e2fe88969bdf05146e94ddb99e6225644a8c989ba7071c2204dcd840e085c441471b83721b042968a730e362b026e1c24505f2166410382b295f3166457c4da98dce286a4fbc01113ed338e37389f2996b03c40808cea99431b9c51c4c358e061c1400a4c1d8cfe0e8c39c4157808a055a609c32f0e6d301606c8c2e97e3046458e4379848a0de2110c2210b792ede02880d90295070e0e781c3013d2db63738a3696c71b9c5124b5f92d6195c327855896971fec20c4b3388b200940c3437786ee0b0c1da4b2b838e027a594c73b0e7a2882593c5fd1b9d2c2e377893296130b9c5214b0396c60b6c599888295f71c141fc4af9848e177a57bc71308fa11ca565c23d164d01e610d807900792aee1b686610a9a1cda55ac6eb120d2a86389847d06660cd41248119013d29b62b3873894932aec3874a3d858e382251dc6e717e1283e2ff8a8a8baf177c2f086df066e0ccc08b82bb0bad23fe37389ba917f1b9c47f45dd8bc622fc2ee467d8cfa165c2f147d18dd628c23c6c6df048a177c3e8878c934f1c0c4d34a0b8e0619dc39c4a078482027a501c70507f216ea3c6c3050f190fe61fe83f90892004c00a83d493ff165437149fb86022c0a4fbc2470f81279633c86030d69270638383010dc526b61818bb6932b23fc092852a92f736e4126495f93e6187c4a7494186da1cd2464c8c91b5123fe3758a3291931d2c39f8a249067089c1b683388f5b0f74210478b8dda25fa391c6eb14291c2e33c85dc8a431bac290465d8dd626d22e1c6eb1251152e2a5893d0bd225222a5c5f70bd6)) (q (ReplayFast.packedGroup 6 0x299c74dca8d161d1f362f387cc9d33249c1b489649d2b1eac738c4f90f09108e25684228f9b190c45b47ab8f9a242a158c2450c12379c6b582b10f561e343e047cd86263a0c3c287191ce209440568067068e242447d87cd1d2e241c47e88f71d293a5e3048de7087d3a5637b85ed18ce22dc44c86470c7e299c3f78e938a4e1c42738c8ed1d061e1425e8e71120e13d47488909058e242447d88fd11ee228c38c84090ade225c4824e918e8e31320e6c4ad039a30aa738c6f705f23a0c3c28e8b066e0414747890918ce39c444c88f314ce34e40fa4e8f8e8e13d456488fb120a1014746ce2b18113a2e37b82271d16221c388853903e93a2e5308ab318ce24243a384f5159223ec3e789049d13199c2f68de0898f17a42634e878cce179c1674e858c862ba26f0c405181237842e64d0f9b9a253249acd0f126925be10c896e9d070dd4739837501961e141ae84f912d539fe1088207042e21b23c2c18b07561c6414f89031cfe25143c289030e320eac5118067015a27a44b1880b06ba1d4400e8ddd1a960f8c50e4e7f8e320eac0c5829f12060d0c3c2ce7f0f0a258a740c1b50efd1e161b487849673083c59c4e7f83160dd473ec4e3133139ee1a1890a9cf331644964e7792d60d844964e739ce2032a597c6f70d7a1afc330863b165e1c7a5a1c60d13012a7654e8b4280a703940294e7186ba23ba591c6f70fbe1f845598a670e3e1c343308b229cdf0dd4730c96b1cbf0d740654b2f965e1c32723c35f0195372609389329a5703bc07d80169a1f243c1b0893098d736946874b33843228aa525c0e306861e4c3ca87a314a61f8c0b884cb076e34a467c8b3288b311640c34785924a323c292c5391c6d09de3ef87e314ba1e54191813d044e014413b405380a604f2226c8550f2d0b3652582cc862b164c2dc429f862a28e427983151436289429689bb00f226246358887111a22443ea8819107a12b4261896d141a277c473836906ba24bc4d181b3151214941b786fd05de15e45a0855706961e1422680b3053e18b45664c6b8a5a1c4437e8c3d9a62268a2b8c0eb01ea21da089cdc90226155c2b887de969f18242cc8e60862b30f418a84f314450c5661e89b100f20f4418a8a2287d70fac07384c8934336945a7431592fe0dec37b8a1118d6221c559871f0cc2223440c84ad09f636c44f489a1062a287c30485db0b0616443c28a1d05de0f8c4cc8e470985203629c892489231b7c188431593d210142e08a11095a25fc4108a611812397c18a83190f0e20342488583143a27644e1c0091a5526866d886f706f639bc52e8ab313861c7c50f86611ad6089c4e489a09cdf221c635cc430fb5270e27d89e9080a1bdc1bd88d3139627e452e8821156630241c281130222202c29c8d771c6e039c0d88b4f05e2270a568c66714c22acc635480d880a17a42c28781101a21445684e6b85fe03ac18846d58b0a1b52695c6151a5530f661e8e6b09e626e2735cc3d00f213cc73589869cdb10142ff8a309cd70dec55e8b0e987b062c4d7807912fa0dec55e8c3c9ccf0da44964e659ac60c42731cac30771398611f85de9ca70cf416386431bed391e29c835f1249390e59e8b729c67221c388499f933e235270ac37b161e382e0d985351c6d361e40a84c29a6b10245964c4584623112587caf912591b461008b0e87a31b442798a230da213cc1e889b8966308c43e743d180f2361c36884bd09e60f4471989868da3361c03c8b31136224944a2897f067a0dec50888d3139627e429c8e370fb638540d881a5110e224c07380df14ba1fa436881c705e21d62598ce0b00f234d4499894306f6253427d8b31127934d66c380791c8613ec5a38d349c670dec55e4d3592260f4469a891c835706ac7194e439b0e01e465f8a19130e24b4297837b036638de53887da9c4b010c02283209b0f361c2798af89c0700d42004d8782c6361c4054dd3843a258a6c3c18b169134d61bd8b30965b17f45964cc3929a32fe4dc8cad867a261a618c5df0bb607b46c34bb3816206f25b2c1fd0b512cc62aa852d1c062cc2596c5911b12177c00481ed13b91b46191832502221b4258fc661044e1782587c3ed0b512b2e4b283e312b5281e52e8ab31a6925be111820f10e923561bd837512dd20ce29689148d0b088c107888286a70864308831101ea2762159c23d0d161654159835303f5171630d8b1e851f186c173827a81ef03dc441426d8096013404a809704da0a3c1d4458f8e1220fa28dc2f915560ccc082822708e512264108685106511ce3e784051c850d461638cac865b0b1c63742d18e2633aa13cc95b0e1225a2137c27f03f5084e28d84ba838f34a470d83b71c4a0ef20dfc405092d01e62c783510912289451982d100f203ac07a8141037d01e62798a1b095a13ec4f98d6903fa086451685e91bf601e4297892e837f2c1c43b407989f627cc20284f3143606fc08281471812208c41388450ffe21540e38079145a16142f483e30f9e16a4113827880f3046408b88e9159621dc10d8b6504fa0cbc19682e708e628dc03c83dd197d071e30a861b145a28dc1f18cbe837f2c1c27d89f3080a13cc50d88e9038e06fc028806510ee0c1419b82270482099c137809f02b6035c36e89d9145a17a41f187cf1c6e10720dfc1c7160e23a40a58dd3186206fc1828241140e) (q (ReplayFast.packedGroup 6 0x2566487879986d224c2121c37b0fbe29745308a071c62137c63040d181a2090a2e4c799026d034606885c9145e1bdc11b8d108b93034406685c9116f2eac00e83751a3e1f360d685248b93034406682c718de007437b8237087f0d741af8910884b0d7c4934237954a29a4546413f827e08da0adc2c718d903460688e7111d903460668e711212241c1968e72819b034419f8425130e0d0c4a687190dee033410c82f9062203641d582b302b50eee29c81c5911a206453a418185f2086418880d90c22048420686c7047a056e62c8d90819b109406880cd146a0cfc4c382f906862534472815b0c0a09140ca82e71ba209d20adc0d1084a0cfc4c382f90686253451881c503020eec108831081af046c0ad80d688071874173898d013d060606c8785084a03440668a3513e2128c1a1894d0c3a1bdc19f89871412238c47283bb04220b74590835d04ea01ac065836904820dd4496809f035a2a3429c8181110e224c5918ab30f4e0ee41c28171014a0b321ddc42512d50716068842514560f8c4b5835d06d2032c6a5892c819b03440908425067e261c17c8343129a03344f883bb0432185c18881c51462091464941c5867e261c17c8343129a086418886f7038a1c3c4438ab3199e39820e2c6f70c762ce44b58c5906ba07121ddc42501a203344f88687067e261c17c8343129a1c64515882d0f9a28c4122860b066e10fc082840318122d4c41140cd81a20cfc212898705f20d0c4a68121081a17245188245066e22dc1dd8219019a0c4245bc0d1084a0d0c37b88e313b6266c51548538be60c4406c83f08b93109437b896b06ba0da40e2c0cb038a24b2212c3ab01a20d0c19f8dc905f21c6413681210f0a0d1c05680671d2e10944f689ef0dee1f344f58ae71ad20acc2568c8b10a62472212c0d102421e141a380ad07560d0c19f8dc905f21c641368425043235a415980d90b921bdc6bb892b10a70d7c07787ab81f61ea22e4c0d10f0a0d1c2e484248d8f383c1d846a995560ccc08282271d1117261d580d106860cfc6e482191ad203643c2871905f20acc09080ad1d2e1bdc2e48d771a8d172637b82190e320eac17c82b31ad21854033826d0bda199c45b863b0b7216fc2c186d7007233ac1d880cd044e2aac2e4836d10a61b1a212c78501a20d1c1d58343067e372409080ad0d5210946b481fd04221bdc4b284358be610d2354ca2907c625a41ae8369003a352c495442581a21e14212834687e3190c1f1870f111a206442383f0884b04841d58343067e37241cd80d90dee1aa46bb84248d531bdc32183e30e1e2cfc579434787560d0c19f8dc90e3212f437b83471d2215be27a856f0bf7379c44b456f927a252c4a389591bae0f8c21a870f03fa22346b48819108e03641f843478dee0d0c121874709ea2b2449e8319928e0f8c4988ad505d70da448742439292252c37b893106d20d74487801d038b2a341ba8c3e81a31e141a383190bf615bc3d583ab11ca1e1425e8b0909ee08642ff85910b72276407a8065141e342413e8243052a07140a580d10812023c2ed86a905d52c263c28b091d45266e58780278be6190c1f18a8d0a72223421a8819108e16943678589004d1eae1d58cc28adf1e141a3831909f217ea013c4c9004e037c001455f87c61bdc321856f0ab6157c65582cb0a6e32722fdc719097a17ec48580ad00ce23ec6f388970dee24141f18ad503e90c661a38e830f560c644cd8a310f0a3a7c5978ea3146a184425e840d04320d4c36f82fd1ac616ec03282ad855a37c2597cb0913e201b474f8a350c3a2c844b54b098dee3a5256ac4ad0cc9266e73883198f560d1c74188f1120e242c03388fb015a24242f6840506321c044cd431998ce1e3c44f8319105230223d5c347075617ec7388cc28d5f260c19e89488bf7278447845b794c216142368bcd0f0d073629b8c2a81770be40e6824504da0ccc19b8195022e02ec2ee82bb013e01a45848e9713e2373430586ae868f3a0c3d5834700e21e147388ea2895725ac10e820b11050cae27c894c839b13e451840bb8dae16646848cea80e310343c28071081202ec27c8ad481770be427c8a31145609141f18333066e065408b84ad11ca1c641d586f70cca387c4968ccd06be12ac2ee40719d3639c45188591129a238c4ed88e50dee103417c87850e320eac20484ad1c3e0c44342811716ee0cd40388249038a0ea404f814b06be02f405d892d0a7207343328a3507ba17ec2db832b165d3a6e37b8e711d2b28ac1f184ad0cca2c3a70fc0d901e636466bb892c8fa728a449583e30ccb14e46a48a8c839b1bdc29c8a8d110e224c4468ab30fd220645fe871f1c3e199433581cc886b0f8c3218d911b6d0d1e74a87ab0f0a3a8c7508e830f563a5474f82f9097a10341a3835384320c4451a8e130b2a0d4a1a3cea104a21bdc74a83131d0628ac1a387d31d3628244ed86f7110e2234559884717fa1c7c574866d0c92156c21a4ea19d061eac74a8ea11d3e3a9c754c2f9146a27c4307896b043e35f46ef4ea79d2a1bdc74d8e831d2a1bdc4438893111a2acc3f4881917fa1c7c1c2866d13b6238c4a68b0f1d4b14e470f81cc9d4328ac75085eb12993a8675087851d4713dc4f84e1f8362387a750c6f71d36221c4468a61108e2534515858507c616a412a87ce9d3f1bdc63388991d3b) (ReplayFast.packedGroup 6 0x32a068c5370c921c32057c667059e0b1c09f40278f0a0344013827506ee02bc0688027019a1e1425e87190d221adc1bd84950f9a344235bc49513051a46090871905620e6c37b8219095a2d421bbc4bd0e321e1401380af09f2125448340af81a2009c3c280af04eb1d1c6ee40af8f0a034401380af04ea1a4435b878506ee13d44f743778f0a1aa408784ad019a1bdc63388a11132227c3f487cb14ce20a41db83771c4a34543ed8e75118613940da852718411ade13a837b0d5313d44bb469189f213d447d42758b3e13d427c88fb15ce1bdc1cd8d69095a322c48e8cdb1ad902be3488121081a009c0688275131a0ec4113868f11be275c05789848763185410c83b10d8e1244545468f8bda101437b878e84eb1a44090802701a203341cd868f04ea1f3410c892b1a5635a213ac6910d1e10142f68ad10fbe009c06880cd076e0ed40d682bd0c2a086421f8275003a089c380878e8d1f12b434883750d1e00741af86f7191624aa348c0d1004e185406687850d22101427c890911e21bdc10c85ed06f61e3c56882270fbe09d415e8b5c8d230344013878509f2242437b821905f217b434784050f1e32546b4468f86da0dd400e83010d511a260d680e31bea2e3a2fdc35d12cd157e25683e30b0a157c2db80d910862d946b4455f895a2e3c2db8814804f157c01345b7880a20845fd85b68abf03440de878487e31d1c44441bd8c3606f2158c2b1111107860d38e80827f179c33386430dee07743bc8e871b1a221c16582c308ea29845598c470e3e01140f0837b027d009e0668027116e009c06687850bf600741ba83f10f9a3a621f8c01d06ea1c0406687850c861f343cd88871126223455987e90ffa211c66c871f17fa0ed41db868f0d221a242af83f109ea291a1f8c3e307e204b4210455f8d1e22bc27a855f12b5197e00e8701199e2264533879a8bf70d744b284f505f60d7437b856f12b5009e3c285fb003a009c27c8908804f1e1401384f91209009e3c284f906ea1c040688251019a1e142b588a311ee23f43cd8ab709ea009c47d45fb89ea0bec27c88fb1212241437b856f90a607f421a454b96f232f226fc2c70add0c6615e86b6839b10f432f4123895a11dc23d847918e103460688785024613d418c40af86f61bdc06684b11056208c54d87e914ce226c1da83b703ba1f6c5fe871f070a02bc31281cc86331e1449e82438dee1d1c379860d0631048e068824302450fb640188a1083a137c5fe42438c02090a114c2010eb1048e3c284f501a217ec09141858fd21db43dc8cf91a0e1dfc6ad8c6282470614068889d0d0e048c51389eb18762602091c54b045227b44f18977137a23140914229895a1bdc066805d07c634844cf88db1402274c4c1810f07da3614324864101ba0394404838b0eb208a417881ff04be1ee43c4499f87c6017425686f7187610144bc897312a238ac20e835d18121fe440187fb003a2acc3f48b911a7a0e14507498d86f6267a44ec185113a2632507ccf91ab5263606687cd1d321e1406887470de6179437b869d14f212b43c280d10e8e1bcc2f286f700ba0f8c1b48967080a38ac20e898d18111a762568929123a249c713869d00ba0f8c20e898d820a16dc3fc489d86ea00741b686f7019a2aac08285c906be249c34ec4ad125224747138e2b09c917260d680e30b922a320c2c0d1030a17ee30682438f0a06f63a386f2830b03443c28e910f0a13d4068869d0bf61e1427c86f7019a1e142b58907114623f4478890511f617ac12183e3080a0ed41db8d2915aa35cc162818503791a762fd878509f20be44838e8f020a3a2c19b45fb8f0a1d1c5648375003a0dec37b87850e321a7474885fa8d3b362c1af891309ea25dc1f18ad48bf70db43c284f91556241c0828e8e8b57069c686456f950a0cae3ca87b5192d0346068894b065610943c243ed86f61bdc066870f159e37dc443888d034e06d415f8a5d1566211c3b1877f18d61c7c43183ed040219c431485aa884b281446f84f513de25a41b4892b035a14e45258d7a865739c448440d181a20cac21287850ade03343e6895883cb0d2c0f282388adf1bdc38c84bd06f615bc49944258dee0344163842508ea11ec66c898d113a17942fa886b13fa1a742c8895d0c7629fa212c32b01a210942fd4a079126223444787b9103221ac13080410d411a261e683d30b4917ee37b8237058e03341da87df0fc21f8c5598a670f6a1c7c0ee86610d1218ec3218a0f1d31113e1b48926884b0cac06887850ad603342e0844f06ea007437b82370e3212f4212849589ea17ea227c643058e1bdc38788930fd20ef467c888d108e20643dc837f06fa0dec2fa8cdf17860104130804519890106020812d089e1252195ca07065623b255bc6f7110e224c55987e90e3e2ff41da83b70cd6061416581bc86570cac3c24a0781a203345038e71058e1bdc1da87df0fc21f8c5598a670f6a1c7c0ee86610c76190c3448905141f17f42c88cf518f9017e1af8912803f190c3868893111a1ee440c8847003e09846c0805e940f0dd43c284f91ce5266e02e826082470dec37b80cd141e34a41db8cf9034e048c503888703ba1c4429b8acd0c4a1c7c45087cb1335048e29384af0e22221c52e8e31024630ba507c7df140f29744cdc10f1c61125602b805d0929263666c8ab719d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee23d84790afa25e20c7c025068602bc0c7895b06d213ac1ae891d13d21de406541b1835a0d0c37b8e5117ce04ec162879314ce0794387418f804a02bc0d885eb0dca0d0c2758253031e202c20285551b060a941a881ba831f17ac12980250dca0d0c37b81ad06fa1ef446989cb080a07fc1008343035a0df43878413031e168c3248809163638143ac810909c90df6443889314c21fa4653850a83631bdc27581b112b627a42aa87bb148d06c602e86f70bd61b941a182530362101440581b90aaa14cc44c8ba51b062b043368531054a0b147278351879a38141e742a58086011423941c78aaa360a0d8c5eb04a61bdc0e383cd139614d40d8425388f614cc4fc41c7835a17ac2c286e50686071c023844d19dd0796209818f0c92393a0e3c40500ba17ac2c28343035a2e9415f82c5038e14a429d81e50f221ec46d6813b04be08ac6ad41e58dca298455985c70cda30ac7278bfc838f06b402e83430dee06c43ed83e7110e224c53087e90eda142c0e3813b045632ba057c6e7015e009c7248a10837b0dec0878252815f0a940de82a501ee094401283ab004e233c4fa89e71426285c37b85f30c8602bc4be8cc706f625841ae80cb0cbe1e6c6fb8acf110e0b0c0f240af804e285c38c83ab0f1202bc50a42a5804a0a9438c835106a73a4445f4351804a0a9401389e71426250c1a8897d12c20dec1a1805d1bce043c61d8a150c02084c3c8813b035a0da44914213821e29741098b1f06410d46012802712860d0c2fb86f700ba3a4450a840512c20da449181ad06ba032c1ba8cbd1ca21f7c2db84dd09110b3e01281ad1ad20d7406c80cb0a9604f2152c2a5133e009c4f786c10d8a25a41b487d2854b284c4a18a170dee190c4b083691246370455240f78e3236a44cf8b6c81db03b407b40b1858a02c2150c03b07a906ee1be85f1080a14cc150866d0a6206ea150c4050a6622643368e4f17ca2e7c6c940798b0a34dc5b94025859e00941508a190e320eac03c89870dd213b414f42a1859e13cc01282cf00f21c641d5897d0dd20a82045c227080a17b43c74079804a1c641d582cf011628642768ca100f1022e01282cf011613cc38c83ab1286175c1528a14859f009448082cf121504fe372813e859f13ac16742a58dca0a8627c829e8117022c128871907560a8437383d08543022c01282a08117022c01289011216241c1528e91059f240c2aa86f70f7607d2152c6f70e320eac48484eb12061d442778ac711f60d44482408b804a1c641d586e501160a7c150c4f909da28620d8c5eb0b0a16a4424871082df13cc4b0408b804a240448581f509de23ec2f884eb120606cc29a86e5080a15542ba8489106901c607a82230621011e02380450b95009637380250196009c03889871412238c167808b161e0bbc37b80cd133e149454681a50362221c4498a5d0faa2acc3f489c9168a1c7c5ae82a118ad022e0138071130e0b3c1a98b0e804b01c41678027130e0d240138a0913b6238c1f585c11cee1bdc066899f0a4a14e454681a50362221c449888d15661fa43d388190e3e2d74152878301161dfc3cf88610ce210cc31484ad15220bcc6d2815901ce1324012816e87d7009c5188e7706a71bdc0138a0913b6238c06685250a722a340d281b1110e223452e8ab310321c7c39083850cda1dfc25688b707d630aa038c02712160b3c1a980270f0a17040388ea286a7199416780cb0e02009c58780271462242c17c89db11c61e14066899f0a4a2a341a981b1110e224c446894d15661fa440c88470e3e1c841c2866d1d4a30ac7548a2b0b0a17ac1f48a0f8c921692167c6e7059d1996013819286a712b475184bd0cca13dc1f18353145518de31b81f90b3907962d58a5d0faa1ebc0f242138dd229745598dab1779035606a821293ef002c00a8cea938708dc587499f8dce267a4d0c5a5108e22343cd47898f121d4444441e585de1c040f289c8933f1a1c00f42b384120aca4cac5e91bf5263610d89c28f9f1bac3e747738dda1dca0ddc6e7037522de71289a0913f17dc5c6489d8dde3502089c6ef02250ace18182b28b0f066c2c348998a4633ea3c7c6e50f1d0fc63738abc85630fc415848538dd637821c5c3d3071511ce37584728f9f17a4589402d843600b23c4ce911d2d1de61ba8dda8ee717ac62246c78dce35e235bc6ef1661081600782048d230c0c4fb4685932a1f42263c6eb098d035e18280d68cd7359c6e444238dd6108a285c6eb0f9d073e0e78d26841b1654106446b88d6380a1bbc2f919f908e60348272816306c41de401f804e28d4066801f059e1f3405840bb98ce1614285401f803e009c1678b0f0dee094401380cd0a722a3471b88870362069452e8ab319b2319c38f866b11c6242c4b5875f0f5e02ec4c3835d0196272417784ad0472079c54840bb8f0a1c641d5807101750b3e1ba80271cc1007e0138a35004e2534167801e865b32dc09d42cf8dee08dc058c027161d007e013894d065a0b1c00f8027121628c405880270dee03341da8e9d0fc102c61b6837506f6032c4c382fb066a0ccc08b82470d0a377a00fc027019a1e142b58a2b105a17d450488e3058e1bdc1678e5303ba2f0c335898711260be43f483b5077a0db41bf80b106662ecc65482270a721dcc00f432d804e28d4013894d004e03344b5835d065a) (ReplayFast.packedGroup 6 0x7a650f897f080a017a045c913187624a2016ca59142d007e016801f130e0dec012833f011627c420481e912d6084c3ef813f076d084e374805f1cda1ba402f8213080a28c20f4c025130e0dec19f810f129a017472881ad161d060608080f1110503f663383850599007e045802d13e203f438c8ca1003e091a0b3c1050669007e01286f70302007a07ec02d01fa032c4f8894d0e3232844b58e67004a0dd402e83430dee282447189db035a2e6c72887df0fc21f8c08487d51566299c3ca8bfd0e3e36b409e855b0dee07743ed845b0c4a059c407834f069a07a43b042759712014c06e87608397072c22041398eda1ee466a813884db149c2578c2e811700b4012808b0242140a0e3ce0b1ccd022e0168a2b1412276c012856b01fa032c1ba81c704da022c4c386e905de2ef41ba86f70f8629743e287d714ce1f7c44d834d082607743ed8cbd17fa143c1e1408b805a28ac07e80cb0116071c123ca19004a0484123426d805a28ac012812101fa032c04581c714320cfc4c3824792d60be41088311020203c41cd8882838f00b44f8802507c6352c58740cd8e323284066408b805a253401680fd019628ac012896b13e204fc50488e3004a1c64650808a827f06b4733408b80ba0d0c1ba86f7076e39443ef87e11566299c5fe84130fb6141c26e8d3d011503f60168192815f0f84324841d1aaa1c3a045c05d0bee0d0c1db8e510fd2042446883ec808b1df44088498805b0114012808b015e04fc01680cb048e0eac09383750e3228ec0e383ab024e0dd430a897f05de2ef452e82190fbe32f449280fd01fe336c18882fd111500b61d5824702421c6430a8ddd0762086417d8751009a0c4426c802d01e216ec72683da848f048438c83ab04da090e1cd81b18c2a08646b484d9020203c41ed85ba82b70404078888a827f02bc37b8045004a1c64204815b01960dd412380f7147604fc12185fd0b22176c33081b10e3e22843f48d031015090e38c8a3b06ea090a123c375048e25141f88958848f0dd420482470bfa16442ed866103620d0c1ba880b04a72254681424786860dd438c88bf038e1c6445f834313d2287c71685f110160be402e834306ea06b45cd8e510fd204141f68aab04a60cdc1ee82b703fa39341264243838e06f64f4897f1876287a0ddc58b0b8d06c637b8719035a06c41db87df0fc22acc533871f09062d8a0d8c34307e225120adc43f168e138a02fc10f14ba208402f412f80ba06b45f340f787560cfc33540af89d6022e0458025024213fa045c045004a03dc06583750242022c057812f0362056c4a141b1933e10944a540f7824203dc0d8808b811609d409087190376279c4be8a1707621ba411384950d1e2852045c6f70e3204bc15888bf004e279c50b8a1501160ec20d8c0f7015e06c20ddc99f004e1ba44c241b1825e32944cf87cd0361056e37b8719142e056c24a8a1481ef1c641b6837b01ee25f44cf802706a6261207bc1210e3203dc15888bf004e329207bc0af01ee250c49e899f0486252a07bc43f035a04bc07b802713ce285c02e8aab058e04145f341b186be24aa097c747159102be1a18347128501665bd813a808b011401280af09d628742aa86e70e320eac02c8d8b025e360a02cc025015e01644a384eb143a155437381210e320eac5a3892706be032c1ba8d83015a1e245f7405f94be2ef202cc9eb004a01741a186e70dee13ac50e81b90aaa06f46c1898106da2aac082813b0f2a20e44b28a89089d01161238045015e009402c84eb027e0eac01281270e32017c34386430ea222244c18ded143d04fe38c8a3b128a24cc2aa833f1c89016609f84eb00b2017c49e4059827e009402c805f804a06c402f83ab024e1c6451d831680bf0dec02f88d483630eac09381ad0362186c5a3897f06f6043c728896300a22c8202cc945037216142f481bb0e3228ec45589391266043c202833f06f62b3c1f78e51076e19243208233046a015402c87df10421572123c045015e1024123893d054a27b41cc8163059d0a9649e871919c61bdc0128121027e13ac4f789e9015a15543dd8d83123a0dd47234247808a02bc204824709d60a9468882cf87560be44ac8889075a2ea41cc8245033635ac1af8cba854b058c1528399168e2512152cb47143d091e01284eb048e04fc3728d1f10160a942aa851b06da360a152c121015a2562123c13f03622d1c0128121128a02b430d896304222c8402882ce83632d1c510418f820203c400b4045808a02bc27589e9168e0d4448e4045804a02bc022805d06861bdc38c8a3b031e13ac0d881bd101506c64bf89510aaa0d7446a8d82831f0174275818f168e272a0c7cb4711a625fc08789f9036101160c780af008a091c48c836912ad091e012812105f20a940fe8d69020203c407f8c9310f6091c49442a5804a13ac1a888a7123e0a921a8c6e7004a0d0c1af80cb06ea0c5e0e3880a854b1b9c2fb805d0686323c4928ba504a6155415f82c5020a360c09d837f0f26299c6bf40458dee011427587eb1395011601281ad0bee01741a186f7054a2e9402282bf058a11e4043842d085e10c43dd84eb1a450a960128343024207f41678d6912ce0404078869110d901160d685f700ba0d0c1298105036204ec02283170f2d094e17c8aab066e0db411383b714ae097a0f2cb0112a1)) (q (ReplayFast.packedGroup 6 0x18644a3888d12922d3449e401b808201f402180cb06e22824511894d03720d0c4b5801b1ccd010603e80d30db60db402b804301960dcc1b886f50ad606141298aab0e7a041419986f3044e179427a826906860b1c11b8041089606d448c88a7123e2474055899a80830b1c1a187030e0a1bd436d800b186a004c41f87dd100e0f2c02e804104c2191c05541b58bca112c1b482c70686273464f8be7112606d41528e75139d09a62568bc912b1094e1b6804301a6015c03e81850dea270c4a641858db60cc437a831715561cf408284f5030a0d0c1a78d1f0e7a13d437985e50db60ccc55587030e0a04847488ac904a609a461a8013049a026408e4269893e151406e856519220474188800700220da411242538dea170c34e41858de617944a5893d1d222b2429589490abe251a06ec7370b0219ec21b40ab8f661ed453387e3054a39d4129407d81a61b6c1b680570662010c065837306e21c0c38286f5097a0eac090825117521a2c6018333066a04145bf80dd081609b40928cd3069e061418880ab03fa08441348267043239fc1b5811b002613fc04f840d093a10ac050807d07ba119c0bf81a1063614b45608b0d0f2604ec5ca80e508f2018218dca1f15ea2872055ca2111be28140dc852d01561c42136c4bd0a01061606c8d1703521e4c5ca40dd86da015c06986db066a0ccc345801f0086032c37a80dd0d0e300c5d48121025a28c42568185179239e4188418583fa086457a8a2a825b1cf43798c1504d215946488d6881bb1b6c5d486f501ba334c39e84f5145e14f43798ddd13de17942af8a2881bb15ac36d833318061a2c19880cb0e061c142ac8a351b46127c2568bc91cf224b41888545086e09a413285810e5a366a055c25111261fa43b683bd027602ac16640578086032c1b7898706de015c4bf81b912f20c9c1b8838a80af034c381836f0e0a323422588b312e625e4193837306e21bd436d856b0e7a0f3449984ad1792244c2a28057034206d406e837f025a0a9473a8acc825b0dc42d587af075e12b45e4836f06e6224c18d826d01ca04b40c2431b91261ee431f8a491786281c3318cf70ea90376499873d0ad6112c4598979130a011427a8de7093e25dc131858100ba260c2a685f1080a2fd421140579266112c459897312f20c9c1e7837f058e0c6c1de80dd01ca1f843f18a670f6a0a9473a8a4f159a015c68343cf92661cf42b5844b116625e4193898509ea379c24f897704c601744c185f1080a0f3c388870f0c760f441de87e30f2a1ff45c484c108390f46459897312f20af416286bf068e2d0a1e7c05d112622343f487fd19f2011420f43cd99a6377437989851302187c2b7897681a7010c06983ad803e032c2568bc9070b24bc1b4896c833b1ffc20f40d38086032c1b7836d097a048418b8385075a2aac08280d3068606741a7873b06f60da41e18d5112490f0e1a7892a86f725a46a8896281a70c5c555810501960e1437e837b01a60f0c4a2890f01c62f821e1c1210dfa0494108834f1ad22f04492437b862e032c1c283ab06d6034e3cc8aab05f22ea4345837b01a6046c66d86e304321674223863114d9067617c833315561cd439986f31b7206742ea84ff0ace1864223868086f7058c17c83310d1633ac1bd83bb842e35a21d6c36d06e20dbc1c280f712f225fc0dc838b92a2006c580438582421cf439a87330aca0e1417c8aab0de6324408e83331ad2004415c85d504d209321c2c4ad179207921bfc9330bf21aa218bc0cb15f224b4173c0e302730eec69c404186860b1c38788930fd20ef444688191786010409c80e5030909b618b826d159901ae173806a8087010c23c8477095a0d7c48f80e30a72317c3608dfe86fb022c48e437b81f635bc1988cea8087010c0d6843e86eb0d241af8935125e04944964327867e03dc4c341e78d86079c1934043803e0484021834306a30d74151c96d12d604944984043887e061c3f0804305460ef20c3c53901c629da021c43f003714e4071801b077a1f845298a6717a22a3200dc34f008614e40718187112622343b687a7103204f40b884cb0156006c22c4187869e010c29c80e3151a1c5c5e8881f0eda1e9c09e81710156006c22e8186869f1724365885e868f0a942098acd0a6e192438b431b862e0b1c1de87e10fc6294c5338795054a39d411d8cb0862f31245bc8cf8847714dc11d42cf92a22ea44b342a58df63a4a0e3c6f719b101ae03580c2819b03341c585a90636169207eccb31c2e16e2013c61d004d03362938d24814b00340028884804f01b4590402581fe0c4200fc027004a007c51180a5130e0cfc70a40a5804e25ac00f8a23059e071c013896b05f20334012801f144606e437b8a0911c61c641d5834306ba25341b480cb042224b45f583110a6a221c44980d9020203c455987e90f4e05c444183b91abe02946e180fd1461007e06684e9003d03360138a19004e0b3c01282a5004e0332167c0271cdd0a963e68b0e8427043c2aa821284a733e4566424785f2324c04c82b719222aaa013c01f09de007c0128121048e019c0134247803e13bc152802784a600940138a11048e032c1af8c98854b007c27782a4804f1c64013871b16c50a9612980250686250c0c5894485171bdc3cd40bb8bce02ea129c4f5003d091e1ba825284270a2c5de8a9d1ab9) (ReplayFast.packedGroup 6 0x38c21f41a7803e014c03e8a250372034c00d83b70fc2299c51c801f00a628941d5852d0ea21c5c5dd86f280fb014c00f80d3146e01f44a782c71472277c506801b03aa1f7c3f087e314ce1e543da82a5047639d43f7880f034e26240f084f513e507862fc822c834f1fcc52e801b021e017c0f08e31080d01f6029801f147215ac0698a3713be28344738121034e01f44c482b109ea28cc45f89f3080a09d47428a2c84eb014c00f89f301a628dc2f68a3902420ec410c8615044e35a406c82750fbe1f845308a531506172a13ac053003e006c1db81ad070901f6029801b003e01f461e422d80ba0caa0f0c2c7003e277c50688e70bf201746838261045a078413a40d380a6007c51c8053003e12b40698a250372006c1db87e114e6294c64386fd125e0d7c4d141b5836a1bca069c2f300a6007c3a38e910de6034c27a8a59159228cc2f286c913e6253c516840500ba0f8c20e87f910061fec5308c9f108a332c28542f3803e014c4c482f306a62892179c01f00a6262425e84f50e8e27cc52c894f021e30ec5198d35145a1a241c242f19a0e09841178d5a834f006c42688470fd222340d342af8c862b12151cb79076d061e0c3879284a7038c3fb424785f22aac19b83a3049a004400481ed020635a20c6c2ef0759014e029818d095a0d0c00f812117920d4406541eb83c60d2a0dfc4a517090666256881c831b038c0d6801b0a720edc53b87e082ab027c23e867f0e65014e029834302420554092895882ab014c1a1801f024224b41b482a280bf1bbc02f40fd873a1c1c18087350d2e094a055c6011be5028630c8df280a72c3c00d815500a60284055892514e61bf421f801c8157028400d873d0de613d42f2891d00ba02ac26f892a8157247439e86f30bca12b47488ac91252170c71389270d3a38ac27286fd020a27ec00e40a1803602841af80cb0dfa29cc40540a18e7a0d7c06580a10de6179427a836901561f8c07e89cd065503f61638d1e8157006c0ea896881431bf437985e509ea3a44564836906fd015e123824c80a70554587801b00ae2464453891f1226043c1a98925014224ac0ea87df0fc21f8c52e8a670f2a2ef41908e7504760a9417982f1045a20243f7875903c2014a050c2511bce13d4131837c80af05545878057014202ac1e640a180361a1c39d80ab12e622cc4bc88b512fe06e42968a73076e1b0437a86c90df21bec1ab87df0fc21f9c5308a5314ce06a4586883d18ba1c5c07284570bb215e452788050a9a204439887350cc219e41cf8983014208ac0df85ce8157007c00d83530155015e0aa8251003e2c3c00d84bd00ae03f44c281d50fbe1f844108a67031a0d7c1ab879b079626020c6c23b054a25e44b98e750eba20c42b584ad0a42260c27a8977080a108c272818d0ac103f600f801b0ad602ae54f807d8dde07aa02bc73d04a212f41d586871bce13d41318521071622d44bb898300ba10142f8805700fa03f43828703191a02ac39782af0cae254207ec977116a1cc439a86610cee19ec5288437013e0cc40cc8c8d0a7e14742c086dd090a1aac35886a7083e03f43fc8e23130101f638382fb069d015e1288de704c6260c20285210e7a15342b18e3d104e01f471587ff10aa32344c0864d00ad0e2e2b5801b003e0d7c1c5434f8e621cd433d839f086e0d3a1e6c98512fe354454f43cb89ea34d21d6cb731b5e3192192cc5108390556587801b064a243c1d683cb124a29cc37e801d073a05521e5c39912521bac17c8cd312561cf427a86f31bba24742f289270abe190c37e87cf003a089c1e1c39d06650eb6192801b003e244c377835312220d741c5c0cb03d71bf40f54325961e006c192835f01961bf4539880b09ea256439e86f30bca0d7c06586fd06d21a4c6ee837f92ce256c4b284930abd0c96587801b003e0d7c1b480cb0dfa29cc405832512662c2c0f543258e7a006c37e8a73003e2224290895103d712b408782ef064a2d5c44e87c30f9211e41e987d714a620a41a5834d185207aa1bdca710e1d0d3e1a7853f14c90c6e17c871283d7143c0c4862d03d61584417893b08a9069e1db83b5034e0c6a1a9c01b037229cc1db86cd17a50abe198849f055e1aea1a7c7310cee08dc198c5451a010c6e11d82a51ae1035606a8974862f131c4f7428393320dbc4bf426d8d3e15dc3308c3684d3167437142538e6a094c19d4237889208da129cdb9049a00440fb86e30a2e12ea020caab05f2010211bc01313ed079e297816a830b089c2634155860204840928335020a0d3c21f412d9bfa108a06ec60117f1010e49d8da503ce1e0200dc04300360eb2069c4f506a63a443a38ac913e628cc3798a2d0bca157a055c251191a22d44c284f51bce25dc131805d1306148403e84230a9a02ac48980e30a7235ec40b8a748157127c2a280dc80fb10144138e2b0ffe21544c0865300af18346ca4041980604b200dc04301960dcc1b880d30e061c1437a807d0082006c34380571aa208dc492836906f5015e4a2893f127222ac66881b90a5a2b042258711110e223444887d5103220f462e8d610f061dfc3cf84ad17c2153c4668c87127605541418d2e8037010403e805701a61bd436d836d097a048400d8aab020a02ac0c28df3036b186427f4185868625a41b483c2815725144a5852d0e7637cc56487110c02))) (q (q (ReplayFast.packedGroup 6 0x1841af803b09b612dc1888713097202e45f98369044a00bc019809d081202fc060409d9bde02740a540c18972140c06080e1023a072c0bf40c183822c740cb817e817f03fc17c83110e26018401d84db097202e45f98369044a00cc25b835f09d613cc060817f032e2c740b040b9844602fa01dc2f90e2603fc18880610076083c2d882a10972035a01dc0ff05f20c4401d836906be1c4c030813f08d6100421d845f022a02e40b98225026600440518191023a0e8c595413f89de2be206bc4db134e2bec37140bf841e0f6204ecb7f02fd0186266806080d70be4168406186d2151c2a0854305f203fc04e80610022035c0098703027e1b8c0f486310e721354035406185f2312c381813f0dc618c42cd80bf12d60eec00282f909e60ac43e0824d01320e8c03040bf85f21c4c1ed409d86d2151c2a082f9134e312a049c7110dfa254a035c3a501fe003425c847d09b601ac2a38541002612e417c87030dc618c42a183a50ace1cc407f8d6903fa04fc0088007073a0d9438c836902ea089457081170a06007404e8c4f1366024c4da409d824a09441b4809c80d703fc25c84db0a8e150400982f90e061b8c3188543002200340038365017e13bc2b387310ea612941b4817d00d60894188417789de25aa060c0bf096e12e436c86dd017203fc1b282f906be35a438987c106d205e40bb83d9007603040ed81910881030604880c1049a0a1c06e865b08e218e411b40bf81720be405f413f8e0638a205fc0ff06220da40bc8cb9044902e607f836505f2300c18d831106d205cc0bc8b2b086e2fcc10b820709b623e457080d7027e076c28180bf0172109c1f9827b065e09140f481ef040a282c00942058e0a14720f7c753182907a62b38519088e09a209fc251024a255404ec09d11dd04ce3898ae1066e07b421c411585f205fc5bf8369066a0cdc389847d03da089413282670185038625c84b702c10086010848d0be21bac2028711110e22344478a610ffa21ac2e68e6904b23822010c5c10a4614b429889f5119e271c39187f5080a12342f88d8d0c8618fc3f888050b9a171c3f6822f0d9e23340108bf6814707b40f7833280c31ce439e856680a311ec6cc8672804313840108aad104d010608a80a30266032c37e88ab127224fc02080510f3213ac4878945191e14d45f58ac1112622442ab87e90eda20f46818c9b0af20db41b880b315560b34082813f173a04ec0708060822b028c08a82eb014604cc065893306de0bbc62a418f8ca20c52051c0510082045409080a309d6334c1cd84ef063606a41b481b1020203c40c7888b10f620fc11d887881470104028811503d204cc0658cd304220da427584ef01b20c441768c8f04ee028c1b7876e8147081430a80a284ef25fc141876e83d3014402081150266032c2758cd304220da42778c8f03d21bc413b81a701450a8e29a8b9c8147244c4c28977040a1054246863b0146378c188427792fe0a0c24582ef17aa0edc15e827683d3323c6ee88890a4207a40d38205922626144bb823b130107a64f4828303d22aba099c35d0229010608a801b1286010406c8133035308446b441338082036400d8943022a25f400d821106ba0c44065836905da0dbc62a89228083006c4a18051022a006c4e388cf13ea1c640908cd306ba285c065813312fa0da449181ad00822b7429a81a9027f06b41b683731556041409b87930f2a1e8c53387e3027d01066698a171bba01040c1c643142504fe0c183bc82671bf400d836f05de2ef43e18a5d14ce1f7c3cd83b7142606e456e8ddc80a3253408a8051022a04fc08a8133076e1f7c52e8987177a0bbc72f4133930e0a9c08a40518036286417c821106d20c4449680d9020203c40d68883047a2c1c3458195020a0db41028051054604ca167c3e700aa0c92159c3f90b790a9e1b78e5e84eb0dbc0d4cbeb14d233ca08ac931013b25ac04e8121022a06a415384ef0e7a0c6c12182750e7625a2153c2a712610ac617c8cb51ad20894003897b0f810a9e08a896b035213ac2778ddd14b225a413ac91112ca258c4ad823b8c861052020c2f919a61bcc30f84ff04ea010204ec09d126107862468c251c19027608a896b0476078448889510a6a25744ab88af003625840dc84ef12b62e7442088370fd2299c04e8cf284771efc4b5422d8dae280a08ac96b022a006c1d5893119a625a411689650c860eac00d811512d624c4116896512c213ac4b181b919a608ec4b4427586da0e741db80cb0fc21bf4284423b92620c4c1af82f901fe0c4405b80cb03fa224c37e87e915ea0edc1b682ce80830104199422d99a6185417c8219180635a460c823d1a7d04564a8823b0459027664d809d022908ee0dc823b06be0edc06587df05de314a11dc36f1c8d08b64b581e1835213ac4b141a9803625820d3c36f05de1dba069c24107460cea03ec4810b79014e4228a670e1a1b24174401b803e014c00d8a3902420d0c4a78067015a0c9c1d5878901a628b4342807c81a7014c00f801b147204841a1894f015a019c4f98a37064e0be42b786430d961bf440e8375134501f64f98a370f1228cc2f688e902420ec410c807d044e35a449780d91aee094c20286c9054d01f61af82f904320acc66d87ab0621006e029801f01a628dc0d3894f003601f451281b9076e1f846a881a91346) (ReplayFast.packedGroup 6 0x12dc269807c815b02b4518409394d2024a07ec2f90022045c64140ad815a287c07e84eb142903f60568a1f09f2241c00d82ac815b02b450a829f01f902b6158892911ba0a1c12884ef13da13cc4838243144e08ec5178bc5015a09bc4da42b1805e0d94519801f13690a1e14382ad936a0a7e1b18966850f252400f8a33005e24a40d98287120e0d0c27789ed00ba259c1ae899d17d6224c3f4876d1736332409d428785f203e418881e7022e0a1a07ec9b5003e28cc50089d311b612f400d89070a5a0a7c51382a712920ab4517873b014227b41f184bf095a2c3436086fd104603f44ce42ad803e28cc00d8907053e0a9c4a48a270a5a0b1c32185f51482123427d89ec854f289c29684fb19a627b451782a587c617cc321871719562234364884704c10a7e17c896706ba087c4ce899106210a1e143896684730c0c11e823915ed0a1e10e820b10f90a061a68a8f0e1d09de39f873484df007c0208a3284d325244838265824a010203ec6dd097201f41ec42618c8617cc2d242598dfa211452985a10b4634ec06642238b222e1a102c6050f1a2ea20f7c3fd044612442de41e989e6076e1b18960833710141d64197896a12cc58d88d1141d06462858a63179d061e3308e2082eb2dc406541358cd208bc2e6411d80b60b2413040a38cb2194462d4039832226dc52c81351352008447a89b7032e18344d981db136a24dc01c865d080a30ec4b88d6903ce041405184eb1d1a26ba051c1db1352065c49b89b5004223d461d8971007235a40f382f90cba26dc30689b31362061c08e80a30a360ccc126854d0aaa0ae439b89ba823b26c449b89b5004223d44d48c3b12e20be4306819b023a001c0088a5b097201cc1b48291052e0d740f481d703de0e8c0ba89ba83df22f404f83a90186128469986ab18b61c1439841e785f232220f0c5f10a162fb412f41db989a26da0dac9b91ace13bc4d784f5136225540cb81b5136e18344d98ba103970da448b41bb893638720dbc5f1133500e601c81b5935204d64db8619032d00e620681b70072008427f41278042049c47a4039936e06440da8ac9136606dc4d8803901b222ec4d589a509a213cc47a80ad024e24dc37982f901fe03c42fb805d0c02324c48b887f136a197411381f7035e077c202850b0dc6216442b86f50eda1f643d38801105204d420e8be5083e2ffc082810907ce0f8446883351ab60db41aa898b05020d2c36984e10ada1d6a0dac9b7037606d44d941bb836e061c0dd8191136e296449b84f311ea06dc4d880d90de60be407f86011926245c4da822717160706226850a837706444db81bb14b224da0ddc02111ea25c40c889b7187631344da405f821e208402f8bbf1576139a0dbc02109d626bc0dd89b301b206444db830d036e3a446498185136906ee4db81b58c1a065e0c886f2807326dc01b8039032e26cc0da8954832f26dc0c88a59020226bc01089b7032e26c427a89a9001203640c881b71d22015a0dbc02111ea049c4b883e3095a043c5c78d85102a01744108937096222244da4197832e04044d741b58c1a30b20cbc4bd0ad6061e0c889b7004206d205fc187017d000600089168323008447a8bb1189e36f448b81af16f903962ca8a7a808714b437486f70aaa12b4109810f104a230c1c48387036e20ac411877f0f96294c5eb80e50085049e0938d67126d06264b88c7f19ae049c49b41798b2a27620bac1750f7a36fa0bac555004223d4448883d026236fa0acc2ff05fa21fa010c17509f20082054cc05062100864d884fb135214b40ac88bb1356269425680210bca183430a85fd136e24dc4da865d091a101444c876702fe155c1ee83df015218ec4aa821f1cd6342c2de887f0dbe3202054c48d148202a42c581788043062c4dd84fb081226a40ac84bd117a1bcc6278021136a16442ed872b0e4e062469a82f9066a1b8c08b814101720c420c4c1590b2212f410c89dd0b7616e4032817d87f6275413e4021891a14b445d89ab134a10142f6817f07ba0f7c0108937043216ec2df85830c7602a2010c52d091a10142f6817f0dd612b43b38557113212f40be86f90cc600820bfcb0d169505f645d89ab134a0f741ef8179148218ec64285be82f30b241608acc82b313ec4d989a902f213e44d483e3136205f4296817f136a12b42618819111a056432180ab136d05fe2f4852d07c622ec4d589a5095a10142618995102a206c40c81fd104229843ff888d1ad2108c285872512e2155c11a834682fb23fc14f417993660364079891709f226c45c988151032298444681590f7a190c4dd89b712aa334c6f9835d15da1794300898b136a197437e855f0d6e25c20acc15909f226c20bac4f3135d056638787170dfa14d44c5835f122d029e37c86410e1900060d7853901c626ac4d28a77106e15e45448253103e20643d3888d03ce05c469c82a50e22062405384530df2203c3bd87a102b2000403b417383aa1f7c3f08a5d14ce2cf419141618372078209fc55509cd04ce17787d90f960c8c1a5822704dd045633181ba81c319bc2de40d785f20e82060c615184d015e17c8057192502fe0718db2813b007c50d801b12190186302870a80770b5c6dc8272806300c4156403386de216a017c0ff05f2018418883690076136c25c802f03da1f04279896a805f0da40bb80ff05f2)) (q (ReplayFast.packedGroup 6 0x22b443b861506a1084e472804f009a2c9a0aec2a711ca023404b8095036a1bbc04d8121001e0014006888b087a10ec189804f009a073432b88ad05d60a241a088dd04c6180447485df003e084c63f86d70dbe22f41b6815d180105ce20688e5054e0c4c027825118762cb446e409b914a026c45681bb118e0b5c0b941bb89f623920b9c00f000a003443f801f10ee229420682cd02e5026e4728097012a023404d84f315c5026e47284fb118e0734470843d012e013c02681bb0136239427d88c7039a23840078005001a222c21e843b012e1cfc6ee834711b21a0418a8c0e8137003c002800d111606d447284fb118e0734470863b0406182430a80ad11b22ba41f1884b0ed614b4606809a836b23940078005001a06d4470826d115a0d1444582c910fe03dc452820306a7182430a861f015a23644638643064231ec454432189e62392101c097011a0134024820281ef003c002800d003e21dc47282a7062603dc02042c9801e00140068345111609b445688e5054e2304465803f0642231c30f84ef09f622a4052806705920d466ac88e486430d1413688ad11ca003c002800d111606d4470843d091a0c84052834f0e7e04946ee834711b202b420285f300bf23946ee88d90c860d1c05682a70dde0134024805f1086219434a81fd1c5e1a821a7c8e111ca025c027804d11d21a0c384834e864309b445681b511c210f44728097009e013419081bb8d0606ec1a7cd6b11b90c8613688ad11ca1cfc1908ddd11b10d1e44488e4868b09b4456833b91ca13ac472800f000a003445484f9014a0cc600d8aef117909b616b826d06372394007800d000a21fc18d84fb11490c6e4728097012a023400d84ef15c509b6007800d000a0b5c43f81b511c20b1c153833d118e17e418d805d011a025c04a801b15c623940078005001a13ac4458059854e043c00f800f000a003443b8097012a023424681b9027601643cb879506da0dbc435883918021c1c136431b85ae06d4452817391c2231c128843d087623941538313012e013c27984f90636236459680ad0d020a9c118800f001a001443f888b0dde02542b388a9003e21dc19e83250e720db42968172864b003c002800d10fe007c43b82a70e0e20cc4c7431b801e003400288e509f2222c27988a9063621b2191c36f03350c6e1ae800f000a003418d432191ca13e421d80950ace003c002800d111613cc45481b511c20c5413b83910637263c256852d0dfa2aa218ac4ad0dea104212cc2591b090b7e0078005001a04ec0d7836710f50b5e0078005001a0b461b1886c837723a4472800f000a003427c8709111506d647282a706262304465803f001e001400686870376073445681c9118e13ec27784f5014a22a44458341003606d416f82c9808623a20e6c00f000a003416882d710fe007c47441c98bca013c02685f10bee23746e788d883771a1c47282a7012e0254046800f000a00340e488e9003e22f460f82d1115a073457182c9015a06ec4638c3b09e62292164c8e5039223a400f800d0d0e003c0028c1f189907360e488e9003e003434388e5001e001460f82c911ca07240068687001e0014474801f183e17040dd88c7117a073418d82d1115a0a9c11884c6837710f430c81ba839b23a400f88bd001a003c00281cd014a096607182f2839b23a400f88bd05a222b415382310b82003434388e5001e001460f86e909f2222c20286c7104e38ac42a88d90b96160c0e641c9889623941538313009e2304465803f001e0014006873b05ae22b413180ad0dda08c416682df118e0c5427988a9159223640e4887b0a720d644c784ad098e1adc3e7899501ce09644284315801e0b3416f88c705ae22b4153804f11ca0c4c131831501590c6e5b588d885e70d9443d42df91ca1cec30c849b0d7e0b7c45842eb854e003c18a42cd801e013c47282a706260b5c13180ad115a0b3439d8ac911b20bac30c88c705e60c5661d80a485e70a9c007800d000a21fc19e823111ca10ec04b8095011a012402584f31152159c2638d7501b2066c0a582ef03b20d7c60042eb9be6239216bccd311c90b46472861b009a012456f42cd91ca0a9c0268049001e001400684eb09f213d445480a5118e006c45e82cd015a30ec45682e50c3609ea166c8e5054e0c4c0278bc504c50b2662688dc83930724024804b01e6052a158c6430d310a9e45a800506ee1c4a151c909129637944c2429f8a5a2c420eecbdd1cea077438b85310fde3412134c1b3054505160e1814515fd06fe25280910c3a1af453e81be834701941a240ad8bf628c40d184f3034628c405684eb143d02b60568983053e26d4483833f003e28cc5188269133a0dbc1778d030fbe297428641a3942a068c518829f136a007c519801b120e13e450f80ad130626741b786fd0e1e0ac44498a2f0fd20b2415389490d5e0752164ca151a22068c4ce86fd053e26d4518801b120e13e450f870f112220f41588a2f0a5a02b44c181b304ea2d045ce86af057a27b410c8992834728c414f89b50036241c27c8a1f015a260c4ce836f05de28044e988db0dfa14b438888870faa0d341588a2f1a2206cc0a9814f03462d02158c29f136a28c400f8a330036241c27c8a1f1402274c46d873b09f6334c56489ed129212fc51342ad85fe2bc2143c14f069909be0758c1a80fb) (q (ReplayFast.packedGroup 6 0x51203ec00500f902e600280b884f70014595424b800a0a820aac00502a906c600281b0848700141214213800a100a101c005051d073600288f8839300141bc41c3800a070a0ddc005196901be002806e830700143d4415d800a2dba08ec005071503de0028cea815b00141ed409f800a110a04bc0050889025600283d8811b001421c405f800a0e5202cc00508f9013e00282d2809b001404f404b836a0dd42dd40498306285a021c7490de20eb2007c1211106007c43b800f0686049443a403f8e4e0b7a007c01f10ee0104007800511020f5c00d88a91106007c0878877008209441ed84eb09de222c41f81b900ba00fc61d813b002e0e441ba8797058e17e4246887910d62e0201fc00511020f6c1eb8c3b01b9003e002801f10ee220c00d88a90872110c035802f055613ac43d888b0a922fac47c889309de03643b68921107d003629682a4800b0124472800f001a001401f82510096221407b887f02ba222c30f883f0426017c021404b801e0014006815d111600fc10988e506a60126007800d000a012c01f804d009209ec16c886c809700fc0e68202808700fc0e688e5012e013c026835507420bac318868306a2080a01fc8e5001e00140068043007e13bc41f403f801a003c002803f002e012c02188e510ea0a9c19088851876110201fc005001e003401f82d710fd012e02588e5001e00140068017183e1cec00f887680970014007800d10ea0724472815d11160a9c027804d091a00fc43f873f10ee1ba437b87090aaa02b43218d9d0cc21bc4179403f801e0014006815d1116123443a81c900860a9c19e82c700960ef43f187e50f6a21ac51e86a10c4a190c05682311a86047402583bd0fce20f40078005001a057444588c1007e1bfc29888cd1c81012e0078005001a057444588e5037213cc4424043800a003c006887502ba222c47282a7012e0254046804900962b8c02c8043107e06ec43f833d003e006c43b88850e76005c29682c7095a092c0a581a10dfd092e007800d000a0574445852d10fe006c44280d9098a206441c826901e621ea0ddc8e5001e001400683ab0e7e307c43b86f7001e0014006815d111614b42568709155202b2021c08d012e0254571800f000a00340ae888b11ca0a9c46088cb007e06ec43f873f10ee13ec4428341008506ee0468097012a2b8c472800f000a003400d84fb11090166007800d000a0b44442808d012e025457181bb107e0b5c472800f001a00140ae888b10ea072415386ef095a0164202824b002e2b2443c83e30d6e38ac42888570846294c4008d2c84970a9c118800f001a001443f801f10ee0cf40ae888b039212341638325049621ec0d9852f1c1a2e743308b75106901660078005001a21fc00f887710ea0a9c19e815d1116072418988e500b2013c02688c1119600fc05683cf04c6112400b85050e0a1234163824b10f606cc437852f0c7a2e7444f88368497003c006800510fe007c43b82a70626025c04a8049009603cc1af814b01960e9c0d0836f0e66198412542d1800a003c006808d012e0254571801b05a221fa0aec8e5054e025c04a808d001e001400684eb09ea13e4571883f110a043c00d84ad10fe0cec0ae88748427073447040ad91b2084c05641bf8b8206fa07ec5c101f911362e086368883313405641e78b82079a111c2230159015e2e08056840b0814056406180c202b221fc70b015900c62e08030848f1704123415582aa02b2055c0ab015906f62e081bc8117170404540dd81ba02b221bc5d7015910ce5d480ac88572d3c05644258b822632210cc310159104644b80ac88172cb40564407917202b21bcc37901590fee34880ac87e72a8405643f18b821f421f6c5c115690fae2e0849287cf170445f43d5983a02b21e9cb2501590f464f280ac879f19f405643cd8bba02b21e5c9dd01590e661cc80ac8217042c05643ad98e602b21d0cd6b01590e7e44480ac81d303a4056426384c602b21c8cd8901590e2e23f80ac871331f4056438798d202b2124c249015908fe11f80ac870b1754056437f8b3202b2122c24501590df62e0862086eb17f405643718c0a02b21b3c5ff01590d5630480ac869f182c05643478b82188a1a2c60701590cc630180ac849b1704126431b8b821a02127c5c1049d0c562f180ac85e7178405642eb8bbe02b216fc5db01590b3633c80ac8593174405642898ba602b20f8c5c103e109b62e0859c84b3165c05641b58b2202b20b9ca430159029630080ac81372b1c056405980b223940078005001a13e427580a51152026c19888ac8137003c02c88e509f20294006800509d622a400d88bd095a0a9c087809b118e05761a0805d02e623641f182588137016427a88e480b306d4231846911ca0a9c0278049001e0014006888b01360164463842b09de187c45488ad06360d0405f82f280b3026c0078005001a222c0ae88e104da04841538313001e0014006887f0e3a03dc163805d03920162136c00f000a0034445815d11c2123404d82a7036a043c31d843d1182232c13688d90cb617cc02f88dd051222b41a0805d05be1e4c3cb8a670ed21ffc435842119d2077434c428991ca0d3c3048d5880bf09b446c85f3091a048447282a7001e00140068c3b0e1210144568877024a1cfc02f426d91ca0a9c0078005001a084c0568c3b0e12) (ReplayFast.packedGroup 6 0x17bc09a413f8dce04fa132c12104c911fe2b5875088fb15ac3a744738ad613f20ecc56b03b111ae2b5854888d315ac27f44678ad612a20ebc56b03ad118e2b585668087160402141d183a2010a0e9c1d30085117627b804288b715ec02144598afe010a22bc4a700851156251804288a71594021444f8ac6010a224c49f008511163a0804288871d3402144398e8e010a20dc4ed0085104627c804288171d2c02144038e8a010a1fac4eb00850fa639e804287a313a40214391842a088a095c391008611e423d87f90ffa2acc41c812b07a2339a1edc05d08ee11d45ed841b140a0f7435283d287b313d40214385870a0cca1ebc4ad17b10bae17583b713e90bae1aa847908ee37ac1ea84e7020a043c4bc8245066e1b7c17543d58722010c4108a9b106a226c67381c707a306e41e7ca0d0e7e26aa1dbc3910086006c29689ab1a261cfc41a8a0d1566071a1d3c47908ee11d427c83a687170e2c4fe43b188f211dc23a84f309f227d41d3c0430a5a12b43b343a188f611dc23a85e50c36185450289fd072b190c2c2884e8723282439e874b071f283400f89aa871711ec23b84750b0a17a41f18e3886f311e423b847500ba17c420f87f90677208453084e10d9e0cea1a9c96b06a325841a0c4ef12b50cee23b847b0b8d02ce2bc857501662332194c4870a6215e2192c49b07a10c8631d8388840b1cfc1cb83c88287070c120814315fd05ce1028172860318ec1ee80c084c30f8c26486cf04c10bde08b89fa85e701a457b4283860a38fa021c043144501861bf823f00c1079e17e82070621077e17c8aff039e070c02f8be3029506f618083c2833b13cc0c6cdb109f61042066c2cd0e65031e1d588c91bb902de36485ca8087010c481818d05fa02dc50880f90622082c4b140b78086240c06384fb031a002425e80b7143a083c1e540b7818e0334021890309f627a40c682fd0c860f8c2f980b7111a20644238b970b4a07f4367831101b203cc40684c8819b28840ce8440818f031c4a280cd1442067452c40cd8086240c0c682fd0022031c4a28e55062203e450880f3124a14e400480cd0b2a18546f440cd9422010c4818a1d09f6190c4f48e5b15d1031e021890303ce031c37e8e7c818f0634021890305fa031c1078e570621031e51f8a1d0b0a063406386430bde1a1c12882fd03be234c4e589f91362376405b88871126223444787a7108e21ac19486950b4a1a6c0fe83e912c6202c3318669062212b41ae853901b2007437e80cd05ee1bac3c340cd8eb2293c70d815302d502de05b8716818f010c4818a21033a13ec4f486eb0be210142798a11018e25fc5648a1d1c56157c60486f70dfa041451289fb0195031e02189030dd6288427d89e90012234c4e589f9097a031c50e860d041e05e2063c231080a17c42c286b71c561f3c26383e310a219240638a53108a1b44066418d8086240c0c68e6b111603d46408d6905da0bec4bf801d0dfa06f4510819d09f611045648a5909e627a43c58a1d128a284425686d50d6d06f60218903031a39ac4458c8105f6007407a8d6912fe1b7c14189e9037a28742798a1102fa251416c896310160d8c29c891513610b666d8840a82fb109430a806517721024111817d05bd0a0e02184fb1205090e0f18002844b0cf40ea41bd8be6190c0218903031a39ac4458c8105f6007437e84f314220f8c6218caa831b010c48181fd037a28740c6864309f627a42798a11172e0f8c21a884b108e1b2c3b5888d098602de05b880c83cf13cc508418d837a287402189031442067427d844113d210144b1821106c60d7410e894513620074445815b12fe0a0c19e818c837b167c678419d97622ca4190415b822e079a021c0431422006c179413d8dfa0e3a021c043044a2512021c15b09de27a42028043143a17a4375812104a206f402e82f9147e26c400f8343144a00bc0eb8c8f05420db402c839d06120dac15e819d06220364649813d044e07020cec12103ce0a5c10e810500e604ec0618797090a06720adc15b044b0c94179415b85b2090c27789e90086287409089450bee258c37983631362007c512873b02b60fec112897e8643007c51242d9848613bc4f481210bca02941aa815b07f625fc4b1822586ba202c1b1801d13623764700415b928a0174021815b062207f416c822506c60da44d88c8f068637645d242d99ba60c42121c4ef0812010c50e86df05f20bec17e897f003a043c12180a506aa28844a28643068228fc4d88dd916e1090e4bf8043143a0bac1c88227073e0c944648bb105162d6c4df404389de10241218375036a0b7c04d804301721b8c17c82d916c20c8205cc4b90172133a021c7270c662894021801f13610c860da837509de1024210839100960bf426c8310848713bc4f4840502420c846ee8243076225fc1138325136223245d883590dee17b400e83810f1d0c96090801f04ca2892190c4ef13d210143758945037a01742f88a3f1362007c1a18a25005e323c150836d06120b1c6ec8b2915910c261a1832b17310bce51f89b085b30bf417f888a84cb0944132407185f201c216bc2cd0e610b4e1ea804c834b0dcc0d283b6840b0814034805e85a3017c1e442ab878a0d6c03742a7973a37545ed42a185f22aac1998105044e04ec3c8828f904229841fa4145860e0c2400b4005800a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e4033c0e5121a006c4dd83651192019c05f892e8293052449780e5121a352c61e4255881628e20a4c0e5121a006c1b289ba81cb28e45d78a1b01ca28b427d89f3174e39ac4b681df146e171403288770292091e17e831083bf003420840e581ca2ebc50d40e59472104429680e4833b03ac08b81de81cb18540438219033a28dc4b680e505ba068c43b419d89f627cc6ee8687091a11fc0ce835906ca0f1c1f389a3125e2fac115c405110e223441087fd103230247348a75020a2eda0edc44f05ad075617c8bf0832f09740c3cbed0a1500b64b0802d143104be33d804c80930dcc6e3402d86ba265c02481db135e00b44be82ef06de11040ed89af003e286c6698943067a2dcc3e38855025e24045728ac913ce1adc509412f83b626bc19e8b7314ba1f7c681842c805b01240ed89af06ba265c016801f14361bf46698943119e0da437989230bca1864052860d13ce284c3208585025e24041238343035a0174082813b0f221e4c5308845080a0e8428582cf0456065a097c6fd03b626bc00f8a1b07821bac3dd840517d61534443818707ad0126016863b06ba265c50b8049043e0e241b189af06d2248c6ee8943058e17bc0b4897d0de635a430989e703aa0db45558105028224041a1812e83ab0b1c0ea8901078206cc731826883ab06b402e830882d30bbc1b7833d0f6e0752016ca19005a0d8c4d786f302d2250c1a1890107822b941b489e712462afc29a848d0e2e285c443888d1592110453088471426142c12a8bce82d3007c50d8a1919a6049430f8a1706d20f044f38923091a2afa016c02d1436007c22c402d88b20d744cb86fd005a25f41b78169142e0ac4020890106d20f04218837a85630d744cb82c716e105a61ae8997005a25f41b782ef07b6286437e8a5912861c3c443889314ba1fa45b983b5014a0b3418c402d86ba265c50c86fd119e271c1b486f31246179423a8a17005a1864052860d1286279c50985850e1e224c44687e90f4e211c0d280b119ba337c5e785a505620bac0fe820107c21dd46b4875700ee03640a889c502d20f040d6890088eb0d744cb86fd08e90f6e1ed845986c626ba1edc45906ba265c37e83db142e11d63878891107a224c3f48a1906d21bcc4918475078224041328aa5128511d650c826913ce2b9430f890118ea250a1edc35d132e1bf41ed847512fa28640ed83690de626bc49186a3003e286c1eb854d0f76113a23ac35d132e11d44a18a1903b626bc00f8a1b067a1bf4387888714ba00cc05544759432076c669847488ef013c35d4475935e116600f8a1a86571bcc2f2832a886306cc491442d87b210b2217c45708b20b42216cc3b13cd0f6e32b864f12350f5e39b80590e6234cc170870512350f5635f872b0d7105ae1ec840882b7054406d816a816f13cc03880b717460f2a05bc07105f227cc2798a1b08220f9c256840502b639ac188887701b203cc0a0859517ae24bc19b89d9102a089c6bb85e514c202da0adc071041e08640ad8876875334c41d443cf85f21b8a1e0c4111431077600f82c7008225b202ac405091a20044148e6909ca139c02a84b50aae1d641264085810a07720cbc085032d055e042815685e3021417843b7810a293a022c085008906ae04281aa850b021414243b1810a23421d3c0851ab50e5604284be871f0214566438b810a192a1bcc0850c890d5604287ee868b0214407433b810a1d8a175c0850efd0ac6042877c849b02143af41ed810a16320e3c1ed049906c60798369024504ae6a98970825318446be412391de006c4aa40b985c62e0c543827c811308645754085810a2822043c2191cd5021605c89f508f6048c4f182b105d602141c7852d06aa344c49f883510762acc43581c7141a1cfc39d89ab147a2812042c12313c60bac095893f086210bc2168089010e02140d8848305d6048c09489e283630ac42f281230362278a175c2b10bca048c4f18431085e10b40448087010a0bac1c786eb0362120a175c6c1017227d42968e3b1a250ac605c89f50de60e3c2968d13106e299c15886c10e210ac637980b913ea0edc1d888fc824702e44fa82b102460edc2454123856202e44fa86c109f623f400d8123079d0ac637985e50c32184c1a28a0513fa1bac1ca41b1817227d423b847507ae0f8c36186eb1b7611043218a04825702e44fa839f1bba0e2a094c0b913ea0de41d388fc817312244f18a09090e10c4217842d0112021c04280b908120f0447e82b10de604ac09481b1127e0de42fb88d7036a0f6c16f41b191fa11e423b8a0907aa139c087897905d60e6c0d885e913f904a623c84770172121c24489e314120f0447e82b10de60f54273812b08ea107c02e8129127e339c175833b10690ac61e088fd0912278c05c8a0908f611dc23a85e506aa24fc02e8379083e02941ba87fd140a27f443482b0878313cc50440b989122824218842f085a022404380850782235c37581b506ea102437786e705be25e450682f90de602e439386e287831bac24489e30782124450243c18d8211ec23a83c08923282437380ab1419122e27d88fc891313bc504438f9412102c1f4838e890f0fd4504439588f611dc23a839486771bac23c847706750f5e23c847708ea0f5a241c09b11ad0a8637582a087431bac2db40798dda01e2140c6fd05010d561d08354826b) (ReplayFast.packedGroup 6 0x1a44dc801f14722534003890b037a006c50c802f016901a64a68007121626e417c801b143208f40c0831104222534003890b1372006c50c801f147200bc03482191a1e12e41b589fb1382033c2268974816b08441b54069800e2534008890b1372006c50c801f14720be412283c3005e0dac1088043992635a2008c36312d5001e4b5894d0022010c4a680b7002200144dc801f1472001c182811705ee034c57b8b1d04f601a416d80b5017202fc07684b915c2057c21d84470e0a14541468c41042a09f42d7829c817f00144dc801f147202dc1828af708e6074205cc94d0422253400289b9003e28e417b830515ee02dc08b80d304f624b40e8806909e2286429784ad01960a0c12283f105b62c7406288e313b609f41098617146a28ac2c2811d0dfa039c57a8a9105ea000a05bc011000a26e400f8a3900860c1408b8af700d203ac0a54011800a26e400f8a3906060bcc0088303047a2c0c57b409780e2087c107886c80f710fc166833108120c52037c94f010601bc51684f3143613ec4f980970de6104405b81fd017204140068a37014a0f9c03d40b985f20eac5558337056e0ea205bc2f91cd63204188887701b2050419b8185080d025e0378a2d13e60f8c2fb89df11ce0be44b68369125e0d7429c80cb1a721bf444683951032211c21c8a371b6e2cd4130408383aa007c51c808309e6286a041c1d5003e28e40378a2d05f206541138119155613ec4f9858701b215c4263840680df13ec05b40298a5e12b40d9829f00da2f843dd88910052037c2a7883d19c20eda036cd49053d010e021888280c7179c2c286430dfa2682021c0f5077500de032868c800b00dc27d800500c60674522403784a2018c0ce8d0e800b018c1288037022e343c01b8147000a04640378117081a018c04b8411040a01b4021821b041202e400b4043806e0464002814700da025c037820507ce1044279810500c607f4021808300f710146048c0b00bd01b6037874904060cbc1e4405f8b0a17a415a4043945a1c24514403795fe070c03d814b00da00dc57e8e12806f01b4070841b1432018c57f81c300f6052c01b89ad1a3628e406c8097008628d412d8b328087017c171806315fe070c03d814b006e110c05f8c11052e05ec02140e180da2bfc0e1807b0296103407c847280db01ec279806d082101ee031826700d2017c19c406d95fe070c0a58bc500c62bfc0e1807b16ee089c03640839cb2286a03dc73f040a09c4379406d80aa025c206806301b21c2410c807a8087020c237804280c7018c07081490286052c0368411047a384a03dc9ef142e131c514406382920384031806904d60b42036c09700c6038403d806d027e13ec0b383c905ca28d20b3c05f077e06fc51a413f80da050c0a48227012e04fc0b381c900be0efc03481cf04fa0364239861b03d20c5c51441c982862aaa0b3c0631bba11ca09fc13f0291050e0a4824100c6050a0a4c063046a01bc1df835a827f018c27980e1048208f4076813f00ca052c0a1c119065e2d9c026413f80da03840318a351106045c17281cf05a101b603d806305f2025c03684f31bba13ec09f8a1b13e60034516413f8e12279c33a89ea8173163c43b406d81c2018c03683c90172017a036c0e100de046403183bf067209ac0a58afd01da01b423940e18292050a036c06d000a0f24037811915fa04fa05cc09700f628e438489f105f2048405c8617145619d4572407b80c60be457b839716cd018e070806d00c60aac139406381c213ec0368005048208f40b3811702320504441804d00c6109c01e807b12d5059e11e813f9c26052a070c0e100be0f14034827304fa08f419786f11c26073a070c167012e07341138241047a2aac08281170232051c0a0806f04fa1bc44f8847300de09f42f286f107e2101414788871632072442b8829027e28e438787430c76038441641c980de09f4378850b1456184454980e082cf0be404b84110806110c20d89f1147228d450c84050dee17b433381c9039a089c0b38852839b0aac19c814704e5072604b836d00be0f143c78069072505ce50b8a131246190c29a871681c3106c07084d50b7a05cc36b859308fa0c6c39c41738a22118a070c0e10399047657280ad952e032a04bc2450392025c13980690239025e0e48173048a047404882f9086606741038217072e025c05686830799047617c811c846b09cc0a1806905a1038610d83fd01c1025625c8094808710ec2248043033e15a2119c4550d69052616a81c2821f03c4080808c820f0b0c20b40e586860b1c70340c78402041a033c0c7121a06b403340c7882206cc033c369125d01565d3805500ce0394486801b143635a408080f10736003a05fc443085d015602a8067978e26ea02ac0e5121a0c9c02a8989034e30f202ac067143603944868055125e0d944dd81b907ea28e202ac05501ca24340d681af04aa26ea02aca3900ce286c4c480e5121a09444ef88e7073e097452c86f314760fd451b85e5080a043c05f89bb16b20fbc2078233046a01543e4896d06ba1dc44d140bf86ca24bc52c8a371bba28b41fa825104ba039411d890c80cf0394486801b1376262405f8a2d06ca0d6449789a3029228e40638aa300ce35944f94149945a377451c40bf84a205241f180bf147209764af86f2817f05241f189f31312)) (q (ReplayFast.packedGroup 6 0xb1c37f4107803e06e437e8711112622443f4876d107a15e424280c3020e0c9c1a1811b05a6253a083c1b9020a340c09d836d01da046c1998249009903b66cb893281cf06e404fc33f034d0236046809f08d503961108004812f0dd404b40e19c7615ca06fc54f0aae1bac20285ed091a037c51e8d430cc6233456b8dd517c9037e2f6886510d229843fe811506aa04d45f282ea819f1bac202882114c2274421140cd8c86301a062c38f037201743208413112622343b6884702762f3c02e85f103fe08041d380c5045e061a062c1090eb2043412682bf05e102fe072816081771f7c3f08a5d14ce390a028c71714d20892023c585008e11b42e382a90aa219cc028885d0aa60d52049c677012634ca008c011130d02e629a8bb4816b165418386e2814b1cc4049c733033e118a044c0890445021625c82f902ba0c4407c839b037501a60d68dac80871114066400592d60014021808500d225a405c873f12aa02d449880a51222024c4b28d4f1c8d024e0028121010a25ac05c873f02462584052891112aa02d4498806912d2024c19381dd008606e44a884ef12b617e402e8a9506be254c0b4836f071218ec5aa40a5800a02144b580b90e7e255405a89310242048c4b0806912d2010c0dc8535154a1f9c41e80a481730214021806908fe346405c8005008606bc29a896d112220f455340b9808614d43ed896c812f06d416f83ad084218bc1c44093810a01a402180050242024c091847f12c2025c042806912d2024c4aa8043000a02d44988c750fce20f4090812312c206e44b580a5973a0d0204bc02f0a6a2442049c36512d6024c4b0808500d225a40218005122214d40d7817712b6123411d8b9d082a259441c863b0ffa025c1cc837507a624c41ee85f91b95025e042896b019e010a049c08512d61cfc4b6818b008502160028121012612f40428969008625ac06f861908d1024e042896912d6024c52c893081272584021800512d602144b4809712aa007c0dc834312da0d4c220805d080a17c461d8951005e0a84488836d073a14d40498cf2812f25ac1a0808512d225ac22083eb0086001420285f1187625441ac8d1912a614d40d786fd012e2aac6da8105044e0a3c719409780860db41cb879d12d90216042895b12d6025c4b2861301bd025e042895b12d6025c61180050c86066204bc0971a322552042c08512ca0014021809712aa08ec68c408592d602146ee8930810b25ac2fc800500ba010c2468957014a20dc41c883b14ce1ff44358e69013625943218c070d320b0404240a5812e255402180a50a6a3462052c09712aa010c0028b9d035e346204bc043000a007c00d80b512da258449882c7012e01742fc80a512ca02e42fc805d058e0d0c0dc8c0702c218ec36b87030e0a0fe454a85bc8173001405a8931068625ac02181b910e221a43f4832b15622c544a840a5800a02d449885f9058e010c0dc864301ca301a04bc00512d6006c1a8404392d6010c00283f512c23464129881906b2223469c895280870014090896b02460fd44b0400592d6029402180a500d225a405c896111de0014498896b012e255439f80bb12ca06344aa873f12da1bdc2968957115e1b9433380bf0c8e18fc27d895b091a2b6c6cf8e091a9a219a05fc6670dee1c341c68886817702944b588ef0172258403480c512d1025e477896b014a01a41d58969000a24c416380b912c214b405d895b0bf200342468965095a290431d80bf07d6025a05fc375070e0f4c40d8c32817713ec47740b783662e72052c96b11de104405c896112d602fc4b280df0c26256c052848d06ea1794296868711de0014498827907d612b4202896d0ece153404b80b712a208c4457813d080a14b40bf83e507be02ec71940b7872e09dc39b86db0e060c6c15c8332812f02e44b0848d0a5a101447780051262255c457895519fe05fc52080b707ba18ec19e895100e203f443680971a1502de246852d095a10143b3854f02fe290437f83df0c7e06841a2822b1c9602da06fc6f312d502fe4b588ef014a02e406f40a5817225844778005126225ac4b4841109f614b44ad84ad1592259456584c3102a206c53087ff0de60294202850b132a095c61c40bb8dde2084530828f17fe172c08881ec817325ac27988ee816f123408381ab0dfd01a6034896a800b25ac00280b912da1bc405b40b9817e25ac002861512ca161430f861b12d2179400f866712aa09e40e9840b09e6258456586430dee0c7c05d82bd175900164b580b9017e0014070895502de039c4b6859f0a5a13ec4ad8acb095a155409684c281cf1cfc05b40e1800a25ac05c801f12da02dc39d84f312d2037e4b080c5801a0312002c96b017202fc4ab88af12ca0fac044800512aa007c4b68df309e613ec4b4896112b612342f6852d095a10140bf876711320f741ef85570b7e18ec0694005810e00146ac842512da21b40f3818b01f22582069c7171482221c1658a61058604541c740cf8e921cfc13c896c817f25ac05f8965086e06d427d84f3011205f41e540bf92d602fc062c4fb12b502fe4b584f312c202e40068969015625b400f89550e920e7a05cc41112d5010e1f4840b008502de6ee896509f6256c279896119a6077c4b440b592d6007c132896c80d31cec3a4804392da007c4aa40118022001c17c80690086) (ReplayFast.packedGroup 6 0x46c4b882ef07022ef43e187c514ce226c3cd871718ee0c840a141cd921a0d0c4a741cb803e019c48681a71b4d06860d085b8839305e412541c3813a26ba0dfc1bf07ea286a0dfc40b003e0fd44d7408d867a2c5a002c08d000900de01b8004837b11dc002406780ce0012094c129000901f603e80048217042c00241a9835200120c7c18f0009009e0138004835729ec00241a1890200120cfc20d000906761b08004833335f4002404f809e00120cbc2930009065614d800483230a54002418d853a001203fc07f0009062e3278004830f195c0024185853200120bcc20b0009051614b800481ab0a4400240b585b60012053c2dd000901c6108800480d70da40024047946a011c0848d1d142e029c4db81450036242417c892b02f201c40bf80cb07861c1c17b806b016a07cc06a417f86921bf41b58d77043e355a0bcc9b7146a006c48480171296275c46f8a29000a0d7406586fd072a13ec4f74145802e252c4c2833d014e347449580d184ea0332053ca35142e10440bf40478212051a00bca35021226dc0a382651212005c2798a16802f04240a389b704ca242427d89ef01a20fa402384371b6210ac25680a7036a021c10c817d002d029e51483e30a5a01b406640478212051c4db8265121213ec084814701a20fa425686eb0a5a275c4f780471452185405384c5098603641ee821915a5029e4eb80d10212051c1f486eb13de011c5148615080a12b429684bd136e099448488151032208444684e5020a1c4437a86fd019627ec2128145010e08640bc80f6808f1014256852d07c617a42618815103620644108a610ffe295444684230e4a106457480a708a2011a068c109136e051c132890913ae0e7c27d8ddd0de627bc3758a290bca1044256840507c6161429684c3102a206c40c882114c2033c3ff888d08461bd439280a701a2011a0bfc909003604244db417b880a123c5828d4482ef0b84002416f8c7604fc2de4167891a190c55f41618bee14d456b88390ffa10145f241498bee0b1c2468643148103262c285f70a6a06cc34388f70dd6101406485cb0d6e011c11388f10c820be46498e5c8193153445188f710b221443f48a67014e1c4446686f512160afc39d8941077102de47a80b701920582060c655000902de47a85351202030447d814911da059c48480b7091a20dc55f800506022c320b3c01f19a624320a4c8f502920586484860d003e37cc48640c191ea007c4868613018223b40a48df31211030630989010a6a12b410c8161057a09f4002842906ba03045dc88f30c761b7c37e8df91795032606484ef11f5032647a814911da001429a81b3091a15e455f88390c761ff406080c90721052629a88f503660b1c0b0890109de05220b0c1b3077a1f8453380051a72397a0a6c14d003e24343768cd3121200141ae88f30dfa057448084ad0a722a4413a858507d23774482415d89de0fd447d8cf3158609a20a6c2ef0199052637f88fa828f28dc00f8038828728b400f89b2828304244dc413f843e001209ec659000904b627784411b89007600e80048247006c482411395020012087c21d000904261b1800481a723c447b88a30a3e007c486810911da0e7c6698ddd0de60494375890909de24142f2864311f6161424684051b76044c44c83e101a50426478851f02120336065805b86ba0012029c8f1067a23dc4518053121213bc22088fb0be208c40f08191032e142c02d86490c820afc42b88cd107a123c1d7857480a70b1c32185f509de23ec066805310cd042637e836f122a1c44220889312121fa41124107868606e4084408d803e01544a784f3121a0d0c03381fd043e28b45f5827509de224c4c489f30f7201742fb825f044e305a03bc01f00aa253c1a186fd0e2209d444989890eda35a427780d9171627ca00ec08d00ee1cec1ae801d020e0da40918343025a24ac13a810f130902ee1b78e3501761f841c48a67194504b628f86fd14d631d2091c36906ba0d8c091405186de05a419080508247007428f812282230104476410780ee0234083811109e623b2088c041064e043e26b8d68820f02341ae801d06c6147c13283690245028e277811c811b0d8c01088f5011a24dc0e584ef135200e411d8415136618ec26a80c0811b0d8c01c802111ea01dc28f808d1366028c2a08917035e041c31d84150229041e01088f500720e2427789a9080a0a9a051c36301460e24277810706d235a4235820d021d041e4b8802111ea30ec4d4408d86c60da401088f50072046448b4077843e082c10e821103fa0d8c28f835d06d20a4414b830f06160074046810708d6112c27784f3023a01a448b8039136608ec4d44069803e06e40738111003e01a449e89f31a9e1cec4f740698372007c09686fd0e22224c44887e90eda1e9c3dc883d15ae04d41a1805d0bee337467780490276097c1758105044e1ddc570814d00d20cdc4894069868601a403b816c826b253c39d894a825b06e45ce88410fd231d411d890e823b046c47588fb003e1bf40d9890d0e221cec08e4107811a147c22385130a2a144415681070247046c00f84ef09e6243447588fb0dfa1cec0d98711023b1d94484411b804223d2083c12103ae041c48b80391366046611d811589de26a2083c12109721b8c13684ef00e6039c0834111928e27ac6d083430213))) (q (q (ReplayFast.packedGroup 6 0xccc082822709de1bc402c84db01b2015c0bc81a100a601a409a893d121e08ec4a34069804206e40348343019e037409b81c113dd016601083f909b20c4408781c90802112c02c8ad900d3008429a8e99121e353c4954059862207f41d5802100d20472012c05b007e01fc0174013807e00bc2798013004a016c02c806b00ff13bc03ac0e70222032c1d580210116012429a813f035602ec05b82a3020e25da02cc4b90db213cc3e084d11b72071c188402580261b64279807104ca049402d808514b2005c01288eb11e2032c1b7815c80270234279803f008200bc01086e30dea1c0c38380cb00d601cc009810101e2003c3798c3509de135c26c80590092099430d80ae8093012406540598de60c3c06c806b19260e6c0f9837d00b2065c359847080b31bcc1be844b0bca00840c6807500fe119402c86bb066a198408280b1127a243c2028bbf110e2faa058c0b1068623ac48288fb021a058406440b1817e06cc29a81710f4a1e8c3ca87e1106e04dc0588a89120a032447d40bf923a23ac02e840503720a82039c13f0565004e010803f00d61b8c383802f009606a401083ab09e601ac0eb803f0dc61c0c0468041005e35a4379810f02f203540a284ef001e0df40398383002602fc230845f09b502fe0de80c3025d0236010803f008213cc0468187027a00bc03584f309de1bcc1be8265015f005c475890502ce23ea046c08d0e0630d4052c0130016003a046c2370c5e0292020c705153100fe020803f0dba00bc010806b011a35a4379813f03e210f4223846b0b6902360178021008201ac02d804b027e0c42025c0cb09e6012c2778cd30093039c088808b011a022c3758e350162012466e86fd116625cc478898112ee03b42f58405015e2264062408d8fbe1f8452e8a6700660d5c5f4404b819613cc046804b11d623c4476836f024a0532020c6d7037607dc0fc859b02f203fc06c803f09e600bc1d580210de6016c2778c93019602fc2a68041024a038a020c6fd021a01043dd808a821b1eec47540bf8dae00846c7873106da0aec18d8cd30d5a1a8c0c6807501ce044405f808a81cf0eac071c9e1039d022e48e808b11d502fe0d9853514de33ca01fc6d7005e008400e803f037607dc2ca80be811b032c37e808d009605a448440bf81f203fc39d83ab004213bc649805b0196012c029c8eb0a6a0472025c6fd064e0104073808c807f1b7426d84ef062204fc087863503e100be1d5802100960be4017839909de014c05f810f02f2025402d830f01aa051427981d700e6003c1c1803f0dae038c00e84db080210ec22f846301860b4a071c6d701561bcc0aa82c901861cc4233843b08c500fe17c838309de102401786e30e0a118c0af8ae1007e1bcc071872f0709038e6098314807f1bc401f40bf85f2038c6b4810101e20fec0074053827e048a025c053017e04fc26a804a817f043474c802100a6007427980d3064e010409c82c7021a04b40dc84ef1a9e032c383819d017e247209cc10d0042014c00e84411a3d04360108053003a13cc0698327008206e422084ef0a3e033c06e80d11309037616382ae80a7014c06640cf93d6041c5144053819e00840a384ef00a61b7c17f84f30812037400781010dc20ff4086890511f6059c484400f801e2212029c4f309de0084067853502c60eac09c81fd027e01c40868905023a014c47641398272048e0da8122828f033c01082fd02f20dfc071812302730434478812b84ea049e09289e0821b039c086412380960dd40c783f9045a2a62086c265064e010437e816309de0234204826281c703e418840cf819e13cc0fa40cf819a0c9c01081b9034e0792054c327034e25da010c3f50041026e03589131a3e249c163864316e10086084809b023600841f4802d00d6245c071805b0272032a04dc02107d200b4208805b019601ac084801b019e23ac36d86f50a720f6447d84ad01360fb40868905027e02a2086c405095a0f8c2c284c3102a208453083a10f0e3024285831d11e1033e1f4802d003623ac29c86f307b2179447d809b019e24145648ddd008e23b40b4817f11e1033e256858507c6033c6c3409b805a110404d8047054a019a04bc5f102f502364788913130a26043cd8a691549011608683e10089019e09189b28043042404b802100ce26ec01c811b0dee36f41fa8917011a00b204bc02100ce04244dd8143013604fc02d80cb024e0fd404b4127807237746b48937024e04aa04bc021005a019c2568109023606c448b8bc9019902363218ce480cf0fd4208809c804303340df84390816051c010801f00aa253c1638067011a12f40d8809d125e01bc29c8b411b4d00862058021023636f448b82e708160fd40e1408d8872102c0a381cd011a00840b58071012d05ae205808d02d607f409f814300d6074a0b5c40b011a10e40a381cd0042025e03583f5122e26bc29c81ca811b075421c840b028e007c0338055129e369c37e82c702d202343f08a670f36050c0b5809683ab102c0d48d6903fa04fc035814303a6007c03783f50139074e20581d4839b102c0e981a91ad207f409f806b028607340eac917023624dc21c840b028e190c4dd86f70516223442382e90d9e0fd464589ae839b007c03781cc83a7102c093801f1b4e0cf402a894e839f19ac47841cb8dfa102c6b481cb1376) (ReplayFast.packedGroup 6 0x2e00b8013001a036400280210e7e1cec023801d0016003c0128901152e39ca012c00d000a008400d81b912862d241a18c79124614d455280dd0fc2284c533813f0e2e015c190400b801a0364002802100b60094132800a804b032c54b8900803b25c44be801b11e1005e009800d01b20014010812101e603d40758377002e01c402d81090196046c00f805509f61cec023801d12fa244c0178976803b2bdc05a82390049005e009800d01ea0ddc09080050212046c00e873b008e003407580f501e603640028021004a05e400b805b09f60f2c06586fd17c2233c4e389231286279c29a848d157e038432380de804b22a407b86f517c1005e002800d01b2008402d80cb0dfa005c5f08a12802f003407980050042009449180171285009602d803f0195007600f806f1311004e066801d001a001401081090236004c0128901036204ac4754025803a042408d8013000a1cec014800d004203cc075803f115205e427d89230a6a011c4f38025128601440a48a12804b248c29a81b3008e0c4c020883714ce05cc2ca802480832e744f3403f80421bf45e0800c805300740068005004203ec07a88eb120234e444987e9005200e6084811a805302740938e34803b00a40068041003a03ec1898005007e00e4509403f800a0034020801d01f6248c189803f00410106189800d000a00840778029124600e4509803f821206bc09089af0386331c132873b0222011c29a80dc807304840028021027e042402d89af0386331c065826500720442014c01b00420424000401d82420034002806b02050036084803f001e003402080051426008429681430052094402d806b003a032c4938981053e06cc6b48891021e05e441e887901fa13ec05589eb173a011a020c03f005209440078005004204fc02d84fb00d635a418880cb05b21b7c0d58047008205a41ab891312ee2a3429781b30ec901060b4897c807f00340028041027e00fa020c067142500fe02d80cb1ad200a40078005004201ac01cc25101ce010400d897d124614d405d4029801a003c00280210052006c035803f00720274476812500ce010605b88ea807f04fc03889468073003c014800d000a35a418886df007e00e40238a590356251a01fc01f000a00e409a804719a6015201cc05b019601ac0108039124e13ec29781b31a721d944f5403980b6032c002802109f600944ac893d005f14b40d987651a71009627d8615004900a6006800f003e001450d8a13128604fc13280d70c2a0c444808ae50dbe00960be89d8801b003c00f8005004200340168a1b0e76011c012894304ca01ac480892309f6059c4f34025803e001450d802d0e76011c01080251202353c0664025800a007c0168a1b0e76011c0108b491246005e29a814909f6279a006c00f004a003400b8021005225cc459805b06ae0e5427d8976805300140108d6900d6016c0878179019635a40fe8251003e01bc2cf852d053e1bf4446884709f600bc05580471b8a05243218cc119be26f44628029123900be02f80fd107d005e00d80050042027445188f711e235a40358e7303fa0a7c37e88eb111a0e5442388fb0142011c2fa86431982337c014400d804a003c00d800d11e206a4476400d80b6032c010800d09f600ba006c025001e007c01084fb00aa334c00b81a9001a25da012c05b001e006c012806b00260084065803909f623b4475812504e900e6065800f004a004c00d8021007e00bc6698017001a26f44628038807f23b447d8cd3001a005a01cc00f01960dbc37e82ef00420a7c44387d506962cdc44688470a5a00940358013005e334c00b800d123a06cc0a7815102a62d0415e82cb05860934175803900e239ac18882fd107d00e600c80370bca1d640f18378805f14b449e83e3095a01b2012c59f003b016c065833d00260c4c010852d04ea2454055809a8027007c0108055129e0cf402d806b019609d4497400f800a008408d800b935e00060358000800b0084002810900d600e408d8917001613bc4d4823b082a26cc31d813f062207bc0ac400b8212001408a800502120404078887f061e0c340358917023600e40058021047610544d9863b0b2a01f44d3804100e5002e084800b027e001401089bb0286003c29a8dbe801f00e42778ab91351002e02d810900160014010811b019626ec00782f90311003e009831080170014010806b021200e4343847f0236245c00589371bba003a005c0390236002c007c1190285002e2ca85350072046c0d784ef135201745ce85f9082a123441c816f0ffa1eb2002c021003e002c02a805b00d6032c497800f131201bc486800502f214d403b40058016007c02d80cb00d624bc007898905f2008400980051ad1004e08080f10305003e010801f00aa253c19e82748017007400982fd05fe13cc00782fb01960be436d86df005e008427780250a3e034c0dc832704ca044403a85410a8e002c0548093020e0a8a012c01305fa0bfc279800f02021b841fe801305f20bec017802100d6012a00ec01305fa0bfc279800f021e040417c82fb005e008400e86e109de1bc41fe803100d60122009c4f300260084035805b01960eac012826515b2028a012c025007e014c2688d6880a7043c0bc8094807f007c01f804100b6032c01280210026007439d802f07561b8c3818729066a)) (q (ReplayFast.packedGroup 6 0x451a8009007a018c01c803f0082013c003804c8073005400180010072012a019c0431b4500b6189802f000601a402380150032009402a802b0002016c51a80cb0dfa0dbc1778bbd1c021f0c3e382bd057e0b143eb8855069600b413f833b10c600cc3b9803d00760024080830f00c61aec0c680070892015a019c62b0ce5006632180190066010c4858aa50fc2299c52680cc8067190c2fa8001058e242c4c38aa50fc21f94533886b149a1a6c0658661006500663218018802b00bc00a801b8036017e001802480b3017c0bb8066801b00340258037006a00fc03540398092009c0278059031600e2035c1bd0073061c0334033806600e202ac2f905f6032c0008055013e261a034c001145501560d68046801b003402a4067800a316a032c037006a1562031c33104650186202841c807300e4029405f831606f202cc3d108b61aec35f83470079015e0b18080802f1ce400b40558e62005a029c733002d012e39b80168093114c00b404387d2005a020c3a3002d00fe1d28016807b0b3400b4039873a005a01bc705002d00d6381801680671c1c00b400b8dd6002a018c00116bd000e0008002805b0dcc143402b8002238a013c44f002d0096000890a803b00044ed401580022862006c445002d002600b8a351b4600fc5af4007946a023c00b8da308ae06f435f83470599000e003898711c6276c0048a35001a01ac084805b002a26e4065836f05de05a44a68071000628ac0128027143234e4004805b0196001c4c382ef021226e41b7888d103201ac00a800d146a05a44a6807113b6238c0018a2b004a009c50c853907ba021c015801d01b2132a015c00900b6032c003898705de1bf408489b906de221c3ea834b04fe0d340358015001a28d40b4894d00e2276c4718003145600940138a190a720bf46b18031006a16cc0c682bd168205946bb402781f20ff473240258092276c4718009146a00340358015021226e402d80cb000e261c1b782ef02d2000c515894d00e20c4436f8d630b7a01940ca803c80071bf4321806315ea1e6c140802b110e05443ea81eb000500360848009137228d40038987001a01c409f894d198620b400cc2c700b605d2006c009001a384c51a8007130e01ac735831100b6005444182ed01960dbc0128a1909e227c400c82250fce20f4134841a80331bf400c8009146a238c4ed894d004e190c3cd85f30502221c446815302a21f54423834b005a16240f185a6805b17cc00185ad19820ec2012c007130e0dbc37e8019001228d447189db1a72221c44987d50fd22cdc1a5822502a2253401289f1004e090c21a402794560d9c0448191034500961a78037057a0ee40d9845c801b002451a8007130e0bf40bc837f00d6005402d80cb05de1bf4188810901f226e450c8025151a221c44987d50fd200341a5894d04fe00e2006c025044900260a0802d006603e450c80d9001228ac0038987003e005c006894d004e01844f8805b01960bbc37e83e310e500961b780cc801b00b40bc806b002a00cc07c8a1901b20bf40048a2b000e016c1d58cbf003e005c29c898701960bbc1b786fd001a0104021837f004a00fc61a8b5f064a27c41f184cb103e1bbc0994043895a01e2019c02d02f2091a016c02d08ba04244dc802d004e2534003806b00b6014400a402d828227c470980091456001c1d5802d006625346618043019a261c17783228087001c021804780d60052021c05b0077007c00b82cd0196012c020803f16be00ec38183110ab2035422486ba8077007c00b8041007e2d7c16683ab004a03a412c81bd08921562019c02d1c2601c4188402d803e005c1d58e13001228ac34380070dbe0bb436d8d6305fe0bec087806b002a00cc053806504e609f41b8824f0122026401d82b70cf6368c39c81d9005900ce4c380cb06de007c00b83ab13e22534661804b0082066c012c04301d2386403d4009800e261c035813f00b6042c06080151cd6032c17780091c26220c18881090dbe1b6c01289b90226011c00b836f0c2227c44a68cc30096010404b4009800e261c02d80cb05de042c376806b002a030409f859f0d0e276c00482fd025216540cc8d0b02120c444a6860f07ba26e466180d901f21bf41b7803314320ffc09987c30a72112c40f88930fae2cec38a834b0c4e0e2a024c1930092032a003c1930196001c024c0f3002a03e450c85391a7203e450c80d90389001e17c800700aa2c3c6b4810900b603542558185004a26e406581170506005c19a836d009206cc5f58535112622443f4883d077215e41638485146a0b341ea86bb06620a2439483cf097211ca024c0551ad212ac17c8109004a005c1f9805b01961bf400382511372020c0c28b0f00a6167c0e8845d083609bc02489f1143202f41f185391956190c4168da3059a06f202ac00704a235a407e84aa80a728ac09f8d6880a3032c025c987195a09d2024c00113e217dc515404787ee0392020c0010d0e110c0128da2807f1c140ed4039847e07ea017c001137100b608f814a80530004012c01f13710086000894c803b25bc1884017800228e200ac0011259004e17e89fe801f11240de400d84ea261a005c5f11c21001600a80a4800300840028001005a003406c805b015900060028021002e002c04e800f021200040e1400f802e0014005809d0071) (q (ReplayFast.packedGroup 4 0x1fa43b68847107a2e6c64d8cf9034a33741b6800b001a001c2f5803d001e112c00280170a9a04c2007c02b17d6224c3f48cf9068633740d2833b1026224441e849701710036175877717d6224c3d385350c8219241c7815302da008c4e24007837214d45f588930f4e056c1a187e919ba00ac67c81a5049a2234423801d19be08a45f5888d108e337c1a188930fd2069467c88870dfa14d4015801d0b4e001c5ef86c30d9e0544142400b85d614d42fb8329171236b406d80b30eae190466f40098002016c02840078dfa0d0c0dc8b69149a0dec15f82c5112622341b9824d0f72211c66f85a70eb216140ab80c6800704240038251000600040084003800600bc000890b008e06b404f80cc800f008401780150006001c1fa8e7a800f011c017806900060064019802d000d001601b80350009001e0198047005e000c01281ad005600540348001130e28d40038585001219841e885eb13e2003c00582bf058a216442b876d1002017420280610276011420f4009801a0022007c001006628d401281ad001e0db41d987df14c200343308030801b010401f804d08ae0164013800c801f00040198a35004a06b402a80090cc200c442c876d0f72003c02e832d036d00c6005800f87a227c2004c053009600dc01a80490062003c00240078066) (ReplayFast.packedGroup 2 0x80031432042400d89b88007000402f8109137201540018029027e0c440c0810100fa067c03280128007000c00f8109005d000e084802f00be000c002800104a20044023833f01a10016010805f005e011c00183430a6a06e403480dd005600740908001146a0024189805b01962fac449888d1122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h43 h58 h60 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z4122,Z880,Z880⟩,Z1761,Z2678⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1038,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨(R u90 Z486 90),Z3951,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u121 Z1274 121),(R u108 (R Z2272 u107 107) 108),(R u57 Z3118 57)⟩,⟨⟨Z705,Z4044,Z705,Z705⟩,Z1566,Z2485,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z4149,Z909,Z909⟩,(R Z1844 u44 44),Z2696⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R u7 Z1135 7),Z2053,(R Z2885 u64 64)⟩,⟨⟨Z546,Z3970,Z546,Z546⟩,Z1362,Z2330,(R Z3234 u64 64)⟩,⟨⟨Z758,(R Z4062 u60 60),Z758,Z758⟩,Z1595,Z2548,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u101 Z1896 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z369 71),Z3913,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,Z2135,(R u57 Z2919 57)⟩,⟨⟨(R u108 Z576 108),Z3989,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1402,Z2362,Z3298⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,(R u94 Z1635 94),Z2594,Z3572⟩⟩,⟨⟨⟨Z164,Z3824,Z164,Z164⟩,Z995,(R u101 Z1933 101),Z2806⟩,⟨⟨Z451,Z3932,Z451,Z451⟩,Z1224,(R (R u43 Z2191 43) u44 44),(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),(R Z4008 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1534 94),Z2406,Z3327⟩,⟨⟨(R u1 Z814 1),Z4102,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1724,(R Z2645 u123 123),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R Z4126 u60 60),Z894,Z894⟩,(R Z1813 u107 107),Z2682⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),Z2023,Z2860⟩,⟨⟨(R u43 Z497 43),Z3956,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1280 121),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z720 7),Z4049,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,(R u57 Z2497 57),Z3401⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,Z4154,Z919,Z919⟩,(R u108 Z1859 108),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z339 7),Z3898,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2058,Z2889⟩,⟨⟨Z551,Z3975,Z551,Z551⟩,Z1366,(R u62 Z2339 62),Z3241⟩,⟨⟨Z765,Z4067,Z765,Z765⟩,Z1603,(R Z2565 u58 58),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z405 1),Z3918,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1201,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u108 Z587 108),Z3994,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1447,(R Z2379 u126 126),Z3308⟩,⟨⟨Z796,Z4086,Z796,Z796⟩,(R Z1657 u92 92),Z2616,Z3578⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,Z1000,(R u101 Z1937 101),Z2813⟩,⟨⟨(R Z465 u26 26),Z3938,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1229,(R u108 Z2260 108),(R u57 Z3012 57)⟩,⟨⟨(R Z673 u30 30),(R Z4013 u22 22),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 (R u90 Z1543 90) 94),(R Z2434 u107 107),Z3335⟩,⟨⟨(R u1 Z828 1),Z4107,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1729,Z2650,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z901 90),Z4133,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1822,Z2686⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1113 94),Z2030,Z2869⟩,⟨⟨(R u43 Z509 43),(R Z3961 u22 22),(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u101 Z2304 101),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4053,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1583,(R u121 Z2516 121),Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4159 u60 60),Z926,Z926⟩,(R u37 Z1880 37),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z343 7),(R Z3902 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R u57 Z2074 57),Z2895⟩,⟨⟨Z560,(R Z3980 u22 22),Z560,Z560⟩,(R Z1388 u92 92),(R u62 Z2343 62),(R Z3258 u123 123)⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,Z1623,Z2577,Z3508⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,Z970,(R u37 Z1908 37),Z2786⟩,⟨⟨(R u65 Z427 65),Z3922,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1209,(R u108 Z2147 108),(R u57 Z2927 57)⟩,⟨⟨Z605,(R Z4000 u22 22),Z605,Z605⟩,(R Z1472 u30 30),Z2385,(R Z3314 u126 126)⟩,⟨⟨Z802,Z4092,Z802,Z802⟩,(R u37 (R u1 Z1677 1) 37),Z2621,Z3585⟩⟩,⟨⟨⟨Z190,Z3832,Z190,Z190⟩,Z1009,Z1957,Z2829⟩,⟨⟨(R u90 Z476 90),Z3943,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u57 Z1250 57),(R u108 Z2264 108),(R u108 Z3095 108)⟩,⟨⟨(R Z678 u30 30),Z4035,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1555,Z2450,Z3351⟩,⟨⟨(R u65 Z847 65),(R Z4111 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1737,Z2657,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u90 Z905 90),(R Z4137 u60 60),(R u90 Z905 90),(R u90 Z905 90)⟩,(R Z1839 u44 44),Z2690⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1120 94),Z2035,(R Z2880 u64 64)⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,Z1349,(R u101 Z2316 101),Z3211⟩,⟨⟨(R u71 Z745 71),Z4058,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1590,(R u121 Z2529 121),Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R Z4166 u60 60),Z940,Z940⟩,(R u101 Z1890 101),Z2748⟩,⟨⟨(R u71 Z365 71),Z3908,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),(R u121 Z2100 121),Z2908⟩,⟨⟨(R Z570 u44 44),Z3985,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R u62 Z2348 62),(R Z3263 u123 123)⟩,⟨⟨Z777,(R Z4076 u60 60),Z777,Z777⟩,(R (R Z1630 u30 30) u64 64),(R Z2589 u122 122),Z3515⟩⟩,⟨⟨⟨Z159,Z3792,Z159,Z159⟩,Z976,(R u37 Z1912 37),Z2798⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,Z1219,(R u108 Z2158 108),(R u121 Z2940 121)⟩,⟨⟨(R Z625 u5 5),(R Z4004 u22 22),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 (R u90 Z1527 90) 94),Z2392,Z3321⟩,⟨⟨Z808,Z4096,Z808,Z808⟩,(R u101 (R u65 Z1703 65) 101),Z2633,Z3596⟩⟩,⟨⟨⟨Z284,Z3839,Z284,Z284⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),Z2837⟩,⟨⟨(R u90 Z482 90),Z3947,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 (R u90 Z1265 90) 121),(R u108 Z2268 108),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u94 Z694 94),Z4039,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1559,(R (R Z2461 u44 44) u64 64),Z3375⟩,⟨⟨(R u65 Z856 65),Z4118,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1755,Z2666,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z885 u22 22) u26 26),Z4123,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z1765,Z2679⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1041,(R u101 (R u71 Z2000 71) 101),Z2856⟩,⟨⟨Z488,Z3953,Z488,Z488⟩,(R u121 Z1276 121),(R u108 (R Z2274 u107 107) 108),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z713 7),Z4045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1568,Z2488,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z910 90),(R Z4150 u60 60),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u108 Z1849 108),Z2697⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1137 7),Z2054,Z2886⟩,⟨⟨Z547,Z3971,Z547,Z547⟩,Z1363,(R u62 Z2332 62),(R Z3235 u64 64)⟩,⟨⟨Z759,Z4064,Z759,Z759⟩,Z1597,Z2560,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u101 Z1898 101),(R u62 Z2764 62)⟩,⟨⟨Z386,Z3914,Z386,Z386⟩,Z1191,(R (R Z2138 u44 44) u58 58),(R u57 Z2920 57)⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,Z1411,Z2368,Z3299⟩,⟨⟨Z790,Z4083,Z790,Z790⟩,(R u94 Z1636 94),Z2610,Z3574⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,Z996,(R u101 Z1934 101),Z2807⟩,⟨⟨Z453,(R Z3933 u60 60),Z453,Z453⟩,Z1225,(R (R u43 Z2193 43) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z652,(R Z4010 u22 22),Z652,Z652⟩,(R u94 (R u90 Z1537 90) 94),Z2411,Z3328⟩,⟨⟨(R u1 Z817 1),Z4103,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1726,(R Z2646 u123 123),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z895 90),(R Z4127 u60 60),(R u90 Z895 90),(R u90 Z895 90)⟩,(R Z1817 u107 107),Z2683⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1073 u69 69),Z2025,Z2862⟩,⟨⟨Z499,(R Z3957 u60 60),Z499,Z499⟩,(R u94 (R u90 Z1319 90) 94),(R u37 Z2285 37),(R Z3155 u126 126)⟩,⟨⟨(R u7 Z722 7),Z4050,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1577,(R u57 Z2499 57),Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,(R Z4155 u60 60),Z921,Z921⟩,Z1867,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z340 7),Z3899,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),Z2064,Z2891⟩,⟨⟨Z552,Z3976,Z552,Z552⟩,Z1367,Z2340,Z3246⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,Z1606,(R Z2566 u58 58),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,Z1905,(R Z2776 u22 22)⟩,⟨⟨Z410,Z3919,Z410,Z410⟩,Z1202,(R (R Z2143 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R Z593 u92 92),Z3995,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1469 u30 30),(R Z2380 u126 126),Z3309⟩,⟨⟨Z799,Z4089,Z799,Z799⟩,Z1659,Z2618,Z3579⟩⟩,⟨⟨⟨Z186,Z3829,Z186,Z186⟩,Z1002,(R u101 Z1938 101),Z2815⟩,⟨⟨(R u90 Z469 90),Z3939,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1232,(R u108 Z2261 108),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R Z675 u30 30),(R (R Z4014 u22 22) u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R u94 Z1550 94) u126 126),Z2435,Z3337⟩,⟨⟨(R u1 Z830 1),Z4108,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1730,Z2651,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4134,Z902,Z902⟩,Z1825,Z2687⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1116 94),Z2031,Z2871⟩,⟨⟨(R u43 Z512 43),Z3963,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1341,(R u101 Z2310 101),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1584,(R u121 Z2519 121),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4161,Z932,Z932⟩,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z344 7),Z3905,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u57 (R u43 Z2076 43) 57),Z2904⟩,⟨⟨Z567,Z3982,Z567,Z567⟩,(R (R Z1389 u92 92) u123 123),Z2344,(R Z3259 u123 123)⟩,⟨⟨Z774,Z4073,Z774,Z774⟩,(R Z1627 u30 30),Z2579,Z3509⟩⟩,⟨⟨⟨Z155,Z3787,Z155,Z155⟩,Z971,(R u37 Z1909 37),Z2791⟩,⟨⟨(R u65 Z428 65),Z3925,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1212,Z2152,(R u57 Z2928 57)⟩,⟨⟨Z609,(R Z4001 u22 22),Z609,Z609⟩,(R u94 Z1475 94),Z2386,(R Z3316 u126 126)⟩,⟨⟨Z803,Z4093,Z803,Z803⟩,(R u37 (R u1 Z1678 1) 37),Z2624,Z3586⟩⟩,⟨⟨⟨Z191,Z3833,Z191,Z191⟩,(R Z1017 u92 92),Z1958,Z2830⟩,⟨⟨(R u90 Z478 90),Z3944,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u57 Z1251 57),(R u108 Z2265 108),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u94 Z681 94),Z4036,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1556,(R (R Z2456 u44 44) u64 64),Z3353⟩,⟨⟨(R u65 Z849 65),Z4113,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1749,Z2659,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,Z4139,Z906,Z906⟩,(R Z1840 u44 44),Z2691⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 Z1122 94),Z2049,(R Z2881 u64 64)⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,Z1352,(R u101 Z2320 101),Z3230⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1591,(R u121 Z2532 121),Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u101 Z1891 101),Z2753⟩,⟨⟨(R u71 Z366 71),Z3909,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),(R Z2112 u107 107),Z2909⟩,⟨⟨(R Z571 u44 44),Z3986,(R Z571 u44 44),(R Z571 u44 44)⟩,(R Z1393 u123 123),(R u62 Z2349 62),Z3295⟩,⟨⟨Z778,Z4078,Z778,Z778⟩,(R Z1631 u64 64),(R Z2591 u122 122),Z3519⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,Z991,(R u37 Z1913 37),(R Z2801 u126 126)⟩,⟨⟨Z441,Z3929,Z441,Z441⟩,Z1220,(R Z2168 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z626,(R Z4005 u22 22),Z626,Z626⟩,(R u94 Z1529 94),(R u43 Z2394 43),Z3322⟩,⟨⟨Z809,(R Z4097 u60 60),Z809,Z809⟩,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3610⟩⟩,⟨⟨⟨Z285,Z3840,Z285,Z285⟩,(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),Z2841⟩,⟨⟨(R u90 Z483 90),Z3948,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u121 (R u90 Z1268 90) 121),(R u108 Z2269 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u94 Z695 94),Z4040,(R u94 Z695 94),(R u94 Z695 94)⟩,Z1560,(R u108 Z2466 108),Z3380⟩,⟨⟨Z859,Z4119,Z859,Z859⟩,Z1757,Z2674,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z891,Z4124,Z891,Z891⟩,(R u43 Z1773 43),Z2680⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1046 u5 5) u22 22),Z2011,Z2858⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R u121 Z1277 121),Z2276,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z714 7),Z4046,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1569,(R u57 Z2490 57),Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z913,Z4152,Z913,Z913⟩,(R u108 Z1853 108),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z337 7),Z3896,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1139 7),Z2056,Z2887⟩,⟨⟨Z548,Z3973,Z548,Z548⟩,Z1364,Z2333,(R Z3236 u64 64)⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1598,(R Z2562 u58 58),Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u101 Z1899 101),Z2765⟩,⟨⟨Z387,Z3915,Z387,Z387⟩,Z1199,(R (R Z2140 u44 44) u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u108 Z579 108),Z3992,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R Z1416 u26 26) u60 60),Z2370,Z3300⟩,⟨⟨Z791,Z4084,Z791,Z791⟩,Z1641,Z2613,Z3575⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,Z997,(R u101 Z1935 101),Z2808⟩,⟨⟨Z455,(R Z3934 u60 60),Z455,Z455⟩,Z1226,(R (R u43 Z2194 43) u44 44),(R u57 Z3010 57)⟩,⟨⟨Z653,(R Z4011 u22 22),Z653,Z653⟩,(R u94 (R u90 Z1538 90) 94),Z2418,Z3331⟩,⟨⟨(R u1 Z823 1),Z4104,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1727,Z2647,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4130,Z897,Z897⟩,Z1818,Z2684⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),Z2028,Z2863⟩,⟨⟨(R u43 Z500 43),Z3959,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u94 (R u90 Z1320 90) 94),(R u37 Z2287 37),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4051,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1579,(R u57 Z2503 57),Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4157,Z922,Z922⟩,(R u37 Z1873 37),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z341 7),Z3900,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),(R u57 (R u43 Z2067 43) 57),Z2892⟩,⟨⟨Z557,(R Z3977 u60 60),Z557,Z557⟩,Z1381,(R u62 Z2341 62),Z3251⟩,⟨⟨Z770,Z4069,Z770,Z770⟩,Z1611,(R Z2567 u58 58),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,(R u37 Z1906 37),Z2780⟩,⟨⟨(R u65 Z415 65),Z3920,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1205 u22 22),(R u108 Z2144 108),(R u57 Z2925 57)⟩,⟨⟨Z599,(R Z3996 u60 60),Z599,Z599⟩,(R Z1470 u30 30),Z2382,Z3310⟩,⟨⟨Z800,Z4090,Z800,Z800⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3582⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,Z1003,(R u101 Z1939 101),Z2817⟩,⟨⟨Z470,Z3940,Z470,Z470⟩,Z1235,(R u108 Z2262 108),(R u57 Z3014 57)⟩,⟨⟨(R Z676 u30 30),(R Z4016 u22 22),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1553,Z2437,Z3339⟩,⟨⟨(R u65 Z840 65),Z4109,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1732,Z2653,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4135,Z903,Z903⟩,Z1831,Z2688⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1117 94),Z2033,Z2875⟩,⟨⟨Z514,Z3964,Z514,Z514⟩,Z1344,(R u101 Z2311 101),(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1585,(R u121 Z2523 121),Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z4162 u60 60),Z935,Z935⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z362 71),Z3906,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),(R u57 (R u43 Z2080 43) 57),Z2906⟩,⟨⟨(R Z568 u44 44),Z3983,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1390 u92 92) u123 123),(R u62 Z2345 62),(R Z3260 u123 123)⟩,⟨⟨Z775,Z4074,Z775,Z775⟩,(R (R Z1628 u30 30) u64 64),Z2583,Z3510⟩⟩,⟨⟨⟨Z156,Z3789,Z156,Z156⟩,Z972,(R u37 Z1910 37),Z2792⟩,⟨⟨(R u65 Z431 65),Z3926,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1213,(R u108 Z2154 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z621 u5 5),(R Z4002 u22 22),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1477 94),(R u43 Z2388 43),Z3318⟩,⟨⟨Z805,Z4094,Z805,Z805⟩,(R u101 (R u65 Z1692 65) 101),Z2627,Z3589⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),Z2832⟩,⟨⟨(R u90 Z480 90),Z3945,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u57 Z1253 57),(R u108 Z2266 108),Z3105⟩,⟨⟨(R u94 Z688 94),Z4037,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3372⟩,⟨⟨(R u65 Z851 65),Z4114,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1752,Z2660,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z907 90),Z4147,(R u90 Z907 90),(R u90 Z907 90)⟩,(R Z1842 u44 44),Z2692⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1125,Z2050,(R Z2883 u64 64)⟩,⟨⟨(R Z541 u107 107),Z3968,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1355,Z2325,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4060,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1592,Z2537,Z3443⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z945,(R u101 Z1892 101),Z2754⟩,⟨⟨(R u71 Z367 71),Z3910,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,Z2117,Z2910⟩,⟨⟨(R Z572 u44 44),Z3987,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1399,Z2351,Z3296⟩,⟨⟨Z780,Z4079,Z780,Z780⟩,(R (R Z1632 u30 30) u64 64),(R Z2592 u122 122),Z3545⟩⟩,⟨⟨⟨Z161,Z3820,Z161,Z161⟩,Z992,(R u37 Z1915 37),(R Z2803 u126 126)⟩,⟨⟨Z444,Z3930,Z444,Z444⟩,Z1221,(R u43 Z2183 43),(R u121 Z2942 121)⟩,⟨⟨(R Z647 u69 69),(R Z4006 u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 (R u90 Z1531 90) 94),(R u43 Z2395 43),Z3324⟩,⟨⟨Z810,(R Z4098 u60 60),Z810,Z810⟩,Z1712,(R Z2642 u123 123),Z3613⟩⟩,⟨⟨⟨Z288,Z3841,Z288,Z288⟩,(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,(R u121 (R u90 Z1270 90) 121),(R u108 (R Z2270 u107 107) 108),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u94 Z698 94),Z4041,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1562,(R u108 Z2468 108),Z3382⟩,⟨⟨Z864,Z4120,Z864,Z864⟩,Z1758,Z2675,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z892 90),Z4125,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1788,Z2681⟩,⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1070 u69 69),Z2022,Z2859⟩,⟨⟨Z496,Z3955,Z496,Z496⟩,(R u121 Z1279 121),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z719 7),(R Z4047 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1571,(R u57 Z2493 57),Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z4153,Z917,Z917⟩,(R u108 Z1858 108),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z338 7),Z3897,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),Z2057,Z2888⟩,⟨⟨Z549,Z3974,Z549,Z549⟩,Z1365,(R u62 Z2335 62),Z3239⟩,⟨⟨Z764,Z4066,Z764,Z764⟩,Z1600,(R Z2563 u58 58),Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u101 Z1901 101),(R u62 Z2767 62)⟩,⟨⟨(R u1 Z389 1),Z3916,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,(R (R Z2141 u44 44) u58 58),(R u57 Z2922 57)⟩,⟨⟨(R u108 Z581 108),Z3993,(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R Z1418 u26 26) u60 60),Z2373,Z3307⟩,⟨⟨Z795,Z4085,Z795,Z795⟩,(R u94 Z1648 94),Z2615,Z3577⟩⟩,⟨⟨⟨Z183,Z3827,Z183,Z183⟩,Z999,(R u101 Z1936 101),Z2811⟩,⟨⟨Z458,Z3937,Z458,Z458⟩,Z1227,(R (R u43 Z2195 43) u44 44),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z659,(R Z4012 u22 22),Z659,Z659⟩,(R u94 Z1540 94),(R Z2430 u107 107),Z3333⟩,⟨⟨(R u1 Z827 1),Z4105,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1728,Z2648,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z899 90),Z4131,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1819,Z2685⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1104 94),Z2029,Z2866⟩,⟨⟨(R u43 Z503 43),Z3960,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u94 (R u90 Z1331 90) 94),(R u37 Z2291 37),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4052,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1580,(R u57 Z2506 57),Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4158,Z924,Z924⟩,(R u37 Z1879 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),(R Z3901 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),(R u57 Z2070 57),Z2894⟩,⟨⟨Z558,Z3979,Z558,Z558⟩,Z1384,Z2342,Z3252⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,Z1614,Z2568,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,(R u37 Z1907 37),Z2783⟩,⟨⟨(R u65 Z424 65),Z3921,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1207,(R u108 Z2145 108),(R u57 Z2926 57)⟩,⟨⟨Z602,Z3998,Z602,Z602⟩,(R Z1471 u30 30),(R u43 Z2383 43),(R Z3311 u126 126)⟩,⟨⟨Z801,Z4091,Z801,Z801⟩,(R u37 (R u1 Z1672 1) 37),Z2620,Z3583⟩⟩,⟨⟨⟨Z189,Z3831,Z189,Z189⟩,Z1006,(R u101 Z1940 101),Z2824⟩,⟨⟨(R u90 Z472 90),(R Z3941 u22 22),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u57 Z1248 57),(R u108 Z2263 108),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R Z677 u30 30),Z4034,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1554,Z2439,Z3341⟩,⟨⟨(R u65 Z845 65),Z4110,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1735,Z2654,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z904 90),Z4136,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1834,Z2689⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1119 94),Z2034,Z2878⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,Z1347,(R u101 Z2313 101),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1586,(R u121 Z2525 121),Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,Z4164,Z938,Z938⟩,(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z363 71),Z3907,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),(R u121 Z2096 121),Z2907⟩,⟨⟨(R Z569 u44 44),Z3984,(R Z569 u44 44),(R Z569 u44 44)⟩,(R (R Z1391 u92 92) u123 123),(R u62 Z2346 62),(R Z3262 u123 123)⟩,⟨⟨Z776,Z4075,Z776,Z776⟩,(R (R Z1629 u30 30) u64 64),(R Z2588 u122 122),Z3512⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,Z973,(R u37 Z1911 37),Z2795⟩,⟨⟨Z436,Z3927,Z436,Z436⟩,Z1215,(R u108 Z2156 108),(R u121 Z2939 121)⟩,⟨⟨(R Z623 u5 5),(R Z4003 u22 22),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1499,(R u43 Z2389 43),Z3319⟩,⟨⟨Z807,Z4095,Z807,Z807⟩,(R u101 (R u65 Z1698 65) 101),Z2632,Z3591⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3837,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z2834⟩,⟨⟨Z481,Z3946,Z481,Z481⟩,(R u57 Z1254 57),(R u108 Z2267 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u94 Z692 94),Z4038,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3373⟩,⟨⟨(R u65 Z853 65),Z4115,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1754,Z2663,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z908 90),Z4148,(R u90 Z908 90),(R u90 Z908 90)⟩,(R Z1843 u44 44),Z2693⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),Z2051,(R Z2884 u64 64)⟩,⟨⟨(R Z545 u107 107),Z3969,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1358,Z2329,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4061,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1594,Z2541,Z3446⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z947,(R u101 Z1895 101),(R u62 Z2755 62)⟩,⟨⟨(R u71 Z368 71),Z3912,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,Z2126,Z2911⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,Z1400,Z2359,Z3297⟩,⟨⟨Z785,Z4080,Z785,Z785⟩,(R u94 Z1634 94),(R Z2593 u122 122),Z3548⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,Z994,(R u101 Z1932 101),(R Z2805 u126 126)⟩,⟨⟨Z447,Z3931,Z447,Z447⟩,Z1223,(R u43 Z2188 43),(R u121 Z2943 121)⟩,⟨⟨(R Z649 u69 69),(R Z4007 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 (R u90 Z1532 90) 94),(R u43 Z2401 43),Z3325⟩,⟨⟨Z811,Z4101,Z811,Z811⟩,Z1723,(R Z2644 u123 123),Z3614⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨(R u90 Z485 90),Z3950,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 (R u90 Z1271 90) 121),(R u108 (R Z2271 u107 107) 108),(R u57 Z3117 57)⟩,⟨⟨Z700,Z4043,Z700,Z700⟩,Z1563,(R u108 Z2479 108),Z3384⟩,⟨⟨Z868,Z4121,Z868,Z868⟩,Z1760,Z2677,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
