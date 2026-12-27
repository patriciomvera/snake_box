import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2461464 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436021862) (lf 155653) (lf 155653)) (lf 16107577488) (lf 52232909938719) (lf 3326211)) (node (lf 1187857) (lf 55530505183301) (lf 4353927054535982596134) (lf 3162479)) (node (lf 3394471141484863324172) (lf 5436448837) (lf 68726792429645) (lf 13087506460)) (node (lf 468400752277372964) (lf 972894631594852500) (lf 2023635) (lf 15033983072))) (node (node (lf 872488965) (lf 4501284809600976371738) (lf 53332622934096) (lf 3227927)) (node (lf 5570207763) (lf 7822338331541218279556) (lf 57731273498665) (lf 12483354682)) (node (lf 12819095707) (lf 778319) (lf 69826572574823) (lf 13422362664)) (node (lf 128655344124075) (lf 9076798001593970114710) (lf 8523849851) (lf 125357748158536))) (node (node (lf 1122439) (lf 35738356244511) (lf 6913024035) (lf 3350935)) (node (lf 10537312403) (lf 57729259970569) (lf 132506789404901) (lf 15301927012)) (node (lf 11208532131) (lf 101553901350691461298487312) (lf 8855513644349823500462) (lf 12482895930)) (node (lf 7449485359) (lf 14967070931) (lf 17181941996) (lf 983119))) (node (node (lf 112710479093893) (lf 35738356260913) (lf 468429893160960036) (lf 3178833)) (node (lf 1677901844) (lf 745549) (lf 15906726059) (lf 1597464)) (node (lf 15369281669) (lf 14295916691) (lf 9445818464107210014928) (lf 14227767360)) (node (lf 7583703087) (lf 68725718556749) (lf 1153061708849987774) (lf 131955757547606)))) (node (node (node (node (lf 9518817198302440767492) (lf 138554572243056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1564839) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 5435957257) (lf 55531042086981) (lf 131407143526567) (lf 3309935)) (node (lf 87971467575436) (lf 6241755205) (lf 132507057873125) (lf 117658213859356)) (node (lf 468400752277356552) (lf 531476438915366982) (lf 8523817079) (lf 15436636262))) (node (node (lf 4630683653) (lf 104466155389082) (lf 141302345490641) (lf 3211559)) (node (lf 3025491222364862709779) (lf 98530627489893313900199942) (lf 66527500754985) (lf 1105987)) (node (lf 123705863954589) (lf 1958095) (lf 69826438324271) (lf 14362001448)) (node (lf 4094042149) (lf 123709622493385) (lf 8523833451) (lf 138551887888456))) (node (node (lf 1122313) (lf 69823216705583) (lf 15772459235) (lf 3293509)) (node (lf 14295474325) (lf 468418346611163144) (lf 128108541542600) (lf 16107233392)) (node (lf 15235080355) (lf 132506252353737) (lf 62129856946225) (lf 123157785346106)) (node (lf 7449600047) (lf 53332555817045) (lf 2089087) (lf 17046683727))) (node (node (lf 253959) (lf 4362584112) (lf 130307497681061) (lf 3195219)) (node (lf 1269787) (lf 876611) (lf 1941613) (lf 14362001432)) (node (lf 56627600613411) (lf 8043744303020015894674) (lf 9445818463007429755056) (lf 15435874368)) (node (lf 4362477609) (lf 105180088500219139439820828) (lf 141304359002337) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 1531963) (lf 140202833862815) (lf 3162383)) (node (lf 11879456909) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 3219847)) (node (lf 4228112411) (lf 7315496973) (lf 132507057823949) (lf 131951865233436)) (node (lf 7181000739) (lf 122610110881943) (lf 8523800663) (lf 1597560))) (node (node (lf 11074117765) (lf 8389107771) (lf 1153045214564909216) (lf 3326247)) (node (lf 945840594210685075) (lf 7896134315035445444742) (lf 62129454227497) (lf 1695879)) (node (lf 123156108132496) (lf 53331750395921) (lf 110621361574202983892762670) (lf 16107044904)) (node (lf 4093943821) (lf 123159866671304) (lf 2072701) (lf 14362001487))) (node (node (lf 40134926082057) (lf 11732696719070832476190) (lf 15772442787) (lf 3260743)) (node (lf 17044108140563) (lf 128106595147973) (lf 7315742819) (lf 16912539772)) (node (lf 2751766563) (lf 5839167571) (lf 508967238281003056) (lf 12483231802)) (node (lf 12819226795) (lf 51133398294557) (lf 572024230805094494) (lf 125358553464916))) (node (node (lf 1187975) (lf 680003) (lf 1062977070778040484) (lf 3244381)) (node (lf 102814874558611) (lf 1794253) (lf 68726792478821) (lf 16107044888)) (node (lf 10847144907794593103878) (lf 51132995510293) (lf 974899) (lf 17046683712)) (node (lf 7583834161) (lf 1826911) (lf 141304291786976) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 33539064487979) (lf 9371954918371161129118) (lf 3293455)) (node (lf 7674638256168252833928) (lf 117111478853765) (lf 1908841) (lf 10470088732)) (node (lf 10805829787) (lf 15906480269) (lf 1957999) (lf 12482723880)) (node (lf 102816082649251) (lf 8191327264458147414166) (lf 2089207) (lf 17047249022))) (node (node (lf 73735) (lf 68723839311901) (lf 6913040483) (lf 3244351)) (node (lf 15944596496389) (lf 44535120453701) (lf 66528037642313) (lf 14362402902)) (node (lf 6644080675) (lf 62127843385361) (lf 132507192058031) (lf 12482773050)) (node (lf 486415150853947404) (lf 8255152219) (lf 68727664902204) (lf 15435874383))) (node (node (lf 109960357789828) (lf 140200551866543) (lf 55531981545509) (lf 3244363)) (node (lf 10256777031044682629126) (lf 8560262138234951729288) (lf 7181459499) (lf 327704)) (node (lf 6778331173) (lf 5839151123) (lf 132507192107241) (lf 1597504)) (node (lf 16040583343) (lf 53332555767837) (lf 572022031244836926) (lf 138552693194836))) (node (node (lf 1433735) (lf 1728707) (lf 1892455) (lf 3277151)) (node (lf 981871590655615122) (lf 1925315) (lf 62129722662989) (lf 10469310492)) (node (lf 26940786663433) (lf 50583239688212) (lf 811091) (lf 14228676692)) (node (lf 62125695639569) (lf 69825498701911) (lf 3195139) (lf 15301804132))))) (node (node (node (node (node (lf 548869) (lf 138553901154406) (lf 548869) (lf 548869)) (lf 3959840803) (lf 69825364418591) (lf 3350935)) (node (lf 1140957193) (lf 55531042054213) (lf 4353900032388126785574) (lf 3211631)) (node (lf 86322065875085) (lf 6241787981) (lf 8389501029) (lf 109961632350236)) (node (lf 3837138962656239321096) (lf 117112082825364) (lf 1859795) (lf 15301640259))) (node (node (lf 1409359877) (lf 12752216234) (lf 6510329948) (lf 3277079)) (node (lf 1812127763) (lf 8412634141899923931268) (lf 66528037642343) (lf 524295)) (node (lf 14966579355) (lf 909391) (lf 62129856897071) (lf 647208)) (node (lf 128655344099490) (lf 123709622509781) (lf 8389615723) (lf 126457259802696))) (node (node (lf 1237127) (lf 69823350956091) (lf 7181459491) (lf 3178821)) (node (lf 14295408787) (lf 57729796874249) (lf 128108608659657) (lf 15435874311)) (node (lf 11476967587) (lf 132505178579145) (lf 9372026984762365821102) (lf 13893058618)) (node (lf 7449468971) (lf 14967070875) (lf 17181941996) (lf 1695864))) (node (node (lf 112159850864772) (lf 35738289143856) (lf 486444291670442020) (lf 3211601)) (node (lf 13745371906056) (lf 876621) (lf 16040943787) (lf 13422362648)) (node (lf 125355399856260) (lf 14698602707) (lf 9445818464107210014896) (lf 14362001472)) (node (lf 35737416622121) (lf 51132995575837) (lf 1153061708313116862) (lf 14362280022)))) (node (node (node (node (lf 1106053) (lf 139654083887216) (lf 1106053) (lf 1106053)) (lf 1564823) (lf 123710025195735) (lf 3326217)) (node (lf 5436219409) (lf 55531042021381) (lf 131407143297191) (lf 3342703)) (node (lf 86321998758028) (lf 7315497029) (lf 139104396091627) (lf 123155772080156)) (node (lf 1400875) (lf 531476438915366934) (lf 8121147495) (lf 16107044931))) (node (node (lf 4630814725) (lf 4362575931) (lf 141302345490593) (lf 3227943)) (node (lf 10403094675) (lf 98531217785703672605851654) (lf 57731273269289) (lf 1597575)) (node (lf 123705863938193) (lf 1712209) (lf 69826438291503) (lf 15033172008)) (node (lf 3288637453) (lf 123159866687700) (lf 8523833435) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 69823216705567) (lf 15369789603) (lf 3342661)) (node (lf 14295408773) (lf 468418346611146760) (lf 131957033582792) (lf 983047)) (node (lf 15235113123) (lf 132505178546321) (lf 62129722695729) (lf 125356808634426)) (node (lf 11879702699) (lf 68725987057755) (lf 69827243663455) (lf 17047347326))) (node (node (lf 647199) (lf 4362567728) (lf 130307766132933) (lf 3293523)) (node (lf 10404368998033204142098) (lf 876635) (lf 62129722712165) (lf 15033171992)) (node (lf 56628003282983) (lf 1744981) (lf 1007735) (lf 16107044928)) (node (lf 3288670225) (lf 105181121531399715726917660) (lf 141304358904033) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 34638710399019) (lf 140202699612375) (lf 3211535)) (node (lf 10805715081) (lf 117111747322053) (lf 9076843046387410583718) (lf 196615)) (node (lf 4228112407) (lf 15906513101) (lf 139104396091597) (lf 10469965852)) (node (lf 7181131819) (lf 122609976631447) (lf 7986798679) (lf 16912449603))) (node (node (lf 13221601413) (lf 68723570860061) (lf 1153045214564843680) (lf 3244331)) (node (lf 1220629) (lf 8486430125394151096454) (lf 66527500738633) (lf 14227767303)) (node (lf 123156108116112) (lf 62127843418129) (lf 132507192090855) (lf 983080)) (node (lf 7315365925) (lf 1794139) (lf 68727732019261) (lf 15033172047))) (node (node (lf 79790579942186610048679940) (lf 12819325103) (lf 8634112179769926238370) (lf 3342663)) (node (lf 47830433718291) (lf 8560262142083443769540) (lf 7449960547) (lf 17046683655)) (node (lf 55528088969251) (lf 6107603027) (lf 508967238280806448) (lf 138550948364346)) (node (lf 16040452267) (lf 68725718605853) (lf 572024230805094462) (lf 126458065109076))) (node (node (lf 1302673) (lf 811075) (lf 1044961022799544484) (lf 3277149)) (node (lf 120407060603027) (lf 1794255) (lf 7315742821) (lf 983064)) (node (lf 15503515811) (lf 50583239802948) (lf 1007715) (lf 13423370312)) (node (lf 7583703057) (lf 53332690034775) (lf 141304157569248) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 4501284810151336230954) (lf 9371954918370892693662) (lf 3326223)) (node (lf 1204243) (lf 125907571875973) (lf 62129454243941) (lf 327687)) (node (lf 10805829783) (lf 1062963875027648652) (lf 62129856929895) (lf 524328)) (node (lf 129205167055019) (lf 9076798002144061571222) (lf 16577781975) (lf 13422420040))) (node (node (lf 188423) (lf 8389107741) (lf 7181475939) (lf 3277119)) (node (lf 46731190542357) (lf 40136939708425) (lf 66528037642281) (lf 15033171975)) (node (lf 2886000675) (lf 62128917192721) (lf 140203907735727) (lf 12482797626)) (node (lf 486421747923714060) (lf 6376087635) (lf 68727664771132) (lf 15436734566))) (node (node (lf 1155085) (lf 17114325167) (lf 59930162274341) (lf 3260747)) (node (lf 14429642899) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 12482723864)) (node (lf 55528088969221) (lf 102157552558725185994768402) (lf 141303419363565) (lf 13422362688)) (node (lf 1450033) (lf 68725987057741) (lf 141304358887615) (lf 139652204838996))) (node (node (lf 1433759) (lf 1859779) (lf 61029808365639) (lf 3318163)) (node (lf 981886983952621714) (lf 1925339) (lf 7584194661) (lf 102265050841116)) (node (lf 26940786647049) (lf 119311307530389) (lf 679987) (lf 14362001475)) (node (lf 62126769446929) (lf 53332690001951) (lf 3227907) (lf 138553766936676))))) (node (node (node (node (node (lf 286739) (lf 139653412798566) (lf 286739) (lf 286739)) (lf 3959840787) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 5435957261) (lf 46734143692805) (lf 4353927054535982366758) (lf 3244399)) (node (lf 720662262378037388) (lf 7315529805) (lf 7315693645) (lf 13892812828)) (node (lf 468396903785332744) (lf 118761551593620) (lf 16510632146) (lf 15302418532))) (node (node (lf 2483101701) (lf 12752216218) (lf 6510329936) (lf 3326231)) (node (lf 3422740499) (lf 1630279) (lf 62129454243881) (lf 1105984)) (node (lf 14966579351) (lf 1695943) (lf 69826572574767) (lf 1695784)) (node (lf 7315267627) (lf 119311441764553) (lf 8389615707) (lf 131954818023496))) (node (node (lf 1368199) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 10537312389) (lf 468418346611163204) (lf 132506789404873) (lf 15436144742)) (node (lf 15235063971) (lf 132506252353741) (lf 1974385) (lf 116560715481146)) (node (lf 4228243495) (lf 14698569883) (lf 2097405) (lf 16912449615))) (node (node (lf 253969) (lf 4362584124) (lf 486445941139210276) (lf 3244369)) (node (lf 1677901832) (lf 745551) (lf 15772442795) (lf 647192)) (node (lf 1368103) (lf 14430134419) (lf 8892402629997261095088) (lf 15033172032)) (node (lf 62125695688745) (lf 68725718556701) (lf 1148553160883421374) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 16912449656) (lf 1204357) (lf 1204357)) (lf 2023615) (lf 140202833862875) (lf 3178765)) (node (lf 360314359609655304) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 3252619)) (node (lf 87971467526284) (lf 5167947789) (lf 139104127639781) (lf 125354795368476)) (node (lf 3959808043) (lf 531472590289027094) (lf 8121147479) (lf 16107724912))) (node (node (lf 10000343173) (lf 35738222026781) (lf 1153045214564909264) (lf 3260711)) (node (lf 10403111059) (lf 98531217821735768159698950) (lf 66528037642341) (lf 13422878792)) (node (lf 88521290514576) (lf 53331750395977) (lf 110620845065368920025317422) (lf 15301640232)) (node (lf 7315267621) (lf 119311374647496) (lf 8523833403) (lf 14227767375))) (node (node (lf 22541666230281) (lf 11732417495893935505438) (lf 15772475619) (lf 3211591)) (node (lf 954848892909928580) (lf 114912455614661) (lf 1925227) (lf 1106040)) (node (lf 1017906985415508131) (lf 132506252353681) (lf 62129722499121) (lf 126456320278586)) (node (lf 11879702695) (lf 53332555816989) (lf 69827243663423) (lf 117661971955796))) (node (node (lf 647215) (lf 565315) (lf 130307497435301) (lf 3178845)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 68727060930667) (lf 15301640216)) (node (lf 10846892702916925472774) (lf 51132995624981) (lf 974947) (lf 983104)) (node (lf 7583703081) (lf 105181121517887267174711324) (lf 141304224686305) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 34638710399003) (lf 140202699579551) (lf 3244303)) (node (lf 14026940553) (lf 125907840344261) (lf 9076870068535266164902) (lf 1105944)) (node (lf 6375596055) (lf 15906480325) (lf 139104127590605) (lf 138548935098396)) (node (lf 58827831861283) (lf 122609976533143) (lf 17114783975) (lf 16913031292))) (node (node (lf 13221666949) (lf 4362575901) (lf 1153045214162190496) (lf 3309867)) (node (lf 15944596496403) (lf 8486466157489704943750) (lf 66527500738601) (lf 14228185172)) (node (lf 1335331) (lf 62128917192777) (lf 140203907735787) (lf 16912449576)) (node (lf 270242368740163596) (lf 6376104027) (lf 68726792364093) (lf 15301640271))) (node (node (lf 79791760605864921497911300) (lf 12819325087) (lf 1876069) (lf 3162443)) (node (lf 47830836387863) (lf 7969930299079227113608) (lf 8255299691) (lf 17046757502)) (node (lf 6778298403) (lf 5704933395) (lf 508967238012370992) (lf 139650460008506)) (node (lf 12819226791) (lf 53332555767885) (lf 572024230804963390) (lf 131955623329876))) (node (node (lf 1433745) (lf 1614019) (lf 1062975421309026468) (lf 3211615)) (node (lf 120409073885339) (lf 1925327) (lf 8389501035) (lf 16912449560)) (node (lf 15503581351) (lf 50583239802900) (lf 1007699) (lf 1597519)) (node (lf 35737416572945) (lf 69825498701915) (lf 3162371) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 4501284810151336230938) (lf 9371950412022486253726) (lf 3178773)) (node (lf 1543675923) (lf 125908377247941) (lf 66527500755045) (lf 1105960)) (node (lf 12819112095) (lf 663631) (lf 69826572574827) (lf 548904)) (node (lf 129205167022243) (lf 9076770979996205891734) (lf 2023655) (lf 116561655005256))) (node (node (lf 319495) (lf 1564735) (lf 6778806307) (lf 3309887)) (node (lf 46730922074117) (lf 44535120453641) (lf 62129453998121) (lf 15033491552)) (node (lf 3422871587) (lf 101553310987325458780586000) (lf 140203773485287) (lf 13087752250)) (node (lf 486421748326367244) (lf 8255168603) (lf 563017030879117372) (lf 16107044943))) (node (node (lf 9887797112474236461060) (lf 17114325151) (lf 486445941139456068) (lf 3293515)) (node (lf 14429708439) (lf 647245) (lf 16040960235) (lf 524312)) (node (lf 6778298373) (lf 14430150867) (lf 141303419347177) (lf 647232)) (node (lf 3288719401) (lf 53332555702301) (lf 1153061708850118878) (lf 125358687682646))) (node (node (lf 1695919) (lf 1613893) (lf 61029808136231) (lf 3342687)) (node (lf 1286173) (lf 1053962173398220994) (lf 68727060930637) (lf 10469507100)) (node (lf 57727649128457) (lf 118761551708356) (lf 549504032302579762) (lf 14362894422)) (node (lf 11879694480) (lf 69825498701855) (lf 3252619) (lf 139653278580836))))) (node (node (node (node (node (lf 548883) (lf 16107110512) (lf 548883) (lf 548883)) (lf 1343636) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 3288473609) (lf 55530236715013) (lf 131407277777063) (lf 3285391)) (node (lf 87971467575444) (lf 5436448781) (lf 8389501005) (lf 116558702215196)) (node (lf 468400752277372936) (lf 1761367) (lf 2023543) (lf 15435874371))) (node (node (lf 4630585349) (lf 12550750362) (lf 6510313552) (lf 3195163)) (node (lf 5570224147) (lf 56630687899719) (lf 66527500755017) (lf 548871)) (node (lf 14966841503) (lf 1827023) (lf 69826438324327) (lf 14227767336)) (node (lf 7315218469) (lf 123709622509769) (lf 8389615675) (lf 13422755912))) (node (node (lf 1630343) (lf 69823350956063) (lf 15504023779) (lf 3227973)) (node (lf 117108525670533) (lf 468414498119122952) (lf 132506789388489) (lf 16107044871)) (node (lf 11476983971) (lf 123709085556881) (lf 62129856946257) (lf 117660227125306)) (node (lf 7449468967) (lf 122060489244826) (lf 2072812) (lf 16913129596))) (node (node (lf 647185) (lf 35738289143856) (lf 128108474425509) (lf 3342673)) (node (lf 1677885448) (lf 876623) (lf 1071986469458690218) (lf 14227767320)) (node (lf 25841275035683) (lf 14698569875) (lf 9445818464106941382832) (lf 15301640256)) (node (lf 62126769446959) (lf 68725718491165) (lf 141304359002353) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 17046683768) (lf 1335429) (lf 1335429)) (lf 135252682260630) (lf 140202833862871) (lf 3326221)) (node (lf 10805715085) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 3187075)) (node (lf 2080595991) (lf 7315628109) (lf 139104396091621) (lf 126454307012636)) (node (lf 3959775267) (lf 531476438915268630) (lf 8523800679) (lf 983107))) (node (node (lf 11074084997) (lf 68723839311931) (lf 1013431976446263456) (lf 3309863)) (node (lf 14161240211) (lf 127008023060679) (lf 62129454227529) (lf 1105999)) (node (lf 123156108132508) (lf 62128917192781) (lf 110621361578709332567638062) (lf 15435874344)) (node (lf 7315365937) (lf 123159866687688) (lf 8255266875) (lf 14228774996))) (node (node (lf 40134926016521) (lf 11732696719620923834398) (lf 15504007331) (lf 3227975)) (node (lf 1237015) (lf 119310502125765) (lf 7449976939) (lf 16912449543)) (node (lf 1351717) (lf 1728595) (lf 508967238281003088) (lf 131953878499386)) (node (lf 11745452199) (lf 68725718605909) (lf 69826438225983) (lf 123159530176596))) (node (node (lf 9961593105864873607174) (lf 581699) (lf 1062977070778040516) (lf 3195229)) (node (lf 120407194837147) (lf 1695949) (lf 7584194667) (lf 15435874328)) (node (lf 10847144907794660253702) (lf 46734814781461) (lf 974931) (lf 16912449600)) (node (lf 4362477585) (lf 105181121531399715324264476) (lf 1157564759124345056) (lf 15033368672)))) (node (node (node (lf 1335443) (lf 67624193466427) (lf 8265145767599913156766) (lf 3260687)) (node (lf 14027071633) (lf 125908377215173) (lf 9076870067985174806694) (lf 10469212167)) (node (lf 6375858207) (lf 13758931085) (lf 1080994218402152652) (lf 139648446742556)) (node (lf 10994736881380318601250) (lf 9076798002144061571270) (lf 17114783959) (lf 17046683715))) (node (node (lf 13221798021) (lf 8389140541) (lf 1859683) (lf 3211583)) (node (lf 46730922074131) (lf 1646665) (lf 57731139051561) (lf 14362001415)) (node (lf 2617548835) (lf 53331750363153) (lf 140203907735783) (lf 17046683688)) (node (lf 486421748326416420) (lf 6241869907) (lf 68727664902236) (lf 15302516836))) (node (node (lf 79174032212100) (lf 17114325179) (lf 59930162520133) (lf 3195211)) (node (lf 10256777031044749778950) (lf 8560226109437932765320) (lf 7449960491) (lf 10469212184)) (node (lf 2751766533) (lf 6107619411) (lf 508966138500743216) (lf 548928)) (node (lf 16040452263) (lf 68725987057749) (lf 572024230268092478) (lf 14228062292))) (node (node (lf 1302663) (lf 1630403) (lf 1062977070777794724) (lf 3244383)) (node (lf 120409073868947) (lf 1794243) (lf 68727060930661) (lf 17046683672)) (node (lf 1035923583015338118) (lf 46734747664404) (lf 1007667) (lf 14227767363)) (node (lf 62126769446953) (lf 53332690034719) (lf 3187075) (lf 131956697071716)))) (node (node (node (lf 1089541) (lf 4501275802401721630746) (lf 1843297) (lf 3211543)) (node (lf 3422724115) (lf 125908377182341) (lf 57731273498697) (lf 12482723847)) (node (lf 10671579287) (lf 647239) (lf 62129856929839) (lf 1597480)) (node (lf 128654538793122) (lf 9076798002144061472918) (lf 2023639) (lf 117661166649416))) (node (node (lf 581639) (lf 35738356244527) (lf 7181492323) (lf 3326271)) (node (lf 10182981046450943836164) (lf 44535120437257) (lf 66527500509225) (lf 15301640199)) (node (lf 3615787041520735256611) (lf 101553901283135817486237712) (lf 140203773452463) (lf 109963645616186)) (node (lf 4228259887) (lf 4501428942933745877018) (lf 68726725247036) (lf 16107823216))) (node (node (lf 112710479126669) (lf 1144019321196232862) (lf 486445941139456036) (lf 3342667)) (node (lf 963857191810515078) (lf 630851) (lf 15906726115) (lf 548888)) (node (lf 15369281699) (lf 14698586323) (lf 141303419347153) (lf 1695808)) (node (lf 4362477615) (lf 68725987057693) (lf 1153061708850118846) (lf 126458199326806))) (node (node (lf 927837191354318982) (lf 46734412161093) (lf 4353927054535982596166) (lf 3228003)) (node (lf 270231922305826828) (lf 1679437) (lf 8389533805) (lf 10469531676)) (node (lf 216195324652584968) (lf 118761551708308) (lf 2023651) (lf 15033172035)) (node (lf 16107577518) (lf 69825364451415) (lf 3285391) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p2461464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0234cc6950dc11a4636686908d1f1a94347468d8d6a1de2340c6b90d1919fe36286808cf71a6433f466f8d8219ea335c6d50cdd19a634e866a8c831ab433442fd8d620bf22a1c6af0c8109de023827683b307642a142b5864a0ad2158c32505610ace19282b2855b0c7c15642ab863e0aaa154c31f05510ab613782ac855709bc15542a984de0aa217ec6ab05f9006e00d82fc8023004417e401980320bf200ec78d00391c7e3c0801c8e031e5400e46e18dc20072348c79100391a3e3ac801c8d1b1df400e46818f12007233fc701003919ee3c2801c8cdf1e6400e466b8e3e0072334c773003919063ba801c85ef0bdc00e427784ee007213cc279003909d613a801c84f709ec00e40098c82002231fc6410c7d18c632086308c4b1904312460f8c82183a305c6410c150d6e33d835a85db19ec176406f8cf601ba324c67b0c91111634684448c571a3431546218d1a1882327c68d0c9d184634886108cbb1a4443645f98d2217e2322c6910cdd186634886448c031a3c30046158d1e1a02222c67f08890d6e335835a8c2319a41ad42ed8cba0bb2037c61900dd1806308806e8bb7185403740098c0200222a1c5db09ba156c2a14655863a195232bc3230cad244611a88c482670ca409948278072209a442c49d110905c601e817082db00f40b6416f807a05ba1adc27106b5111613984448a5f0c8c297433f863a0cfa147c26d051d14b6191852c8a630c8c298440986421022202c3210809101e1908406852309b4148428d84da0a3202ac03900a9014e01c8052855b00fc15642ab807e0aaa154c03f05510cf618e833c86830c741a040d98076036206bc03b01ad0a8612b868680af09d415040418082015a06fc04301bd05de02281768a830ca42a04419864e10621b4c27906d10a8e13a82a28a870ca42a1445384f6114a20ec3270839105e193841688370c9c20d42b584ee0ad2158c27705610ace13b82b280b3010402c48df83a6237a43dc32710f5243e29084390901243646585ba9217166c157848c8c2f185c03748838012220c30f46878b321792126c5d30aa207942e88551022e07e4343824c8bf317e40044909896a12ec3fb490787ae16da482c10901560432481c44b0299122e245820e8caf0bb429686570d221a0a480c043008a1b542cc820e8d431d0c35044e78b06139a47fc5a10b6d23f627082228807100c1ff883a91f70dbc1b9439f888e166c24b4399873216041cf48978b360abc1cf4687912e01ba30bc6870c2d23e626285370acd0b6e02482da91e30d2447848f786a20dca1b7c57906de118247ac5190ba520be28c882e91e723cc25f84a70e5d23ce39084a90f4523c624c84a90ac214dc3b448ef84b6097403f48ed8b7623ae2ba837291d30d441c648e7866a155a472c4c708dd238e2d085ba91c3111c46d46a18d4201fa46fc4e3033d0fce1ab83f3071123762d085d48beb1a3c2fa80088c8f1a3432346098d1a182246dc5950a6e123246cc383070a0d741d748d78b4e23561ef85ba8cbf197c17648d382ca083a114c19f0451234627485c6919f0d741d2837e919b0ea41c248cb8aea0dd245ac283116923261f883a0918f0a9c24146138c2601ba462c1f104d5230e21c847e918301bc330868f0c2122fe1a88374917b130423848bb817622aa45cc335084d22de11682648cb3196417648b588721172459c283095e1192458c165030122be230857906ed22b614183789157014407348a986320432453c1570311229611582628cb719cc2ffc2ed0bfe196a451c05101c50a6e14d84728b7b16f4450c57308bd227e19a82c8913b111c2cd82af0986124a44dc45f0ae616e232ac32f06760bb402e86550d1e183244cc06f04a2225e30b86870c75225627b85b891270a741be489186be0e0a447c447052e130c239488d8a661134246488b88160d8c1cb488986be0df2443c509089211ba2fbc5f70caa0bb2442c43908bd220e34885f8910307ec43fc33b0aad21f62d085b8826713742a181d903a6088a097c12f00e604ca43dc123078610622ecc3510715175e2ec856b0bad21e63ea85ed0f9d21de1a7839a90eb15dc2dd425581da09541124873852e11ba438c5210a9d21be225847090db195c176486b84561d4a434c2370fe1136626c822090cf1d9c287876a90cb17a4431c40f0b2e1782430c35d06fd21761fc85d4823b0894113811d10b9217e2f485c490bb074403f485b888e11ba42cc3150b81215e2c5858d0dde0abc37448558a6e177a328c6870ca10e76157859b0739214e2d088518a0616e2427c5a70b75122e24585e4909b0a5c239484b88721274230484986be0dfa423c35106ed21161ec83788c4f1a4431347798ef20072421c58306f9210635a87af00fd20fe1b080b08e7b1cf4350801c907b17a43b2462d8d0e18b241dc06f05da184c348865690730d741ce483787b2108a41ac5210aa120ce1fc8422906307a4135482f87e21742416c35d073520ae1ae839690530f942dd482780de0154308868f0c09194e06482068c37194c301c06f0c06186a412c3df0845208e13e83768bfb002403785f90d22184a2fdc0090bfa17ea410c3630741207e0598206903b0a2440dc00905da17ec34686589033169c2dc4817825604a403f42f985f200721eec32f07ba109a40ac3cd07e6108a409c29706f9) (ReplayFast.packedGroup 6 0x25e44d78377128a197419f828f084a10ec204857d01a6080c2fd424f81ce012c4558955135e12ec0fb826b04d2085c2e384e90aa2155c191832f0c02184c4c1864313320a3c423413992f226bc3ae82ad0976093c0f284450272197419783d50aae0c2c1bc41398976134409c8575085113460f28051066a061c0e38554885325e44d789450bee190c25d81e506ee115c147842908b313ec2a8442992f226bc4a285f70c860ddc25d81e508ae0a3c0e3816782b2060209cc6750c3e079425d895512f204e41a8835508122644214804b02cd111628f827f91a215420b3c979135e197c4d7800902ce05440c0413983ca25544bc89af06ee25142228457027215f410185fb0bea1964321851f0aaa154419a84eb051d04e60f2813904fd115e025802b031104e60b38139030111160f28005000208142be827f84fe134c268855084ff07942fb86590c8609fc2aa8551066a115c147427f83ca148c0e3844508b20602127c95512f226bc309824f0aea16bc4a2865c849f255430b86230cf2184c037863d0c02190c25d89af133209fc12782030bf2101602580e6849f25544d784bb133225e42028351081210a432e89a70c4e25544bc89af0bf2065412788bb051e2112127c0eb049e0882214c32f07aa1082202c979135e15f44a2865d09a613441ccc1ed0aa109fe0028001040a09fa0e1c5890b5a263c4aa8975135e070c12185d50ba6268c45b899d073210a4336852b0a5224f420286750c4e19744a2857b06aa26924a2c37506120dda49ec9af06a2211c1ba830907d717fc33983ea8cdb267430086170cda19e42028351108e0dd418483ea8853090c4d189af12ea25544cd43998b1216b44c785c90a8a261c28e85f10c26185c20f899e838724ac1cc81c304931d942f6876a838716244d7897512aa16b44c7897911560384073804b085209242e98945038614a44dc82210af6080c1028375001224f24dcc979135e028c06c861f0c4e197407583d5108a0c042134429935e16b44c786130852263c2ed864f0c2e188c4bc899301b20d441fc83890afa174423d82aa9327184c4d7800506aa26541bb857d0512261621d865c873316244d7897512aa16b44c785c9130e184c07088ab01ce012402583990853080c10285f88733185c31186010c86184c25d8545135e17c41cc80d90bf222fc423898513250e663ad80cf135e00141aa80d3132a0ddc2be876304fa10e41d38769055e0b542148398936f26742024985935e261421e83530af926d62a289b38b9226c620f85f0935f09c41368376935b090413249ab8f6617b43de49a992aa180430b86430c460a3c00089a78096264606c80e2931b078c11f8262855b1dc42f3876a84ff12ec4bc898d12aa184c2ed89950bf2193c02888a3066a0b2c164835501a609fc15689910af92696075891c92eb25d407049a383ea09a24d0c11501c1267e32e8679080a22fc1848846933b0d4c1da83749337090c2d6898f0b92107c4a680e10be222ac07382690a8a012c0f186170c460364002820506aa028c4ca857d087224724c4c9890bf126664bc8984932f0d441aa8883910603624bac5ad022a25d24cac6010c26190c2fc835506ea0ddc4c9c309051d264621f865c931f0c8c19085d0931b09c4139857c9313080c4c4498381c2039c4bc892b0096184c30b8619130a188c4c180d8931716b41fe89749313054c21e836f0af924e62ab8551065e24e24c3c5ad049214942e94985930a15ec101820506ee0a2c2fc4985930e25ec4c288ae930f054c0ad85f906aa15f422c8376930b0a2432e498386aa0dd41bb83d5051d25b64b6873293031c94008801b003219a24bfc62b02e125f6290858f0ba125ee275843b08bd25e61a983c906e925de28e84eb0aa125d612585d491cb0a544724973848622924b8c1f704d525b64b6876c92df0a54261846e92db1d444b5c1e912b125a6018816292cf07dc4ac4965845a09aa4b1c5910fc5258622f8181086e0594247495f819e03824aec4b108bd256e28685c692b308ac13546bd80221af24abc165019e083a490c75f124121b6008886c92ab00ec01c80e292a70a9428c848c92a3091412385da929f0cfc2fb8660929b16b4121885c9297056422f494989ba15024a3c0bb07b20dd24a2c5ad10b9250e13e8460928307b427d88e6927f0f2449ec3d50cbd24ee19b832d125924e628e865c90bb164442e49378b1e14842e949358bb6193c15549338872120a498c4b7050622ba497c1450b09244e00889128f3300443cc492d87ea0ff441d492b809a039a494c051097a0622493c18f088204fa492c0190cdd248e1aa83749243006c00c80110d1d247e06280c10d2122ce27d88b2923b16b42e982210386135c03786890a59246e197883a923313a42ab491783ee09a248ac14f103d22960f488a49227006c00c873c90db006c00c867a8d7b006c35e4799803600643484795850a0de23c8c1ed0aad1e3618f861b05591e260f885568f0b08d411586fa80af11cc238831500ad1e060ac81888efb1fa425a872a8ef31dfc3d986bb0bf913b60f384ed10751dd607882248ee70e641cd859b05651d6622485848e3f0c541c146e18dc20892380c2570445125621e857c892312442bf84948dc303dc17b46bd80321a3235ac27507050076364801c8d631af438f46ab8da2)) (q (ReplayFast.packedGroup 6 0xc4402e463384562312313c04b02b6062209bc189026e061a054c0a90ea6189c0f4876e8c4f25643b745d982e2061a2d6c957030d034605b80d101c115c62a88557038e15b6460833c89af1f1c00d801100321aaa054c0a909ae171228fc3f10ba9135e3a284d70fb625cc3b044d98f5e1af226bc5e70ec2259c3ea44958b32177a054c0a90b89116e28785c085bf0b8c16f442983d606221f5c9210a261daa171c50f0a2a1efc00d80110032007216fc7f70f6e144c00d80111249092e2c685d884930d2421940eb809a0622054c96d015203ac39c422182a6117a0dec11301c103ae36d80eb037a02cc05d80b7017a081c37d810d020e016c01882210e9e02cc10385c700621d0439d869f0a26143c0318163010207a409a82690bf62542110c14f0df61d0439d869f0e8612ec0fb8929030209a40c4873f038a091c02686130bf204d409d816902c61cf40dc82e30e9906f60de874f0bda1d2411084b504321d2a110c74f125607a44bc87410d3e09a412282470c26171c3a0873b09d2143c3a58159115e0a244c2845e837b17242a285f1083e245c25d892b0e821a7c46881bc842f053c49441bd848a07dc2ab855103ca148412381f712a2180c3158667067a014449481bd030d03ae3aa85e90bce1d243a786db097607dc48b87410e761a7c2e384e9110215440e480eb016602ec05b80bd040e1bec0a7810d0302016c0dc813b09ae17ec319819681d703840898898815325b407580a90db908560a781808387155c49c833b0c2502a64b980a8837b04dc0b840d7928a0faa054c6f70bd2179c36e86eb0de207dc4b286d7015202cc36e85c7040e0434274814f00b608ac0de40a98dba07dc25d89650dae088437286930dbe25e405485c709d2070c44085570aa20cbc06b8213038e184c2ed865d0c56146c0b84213830200940c341c3826a13a409c8207021a053c02d8181027606e209cc0c1018a1a6206bc5f90bf6184c28f865881531b9434988d1097607dc2ab8335110225e4000820506aa245c135823f042e090410a89930c2e02a42c6862301ad03ae4b68139016602ec05b80bd01d6084c0e189730491070e05984bb049601340fc81c2849716244c384bb0b5a263c05982df03da16b437e8757040e1a8c0868107029e016c018892903021d6c21485f90c52184c0b8824b126d10a60a7875f026a063c0b4868f02c606e43b482e381e6256c274844712de006216fc243122d084e21484bb088a07dc11082df021a171c1038213063200c4040806285bf1c2c2f487168427171c10384e9029e155c2a889290312060418e81c70072184c300806f0cc21a2419e82df05c617e40b4853081d702ec059841f08b617242c4898b01d626d41098081009a07ac0e184b5097e12a437e85f1040e1d6c3b38769021a00c4287844712de018a109c5c90be2084c25a87670433143c2e34213817a16242d6898f0b9217c435180b7042608642e342e980a2061210cc7570d46143c0ee84950ecd084e05d85c9016617c42e386fd020e03a4086805b040e053c2c485ad131e13a428781b9037a1d9c10c8213110a24720bec3c9084503ae2c485ad131e262c05b80bb048625342ea89a3122e09a41fa81e309a2184c30b86270c4603ac174817d01b20392174c5ad131e13442ed864f0c2e188c03786890c26174c05e80b701b203940288179055213642fc827305d2120c29644d98b5a263c101891d0882120a268c03b0072039224ac9890c25116e4b582ad0976171c27481ed0aae0cec05d896b0c7a02f405b80b3055a12ec2e384e90aae154419784e90d461bf43ab8207021a053c02d8181038e06e426b84950276197c2fd83c90bb60fdc21141c3831206360a78206827325b40e1892b027210a40c68445907a1dc2214c285101617b43f942858bd2179c3f6418d897607dc110818d049f0c7419185548443090448b418d897607dc0c685c709d2155c0f2c30306020de20c6c4bb12aa07dc4558917047e18042e3866109d20cf42ab41398c7a26bc4bc81390ae215ac2b6856f06ee25140c6806903ca0ab425d80e10226034408782211156039c02585c7092a13a4325865f051e135c4bd817b0aa107962028241122e09a445580e7134205ec0be84250b8e0cfc274866508be191c147418d827215bc4a2858d12f206344b381e50da6179c36341e5915610a430086170cc219e419f84090849065613c827b0b09063609c856f128a0ddc2c5858d0ad615c415684bb031a115c145828503ca26a20c6c4bb031a06540f28444832b2554300878d0c8613641478051113d063625d895512f226bc32e85f70c26190c268828f01c226e40ca818d044106560f281c50392060422d8550827325e44d78955027201ac45580e101ce044c08a80d1021e012c212842307aa093c13481f7067e199433185fb0cba080c2d781950441093e4d782ad0976093c2b985750b5e0ddc32f85f70012190c147815309f6117a127c9af049e15ec11084950326197a24ac18f0011093e4d78377049e125410185f50c860a3c26cc15912f5125626c857c849f197c2fb80090c86080c24a828e827304e4127842983c608fc134424f8c7a039c02588ab01c2255412784288c7b0c741908424885325e44d786010c26185c2ed86430cc219e4311863d128a10a42d7865c8c7b0d441aa80d88853) (ReplayFast.packedGroup 6 0x11c1584933893e24ca50fc36501b60e8250ec337084d231e24f8439118d286e1fc885d0aea0e2250cc5a10ba1136e12b85de8327146c0c984da942f0da42c241278bbe17740938416941313fc43e40ad815a282250ac58f048a14ac2e94a1391be1792508c23710a5283e1bf837d018609d2506c1d1033d282e21c849b08bd243e2c7890e9413047c06f4a07881a1782502c44d0a66125a436c5a111a91c16382886c94071f0c28685150f3128063e185130a161e6228fc34f0aea147c1e349ff8b2e1eba4fec8cb0b6d27ee2d184f10b710f361e683f50845269621d89a493b70f4c4ed49f98bea190c14649f7824a105a42ac5e70b2a215242dc4c110b527d628985c693e714cc226890a93e314cc226848e93db27b43a849858ea226143a584b50e3126164c287530ea21c6425d82190e9d27be44e874693db12ec38c49eb810e02242ab48e1898223824f4c0890849260e2d18982880f19d420349e787ae108a4f2c4f102a6206a4f1c0c906fd278605980e693bf02dc05e85f893bb0f2c4edc5a50b7527661228247107513b613e838283cf079c276883b0b4616e24ebc5250a3a20ea487c49b121d27562b985b693a708dc13149d18b3a05cc10749cf8b8a15742e349cd866a10924e5c6010c1a01724e0c5a9138127261a88388938f09140f38268938b0d741be49c38a4224dc2eb85a9125927062d5883a933311840248998937f11342c249bd8b56174248dc33b123526ee19a84bd0aa926e61ae8584936b07dc49449a98e86143428a891283af0e0c23685c683ab07540eb85de934f1934154499f839e051c0cf499984fa0b524c8c2a9131b193c32c461b890211fc0b5861b055125ee01a82a28173012c05c80e68c1f13cc307496d833a05324b2c6590802176a2fec0d501a617f24acc29708e6160c1c0495389560a9c2c982c7059209f4195846f0ac210dc28c847e91e316441fc85d091b716441c489530ba1215e281894a905f11742bc8372903b0f3c2dd462581b60d941ce424989a615f2087c3d71065002639e8009093212d425f84a90976043c3a2874b0e9a1d3c39f87410e761a7c40e83d7079e0f843a482490eaa1ce42d082370b7213d4312424986921d0c2f585370492158420685110a12244a40ec81d0eaa2614471481d888e1d0c2ca88db055e1d1c47b827d08de11cc288850902c2057c4898277043f0d9c2c241b58c06141c27a83cf0cbd043e39e810f036907364188760821f002425d84a9097e12d424c873d0462043c37686e30dde1bc436e8447039a087c29b88db054a215c15786e906a20e2445283f1047a178a0e6c6dd0b4e073410fc9730ded07362f588290dd5043e39e80090462169c08785bb093212d425f84a90976207411883d7079e0f844cd84e90b4e12fc24c81cd043e1d6c3b88765069209242c4882f0ac1087e2d3896b131a26b44ac897309ea25ea0e6c4e9095212fc25a8499043e23c44b5898d135a25940e687b90d861e1c27a883a839b16540e6496589ea2412478c4bf0eb623c43b241cd888e14dc24785610ac60d340e681fc920b1ecc4b6481d8462169c3b587f70f4a16ec3ff89731016165422386c907ca1c4440c84e9114e11bc0b0815f04ea030408380af0b09043e39e82310b4e16ec39e8009096a12ec25f84a9046220744cd899109d2169c24c83e5079e0f844b2875d0eae1a943ad87690dfa13d40878447114e020423788e502c2057c031890504e926464b2876690530f5c2dd481d92ca1daa10fc4990f421fd43be83490a6e1582004c0090e72087c418462592d62662307c43b1295087e0048990840b088440e40098e7a0024102421b8c4a19f2102c6e70dba08bc2d385bb07c20f3c2dc84f5135a1b9436f898d0d2625ac41d400980121cf40dac761045e20c20d3c0c501821a32087c4d1021e06d20c7c1c7038206020abc5a7046620a2071c1c10cad002639e85a7001208c42dd40a38a6a1772004c73d133e169c2da83e5079e0f8428184f510621d743ab86a30cbe043c0da804d03d604dc0c481a702ae002410280b7043e028c071410f8cb2043c05b80bd0bf6080c0c7821f0222086a0dac65f0c1e196430181dd021e02dc05e81b50bf5043e07380e11156043a4acc32312b21f224d2c659087a17ea4cfc73d1337169c11885b89333078c41d8993848e09920f1c1e3048a098a4c8c9850e792626262859d089e05cc2474985846e1ce20adc28b02b622ba0c1c1710305260e27a85b892eb0d4c1b945298a52174a4b2c5a7045e26342dc85bb07ae0c3c1e784f5135a25944b5896d12ea17ac4bd824304c925ee3698797107525d6363878b107525b635d877f107525ae0fa826a92cb0c8c3d987bd12b217ac3e449598b12090c2e9495580a20b1a32dc65b07d124f62d38231043b13fc2dc410f809626bc32f85f70c4a190c1478377108e15ec1aa80d90226043c10e49398e16030406286b0924b16642c2491d87c213f42db48c184e209b41b9445788ae0a3a110c43d0441229e22384c308e1227e4aa89af107521160598822907b1ed43c186bf10751cf6054873d0e311ebe1b185848e7b1cf42e287348e7b1cd439e85e70e361cdc3c6c2430456099239ec71b0c661cc235ec8d1110119b602588a68c9707a413445ad8b5a0392188c2a9090506de2258474836b05440c781b7036a))) (q (q (ReplayFast.packedGroup 6 0x2b8628a85c68c170de421380e70112079415f833f00aa182c3334a4593062912482c3cf120926564ca800501b20fe44238725051d2b7e323828c95bb0f54197842695b703d453e4ad98b560fd42ea4a8d86122a32521c297111e290c1c04a698be2144c5344ad7846e0802257c4af09f60cd43c448c3893a230a56ac4b311592b4e1fe842295a309a40458426959f08d41324a698a1629a2090c2230242089a566c23904c92af62908abc8243048407c4acb80e6018a2e5c439093a212c14182890b962aa4518c1ef04d1172e2d485cb14612b264688884958f057c0b08690958b057c0b0867e9587020c4e54a9b8baa175c2d485ab0a422a6a019c0330545274e0f489d2951f0a2447b8a8d861e119247dc387151a2a3c42e831f055616a42d588fb0c9a0f5432e4ac182c2057c3344a939526081a55fc28310952af6240857312f92aee1a783889573044c1c54ab7878a0da255ac4390942215a559c297098e0b4a558c08b084905f61fa817c955f1a0c2974aad8bf22aae314816c858f0a9c16346b584f21ad2554c5d3142a149c49646e18ae6172c24041cf839e1b82138c26f04e21dec553c3f907112a964e0857c9547171c2e2850f0be12a5654c8a9495430a9c3814a9f846a20c254ec225044603d40ce801b0b8a27d42f84a9b84d21c9421281f5129d2a66107814704452a5e0f48262952b083c11181cf02ed2a4e0af81610d1d2a461fc824a951f0fe44e44935863e24d2546c26f0b221dea4c6c03b007e23a435b48fb87f221742c888f7084216a42d582ab06022632030c061021922b614188fb11592a2e4f9825500fd27ce2ce817504a6083a058c36501b602c443d89f287370d9406d839b016129ee2278a7a951300bc01b82d690c30324430496392c6203a543c03508e52a1602f810c94fb004400d8a7c950700d423a4a818826179253fca03114d29f600c869894f705cc2494a79882e1792071c4cf01c5113629e844d092d29de53b858b0b1a1f7a53bc7e30b26200253ac37f059e0e0a539c5e70b8929c618482c494df095c1074a6d853a11ca535c3650b091a06008801900361a02534c0190022006c358429d853e0a74533c2fd14cb006400d827494c7006400d80110cfd298614b885b00fa1f8252fc44b0b0929761a48a5694b7012416a4a598bd217ac4044a578a6e13142b0464180361902063c299018e0e121f5c76b0a160faa52ac4bf09761e92529c5e708b5294629d807e949f044c0724a4d815a08923e1c67d081101f61ae87c2802301f4008401980fa006200dc07d003523be03e88ee823b01f408e407f80fa01fa40bc07d102d25ee1e5865c90b3111c238439b90f60e6a3e5c37d006a0dfa3e3c37d06fe21644bd47c3874a204a3ddc36314191d7e095810c8e870a5c1c2472588460c0c212468786ca082a27ec03705450ca615d847e80fb01f43924327854e0e22192c4fd0b7d0bd60a782f384fa1192150c23912e101f63af82a100fa08dc4b8407d80fa1d7a177c4e9037101f63e382a10f8612ec17982f505de07dc343823d064e1f2c121874304460a8403e82f50b8e13a42a885210f7616740cf83250652052c0a384968d0f245c1504327864e0ca43434a4b8a8a29262f885c4948f08840b84a4382be05841b0827894830f7c4cbc23b11c5207e2f685c28543207c3e382a10b8d207e3af8237103d082e0788775041602c240fc8310e491efe0ed826a8f6f207c49542a18f7e0bcc2748725054215743db82e30f8e1d7c0f4823714851ede15087250f6e1d7c0ac87c30f6e12642748325065207a444287bb0302252c0b28437148122c6141846485431f0c39282a10ebe1edc25a84e902b207a444287bb1162265a150c4e905e60b8c3e3875f046e16e417982f5064e0bbc19485a70b420a843a14a4583de20ea521c3270652098c43e823d0bc61f2a150c2a10f9529062ce8496947f0f5c2df4a3d8e6224244034a3b8e6e1cbc41a873094731c9c3e884b50fad25fe4bf89508937126c51c87f5094a1fda51cc4a109621ffa24dc72d0e62126c3974a3789ee119251ac80f0fde17ac4034a33820e042c047806282b702f40ad4923816e248a2a3c5ab07ea17442a384208cab19540dc4a31924e11fa517c15f040d28b62ea81c90ba128ae02680e4945301bc3444a278a1211c2512c0f50449288e30b862301b1288602880e4943f144428484d68f0312dc3c041d583aa083a50dc0f50215283607a83c693f3160c2374571807a15c2493c26f124d22d613888b4801b004c006496d88a225b24ebc045008e12424cbc32506521242100c3d711c507fe0ff8075040109364c7824c83cf07ec0f34995935e26522b8c24f0ae1250625e89408a3f15bc28f493b864224ea2c8c5911435264619189d692370c7448d45fd807617f24b2c32112c9100e1908402925b0c8449649278642264246bc26d13f122d601d8996846708cc46b481d8b4a2072101c203124d127e24f88b4917b111c45e496f888e25ba472c51111c927ce2cf8a1e922713144f9485b8a1e216a0d3c0c9034d0b8e28682e28e871d0c48947998f861e6215ac04705690ace02382b287231f2c00883908dc3051c0bb4395894a07dc0c043918f96006c00c866a81ef0e541c882d4801b03dc00b800d05f61b84506822693230fe41fa899083c313ec0f085508563) (ReplayFast.packedGroup 6 0x16e44b588e3061e0f3c4ec89d28af71bd420286f0857b0f8415e456d803200443204529826e176209cc715018204e2266c26d04e61172250c09b0bf50e5625281f7072a06240b58459809a01442b64443807200f40c343c583e211620a2c14504f504862c28121078a089a202c23714110dbe137827308fd0db61a8832685df056427d8a0a804b10e4250894a8043009439582ef0b9200941b589d30fe20db4010433182be21ba177c3310b920094177836d82b22a8c3f44331804a17241b5802105df1fc4123824510d2238c4b5898307c22412025c64708ad0096025802504ca06a4134413982721c52012c04b029e090c01286db0d3e0cc438c40258b92012c56b823d029e0bbc1b68735044a081c05984d1047a012c2e4872301ce00941b783d90b8a171c37c85f10a2623f41d8c0f513010dbe1d8860a86db17240258ad705de13440a78331840e02cc31e813b048e091445580e112562544323862102b22652177c6f50db22a8c0ac86ec8587247c389404b8b920dac025417f8076288a09dc0bd080904e606286aa8097008409c804b02762b5c39a413b95ae07a42688245048e08f43c987c5101a09ac11a871505de0c1c09d804d145605fc0c480cf02ca12a4107859d100504ee40682430ea61f143c98245048e08f44a886030c8e188409d893f058612d430742c38f8a1fec19880b301c20b0c0734331840e05840af832d8eea1aaa183c051097e062209dc1e9047a248c213842307f204ec18283070372062c11142ef82fa12ec0e18add031213bc026883a857b14042db41bb841e16742cf87de8277091412389510c06188433380d914420cfa09cc02101ae03ae325873481af08dc132404b95ae1bd2010c0210096020e54f872a8097008409c870b0fde1cac04181e912e608f412382450e920894078822301ae24ac35d87ef0e160894078872b0f66039c0258a9d12721ac410381610fd21df445782891396072a06bc72b0d761dfc3d980b3017a02dc10381430d6205843f4877d030206241b7804d0ef2088421e813d0a0a2a92041c64b0e55017606b88ca80b713944cf40218a5204e4268813b07aa0f641228247048608f431e805b04c207bc0f486010c1a0174073802101050176121823d017a0174041c7190446171c0c584e90375016e1ec8243047a09ac15e805b016624ac073808303961c6202dc243047a016c4c280eb0e31016e04081cb0446171c103805b010a020c47e8143084a03944cf819f07f2033c03d8131021a1c242cf820e857b09ac31e83c907aa0f641228247048608f44a886470c420af4073889f0042072c4c2871901c2039c31e860f11560b0e0258994804300844e542bd848e0914300860d0c26180c121823d017a0db402e81cb130a1cec32f89c113be110c2be8719027a06020e5c2230b8e062c177413b827204ec2944191846a09aa09dc4d1048a091c121823d1182248c31e817d0846109c1fc85cf065604ec50e833103de0224042826b01ce039405e80d90c3e188c30c865d13be18b432884cd0322110c09a82a9037213a4279828f06e615ec09f81cb031211fc0b741cb893226142e182230be2237c0cf81cb0ac904ee21185cf07f2109c31e89231182091412389510c26188431580d901c2039405e89df027607a441382bf12760af416183730322110c47d413b8c7a091c12286131182248c21183f912a2188406c80e113be02f405d80e50c02183430186670c56173c2138243047a09ac518832d060e0c1441381b9031604ec0c08223130928c6460892d00ba064422181b909de0cfc02882bf057a0b0c1b988fb88fe15ec0b7813e915b02942be452984d20994294823503d21be2294c5291491195e0f882688a531514325826504d205f447d852907aa195c1f883fd07f21ca4518871d0d361c8c45645298e4209a40ed817d0e3a1a6c391854515a6109c568832b0a520c0418283730aea15e42e984630a321cb428784c70ac923ee325817d04d2099438e869b0e46151447d83d50cae0fc41fe83f90e5228c4456c22b03be1c64456883a8caf0f54399871d0bae17540e085a90cae2a8c564872c91f709a438e869b0846109c1f883f90e5208ac0ef8719127622b63dd84cd13ea26022e5c4b7115914a619f86630cc2197430085a90a51157e0f487808763091c4e38423084e248c45c83f90676254431080d901ca0384011882687370da405689bf13a227cc0cf41e580ea04c209cc6d90dd6292c378839b03ca08f412186db044608942af80b306ea0d3c1a886e90b3e16140a58139076107961cd80b30dd61bcc52586f10d261b7c37281e507b21b5c09c8aa30dda24c437185cb0dde23ec26286e90b360abc53d41e5816625e437886930dbe1b94568837906ea15d42bc85d303ca1bb425a88ad0b960a2422f818f099f133c32b41e581660dd42ba85d506f209f434986df10b61bbc55481e5084d0e6e3758a4b0de2192c11e82430db608941cd855f87b2171c36b850b0a262b6a1cdc6f30dd608f412186db040e088c0a18ad50dda17141cd88330dd22b9c26282af15362a242af85c695cf2b243774ad582c21a643ba83b1953e1b5a1cdc6f30dd60ec43718ad50dda20cc0b086e90d32167c1cd434b80622a24085810d069604640984a9b8b3629ec05886988b97172c54d4ae5922e1b62571c1c50901)) (q (ReplayFast.packedGroup 6 0xe7e1e58378873721f44718983072b0c3c32d43798a0e13d432f436f8e662034196c23710610b5630086610681085e288846e842710fc23f41cf8f96283a0e5c3b506ae0e220dcc23710a1062e2248a2682a700dc13a4101848a25fa07cc0cb01861a6201fc03f007a120a074c6310d1502ae280845c809702ac0258719019b090c32b40ab8cae02ac066890506f2012c11e8247048a088c391869b0df228942ce85c711fa07c44c0899f05fe083c06780e1016602f4103814f03962b0c07240ab8cae08f411280e904460de405484cf019e0334025872313e627442ce80f9070e02ac0c840f986d602bc4df819e819b2414054804b0a8a172439784a301990376272814b08a503362e384e903e228ea055c2470b120de405d89af09a2271c010841f03f6098408040a98e66012e025891680bb2b1c53f404b809616242c788010b92258c48283790a8a08f412187510156292202bc1591369012e48b8021083e0de40fb89050b620dac11e8247048a090c02b84790b3a012c3a8869f0e8212ec2d68051009a227c300866107c6173c4e480cd0df602a4095812904d61a8439d81751195012e02b859d048a091c11e8021083e0de40fb89050b92088c02e80ab0976185c12785ad00a20134300866107c6146406e80f9088e16141a78365009602cc103814f028605840c0827702ca0e7a07cc41f0a8a171c46888fd0a2e155c17f803881bb07dc1278618819b12ec0fb8379049e185c1228247017622ec267892b0c3e012c053817e815716741b580ab088e062c4638585040e0d941b180cd14062a0a055c6cd044608942ce85450ff202ac3898775144a171c47e81330f320c4c18a899f02b226d43d382af074e125c16a844f04f6247c01782068157167407e88bb0f4e0abc1d38625111603e406e8123112d017611e822500ae167423c8245048e008420f837903ee0dac05689d1041e059402280af0b0a111c02e84bb0302053c103898d030e084c12780b30156014402689af032a1804062866107c6147410b87dd0c1a1c2202ec0570b3a0dac11e8225015e161422380ad041e05943f1815300ba1c4a057c0af156d01763e0878f048a01743fc4153844a088c2ce8775144a0e6a02ec4b106f207dc05c80bb099e24ac0c081530bf9015e12180570ea21a7c196874c80af08f41bc890500ae167c54a80cf0086036c02e81b9099e185c196870f144a2b844ad81bb8022006c0ca405d80ae167c1bc81f70a8a126c02e8617049e0cb430f87f480bb200417787f880af08f411181cf044a0de40fb80ad00ae017422a81b909762634127832d03760d4402580b30176081c387814302c21dd433f404b92560ddc4a2804b12a10cb625d81f706f2093c12282470042107c290836f0aa215543058305072a27040a787b6837324144008521094a171c0fb862c83172894570895b0f31017602b823d0446073c1bc8225015a062c12282470042107c0fb8545093601743dc81bb0fea25dc10b80b3040e053c27d818103722a3c2ab80850ae1085e1a8892b128a0cb444f838880bb19044824057847a088c0e78379044a02b4107857f03ee15141b582b70996017410b8207150e015a02ec37903ee01743fa8159125101761bc84bd03ee093c010841f0a42110c494814f040e0dbc45d80b300ba182a482c54503c61624202880c91f708dc2dc437986f2162437948cb8e9a1d2c4f7873e918f166c2238a6b158d0de62a2837888b3077c22c4395863a0e5201cc31d007122c62cf89b889df12cc458419389de064a22cc237148901762d0805c807300e422c448b8b32122a45ac0d501c916be2c78abc84e709cc4d241938b5e064a457c5ed0b891b862b586e086db164c1b6489f807e24d2437c593118d1df62f58a5c8ef3165c54046798b3229ba226c59508990f462ce8a7a862f143c50f4033862e00ca1d8c6f309761b621bccae504861b6c1e886f3047a078c01083b106f2098411e82470cf11cee1308619848a254431582ef0c3119e620f86d70db228942e384e911fa155c53e82ff0a2a1bb40ac8181031222cc0448570876312ec25686f90e5a0894570895b0761185e01c803d0d3607dc2bdc4bb030d0f8e2a88555060a0cf21e8c23506f10efe02180dd00fd0de64b886d88203185c33c857b136e17441df899107c604041bc43bf86a60f441df464183ee0c36290827e82030c34080457b8aea15ea316c4e90aa115ee4a289c0899f02ec070432d9342267444f405d8b5216ac2ba805c83c715ec0f18735101207dc2678269101a12ec0fb88030f8a1b3c010841f047a090c12282470ea616744b885ad00a21ea430f87fb088e130c11a87150c5a13a4453833102c20cb2316c0510f5212ec3e286cf0aae154422c851906060c0448588f70fc9187e12281f7097608f42d6804d12a218ac30cc15909f6291c0c0460d92a2091c11e80bb01c2033c10781650302054c2fd88b5124625141e889d8899f1bd40f1c57b0b421014398878b046e25ac47181e310fa0f841e7860d099e174a306c78b0f7a1b1c27a89d880ab015407245c392ae03922bdc021083e15ec2e187350d9e1f1440484a503ee14842aa8551060a09ac134824703660e52305c521094a07dc2a88555060a24dc50a824708b20e540a785d993c2081a2e1c5a1080a1cc436387bd0f1608dc2dc84f50b42) (q (ReplayFast.packedGroup 6 0x8e3d881a4800f214439640038046012c00187550482012c3aa85a7045e1e5c3e486d3103a16ec1f083168007017c011823d011208fc12080030b4e08bc40e85bb07ae0f843d9877f0d760c5a001c22f04d604042d3822f0006001c4c685bb07c207c440e87bd02ad001e2c687e112e21ca2001c1010b4e08bc2dd85b907c2134400187bd12e21c8a001c38703aa07ec09f89710a961534300826f0006001c136860502fe0b1402a41d5903a055e3c584588203169c1178599009624042f581e710c617842ef8a0707e214dc29a8a77131a055c2dd85b907c213a40ea810104d5075618f89c90f6104061a6881d01020dac080812b011e1bfc384870f0e0a13c41b6831b0e1a0a54381410180121c7422c4089804616c43a080890e9215fc13581bf0202045c4f3410187ae012c1854089804616c40808089037e15fc135410180be008c2d8823d0226045c125874710c617ac2bf821d0e9d022601187410d3e166411e804b1202017c44c8251010218e4323862103ce1d3c0fd821d130a0c943a381d50202179428c85550aa20ccc04483390b6a13dc07388f7017a0a3a080c36b085604020eac5990bc20fc4208824b00fe033c0ea4325870e103c2f285190aaa154404485b501ca248c06c421d92e21c620f3c5eb0bc2177c2088a50827f207419281e704d5017e025880f004608f43a8805f02ae1c4a02fc7510b4e08bc02f88290fdd017e3a885990b4e08bc025836b027e087420f86cd146a201c2f085df140e14dc29d85350822200440b879900fe0d1402f8435075a1ccc55a87f90a220a5418d413f883e0e1c10e813e8047008c3e08023047a154c31e87b28aa7012c3e4831f0642147c3d88323063a218c2f587bd03e213fc2a9451f8b1a2722280c199033a006c40b8a8500fd02664808098892b0314348441b840e033c194c0b301c1008e11b8022813303140ca4059885e02641d38058858303140b08206834b1dec35b883a82df138c4cf4023804609aa034c3e100d104fe51a88630fc5008e0f480230e6501a628385be80471404135804b03e207bc0f48211103a260c20d85bb0b7e15ac2b985070a0606b40d2851f11da01a4089826d01ca038449182ed0cb2008c09f862f0d12191c147816f0a5e0b04194441b93062074108823d07c2147c0348113022e092c07083e107ae207405b80bd1306088c20d86590bf604d446f87370e561cc42f5849488371dfc3cb877b08361e2a28fc251113215bc31b430b84a20c2c31d4501837e09aa278c81d13f620ec1f085010b7d04fe40e8875027e206a185c81d0b7616fc47688c10b460c2c2ff441b8bd6218a192c3e106490d4e123831788b209aa080c0090e31012e080804b04c906d64c785a10f89012e12282470096040413584d1106207bc39a87230e3a238c0da887c85c709cc230404b820202a42c48021009617142f6810590621cc2080c2e3020a02a42c48021083e012c2e285ed13561fdc3c586c702021cc2171c105046e1f143c986cf0ff61cd4080c1e904d202a40f48589096a05640c4804d0302183c0ad8247048a13c4080843d044204f4282857d06a620ea080c247048a184c4a880a90b12277c08085fb01c210e41aa88ac83c7106c139846113ca1172082c2e3020a08dc39a4105846a02a42c482e303c60084306823703d204143d4861704d1041638a86d1098e041418b850901ea2894113823d03a2147c0cf88170896057c083884508e5041626383490e2a1b441988139040e058435580f10eea089c12a81d111be01fc40b85650122041230bc0a904c20c1c48a88aa8c1b0b8c2bfc23710d50b8e05485890042012c4578731046a02a42c48021115e012c388857f0b8e0b8c0f48a250c1708f4134457f84561d3a2b7c6a70cb90f8e02580b107c61bc427e82d90a1e207a27ec8310db102c605886e689e315cc4e082890a0a117220dc3cf12e902c605883e30096106a24fc49f035a2afa058c6f50162035a272c01300161a62058c6e7009602c41f1841b915e1bc21f1c0a90b12008437340b18dda02c416cc2370de902c637386930dbe1b9437a85a10b72207428084f113b225ac36c40a981520dbc05883e305b2172455142d9852e0ea416c881306c20d7c5018ac708e90f8e04a871307c61fbc1b780b10152172420d8751129a1f8c1d28860883703242e282550b8e17c4500835f109228341d2841a87c702a41b780b1012a1c4c3fc88af0192194c2e38807119a1ccc0a784e904fa12c423243ab884a1c9419f4095846a02521a5c23512e102c605887d70096201c1b780a90b920eac38988af0042163c4b18801098a189415783d1123e0d2a1d5c7d70de602ec1d587ef00420f642b7837487570dbc3eb804b07c502c63eb804b100e0dbc05486f30b9222bc01083ab0ade163c40084c5055e0f4427280b10e25139645789470fdd02c648f80b10697081c1a5869085b30ea42c18812812b20c439940418f960df41498a66805b0a5c16c82d3012a0104017802d12b1133e1b08a9504aa037a24dc583089e073a066c1f10e6102a624d85c906de2a8c1b788af100e02a406687508153126c2e4836f15460dbc24d88af100e02a43eb85c7140607c40068ac70ca60644389449b8f4e1bcc39987f908a701442af4443840e0e0c38f84fc87c722bc40340e390fa238c18783b501c5) (ReplayFast.packedGroup 6 0x16404c82570e020954512850111be1794207805a80b3007404c836b018a03040ca805904ae088c512814b142d016600e8099018a03040ca8257081e03dc40b87bb10c6088c11285eb033a03b408181ff02ce01fc1a38058820308dc09c40f784b2088c0e985e4813308dc3684089846e0072043c2ab11d102062cc820f0bca122c24382d680bb01443c040558a22131c2b0401d84ca000e02e8235003a012c02a805d070e000c40880570e2e1cdc11e8a250b8e13a404088fd0b3a0e444028ae1004a1ff2040c225044623f4030c0ad133e083a02ac05d0096007402a82350e2d015602e804b003a018439b805500af08ac3aa4055803a012c3f3880f04c20154001881109d208f451288fd07222b842898313062a1ff440585f11212056402b80250f5620141d382af14b6062202ec01d00960172030c01d0096000c2e3881080bb20c439b4055803a012c00185c51021012604381e9104d00e62898704805f02ec1ec88be803b00bc00e808900060dac02e80f7083e04bc030823d01ee0d4404c8039128e1bfc31e84d100aa0e1c025826106d61bec11280ad015e16644928a950df2111c25d870d0102012201cc0f7070e0dac389822d0ea2089405680af0b3219e44928a95091200e42f240f790be075204cc14914e6201a02ec599011200bc00e804b022603dc080822b06d608f41c3885f00ba163431e898d00aa09844c286bd013103de115885f070e08f41b585c50bce03dc3a7405d84aa289402e410190be08f4080822b0e91040642f810082270224089822b0ea1044e11e802f10be0074080c38706d603de11280af0b32080a024c89904a20cec440863f084e13ac49f401d803a022402482350e11012611e802f003a000c080812f06d60124030c2110e79012611e802f003a012c001810100921d2437d80bb07b220dc07081bd00c1012611e8089005e0074089859903ca012405d883701c20fc406785e5041e2a5424481990b090126044802f034a012c13086f909761af411e86f90b3212ec2d680510e06012409d869715ba18f411181c51132045c06881bd084a108c059832b07920dc410385c7029e050c47e82e311be267c38685e5041e11b407b41c5839207142a881b30301079611e80030202075611a870a834b17142f382350e2106661a78946822708d4389406192f2248c06c821b08110076044822b009608f40018089005e04041308a73003a1d1c3a487410d3e1d3c4f6871902761af40308099913202060e4827e80c32b7434f8741047a045c06881bd084602cc1e48371040e171c0a784e905c615443a585190ef226a200ec599047a000c017810106d6289412a801d00bb09bc53c401d847a02243ba804b005e2404001810104c208fc02e801d03920714030808104fd018651287750b3229cc39880610302053c125401d847a012c12a8775044624042cc801d0102134431e86bd113206f405982070286171c0ca88fd006207940cf40818932128c25d84ad0e5e07543968ac110b1007611e8a250b3229cc36387bd003a020444c8113022e018406880e1016602f410387250846053c1e483710b8e0b8c47e82de80c31cc40d2890915c2059a00ec255144a1dd41118599120229cc098807f033606640b3809900c2007202ec255047a28943ba82230b32240453987c10d96201c39982850102017417e8899038a0c2c10a820686171dd42cc849505ff090419442fd847a01d411181130652081c0a182c3833e23f42e3405d894a12f425888010f4e01743fc428581fa04c403f819b0332059c16188a90b8d08fe3ba8599047e092e10380b301320384120c0cf153108fe2cc85c5050a1fbc39584bb0eea088c0a7814303021ac40b282c1041e237c3f485e509f6252c1c9816f886e1612080c865020100be0178089070e08f41b5857f00b716641118225015a02bc107805b124900be0448003005e041611a871480730fc441b402f820a000c3f280890496165c1308003047a1cd40178545097617cc20f840f0bca14642d685550aa2014427483050f520bf43a9823f048200e2017ca590fe215fc2cb8223005e05bc46f820f0286106a017c7750e6a03f42cb86d10bca0fc4212832b05fe04e40ca8207058200bc01b814f0ff60c1c25a87a9030203dc46942ff84462a640a583930b09092e0828089047a000c3f285970bbe146443187f104c2092c39a89bb09761ea42a884e90afe0bf62a285190446138c0e988df0a820f140a188a70ff5092e11e80030fca165c2ef85190bc2105420983f110c61fc43c987c50da2202429b853b0a6a200c03f84d70b16020417f8423084a0f2439a84a90b5a014419f86650cc6193c32e82a9042507960f2810c829316641c3823d06d6217c17e85e10bbe0fc418588550a760524067824a82930524107430b8fda20dc38842fd86a2179c14289470e2109be1128223015e138c0e985850296067a10ec4e303a61502101c2230b0a052c1118225144a03b40fdc4171425059e17e8166829305dc00b81490b0a0f041b441e78e6a12d43fd41d58b2e128c256872f0e5a2b84286844713fe059a0d2c731093212a451e8a550ffe112429e890a82cf00640dd41578962059a0a8c15102d2080a09fc1e90e690416001880c81132314044410190be1f92044c105000629cc02fc8310e69015608981170495))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c040805b0e1d06563b481950fa61cbc02d870f0dde020440185e706961ffa040c081159906560ca876883af041456287f483ab03240ccc7d3032b000c377413592b60a7c4488010817b16ec1cf85b8805300a43b781990ec20f5c351875d0eae1b7447f8771120e15d42d385a30b4a1ce44fe892306e602cc05e81d70ece12d410240298ede06643b083d70eba1d5c274850309ea13fc28387670ed604d43ad84c7066200a4414813105821a3c06086870ec623dc13e89f9041500a61eb85b30b4a17dc4768643121a00a414741358ede140c3b3850709ea06643b083d70dba248c0ca813503aa08042dd87710b4e1ce40ebc2570eea2a4a0eac1af03660c1a09ac6a30eba1d5c05980c1018a25e43478135103506663b780c90332075c0ee8767096a07520eec0c9052e0e0a0ebc75b0ede066425f86dd019207540f2850709ea0144351875d0eae081c0a78307035e07ac0ee80070ee2238c49683cb03ae20ea0f2c0c90ede081c0af81610d1e001c3b8887d041604c20ebc1e50b12075a0f2ca4f11ba075e02d877083ab1d9c03a850303a713b423241998dba1dbc351875d0eae0d743b181d50eb612fc02888b503ae1d9c0cc80750a06183c0f581dd03a6184c546897a83af0d840648a9283ab0d8406482b715261dbc1ae87630b1a0d3c3ae87570ece01d425a8ab50a06183c23281d306120f2c32e80070c9a1dc41558aa683a7275422f4069930601a440e865883a30a641498a64838b242439684ad147906fe38d8769004a1d9a020c58308a201020ddc171051a192431741a58a4605ac24241a38a6e136a047c4b702b6172c49880b7011d065605e879482af13fc11d85be828f0f9405d890c828b191c332413f848608bc071c5a10152162446e85d304c621f42a480e2824f166c4dc411b87960f6c4c9831682270f8c373410d8ca61b5a085c5bf07b61962081c51b042504062568a3681e70ab42e240db8892068c0cf81d10449022e0f68156810308e41ef88e304d606fc2688233104a109c31e81170116226203ac76702b21c6a007c161001d016e019800706de1db2019c5990192194c2e380330102036c26f84e10b0a1c041ae836101e604fc03a803702c600540a0820f04ba016c47740758192194c04085c701b6166426f858509c21c04079836106ba00cc2e285e900ea2362079c107021a040c0188aca81b7166406d81668103166401985c50bd2171c064871f062a0c641ae836111b2043403ac08100e9036e2cc80330b8e29cc17885168067194c0648ae112b602240eb40078b32032400380330262036c225815f01e616141ae835f0236051409388f3021609f40a3847109d213840a681650202044c40141018b7215cc2d387470e7e04043a641478b3211ac265853509ce17942ef81470bd627dc107410b88ea042c2394127852e23340934145819216642c2835f06ba0a740b3847508e6144408588cd0be6177c2f0894900f6105a08dc44b0b32223c0b982b1029a113424b81d30341042e46c84cb0bd615642ef40f3800e036c0af844b006604c42cc823d04b608240a681a10eb213841ae8331036e126413e829705621134079810b02271cd437a87e501ee1ea2085c10b04ca1c6a085c9d30dba1d8c3ad80f780a20b1a079c8030ed2274c39740db800e172406d86d10d3a2404352823d13a5036e2cc80c901ee0e0c1bf8759052e0a7c13a829d01e620fc1e380db081a0eba07bc59906c20b040ca40338b92095c3298775028a0b04480800f82be09e2003c5990192172400780f7000e095c3298223044a1dd412a8a25028a24042678501015a1ad454580310ebd001e098800f01ee16640648033000e1fec39a86f5096a046c0f483070f52233413e8465109613a427d88030efa2022003c0070e961c64082c4b502b203ee281889a800f169c418800680671dbc39c87670e361b7428185a7096a056401982f3119900ce0ac84b50a061d6c0288025112a1da43b585370562061442b8165086e125a007c0c902260d741c1837f074a00cc0a28105002e003c15182f10216043408c80fa820b044c1ae8104819b07a406641998ece1c6c36e875b02b20c1a0a2c0c90706172412b8653124a1dd448080370289044e2cc81130192066449782068333044c064838306fe0ebc0bbc29902c6081a089c35f0ca616640898257044609540a181fa8227044c098c57f0ede08c439c4113822620c438c87350b4e001a093c59908ea142426e85f3024d046e0ac873481030324466825d04ae04c41c1805b8206016a03ac0750192166408d8119041e194c085814112d101d609f80c9119a04c403a8891082d01d603a8599041e03240408177012705041034081812e024c0404149911e057c0b08276827f046c06f41138ede1ce40898766827308c4089c5031031041632980c9070600dc0b1410386c20d7c07d41018b1a0a9c253848281ef0d741d189e281db0c8c514852e81130d7c0b34059853a085a025c8c9139900762cc825715c2256c51287750375000e025801d0e6e000c325401d8006007432b85c50bce192c398404983be012200ec01d00b20224082408f87aa0f241b882e280b300742bf80590b320074434808f040e095c380814311be17941f8800304d2279c09f408f84ae007407e82ff0201016e085808f020d01662cc801d06d6) (ReplayFast.packedGroup 6 0xc7c06580c3043a07fc55d8584850b1d7420c87ad082608341ae86e506fe032c0618285034d10663ae80030dc9105e3e4863d082b0e542e2402d84ba00b2209c63d07250bc601e8aac80b30bc402c43438b260c9a0d2c4a5034901561a180548823107c2f7412f883e04ba207c41f0831103620f8416804310bc010440b886600821f1c43100410f6e216802087a310d40104129825200821e4c40b00410e8e1d18020874f0e9c010434d869a00821a4c34900410ebe20680208753103c0104345868a00821cfc5eb004104ae0958020873b17b401043958bd200821c9c3a900410dc60fb801286d3143443942338a2a08ca1a9c01b003200442a1435183d6083403c432986521b921a5c4bf00a20b221a3c31f063a014425582c886670e242bc83188653000c3d6432589520c8c18e81f70aa90c6618f832308fd042e4fd810a862f173c211431591c60f2c1ed899308b10c4e263884c828b0c04146814506790c2e28c810e80431cac010832d0ec906760ce82de85ff072429742af808e161212ec14901860aba010c7ef00421d920b7c1dd02dd020e287825c8043008417f80830e150bfe02d86eb00061f3a010c72b0fe21fcc2c480210f9e25cc3a482ff0ca603242e285c7006229a217fca9f0e150bf603885dc85f30e9410942f783fe0bce0ee8584830b06140d48186801f07741074007800e003a0e8c00703a1054e0038152803b001c00e42b5800e0ad20e7c007039d0abe00382ae84f7001c13d42e3800e0bda16fc00705f109e6003827885af001c3b9411d800e047203fc00700fd00ee01d888285870e941cb421d8d32069e00380030d1a1ad40d3867b153e19a206ec47901b9068e23c821c8237068c08d4127824e046a0dfc479037d05260a4811a856b126c08d42b3911a046a157ca4302350a8e23c8a948527298408d428f94ae046a142c3d1023509fe502811a84eb242c08d426f93a2046a130c9130235097e4f8811a84bb22f408d425990aa046a128c85b0235092e470811a847f236c08d42398c4a046a119c96f023508c64c4811a845f258408d422d88f223ca10dc8f90235085e447811a842b227408d4213873a046a0bac175023505ce0b9811a841b0abc08d420b8a72046a104c53f0235081629e811a840714cc08d41ff889e046a0fdc595023507ae2cd811a83cb11e426441dd8b3a046a0ecc4c30235067e262811a821f125c08d40f7891e046a03cc493023501de246811a80e314dc08d4047888e046a022c4790569010e23c82b28067130408d402b88f2132a00ac5090ac1004e256855480172214015845c800f011c00385990daa0054009800b0d1e090c452869c800f011c108807900ee011402180070b9203da003c0150016004c3478071002a002c009866b000e1a3c0238045008600cc107867b047a22da038c0710d1903de12f820e80e3000c34a40078d4a011c108807900ee01c402280150016010c00984e500062104366820f047a097c00388b70cf5011e03c807700e21a8407b80468133000c1f140478132010c0228679002a004c005868f00f201dc038804709ca000c420883906ba0e8c1d0887b08320bec0cf82268133026436880150026002c0218045041e1a3c2e285c703b213a433c86d501521ae411e810f0d6217c4551885d04ca1574360857304d2275c08d849d0352117a087c0990da2010c022820f047a22bc364869d002a004c00589170d1d026602180450cf21b5400a80130016083c34780a90b421ae42c4823d00f201dc038804709ca000c42085d30a322b3433d80990d8a124424b8499086e160c223865301920e0c360814f1285026602180450cf21b54107823d0b420054009800b0d1e02a42c485d30a4e17541ff885d00061aa435780fd0132238c1ca887c81330054009800b0d1e16c404c40f7841a043c2cf86b90d9a1a542ce811b0b0201e403b8071002a002c009868f0006210434e84a903ba278c0d383a907061ab413e80f683bb00540058013153e19ea087c59f0d72010c022807700e201e435086790daa005400580130d620fe40ee81e50da2043c412867b00e201e403b88410b0200540d3837e83cb01dc038807903ca1a820eec59f0d72005400580130d62010c022807700e201e435086790daa167408d8587075e0adc0ee81e5802a01e4161822283bb0054009800b0d1e0fe435486af0da2168450c897d1066109439285270796253c558809904d503a6074853080630bc450d80f5006228ca0ebc5e70b8107562638872833316941e585b6832b13fc3c8418d83da19b209fc0cf1145046e3b481990ed21cbc08d805b153e1c3a08dc7690dde000c3e9813f01861cbc1b0880102361fac1bf83a903d21e8c0c68306827f1da40cc8769027e07540ee870e827f1bbc400876902361fac09f8803040e053c562872f03d21fd418384b50f46171c46684e905e504fe3b488050f721e1c361813f0e1e08e4471826513b621f41878352827f20043298ac50e5e08dc08287f482371da44008787083e06542c480210fa61bbc0f28803010204fc387874d0192194c397811b046e075a08dc7690f721e1c36186870fbe20cc11b811a83cb1cbc3b481950b92107c0f2870f03d225cc134874d047a171451285c711fa17c44fa8a6283cb1da40eeca9f0e5d065640281950b8a1da440186ef0006)) (q (ReplayFast.packedGroup 6 0xfcc43781c7035e13cc4428155050e0c5c32283ed143a0d6218bc1c7155506be16282d30d0619cc29783ed062e16420d4c1af035222121acc58b054e11fc0e3803f04520bc4317835900de0e3408a832684cf0b1416986830ce614bc1f68267083728741a341c983922b8a206c4390966117423081b3836606b41354391887200fc499847f038e24b429780ed0d060fdc16242df825211aa015c5830b020d741b0835f000e11c423a829d052e0a7c16f82b1005605cc1c88902878707fc0b981dd046212320f9c1f310fd02260ee8089055d06ee19781ba826b171c57080c9026a11b432942798b3e297a09ac13512b622441c1841b003609e214cc29901960e02091c3c302461032261c35d07460dfa161c3930585092626a82488983000c058439189c6043a1aac1230721078e0038206815715e41aa80ab03c50ba625f82e8881f0d741d2840e890702b400741c1838214ba131c3a3138907060e481c104c508a623f8483038e05b203dc0df015a01ec114449586ba0e9424a44bd87260f460e783d107090d460b981ff033e0d42190c3f107f20e4c1ce8320895714ac0b58245142a1b842eb449b873a171224bc349072600b40228ab2892b0bdc0e7440f841a084c207882a892709f4425440f824a103a1e3c3a31071047e08f83c6892314542868018891f0ebc205448d8562043a203c2c5080d122e04c87cc872f0e8c1ae8597072d12261b0827888f7095c51243d186c20a6413c43ad88160f8c1a483ac85570e4c1a483d0849f093c15588f10c9a16a4162424f8b9a15f423d824e890f0a9455d8a74805300a437e410d821a1b9a127c4d30556193c127447b87f215e41c4857308f623c2042c085084912161fc8ab080af1cdc2a280570ded11e61628aae88631d84393832d086111ae095807e88b313fc11d887c88a320c4393444f846e21f217ec3af05f911360b28449886e043a223c503046e16fa21ac999031110ce0ae828708c1051625684fb02b207b40c484650aae27ac01382bf02890e5e1d4839682df117c442816e886317143ec439b87362892217c8790b8910b62818884833b067426c40bd8ec21acc3bb84a9097612fc51c87d50f3a011c47280bd08561f6411b842d09b20ecc0718245048e25ac43e837985520de2216c4bb0faa1d842548a39093212fc3ce80bd069210ac3ec8237040614243df856488570e7422d40bd947212ec3ea80bd04321f6205ec4a90ec21acc3bb82370b42038c122824712d60aa405e441f82be09da1c8c3c3081d062e0c58a6c85870d7c409406786ba07ac10682c3033e019a02bc41f0fb6202c06480f3040e27d42e3850b072207a4018805704d5107e0018770802b080c00a42fd83f60bf220dc95b15c20062209c1eb06ba104a20cc28d0793191c12743c189fe23fa1cdc23d0c961c9a085c0990e4d008e011810a862b008c18a40bd804602f2034c02300d10df6011894e811f008c0474049804601220f1c02303c50de6011837886e3008c40d435380460e6a16ac02305a90d1e01189d88667008c22c417f804605fa194c023138109ce0118272864b008c4e14323804617f218ec0230c35070e01181c28633008c4a842ed804620ea173c0230cb50b9601182ec85bb008c2fb42d3804617fa162c0230cb90aa60118602851f008c309406f804601ba142c0230c01093e01186588437008c2ed41b581521db208cc1ed1251040e49080190036004410e40a387821612036c0230cee19d4327865d0552040a035c20d074e0b4a011c3290c7a008c03587c9073e093a035c285068e1f02011c7c100d61ed401184b50e45019e1a483930792083413081d105a5008e051802300da0ea403387c880db01b41c986e502321e6a036c7b10146008c03682c50f3501b603687bd0146008c03587b50692019c3e481b5033e086c14781fb00e2076c27487230497056411741b588720c62036c2850f8a01ac3da8323063a13dc2a7406b80da1ef43e0806b0f360c94016411986e21c8a036c0a300da1e6c03587c080db0e4c14b84c7110e01b41a9884311c901b61e0837c80d71c8c1b886e480cf0a140da402385ce0b9416e806d00d6019c2c4858d00461f22051c41b0f36093c12587c1063e10643e4811906a6028c0fd8597094e0ccc3d8411986be0f8c1bf8097078e032408c812c8837093c125832088330a141a3c58903690c861a483da863f0d141ed42c586420c7c18e8389058a0d3c20d424b849e0c7c18e83a307261f043d886e50f360ac412587b509661062125c24b068e1c8a125c58d050a092c0da87c888330b240288722849f1ef420c824e883709f41be402d83b200b220cc4190f6a12b43e044198832128c3e04419893200b43cd84bd0e4500b61c9802c882f0764023887288270834161409787c6025c1ed432986521d72192c4a3049d0a1639187c10eba0a142c5841708260b9c17282dd00da01ac033832106460c642e884390f920c9441e8a530f79105e14284a90f81104e14285730ad60c62199c59306420c7c19940238752008a142c6e50e460a143cd87c106e30c7c18e834a86cf0d9c179424f8eba093c0fb8722850b1d743e08323063a0774142819f03b21ef439183710f690a163e0841708321eb420982850f62106c2c48321063e2aec1bf441b850a1ec420b84190f5a1f042c4875d0642) (ReplayFast.packedGroup 6 0xbb213dc1590a0608ec2de4277822a102202bc73700ae034e13b881080af1cdc02b8771153e1c5a05ac0d3016a038213bc32d0ee1021e069808684cf1bd400187d884ab1b8c001879c82db1f440b68766847f0ffc11f4105846e0412127c6f10faa000c3b541ad809a10a20c2c05105d2061c0c281ad0b7109263b889970df908a61a484c70ad1075622a875b0ede1dac43381d4842b13a41cc41e58552199a0e4c1650615037e01886dc803b007436e40d789f61e4200ec10d0db2072437881f7076200c437b81a50dae035c11e81e50db61c0412a8775042a267c468801d0cf2154447386ed01be146437182ef12960834224421589c2171a0f2c6d90392259c37841c9806207220d2c5c5072a1bdc0d286dc83330a9c0cc41c994e61bda089c16103b20a6a06bc0310dee044c06b86f483630a2447582bc822729cc32b86f0821b2a7c36c403189fa06c437a81a502260dac2e4822b046a1b6c36b810d0b8a032401885c7136207062858513020506c611b81a50d261b7c0d7c31504d5038e2d08a15048a038a0d2c6d9034a0cb437a41a582260694376842b0de202a42e384e90a1a145408181f106be0b0c37184b9106a06ae02382f283530d7c17941a5834a126c37841a58152044c1b581450db106662c588c283271294290833506760cbc04281930b5e175c2e8816b0ae615d42d4832908fe0b1407689a683271294290833506760cbc1fc83fd063a10fc49689270349006602381eb042a01e43d4808304a200dc535841e8023006c008801904ed05b600186ec827b07fc13d41178dd2000c3e6411189fe154207fc43f032503b61fd8ab881b30fe447880850bae15dc2ba824f071102ae1e585470331029e4e2859707520e5441582cd07b500ee06c803b0c4611040b486510621028625b828302b602ac1b9406b86921194442827d033e01aa046c26d07920a42029c439096607a4029815d02aa06b422e8439096621bc136835880a7212c0468287050209b40ef81f103d20a9c21c858b096600fc23f888503520b2427980a100a6029c20181c101da1a0c200804e814f0a9c1a1838f06ae035417640a189e60a0413686070c12013c4b283570685023600281f105020d0433086150cc609b40ef82a70872162c259803f08fe221416a84f3009e14bc20085ab048e1752011c439011a008c418886f096609ac0f780a102aa06b426683588143162c259826b03b602344188439054e11fc0028455110a10b427480a1014e0e7439a40a1811a20c40508730814f146415b81e50ac5028621c802310de12cc0f884fb110a13342ab815506720d62046c08d093e09aa046c83104d61ca400282b7008602342cb83a90e4e027e1d1882a811b001415b84550e4e033439b83a306ba214c39a839d0f8d013e27985050589008e2598432800b001456780a703be001411a858b09662a7c2068287050209b42578439009e008c4c981170222109415c893308fe023444284f3058a1a0c17f408d82aa06ac0b682f101fe18a404f80a104920b12027c58b096610e404681af009d008e21c84b30b1600fc206826d014e077c0f7821b0c56001454f813d0502008c176413d887212cc2c5803f014e07bc0ef82a90cfa001454f840d126621bc24082b9036210942e78408814f0644002404f857211fa002c58b096600140ef8439039209a2002c40d05020a0c13684390966162c027847f09020ae415d855f000a18a4213808d014e0fb433982d3004713cc0118884814f140c11b889b004705540b640058b1612cc2068439009e11fc15d855f05721204011828705020a0c136803f0452001431780a70afa04f42fc80a504cd02360468426814f0afc1ad80a704cf039436c40058b1612cc21c840d04da0a0c1408023009e11fc15c82290576157c24082670afa0afc308800502d908a63228229058a168c1f68426857f0eec1db842084cf04f40b64229877a0ee4210408587ea26f2027c40d050209b4259858b095e02140ac860f03d206043c0847d009e0afc1c88424810b02140d8c40d095e06bc13481a904c906be2c584b3035e0bac21c803f036218ac13380ed0b9e17342118425076e0ae42be8933027a08a2133c58b096610e41fb8317084610941dc83b7057215f409e893283631a1418c852e835f287419b808d876a1092042c4af0b1612cc206826d050206bc1418439007e02140d4808d058a0b4c34186730a5e09a41f6841a811b10341418023095e162c259826d050206bc04281a9087200fc2798527110a05540d882670c5219d41348317051e10240464317822e118421242678a4e00fc32283ed143a108c134811705521f0a042c4af0b1612cc206826d050206bc1418439007e099c27984af0b1612cc21c803f081a09b41418281035e099c2938023110a0554042864507da11ac18b842288d7287401f85270552086c33e862b08121084230c2b9045102162c5803f0c5219d42308409051e02140f7808d866e27a404644618b1608a415c8425062f045c1324267858a0b4c13386830ce607bc29783ed15a60bb20d7c503142208dc0cc898308f1008e206826d087212cc2c582a707e606bc55a8503046e22140118155038f18ac11441af8b1612cc4378439054e11fc0e383f3081a0a04141826d095e06bc307858b096612bc21c840d04da0a0c14082a708fe))) (q (q (ReplayFast.packedGroup 6 0x107401040c78ed609843b1801f07f2077415982a50a3d0226023876b11ca044c3b0801f1242031c044876f0a1e0cc41b3868e8113011c08985b107ae0222063c04711ca24843b0801f09361dbc03780c700120b7c105817503ba03da063c5a1008e162407a8227144a267c11e81dd11ea03da044c76f11c623fc09884e9001a0cc4347406f89361dbc00283e50491019e25a87670033007c05484bf095212d425d80190f42007c01b87fb003e08dc2d087830d7e02a44e989830b72238c187896b00dd00de0aa87f7006e0d7c17b80f902ee224201bc1c10b8d006600f80a9097612a425f8499008e00640d780370f4a20241198369011100de00f8019035e02a42548047006e085c089816a806f12a425f87a904a200dc0414019803e06bc00f80a90952011c0ee8019070e12fc24c806714aa0ac415980590ada02f61af858480cf105c274844e806b126c3d44019803e02a425d84b5095212fc24c80190f3e1f8435b87dd0ef6011c01a87e509160a5c43988870a221a0407482c2806b007c05484a9096a00643ee84bb097e1e7c14981708033007c05484a903ba12ec25a84bf0932019c2d88035017a295400c8251010605040bc8152817b02a425481dd09760a4c05e8003003900d60ee801f02aa1e843fb835d09360e941a8840f04720dfc444803505c5019e00f80a9095212ec25a84bf037205543d087f70ff60e941a880670dda08e4040866f018e00120dcc01f035e0d7405484a9035506be0548171813202f201bc037008e05ae0af848905e50576133876e82ab1d9c26087d082731274254872c826b10ec279845e82671c6c0018726825f09543ad4117822e1d8a090c1e903da1daa08dc76d022b00a438d40c98192001202dc73500b6007c34d871d0e3603a611b81ae80b71cd438d86d90006020402d40e393b6260c281844701f616e41f3815d0ae6106422e40d3848e0cca02dc72700b6001205fc4ad093a1cc40ee80bf0e6a034c00f839f023604e438c40d3817e284439a40bf895a126c39840a785fa007a02bc2a70375007e39b80d30dee015c405801f0ee2000c3ed813512220012052c0b3115501060a780398ca6001200fc7fd0e6e203c02b880b002f07b427d8159096a22142a8800b89f60564045818f0c1e08840748170800b001438b86fd003e1c345088715002e171c274800a800b007c38686fd000a111c38a8121003e1c3400b800b804a1be2002c03900820014389801f0e1a005c21c849d0b161bf408a87070dfe009422f845d0016055413e8309014a098c1f482b70e1219c455081c6800b1c4c00f870d002e10e424e86fd022a1bfc002845f08ba0574052c309051a1064323867107da08dc4c14041803e1c3427d80bf0e2100e601c871101c61c5408a8707003e1c3437e80170e260ecc052835d0b2e161405380050e060e9402081ce814f0e5c1d180a70085038e14186fc80730ee41d986fd017e00e447d87148073179c01c40bf803e1c34274850303ae1c52052c3b70772005c00f870d08721c4c2c5857d076a0b8424e81150d2e1c2419380bf07961c541c580a501c6048627484fb03ae1c42071c45f08ba05740aa88d6817f0ee417083b30e26007c38680170872127437e8115017e1c4427d8885050605741f7867115be117205fc01f0e1a1bf41cf803903721c5201cc5c10a1600e2042c3350595007e05f86f9010a045438386d70dfa03e40af844b025e02cc00b81e9065a09a44558715037a1c0c14b831308ea007c38840bf840e1bf437c81e9002e1c4c25481150dfe1a5c0a7815f02c2060433d816b02d2026c36b81ad04d219b42fd85f50436187405f81bc810b1bf40908715046e005c141871101c604543838717010a0e5c03e8042810b1c4c4c1858b022a1c1c37f8709092e1c0c55084a7037616ec2df85750b4a141c0998085071906ee0e582e7060629c2071c6fd02421c5411b81150e0e005c37f840511c60d4c38883b5076e038c099c7130b1604543838709092e0c9c38141218dfa005c389842b0e22128c0f88415061a1c5a071c35d0b3e130c52f80f8803f1c4c25186ff0d2e13a428685150aa2155c38285210a46146c19583b30e2e246c1ca848e802f1be400f81ff002e045438386fd065a1c5409383c30b8a156c2e3406f8b42162407188e3048e0d1c03783b50d1214b42e8401f8dfa005c37c801f065a1c5200fc6f903d2182c08a870701f21be400f8207029e088c37c801f044a1c4c53987170b1207a408a870701f2077436b83070e06067c25e835508261c240568321041e267c24382b2803f1bec3c28a97047a090c12c8716802f045438386fd0e22005c07c8207022a1c1c37c801f02c612240d5401f83e21c4c25d814f0302045400f81610e1a0f1427d80d7028a12bc0c782210376119200bc6fd0e220aa437d8241002e07fc0998207028607740904241865a1be2099c7150dfa1c4415486fb0dae0a6c05981f10b8e171409989b104d203840fd823d048104ce0ff8711022a1c1c3898415026607741798173021e1be41bd82b1028a097438642a9845625c437c429b83fe0454093870681f3030c06581a701f10a461ae82f8850708dc462419390ae140c4ea417986ca0aba08ac6fd00061b5a042c115080d004e24e858b0a42243c0c9808502d6004c43881f902f213ac27c8325149e) (ReplayFast.packedGroup 6 0x11201bc037046e0116418872c806f1cb40f4816d0dda00dc3fd800103aa081c2e385c5029e07c43fb8917125218cc11e87a10e96088c47e8225007e018201bc0c902d900c61d2829880470144042401380ee0844158400f874a233c4e280b304fa03840678291093a10e442581b308b9000600780010026008c0dd80c90b8e110c1af81c1019a09a2011cacf002700040078037047a06ec0548031002602cc07c823510621c84396802301c2033c1374013806e00c4103814f046a004c4188720802708d42688a9f00761c74396826b093607bc1e68012806f090c11e81bb006200dc39f871908a61d2a01bc0c9040e089411185c701e2050c47e8443133e16041ae807b041d004e1238245051e013c05484b3026a119414083468003003c00081bb0b8e13a424d83930152004c01b803b92222a7c39840378192081c1c280bf05e90006054800f002600c415b81bb06d616242688001070e0fe44198271084a1c942e285c7136613a42a281c107660d7c01b80c907da081c1c18673029e09f4169843b08c500de0c88acf090a077c1238066800302a400981bb0002125439484b50b8a171c4d984e9038205641af816e8003004c0dd800101521ca401b8207029e2b2201bca9f0191000601880a9056e0e941ae80450166032407380e103222b3c0f781df048e05fc00080488027004c01b803b0f1a1cb4325874b037608f411180dd02f500ee39680a90062004c01b8139095600ec3fb86bf03760c84212872503d209a41238178806f00dc01dc54513661712009c72d037602a41c9849b0b8e24243fb84e903ee154429082b503ba06a400989110191004e1c982b5070a074425e85c7040e13740a0810f05a203da007c2130f52079c39a87fb03761bd4009803b001e1f9454f803e808b081c1c0814f092500fe06488ce80770dac0a280a8801f03ac3d487350dea004c4048349072608f4121875303d20e1c11280ad02b206040b2800f0872011421a40138f261b3c054815b048a091c01d83f9084a1c94009817903ea019a009c247048a02a42c4801303ee0cec4bb889f07e60d1a01dc0a90f521e4c36787e5074a0d742cf82990076004c11c813d0b0900ee3f2824701521ea43c986cf0b12202407a8439007e24ac51581f5013a189c01d403f848e09140548589050a00fc33085cf0755056e05487a90f26268c13489171012056c3f283a501ea05dc425827d1389056e054858915b20fe40ad885c84271cd43fd84530de9079e0f380a8820f03c4083401980060062071c7350e5a1c6c38e823b01c5084606381d70425073e24d8734813f031c0eb809e8363079410840a781be000c05341938de6000c3b640a791fe1dba008c155014e0794008417182aa07541094125896a064a008c01100ed047e092811e82b7109439285a906f903463b5849b0edd021e1ae83a303ae031c0e782d680d71db42c487570d4612d40ac815b026a022c3b5849b0ede215c28188ff156a06c427783cf0eb60b14139806b0c9a021c3b1408b82b212d40d6815b09f622cc0f6808b01ae08840b8833d0ae2199406885fa838716244c584b509f607b44c3817d0385068e058801f0346088a00fc0b1003d02be0578584847f043c06382b084670314060868e828f08ec0a3419987e2031c1b68762825b04ac20541098a32066403840fd81fa04b2002c1090009041e0838004825304a4002412b82560012062c0c500090306060800481df03bc00240f181e2001210bc5c90821007e2f2801e8427177400f42118bbe007a106c5e3003d0816102801e8413096c00f42038412007a0ffc53b003d07ee29a801e80e301c400f41f18bce007a0f2c1fb003d075e2cb801e83ab166400f41cf874a20b20e6c5ab047d00fe01f831c839716242e841c789760e620d8c3e10361014e0f78052810b12e404241bd84da106205fc4b5017d035e25880d6829716842e940db8296036a089c0470225005601980148377130400c4099813200620dcc0190ec100b6023802d091906be16f8004833b0ebc00f417b91621f720b5c395003d006639381e904d605ac00c801f045608dc11a87450fb2001412b870108f61dd457082c1033902be057822482d71f5c3e8817b049e1c9c0b581050fb105ae00c816b003d05ee39387d109f612b400c83c502b2002e442800a82d7179c21840b184ae007a00cc019046e114200cc7270fb202a40b587d100320514217401983d21f6421885c9003202a40b580b10fa21acc4d882690a8a0914123817b02f205640b8417b8862172400c842507f2171c4e787cd09d2156c2cf8025049505e60bc814f040e02cc455892b00cd05e61838189009a019a0bbc14f02f617620b8c301060a11920b5c7d902d61d142e3895b0a2a13641cd8005046a07320b5c2110e8a090c132822b0e8905561cf801e80b30b0c1c982970692131c5598887002201642c1889281eb0e941ae819f0826083410983f1019e1094072832b05b5031e1d4801e81130f8428385b680e71474088406783ca0cfa010c44b02be213200cc02100321db2010c019003e126425f84a90976019c01080470ed607543ad85b1052e23944438921058601be520811a8043019c25d84a9097e006424c875b0ec21dac04482030a12221c063834900de15941a4826105f6077412f82b302ea0b3c16f81fd00e6)) (q (ReplayFast.packedGroup 6 0x24e02380330126049624480008127024c05f80c4800306ac000405980b20002091c279000100b6016800080430084000411f945e000208ec2290001044e089800082331244000410f94be0002084c1e3000102361578000807b00f4046402b80560002082c219000104060c58000802b0054000408381060002023c047000103f60ec800081f71d0c000403380660002003c0070001036e06d800080ab015400040f9836e000207ac331000103b6549800081d70a74000407d80fa0002073c9530001038e4ad800081bb116c00040d991ca000206bc03d08ad03562848000819f143400040c588e6000205fc161000102de0af8000815b131c00040ab8a220002054c51500010276236800081270a7c000408f88de0002045c4750001021623b800080ef11a4000407588ce0002035c44b0001014e14a8000809b0a5c000404b80020794023803300e201dc093858505620d840a4403f81021dac04083df11721d6a014c32d005100f622a8000806f18a4147804d03f214a201ac1dd02ea082c0424031816e22aa013c11d01e2069a007c0350f49002e07c868e800300dc01f8031007a012c1b5814500960dac00580310b1200dc01e803f001e000409281590a8a071454681010c1e13ec11084cd05de07b44a080ab037a0b1401386290305012e005803f0a8a00dc27d8001009600f404781b900d6037a025c5a10b62241c10b8430807b0004047871a8003000401b803f001601d40ac811901bd003e01f800b006215140e28053006d000601f80310a8a071401b84fb000201d40ac81ed00ce05140c084cd007a022a000c075009600dc01f800b05de00043ab86a30eb61d8c0078495037101d600580010e35014e29281e0809700dc018803f00160bbc0ac8545038a162427d83f91142072c292885d00962572007c03f03da00dc0ac800b006215140e284fb02fa003c0e182210c1e119417281c703e6035c14586350a4a24b40cb88370ca9012e0f98579071203b444f403f80ea027401f803700ea002c0da80530152023c3ad8093006e01d4281800b0b1212cc47f808f0eae06e42d0804b0192130c3b18207029e04d40e9846508be2a34173834f050e10f41da871b071628b40d6832280a701d4005803700a6024e11d885280a702b40cf804b015206e41c980c900a60f4442483850b020744049825e815b00dc03a8503011e06fa054c03f06d6002c01b804b000601ac09940758096002c00080d08097012c03a809d8ed6023e0058a11006d01d6025800b00021daa025c075009608ec436800a80eb012c2d880370016284408d404b8062002c00080370ede01d404781b90e3612d402580a9035202b2047c00b00021dbc018803f00ea1a8c3ab8589006e02740ee871b096a003c04781ad026a1d6c0cf80a90b0a0d3c05f87631522073406c80d5031e0bb205fc1dd0f5e02b61f585c6815310dc468845e813b01d4018804b959200da01fc0df001500c60da800a801f0f54282800e802f033c025400f851220ba005c00b006e00c400780a9002e1cc4012c1f10b89005e38d8733026612b4488863309f6032438c87890b8e081c19a814f0e42221446780ac801f00c401b80a9007e056400b80f3000607a40dc826b0456171c2e284e9060e07c401287a50e9e003c056403f806200fc04e85c4807f02a43b6800b006200dc0fb81910eda07dc0ac89290a8a000c0dc85c70f4e075401f897104561d4405880ad008b011411240ad816223f41118225133e120a054c0310143075400e40618182018204ec1f1100d00c6005805b013a1dbc54f803080f701442e182e88063027403d876f02ba00dc06481e902b2203425a826b0afe081c1348307030208f43d4816503aa088c112820f028602b40b1835d0061027619680370016046c3b683df015101ee36c86f50dba00dc08286f280a703241bf4049844a031c056400b80f6012403d871b001605541418730801702741b580370b6201ec38d800b046a1ccc05f82830e62021c135872901c609940298109047a06c204ec07b012f04cc36c407b80162a7c03d4085833e03da027c1ff009d01ee0428037001601ec0aa809c80f700dc00586dd00f606e43b684b50d4602840438763018a0f9c1e980b5017209cc42b4087818e021c1ae83a3063e0374081811f07c6025c07e40dd83f60842062c03700161db4054c4b504f5028601b800b013b1dac3b686dd028a01ee1f280bb117e1d8c06381d70eae1a8c050875b074e22fc3b1805d81c20dd40678876801700dc005871b0db204cc06482070e66053c05f805d0093012439a405d846e03ea005c03702b201ec25a800b03d2041403380030372027424d81550192130c3f2858d00ba06043d4816507260d24424838506fe0f6c13e81d10b020fc4425848704fd0276005803700f60414033800300920514404400b80160216024876e801700dc03d84b502b2140c0058155010a02a41a482ab025204ac03f81ff037e079404e40a98dba002c0428503096a05643ad802503ca01c406484c305620ba4226894a810b055428184b502b206e401281e500e202143ad8349013b067c2b381db045d0216281815909dd002e090876b096a05640888503001501ee024880d065a1db2033c1a50de90186062821c809f0824106404982d61712022c123034500de3b38037046a) (q (ReplayFast.packedGroup 6 0x10c3ad8051002e0392007c00103aa02e41ee85450d461d5c3b18815016a003c39c80b10089003e00080ff02a20dc2005c0110235000e00086dd001a002c0dc800f01a2000c05d83e50026010c45f811703ae031c1ba834f12be0e82009c1b907ca1b7405d800d117e045c0ea80c7074e0172001c0010ed600340078155001606e40ea8003025e010c0cc804f035e004c20583ad069a0d141df88210205004e0fd8170800700340aa8349000602ac06a8103033a05c420581ff035d000e1a480ad02aa04742b081fb03fe07f4048801300062482009c19d0259003e00581b90ed61b74006800f0026051c06e876e80270ab40a3876e801f03cc08d400b80021dac3b686dd001a003c02c80430eb6027c3b182a703aa1c6c014827d002602ac06a810306be043c00583828027000436e80590eb60034021809f0e3601440ea876302aa039c0098075016e02fc2448584802703e40058206801f0034079876f0dba003c000876d0e3612a41b5876b0eae08ec1ef88d513ba109c05c85bf0b4613a42838825058a00f433a80130eb60144163827701c9004e15b80ad009a0df4042814f0359003e3b6800d01e60452006c00d001e00ec007800d0ed61c6c22c876f000206d425185210025003e00680df004200640668011004e003c018402781be00340108019002220241968730804300040da876b0e3614842518121001e1dbc009c2150b8d004606482070b8e02f404e8382801f00040da84a30a420442006c0df0a8a003c0dc8099002203440a3800f012e037c006812f014a00040078097036a02642a2801101a206e406f85a109520034097818502d21d5c351849b01da026c009813100d204ec2fd401381e2004c0d782530449003600781b9015a0034059806100d602dc062827d06ee211c1a78123022d0036000800f01321d5c0dc80970d46037c2a2801101a21684044849b040e047c07680bf0136003439c813102a220744c1813b06e1003600680f100422484113819b035e0152010c0d901b6089a008c00f002204140ae4011801e0264010400f8002151406f81b500560164008822d004e003c00a805103d206240a78a9f0071009e00880df0056016411b887d0a0e009c54f8acd13b609ac268871d01a5009e00081b5045a08dc4c188e306d6163c06484c3065a0076000871d0e42015c394401b8072006c05b80bf0256009a008c001036a037c01580590086126c1b5876f0eb6129c38d805100221d8c15382c7069609f400e80c9001100ae015802d020a00c600081b501be1b3c3c9873509522a7c0f480c9040e047c25582690cda053c05f8247030206b40d3821b02d21282016c02b020a1dba015c0df00421344196871d01d100862d8806e8023167c1e3801109850076180823b1306276c05c803c80370324009811f017a081c0a98382802b073c3984011816604fa004c0bd0705001e00081d5054500161c980c901f5000e029831a8003008400081930fad0006001800100420774023801d012e04bc02884bf020a093c01585c70242018c10a818705620722000c0fd000600041a7802103720774023801d003200ac10f80ed000e02cc41180c4800700840ae8003000a00840dc83e5001200440ab824e8013000c010804b0371001601081b902ba0f944cb4003800a00840dc815d012e0024008824f002a000c01080970022093c09784bb03ba011c36e80510242044449e857b0a321ce40b2823f003d00560108005012e00240ae8011049e06e400a800380060b644b8401581fa008404b84bb03ba011c49e81210e7204440588519007d0026010815d0372011c08d83d700060b640204005804202640dc815d01be1d5c35185a1005a0054002812f097e0144004824f123a04841e0818d00e604dc1e7803106e1002625f85a10b1207740238033030a059403c80f7054a1464014814b04fa08f4062814f00f500162c480210372057406f80150b4202643518757056e001412784bb123a13fc05383cf127a04840ca824d00e6149416e82c50cc200dc032833c800b044c07e8021002a07740238349006a03640d78009026201c405b8173046203d44b6801b0ab60014051812c8013044c07e802102ba21f4274800901ea01c2016c021005a057203fc21f02310186030823280e3008404c805580261a3a00ac10b0e35004e06081068023011c038803302aa004c1a48055002a0042009c1e5008e01c40aa801280c707ac1b1808c80970f6401080470476010651f88ed09d213fc13e824f0066023a01fc275015d0016031807f01de0012016c021037208045208237023500ae2e380e30152059a010c02103ba011c01580a9019e06a40b3402b80020d8401580070105008e19a802303da09f448c808a805312fc4aa402180521dbc010804b1012244406140218ede024c40480210e6a037c0fb87a91252244402040298202012c01f80290eda1ccc40382a1021100a602580290de20a0c36e4029808e05cc02581dd0052032c10281270059032e0b98047016e053406581dd01d6098c0168203034202c4526826e8213032408f40cb808e06a201fc00b040e02fc092400b8196002a014c02100b600fc01441018126030c01d84590ed5030e02380c9017a0bca005c0c3001502f61b08108804303f401081130249024e049803303ba011c05b80bd0201) (ReplayFast.packedGroup 4 0x10006001400c86f2800b0004001809500060004008836e800300040018019001a0014050815c800b000c00080190011000600080070006002403340018002000c0028235000e244441880148003000c00282351062001c00688c504d61cc40ef81ef02aa2b3426889db010e08f438e80010e32266c4d683788003000400681d5149a0a8a002c00701920014008800f00161ea2007c0030022001c00d857f000a0324261836b130620c4000822d0b1600744278718800f003c001810d000d003e003800301022a7c4888731001a009439a4007800e003c00886f4801f001c0018009846e13f2003c0c90022001c00587a9009a0022005c003001a002c2bf8207029e1cd40ea80b100f5002e02f8002800f000c00882371062016a001c00100161db400184a30a8a003438d800f0ede048449e81110e7214640ea80b1003e0124003400f888a1712005c0010eda000c251858b0dba1d5c006800b0372003c05d802f07ba0f6445c897901c201b413b8422801f003408d81d5001e02dc05f868f0b8e01dc03f400f800200343ab800b03721db438d86dd0006128c08d81d50a8a048410380b300c225e4035810f00460d3c1bb894501ae171c32182150a360b72005c0010dba000c006800b0e360754007835d00fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461464 : (runProg 6 (evenMask 217) (s2461464,get4 s2461464 0) p2461464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h16 h22 h44 h58 h64 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2461464 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1234 u84 84) u86 86) u96 96),Z2395,Z3327⟩,⟨Z334,Z1724,(R Z2616 u179 179),Z3818⟩,⟨(R Z677 u142 142),(R u37 Z1906 37),Z2770,Z3967⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2167 u122 122),(R u121 Z2937 121),Z4090⟩⟩,⟨⟨(R u1 Z36 1),(R Z1473 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u1 Z396 1),Z1760,Z2651,Z3908⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z2811,(R Z3987 u84 84)⟩,⟨(R (R Z1073 u69 69) u86 86),Z2222,(R u57 Z3106 57),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1556,(R u57 Z2503 57),Z3613⟩,⟨(R u90 Z472 90),Z1834,Z2674,Z3928⟩,⟨(R u65 Z840 65),Z2035,Z2855,Z4054⟩,⟨(R u7 Z1139 7),(R u101 Z2313 101),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4126 u124 124)⟩⟩,⟨⟨Z291,Z1608,(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u37 Z1875 37),(R u101 Z2736 101),(R Z3947 u76 76)⟩,⟨(R u90 Z910 90),(R u121 Z2100 121),Z2906,(R Z4070 u96 96)⟩,⟨(R u22 Z1186 22),Z2346,(R Z3260 u125 125),Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4163,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u91 Z1372 91) 92),Z2408,Z3353⟩,⟨(R u7 Z341 7),Z1729,Z2633,Z3824⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 Z1910 37),Z2780,Z3972⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R u57 Z3000 57),Z4094⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1499 u89 89) u125 125),Z2469,Z3500⟩,⟨(R Z410 u137 137),Z1787,Z2656,Z3913⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),Z2821,(R Z3991 u84 84)⟩,⟨(R u22 Z1087 22),Z2260,(R u57 Z3116 57),Z4112⟩⟩,⟨⟨Z141,Z1568,(R u121 Z2519 121),Z3639⟩,⟨(R u90 Z485 90),(R (R Z1843 u44 44) u164 164),(R (R Z2697 u84 84) u124 124),Z3932⟩,⟨(R u65 Z853 65),Z2054,Z2863,Z4058⟩,⟨(R u7 Z1149 7),Z2330,Z3211,Z4130⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2574,Z3699⟩,⟨Z599,(R u37 Z1883 37),Z2753,(R Z3952 u76 76)⟩,⟨Z921,Z2112,Z2911,(R Z4074 u96 96)⟩,⟨(R u22 Z1193 22),Z2351,Z3293,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1447,Z2418,Z3382⟩,⟨(R u71 Z363 71),Z1737,Z2643,Z3868⟩,⟨(R u7 Z719 7),(R u37 Z1915 37),Z2791,Z3976⟩,⟨(R u22 Z1030 22),Z2203,(R u57 Z3011 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R u22 Z1509 22),(R Z2484 u110 110),Z3506⟩,⟨(R Z436 u89 89),Z1813,Z2660,Z3920⟩,⟨(R (R Z809 u76 76) u96 96),Z2026,Z2832,(R Z3995 u84 84)⟩,⟨(R u22 Z1093 22),(R (R Z2275 u76 76) u124 124),Z3158,Z4116⟩⟩,⟨⟨Z161,(R Z1579 u27 27),(R u121 Z2532 121),Z3647⟩,⟨Z494,Z1847,(R u37 Z2706 37),Z3936⟩,⟨(R u22 Z865 22),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184),(R Z4062 u124 124)⟩,⟨(R u71 Z1169 71),Z2336,(R (R Z3232 u64 64) u191 191),Z4134⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3745⟩,⟨Z631,(R u101 Z1891 101),Z2758,(R Z3956 u76 76)⟩,⟨(R Z943 u27 27),Z2135,(R u57 Z2922 57),(R Z4078 u96 96)⟩,⟨(R u22 Z1197 22),Z2382,(R (R Z3315 u96 96) u124 124),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1452,Z2432,Z3388⟩,⟨Z386,Z1753,Z2647,Z3898⟩,⟨(R u71 Z733 71),(R u101 Z1941 101),Z2806,(R Z3983 u84 84)⟩,⟨Z1060,Z2218,(R u121 (R u91 Z3038 91) 121),Z4102⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1516,(R u57 Z2490 57),Z3609⟩,⟨Z451,Z1819,Z2664,Z3924⟩,⟨(R u1 Z821 1),Z2030,Z2839,(R Z4050 u96 96)⟩,⟨(R (R u22 Z1099 22) u150 150),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z1594,Z2551,Z3665⟩,⟨(R Z519 u27 27),Z1868,(R u37 Z2719 37),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u22 Z877 22),(R u57 Z2080 57),Z2886,(R Z4066 u96 96)⟩,⟨(R u71 Z1175 71),Z2342,(R (R Z3236 u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u71 Z328 71),(R u101 (R u65 Z1703 65) 101),Z2594,Z3754⟩,⟨(R Z647 u69 69),(R u101 Z1899 101),Z2765,(R Z3960 u84 84)⟩,⟨Z976,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57),Z4086⟩,⟨Z1201,Z2388,Z3319,(R Z4155 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4160,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1253 57),Z2401,Z3328⟩,⟨(R u7 Z335 7),Z1726,(R Z2618 u179 179),Z3820⟩,⟨Z683,(R u37 Z1907 37),(R u22 Z2771 22),Z3968⟩,⟨(R Z993 u148 148),(R (R Z2168 u110 110) u122 122),(R u121 Z2942 121),Z4091⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3427⟩,⟨(R u1 Z398 1),Z1761,Z2652,(R Z3909 u96 96)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z2813,(R Z3988 u84 84)⟩,⟨(R (R Z1074 u69 69) u86 86),Z2250,(R u57 Z3110 57),Z4109⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1557,(R u57 Z2506 57),Z3632⟩,⟨(R u90 Z476 90),Z1837,Z2676,Z3929⟩,⟨(R u65 Z843 65),Z2049,Z2856,Z4055⟩,⟨(R u7 Z1145 7),(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4127 u124 124)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3690⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1876 37),(R u101 Z2742 101),(R Z3948 u76 76)⟩,⟨(R (R Z913 u84 84) u86 86),(R u121 Z2102 121),Z2907,(R Z4071 u96 96)⟩,⟨Z1187,Z2347,(R Z3261 u125 125),(R Z4144 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4164,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u91 Z1373 91) 92),Z2409,Z3359⟩,⟨(R u7 Z344 7),Z1732,Z2639,Z3825⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 Z1911 37),Z2781,Z3973⟩,⟨Z1023,(R (R Z2193 u44 44) u171 171),(R u57 Z3001 57),Z4095⟩⟩,⟨⟨(R u1 Z45 1),(R u22 Z1502 22),Z2471,Z3501⟩,⟨(R u65 Z418 65),Z1788,Z2657,Z3914⟩,⟨Z799,Z2011,Z2824,(R Z3992 u84 84)⟩,⟨(R u22 Z1088 22),(R (R Z2272 u76 76) u124 124),(R u57 Z3117 57),Z4113⟩⟩,⟨⟨Z155,Z1569,(R u121 Z2523 121),Z3641⟩,⟨(R u90 Z486 90),(R (R Z1844 u44 44) u164 164),(R (R Z2698 u84 84) u124 124),(R Z3933 u124 124)⟩,⟨(R u65 Z856 65),Z2056,Z2872,Z4059⟩,⟨(R u71 Z1158 71),Z2332,Z3225,Z4131⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2579,Z3704⟩,⟨(R Z621 u5 5),(R u37 Z1885 37),Z2754,(R Z3953 u76 76)⟩,⟨Z924,Z2117,(R u57 Z2919 57),(R Z4075 u96 96)⟩,⟨(R u22 Z1194 22),Z2353,Z3298,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1449,Z2420,Z3384⟩,⟨(R u71 Z365 71),Z1749,Z2644,(R Z3895 u76 76)⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z2793,(R Z3977 u124 124)⟩,⟨(R u22 Z1032 22),Z2209,(R u57 Z3013 57),Z4099⟩⟩,⟨⟨(R u65 Z68 65),Z1510,(R Z2485 u110 110),Z3521⟩,⟨Z440,Z1814,Z2661,Z3921⟩,⟨(R (R Z810 u76 76) u96 96),Z2027,Z2833,(R (R Z3996 u84 84) u124 124)⟩,⟨(R u22 Z1094 22),Z2276,Z3167,Z4118⟩⟩,⟨⟨Z162,(R u91 Z1590 91),Z2537,Z3651⟩,⟨Z497,Z1865,(R u37 Z2712 37),Z3937⟩,⟨Z868,(R u57 Z2070 57),(R (R Z2883 u64 64) u184 184),Z4063⟩,⟨(R u71 Z1171 71),Z2339,(R (R Z3233 u64 64) u191 191),Z4135⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3746⟩,⟨Z632,(R u101 Z1895 101),(R u22 Z2760 22),(R (R Z3957 u76 76) u124 124)⟩,⟨(R u91 Z958 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z4080⟩,⟨(R u22 Z1198 22),Z2383,(R (R Z3316 u96 96) u124 124),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1469 u157 157),Z2433,Z3390⟩,⟨Z387,Z1754,Z2648,(R Z3899 u84 84)⟩,⟨(R u71 Z736 71),(R Z1957 u110 110),Z2807,(R (R Z3984 u84 84) u96 96)⟩,⟨Z1064,Z2219,(R u121 Z3039 121),Z4103⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u22 Z1520 22),(R u57 Z2493 57),Z3610⟩,⟨Z453,Z1822,Z2665,Z3925⟩,⟨(R u1 Z823 1),Z2031,Z2841,Z4051⟩,⟨(R (R u22 Z1101 22) u150 150),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4123⟩⟩,⟨⟨Z247,(R u91 Z1597 91),Z2560,Z3666⟩,⟨(R u91 Z535 91),Z1869,(R Z2722 u181 181),(R Z3944 u76 76)⟩,⟨Z880,Z2086,Z2887,(R Z4067 u96 96)⟩,⟨Z1182,Z2343,Z3246,Z4139⟩⟩,⟨⟨(R u71 Z330 71),(R u101 (R u65 Z1704 65) 101),Z2606,Z3756⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),(R u22 Z2766 22),Z3964⟩,⟨Z982,Z2147,(R u57 Z2928 57),Z4087⟩,⟨Z1202,Z2389,Z3321,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4161,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1254 57),Z2404,Z3351⟩,⟨(R u7 Z338 7),Z1727,(R Z2619 u179 179),Z3821⟩,⟨(R Z699 u94 94),(R u37 Z1908 37),(R u22 Z2772 22),Z3970⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2169 u110 110) u122 122),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4092⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3430⟩,⟨(R u1 Z401 1),Z1765,Z2654,(R Z3910 u96 96)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z2815,(R Z3989 u84 84)⟩,⟨(R u22 Z1080 22),Z2251,(R u57 Z3111 57),Z4110⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1562,Z2511,Z3633⟩,⟨(R u90 Z483 90),(R (R Z1839 u44 44) u164 164),Z2679,Z3930⟩,⟨(R u65 Z847 65),Z2051,Z2859,Z4056⟩,⟨(R u7 Z1146 7),(R u101 Z2320 101),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z4128⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3691⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u37 Z1879 37),(R u101 Z2745 101),(R Z3949 u76 76)⟩,⟨Z917,(R u121 Z2106 121),Z2908,(R Z4072 u96 96)⟩,⟨Z1189,Z2348,(R Z3263 u125 125),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u91 Z1374 91) 92),Z2411,Z3372⟩,⟨(R (R Z360 u16 16) u136 136),Z1734,Z2641,Z3854⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 Z1912 37),Z2784,Z3974⟩,⟨(R u22 Z1025 22),(R (R Z2194 u44 44) u171 171),(R u57 Z3002 57),Z4096⟩⟩,⟨⟨(R u65 Z63 65),Z1503,(R Z2482 u110 110),Z3503⟩,⟨(R u65 Z424 65),Z1791,Z2658,Z3916⟩,⟨(R (R Z805 u76 76) u96 96),Z2022,Z2829,(R Z3993 u84 84)⟩,⟨(R u22 Z1089 22),(R (R Z2273 u76 76) u124 124),(R u57 Z3118 57),Z4114⟩⟩,⟨⟨Z158,(R Z1574 u27 27),(R u121 Z2525 121),Z3644⟩,⟨(R Z488 u76 76),Z1845,Z2700,(R Z3934 u124 124)⟩,⟨(R Z859 u89 89),Z2057,Z2875,Z4060⟩,⟨(R u71 Z1161 71),Z2333,Z3226,Z4132⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1666 1) 37),Z2586,Z3742⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),Z2755,(R Z3954 u76 76)⟩,⟨(R Z938 u27 27),Z2124,(R u57 Z2920 57),(R (R Z4076 u96 96) u124 124)⟩,⟨(R u22 Z1195 22),Z2354,Z3304,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1450,Z2427,Z3385⟩,⟨(R u71 Z367 71),Z1750,Z2645,(R Z3896 u76 76)⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z2796,Z3978⟩,⟨Z1041,Z2214,(R u121 Z3036 121),Z4100⟩⟩,⟨⟨(R u65 Z70 65),(R u22 Z1514 22),(R Z2487 u110 110),Z3524⟩,⟨Z441,Z1817,Z2662,Z3922⟩,⟨Z811,Z2028,Z2834,(R Z3997 u84 84)⟩,⟨(R (R u22 Z1097 22) u150 150),(R u37 Z2278 37),Z3178,Z4120⟩⟩,⟨⟨Z164,(R u91 Z1591 91),Z2541,Z3661⟩,⟨Z500,Z1866,(R u37 Z2714 37),Z3938⟩,⟨(R u22 Z871 22),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184),Z4064⟩,⟨(R u71 Z1172 71),Z2340,(R (R Z3234 u64 64) u191 191),Z4136⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3752⟩,⟨Z635,(R u101 Z1896 101),(R u22 Z2762 22),(R Z3958 u76 76)⟩,⟨(R u91 Z961 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4083⟩,⟨Z1199,Z2385,Z3317,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1470 u157 157),Z2434,Z3412⟩,⟨(R u1 Z389 1),Z1755,Z2649,(R Z3900 u84 84)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z2808,(R Z3985 u84 84)⟩,⟨Z1067,Z2220,(R u121 (R u91 Z3040 91) 121),Z4105⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,(R u57 Z2497 57),Z3611⟩,⟨Z455,Z1825,Z2666,Z3926⟩,⟨(R u1 Z825 1),Z2033,Z2843,Z4052⟩,⟨(R (R u22 Z1102 22) u150 150),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190),Z4124⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1598 91),(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨(R u91 Z538 91),(R u37 Z1873 37),(R u101 Z2729 101),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u22 Z883 22),(R u121 Z2093 121),Z2896,(R Z4068 u96 96)⟩,⟨(R u22 Z1183 22),Z2344,(R Z3258 u125 125),Z4141⟩⟩,⟨⟨(R u71 Z332 71),Z1712,Z2613,Z3757⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z2767,(R Z3965 u96 96)⟩,⟨Z989,(R (R Z2164 u110 110) u122 122),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4088⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z2392,Z3322,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4162 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2406,Z3352⟩,⟨(R u7 Z340 7),Z1728,Z2627,Z3823⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 Z1909 37),(R u22 Z2773 22),Z3971⟩,⟨(R (R Z995 u28 28) u148 148),Z2170,Z2999,Z4093⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3443⟩,⟨(R u1 Z402 1),Z1773,Z2655,Z3911⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z2817,(R Z3990 u84 84)⟩,⟨(R u22 Z1083 22),Z2254,(R u57 Z3112 57),(R Z4111 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1563,(R u121 Z2516 121),Z3635⟩,⟨Z484,(R (R Z1842 u44 44) u164 164),Z2685,Z3931⟩,⟨(R u65 Z849 65),Z2052,Z2862,Z4057⟩,⟨(R u7 Z1148 7),(R (R Z2325 u110 110) u125 125),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z4129⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2571,Z3696⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u37 Z1880 37),(R Z2748 u125 125),(R Z3951 u76 76)⟩,⟨Z918,(R u121 Z2109 121),Z2910,(R Z4073 u96 96)⟩,⟨Z1191,Z2349,Z3292,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 (R Z1393 u89 89) 91),Z2414,Z3380⟩,⟨(R u71 Z362 71),Z1735,Z2642,Z3866⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),Z2790,Z3975⟩,⟨(R u22 Z1028 22),(R (R Z2195 u44 44) u171 171),(R u57 Z3010 57),(R Z4097 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),Z1504,(R Z2483 u110 110),Z3505⟩,⟨(R u65 Z431 65),Z1799,Z2659,Z3919⟩,⟨(R (R Z807 u76 76) u96 96),Z2025,Z2830,(R Z3994 u84 84)⟩,⟨(R u22 Z1091 22),(R (R Z2274 u76 76) u124 124),(R u57 Z3123 57),Z4115⟩⟩,⟨⟨Z160,(R Z1578 u27 27),(R u121 Z2529 121),Z3645⟩,⟨Z493,Z1846,(R u37 Z2703 37),Z3935⟩,⟨Z864,Z2064,(R (R Z2880 u64 64) u184 184),Z4061⟩,⟨(R u71 Z1167 71),Z2335,Z3231,Z4133⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3743⟩,⟨Z629,(R u101 Z1889 101),(R u22 Z2757 22),(R Z3955 u76 76)⟩,⟨(R Z942 u27 27),Z2126,(R u57 Z2921 57),(R Z4077 u96 96)⟩,⟨(R u22 Z1196 22),Z2355,(R Z3311 u124 124),(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1451,Z2430,Z3386⟩,⟨(R u71 Z369 71),Z1752,Z2646,Z3897⟩,⟨(R u7 Z725 7),(R u101 Z1938 101),(R Z2802 u86 86),Z3979⟩,⟨(R Z1049 u5 5),Z2217,(R u121 Z3037 121),Z4101⟩⟩,⟨⟨(R u65 Z71 65),(R u22 Z1515 22),Z2488,Z3608⟩,⟨Z444,Z1818,Z2663,Z3923⟩,⟨(R u1 Z814 1),Z2029,Z2837,(R Z3998 u84 84)⟩,⟨(R (R u22 Z1098 22) u150 150),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u91 Z1592 91),Z2547,Z3663⟩,⟨(R Z518 u27 27),Z1867,(R u37 Z2716 37),(R Z3939 u76 76)⟩,⟨(R u22 Z876 22),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),(R Z4065 u96 96)⟩,⟨(R u71 Z1174 71),Z2341,(R (R Z3235 u64 64) u191 191),(R Z4137 u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3753⟩,⟨Z644,(R u101 Z1898 101),Z2764,(R Z3959 u76 76)⟩,⟨(R Z966 u84 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57),Z4085⟩,⟨Z1200,Z2386,Z3318,Z4154⟩⟩⟩,⟨⟨⟨Z35,(R Z1472 u157 157),Z2435,Z3424⟩,⟨(R u1 Z395 1),Z1758,Z2650,Z3907⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z2810,(R Z3986 u84 84)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2221,(R u121 (R u91 Z3041 91) 121),Z4106⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1555,(R u57 Z2499 57),Z3612⟩,⟨(R Z465 u26 26),Z1831,Z2667,Z3927⟩,⟨(R Z833 u145 145),Z2034,Z2850,Z4053⟩,⟨(R u7 Z1137 7),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4125⟩⟩,⟨⟨Z288,(R Z1603 u96 96),(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨(R Z541 u76 76),(R u37 Z1874 37),(R u101 Z2732 101),(R Z3946 u76 76)⟩,⟨(R u90 Z899 90),(R u121 Z2096 121),Z2899,(R Z4069 u96 96)⟩,⟨(R u22 Z1184 22),Z2345,(R Z3259 u125 125),Z4142⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1723,(R Z2615 u179 179),Z3769⟩,⟨(R (R Z673 u16 16) u142 142),Z1905,(R u22 Z2768 22),Z3966⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2166 u110 110) u122 122),(R u121 Z2936 121),Z4089⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z2394,Z3324,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461464 ok2461464)
