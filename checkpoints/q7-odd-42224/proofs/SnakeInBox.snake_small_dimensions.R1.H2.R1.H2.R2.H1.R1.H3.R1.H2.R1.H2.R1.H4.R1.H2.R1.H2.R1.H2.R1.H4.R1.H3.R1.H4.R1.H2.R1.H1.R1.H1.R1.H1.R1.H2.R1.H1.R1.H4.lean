import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1711229 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (lf 8412526040113757855876) (lf 125907840311429) (lf 15638257865)) (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1712335) (lf 15906709681)) (node (node (lf 12416458901) (lf 12080242740) (lf 12416458901) (lf 12416458901)) (lf 103916265447589) (lf 14967070931) (lf 70927023726655)) (node (node (lf 35736342732817) (lf 16913129596) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244511) (lf 106390194929471084095471648) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 57727649128485) (lf 44535120453641) (lf 16040943787)) (node (node (lf 11879587985) (lf 94568469331996) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 15101206673) (lf 2056371)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 68725987057693) (lf 70927023841345)) (node (node (lf 123705863938193) (lf 139653412798566) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 15504023779) (lf 3506487))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 1679555) (lf 130307900350637)) (node (node (lf 29139004465171) (lf 102265856147496) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 1531274456545771540) (lf 8523833451)) (node (node (lf 10478164982626875768844) (lf 13423370312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150620029098) (lf 139103053717709) (lf 3514795)) (node (lf 24741763391523) (lf 106115691421881) (lf 13134550210374361710628) (lf 3375433))) (node (node (node (lf 7379454313395251101828) (lf 10470088732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11068532859376786243596) (lf 7315496973) (lf 13503516619794991923246)) (node (node (lf 14295474325) (lf 11543273516) (lf 14295474325) (lf 14295474325)) (lf 417827) (lf 15101272277) (lf 70926889492573)) (node (node (lf 4228112411) (lf 13893173320) (lf 4228112411) (lf 4228112411)) (lf 106115557138589) (lf 8523603999) (lf 3277083)) (node (lf 99517413499043) (lf 1728707) (lf 13208364209916567142438) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (lf 3154452519) (lf 8412670170696942895236) (lf 15638241481)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1712209) (lf 130857723101360)) (node (node (lf 12416458889) (lf 125356405981236) (lf 12416458889) (lf 12416458889)) (lf 846777897163571348) (lf 1810525) (lf 14093889002893577273406)) (node (node (lf 10625612834976808796176) (lf 125358553464916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8523358271) (lf 123710025113761) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 68726792478821)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 6107603027) (lf 137454121795762)) (node (node (lf 102814874558611) (lf 12885450816) (lf 102814874558611) (lf 102814874558611)) (lf 12953526441) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 123708011454609) (lf 864796144299262110) (lf 15504007331) (lf 3440955))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 1925327) (lf 15906676909)) (node (node (lf 46731190509573) (lf 109962437656616) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 121510599237829) (lf 8255135803)) (node (node (lf 6936696433977169445004) (lf 14228676692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227823600260169882) (lf 9298167940976811344076) (lf 3326217)) (node (lf 55528357404707) (lf 869299194305118384) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 14832738501) (lf 17114718439)) (node (node (lf 99516339626117) (lf 13892943916) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 15101272265) (lf 1711436586065690716)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 1008928926708908190) (lf 3522845)) (node (lf 125905692598437) (lf 55530505183301) (lf 1071984270166769830) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (lf 6912598055) (lf 98531217785703672605851654) (lf 15638012073)) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 12396576851988690042896) (lf 1007699)) (node (node (lf 972865490509791368) (lf 105565599039546) (lf 972865490509791368) (lf 972865490509791368)) (lf 4228177943) (lf 68725718605909) (lf 140204578824383)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (lf 4228341791) (lf 1013431976446263456) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 14698586323) (lf 1769656)) (node (node (lf 837756402579759250) (lf 13893107776) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 139103053766869) (lf 3260675)) (node (lf 87650737709102135901454371) (lf 35738356162593) (lf 59930162520133) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 837765199746654370) (lf 1679437) (lf 139104127590605)) (node (node (lf 10182981046450943836164) (lf 123156577386536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953460881) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 8117414155484147122316) (lf 15302418532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 9298167940976408625308) (lf 3244303)) (node (lf 29139809902597) (lf 869298094524989600) (lf 1062977070777794724) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304812916909) (lf 14832738445) (lf 140203773485231)) (node (node (lf 7822230220957683957892) (lf 126455380754476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 1794139) (lf 139105000063196)) (node (node (lf 12819095707) (lf 14228774996) (lf 12819095707) (lf 12819095707)) (lf 139100905906333) (lf 53332690051153) (lf 3178789)) (node (lf 125906229502117) (lf 55531042086981) (lf 57731273269289) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 1646665) (lf 7315742763)) (node (node (lf 11879456909) (lf 16912539772) (lf 11879456909) (lf 11879456909)) (lf 16040452267) (lf 123709085556881) (lf 679987)) (node (node (lf 972878685320413320) (lf 12482895930) (lf 972878685320413320) (lf 972878685320413320)) (lf 170428463366166) (lf 68725987057749) (lf 140204511707326)) (node (node (lf 10805813393) (lf 126459138850916) (lf 10805813393) (lf 10805813393)) (lf 96114251527134608856825886) (lf 7181475939) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 630851) (lf 15906726117)) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 1744981) (lf 8523849851)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (lf 105016045559979) (lf 139103322218709) (lf 3350935)) (node (lf 11476983971) (lf 1441222253865320480) (lf 57731139018789) (lf 3522881))) (node (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 188022797254726) (lf 16846250171)) (node (node (lf 2214846487) (lf 16913031292) (lf 2214846487) (lf 2214846487)) (lf 103916399599773) (lf 8523620447) (lf 3178773)) (node (lf 55528894275589) (lf 680003) (lf 61029808365607) (lf 3342673))) (node (node (node (lf 1433745) (lf 1105987) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 663631) (lf 16040960209)) (node (node (lf 253975) (lf 105565196386356) (lf 253975) (lf 253975)) (lf 169328347856916) (lf 14967087323) (lf 139104060407996)) (node (node (lf 14966841503) (lf 15302516836) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 70925010313249) (lf 3457321)) (node (lf 8412526040113757855906) (lf 117111478853765) (lf 128108608659657) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (lf 1368103) (lf 125908377182341) (lf 15638257833)) (node (node (lf 1695903) (lf 1105999) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1695943) (lf 15638077617)) (node (node (lf 14563942549) (lf 13893009460) (lf 14563942549) (lf 14563942549)) (lf 101716973625493) (lf 14967070875) (lf 69827243663455)) (node (node (lf 53328528777233) (lf 17046683727) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956091) (lf 12987084341976450596896) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 57729796874309) (lf 15772442795)) (node (node (lf 14027071633) (lf 98966515908636) (lf 14027071633) (lf 14027071633)) (lf 35737416622125) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 68725718556749) (lf 70927023611969)) (node (node (lf 12953329809) (lf 139654889193596) (lf 12953329809) (lf 12953329809)) (lf 140200686117023) (lf 15772459235) (lf 3522871))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 1794253) (lf 139104127639725)) (node (node (lf 46731190509587) (lf 105564391079976) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 1531270608053633044) (lf 8523833435)) (node (node (lf 121506840682651) (lf 1695811) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3547567)) (node (lf 29139809902627) (lf 106115691421873) (lf 13134568224772871192612) (lf 3408201))) (node (node (node (lf 24740957921293) (lf 11274616839) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292645) (lf 14027432133) (lf 13503584176538449985582)) (node (node (lf 12147925125) (lf 13087637548) (lf 12147925125) (lf 12147925125)) (lf 417811) (lf 15101272277) (lf 14020102025499227553884)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 140202833862875) (lf 3326235)) (node (lf 125905692565667) (lf 1859779) (lf 1071984270166999238) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 8412670172895966150788) (lf 15638241449)) (node (node (lf 2214731785) (lf 15033171975) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 53331750395977) (lf 130857454665904)) (node (node (lf 14563942537) (lf 126455917625396) (lf 14563942537) (lf 14563942537)) (lf 828761849185206420) (lf 53332555817045) (lf 14093889002892771967038)) (node (node (lf 10625756950164884652048) (lf 126458065109076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823350956079) (lf 1013431976714764496) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 12101532530700077023240) (lf 59930565189677)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 5704933395) (lf 15638143161)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 12953526441) (lf 123709890978005) (lf 3195139)) (node (lf 8265006124671624773776) (lf 1144019871287591070) (lf 15772442787) (lf 3522875))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 1794243) (lf 16980484301)) (node (node (lf 46732801187861) (lf 11274936360) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 990910679573217476) (lf 17114833147)) (node (node (lf 8117288054694580748428) (lf 15033172035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187765) (lf 8265136760400524181660) (lf 3178765)) (node (lf 55528894275619) (lf 869299194305118368) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 112711552868493) (lf 12080021511) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884139) (lf 15906480325) (lf 16040911023)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (lf 12148170915) (lf 15101272265) (lf 1711438235534458972)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 9371954918371161129118) (lf 3178785)) (node (lf 99517145063557) (lf 55531042054213) (lf 1908841) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 927851487757353094) (lf 1925227)) (node (node (lf 5436088337) (lf 15435874311) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 972878685320429716) (lf 12482797626) (lf 972878685320429716) (lf 972878685320429716)) (lf 170428463464486) (lf 51133398294557) (lf 140204578693311)) (node (node (lf 12953329823) (lf 126458870415456) (lf 12953329823) (lf 12953329823)) (lf 8523341883) (lf 1013430876934635680) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 59930162339885)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (lf 97318524526761) (lf 14295916691) (lf 15571026104)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 67624193450027) (lf 121510733455517) (lf 3285391)) (node (lf 11208532131) (lf 70922862583857) (lf 59930162520101) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1053937981860438178) (lf 5436448837) (lf 139104127590573)) (node (node (lf 10537312403) (lf 125355600674856) (lf 10537312403) (lf 10537312403)) (lf 7084346957107568115856) (lf 990910679573102740) (lf 17114816747)) (node (node (lf 8117414157133615890572) (lf 15435874371) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665325) (lf 1826911) (lf 3260687)) (node (lf 55528894308389) (lf 1597507) (lf 1892455) (lf 3293515))) (node (node (node (lf 9961593105864873607174) (lf 12885426183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 15906480269) (lf 140203773452463)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 6376104027) (lf 139105000063164)) (node (node (lf 14966579355) (lf 15033172047) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 70925010329693) (lf 3375401)) (node (lf 125905692565637) (lf 55531042021381) (lf 57731139051561) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 44535120453701) (lf 109412288176133265261609002)) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 14027432081) (lf 1666398938913718322)) (node (node (lf 1269787) (lf 13893058618) (lf 1269787) (lf 1269787)) (lf 1396149972701069334) (lf 53332555767837) (lf 140204511576254)) (node (node (lf 12953329821) (lf 138553766936676) (lf 12953329821) (lf 12953329821)) (lf 106115691405487) (lf 6778806307) (lf 3408183))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 876635) (lf 16980484331)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 46734814781461) (lf 8389615723)) (node (node (lf 51129505521685) (lf 138551351017536) (lf 51129505521685) (lf 51129505521685)) (lf 105015911211163) (lf 139103322218701) (lf 3416479)) (node (lf 12013887651) (lf 11806492703664705503264) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 11342585993) (lf 3506559) (lf 11342585993) (lf 11342585993)) (lf 26941055131685) (lf 7315497029) (lf 1957999)) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 188022797254678) (lf 16846119099)) (node (node (lf 4228128799) (lf 17046683715) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 6510338079) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 811075) (lf 13208364209916567371846) (lf 3375445))) (node (node (node (lf 1695889) (lf 1597575) (lf 1695889) (lf 1695889)) (lf 8707709976289488486540) (lf 647239) (lf 16040927441)) (node (node (lf 10671546515) (lf 12080144436) (lf 10671546515) (lf 10671546515)) (lf 1387137825643986964) (lf 14832853203) (lf 2089087)) (node (node (lf 1318945) (lf 15435874383) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 12987084341976450695248) (lf 3522857)) (node (lf 8412490009117514285188) (lf 125907571875973) (lf 1908967) (lf 3375457))))) (node (node (node (node (node (lf 548899) (lf 3539297) (lf 548899) (lf 548899)) (lf 2751782947) (lf 7822338331541218279556) (lf 1908965)) (node (node (lf 1695919) (lf 1695879) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 1827023) (lf 130857723298000)) (node (node (lf 14563844233) (lf 116560312827956) (lf 14563844233) (lf 14563844233)) (lf 103915996881045) (lf 14698569883) (lf 14093889002893577404510)) (node (node (lf 53330676293661) (lf 17047347326) (lf 53330676293661) (lf 53330676293661)) (lf 4362592303) (lf 12987084341976316379168) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 44535120437257) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 102265050841116) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 1728595) (lf 1859763)) (node (node (lf 10404369013426501148690) (lf 138550948364346) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416622761) (lf 68725718556701) (lf 70926889394241)) (node (lf 15100813457) (lf 140200551866543) (lf 15369789603) (lf 3359035))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 1925325) (lf 16980484325)) (node (node (lf 46732801122323) (lf 11274838056) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 121506572230805) (lf 1695939) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150619963546) (lf 139103053717661) (lf 3383707)) (node (lf 55528088969251) (lf 106115691389105) (lf 13134568226422339960868) (lf 3424585))) (node (node (node (lf 24740957888517) (lf 11275395112) (lf 24740957888517) (lf 24740957888517)) (lf 103915728511147) (lf 14832771277) (lf 16040943847)) (node (node (lf 14295408773) (lf 109962706092076) (lf 14295408773) (lf 14295408773)) (lf 3959840803) (lf 14564368585) (lf 1711438235534573676)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (lf 106115557073053) (lf 140202833862815) (lf 3391773)) (node (lf 125906229436579) (lf 1613893) (lf 1071984270166999206) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (lf 6912548903) (lf 1630279) (lf 1908937)) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 53331750395921) (lf 129757943038128)) (node (node (lf 14564139169) (lf 138550545711156) (lf 14564139169) (lf 14564139169)) (lf 846776247694688404) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 10805829789) (lf 138552693194836) (lf 10805829789) (lf 10805829789)) (lf 69823350956063) (lf 1013431976714764448) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 128107132035209) (lf 68726792478765)) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 745555) (lf 1900760)) (node (node (lf 102815008776339) (lf 109964048269376) (lf 102815008776339) (lf 102815008776339)) (lf 1581241) (lf 139103322218715) (lf 3227907)) (node (lf 2617548835) (lf 1144019321196232862) (lf 8634112179769926238370) (lf 3277119))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 1925339) (lf 16980484269)) (node (node (lf 46732801122309) (lf 13892911144) (lf 46732801122309) (lf 46732801122309)) (lf 12953460905) (lf 990910679573217428) (lf 16980599019)) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 9298167940976811344028) (lf 3162383)) (node (lf 29140078370853) (lf 869299194305052832) (lf 1044961022799544484) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 12080701492) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511141) (lf 13758931085) (lf 17114718383)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 1843417) (lf 139105067180221)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1144036915530023070) (lf 3359011)) (node (lf 125906229469349) (lf 46734143692805) (lf 57731273498697) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 1035923583082487942) (lf 8486430125394151096454) (lf 7449976939)) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 14027432137) (lf 811091)) (node (node (lf 972878684649324680) (lf 13087752250) (lf 972878684649324680) (lf 972878684649324680)) (lf 170428463464470) (lf 68725718605853) (lf 140203773386943)) (node (node (lf 15100813471) (lf 138553498501216) (lf 15100813471) (lf 15100813471)) (lf 8523341871) (lf 1859683) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 68726792233005)) (node (node (lf 10403111059) (lf 125354795368476) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 14698569875) (lf 15571026104)) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957909034) (lf 139103053766813) (lf 3293443)) (node (lf 11476967587) (lf 1441187619047604256) (lf 59930430971973) (lf 3440961))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430763) (lf 6241787981) (lf 130307497500845)) (node (node (lf 12147925139) (lf 126455112319016) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 6376022039) (lf 17114816731)) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 6510338139) (lf 3293455)) (node (lf 55528088969221) (lf 565315) (lf 61029942616103) (lf 3342667))) (node (node (node (lf 1187975) (lf 12886007872) (lf 1187975) (lf 1187975)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 2080563219) (lf 139649520484396) (lf 2080563219) (lf 2080563219)) (lf 1482805) (lf 6107586587) (lf 139104999932092)) (node (node (lf 12819095703) (lf 15034081376) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401632412) (lf 53332690051105) (lf 3408169)) (node (lf 125906229436549) (lf 97926681079912863791333380) (lf 15638257893) (lf 3391835)))) (node (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 40136939708425) (lf 16040960235)) (node (node (lf 11879456905) (lf 17046757502) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 15101206729) (lf 2056419)) (node (node (lf 32437539397651) (lf 116560715481146) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703145) (lf 68725987057741) (lf 140203706269886)) (node (node (lf 15100813469) (lf 139653278580836) (lf 15100813469) (lf 15100813469)) (lf 106115691405471) (lf 7181492323) (lf 3424567))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 51132995510293) (lf 8389615707)) (node (node (lf 10478164982626875818004) (lf 139650862661696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 138001528610971) (lf 123709890863261) (lf 3449251)) (node (lf 8338730055520019054755) (lf 11806492703664705503264) (lf 13134568226422340206660) (lf 3178821))) (node (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (lf 11068262641749675245580) (lf 5167947789) (lf 69826438324327)) (node (node (lf 10537312389) (lf 102266124582956) (lf 10537312389) (lf 10537312389)) (lf 3557187603) (lf 188021991850006) (lf 2072701)) (node (node (lf 6375612447) (lf 17047249022) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 8523604059) (lf 3195163)) (node (lf 95119098552483) (lf 1614019) (lf 13208364209916567371814) (lf 3391829))) (node (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 8707709974640019669132) (lf 778319) (lf 16040927409)) (node (node (lf 86871553228934) (lf 13087703092) (lf 86871553228934) (lf 86871553228934)) (lf 1387137825643986964) (lf 16846135515) (lf 70927023824959)) (node (node (lf 35736342749213) (lf 15436734566) (lf 35736342749213) (lf 35736342749213)) (lf 4362592315) (lf 12986944728738600452128) (lf 3195179)) (node (lf 8412526037914533249156) (lf 125908377247941) (lf 15638257865) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 8412634141899923931268) (lf 15638241449)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 1958095) (lf 130857723297968)) (node (node (lf 14564139157) (lf 123157382692916) (lf 14564139157) (lf 14564139157)) (lf 846777897163571364) (lf 9224371956933029675162) (lf 14093889002893577404478)) (node (node (lf 53330676293649) (lf 123159530176596) (lf 53330676293649) (lf 53330676293649)) (lf 4362592287) (lf 123710025212113) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 89464347790445215167578120) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 696403) (lf 1728691)) (node (node (lf 102815008792731) (lf 139650460008506) (lf 102815008792731) (lf 102815008792731)) (lf 1515701) (lf 68725718491165) (lf 3162371)) (node (lf 15101075617) (lf 140200551866527) (lf 15772475619) (lf 3391803))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 1794255) (lf 15906676941)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 12953460909) (lf 1531274456545656852) (lf 8255266875)) (node (node (lf 103914386137229) (lf 14227767363) (lf 103914386137229) (lf 103914386137229)) (lf 9224218816401005428890) (lf 139103053652125) (lf 3227913)) (node (lf 29140078338083) (lf 106115557171377) (lf 128108474425509) (lf 3457353))) (node (node (node (lf 9887797112474236461060) (lf 11543085063) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304007577771) (lf 15906513101) (lf 17114718443)) (node (node (lf 14295670933) (lf 11543371820) (lf 14295670933) (lf 14295670933)) (lf 3959840787) (lf 1777877) (lf 1711438235534573660)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 140202699612319) (lf 3490077)) (node (lf 99517413531813) (lf 46734412161093) (lf 1044962122311188646) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (lf 6912532515) (lf 6912811079) (lf 1908905)) (node (node (lf 5435957257) (lf 15301640199) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 53331750363153) (lf 1007715)) (node (node (lf 828750302433935496) (lf 139650057355316) (lf 828750302433935496) (lf 828750302433935496)) (lf 846777897163456660) (lf 53332555816989) (lf 140204578824415)) (node (node (lf 106113677910173) (lf 139652204838996) (lf 106113677910173) (lf 106113677910173)) (lf 4228341807) (lf 1013431976714698912) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 10134659219) (lf 10469629980) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 679955) (lf 1900728)) (node (node (lf 120409073868947) (lf 12885549120) (lf 120409073868947) (lf 120409073868947)) (lf 1515689) (lf 123709890977949) (lf 3252619)) (node (lf 2885984291) (lf 1581121) (lf 1876069) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (lf 129205167038635) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 10182836931262867980292) (lf 116559507521576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879653521) (lf 972894631594852500) (lf 16980599003)) (node (node (lf 8117414157133615939724) (lf 15301640259) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 9298154428528259072156) (lf 3211535)) (node (lf 55528357437477) (lf 869299194036617376) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 12482723847) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577765) (lf 15906611405) (lf 140203773485287)) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (lf 12550824099) (lf 1777865) (lf 139104127525053)) (node (node (lf 10671579287) (lf 14227767375) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 1843297) (lf 3391779)) (node (lf 99517413499013) (lf 55530236715013) (lf 57731273498665) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 1035941177349128326) (lf 7315742819)) (node (node (lf 9731940489) (lf 16912449543) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 15101206733) (lf 811059)) (node (node (lf 972878685320429704) (lf 109963645616186) (lf 972878685320429704) (lf 972878685320429704)) (lf 170427658059798) (lf 53332555767885) (lf 140204511707358)) (node (node (lf 123708011454623) (lf 139653010145376) (lf 123708011454623) (lf 123708011454623)) (lf 8523341855) (lf 6913040483) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 13429720636300764741676)) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (lf 11879702701) (lf 981901281160872082) (lf 2056315)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (lf 11585104751532957909018) (lf 123709890928845) (lf 3326211)) (node (lf 15235063971) (lf 1441222253865320496) (lf 59930430971941) (lf 3506497))) (node (node (node (lf 11342520453) (lf 3441023) (lf 11342520453) (lf 11342520453)) (lf 1053944579064422562) (lf 7315529805) (lf 139104127393965)) (node (node (lf 14295408787) (lf 138549740404776) (lf 14295408787) (lf 14295408787)) (lf 434227) (lf 6375923735) (lf 17114816699)) (node (node (lf 2214846491) (lf 16912449603) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 69825498701915) (lf 3326223)) (node (lf 55528894341157) (lf 581699) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 1302673) (lf 1597447) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 1695823) (lf 16040960233)) (node (node (lf 188435) (lf 102266661453876) (lf 188435) (lf 188435)) (lf 169328347856932) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (node (lf 14966579351) (lf 15301640271) (lf 14966579351) (lf 14966579351)) (lf 9298010295745849426076) (lf 70925010329681) (lf 3424553)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 15638257893) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (lf 57727649128487) (lf 57729796874311) (lf 15906726059)) (node (node (lf 14026940553) (lf 92369446043676) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 14027399313) (lf 2056403)) (node (node (lf 50029725442067) (lf 123157785346106) (lf 50029725442067) (lf 50029725442067)) (lf 12953526453) (lf 53332555702301) (lf 70927023841377)) (node (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 6913024035) (lf 3473719))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 58826892337187) (lf 1695949) (lf 139104127639781)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 10478164982626875817996) (lf 13422362691) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 7010609527555859234970) (lf 139103322218653) (lf 3482023)) (node (lf 1351717) (lf 1441222253865205792) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 13490266249) (lf 10469212167) (lf 13490266249) (lf 13490266249)) (lf 11068532859376786292772) (lf 7315628109) (lf 69826438291503)) (node (node (lf 12147990677) (lf 105564659515436) (lf 12147990677) (lf 12147990677)) (lf 483379) (lf 123709622493385) (lf 68727732019293)) (node (node (lf 2080595991) (lf 13422420040) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 6376087583) (lf 3244315)) (node (lf 99517145063587) (lf 1630403) (lf 13208337187768711561254) (lf 3424597))) (node (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 8707709976289488437388) (lf 909391) (lf 15906709713)) (node (node (lf 14564139159) (lf 109963242962996) (lf 14564139159) (lf 14564139159)) (lf 169328347742228) (lf 14832853147) (lf 70927023726687)) (node (node (lf 53330676293663) (lf 16912449615) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 12987084341976450695200) (lf 3244331)) (node (lf 8412526040113556504708) (lf 117111747289221) (lf 15638257833) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p1711229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9256dc83d109104c60b8813095631be437a863b0c962ac256cc4a709b5023e214808f084d2b5e349870895ab1a3c34985c115a7277417b4ad18336067449a4acf853a0a4c11a4acd90921f7e41e87de95970e4c18a4ac98d261b9a563c7cd08792b161be83368ecf1d043b34ac3874a0e9c0434ac18c8a24da55fc24b068d2af636886d7134529e61cd8a789577156438442b38566021a55cc35d0de9097619786110ed1091612e82610c32091255bc60d0d592ad636586f495671b34558c6cf089d2abe1b486f489d712742758592955b289c4214aab87420e8c0434aa9846a06cc11b4aa78a321612551c4e715452a9650d84c29547038408a4277849609da550c2c303d208da54fca1b05f92a7617882ef00352a6e1b68a9983c20c3254bc1e115211d964238764952b289417f4a9388d611a43784a9186da0c1a547c4ed0d692a3636586f0951719a438c4a8986fa0ed2543c6b90c621b92542c9f70bbd2a0e1bd834895031afc3734a7f905a212a53ec1a709da045a219c3dd07be10ca53dc9dd0b8129e61ce808694ef203441687e094eb0a440b5808694e71cfc3c9476989de1ad23a1c7430ed11e16416878485730ae40434809908e2022538c1df060d29be1cf834294db0bac1834a6b8c9a1bca534c4350866118c2054a678e7a1ffa532c6f30df21b344e44a63894e130a530c5250dd11d76420875c8f071e0c3c84a5f85da297606a83088f0720f43c14a5b8ca61bca512c9b30f651df6420877c8647219446388c306460d7c187830701aa28924a4c949003529664448971010d295e3c1880b907a202a48ac91510e2006a52ac2cd04690c8e18f83231185294e166868a94a3181435a4a4f8bee1ab2526c60b0d69292e1be89f09493289c3fd4a4788d21be2522c9ed0ee5290e2d285cc948305cc0994a3f80e610f43a788410f9928f62fd86ac947718142e54a3989c228de30286ac946b1b442a286f494671b2c3794a318bee1aba517c6050d5d28b64fe83be9003200c4004a2b89ce1aca422c57f108a211c3fe4a1d85da036c1844851943a214240bc83d102d1e8e3a187a29453146c0c2857e944f214c4284a2585d6006a511c8570f3b20f43ce4a2190ae287e41e87ea943b214c3d8482f8c920b2413f809b0d191e5e19086ae8b731d0c3cb42218cf2163a0d0c1a10bd6088435745b78d361b9c4178853108516d62da88490e7a1e443ef82f70b7212fa2dac6e70dd61a4c2db85b505ee12fc50dca070f29286606b84b30999271e29286e68443273c38b86690342286449685eb138e25ac4b4871b0d5e1ab41bd832709da23fc4b282d7041a1c9418987990e8a1e343d882f704420eda50cc5eb142f0cb43574a15905e1a6a509c2cd03260f3a3abc0ed06191ce603987390ead28460e682f6941f075c17b49af833e021a02dc32907460b3402d80868343271c4b587170cd225a4336865b0e360dec0d0892d073e245c16f89af11fe283c46489b78656279a02dc05b136d283e10683130f321e7c3a2873f0f1a206417b85dd037e074c0e6859512ce2394409c605102526be4fd83210d5e2324302820d12ce165c2ee88190e7e1e7c18941a186f606843578327065e23fc46482d7041a0c4c3cc879f0e8a1cfc3c6881905ee17740df81d3039a16544b388e5102719242e541a186f621fc4b086050c1e259c4648597041a177440988190e8a1cfc3ed88430f3e0c4c16a86930d320b5c16f88ff122e0c9c1d386b113e6021c276896312ca068439284c1135e02fc1844a0d85b2282e0e982f6941326d44244a078e821f8a4fdc60f13f5281616c82f8940709fc13d81b504ad28061dc89fd8f66275e42388448343142443f89610a3214944b288ad0342275a4f9c4e70d61275e250858e938f271c38b866912d2196c38d89d713e61bc4313864d0cee191447289fd12cd27fe25a86a893e727cc313864d0cee191447289670cd225a432d89fd93f223244fdc3250d5d27e62cb81cf041a16fc2ee89f7900e27d6429881293e725044b08667137e25944d388ad06f619a44b486f306da0d8c1ab88e5125a245c0c282df064e27c44f388c893e30a9c10683b5062627be3d889ed90a61e624f5c2d30d1907ee005801503f527a60db85ac93cf183c35749e5907a1ed24f1c00700e61cac420874e93c30b5c17e472f800e1cb6397872c93bf16fc4eec79313b720b440649d791fe271c38b866912d225844a0866713ae1bc428489a7139222b44b180cb05ae27664e282f893af189c326864511ca259c0eb85970b7e2756406873f13a71e4c4e649d185b20bda4e6c2d705ed271e38b866912d2199c2f586af138e19144e849c78bd61abc4b089410de61bc428489a7115a27244e389cd13a3259c2f789cf865e23224e6c9630bd617441f2832711fe032c26387e30e821e544e5c2d705f11ee63a187b8938f25044b089c912c6269c4568509037e0c044e388fe939314c42a0844e938f032c17f89c58f2a1d043f189c3894e13024e0c8470fb926fe296853b089d26f6003843d0e5a20ec3e749bb8a721bc24dcc44d0a9d26de11a82370366085a4dac73d0f2126ce423878e93630d6419d827a834306840c88086935f1b9437386310a4a23941b588ac935b245c490891d13570fac25f49a98d2e0c4a4d3c5350a8e113a4d2c0f90ab60e1c26d86990629) (q (ReplayFast.packedGroup 6 0x2e76237854897370b5c5814a9d89fe2e640a4806d15392e6627e84ff06852e5e48f8559124d2e5603481489727193c3444b918d721c22205c3dd08152e3e1a683cd873e0f322fec5fd0cd21a2a5c6c667171718f43444b898ef208925c3caf90ef20bea25dc695097617025c2c6270ba12e0e32d868a8f231ae43c84b81806203c25bfc65b0e0d2df62348465085d2dee1f2842e96f3075c0e688d285970b5c50842b985960ae24dcc44513712dde24384810d152dd63738691097d2dce25384dc8aa316842f1454d8aa2110c2a64b718f220be256dc871010d1e463c88adb0dcd1886310825296df0774125827496db0b6417e4b6b895a155426c4b6980d206640a94727907e1c9c003483b82f616123eec84707ca1f7425f474790761d1a5b3c4ef0c22017c21b4b658cd2178a5b1c5a90d51299e21384d904021f023f5ca670fd52d862fd86b296bf0c941874b5d8c061aba5adc02b061d2d664fa877296af0be450d84c096ab183c35a4b538a421b9a5a8c31d061d1f563ea843c969f27bc1dc4b4d85d20d4c1864b4b86b2249a5a4c6490ba12d1e30684e90d592d162cb85ef15f22a442df4b438c1a1aca5a0c32b0d692cfe2a284cc967b123c2154acd965a2b343734b3b86c20c3a59cc6930d2e1ba459bc7990b7d2cd62ce859f13792cb628c84c09637183427486b495e71a442604a7383a627823f1c3eb0fc51de6539877895671ba453fcacd0981299620785de93930b1415a8086901b1b8c3ccca7f10191d3e27086b08e8b1d3c03940d78d960c044c780d7127a134619689f281af1b443658927165a243c16c8301131e0ebc59a88d901ae26740e989d10f1a139c3a286ad0f320df45818b1a81af2cb436589850d9a2574180898f13922acc44e86d10d3e1a7432883fd14ca13442e780e101ae2bcc1b94b358d960c044c78b33865e27ca596c6cb130a1b344ae8301131e272434f80e716592cc64ee82fc965f03b41844b2b8d3e2caa596c4e709992cae2c9846309951cee193830686031b2c180896d0e762ca61938a46964b1804356473f8e7e1de2591c3270d612c7624880730fae20fc3a64b17864e0c22587c321060d2c261908a478c1a1aba3bbc83d0eed1e3e2fa85ca86031b2c3c7899d0e7625744c28ab30c0a194434e85cb0b921abc1808a4693cb27943bb478f8f1e1cec562c3270d5d1f3e3e7843c8f1f1cec193878e952320243ba478f8d9625744c28ab30c961ac41f5873b0d961a843c7880d0e7e1f8454880bf06120dbc45d84ed132e146c25384be9523131c58e8509132e1be428d836f11751e3e39d86cb0d421e3c0df8a9111ea073c4d3c9fb11b11f8e2cb85bc8f1f1b2c2f583eb16451cee365895d130a2acc325873a8e83032c58c473b8d962c3c49e86cd0da2249c4ae8985121e2b144ce82d91612032c45d89a70df20dc447a81d705ee1e3c3c987950e761cfc3a087750f6620343f18b1712da0fac59286ad0d5e13b4197899711b2129c153837d151212fc2bc83b6964b23d40eb85eb16452c5e277825d0d5a236430082a715f22682584c6cb0d9a1b44493895d130a243c562899d161222ec4d386f906e223d458b86ad165223d458b8b250d592c5e0eb82d905f21e543a087e30f261cfc4068b2b09de2c5c4b64b2b8bd62c841f58b298c1a25b2590c5c10d2a130a584c6cb0da2249c48782d905f21e543a087e3158a26745908997161a0b6417c87950e821f8c590899716121ab455b896d164b0b6417c87930e7e20345928b278c1e2362592c3eb0bd6074c591c5c10b2e2c6e2fd89a0961f1b2c36686d1124e25744c2890f158a267458788bb01960b6417c879510061f8c58d4b218a36270a58fc4970b252c2635584e9161225b258ec4e912da298e1f58a6296370cb435884ed09de265c4b68b198a362c561f584c6961f269c1b486f8958b2c3c365890f0da2249c16c895d130a2acc36682f70f1a1d143d28b151176269c58c80bf161624f430286cb12ba2614559869d0b9211b456286af021a1ab2562c6cb12ba1b344c289a70da2249c35b814b02362b1258cc6cb12ba261448786d1124e0b6458782f715661a7430285c9162e0fdc4b64b178f2a1d043f18b08962b1b2c48786d1124e0b6458782f701961e543a087e30d3a2c544cb851b0c0a17241f284c6962b1e543a087e3162625b43028b099612298a589c4e9162318243564b0f8d3a06fc51d4b0d89da1ac2584c69d07ca0fac5844b0b86d2066c37c847302a52c262e4899c8fa3195c37c4733887a1ccc3e84b0780de09fa4dfc69d0b4626fc378473d8f221e4c39e873f10922034374868f0b7d2c1616c8a10960708341894b018bd616f42e2859703ae074c4788603117926be1b283c907a20e8c4d74aff8d7e0df437289fd076d2bf601e803f062d2bee2df868f0dc92be62f7820d04492bde10685f104512ac655886f308d22aca3f3c53909c2134a100c8530fcd07e60fc800d04012bd605884ff02651eb60d182cb06520f3a3acc753104e1eb2068c00701a21c9c41f875895e707cc0f1801a94670d8c5194af186c61bd2577c5630e2d2bb60d3859295d705ec1dc4ae987120eda573c9ed10850aee15d808695cb1a7438c4a8b8d962a2a571c2d1057a021a3e5c4a10b211ca639487cb08792b862cb85be95bf0c5418980f70422083c4f14add8d72) (ReplayFast.packedGroup 6 0x23346134c2d90b21fd42ed4c2b8ede215a614c1ef061d309e0078019002e207a612c7b3076d17e6254850b09810fde1fb85f90b911dc6007877098470dec32d871898430dbc37a424184c2097c03382410e521d2a5f8c93117e12e7e0e68b9e983f19143784c1d8ef208b2206c40d0cb6178a60dc7f50f2530661c5838d0e691f5e2cb85ef0b7d124624887290fad305e2148c158b82304e40487c297fb19345fe4c118d8a0e0c55d4bf392062fca607c1cf0b7d1e3e2d0878e981b0314605c0cd137930263828a2109b1301e1f585c0980b1cdc601c50b0a2e1f525dfc187038607445df4c01841a17bc5ef4bff841a2f7e2cb85de964317cc1f58b2097a3003c5e841b1847a167c0d842a98552018c1304bcd92e20d9c5ef8bcc97fb23a43258bd9801e2f625fdc01710592fe65ed893897ef12ac2604bf592061be437a863b0c961b3c5f9c019002e003c41a4bf18032005c007883697df288c3834bd392362f4a5f6cbd70f6626cc508466180e620a43304beb947a267a5f4c59714c92f9e17581e1060d2f963628aba97a72f7c5e94be186e22f825f1c2ed01b20c225e0c5f317812f8632686f8800f001c3c0824297bf1bd437c86cd0d9e195c0074bdd92162f6e2fd86ae97b3005c00c881897af0a9c1db4bd5960629141124bd38dea1be436686cf0cae2f4600c801712292f3e51e898a979b1bd437c86cd0d9e195c3b8c0190ee12f2e1bd871a9793154c38d4a4b871e292a570c1cf15c1070610281c1045119fe33f86f0978f083418b4bbb947a23c259aca3d116d2cae2fb85a10b9a2c2e2e58acb88d61012563c6f90d5e1a041e84a9d86421ac2537c1cf0459292e16f8209062525761b18321061105be46588c513c502d60b780b501f925661ac806904e9255634f84cc92a312842c9494d8cde169c312494984962eec00c494585e22e642a18129002e1b641a1494193661e6a495c2f105de112a47ec05d093e029a471c2db05ba1cba463c6d7068122ae36b8a6e856b0d3415a82c514f2021c093833e911b1bac37285150a4e1aec3e7485389fe1b6c429888985de0d1a442c69f099d21ee44f81d3116921de16b831490c30b5c18948538db6112c09782f1068d04be097844a8ee3005c41e47278c9218f400c882c83b71c9c39787710f9e18bc0ed484784f609d431e86490032003c0fe405b8742016a420c359153920fe16f8a4a8037223400d4839913220e241bc875106d20d64368834907b22244a44833912a20ca418c861106120b6448882c904f2274413481f90ca207a40cc8691031200e43f8802889f221422747af80721eba1e9c87907a50f7e24183de8827120c2094415890610523fcc8850ff1104623d83d70821113e43d844e80330064227400f801e113a00bc017089d006e4a6801a9073256400d48379256006a41ac8fd003520ce4aa801a906322ac00d482d92a2006a413c95d0035207e463801a9033238c00d48039282006a3fcc94500351ebe43b801a8897112c00d43d387a6006a1f0c3e100351106220801a87bb0f7400d43e387c6006a39bc7af0e6d1d8e3d787628e931ebc3a4443d8ff210f2039c7f900e5001e3fc80068e63209c39847bb90822b1a395c8410e551d3641f874c8ef71eec3bd47878f761e1a3b7c83d0edd1f1641e87c48edb211c3b64755908e1d523a8c8470ea11e9e42387a68fdf200c3f747c990061f2230dc82d0c351fd641688188f8f20b43e344f790a613da0d8c85303611a6e41a869a8fe720dc34d47d390721a6a3b7c8330d351db6418869a8c37207c30d44f78fe613da3aac7f509ed10f63e9843c83631db40d847518ede06c2039c75500e51d363a680728e6b1d4403940078e6a001a398c731000d1cde39b8006953b112c54e43cd95960f323e6c47f0f992ac61ed8b3494d30f745584433886629a24fcc5ef13f12bd629b8b2a937f0f8c4df4a138a8e2c2a194c32914252b2e1638b8e95370bac54d4aa185be2b2a54bc607154129f61968a7c8cc711fc331449188f212421fac3d507e9198623f866080a700ec029405180760142208c0410821124e23c849293d30bac54b440587ba1012030c04300c1128e24084a281fb011407e4215808e0852109c0470425085e02382168ad712142b544b787c212da203c3dd080d10261ee84088b5b0f8c4f4456d87c616b22b4c4850ad9105e242856887bf0f7c20b441387be104a33ac4870ce910561ef84148c430a643104145828a2bd25e2c5970bb92f0e57986e68ea71d4c0394b718a4a2dc2395c72b000d2f061f5842894eb196c2ee47ab8f761eaa3d2c8530f4902860508a74942b214c50a42b785920adc0434bbf818a278a5dec24b06812eee36c83408e5b048c003872d0ebd1f3621e86610f9a210441144fd89fa13e438d4bb988de11c413d4a7f94fe1b9a56dc91b15b52ede351869f0c492ed63338718975b11942378688879b0d3c5d683cc97670e7c38e4bb18ac2157451f4baf897612fa5d6c6d7073e0d3c15e8ae3024e0cfc1a182ef0c421c623b5c76b00e52eae2bd841b09b1062603981890ed71d3441f876a975326c40a44ba780f201dc1d64ba58cde1c625b8c0cb16e12e8e24284810b212e8635c86e695cb10fc223854e8eb3012c088439987321d640394753904e1d4a1a2c66915ca2d9219fc3450d420cfa5cfc1d311dd))) (q (ReplayFast.packedGroup 6 0x1722033c74d0e96019a67cc36f061133ce3608cf299ef129c26c4cf5884e176c4fa87c099e71b0c51f4cf181be0c22677c4d90d2a176a676c531099933a634a85c299cb18142e48463198f1a3434282930ce91f5e0e987d69963136c3488aba958b289c55d46118c22245e48b88a58c1a336a308c611123e21c443789131232106445289230bf628f435784e7065e0c9c209891d118223dc25382d7158a24842f983eb1416074c56a878d0f2a1e4c50a8a0713b6166c2cc8cbd16423036285851718192b162fd86450b421e3c53ac5e703660a72452c8a5123a27cc452891d09ce32c4488832f064e230447b85f1041a1ab430289210b2e331c505837b07121e3449380d713ea29d438c48a599ca248430286af114a0cbc46048a599ca248430284190972191448d8a69196224442f88ac511ee33a42ca86970b92172c45280350f1a10144f68a9316060e2406b4ceb806a1012674ccb11222083416b88a50f1a27b44fa8b030bba0dec1c4865b124e035c38c48a585960be446e80cb06e22292672c5970bda0fac672832f064e230447b8ce783a629ec5054ce587d617b42cb85af0c22106435789e71182103c2538cdd09b2154c5cb86cb0e2e196c33b85db0de227d428487db197933762f6859719b9338e20785da99c3154c38b4cdf830a032c1df8a2505f1282e16b8a0a99b713bc3564bd397a6237265fc9c1098132c650b8cb1142e32fc66c84e7123a13bc48b83eb0b5e26dc46084a7142e17ac207859719b6136466ec7e90fda20243e387f50b8210a410e85de99b733642778a17122e103c273891d094e17ac3088553172e1b2c38b865b0cee176c37888150a1227044d64cd9865a1ac266bc6cd0de5335628d8cd3894e130426c8cd193821fa2308c4ed0d620cb43084ccf8c961be2666c9db1601332627086ac8c23184465a4af5854e321253bc5bd0fcf29dc25f4611961a2bd43228af50c9a1f9c48e892115ea189c48888dd0c2220442dc8ae111ee0c9446081cf054e2d1465f4ae183ae2732308c8dd0bd633241f589170c2218044608ae11245332646e85eb0b8a2c040e788f7064a23023f3c32f0a722bd43558cc90dea24842f586271236230419388f703a60b5c17b879313b617141f287e70996038425883730cae190c5e84cc992361a7c36786cd099611ac5e84af59236332448e84e10a721bc436786cd12aa1ac45e8810115e9332665b8921196a332465688f6999332fc66485970bd6074c306891719970fac4eac9d50b8115a60b685689993183c4604cc7865e0c9c46088f7198b074c10682d70626250417b4cc3942a1e32660c597197f17ec4914cbd894e12e44d64cbb898a1a542e04cb98c1632d265bc605196b13b43564a2b865a28aa641c40f190529a632286f314d21a742e44cb38fde206a658c6051241294619384ed14a132be30586ae995b0c9c5864c7d98fa1c5a655c6050b9132a61908a2e994f16842f34ca581ae307a2e3c5c70d5d328e1c38ca182fe0ee264fcb2d193b286c17c4c9b93da0c4a64bca770b890a5614a8c9685f7076417d4bbd85de2ef264cc2f102520d0a64bc1b904a50aee16782ba882b1ab42fd860d0829325616b83890629324e1748353060d31460e88c509923127421b4c8f841a2c0c2f08c8d8fea1e7a645c033080d2c7e29b8b1e816f02dc07e4c89910a11a44aa4c638c56318a643c4ad095e26f22afc7cf0abe1cd207aca3f0f9e156c39780f515b132160e78b44990717c464186970d2a2c0c63684d8990708342ef881d10361e8c3f78b030d3213625c9c2c909362e4a640c6a3099d28b651686ea8ce319c438c4c7f8be2103c214842b07ca12242e486850b2a31f632d85da98f728440e687930e7e2bda63bc32118ed31e660786311097276c42586e498e71564382440d8402289c26c840d0e0917e626385f907ce28fa617c5190dce212440587df10860fac2f98b1518e631bc25f862f0c521a6425584bb0faa30bc0ea873698ef0b1c1af83d0981f18c46074c7586c20c2214ec5e70bc60a741094c7387d617cc638c5bd0d2a12fa3b1c337015a0cd419b861902461d8c3ea4c6f8952144463386e698db1fbc3d04acb8b42179c2f18673042600340d9878f15961732635c8ed06ca22ca634c309061e0bb417581f103ea20621c7c391071e1cd227bc12109ed319e42487df097d319625584c298c716646074c6182b2059c2bf4c5d870231741dc40d981d2036441e42e785ce12ac3b64c5f851a0a1c1124c5d82ae0cda62dc6950bbd316633386d30e2d315e3e7859b0e5d3156152838b076d314e3be874498a31d140e1872a90430b7c58146378f160ac221ec637087a2082627c4a9097d313644d895b147d312e459836b11d931260af8336988f0f641ea84be8aaf166c2ab403780da00da622c9810032003c00b88388ee325c43b84bfb8c8a2fea5f8c64b17e12fee4bc864b0032003c5fd4c438c8a2422620c64511dd30fe32b864317e530f61bd871898770e5c1ca87448aaf07142df4529830a0ee222cc557098211642944c3987062f5a3fbc3e107c61aa2399c47908fa160a22cc4c108b2130a294c7330fee14a261bc3d907aa130a61ac2a506fe0eda2abc4a909e6130227bc4a90a16155c27b415b82b605743844c3388fe11f43824c3187b20f6c50a4c2f838a166c25d8a14984f) (q (ReplayFast.packedGroup 6 0x1f8e2f687e287ef16841fb40ed8e46304206cc0ed01b131063268c40929b1b4c4a64bd991d22f625e8c91b17a134e636c8d3887bf01241ef4d9986b2054c0a6806d0252209a6bec985001e35f26cbc7a30fa536561b68a6a95970cbc5654d0d8b2e129c20783eb0bbe34342614d9381e605ec0894d91881e129c2cb85ed07d61704403880f04021f2450384dd0852130c079804b017e04526c7c4270ae212fa6c6c77b0449362e4fa8bde9b13093c1a34cbd90922a023bcc77915f1316e18b8cbd0f3e13743fa8c5a969f2d3c4304ae78d7e0df457347998f321ba26c3c1e1104d361602689e29b0728243754d8181fa045a6bfc3ef03b21702415c7371056198a6bec9850032005c4134d7b8b2e17b42df4d7987360d1c0da8252882701242094d7786d2151c37c4b0b84fe09e41a68256948716945858a4287630ec442a4bdf8bda2f7a247c48f030e16126bac48f0b052fa62f68be89ae70fa41f789bc9ae315646a4869109b135be35c871f0e09028e343868b08ce028c251475193ee176a0e4c2df0b2e083c11e81c90bbe1d4440a47f38fde1fca6b6c3d107920e846914d57888a355a6b5c4b70d51338632d8ce098e31ba442487df101631c26b4c7190e2e359e0bc84169acb32cc2ed4d638a3233ac3f14b759382275c5ba4d618a8614cc0074d5f899e13341f2850919d616f2203c4cf099a11a42034d5d98b613726adca2f13210e2e1c5865f0e0d32fe0c2851b197d356635f80f494e30bac5384d57889a152a6aac35506112d7e0f58b5e98571c8c3628c1105be30aa6a9c3a11aa319b438c4cbf997e15fa6a7c521149135361b5830e9a97121c24287168763275c543431b85be0e4c18d428187b20f5426241af830e0ec419a81af0502278a6a4c7231575351e2b18d458daa1c6a573c2df16062b9c3734d4380c2045a6a0c1130052045a205c02d081534fe3ca89b5140e21245e14d3d801600540fe48458a4221125a9c6b916a534ee4ce896d131e1d044874d398da21b6c622429b852e0a6c0de43ad810602141d64a6d83ca29b252ec2ed063e297269bc0191a6d12d625a80b10a0d34de00b800f089e0bcc3fb475786d61d5a62bc6bb0c521b9236fc59918ad145628a86de8ce719cc1d087189a6b133426580bf07ca29ec17f4d33850a16142bf809502d21cd2698c3850e6934be06082f89a5b0bdc34b85c09a57072c3974d2983a61712693c5470c961bda691c19f1a4534961618b069a47063c0434d218cd21c5c0bc87189a3f316c26c4d1d8d221ba268dc6bb0c5a1b92574c72115d1345646e863112412d063078b409a23143428e87ba9a13082410289e29a0f0be468386e699830f942654cbd8fe21fb43d187f5062e1a5c2ef4c138bf60d125f7c7b90fe10d16334834516ca17a42d4829b042529263848a490afd2a9e31481c51379245e3dc83b6922716c442786e689e708341c487210d720b5c43085b10f36213c42e89b30dca1b9c3838b911416284422f865d09e610f22d8c2d70f7216e43d185b1076d23062f385e30406196c5f7886081eb03d448b43b381c2134a07ac3b3118227ec07a88f690df16f460984268c231af45b58d110dcd03d619789f3123a1064308892510de244c48c86af0d622a9c5ae860b09da1f6c3f089231242247c10089f50f8e276c07a4b97865e2d52565c4ed16a92a9e19786af0c161ac4308892509da139c48f8d09123926b630782308dbf1af437345b18626086c17b45758d720b5c2d8831304360bdc3c689b5144e21242ba45b18d721e6c3ce89d710ae15d6373857517210ece65e832711ee16c44908605064e23dc19689110b62248410c86df124617c41d981bf041a1ab43088925065a2444437891909da139c48f891d081e1c9428c84a71a2a1bac37386270d1e17442ef83e510e320544e084be8dbf1064308892510e2293c2fb841309da139c565891f123a1c945cb43b3864e23dc16b8611124a0cb448882f70f261cfc3ca88010f1a27b41068b03044a0a8415383b10766237430286490d1a1ab465a848909ce247c553891c8b630b5c30889250be6074c505878d0f2a1e4c4fa8a070e7e276c4d684e71a3a1b7c39e85b11a3610761068af7083a177a36fcd1d07ca18444928509099612943568cc10b7e1b7c50a4d1d8b82165c68dca3d124526b62d784190c22249448e83eb0b821a542cb89230bf61ab427689ad0a32247a68cc5f303a60fac56a8c2e9a070edc1df8ca3070a061c51f4cbd997a340a68bc2ad030e0efa68ac4a7081e210c424820113ea1f7c26e8b6b0bbe12fc07b83ed07ce2ac2689c3eb14cd32f635884ed123e139c48e8611124a17c420c820d081e146465e8a2f124134464eb87e88fd71fac2bd4d0f8ab6155451f4cbd8b5e165c65e85df1a1b1fd43f04d0b93ea31f62a98c7c9a13146465e4d07817e142426644e589ca2ada682c71d0daa105a681cbdb124503d61f585ed0b2e103c3f185c116d6023c2ed85df0c5e18a40ec81cb051a03d2425c1d30b8a2b544254d01954a0bfa566c4a70a322b32422c8450dcd33fe2dc82f6997f32fc3fe4b97894e247c28c8927172e1ae437388431092213410087df19fb20045d584be8fd71fac26c4cfb864e1da2675c7990dd5290e3028a428b9b16942e685cb0ca210125bfca2716fd32c63d0879d0fde215c658474b99d6) (ReplayFast.packedGroup 6 0xa84077832595d227f456e42698c4e22244c282690e3e25d4135c605151d09a613388cd1112261456e884f0b7209a4165890284d30d2c1908a6c84cf181c1668b7681b7099c5bb89810c9225e413582690372092c1928627158a24c430788cd0ff2036c4b885eb0c1a25841f5884b12060ba439d47f98e4203be4c286d71a95036e4668ad3109e16e4505890305d20c3406d80ef0ff12b4e3728add0d6e0ad2562c62704d21924135860f0bd625e42cb88cd041a18344b08abf100e27d45324abf8fae240c4d6c2e9161d2226242848717650c964be8325089210fc32c82670bf62dda192c4490c9217d414a8b1c8373260411c80850892246c12b8255037606d40dc826704d6222449889ad064a25f24d6c649135a2c3c48149ad92f2189c16c833d119a0cac4d648898c9225e448d86bf0c4e0c944be8abf1206120424384371112233255fc1dd119a0df416f8b03066a1e9c3cd49598902121c444c60f0d151906481843785b20cf60e98ad30fad0c962fd8b1c8583151c29a8018856b121c242871713090ace274841284e70edc4fe8a8683bb0c94538414f829e22243278436829f22241ac8013049609cc0a782b50679053e44483590026092c139864112b202840a781dd056609f40938dde829f004c320835904e6092c1608889029e256405082a106f6230c16482b70c9e2b0c093827d11b205240f08721017e22fc1db8a25944a272a4acc24b0679190644483590026092c139833f024e0adc19e414f84960d640098641029e375c19f464191120d641258273067b193c13d414f91120d641258273029e193c13e414f80260284150837b043222241608359001a2afc12582730c8206fc0f089590d6e1b5c19e814f0292142429e80bf1bc62b1447c893712720b5c5c34ac58e4a30944858909158a243a612cdcb18492b1657c8ac50ee5378e49a89970e42378a6ebc127056d22261ac8013001a2afc1258273003222240938dd70026003455f863d003137963908adc96ff26640e9890a8e4f2dfc1ac8013001a2afc12582730c82005448481e10e4e09f257dc793136a276c4248afa886f09cc1258359086d2dfe17a82730496004c0068abf06b2256436c80190c9e10de13e81b3086d2af61468287044d179642a8706886f06dc2fd85e71baa1ab2160c2730496004c0068abf06b210dc160827d04f606fc0d981b703c2077415082b5056e256409386b70da234e455e833f121a235c49d837b014225240a78149133e14f405f85fb132a29cc2f2872316fe1e326f0c8090fad377e237814e92930e244a44ddb89862dbe50d8a72948b311c062872a92932be45228b9a886f377c69242c186b2004c0068abf049609cc320899b0da219344ac81e104f909ce009800d157e0d64037827312910ace0098b6f05820aca218c437086218041ef464183c6190413e40b582e202841488087013a02d4088495985de092c1ac8341068e05c41398013001a2afc15b89588eaf0bbc3ab824b0026003455f83591bb6252419f806f024e0adc5b78ddc9bb7004c1398de10142376c0b882b69bb7092c009800d157e0d640a788890a860062320c6411bb5378e4c888d1120e374c49a4de184e60bbc3ab824b0026003455f835912b325646ee42738496004c0068abf06b20bbc0378069003229e456185ab11121b640b883ab05360a7c139862492b3092c009800d157e0d6417781dd16de256403780190b56222414d8171010d377e32b86430031377613d864f108d1d5e0f087569bb7195400c4dd9921225dc4a7899909e624da6b9c2d71ae62c0a6ebc2b704f50fe61fc80eb099d375627784129ba70edc5128a0a9ba31b2c6e7c6f308de1bd259ec04f167937361c983129b9726cc4eb8ac905f137261748308818f031c4714abf86b204ac36d892b157d231e1cf88c69a0b19b46828d529b8f1a2c23386869b8b1b5c6a94dc38d721c7c55d4dc18256053a6dfc6670e391c16384828f0e0920a603988289b7b0f441e582d115552a3e1968a8e9b770cb458d4db98c620fac6384db78da62ed26dac6b91575222636c88889b67091c13a4db18a6a1bd26d7c63b0de536b61c4899c9b5714743754da98d72315c56e86e70c5e143451f4da78a4a129c53f4da581be35526d1c1d103861cba339c5e90bc61a742d4867304251dae32386391889062e3b5818a9b430dec1be871b0dae03d240bc597041a17bc2ef881d102e1e8c42b8d9f95ae2c0a6b0c4cd1ac2101a537c5f314dd36760e9859705ae083418b879b0f3e202439f87f5083b10742e04d9b86b20d0a6b1c5ef1ac535ce3d188109ac7165c1068a731836177a699c7c9084d3496327863d1889339609581508ccb093c31e86650c49320628d80cb13b131ce64085c8986f035c29886f088b330dc22c4bd18c8e33925d5c6d70da61b545e84b1d8906121c2f445f98a321c7c35c86e71086289c6398201094e156442487df097e21344008bab15760a3c56c816508fe00f42bf857b0126114c58e4281850217e222cc47d08b11cce3998d32883b17c420e4c7b85ae31ea687c3d51ae534262f68d62990f11f46874c6f807e34222afc47d0abd2ec623e8bb08b9b00342e64c4d87b2321a608c98318991c9e327872682df218c0b7494985de2522364c64f1a491056024841489ef1af463742e58d9213da0d8c2e50361)))) (q (q (ReplayFast.packedGroup 6 0x168c00b844f001e1fda4b8c4b10e8d25865bc8b9f11790b06178801a80f701ec160414f80f6053a393c07b0e4d256603d8d60857301ec15c494980f6377205ac07b0169251603d8d6c928701ec6de475780f61d5a498c07b1a6d246e03d8d22920701ec53442bb80f60aea007c07b001d005e03d801691d301ec4a248cd80f62722423c07b108d006603d8018814301ec050488980f62b0a440c07b15550f3603d83cc856f01ec15b480d80f62b8a3fcc07b137d1e4603d89ae8f0701ec53c405b80f6016a043c07b010d19564ef82f6826b05240a984ff0269100632a840081d703ac1ffc3ff09a510060f984010ba11dae1ae8a348067132c01984cc8e8f132c2668a9319151a064ed85bc8ccb027c05282348c831e4417b45ff8c0a26622f1ca910b811756620864911e516a6324878e8b4f1b644cf88f30b4e199222ac57f08aa160a2a8c98d1172150c2998c44890f1b4437a448587060ee2241c559196112061f384be88ef0d4437940db83d6036a223c40f09b110fe1bd8aea852b06b44f1415180da0542109cd790685031e06382fe81b7038c187408581be2cea041c36f19e101ee240848700f610fc4bc808501b624c41978327119a240c10981d312fa1a2415080831292261206dc32d010b0214498829512ea13b406d4295890e120403d86850bf625f423b8981052a261430689610c1e233421f897913e6111a23bc487090201ec04289310d0a183c466843f12f21a2416388e90bf625f42cb860d12c217ac2ff8c0e810b01ec2408487010a183c342444792e2097e1f584a70ab2103c66e84d8810b02145868974810b2334243848100f602144c086850bf625f412f860d12c20a544c2843f12f21c8c22342138bf6084a223c559081e205a042c6dd119a02142238974810b1c94243848100f61a143068961075e10fc4bc8943110211dc3588083130a1ae42738c2f12e1020e0428083090a121c38e8d4b08931b5c1d44447890212143a784ed0b22162c0ce8ae4887f01ec24084870c0a1a121e2c3570611014e02987470e690eb61538af884bf1214243825e863b07c45a642ab830e1ce2133c20d063109560f38b5081df0b7c6e640db834e2e8a03dc0ef0432189c22384490902121c06d897917f619243b5860504ce23a44be820d00f6261435c8255055624c448181cd05ae1a2c17b82a10f2626d439f8849044a1b942f8871f12c236ec4ba407b810a01ec2408485090e1c74357868b078a0b4a155c60504aa1e5c4984255854e0952138cbef09b1036e07780db0c4e112421f85af04e2196415586810bf625f41d6831d12360b7c241833d1205120e4748483054e24c41b1832107910c762fd897d11d2020c18e84830aa20a9c498431d863a240a1d6c2950bf625f4042808306f60eac1d68551120635cc3eb455186c61b4417486f5068e05144ae425f86f60e2412f4483990a23a2155c8e9039e08643138481090e1a2c1508213168a25f2109c483010a121c109427181de08642418447010a121c3268d2504e20aac4be85fb0427178c58e85a904250aae31382aa8717074c11443258b2e103c54287e285570c7448182ab16522582155c2ab064a24c4390831d1206103c65689750ab20e2440b4325863a240c1558481090e0b1c345860d12c20c946568974864b1ae438f832509a225c2192c519101a1f8a155c43f130a352c5d5832512fa0aac3204325930a352c34e8483090e17ec2f142ab930a10fc6a58bab0dae1a8424284870e3a0dec04280830bde165c1d4820d05be2c3c0df85bf1936201a138c4471a4a189c04280830902121421f848704e20aac4c2871d1a961a2c36b8bab0bf625f421b890306be0ea2155c9431102120424386b9055625d434585eb0bf618344be89610b2e0c74481835306be246c49883830e422b74421884f1092289c3dc880b07162e4438387e30b7a19744b883e909c22e8c5d8817b055a0eea18ec7d710220ad62dc8a0a85571c7c56e88431092289c4058b770bf625f43eb890306a60d7c48d80ed126103be46680ef05862562077c0ef119908be1558a3e81df03bc3078b77045e279a133c483090e15420dcc2d707120c4a077c8e903722604224843f0cb2099c31389310c0e02140418485090e2ddc07782a10752095412f42698f760a8c155874484bf1c744c242558e420c920dcc25f12fa036c223844917f606e412a893112360df416f8627052a261436282690b2e075c4e6878d0f2627b45138a1513b6218418a85bf0baa135438642958d96352a134c9fb120509562408487052906e631380830da209a412a890305d20d1c0dc8af1063a051418441b98da2095448182e903720d0214ac60f14a509a63138357120609560eb89cd0f26276c6bd825d12c106e60428083056a1bec1d540db888e0214224823901b619345fe8bfb04aa094c14a81bb036a189c0dc88cd039e1e0c58e897d04d21fe4408877b16ee0a8457c47f9919a021403d87d712060c1c5bb832105a51e0e46686270bd617ec4be860d12c209a43c18abf15ea24c23c1c5970bff201c4fa820d14c909a61a883571262240c3eb8a570e75097e2ff8b1c8373183c3138b77054206e448181d7139a1e0c12f41b986ae077206dc449087e26040dc80db0cb223a4224808504a609a4302862701dd1cee15381cd04bd03be49887f916ee) (q (ReplayFast.packedGroup 6 0x179e45f85e716571a7435b88c0943f232439188d5081e326c50f885701da2aec07a86b706ba179e37a8dcf0de614d431d8c2680f71c8c03d8905071215646b688eb124a294c1ac85e694a70e24391898d0b6221746da492587121c8c07a80ed0eb716c442e45e795a61b4432b8a5280f71d6c1c481b30e46156403d88ff10fa24fc4af85f9177e25ac07a835d0da21bd46e786f30a6a35b4472814f0c86005c007880280f7174c391807b0bce23ec1eb85b10fe1179e3918d790bce2fbc4738b2b121a2eac1ac892491cf0d741b880f511b6219c4738bbe8bcf24244bb888f1bfe2efc1ae80f480f71c8c6bc85e712ae253c2f9807a8bcf1c8c6bc8559026e179c2f9807b121a225c4bf8bf49af3156428c8bb11b692fd62f98baf0f3621544308e070e152cae2fc872797de23ca03dc6810d3a1adc366829d118201ec5fa468187d6129c2ac86f50de614243138bb1097e2aec3f0868f0d01179e2ac8723121225dc4478dff177e03d436886f51b9e1bcc6b687268367168414e85e7001a06cc595475b87121c8c2ac875b1af223fc4b4896718a21e345054d798ab21c8c641889312a625ec4858d7913322efc4bc8baf01ea1ecc1ae86d114d637ea3adc5590e461d6c6418c5111fe21f449f895f0f6217e45eb8bbf12d6239407a8ca18ca62b4a3adc89312a625ec4858d79177e03d4398c35d1205033e253855901da30ac42e885510b616644e087ef193610443d180cf0f7e145c65040cf894e033c1f984be819f0c4c18a820501ee1cac39887bf0eb610440678cd29c130c4c18a80f718dd381e32d82030bd12fbe2f983eb0e460a9c0e783b70f621ecc5138809162a318c2e085170a161a3c5f74d9f87e61702688c8ef07d62392628c9ed144e367a203c407006a133a59fcd110e892a5e30684348d9330d462843fb8ae2109a01bc3fb03e600da0f4c0e1167d015e0f48607152e1b245a4805708093816007840499870b6466146558d261a3c32a4df9933625dc447894f1bf222d2701c35b11b538061dc87b10f66289c4d98ad705ed37ce0708df29bff17e44cd4dfd8a0a12da6fcc72316a6213c3dc85b918310e0e3918382952b073454a8bd69a971c8c4cf8d4b1bf137ee5eb88f0970f03b447b438387062e1a6fcc84f16a5352e2dc87b91126254c4bd8c189a5f049c6a54c199816031e06382dd1a5d302e62a8c0b077230641df4df78b2e17bc6074df586ae0c1a6f9c54506e2255437b4df191422d4c4794def855a1cd25c3c2d90f7216e43d58b8707712efe39180ed10ba1ee42dc848518aa0e345df89d09bdb12bc05484dc984b1c846124deb8fea1a6a66ac0cb19a937a61dc83b701220a8c0c54de381ba378a6f3c02501a1378e069801a95cb038c185418d831a2b92381c68f0e0617726efc59707d61f9c2e045e58b3a19743b685e4974714945d14cc3998627426eec37114d6193436686cf0df2151c5494dd786b629aa6e6c3eb19b936f60658c810d262b326ddc649056e09fa6bcc5f9133d35d64ef88f495a71b445694d7389ce22c26b6c2a7076e1ec43d98a2713662b5c50847058e0a15fc2bd815b0127024c0c44d61876e0ee4156818a87af0f5c1ec855909b1352e0c681488117022c0c54d378a8e35f2248c40f115911561de84550b060ab42484b95802204a45ca8086826b04d40b881489a630a9c4764845830a2112696c3531a4b0edc1dc82a7030a2282691c51b0196270a680c0dd1069314e629824299e302a40684183830635d260cc2ad1831302e0be81810e69031e6d180c685b70b6c16e8c0a996315fc22a8ca18a161eea1c6c38d1941326e2ac8cf696e700f40208b72818f031c17b4c8b81da24925c3c9d1140a0edc0e88b86981b29143a24baf87d620244e081d3175d2efe5df8a04975f170458a8b210b32166c6064b1587d620244e08baf162928862ac8be514422b62624c5f912d5309635c8da697e3074c1f58d00968b1c8c467889f0ab22d125f7c70713cb1f3462a89e518bd2ece42e88550b7220246964bb1894e215442d89c10fde33f25d5c38305b21b143918957112e25fc4c680ed10ba1ee42dc87ab090a0edc50289d1018a03340d748518a5221440764ba58d7221125a2c4a716892e8e06586b916e21a6453f4b87818a06ba5bbc9d101e92d460f081ef104d1d8e6248762969b14cc2a18bf293031b2c4c040518852023c0284b45819632fa59dc0dd00aa066408845fd893e17f259bc6d317492c7659b86e4961f1b5c64c4af58346064c0434aeb865a28ba01bc0dd006d2b960cc808695c7003c00b801910592b4e1ad86f2952323b43218a928e4f22d447785350e4e190c5484ac59b4634c2561c6cb0e310ece2a283b2814b1a140528686957f0be405f8d5e835f05fc0d74aab8c621cf231fc63f0b9d2a4e00b800f0032006a548c017001e20b20fbc00f03ed0ff620183fd089e005c00c83dc950b005c00c800f106519462a08651151903ae2a180ea94f32bec17b4a698032200a532c63b17e1296e336808694af26443f1899294a71bd432185350ee128d637986f50cee18ec5fe84f90e2d27f653588e493c725ac52d88e493bf0dc453549c98a6a24c24dfc6f507821c6a4d7c6cb0e2d26161b88a5a930314e43a3497d8a12134a4bcc975119217b446a49758be617bc4b444c9899217442e481b70d4a) (ReplayFast.packedGroup 6 0x9da158c0cb144a0ee2139c1d51b3d06260f7830c82a307940fa883280b303740a8403780b200da0c1c7090e161a4436086c30cbe11540bf82b080f7139c03d417d841a2fa203dc07b0306234449a898711660e242778dd512ca129c1398907064e05f41c48721132a2f6c4c98c83041a103c2f886ff191e178416f8815123e202436883570de610843138a5682fb23441c489871116252c4b98583132a14940c48ba1184a06040be8843109e032406189ed0f72382460582e10e5d160e1c484ef1baa261c2538273120e0c9c468861b064e13bc4b28389041a17c42c18421132234345f480bf103a0c243d182d51605160e1c4835706da247c4768bd713de03ba210c605120509ce4b288d1130e032c4e58bf10f1a26444f681b31736264a0c1c07b04e6230c49988a709de375449685590bd223e42fb8327094e146c0c1871f12762f6c49c820d081e17c464d87e90fda37344e087f5126e2b0425f85df0c0a107e1f285950b91060e19385590a3621cc494892f1af22ec42c1893b17ca2aec38587db0fca1f7c48882010ef61ffc174835719362b642bd8183060e3184245841f084206fc55e8cf28bef0dec1c98911078a17e449d43c585d20c9c3688357078a0c1c1a080d501c606d441b45e9925a24cc4618d23019633543f2840f0b7224e453981b3126d160e6bc893b094e156428d8bb117ca244469184c111f202fc18cc3270df909ce03d872304e6233c44f83890a3606142778b45119222fc2ac84a71af20c9c52488d70d8a32fc07a80bf0df909ce03d8dd509de09cc1c4831888370c9c5174319830a1c8c18c894712de258c2ac8c83131606cc4c485f30a521ec43d987b713da08045138809100226946a48d7115ae060c2c18e090d1e106c0ea85c086331c8c18c87b71002156451443d78196272a18cc1850e460ee2139cdd509de35cc45683890ab2320c45b81b304e60c9c5ed42ab82fe0aaa139c8ad116a0e242ac8c83116e22a4457885f0e460f5c451418994022e82067c03d007e0c6203dc4e700f5020e5258ae9055a36a203dc13700f6033c4688935130e0e242778dd5094e020c4ca87210bd2241c06f85f718960d540c482a7123e1ec413982df13da264458181b3132517de3908be3061e0c24175801b03de07d44768991054e09ca2f4c721129625cc2798993047f17ec2f4408389de25944688389047e2f6c4c98c83081e17c437f8c8f05aa0b5c0418906847f23441c4823f120e037c1b785f706121ec416a89ed1606186a11fc8d1047e186e5ed89928bef04dc06f8189061e2f8c18482eb00362f5c0f788ec819f13bc03d80cf1186233c1c48bdb0bcf1c8c4648d79143e235a067cdd509de01ec09b80cf125e24a44398933125a129c2ac85e712761c7c35c85191af22ec43828bab0ffa24e44e081b3097e0fac49b45e789de01ec06785e711f2037c1b783090d423084379853514c9179e496893310e624a4497813717b624e45d585e6819f375427787230712033c2fb80df0c3626346da885d0f722f5c475836b17c60c2418782eb03de20f230dcc49071215643918d791906255c4cf81b31336186c1b587268c371c8c1c48d7912fe225c4ab84a70ab22f8c18482e905d603d46458839144230ac5d8801d01ee166c2cc8c048bef120c529890489070e24391848311fe35e448644838ab20e2439182d70bf2120c4ab897f12d6179c4cf81b31bfe0f5e2fd8bf4836717dc0d940cf87121c8c27781370e9a0bd406f836f06120b5435082e901ea186c24180ed10ba216c3dc87a30fde2f5c58183d7193631a423d8681019e259a340c7230d011d361c4874d12c615646418bdb13151d361c487230e9a0d7407a80ed10ba216c3dc87ef17ae0f5c473474d87121c8c2ac87890e9a1adc3ad8aba8f1323fc6418bdc8e9b0e2439182d717da1d344fe872307120b5c5f6868194d61a02241c03d09062bf2340c8ef0be61a023a6c3890e460b5c5f686dd17b6278c1c4872305ae2fb42ac8c8314d623c2049c57f012615ea37ec2e90789186e1b7861b06121ec41748a2701da247230dc36f17c60c2418782eb107a2f5c0f788ea88a71ae428c891282d705ac1d542b1830e1ce46798c030af6114c25f407b826e01ec4b9888b11a224d41c484ef1baa0c9c3558965120e0ac439089951bba23b415381cd139a1e343c989b513da1cfc3da8877173621841da80f9132608240c581b3009e29bc4c842b1930e129c4b2838911a208fc4c981b3165626442f983eb0bd2265415883711a62374a2f4c2d707121ae446085b10b2a1f4a158c6f30dea189c28487e71a5108fe1c4894b12e62e6c27989ed132a1ec45eb8ddd11d906265eb8c4a80f704dc2778dd5064e1aac03d892f125221cc46188f9126624b416b8559094e17a41cb8395175624e40d9893703a617cc5d787e90eea1ff456c8c9b01ee0c441128229009e0134210818918761ce43a685830afa1cac3c486fd0e02300c2cd82b10d3618ac11f861a97570e541cb8559041a103c2f88c9b0fda08043e387f50ff62cf42f0818918761c0432e8cb08bd324cc2ac892d118621cc494892f0bce24e40d9893703a617cc1f58baf0f36215443082030bd2196c56a870c8bcf103c5cd8c6d193501ee391807b119e22fc1c484a70bf2235c50f81b30bce0d741b880f512c21b1466185951181))) (q (ReplayFast.packedGroup 6 0x3ae6968dc8816b03b4038872300f60e2408880b50f62289c6da40b580f61c8c03880ed00560e2408886b901c204dc5eb80b501ea30d41db838d055a03ac0b7832706d62cbc634830f0d4e2d0c203416f85be0e24391886b12022e1c2ac874510ba060c3ae877d0f461eac1028aa1066a0cdc07b816e81d70e241e288db04e223c205ac6b90b06236c6da885513ae1d5c1ac886d01c202d426684cf0a12150c2998b4d0dc61b6412786270bee0f74036803504f902d63ab835901c21a9c34f84b109660c641f080eb00da003c1278347016a26c413a8627006a25f43714111921a120c2ac8583041a060c07a40ed871201c407682d70e4600ac25c81110f621ecc4f689b313ae033c64a81b9141608145cd8a1105ee37e46f881e9037e07442d48d4a82231c8c2948111117103b61c480ec86331d5c1ac86a70d3e12c425983e1068203ac10dc24f001d03b6015813700e212e403d82d701da1ec43d989ed1366033c64a81b9040a07a40e8c2d705ee272c0e88cf083d3255c35c8c3081db0b5c09b872317ae044444b897f01da156407a8c8b0d8a060c61a8485076e0e3442e82050436061c2dc87a30f560bfc3a98073192a0cd419b80a90ec21e040b7c1230876090a088c723076e15d41dc40ed81da1d5c1ac872317ae038409b82f5097222642ac8111099a133c2a185330aa234e42fb83dd07f225ac64185a6822322643ab835901c21a9c34f84b109660f84075806d001e093c1a08347016a211a076c72317ae0edc1dc857511e501c61ca8389005601ec03888bf063203d4158889f03d21a9c38140718ab20e2443188c511961c8c038889f030a14a45a787b10f661edc4f68a271366200464a8abb0e1603dc07c86c10d860a344e689cb035a0094397816f0f9e147c246858080e30b5c1c4872301c20ecc2a2876b01ea1b14076885d0f721e8c3d58485192a0cdc0bd80f3023604440a6814b005a025c1b8846d00e10e56015807b072e0e5407a838907be103415888a301ce0c9c1b68a9b061e28740f78830881b1c8c07682b110ba22843dc8c3887bf03d439181e90d4e12c43818b8710ba1ee461c88db187e37ca1e2c723041a15640c143958e460c642ac8389078a0e543d88c510e4d0f1618c86d106ba1c1218cc0e706310e5e015807b124a1dac01b839681070d040418346872f0b5c391838917da34943d8855918a22eea1cac52911450ac639188508127061439183de805701ec01588c312660ac41bd83931222024c38f8701127628f436883c5127223e416b85e714d6108437988df126e189c4fc4093805624cc4618873125224bc03d87ff12761ae404988f9064e2d0c359892d0c0a30bc49b4093805624cc3ff893b0a321ae41588395072e21cc49782d716e2156425380930ff608045138a15193635bc2ca85d7127217ec20647ff80560ac41c9891106f624cc461807b0da20f1447c82d7147a24e42f384210de624dc313833c8bcf0d7464088a6856300ac49988c300f628f449c8873125224bc59186ad11f217ac302860d173624dc4968baf0f3500ae03d87230056233c1c485e7030a0ac459188be8bcf00ac44f807b0bce1efe51e88d48bcf00ac03d85e68bd303145fb45e7919e0e242e986ad0c1a179a0b8c7db097d00ae03d817100550f7e1dc87b313ae2d4a1c1c9ed17362f3a0b8c55907121c8c0b885290f6231445e7417182e2146c1c481850e4628f4591890b18a21fec2bf41718712061439182d719be380410d8b4e810705c4099402b80f600ac458808307be0e0a229c0e318510f7e59a8389022a28dc45a4083805601ec04183839646228a041c8b1115222bc42f83890e460b5c1ef838317da22e407a88a1006f1b446eb402b87121c8c0158037131a36d44c6896f128e221c1c4872310ba21543dc87a313ae2f5c47585b1120a037c193858306d603d4634838d0106262201bc559006d0fde591890c87bf0e243918452806f00ac1c4872300f600dc1ef85e909050f7e1c487230ba6083462883df03061f6c3fd80f50b06243428c84a707ee15ec25f860d09122dea241c90d133e09c61938b6083071b140778a230e1100de1c4872305ea0b5c5f6878b12ae225c4bf88f3070603d42538183133e169c01b899b07ee106420882710f3626cc505427185ae0e243918c9510c203dc07c820504e1104606683f31bb509c6704872b055a061c3df83bd082209c21fbc413090500de0a786490366168401b83f7107234e462282f113fd060e1c4872319062e6c628879d0f621f6c3fd885703051e2e1c485b110ba2e423c4c2e91b491d361ae86d10dea373c37985350c761dc2015c55900551c0e06f832719f1186e06f8b16822b074c16b820d173617bc2cb879b0f3e26cc40487f514e61c0c25d876c80570e24391807b0c3603d416f86c50e1221743dc87a318722a8458180f30b621a0439380df064e044c1878be3061204540cc82eb0056018441986018c0233ea393ca3d12151a061b7837111b5044e06f83270225186e1ae86d10c361a0438241b3882606ca382cd270dea1bcc29a863b17e51a0606f83188c371c8c1c48d6d0da20d7437a86f30a6a18ec5fe45f785e204a46c480168bd314645c8885513ae2e822c1c0df064e0ba46aa445589562d5a1c1c7230d8a1c241c1885c85c308345e242af80e61e2c157427783c2) (q (ReplayFast.packedGroup 6 0x23d44c1895b133a017c21e409585ae368c0548bc680bf0d643ab862701c2139c44e84510c0a31cc201882705e2286407d85f680af00ac4cb893d07f2268c4c78057121e017c426880110921f7c42787b910861e944f683270a321c944c1895b1136060c4ce81c111ea02544938583117606141df82a711b2183c67d84a7135625b204ac6310e4a328c28c837d0d7e0b7c57f8315012a0cd419b82a30e6a08f412d80ad0e5e0fcc1c641c18e4a070445d852906fa249c174835314be0c2418380e31b0d07061b581c114be2d420c1c84f0f720c9c392827511ea080c493858305d222ec0c283bf05420a9c46c860f03da29340c182368407213c3dc884313da0df416f8bd706260edc46c82030542181411842758e4a07c40e088bb0a520df464989268383037c6a6405f864e146439286e70d7e249c2c188bb030a146439286e70d7e249c17486bd0d761a44375898312b6226c02f87b30f6a1edc4e08b750eee2004596802708b6161405f80c30e521f54184830b0f7a1cdc1a988f50c6226741fa81ed084610940e088d880bf146439286e70d7e249c17486eb0c4e1af44c1895b113612141df88f505420d4c13b8a5f07560c2202bc3f90056268c4c789970a3224f4392805700be1ecc4d989d716ea27342dd86ea80bf0b5c28c827504e21c944c1895b1136328c02f8843109e21344f685b9100227344e581cb052a1cbc1c28735030e1ccc1df405f8e4a328c16b851904ea09c44c1895b1136315c37386eb0d221af43178b570b6a1f5468180bf0e6e072c4e68ad50f2a0f941f5880112da13bc20688d9065e2d9c02f848910760462206c2ad0819015e015893d07f2268c4c789970a321c944c1895b1136267423688f5091a1ecc3cd8ca3091e015c42785b9139a272c14a80cb06fa2d2c45d448d85ae09c44c1895b113626cc4eb8b75139a1b9c37583e508b606fc35d86bd0c4e1f3c2e88da3164d015e0158997127a0fe44d1898f133a11b447a82d70a3209c44c1895b1136123c42785b9139a272c06588bb091a23641978a4d09de015a246c7251946345c246448f932e268c3928ca311ea0b5c4c78519113a260c4ad889b15021b9c37589270d221aec35e8b57017e032c45d814f087a114422d845716ea12fc3cd87fd0fca16142dc817b139a366414a854906f62102246cac50b6111b616b85190e4a260c4ad889b08da2364197860b149a13bc4b684a716ae12343d989b313ae2dd44e686eb07ca06fc5c2448d8a321c9424686e70d7a1212246cca3019a210c4278849109a27b42dc87df100227342478295038e0e1460644858e4a328c28c86eb1a3618d4134c2691a0511b616b85190e4a284415389b50f6a212437386eb1a361af42364483941e18c46c14295804a21dc054829488db18d4681440d854a30421fcc02b127a265c1fc890f064e10344f9898e881b269c193846d06de0db41ab88bb11ea249c0c2840c88db0c041938a5f08da267435886f50d5e13bc28485eb14d62f6c4b688f51342129c0e78dde881b20fc206446d94da209c071845583ea0c3a206cbdb13410eae071882681f713fc27d8853173202f412380fb07550fe601583f909ce2e5c27388d9147a139451b89a112da02d44ce43f98056265c1fc8b97081910ee0628c9d03a110364c782d705ea265c206843b1176032c17c8795140e1ab451b860d1a7510ee4c7830113bd103646c893d11ea103451b899c881b0b5c50887930e7e07341538af9147a26821fcc93d05620b5c4c78c81117613bc21d838706fa249c1ae840d07f223d2206c8d9131e129c4b682d71306256c44d82a714221e545038421133a10441f585f303a2103221dc8d905ae263c64088bb0602260c4ad8d75094e0b5c1538a1117da1e344da89ed04021ed44d283b50af2061c5ab80cd1c1110360e98baf0eea08b41128407809e31ba1fcc98f060229aa14ac3b707722184048828305290f7e3dc85b9077e031c6f741ad8d721c841c489ed144e0f7c43b84d51721056e39086b905ae2dc41c485e507be1e343d88843139a272c0ad8de51742009406285110a46076c55881ad0fa61e8c0dc43df85ae0e244f68a27142a06e42ec870682b70e241dc8de902b2056c5118c9484fb0bb406a830a83bb0cbc0ee827d078b297c00d43bd8b2e37aa1d9c5a30c7d0e5e5078a09150d0e562588cec846307b4118438d90161f7c67484be85f702fc187402b80560ac619789e684fb038c5af41e9819a0fcc55281e884eb03341f981e91436131a138c0c508a902560c383bd012a16120f4c0cd05f507460628c6483070414185407b92ca17c4112402b8056060c483807b1645060e015893511a20e2403d816f947a264c5cd879b1366282c51b89908227216c42c80ed8fde1fd4076411195922c0a076c5f1081e347a015c02b118601ec3568b23146e183447c8a3d126e24b449c80b582fa024e60d8a0a80e328f449c402b816a0e2403888d70056024c44f402b816a0e2403888d70e4600ac25c807b026e36d442e87b90b721e8c075858301ea2a841dc80f302f6044a075c863118a22fc16b82f7192a06e44e581ad01ee379a05ac0710e4600ac03d80ed016a0e2407587b1144e36d4241855918a103ae1c48723022214a445180e7064e36d4075885d01ea1e8c5508d9307710446391890d11720ac4073832701ea) (ReplayFast.packedGroup 6 0x1bd42968c26800f00ac0038b130411017621a86850d1a0174136829305a50826015800709d212e41b541b9802e003c53441598a761f42003c02b01e61bec25c8007081613b451e815912ce25a40c5c3891989056617a856f07ee224c4bd895313322dfc2f983eb14162b541c482d713aa1e343ca8793136a1a542cd859913da1e94503873f13b61ed464a81b91a5208243138159048623c20acc3eb054e29bc31983b5009e05640c58a3f01960fd21fbc38905ae2e6c3cd89b3141627344e58a1112c2032c62083f71169102e30286450ff2172c2e48035080a11140d98bd0800f00ac2768a3701e600ac2768a3d000e32b448540078056001c1ecccad11fd001e0158007195a24220e2c6f30dea373c31d852d15c5001e2f8820d071200ac1f585970806102c3268ad301ea1b1416f80ef0f361e7c3d388090eda0b9c3fa83350fc6170413983d917fe0b841448619038a0104003440b995a236a032ce0900ca0982201c597054e073c2f18af887ef14fc1b886f884872b4c07a8335066e090c056877f08221cba1fac513098908fe505878d13da06e410483891ba61c2438382ad02ce198208ac8db06621b4456981ed1b9e190c08a415b8a7e04fa08ac52d17e503ce0158b470056056c46b823f09da129c4bf8957112e15bc4b5838905ae04544cd8605149e267c2f88b9b041a103c641879b0f3e27b46478c5b136627043e387f50f621bfc32e80f31832284422c88b90baa02fc0ce875918fd04560ad802b11ae08fc4b584ed17d60e2408a8c82847f13b41fb4231888a2f420adc23f046200ac2768a3d0056232c46288630ade2354253815a847f08fc5a3802a86d7105416dc49d09d2183458d842f086a04242058b7d09d508fe11f8230852b1c8423e878a847f1c84209829512be24fc25384f3047e25a214ac02b08061c8435c84a706d60b6c1c4829507b60b5c2d887d286d711ec23f847d18110a5614a84f311250a563908ba30d7200ac2b7836b15ba2e842918511052a10f430a875b0e0d0b6e35c872103a625e41f58bb307121c1c16d83db13a90b6e35c872103a60fac5d98c33109618a431784f709e6279214aca9517da346c16d4231805608c465688be846300ac25c83f504622c4c0d9423187ea18140158389081a242c2768295046223fa14ac20d120221ac35c8721005615bc2f88c830aa6157414a88a3033a1634284836b0dcd1036528802a852b103c4e382951b4e210c1f683e7018627d455885de87eb00ac1fa84038bf632d2118c02b093a240443587210ade08c4451836b033a2e8428484ea84631ae43908525138e08c442782a1122d0fd61c4872100560fe4485886b120224242f78267076e0ee41fa82a102f623fc275860d093a142411843f58e4217bc133802b0ade0fac35c872107e90fe6656802a87eb103c1db83b918aa0a5440b82ad02bb05740c5436b9086213c51387b906d62e42094c14f02a60534036812910690eae09483ab02990f7e484858311690eae297853d071b17dc36c801686d731541dc815d1ac1099e1c487b113da27d4628826709ae2ffa18cc26901e90c4e29d86f0852b129c14a42fb81a6340214cc0830a0a0d1a14ac52518ce271a13bc4a7088d09d60df82fa84e3144437341eb8bda3432092c4f5095604920efc27103ce077c0f5881884e322f40f781e1103d00ae1d7802a84d30ba46fa425b86a607c418342318d721a2c346865b0c4e08c4383423783e636ea118caad0dc508be4fd88d08407227c45e8a6b0c9a1be436786cd0a8e309a0f6c6f50da22f4a0e0c2990ce9060e027822c82d71b6c095892b0685058e14585dc82871d243ec413f8da22ae207dcd1b045d031e4e58295139902a629a8dc0812b151c32b86f680bf0b7413840578056015c273802d1646243a016c02b127a0fe402b8b3311b2139c4cb89a30e4a260c4ad889b05ae017c42787b90b7216c465189cb03820dec1c2837d017e23d4493802d117606141ef402d89ce227418c875706b2133c26684690a6623a46be8827049e100c016833f133a050c5058119065e236202fc3f90056015c4d1893d132e05ac02f8521015222ea02fc93d02d623d4392898312b6226c54086e70dd6249c35b86bb0d7a189c59988d9012a115c230805f1176061407d87b30f6e1d944d98dcb100204fc06380c10b02058c3af812481f706143928ca30a520efc1c282ad0ea61cd43b080c70f2a1d9c0a0813f0182049204ac7251306256c44d87cf01f61ec43d989ed1366372c4e68a0b037e02544ce878f1341017e317805f133903ee651898312b6226c07d416b85ae139c392898312b6226c68d816b0a3a14340c187b3136607065078a11133a23641978a4c8307328c134416b8e4a346c16b898312b6226c37386eb0d7a18d459988d914220a9c4da87b51a0502a601588f507f2268c49e82d700ae139c4cb87251306256c09b80e10152142428e850d143213340c187b10f6627b43d289b3139a06fc0b5892706fa1afc43b87630dc905ae44e875706b20c646cc882702d602840368db28307038427384cd094a0b5c3928ca30306249c1be86bf076e1b9459988d9081a16c430b87d2830722743ab8319087e3662054c9a3127a265c392898312b6226c54086e70dd6249c35b86bb0d7a02a43178b3311b2282c4da87b5194603ee2068d028153))))) (q (q (q (ReplayFast.packedGroup 6 0x17960e682d7041a2e2417b45e38daa2bba2eec2d9141d17660c283be8baf1b2c02b4297840227b43658933127209dc2a9871b06f6279c58188c284a30ce414b82508bab103c6b145d182fa24e22dec32f0d5d16d62738a368b5318ec66b45a78886113432c459b8be6303a2c6c37d1041160637386eb0d7e3452283c6d50a0d0e461c8816782ce21da2bac1d30459158623f88290cc50a8e1c282a3076d15763f8881d19dd15466c587c08a6714cc67244c98d5a194436586fb0c8a154461b84c88aa31b2c60f454393ba35ea297c1d91a550d5628b850b097a0d52294c67b0b15149e33b87168a3f021c4448d50886710cc1dc451385be13ca189c64b0625140628482d913b1088629a8a90832314fc546815b091a18ec11089310322158c6a389af053e0ea2110c53f151a056c246863b1262158c11089ae89f7199c62c8d670e3113de31d8bfa89eb159c38d44f39606323460040fb871209c407d44d785b22d5a26ac37d123d1236325854715191166227801708b110d628d813c8277126c164813a8867372c3d9440794c6334413b43f98bf62d9215dc2bb0c1e1a321f4c5ef1bee073c6c6881087b311ec67b43d58e361c642b28a5a875b1aa428084b68313140c52040e981d206221c6c60d08650e2629186350dd50e0e1388c57147e148c31786ea84e31af4138435587b6170217dc53f17c1060636c81808553099c1ed85c1154e16f214ac74b0b950a4e0a78832838f1cbc47181c705ed099e2888c4e843f032c17f412985b604a20e2c1cf075906b6478814f05f620ca0c1c18311460d6446d418386aa0d4c45041818c3e0d1a0afc1d30be63074506415d8d9a1b3c37c864b0ee1056628681578c6a18b43ea40d9829e036418e413b8c9e1a3209ccc310f1903ae2f586ac815b17cc1f4862f1095022e156818080cb00d41ee405d855a060a015c02b0df60ebc2678a3680570ebc37d84cf00ca00ac5cb88d28057019437d83af099e04ec1fc805d0056019437d83af005a03ac4cd82d71b5a14e42b784cf17361e6c4d987a7015a03d43628337066a022c32689bb0d9a1b3c4aa8b0d035a2b8a045cb9b0f3e1cfc3cd89b3041a0b5c4bb88ef173e0a9c4f8823b05fe088c0ab8139011502b636881c513760d6c31d8b9f17f60bfc05f839480cb0fe402e802b00ca1bec1d78acb005901961fc805d005603ac37d83af099e05643df83af0df6133c0e986fb075e00b403280f507121b1416c89d10f1a26d44f687a50f6a2bf419b8335147a267c29c886110ee02b40af815d12ea087c275817b1511057610281d313a21e344f68a4b147a25ec4da87b50f261cfc16c8c3102ba166411f8a89045a05ec0c584eb12d108fe15382ad18a5062e026840680cb074c37d83af005a12e451e899f12f6254c368838d07120b5c50589bb116e1e343c986270c9a27b43c288f110ee0aa415380f900c9056607583f900ba00ac37d83af005a133c2cb818b11ae14e40ac823f13761bd4325864d0c76309c1b980e1072908fe29c86cd0d9e25543a78c27035b040458f415d9986129469a41598a720564368896113762734313864b0c761e4c61389db096233042e1410992822e6a075c3f900ba00ac37d83af005a2b2c1fc86fb075e133c0758109027728f44cc410991a60ebc2e98dd881d70fe402e802b0df60ebc26780eb147a2354449897b047d03ae1fc805d00561ae439086fb075e12e4267859702120e2416b81ad0f1a1ec442189cb07722e84683813b094a365c07541098b2e074c14a85ef09e60f544ea402b92122ccc37d83af00ae057448684cf0e4e0ebc37d8057117e14e4267820d052600ac47b80ef0f3e1fd40be88ff16361834275849d021210d2015c6d1005626ec15386271909057656583af0df6133c39388bf0e420e24435890111f617bc13383b7055a31542b784e507b205f42078815102e275c2ae856102ba2e8462b8527147d01761d786fb099e13540168007070612344c68cb90df60ebc02e448d800e1bec1d7802d091a001c4a3896f09e6293c4c54383800e0ebc37d84cf005a26242468389000e282c1c1878c847f1ae43908389141616c43c6884f10ba27b462b823f10ed13561fc80071209133e2768056899b368c17b448f8b2e365c581448d9596233a242cb0d00ad11de020803f0bbd11b631785bc88c302ec6fe4459801e00643fb41df83be0c3a21fc35d06b622820aec3b9076e02440ae40fb854603ea21ec0cd148910ee38f8ba4885f17b46ef44238d9628d212dc2e904b5033e0678ade882b17cc5d744118a1a1842094c35902510f6e1ed86de881b1c94422440b86b22e52192c5ed06490eae1ac83aa87ef0b7421d4237801208da1fac7250a510e363b5874c85c317bc170436b8be2367204ac371012902a61ae80a885f70d641c642db81be0bea169c5af0ba909561af8254810b0c7c04242b38da211da149c2b3082909b61ab8e02848714242624209818a0b7417c418183020efa045c03b011504564e580f39436298a015ce030229001e0158acb00561bec25c83af01e6001c02ec6050c8a1fe42e5842109da1054205849d00b9001e003802b01e613b446984b9147a105446a82db0b2e23244bc83eb195a22fc4ea8b7912c2056407a8209113e0dc410142098d8a0b5c0658a050f1a129c50a41598da20d6c56981590c86) (q (ReplayFast.packedGroup 6 0xc2435082eb0ab2129c5788dcf10662b642be84bf0a96007407b848b0fb613c41ed8a14820b054452e80db148e25e44b488950cc216ec04e899311e223540e7837b12a60f444a182a1101a0b444d0839d02ea248c16f86c5044e15642538105021e02fc06f8a63116e1f6c3f287e105ca1e945138a150f0e276c19a82610e1a166411d87cc820b01840828b5a813b069c54784ed07a20a4404e808702f21a0c2c8409d80ee02746c040db94e2036c4194151933229740a845bb94ba2f9c2dd86148cc30f2c44a8af50caf0af41e446558c762a120a8c15114da185231ac1030d61185618780e3106516ee0f781e11065147601589a089bf1b6c36c8a84895b1a8406f831f18e911b6392851909050f7612e88d485870b0c4784389912625ec35d89530d7a28fc28e86910e4a1e544da8a0710921bac317845b133228dc27384bf1315056637381590dc90b9e35f8809138216cc2dd82e7055109c668d838904e21f3a0e4c2d90d8a28520aec46d1bed05561e883c903461e0a089c32d136e13440898a2f1311044e1968a4712c6233c30a89050c6a263c5ed898b02aa2c8c65689870ab205744c68dc3041a044a0aec32d148e258c5ed898b06c60f241e8815d0326068c08184df14b20c3c14f81bf0d12083431383e082ab0b1c47588cf0c2a241431a898f065a291c4b185f30b2e05541b1898d0d7231e4256871f0a12261c2768a8f0d062bb20aac2d1057a29640c9815500fa0b1c47582a1119e18544828635131e0cb4523896307961e0c0ba891d0392089e6a08d4283931b141068597039e17cc443894712de13b44c3845d0ab2103c0be831b07ba072440e881b01ee197c3bd87c9044e2cf46c24635865a291c4b18cad0d5e17ec4c5817d102a202432a8c770c6a23ac16882bd0cfa37dc52c898d07462b0a32ac193034629641d08d048c6b0f4463b836311d637dc4c646338bf619a43394615919e0cb4523896305ae285c2fd898b0b4b103c279415d82ba1bd226fc46509450ec638f83b11b8512b62cd846d8c621e6222ec55901db1e7c07687a0889f12bc2568c4d1a1e11b21f0cbe913ee35ea1eecc2d0e19028e1e483d115ea0a7c05140eb86ce29aa073c6d30ce1003e29c84df01ae26ec189863b001e039c1ca400f889e0064007801707ba0f8426540e7817e137c06b8539093a26ec32686270b16307c25885630996267447a83e501ce243c0eb82d705fa1e4c4ed80eb0b890986319826108ba171220eca790caa1a5c58e43fb839a089212dc40f18b501c630a83fb1186096c3568071099d096e2f586050bf6183449b8939125a074c50585970f1a1e4c4fa873f13b61072038c3fb1186096c3558dd500e216921fdc32f04b50e5e38f839684b7279c31a86b1125a096c3578605126e2f6c49c88c307f623e2328c5f117d22d6411443fb881e074c2f88873125e24a427384ed126624d425383eb1b9a105421784d90f860fea31acbdb1272230c30680708993181426445a5868a24e2038c0710c29107e4e084a904ce107c3b6438f93ae1ba43b6863515610d2624a8cc680e31ab42d286ad00e2139c4994071881e17c43568651037e074c49b81cd11be127c1f284ed126a0d24352869d0b2a01c443a8873125e24a425c83f700ae368c10682d70bbe320440e881b114e1e8c3e489850c322c0c59e838f1221194635684ed0d5a336c4968873126a133c37d863f881e17c410682d718b60bdc07c878d0f2a1e4c4fa87c90e7e177c2f08b3d18be188e2ce8560869306fc0e6881311bd09961a182650691187e2f983eb1a5118661ac861703322da409d80690a9204ac0a446179112147c38d8173068517462cb85ef0ea21f5a038c071125a183435680710b4b13bc49640718b4a185403880bf0c2e183c2e846178832230c2ea89390bf6015c209834480e302fc65b893704b62b2c27688f911861754038461584b623e2308c4e90c2103ce07982fc8c23183464845f794f60bf22f3c55319ed174635781070d59171e1978cae8b4b24dc51b8107145d15de69185058fca16e41eb449f8c0a2d22191c2eb15310c0e2d2881284b7096c4998297864e27ca12dc41b064e291c49b892d04b632b44968327126a0a5c49d8bf90bda14641f58873125e24a4253840f097e1f6c3f087df040227d43e3884904ee2fa4213808f0ab608442bb8382852f015c496893507d60c9c37e89110d96129c16f8303097e2f6c14b87da8607142428d8c21114d0a5e25c829684b724dc19380bf01be035407188a7106e32b449a8b190fb61f844fa87c713b6096c49d89e911be0fac43989290d5e17ac5ed89390b2e07ac3f1840f080e18ac31985db011e0a661468c8684b70c9c12d863111be27ec35781e1064617ec2e8425b995a24d419386af13e618344998a2f0bf624b428c893712721f8c1f584a70fcd094e35d86290dc506de4e089d7178502ce36b82e9060606d43fb80b101660d0c35483a50c46094c12d85ac806306dc36b85d305d20ebc1938cad0c36297c1838309037e00c411a81b50fee20c400d8045008601d403e807f0a3606ac08b84ef10fe129c217882d03e2094c22685a31ad508d61748327060e297c30d86d7068e020c22685050d52171c2d641b78dae0ba4193861b14be0c1c1848031107a06dc0da82990d5108ce24f868a83ff08cc11a82c303fd) (ReplayFast.packedGroup 6 0x13944b489cd136a21243da897912f6254c44980fb11e202a44cf87250a4210cc62b8515015a022c6518385147d03ee0e989cd136a1ed43c989db0f0a1cfc3ca8767030a0a9c1308c630aea08941da804f009a0a2c1c38c6f147e143c08f813c81532684365864d151a30dc2a080a8818f00a445b801d0aee242a014c01d121600a449180fb133e1c94063898b0a322a0442487df109e16e43dc88430f4a1afc16c897b12a6224c62e820905ee046c46a83dd065e25a45178999094e26aa08dcd170d9103ee08d80c713160074485802912460b6401589a10d96123435786ad065e13bc46a8969024e26641f58a0d07ee1e543c98a0713b603ea093cc1f0c8a0a5429a85a3150903ee253896911aa0074485897b112626645bf83eb12f204540f480fa82370074063898b0052248c485897b112617ac302860f0c1a266446a896907d6074c1fb89d10f2a1e4c50389db1642033425d80fb86aa12fa063c56f0056268427380e1018e1ab44cf86cb072a151437886771ad1031e392802912461afc00e890b16662354272896905b204dc4bd895309ce28dc356837d13322dfc2f585b1141a02b457d884f0f1a2a044f687a50a1a1d8c43b40298056268400e890b112a1b5c014876b133e1c9459988d509ce038451b86ad05ae26645bf85eb05ee2bec31888f100de03ec0a783591a5e07f469e851f01fa2cea054c4fb150900a64c58029027e267c3928519015222944b480c711aa0cbc3078caf13320fac25384bf0fbe212437586270c620b0c34640c78056262c4528969134200a409f899f0a321c9400e890b12f6254c4498d19133228bc51b8107018e046c478835916d1046e25382d717da28446d0878d0f2a154c1008a0719f9031e00e890b131600ac4d088a512d200a409f899f12a625ec44987251a32266451782d7146e043408380a90dae2254444851f0e361c6409385670cce052c0a68a8506b211cc09d40a9815222944b440a98912262c014813f133e1464392801d121625ec4a98893018e0fac4cc8a2f065e017c46a80a90aa615ec3fd880513da08043dc85b90b62269468b8ac5139902a600e890b131600ac4d080c707d6266451782d7146e043401486d7112a1c6c62c88890936026c05440c78912262c01589a1005204fc4cf85190e4a007436b890b112a031c5ba85530ffa1c6c62c8585111205ec24d809b05ae02a60548a84818f1c9428c857b16ea1ff2054c01d121604ac054814b133e02fc39285191a7e0be2014c98b003a15bc01589a10dae242c08d899f0e4a00a41ac88f1018e11942a484fd06f60b5c2368bed1332171c46a40c780520d64478802b13421b5c08d80c7133e1c944c5816b09fa05120b5c01d121622541bd83a705760b5c5f688d4828b04ec00e82d7121504ee01589a10dae1c64336871b11e20ebc00e890b08da05444cc8077145e181419789ea805315bc01589a10dae046c063899f0e4a007448581450a92119423882d702d60074485889506f60e9444483a7031a0aec46a8bed11e2053c164813b13622c1c0538605029200a40fe416b912a00ac4d086d719321c6c0a880771a5e185c06e82ef106505462b78416828b00ac4d086d70236031c4cf87250a120074485889509fe13f41bd83a511120e9c0c68089028a1e344da89ed0f6a21244308ca3076e1b9c1418388828b007448582d7112a272c05f8149013601bc15d8a1111a9031e4cf87250a1200742b7890b12f6254c4498627173a1bac27e8843109e0dec4f687b90b72328c063411b86ba14d42a386550de503ee47880fb00df23c41ac889500da01a403781ad111205aa07dc35901c222542998d2f056e09fc327863d150902ce071830c803b0514174801d1272225401589a1052e262c1938cad0b06264c45b851b030a0b944cf872501660c241a988f113f628bc46a8151133102ce00e89390056268414b898b195a264c44a814505ca267c39282e9064e160c45b86d712f6254c44980bf01660c1c1a988f1094e03ec65f8339179103ee39281850a36129c5968cbf036e1f943ef855b0f661d0c424843501f6046c54183ba8167038c18280b304690b9619383570dfa09a411a80e30165084e3928a39132506062f185630a51054631882a71459051614b898b064e05140a886af0bfe007449c802b134232b44c9899f0d96060419386b109de25a425386af0bd60fac25f87e113b617143078d9511aa073c47841818a12146c61088b682a3262c0a88922828b248c3138145133e054635f801d127232b44c98725064e25ec4a98893148e27ec517896911aa30bc4cc4145803a24e401589a1195a264c193892306fa1b2c35786b1151a1bcc2f584ef0a120db41b7896911e222dc0c2860f145e23544cc82a7039e0ed458a87b282070c4c0818ab4803b0c8400e410585d2231a00ec01d195a264a00ec01d0696248c1b1899f0d7e0d7c4788361116e148452389690d62139c4c586af145e17ac6dc899882071bcc296865481b71b3c3668a84813b0ba437e8269073a05140c08212803b22543308a5d0b76036c04e899302a223c446a81cf06f61344523811312d225e408280a10336068c0aa88b71102248c28d89a10d8a2c546dc87e90ffa267c59188950cc2068c44089a10142055449186c505be297404e8993033622dc28d817b02a20fac4bd88930206))) (q (ReplayFast.packedGroup 6 0xa44c984ed00de0d3449182d906ca22dc54785eb065a069c5aa811f058e23544b483cf16fe0dec08980cb07d62db42fb87950d2a281c26240ad80ba24e4014899304d60074485899903ae040c093898b04b200a44c9805d1272036c4cf8631151e17ac05688d5141603ec3c984bd1999036e00e890b0206049c4c580cb116e02fc014899300ba24e429f80da824f01740a5410380ba24e409d805d12720cb4014899309da06044cc8b55023e23544b48a630302266400e8b6f121502b602e80ac80df0cb40d383cb07a22a3c15f88cd058a05e40ba859114fa10b4113405d80ba06044cc405d8b5e040c4cf806f12461afc00e890b05b225ec449812702b6017446a8979141a2dfc20e878d136a18a44f687a50f6a317461a837d1ba6218419a8205047d0176599805c82b7139402ec98b0052264c0ad8acb12d2049c2d78103133e01bc49186bf003a242c16c897b12a6224c46a8979141a2dfc3c68793136a1e9439f87b51092317461a805d0705056e01489930206267c00e890b024e01bc49186bf05b2262c5b888b7033a16bc0cf89d109d626d42848cbc824f01bc4918103133e00a44c9801d12162b2c46a8a0d0f2a1e4c50389db024e262c5a385af003a23545bf890b12d225e41f585c11a521a5437084be824f0074485806f124600a44c98103133e2b2c46a8a0d0f26276c3c687a513da1afc16c897b12a6224c66484e50bd625a41be887710c2292c19a80f701f208140c5815f055a08fc63785991afd01be28e802913262b2c36b80291326056c0ce801d1216040c4cf889511aa06044cc8b7f09da22944bc806f01f614244a8888907a903ee318812680df00a44c9819d003a2254478806f06b203ec0a781491a5e0eac0a9812b056e20cc29e821b129106060148cb71325056e00e8191075e040c0ad83790052264c44a802b09da26841d388890052264c0d28895056e12840c08951171a1c542b18bad150906461d78103003a056c1bc88b7121600a44c98895005613b45658a37134223544cc8b7f0dae0f546a387191416069416486670f2a1e4c4a88a85140e276c238853711fa262c4b480cb1641056e00e890b020606444c5899f116e14940ad88f10052264c27683d7159628dc46a899916fe22944ba8aaa83fb1b5c38c871b03fa18841a0833f05e206220fec01505de06241a1419182b623c4014899309c606440fe802b1342286436b87190e36062419f8343037618820fec1910052264c29b852b09be2a140158bb51341064600e890b0206267c0148993112a0dec01589a111120b5c0c885090a6e14ac54281fd19922ccc10985eb11aa26645bf8aab142107f600e890b0206267c5f6848311aa266416786670c0e18e434341918052264c0d284e312a1056e0ad81910052264c44a802b1342222427681a50932164438a8b92832300740148993112a00ac4d086d7177a2b2c327849707aa0b240d284ed146e01ac053827f00aa07f2072c0e507fd06060d287ca82b700a44c9802b1342056c6648029132613b426f889503022a143338c590e32159444482b709422e2a0c0c52b0301056e014899309da22dc00e890b0206267c4c5852501962b2c51b88d516fe087c3ca8793140e276c014899309da28dc00e8acb11aa2dfc4cc86ad168e17ac4b483eb1975040e08186d102b6375c478415b82b600a44c9853909c6040c368802b1342003c4dd84c90e8e12c4189865482b7007448581030052264c4c584ed0d62056c19788a5116e23544b480cb07ae07343ca8793140e276c014899309da1ac419788d5164228dc4cc4103846a09641d780291326007401589a101ae040c0c88372846b00ac4d086cb0052264c478801d12160bec32688b71376262c06584ed146e2d1c4cc811512d107b614f867481b7284c1b480db0de907a669f89ca835b1464540419f803a2dfc1ee414d87020dfc59f8a8082370f441e582c50f0503ee06980dd0525031e36883510de902a612c833106b607b2014c029127202a408f89688153007448580a9018e23540e9811b12460b6407d88b705ee1e54503802912721d0409dc4d1131503ee0148939029a267c1b4813b01b603ec37a414d829a262c00e890b0236248c16c80a9018e23540e980291272225435f851905ee26d44248a810dd21c7c31889a111e20b1c1b2832d128905ae0cd832d07a10536014814b89a224e208dc0291272225408d832d028b0d3c09b819f12361e0c32b4137879604dc1e8413b8c9635da09bc2d10f05047e1968a46823700a449c88b7023e0d441a6899f11e202a43188521003a242c06388d503a6046c4bc812796721cf4508411b8236291a08fc11f023600a449c8895101a0e7415e8af50795047e0148939112a055408dc029065a24e207dc6f30a6a1952063c029015b26dc49c40a9933200a4575893881170cac5174029818e262c01485b5133100a6063898b166623542728969005222dc0c2801d121625ec4a9897903a627343c989b50e7e1ed407d80c1011623c41538575044a0ed41c3818a81170074485856f0056031c4c58b3311aa074c01488b709ca25a44e689b50f6a022c1fa80a9133d022e00e890b03a627344da88490f6a25ec4a98893070e0e141be8923006e267c3928c570a2a02b40458a3e81f70074485856f0056031c4c58b3311aa074c01488b7030a) (q (ReplayFast.packedGroup 6 0x261c4ca893501e6265c06b832d01d6356c476832d0d6213bc4b286af07d6075c1a28509018e2ad454680f506d2189c16c88b31602032c59840f3926a261c18b89910392031c07a82d9023e25941a4836706d223b445981d7019603ca1a4c6f90dea1b3c366864b152507260e4811f12c907264c88509068a23b41968367023603d425383eb097e1f6c0e48597057d0d1619684a703ae047c4b2842f057d0c5e575893482df0cac14540a9932a13442738b33126a234416b80a911da0a9c0e68a37043626443bc8a0e81532ccc46884d1126a139c05484d502dd02a612c80a90a8214c45488ad283a3074406683da82cb1d543f4408d840227d46ae4053841a0b5c18b8b9b02ca2be41c58285011a014a08dc00902aa064c09d4083802a092c0a780828013002408d41458012051209bc009026d0ce600486168627002430c418d80120632032c00900c9055600481548147002405143058012147a17ec00915e90ae600482b885f700244a242b78012250a0adc0091235052e00487f6825f0024097413b80122332064c00907c50286004844a810f0024220407f8012028203ec009111101d6004888080df00241e6405d80120ada02dc009101901260048790808f00243c140458012016a021c009010d00e61ab8486802719b41d0871c80231494065801105fa1e544da8a0710922bcc37440118d261a64559400982b600440048013008e00e427288028073004c0088009008e207c02480391072010c41384c904c220b40be8297103a0ad441a40438026004400480470056134441b4039808e00e40098011001200ac41b813b00361564021804509ce0cb45518117106205ec21d40398022004c0048047103e04ec00d80490072209c13084e7052e28dc41a882d03a618fa023c0490086004c0048011008e200c2778b110719011e03a807f00fa2964008800900260174193883505ae0cb409d802d106e00ac40f801b0192012401c8419008e1014130820d081e01bc12d882d01f2052c4d98a111032127c0df863e82970834023802b00260024008813b003600e43cd88150f862e6c2ef85e1167a0e14311405d80260044004807500fe01f452c8a47100601740098011001204ec00d881f008e129c0a5840f145e20b41f5817d1b9a0b9e40a881b04ee27043e48d8e8297004c0048011106e00ac413804904c101be0098009002204ec00d8879110600e420a881502f9017600980090022207c0a580130012004403a807f00fa2964523880300ba01bc41a405d8086004c0048045002201745b78a6280df004c0088009094e0fac09d801b05ea01bc418851b097e1f6c4fa817d057d052e517882c827713b40ad80090026004440f813b100612740a5413b802600440048a37043604ec41641ed8ba607b20e0c5d303810076300801c85cb18cc00e42cf87f20072162cb2500390b0e53a801c836706cc00e42bf97b6007215ec5d312f10aee2fe801c853f2cdc00e429d868a0072149ca8b00390a2e5ae801c84d7348400e426198260072118c5d3046108fe14e801c846b253400e421b947a007210bcb6300390856527801c842719ac00e42058cde007202dc5d300b507fe301801c8357174c10a419f8ba6085a0cec669003906462e985ac8317174c2b641818b4200720afc5f5003904ce2fd801c820728c400e40c98206004c00480110036056c4328133107a060443f84a7008e0324313864b0c8e193c44c889110d214641f581cf192e12fa099c15b10ca0324233846b0086139c218887f008e13440af8056824f0e7c36b8718819303240ad88650316011e2f58049008e17c42f98895194e2242064c07500fe01f40938a590192227401584d110e9049e064889d005621d40938895065a2f6a093c0c90ba604cc093887e826711143068348824f22740158875024e219410685d30022004c0048043008a29f400d840f19361fb46e687f51122177c2ca823081931144221807d009221e4441803900260024008815b10ca304c00e820d02be047c43f84d1065a20f45178891032221b40378a33106204cc44c852501f6245425381eb02fa0c9421780c905ce20520c8c32d0086004c0048045002201742ea415f82be062e43f8181892a13bc0a5415f82be01240ad8c13003a2194081844300260044004883700fe01f4193886d082e0b5c2078da1191e196c38b84490e39057e024815b182600744328103145e2244357860d10fe165c0098011001220dc106844300fe01f403a8043008a27cc41e83eb02be105c0f58da1017e169408782df03561e2456d415f99ce21b20adc0470086004c00489fb0c1e0cbc51781fe824f183c023804306562952081c4ed146e224451e801d092e052c43f813b10ca040c2a9832f024d052e0248043152d04ee0be881d195a16e4505886c824f13b451e801d146e2244009800900221d3c58d8b55107a21fc4328277081e3732081c4ed092e010c0098009002228dc51e858b11220074284853708d220f430884a710fe0fac25f87db13ea05f4565886481f70ba41a588aa81b70b5c0658b56815b196c38e406f8336010c009804510da0b6c18f810e80bb02fc065810f033620c2014c37b066d007605688f10052264c02e8939112a13b4037836706ca267c45b801d0a4a049c4c5401d8302266400e890b00ba24e405688f1112a) (ReplayFast.packedGroup 6 0x24e016895f0126070a0adca0b18360b82016c4ef005a17bc0c7402d89de28dc4bb859703a6056c60d89cc801f003c4b7802d11960974007896f12be07ac0ee89768117022c49741eb88fe11ec23c85970bda0fac67a41dd801e25bc01685c71195070e2cb85ed02b500b623e847f08f611e41ec87f10fda16e43e387f5005a257c2f8842b0bc2056c10e869705ed00b623e83d90fda1fd401640c7841a1782016c47f09de2c441708976801f25fc0078983005a031c272895e818f11f423f847b0be215742dc84c9141625da016cb331195003e4bf800f0df600b42738b411196031c0c7ca3712ed031e16b847f08f61744279862707260acc07a400f88fa11fc2708539001e00ac49780c712321b141c9870d10ba1e8c5cd818e801f138423e847b1306003c6648a390bd625dc4c08597094a056c65984d8831f2d04465416b89ce1ab20adc47b08fe176a08dca3711dd04560958d9a80370d3408d40078036001c051c4e70435006e00384e7146e0ac446889910146259400d80b5120d028e272800680af0d34004818f02b604ec1cd83c8800f001c4c881dd130e006c483816b00ae0ac446889731116060404aca0b0f261cfc3c689ed03a6165c03d85ef012a275203dc59703a617c4665400783ba22cc08a89870146247c0a78de302d6015c36b80070dba181418986a500f607cc40940a38036241c0b58935000e0ac446881151296222c19886bf05b2028c26a8221041a33143cd899113661e9c3248605146e28144e88209066e13bc06681c3083e259439685f101f2096a0b5c8b3022a09641638c6b02d5028e08a8259026607ac1638c6b065a047c05141eb8562060402b41dd83ba261c00383d7019614944e240a98daa02a208ac11503bb006c483406f9b8a01bc0fe41d186c22cba0e2c2b70792068c03a416f86960552037c15b00dd0456476816f000e045446882cb0f26276c0e281d10c0a04cc6fb8990838b045446882cb0f261cfc1bd893500ae135415386d701e607142f289910be228dc277896483a3001c08a88d105961e341bd82d7075e0cb451586b5130e375425381d111662b440a283cf123e0a8435f839303ba28544cb899103cb16542cb82ce83a3032c2928b56822b183c19786b509ce261c12e896503a204542e3899083a3183c19786b509ce261c253825d12ca0b5c00389731116171c4c8863103ae283c1f587950f26281c4ed84bf04ce170c29181d083bb24d419686af020617ac2f2416f83ca0b5c0b7802b132e0ac44688b03030105be47682d703ca07743c989db000e24d40f589910c62075c0fa816f1af609744b2416f82de24d20fac00711da07940f589910c620b5c0ee879313b623446fb8133065a1da4089861f12c907ae04588d105ae2c0c0af8a1683cb0b5c476879b136607765078a111322171c46840f3833a1c6200dc327045e006c183830f01c603ca00dc22f052e261c0ee88d1064e297c00381bf03d603cc00d861b061229b45f388b3017e264447685250c6207d44b281e5003907d61f585f30b8a203c4058a071092347426241eb845e0a5c4c381dd11a20c9c003888b129625cc0fa89910d6213bc4b281eb047d08be117823f864e0afa117c22f047e079614b8987064e291c4b2800d000e222c4a58973097207ac4c8860503ca290a0f5c20d081e17c42cb817d1b9a0c940f583eb102a18bc6f689c1101209cc154423f864e001c11f827d00362b9416a82e901ea1afc52382bf145e279c4f98965132223444c38243894e0ef40be423f883626441938007148e0afc4b2840f047e18c447681e706be0d4c468893501ea1354289423f864e0afc5238965037e0f8419382bf041a08ba0dac14501e9041619089ad073e041436b81b4843f0c8435b86bf01ea0d2c4d6839f020a06d61e48719036a098c31041c18a4a36e2079c2eb05da006a003c0f3000e106c48340f381e624d4015899501ae265c0038907132227ec6ca88d111da073c19389f3148e1abc15f898712ca103c253842f1b9a33dc28485530a4e2a32079c007120e0c8415f8995000e241c19080f313220d8c0ee88d1047e142410f86b109a213bc4c381c112ca129c47681cf085d08fe0038907132a0d8c1a4421f800e241c4ca8363043e308436786cd199e2a4a10fc007120e26541b185470a6a16a454942138326016a0e0cd5706c619341638a330de60acc367854b08e22ee45d68a030382084a079c995000e241c1b1831f14ba29b400d80f308a902ce0f780b2842b067438b40f3800e241c07183c4815301d427a8042814b1c6438b8687014a05e403e8291075102561f9805280f70bbc16040078152261c4ca80f3075e001c2eb899700f623b404a88b301960854468821f1322194c6508a8d0a0203d2110c4d51735087e0658007132e074c10f878d0f2a1e4c4f68a070e7e276c11081c912ca0fac2f985c50b82189c34a8243151908860e9888b12e6165c2f782730b820fac0294215865e09742e386af051625944c885eb0b2e103c53184071a161f6a04ac8ed06e2025455a82210de501ee054898701e6265403d8991042a0ac4468421595c2001c4cb87930e7e08640e28180839313bc162418184363754130407b8302171c46881cd054e0b2c1068793146e1cfc277807a8303060410a810302be3754277832f0586173411f40f38152)))) (q (q (ReplayFast.packedGroup 6 0x8945ac8be8810b0d8417d4083823a04841cd4057863e066c06f808505f60f2c1d18075057202640fd81348013002448e810b12660b7c1be823f13f6233c581879f0fea0c9c59184ef145e258c0be898880130bd400480e71265002600480d880631814417400980121b5c1a98105126600c410a40098012020c02b86d706a60ba41a3824b016620f41938a5e81770174344405781b224ca004c08305d20d4c07d80bb00ae0d0c36d80e9051605b400440e981060d4c05d8057067e091c07481970352010a074c35300130c8400440bb931a02ec27c8bcc80af020c07d898f02f204ec1bd855306a61ae419080090416015c0bd871f1a9e22c2041c50302e6020c14580d9126604ec190820a81b300ac4c740bb86a6263436880ba81630e141c0408386a61b5c28182e9010605cc058807d0e2a0cec1a6805d0d12026c13d40bb931a1bcc6e786430ee102c61a986d705d21c6c1a08343049e036405880e9161e20f2058c71b031202c405d830d0d52064407940d981b20c74058818882170cb415f80e70026263c089837b0216233c16b8393123a051400d88b111d6073409b83c9079e0d440d3898d0e3e08c209bc1130026263c1c9891d003623ac08f89630216233c2f880e705421792085c11306f6047c166860f0f5a0ca41e786b5062e010c0858acf1b8e0a4434540e78026263c4828321057e039c2f5860f0c1a181446789631312165c09b891d0d8a05bc1af836311d6263463c859b100e27d420785db0e02044a0b7c905064205bc13983c882df04dc48e80e70c0a262430788cf0bd6241419082bf0026263c15082c711d6073c1924137920a0c841a58137042605ba073c7971209004e50b832d0c0a262430788cf03ee23ac0e7860d12c604cc00982fd02260dec1e7867d15862634106863107c1004e00980e683ef18144c4860f119e04cc07382c7044207dc009c0810026354c12ec6d502a1088616381c483ef0d7c48282fd079e07761bd8cc480d701ac23a8409006a003458540e783ba1b54369877103e607dc50b836711d60b1c073868903521c3c38880070d560f3a0fbc1dd136e233c36a86d30ee21b5c48e869d0c4e0d3432388eb13120d9c35786ad064207dc16f8905067a0b3a0eecd5304ba08840fa834d11d60d9c0ee42219aa6097438d871700ea19e40d4822084bb097438d827386f6044a12ec1fd00b6010c0d4822f0d121c5419683ce83bb354c12c862703ba09740fe805b008606a4117868b0cb6067433387150ee20f3c323832b131227e4467425d8e36316438b80750ee219e40d4846f04e507760ee8aeb0b4d077636581dd01d6192c31d88eb0ee20d9c12e81f5137e1aba1b3c367131a1b2c0ee86770c9618ec38b81f50ee10d9e30289890c1a258c30788cf026637dc40389f502f9077636586f3151a077412e87710cce316438c81ff07861a22110c18f000d039e03a80e7008607f41b382211a8a0d321b3c07501ce010c0fe8dbf03e635143b8422180ea039c02181fd058e08841e7868d0d56001a073c2c70cda004c0fa834d0d1207cc0738770869b193c31e877084430b1c0cb80430cda004c0fa8221171a1a243278770862f063c35a42318a421902105c34d00120f240d4804683ef00b420941b38416321a0afc72f069d040e0e481b28117171c06b802b00e232a406b802b00e2022c1b38420812b063c358408b83ee1b34367808b062e1914365869d0462040c0af85c908d2118c37c83c70d19003e007809480a7003c0294159801e05620a6c00f02990e76007844e84e3003c138438f801e0e3a0abc00f02ad0e6e00789bc855f003c15742ab801e0aaa0d7c00f035d0e660078d0e872b003c6014067801e019a1c6c00f1a050e2e0078c4c8713003c1cc4281801e0a021c1c00f185d0e060078a3e8483003c120437f801e1eea1bcc00f0e710d6e007875286af003c3a24073801e01ca1aac00f0f9d0d3e007873483b7003c0ed4349801e22321a2c00f1561033e00780ce864b0b7c1c9820d17a907de36786cd0b5e2fec0fb83250d9e1b3434e85cf0b961be430484691c090c9634e86ed14750c5e06b802b00e107de36686cf0b5e2fec1fe869d1955022e00c81f6801f003c35785eb064a25dc18b808b12bd0c5e0078a4681170c5c045896e864b28bc007c00f064e240218bc00f052e2402189c1eb04c50bae0f981eb04cd0b160c78b2284130824346408b88fa11ec23c808a8587003c68c406f873e01ba160c56f0a950aa62b78548852315bc251428b8ade15aa13ec56f0a99001e2c8800684e7163c00342678b16001a131c593000d06960d28006835306a40034195832a001a0cbc197000d09762968006834f069c003422f8942001a110c589000d082624e800683ff161c00341fd8aca001a0fac563000d07ce24b800683d714dc00341dd8a76001a0e1c539000d063e276800681271384003402d89d2001a007c02d001e0afa016c32d125e00ac4c1802d001e0602045c4a71a2500b600781ff0b79003e007802d11960cbc04989770c16063c0454093805a232c197800f0c1e024c497818f831e1ad2049c60f065e291c515895f03d625ba016c02d12be17c423f847b012608342f0881d0b72282c30289768127024c50b892e8127003c0498977146e063e23e847b08f2139c276896f000e146425387250fd5) (q (ReplayFast.packedGroup 6 0x1b5c38c865b05c2083448681a511f621ac0c180b1040a054e40a89d7103a1ee4392852107ea345c65186eb18ae14541c2822081631c6432d82e110361fbc40a89d7103a1ee438d8553121a23ec43584fd17e6114413b890503d61c941fa8d171946315c28a80b081af243c5cb88bf0d5a050c484821b0bda2b0c06b865b0cee199c17086f3151a207427e87a317e616342a080f5120a09b41f5840281c32424070890d0d5a050c1bd85eb0d620cb447c832f117e086c10685a505be03d401b80a3054e073c04c411180560442070c0e10223336447c40e186f624240a1802b121e086c5cb86ad117e083407081a50146054c0bd822f022105ee13380e903fa1c540fa8bf30c9e02ea0a9c17b02a5069615383e882f719ec0f981ff0e2e316436a8bf282a703a40a981fd09f21c5402e8bad17e5054e1bd8007034a044603e88f705be1692074c63d01d10386015890f06f61c940ea86270c62028c070850915ce03d403e82c902220fd41dc88a3030605ec0a7806913620b6c0a440e183aa18c405187250056243c1bd80e115ce03d41d2807d02a6228c1fa81118f621ecc4f689d70221054e0a78359031a01a416d815281c317b428c8521120a228c07084d307ca05f42078c83103615c469941d58e4a165c2f6802b121e0dec47d886b1a1224140ea85090a42228c07084d307ca103c641857110dd075639285ed06f62b9c37580f51086213c424807d13da27d43dc880b01122c0c1708ca3076e35ec2ab82e3050e0d5c0ea872a82872adc47f409381261ac2028c49302860142128c17f030e0d5a123c4ab09520e6a0b1c28f02c5085e2cb847717be0a642ed41798cce05e462c419d84d60674343805b014908160c482628377232419e896681171b44045892083471c5c38c83a302a105e638c817902a1030606081da82d7068c16880a682371aec35e8354804b008401282288147028c13888f5040a1b74284825105a62a32051c217064e236c15888bd048e237c102816b11d609c418088f502361b7425380db114209cc0dd8a8d05a6028a0ddc0db087e237445088670a8e14d45ec81bb001e03ec2c688ef037e1e6c3ee83b284e72ad46e886f30a6a2f6430e8ac30e2e05e40db421784e21ac4277816b11d60ac445e82bf145e094410b4247856222f41968247057d09c608d820502d60ac401588df15d623ac138832d117a0afc523821684e30cb4284851b11420da40cd8ac684a308140b588eb060223d408d82b1117a142428d86f5151a228405186808497373413b85530e2e196c67a85db0ae221c208dc18f0235087610e8bc0840b046c27788e511e605ac475818f0a32375415888bd11c2219c102820d081e17c410b8605046a0fb41f3808d0f1a1ec43ed824b145e0cb4193807111b604142f4824f9b462732125c725142e237a046c20113ea02345b585df01ee0d1211ac5f1081e083425384bf0fb61f8410089f5011a1f1c5b585df01ee109c214859f0b3a122c026839a842f129c47288ef1a2221c40be42058562098447a802b11be072619682be8237086c0b588eb05621ab451b811b164617ac3068d110b2e236c4b089d482d7139c0b5821b0c1a181447281c909a2237a0e4c8ef0b2e05ac2f584e7056222f401588f51646236c4b085d502b633144ea80bf0cb60dec1f288850e31070e29886cf12e1028e10281c30f26276c4778627039223942f98d291a22028c475420591de189c3eb88110b72070e50588ee83771bbc366844d053e081411a871702f209440dd8015042e06dc0e184b6848f291c472840f0be228bc35889f311de063c47583eb1802337425382e680af0d8402b42319a46032c54f42218c5e0e02105c72518ce06b2104c715034107de1468662838f165c2f68c06836f13e40a841a98a4a06da0cbc7411171065622d8457084d06260d28195008505ce12c837281a71b5c1ac80d3193201f41d283a70332102a048c9b50f6a1e344f6887710c203e41db83b905060244157416f895e03dc26d416d86a2121c1598b9909ed055e0d383ce8277024c4d180d7038610642d7813b0cfe1ab209dc09303861d1c1318267096215a209bca5f08a62f9c4134135837e074c0e7890f11ea0d7c4d64121826a0484487813701ae1bc4379854506d20dc44c788f5099e28dc356821b133a17ac2cb83eb03ae275209ac63b0269048606b8c2106de36bc0904137914a25b209ac135026e236209ac121026a249c06b8c21121e32944ce86f50de20da431384cf086e086a09bc12101ae04dc557893c826f0ebc1978484826b04fc090c5351a6d04760e38270820b328c68b834f054a0e141db40fb8b1a25044e840138026263406b80fa8027263c009891d0dae03ee0048905131e008e0ad8c231989004e4c786bf0012241416c859703a6221c4a38013126610dc4e886270c5e18a4661878d0f2626d43d289f513b61ed4424802305420ab415280fb0e4a2a0462e850d070103ee2f785970012241444380fb12c635fc5f48207071503ee30682088047002448285ef0b2e074c4e8879313b6170439f86bf198610dc314862f110e08942ba820700460e2a074c66718b207f405d40e78a6a308206cc1571b55002620d800881670854135815080df0d2c037400993120024475810b126627ec46781cf054e0c9c35782bf148e17ac4b1820d0133) (ReplayFast.packedGroup 6 0x3540718327052e0b1410e81a51ba22ad405082c083bf0a5c00482c50a32007405f832701c6035441881e1094e06cc6ac8a7e83670ba41298306803b007412282b706420c3c0f78c6906120bb441680a104aa207c35082d51b9203d414b82c5036608a4379819b04de0f420d9c83d064220e435f82bf148e090c401401d803a0c9c0d981e7043a077a0f3c2b714be0b4c41641df80e200740d9899b052e262416d81de83670c9c0d982590615077e00e81df0366079c46941df864e007418586a513ce0a8c469401d852e0024038801d03be094c10e820b13f6235a105cb2901ea01c400e82c5064e279c28c88c907d6129c10541df864e297c0ef401d858a08fc15b82e10a321c941938a5f05a637241e987af01ea1afc5738383003a200a170c23f056e0c9c52f82d3061220e4350829e847f094c10e80f505b60c9c11f858d0f3e1fd4523817d12d50b6e12980f5058a14643928ae7047d05c6253859707d605ec0b842058be20812056c76d044220542a980ad0bb5096635282a2814711ac23784ca80af096402b406b80d6028a05dc0bb0145034e06980a281d303a40514137826e028a018c031014501be12c806e8037006c05142d388a6028a132c2650145045608a80a285932f9c051409d84b20272163c303014507ee12c81fa857309642c042b78646028a01bc03701450abe5f080a2855732840514237846e028a151c8130145016602c80a2853f29ac051429d930a028a0a7c14f0145095612a80a285331004051429198ee028a147c259173d0a2e5c780a280bb0174051428796d2028a024c049014501a603480a284930924051424d849a028a137c26f01450a0e12c865880db01b4051427f86e2028a13dca03014509e613c80a283f309640fc427384b20dd2138c25906ed09b631e80a284d7193c051425d8c9a028a129c353014507860f080a283df07bc05141e783ce028a125c3650145091e1ac80a2848b0d7c05141658c5a09142ef859f068a020c2aa816516d5091640a881b071e1fbc5b54217881e129c28c83eb0bda12fc3ed87e10fbe08044fa87c713b6212413b808f084e1f8c1298457042d046635f8525098e1f943ef85b9109204645b641698d9e36c208cc1190b6629820b3c1830f1904663ef88490fb6072c0ec86bf05b2298450a86290c5e091a08bc16902cd02be08b80af0231009610682e103a620742dc87a30ef60094539413980122412029c93702722482012c02500a508ae17e83ce80e701cc31b422995e2373c16042218fe6136210ec36d014508162078c8319c2323a0f8c5970fc6078e0bd880683ab1c940d641b383e2028a0d2c9e9014505b63928521030a05b20cfcbcb0775054e2f081530bb5064e32480a282db10342bf86910ff6080422340cf8112033a0acc541151905363ed84c08273266c48482e902d903664ce802b126d019e26786ac803f1c7c28c8640800b0e4c1d8400383c6028a000c7251a2e07341538005003e00043c2800313a1001639282a2800300ec1538725077e05fc68b83b70bb2073400f8357069e1e143be8001000a238c17b8003936a2124001401f839a274a001c725076e0efc0bf803b06ae1df400082ab0bb2346c001800502b21af406c838c800b0d5c3be80050872019c12240038e4a274435f82d902720532000c03b0e4a000c0008021003e0bfc3c989b50f0a21241228d1b0299063616c8c808287258c28c896a80f31a2c6e382910cca01e404f8aa9033d021e04380a1055102c6075890f005623e405881c881c315445e040b18326183c45f80eb121e0634484814301c202c4273825f1209064e0c689090b2e050c2f680eb121e00ac47c80e1145624142ac840f07d6129c64d8a670fda373424487f5117e176c1668b82831b03ac487802b15d623e2081c5c70205050e47f84ef0285060e4f689f50bc2177c32d8c3d135105ee207820113ea31f413b410d8e3a097438c40eb81d628dc05840eb81d60434517817b11fe0afc48484e7031e241428c83eb094e103c21784bf13ce1f6c3f088bf13ea1f1c10e8bde82f7291c086c8fb10d61aac19688f9065e03ac27784e71baa0434083818f117e1c9447f8905053a146425385f1041a103c11a8ae707ca0fac1f383ed01ea242404686d70ee61ec43fd817b084a16143f581850aa6228c6d0871b17ae0e9c03e80a3030601740348649175105ee10685f115ee08ac0df82a702ef127c05141538b3a06ca094c2c7014503ae07582b1117d03ae48686cb01d623e409489091886181451b84c912060674052818f09de241432d88ff0be2103c10685e1103a206c3dc87a30fde163413b80f50aa609b41ae8da1054e228c0c283b4825308642d780b101c213bc2738dd511fe24141308111894e0fac2f98597081e092a075c90d0d96047c2688d5301d60cb447f890505fa028c51782bf056e129c48480e106d2073c451851b085d03860c780b081af01dc0c98177044d02c607089090286086c088890f0d5a2e5c35888bf065a23e406b80b111ee0b7c1be85a48163083448681a50146165c2f688fb10d61b5c38c871b0cb619dc33d866d0cce19f42a982e1103a205440d877b10121fbc40080b1177a05ec39281d502a6228c0c6812883ab142427e8bf308e209fc0df82290b8210942bd417b8aa606240fa826317e609dc0f589048163))) (q (q (ReplayFast.packedGroup 6 0x1a9c34f84b1096601440fe871500ae309c309806b01d209b41178bb70492010a035c40f05ae165c37d81d715c227543c683ef13da27d40c183150bb6083c10880f71055015e0f981eb01ca098c0a5818900fe0a6c34481f904d50146258869f0d4e31641758458809f063c10d402f812a0b14075802f0091013616b89ed040209dc2a981170e363684067807c80930cbc0c78a3711a50116302860f11a500be2cb85ed005e071c403881102f616e436b8b76805f076401780450d960cbc46b40458bda0fac2cb840f02e205ec0f8845f0f82023c0288426805f0fac01883f7005d00c61978862805f17b41f58597094e103c37d802f0d6e1b5c07a82d90d361db411087c713b61fd43cd8391011e1f8c5f485db0c5208442b0402f8396075c0ec85ed02e207c4288862903b60cbc462402d881e074c5f4809907c2194440e881b055a0a943178629009a16e43f782f70d32238c2af84d8803308340b389cc802f074c01e400d801a006435086b70d961b5c4db80f5002e00241908ca916120afc4b388c912d6165c6fb89db02ba00b404982df0216129c34d402d92d6050c29081d1115900760168ab6802f03ac08f80190dae03d4365800d12d60b644db832d057e00bc51781bb002e259c318812880330cb400c8073023e00640068209002d006600681270e3203d41bd83a300ea016c022801905be08bc34586890c0a183c0998627003a23240188321160603ac6f0879a806300344648049058a03aa00cc71900ea0e8c02d8045001a0064464832b0c1e01e415f40198e3201d41d1805b043200c400c40458c1a08ca018c127008a03ac38c83a300b60dec07a8b9b0f3626cc01886050d0e2c140c940318e320dec1d1805b008a03ac5cd879b136600c2024cb9b0f3626cc517803194160072017c37b001a047c19682bf00622324517802e808b1c641d1805b06f61c5c00689fb064232a415f8a47003a06dc578896b0092044a006c00d0daa354c05482d10089003600680eb153a063c03586cb009e1b4c35b800d01d6002403780f506421abc2f582bf195227ec20c84d100ae042c0248519129e223c00e88d315c622d4168867d08a2103c25380750e3a0b7c11a8553015a0fb46698cf70b3e167406187e90736020c3aa404f801a03ac19086af0bd60afc654800913f6266c46b81cf009d02060e7803c80d7003407583210d5e2a7403586770346063a035c06b0e320e8c03a805b0d12068c117406b801a03ac19086af0cfa011600680eb06420214654801d0d5e17ac15f89fb0832134416281c502160444022400d865a003451782bf003a0b3446985f100d501ce33e86ae80d728bc00e82cd11a604a415085e5057d013e268810b007b071c40787c9100e08041f5840f1b22129c13b818f084e15c4217400d8832104c006821905ca17cc0e983af0df60b5c106836b007a05f42d280990ca203e440e8285009e16e41c485dd00e500364db841908260b9415e8597081e0b5c268800d02160b4409484a700ea075c05681c70d6e078a006c41908260b9415e84d1065a005c08581c50d62063c00688d70d960da40b8851b113d012e065811880930af4004821f0a3205746dc88c8808b0d8c00488d71192227c10f81c0803b223c4a7811f09a20cb415f89670216071400b837b073e03d401888d3041a17c401782df01d60d8c00482c506c2266c45a85190d7e08d420784a707ce0fb404687db108600740b286e880630cb415f860f008900be084802e802f0cb400b8157010219b4086402f84320b5c16582f702521344196810b038a0f5c125887a802f0cb4115400d85ae0dec1cf807501ea022400c86bf001a33145cd820d0f3626cc3d382cb1396273419a8337015606fc08f8017129e223c4b380ed1b46103c2f8855b191e0a241a7401780ea28bc1e08030801b047c0068aeb11a5003646488c500ea00641d0837b0b5e005c08986270c62003410b401985ca0aec209401789a20cb415f82fd02160f3c28c837b073e03d435f86e91092129c0bc400d8e4a01c4094800d065a0bf41e780750136005a006c129001a0bf4145400d802a04a413d824b05ea134419682fd079e0e8c03a800d013e005e34680170d11005622680e2801b005407e810f01e22e0400680b8802f134408585190c1a0cb409985eb05ea1b74333866d0cfa19dc33d82fd038a0f3c1cf83a300ea1c5438880f503421afc05b801702d6062c02580550d4e04dc2048049002a09f409882f308ea141c00c401785fa025c0878147005e09f4138806b002d062e099832d09a2042c306851905fa0f3c1cf807503421afc1bd81ab0bd60b5c17a86dd02d6012c02a8409026e012413e847508b20054098814b0a0e1a8c25281790f520cd411c81bd037e10bc11888b482f30b5c3ce876f1736165c4694015802a34f405cc25704f1005e07884b5002d02de05b80fd002a02e40c586a8826f31ec6dc88d281c71b4c0bc40d58b560934312401d8956030c2604009803a0024190863505220026038801d01be00ac14b8009003a02fc162832701c6035459184ef026e1abc09989e7145e069439281df03521ff45148553036625b40d086b7159906ce14b8009058a06cc1e98217105906ce14b8009058a007405f81e1036603d435f8acc834b0a5c004883911ae266c11f82c8826f0c9c10e8137003a) (ReplayFast.packedGroup 6 0x1ed402485090f2a1d9c3c689f50662223c0c280cb027a0ed40a0804f02c20dec0318695024a0a4c3b085f102c60d6a024c13f190222d2017c6d709721c945b8802f116a034c123814f105a037403680491a5e0a1c1824045803200743498691008a327c027c021003200744cd8b570a12146c09f88b480530d746d7802880931b5c36e802f048e053c043806d1a5e0c1402e819900aa0524053812b09360aa2017c725005e2fb42f8837b01e5011600c80cb116a0314349800d00e2008436b88a512ce007400a8029133601242218045009e00bc14185eb0be20672027c12b01a6091c0a780590141012600a868f0d26253c44780b315c617c4228817b02361e3426640458dae13f427c837b040a0852014c48d027e14d45714021803200744528967111e003403880f505b20054022899b0562234c0c688b5091a2b8c01081690a6a1b1c13f8a8d14220a9c31387950f2626d450387850f6a1cec11e823b06662fb41da817f030e15e4128843d0501008607a801d0042006400680710562234c0c688b5008a266c2538dd505b222944b3894f0052135c50285090a2e142c3c687950f262a341578a150f92281c3c2862716f20a9c2ca84c3059e0fb420785f1167a0902014c00d00e20ac446980451336006401084a7003a00546ea80f505b222944b3894f111e032c06680c5116a123457184f102d209fc5bc8a1119861e343ca85950402281c01482cf04ee15cc240834480531b2c16c8bed06f60a4c20784a705b20d142cf848b07ce145c39787eb097e1d7c2a9855b0fb6048c38d87a50051011600c800d00e203d400e894f111e0092010c02101e9009628c81d510921f7c2f4884f0b721ee442187a50d7e1c9416c837d139a07a41db83b9019a06ba010c00d00e2006400e8b970d5a086c46980fb0b1a0a3c3cd89b313ae0f5c0ea88b5133609fc2114019914a007400680710032139c14b8a370d5a086c07585eb004201144b3888f05ae009407a837d0b1a1e7c3fa87c70f361e9c10686fb081e096c0218b3d0bc2177c07c8048804b0064273821b0d5a00840228a37041a0a5c07582d7114a259c2f586d7004a2c0c021c79f0fea103c0768ce10bc1009600c84e704361ab40108045146e083414b80eb05ae253c44788a512ce17ac00e800d00e20dec6d08385070e1c642a9865b081e096c2ae818301ee16e43e08b3d049e0d3a010c019052e03ac273821b166622940068071004221f401288c880430064273821b0b2e0a5c07586ad0bd628dc59988a5003a0034038840f002a00845f4881d102a206c2dc880913ae1fbc6bf8b6b00a22314431804f05ae096c57080f7008627344e588d7039614bc0ed80d10e4a0d22028c4e7043600845f4881d052e0ad40754021803a0054273821b00420834027c29701d6139c10d8a371666013c5bc862b0a862b82027c29701d62ccc16b84e70436165c35685eb146e229400e800d00e2010c46b87250c52315c35d8843109e28542dc84a5157d008659984e70436013c107803f003a00542078597052e03ac35685eb0df628dc452800d00e200840e98b7903b20b5c108804311ae1c94208805705f201442588c2708a20dfc1cd88231bda198c6b24057807e1e343c980910402276c188839d09b901460ec8b7903a602fc4ac8d5f018221ea021c25d0386056461340219666139c10d804f041e103c00e8597052e03ac35685eb0df6008402182dd095e03dc26e8cff0fe1013e10688c4808700fc20785970e5e010c4128d7b100e27d4027402187de35fc60b8811004216e44f04043807e103c2cb872f008620945b587ed0fea013e0fb85da80870e6c1cc8c150329006615888cf008604e400c80f505b2003403888cf110e22944b1801d0df6040c2f8837d0b1a08342078c5b191e320c3cd879f01f2196c2a987a70f8e1fd438b8b3d0bbe012635b859d066a0a242b04019801a01c409c88cf114a258c00e86d70092040c2f882d7041a103c62d818301ee1dcc00c8037054e0fea00cc139041a060c3d88947110e263439280191b460412024c8cf00871bec4c48013030100ce6ea821a805f073415382f70f2626d439f87b5000208b200ec01d005d00c62f88ce2805f00bc16280eb001a01c40c7821b006600c40e980430dae03ec07a40438e32196c0ad4031806636dc017818f043600c42f88a37041a010c38c871b0cb619b42a981f5081e17840c48ae3103607cc3f7826304ee07ac4c44043858a03ac0c78a3705ae00cc6db802f043600c42f8800d00e21b5c36a80f515c60df407d81f3081e0734647826b0cb61c740fe80ba806700c40c7821b146e00bc16280eb06f6010c36986d50e261c446628ae303e600cc133807f1759010e017818f043600c416280eb06f60b5c102403386f6001c2a98c828063063c10d8a37005e0b14075800d00e221f44b3802583a617bc07d802501ea196c36b81dd0e3100be04a89cf009e025401882c501d600bc197818f00920af44678a370d5a00cc6db80430e321c6c028866d03ea06241898c2680871b5461381f303d6322408082628067010c01986d30daa1c4c1758c2680670dec019805100ae1c5c003866d0311015e0fa8715184e07ac051826300fe1a22028c67b03e61c5c0fa8c2680672314309866718b201ac074826d03fe03540198a19103d010e1bd88c50d46)) (q (ReplayFast.packedGroup 6 0xe00680f5001e002c19680070002000c0588009057e0af4002896b11ae268c04083930225001635f8631000a0042001c00d01ea003c005800700020054009824b002e226c4ad896d1176000c00cc3eb0095005e1c9871f022606b442788490b721f7c50588c90e82227a00ac96b11ae02d40e4401385be18c435f8397002300044b688d900060fac2f9851918e10036007800b065a001c00081450036004c085800d06960054058899d11b2268c09a801111750036006815505a2011a00ac34b01620b5c5bc8015003e266a00ac01511ae227c008c6310021005616b8a0b0f2a281c1cb819712d5004e268800a801f002c268800b065a0afc00380010216003c4ce8967111e253c46985f1041a1564207845d04ee1fb43e387f5167a177c2f0859f0b3a197c0098015063603e407b835706f21cac1ca83ed04690056058836300121b741d780f50116014c01c809d0565004e000899d0ab2335407781b51169003e005810b065a0afc0038001057a003c05882d7002600544b684a7002e03d40a28c811159005e1c986c5091d0056196801680270af419688d911921564207803d19aa2de444f824b0405003e19682bf057a042c0008363001e23644648559080e09d401e400f86c60024085832d057e165c0008025041a073c007896d127e1564253801315e21bcc6e785090c4e18ec0dc85bf13f229dc2788807101e19741f983f10402281c0b784c1073602fc0d886fd01e9004e35086b70da212b44ae80f5115a02fc16f851b142a0532007c009065a020415f400b800e000403880d9005625b446c85f30016048445d800f131e0fac28d8013000200ac09088bb03a6036c34a89d4801f00ac000896d09ce0a5c10d80b50161002e0008071005625b4007898f09ce0a5c10d800b0161003e03880010056268c39285f307d6003c009c0b100120c9c20182be801f268c4ad889b0585001e000818f000e01c406c802b11b20b14058821b00e20004015896d00161b7409d807b0025002e10685f312b6226c01689a2800f063c000832d034e1ad4099800f02ae0f44268800b045e2e9c0038263028a0d4427c89b90a9e07b45d6400b865a063c35a800f02ae069c00a822701fa002c03080ae802b01dc0ba8226801f069c02d868301ae001a006c3cb04260552001c4d1021500060068071003a229400c800101d627ec193841b057e1abc2f5800312ce234c207800f0d9600543b986cb00120a9c1068043044a16340df8318802b129c10089f509b2154c38b865b018d003e075840f094e0024153894f111e266c39285190822003c4218849040227d43e287df09b22cf44e184bf0ab637b401383e7068a054c2ef828d040e057a007c5190e4a03ac00482b90dce1b5c1ef868f030a05b40bd85530f62067a001c00101d60c9c35785eb003a0afc20d800913f6006425c88a5001a01c4001800f002a050c4b587251bee18c46754015802a1b2c0d08021030a22b424680e70371008601082e9004500860108269004720fc07a402183f606441d6400f8012073c193803c8007000407583270d5e17ac15f800913f60064452801d001a232401e81bf00061a8436586d7060e0c2c06f8272800705c40f885090a32189c54688d680030064452801d0002008400186cb0562003c2cb82bd004623241f589d503ae0a7c13f889f0a0a1d02011c0030d9600040108023001d0096020803b007e038443e400f80660092001c2b1114a104c0128019003a000c07a86d70002008415e80290a3205c443e800f119100a64b5811111ad000e45284130006009615f832f04c1000e0068071003a006425380010042229420981e50006225c00782b111ad000e16c87250d7e14642db400180520034038801d114a006430284b90206171c00080f500060b5c1be8025173603ec3cd81bf13ae0a8c0ea869d040a25aa014c01d0032171c00080f5001a01c445286050972040c00186cb053a00a460f85090b1a03ec3cd87a1037e26cc4e087ef02ee0f5c6238b7307ca08d44564029831a227a001c01505ea00a401286cb000500a60e680fa804b2314431802511ad000e60f890302e612344e440018dae006425c81030c0a229400e800d00e20b5c014820d0002000c01780d3006221843cd89b307ae0814456403185e2002c0018a37145e041c07f801d001a01c41bd8da100621a8c05e812d025e0542018c1930dae181400c84b9114a1aa42e4829508c2118c132868c8007000c163402f801a181436b8071003a229400c84b9020600a40008193014a0aac00a802f0b2a1a94064829908b2196c16b86d7094e00d4018840f040a206c6d087ef0bcd00d636b84b90342050c38a80db022a22b2000c20d05ae284415381cd0f1a1e4c4da89ed04021cfc3da8b03044a088c6d085f10002154c4b58cf71902240c1ae8490805f18140c982a300ca1722014c5c7003212e40818605114a00740068071119200bc0c980290d4a0bbc17885c9054600d440f402f90c6231416b8c81113e00bc39888d6805f1b5c392851903d2017c066804d0f1a210c08e40298dae0aac46b87251b7a227c0698247029e0ce440f807700d208da010c0210562234a010c2d7008a008436b88a512ce006400e800d00e200bc4cd8037005222d201bc00d00e2007400c8021114a259c022802f133600dc1538a11136a) (ReplayFast.packedGroup 2 0x4001860500ce2bac001c2b1114a0004003800b065a003c00680f500060044002896b11ae268c1c9811304be0afa002c32d00020014058801302520f441e4819b06f6005c089889b12b625b400c88ba800b00140044003801a03d4007800b000e00040018011933a266c1c985f90225))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1711229 : (runProg 6 (evenMask 217) (s1711229,get4 s1711229 0) p1711229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h30 h43 h44 h58 h76 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1711229 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,Z916,Z1757,(R u124 Z2681 124)⟩,⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2898 120)⟩,⟨⟨(R u76 Z584 76),Z4023,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1325,(R u101 Z2313 101),Z3220⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,Z1556,Z2459,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,Z1825,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3961,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨⟨Z609,Z4059,Z609,Z609⟩,(R u124 Z1433 124),Z2345,Z3268⟩,⟨⟨Z799,Z4161,Z799,Z799⟩,Z1588,(R u121 Z2516 121),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u101 Z1890 101),Z2786⟩,⟨⟨Z446,Z3983,Z446,Z446⟩,Z1220,(R (R Z2140 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R Z678 u30 30),Z4080,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1495,Z2372,Z3337⟩,⟨Z865,Z1633,(R Z2565 u58 58),Z3652⟩⟩,⟨⟨⟨Z190,Z3898,Z190,Z190⟩,(R Z1102 u30 30),(R u37 Z1915 37),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z479 76),Z4003,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u57 (R u27 Z1250 27) 57),(R u124 Z2261 124),Z3172⟩,⟨⟨(R u7 Z719 7),Z4104,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1538,(R u43 Z2401 43),Z3446⟩,⟨Z895,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z922 27),Z1762,(R u124 Z2687 124)⟩,⟨⟨Z334,Z3922,Z334,Z334⟩,(R u7 Z1145 7),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z589 76),Z4028,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1337 u122 122),Z2329,(R Z3234 u59 59)⟩,⟨⟨(R Z779 u12 12),Z4134,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u27 Z1560 27),Z2470,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z994 u28 28),(R Z1842 u44 44),Z2758⟩,⟨⟨(R u1 Z389 1),Z3966,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1194,(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z631,Z4065,Z631,Z631⟩,(R u76 Z1437 76),Z2353,Z3318⟩,⟨Z804,(R Z1600 u91 91),(R u121 Z2529 121),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1053,(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z458,Z3987,Z458,Z458⟩,(R u120 Z1224 120),Z2154,(R u57 Z3124 57)⟩,⟨⟨Z699,Z4086,Z699,Z699⟩,Z1499,Z2376,Z3359⟩,⟨Z871,(R Z1654 u128 128),(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,Z1109,(R u101 Z1936 101),(R u120 Z2837 120)⟩,⟨⟨Z483,Z4007,Z483,Z483⟩,(R u121 Z1268 121),(R u124 Z2266 124),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z725 7),Z4109,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1542,(R Z2430 u107 107),Z3458⟩,⟨Z903,Z1724,(R Z2645 u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z935 27),Z1788,(R u124 Z2693 124)⟩,⟨⟨(R u7 Z342 7),Z3928,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z594 76),Z4050,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u27 Z1358 27),Z2335,Z3252⟩,⟨⟨Z788,Z4147,Z788,Z788⟩,(R u27 Z1565 27),(R Z2486 u128 128),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,Z1866,Z2771⟩,⟨⟨(R u65 Z418 65),Z3971,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z646 u69 69),Z4069,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1447,Z2361,Z3323⟩,⟨Z833,Z1614,Z2547,Z3614⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1070 u69 69),Z1905,Z2796⟩,⟨⟨(R Z462 u12 12),Z3992,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u120 Z1228 120),(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z703,Z4092,Z703,Z703⟩,Z1530,Z2381,Z3385⟩,⟨Z878,(R Z1658 u128 128),(R Z2593 u122 122),Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3908,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1117,(R u101 Z1940 101),Z2847⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,(R u121 Z1280 121),Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4115,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1546,Z2437,Z3488⟩,⟨Z908,Z1729,Z2657,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,Z1818,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z3936,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1171 71),Z2052,(R u57 Z2928 57)⟩,⟨⟨(R u76 Z598 76),Z4054,(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2341,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u76 Z795 76),Z4153,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1577,(R u57 Z2493 57),Z3572⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,Z1023,(R u37 Z1874 37),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z428 65),Z3978,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1213,Z2117,(R u57 Z3106 57)⟩,⟨⟨Z653,Z4074,Z653,Z653⟩,Z1475,Z2367,Z3328⟩,⟨(R u65 Z849 65),(R (R Z1629 u28 28) u30 30),Z2557,Z3619⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3884,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1076,(R u37 Z1910 37),Z2804⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R u57 Z1242 57),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z710 7),Z4100,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1534,(R u43 Z2388 43),Z3412⟩,⟨Z884,(R u37 (R u1 Z1677 1) 37),Z2607,Z3696⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3913,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),(R u120 Z2888 120)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4019,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2304 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4121,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1552,Z2451,Z3512⟩,⟨Z912,Z1753,Z2676,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,Z1758,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z331 71),Z3919,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z585 76),Z4024,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1328,(R u101 Z2317 101),Z3225⟩,⟨⟨Z773,Z4130,Z773,Z773⟩,Z1557,(R Z2460 u44 44),Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z991 u28 28),Z1830,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),Z3962,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1184,Z2059,(R u121 Z2942 121)⟩,⟨⟨(R Z621 u5 5),Z4060,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u76 Z1434 76),Z2346,Z3274⟩,⟨⟨(R u76 Z801 76),Z4167,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1589,(R u121 Z2519 121),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1891 101),Z2788⟩,⟨⟨Z447,Z3984,Z447,Z447⟩,(R u120 Z1221 120),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z682,Z4082,Z682,Z682⟩,Z1496,Z2373,Z3339⟩,⟨Z866,Z1634,(R Z2566 u58 58),Z3653⟩⟩,⟨⟨⟨Z261,Z3899,Z261,Z261⟩,Z1103,(R u101 Z1932 101),(R Z2830 u56 56)⟩,⟨⟨(R u76 Z480 76),Z4004,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u57 (R u27 Z1251 27) 57),(R u76 Z2262 76),(R Z3179 u58 58)⟩,⟨⟨(R u7 Z720 7),Z4105,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1539,Z2411,Z3449⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1763,(R u124 Z2688 124)⟩,⟨⟨(R u7 Z339 7),Z3925,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2022,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u76 Z590 76),Z4029,(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z1338 u122 122),Z2330,(R Z3236 u59 59)⟩,⟨⟨(R Z780 u12 12),Z4135,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1562,(R Z2482 u128 128),Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z995 u28 28),(R Z1843 u44 44),Z2760⟩,⟨⟨(R u1 Z392 1),Z3967,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R u57 Z2074 57),(R u124 Z3098 124)⟩,⟨⟨Z635,Z4066,Z635,Z635⟩,(R u124 Z1438 124),Z2356,Z3319⟩,⟨Z808,(R Z1604 u91 91),(R u121 Z2532 121),Z3596⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,Z1054,(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,Z1225,(R Z2164 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z700,Z4089,Z700,Z700⟩,Z1527,Z2377,Z3372⟩,⟨Z873,(R Z1655 u128 128),(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨Z289,Z3903,Z289,Z289⟩,Z1111,(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R u121 Z1270 121),(R u76 Z2267 76),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R u71 Z739 71),Z4112,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,Z2432,Z3469⟩,⟨Z904,Z1726,Z2647,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u91 91),(R Z1813 u107 107),Z2700⟩,⟨⟨(R u7 Z343 7),Z3929,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z595 76),Z4051,(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2336,Z3253⟩,⟨⟨(R u76 Z790 76),Z4148,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u27 Z1566 27),(R Z2487 u128 128),Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,Z1868,Z2772⟩,⟨⟨(R u65 Z422 65),Z3973,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1209,(R u121 Z2100 121),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z647 u69 69),Z4070,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1462,Z2362,Z3324⟩,⟨(R u65 Z840 65),Z1615,Z2548,Z3615⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3881,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1072 u69 69),(R u37 Z1906 37),Z2797⟩,⟨⟨(R u76 Z467 76),Z3993,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1229,(R Z2169 u122 122),(R u121 Z3142 121)⟩,⟨⟨Z704,Z4093,Z704,Z704⟩,Z1531,Z2382,Z3386⟩,⟨Z879,Z1659,Z2594,Z3668⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3909,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,(R u101 Z1941 101),Z2850⟩,⟨⟨Z493,Z4015,Z493,Z493⟩,(R Z1282 u91 91),(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4118,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1547,Z2438,Z3508⟩,⟨Z909,Z1732,Z2663,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,Z1819,Z2722⟩,⟨⟨(R u71 Z364 71),Z3937,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),(R u120 Z2053 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R (R u27 Z1367 27) u59 59),Z2342,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u76 Z796 76),Z4156,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1581,(R u57 Z2497 57),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u37 Z1885 37),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z431 65),Z3979,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1215 120),Z2126,(R u57 Z3110 57)⟩,⟨⟨Z665,Z4077,Z665,Z665⟩,Z1487,Z2369,Z3331⟩,⟨(R u65 Z854 65),(R Z1630 u30 30),Z2560,Z3620⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3885,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1077,(R u37 Z1911 37),Z2806⟩,⟨⟨Z476,Z3999,Z476,Z476⟩,(R u57 Z1244 57),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z713 7),Z4101,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1535,(R u43 Z2389 43),Z3417⟩,⟨Z887,(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59),Z3707⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3914,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1126,(R u37 (R u7 Z1971 7) 37),(R u120 Z2891 120)⟩,⟨⟨(R u76 Z520 76),Z4020,(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3211⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,Z1553,(R Z2456 u44 44),Z3515⟩,⟨Z913,Z1754,(R u124 (R u120 Z2678 120) 124),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3764,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z919 27),Z1760,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u71 Z332 71),Z3920,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u76 Z587 76),Z4025,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1331,(R u101 Z2320 101),(R Z3232 u59 59)⟩,⟨⟨Z774,Z4131,Z774,Z774⟩,(R u27 Z1558 27),(R Z2461 u44 44),Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z992 u28 28),Z1831,Z2748⟩,⟨⟨(R u71 Z370 71),Z3964,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,Z2064,(R u121 Z2943 121)⟩,⟨⟨(R Z625 u5 5),Z4063,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 Z1435 124),Z2348,Z3280⟩,⟨(R u76 Z802 76),Z1594,(R u121 Z2523 121),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,Z1222,(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z685,Z4084,Z685,Z685⟩,Z1497,Z2374,Z3341⟩,⟨Z868,Z1637,(R Z2567 u58 58),Z3654⟩⟩,⟨⟨⟨Z264,Z3900,Z264,Z264⟩,Z1104,(R u101 Z1933 101),(R u120 Z2833 120)⟩,⟨⟨(R u76 Z481 76),Z4005,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u57 Z1253 57),(R u124 Z2263 124),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u7 Z722 7),Z4107,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1540,Z2418,Z3452⟩,⟨Z899,Z1712,(R Z2642 u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z926 27),Z1765,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u7 Z340 7),Z3926,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u76 Z591 76),Z4032,(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z1339 u122 122),Z2332,(R Z3237 u59 59)⟩,⟨⟨(R u76 Z785 76),Z4138,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1563,(R Z2484 u128 128),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z996 u28 28),Z1863,Z2762⟩,⟨⟨(R u1 Z398 1),Z3968,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,(R u57 (R u43 Z2076 43) 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z637,Z4067,Z637,Z637⟩,(R u124 (R u76 Z1439 76) 124),Z2358,Z3321⟩,⟨(R u1 Z814 1),(R Z1605 u91 91),Z2537,Z3610⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,Z1056,(R u101 Z1901 101),(R u120 Z2794 120)⟩,⟨⟨Z460,Z3989,Z460,Z460⟩,(R u120 Z1226 120),(R Z2166 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,Z1528,Z2378,Z3382⟩,⟨Z875,(R Z1656 u128 128),(R Z2591 u122 122),Z3663⟩⟩,⟨⟨⟨Z290,Z3904,Z290,Z290⟩,Z1113,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z485,Z4010,Z485,Z485⟩,(R u121 Z1271 121),(R u124 (R u76 Z2268 76) 124),Z3193⟩,⟨⟨(R u71 Z740 71),Z4113,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1544,(R Z2434 u107 107),Z3477⟩,⟨Z905,Z1727,Z2650,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z968 u91 91),Z1814,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3930,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z596 76),Z4052,(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2339,Z3257⟩,⟨⟨(R u76 Z791 76),Z4151,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u27 Z1571 27),Z2488,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1021,Z1869,Z2773⟩,⟨⟨(R u65 Z424 65),Z3974,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,(R u121 Z2109 121),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4072,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1469 u30 30),Z2365,Z3325⟩,⟨(R u65 Z843 65),(R (R Z1627 u28 28) u30 30),Z2553,Z3616⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3882,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1073 u69 69),(R u37 Z1907 37),Z2798⟩,⟨⟨(R u76 Z469 76),Z3994,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1235,(R u43 Z2183 43),(R u121 Z3143 121)⟩,⟨⟨Z705,Z4094,Z705,Z705⟩,Z1532,(R u43 Z2383 43),Z3388⟩,⟨Z880,(R u37 (R u1 Z1666 1) 37),Z2601,Z3670⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3910,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1123,Z1957,Z2858⟩,⟨⟨(R u43 Z506 43),Z4016,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1288,(R u37 Z2294 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4119,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1550,Z2439,Z3509⟩,⟨Z910,Z1735,(R u120 Z2674 120),Z3735⟩⟩⟩,⟨⟨⟨⟨Z35,Z3792,Z35,Z35⟩,Z973,Z1822,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z3938,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨⟨Z605,Z4056,Z605,Z605⟩,Z1431,Z2343,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u76 Z797 76),Z4157,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1582,(R u57 Z2499 57),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u120 Z2783 120)⟩,⟨⟨Z436,Z3980,Z436,Z436⟩,(R u120 Z1217 120),Z2135,(R u57 Z3111 57)⟩,⟨⟨(R Z675 u30 30),Z4078,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1489,Z2370,Z3333⟩,⟨Z859,(R Z1631 u28 28),(R Z2562 u58 58),Z3632⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3886,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1097 u30 30),(R u37 Z1912 37),Z2817⟩,⟨⟨(R u76 Z477 76),Z4001,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u57 Z1245 57),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3158⟩,⟨⟨(R u7 Z714 7),Z4102,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1536,(R u43 Z2394 43),Z3443⟩,⟨Z891,(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59),Z3708⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3915,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1127,(R u37 (R u7 Z1973 7) 37),(R u120 Z2892 120)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4021,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2310 101),Z3215⟩,⟨⟨Z761,Z4123,Z761,Z761⟩,(R u27 Z1554 27),(R Z2457 u44 44),Z3519⟩,⟨Z914,Z1755,(R u120 Z2679 120),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1761,(R u120 Z2686 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3921,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u76 Z588 76),Z4027,(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1336 u122 122),Z2325,(R Z3233 u59 59)⟩,⟨⟨Z778,Z4133,Z778,Z778⟩,(R u27 Z1559 27),Z2463,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z993,(R Z1839 u44 44),Z2753⟩,⟨⟨Z386,Z3965,Z386,Z386⟩,Z1193,(R u57 (R u43 Z2067 43) 57),(R u121 Z2944 121)⟩,⟨⟨Z628,Z4064,Z628,Z628⟩,(R u124 (R u76 Z1436 76) 124),Z2349,Z3317⟩,⟨(R u76 Z803 76),Z1595,(R u121 Z2525 121),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R u120 Z1223 120),(R (R Z2143 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨Z695,Z4085,Z695,Z695⟩,Z1498,Z2375,Z3353⟩,⟨Z869,Z1643,Z2571,Z3656⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3901,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1106,(R u101 Z1934 101),(R u120 Z2834 120)⟩,⟨⟨(R u76 Z482 76),Z4006,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u57 Z1254 57),(R u124 (R u76 Z2265 76) 124),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u7 Z723 7),Z4108,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1541,Z2424,Z3456⟩,⟨Z901,Z1723,(R Z2644 u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z932 27),(R u43 Z1773 43),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u7 Z341 7),Z3927,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2029,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z593 76),Z4033,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1340 u122 122),Z2333,Z3251⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,(R u27 Z1564 27),(R Z2485 u128 128),Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z1865,Z2770⟩,⟨⟨(R u65 Z415 65),Z3969,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1205 u56 56),(R u57 (R u43 Z2080 43) 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z644,Z4068,Z644,Z644⟩,(R u124 (R u76 Z1440 76) 124),Z2359,Z3322⟩,⟨(R u1 Z817 1),Z1606,Z2541,Z3613⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,Z1058,(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨(R Z461 u12 12),Z3990,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u120 Z1227 120),(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z702,Z4091,Z702,Z702⟩,Z1529,Z2380,Z3384⟩,⟨Z877,(R Z1657 u128 128),(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨Z293,Z3907,Z293,Z293⟩,Z1115,(R u101 Z1939 101),Z2843⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,(R u121 Z1279 121),(R u124 (R u76 Z2269 76) 124),Z3204⟩,⟨⟨(R u71 Z742 71),Z4114,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1545,Z2435,Z3479⟩,⟨Z907,Z1728,Z2651,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u91 91),(R Z1817 u107 107),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z361 71),Z3935,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z597 76),Z4053,(R u76 Z597 76),(R u76 Z597 76)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2340,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z794,Z4152,Z794,Z794⟩,(R u27 Z1572 27),(R u57 Z2490 57),Z3570⟩⟩,⟨⟨⟨Z87,Z3840,Z87,Z87⟩,Z1022,Z1870,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z427 65),Z3975,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u120 Z1212 120),(R Z2112 u107 107),Z3105⟩,⟨⟨Z652,Z4073,Z652,Z652⟩,(R Z1470 u30 30),Z2366,Z3327⟩,⟨(R u65 Z847 65),(R (R Z1628 u28 28) u30 30),Z2554,Z3618⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3883,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1075 u69 69),(R u37 Z1908 37),Z2799⟩,⟨⟨(R u76 Z470 76),Z3997,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u43 Z2188 43),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z707 7),Z4099,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1533,Z2385,Z3390⟩,⟨Z882,(R u37 (R u1 Z1672 1) 37),Z2606,Z3689⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3912,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,Z1958,(R u120 Z2886 120)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4018,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2299,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4120,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1551,Z2443,Z3510⟩,⟨Z911,Z1750,(R u124 Z2675 124),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,Z977,Z1824,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z3960,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨⟨Z606,Z4058,Z606,Z606⟩,(R u76 Z1432 76),Z2344,Z3267⟩,⟨⟨Z798,Z4160,Z798,Z798⟩,Z1583,(R u57 Z2503 57),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1030,(R u101 Z1889 101),Z2784⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,Z1219,(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R Z676 u30 30),Z4079,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1494,Z2371,Z3335⟩,⟨Z864,(R (R Z1632 u28 28) u30 30),(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3897,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1098 u30 30),(R u37 Z1913 37),Z2824⟩,⟨⟨(R u76 Z478 76),Z4002,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u57 (R u27 Z1248 27) 57),Z2260,Z3166⟩,⟨⟨(R u7 Z716 7),Z4103,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1537,(R u43 Z2395 43),Z3445⟩,⟨Z892,(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59),Z3710⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3916,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),(R u120 Z2897 120)⟩,⟨⟨(R u76 Z582 76),Z4022,(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3219⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,Z1555,(R Z2458 u44 44),Z3521⟩,⟨Z915,Z1756,(R u120 Z2680 120),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1711229 ok1711229)
