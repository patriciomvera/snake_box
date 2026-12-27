import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 106115557187757) (lf 15101321377)) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (lf 88859811084653856798556166) (lf 15637995657) (lf 7449927727)) (node (node (lf 117110136283283) (lf 16644407340) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486564) (lf 102157552558725185994768402) (lf 1835200)) (node (node (lf 50029725442067) (lf 117661971955796) (lf 50029725442067) (lf 50029725442067)) (lf 33538930286613) (lf 9150593986187843240088) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 11732412989545260630046) (lf 6644342821)) (node (node (lf 5435957261) (lf 10201096216) (lf 5435957261) (lf 5435957261)) (lf 26940786663461) (lf 1695949) (lf 811091)) (node (node (lf 30238247673875) (lf 12214460470) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 12544182333624451366932) (lf 3178761)) (node (lf 18143888236557) (lf 34638441930791) (lf 6241869853) (lf 3309887))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (lf 29140078338083) (lf 12953460897) (lf 9076870068535266394278)) (node (node (lf 7674638256168252833928) (lf 13087506460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044928033423917192) (lf 14027432133) (lf 974951)) (node (node (lf 6715326495144419672198) (lf 16644522042) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 103367511432038939215052822) (lf 3522835)) (node (lf 1302559) (lf 1107986125593821334) (lf 1008927827197329612) (lf 3293515))) (node (node (node (lf 11342520453) (lf 11543830572) (lf 11342520453) (lf 11342520453)) (lf 95119098552453) (lf 14295867589) (lf 1630363545429098538)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 129205167055019) (lf 1695943) (lf 16846119099)) (node (node (lf 84628054252196339615170568) (lf 15033172035) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3691405331) (lf 15101272279) (lf 3309863)) (node (lf 12819095707) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 103916399599773) (lf 15101272225)) (node (node (lf 647215) (lf 15033491552) (lf 647215) (lf 647215)) (lf 127004935774371) (lf 15637979273) (lf 131407411994799)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 1433647) (lf 14698602707) (lf 3227907)) (node (node (lf 50031738707987) (lf 123159664394326) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 14967087323) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 87650737709102135901454371) (lf 106115691372719) (lf 1603338648525766692)) (node (node (lf 3288604689) (lf 116558433779736) (lf 3288604689) (lf 3288604689)) (lf 31339370061861) (lf 1794255) (lf 2056439)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 117112149942421) (lf 3244301)) (node (lf 88521223397525) (lf 65425170161703) (lf 6510321741) (lf 3195205))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 24741763391493) (lf 581699) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 15906480325) (lf 7986798647)) (node (node (lf 18143619768341) (lf 1695936) (lf 18143619768341) (lf 18143619768341)) (lf 97318390276241) (lf 9076798002144061571222) (lf 3490073)) (node (lf 2080595991) (lf 31339772813337) (lf 1826911) (lf 3293521))) (node (node (node (lf 11342651529) (lf 12214919222) (lf 11342651529) (lf 11342651529)) (lf 774711505958748292) (lf 954875284410613892) (lf 15906726059)) (node (node (lf 29138736029701) (lf 16644374568) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131685) (lf 6510223437) (lf 25502122044)) (node (node (lf 119307280507029) (lf 2031683) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 14564384921) (lf 3457321)) (node (lf 14966841503) (lf 1548349) (lf 53332690051153) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 103915996946589) (lf 843875)) (node (node (lf 1433745) (lf 2031751) (lf 1433745) (lf 1433745)) (lf 100617059360931) (lf 1044949476048404616) (lf 202317522337872)) (node (node (lf 117108525670533) (lf 117659824472116) (lf 117108525670533) (lf 117108525670533)) (lf 3154468903) (lf 51133264076883) (lf 3326211)) (node (node (lf 102815008792731) (lf 16644833376) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 14967070875) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 11476983971) (lf 864796144299262110) (lf 61029808365639)) (node (node (lf 10805715085) (lf 16644243480) (lf 10805715085) (lf 10805715085)) (lf 89464347826477860678582280) (lf 1925339) (lf 2056419)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 26941189365801) (lf 972894631594852500) (lf 3211535)) (node (lf 103914386186389) (lf 93696104703966975552176150) (lf 6241820701) (lf 3227975))) (node (node (node (lf 22541129293829) (lf 3539327) (lf 22541129293829) (lf 22541129293829)) (lf 2751766533) (lf 1630403) (lf 7047274537)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 15906480269) (lf 16712130743)) (node (node (lf 18143619751945) (lf 15436611686) (lf 18143619751945) (lf 18143619751945)) (lf 864788446912544912) (lf 1777753) (lf 3326235)) (node (lf 6375596055) (lf 1531963) (lf 53332690001951) (lf 3424597))) (node (node (node (lf 24740957888517) (lf 1572999) (lf 24740957888517) (lf 24740957888517)) (lf 1368103) (lf 15503909063) (lf 15906717900)) (node (node (lf 46731190509573) (lf 12886310956) (lf 46731190509573) (lf 46731190509573)) (lf 11068316686594672459788) (lf 15101206673) (lf 7449862207)) (node (node (lf 7969714099905612644488) (lf 14362001487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388643) (lf 123709622493337) (lf 3244331)) (node (lf 53328528793625) (lf 33539064438813) (lf 53332555800657) (lf 3318163)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 4228341807) (lf 6913024035)) (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 6715398561535624495238) (lf 647245) (lf 202317119488048)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 51133264076821) (lf 3482023)) (node (lf 120409073868947) (lf 846776247694688404) (lf 53332555817045) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 12953575601) (lf 108203214755541699262988326)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (lf 128104447402149) (lf 6241787981) (lf 1859763)) (node (node (lf 100615985488019) (lf 116560715481146) (lf 100615985488019) (lf 100615985488019)) (lf 3288703017) (lf 103367511432038939215151174) (lf 3326223)) (node (lf 8117414157133615939732) (lf 135802505322647) (lf 121510733455517) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 10470088732) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552483) (lf 5704884293) (lf 15638257833)) (node (node (lf 15944596496403) (lf 11274838056) (lf 15944596496403) (lf 15944596496403)) (lf 102816082665643) (lf 647239) (lf 16712130777)) (node (node (lf 48932092911641) (lf 14227767363) (lf 48932092911641) (lf 48932092911641)) (lf 3557187619) (lf 53332287332377) (lf 3178785)) (node (lf 10805829783) (lf 105015911211163) (lf 6376054815) (lf 3359063))) (node (node (node (lf 86321394720901) (lf 1695751) (lf 86321394720901) (lf 86321394720901)) (lf 56628540153895) (lf 14564335815) (lf 7449960551)) (node (node (lf 99516071190675) (lf 116559775957036) (lf 99516071190675) (lf 99516071190675)) (lf 130303739125925) (lf 6107603027) (lf 210014103650366)) (node (node (lf 972865490711117960) (lf 15435874383) (lf 972865490711117960) (lf 972865490711117960)) (lf 1482805) (lf 16711950553) (lf 3522861)) (node (lf 53328528744465) (lf 4094074925) (lf 12986944728738332016672) (lf 3490145))))) (node (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 106115557187741) (lf 15101305049)) (node (node (lf 918820095555379332) (lf 14362001415) (lf 918820095555379332) (lf 918820095555379332)) (lf 88859811120685952352403462) (lf 14027366537) (lf 909359)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486540) (lf 14430150867) (lf 3162371)) (node (node (lf 50031738724379) (lf 123159530176596) (lf 50031738724379) (lf 50031738724379)) (lf 31339638464533) (lf 6376104027) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 2885984291) (lf 106115691405495) (lf 7046996005)) (node (node (lf 2214731785) (lf 13087473688) (lf 2214731785) (lf 2214731785)) (lf 31338833174565) (lf 1679555) (lf 811059)) (node (node (lf 47830433718291) (lf 13893025846) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 12544200348022960848916) (lf 3211529)) (node (lf 85837127537679366701088780) (lf 34638441930775) (lf 53332555767885) (lf 3350935))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 3020202019) (lf 869299194305052832) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 1044931881915957384) (lf 14832771277) (lf 974935)) (node (node (lf 7895918115861830975622) (lf 1572931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 119311441649815) (lf 3375385)) (node (lf 2214846487) (lf 1107989974220062870) (lf 1008927827197329564) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 12080021511) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 13758931077) (lf 16040960235)) (node (node (lf 15944596496389) (lf 117659019165736) (lf 15944596496389) (lf 15944596496389)) (lf 1053937981860438178) (lf 1827023) (lf 138004414546106)) (node (node (lf 84628054252200188107210760) (lf 15033983072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3959840803) (lf 136904298930391) (lf 3375401)) (node (lf 14966579355) (lf 9224227824150619963546) (lf 1004422578034032798) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 106115557138605) (lf 15101206689)) (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 15638143113) (lf 131407344877774)) (node (node (lf 117108257235077) (lf 12080242740) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 14430134419) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 126458199326806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 14832853203) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 106115691372703) (lf 195719646969892)) (node (node (lf 5436088337) (lf 117657945423896) (lf 5436088337) (lf 5436088337)) (lf 89464347826477860678582308) (lf 1925327) (lf 2023651)) (node (node (lf 30238650327059) (lf 126456051843126) (lf 30238650327059) (lf 30238650327059)) (lf 16040583343) (lf 121510599237781) (lf 3293453)) (node (lf 88521223397517) (lf 93694038668630720082395158) (lf 53332555702301) (lf 3227973))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 3020234789) (lf 680003) (lf 1908841)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 58827026571307) (lf 13758931085) (lf 7986667575)) (node (node (lf 13745439023113) (lf 14228652116) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766673) (lf 9076770979996205891734) (lf 3522841)) (node (lf 4228112411) (lf 31339772715033) (lf 53332690034775) (lf 3277139))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 810740302977712260) (lf 1630279) (lf 16846282987)) (node (node (lf 46730922074117) (lf 98967589650476) (lf 46730922074117) (lf 46730922074117)) (lf 33538393350181) (lf 6510223377) (lf 25502122044)) (node (node (lf 119307817394327) (lf 2031811) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 136903762043033) (lf 3522857)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 53332690051105) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 1564735) (lf 876643)) (node (node (lf 1695889) (lf 85772107743256) (lf 1695889) (lf 1695889)) (lf 127005338427555) (lf 1044953874094915720) (lf 202317522337840)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 7449468971) (lf 51132995625029) (lf 3350935)) (node (node (lf 102814874558611) (lf 16644882534) (lf 102814874558611) (lf 102814874558611)) (lf 103366241173668) (lf 14698569883) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 12013854883) (lf 864796144030826654) (lf 61029808136231)) (node (node (lf 11879456909) (lf 92369446043676) (lf 11879456909) (lf 11879456909)) (lf 89464347826477860678565896) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 100615985504407) (lf 13087752250) (lf 100615985504407) (lf 100615985504407)) (lf 3288719405) (lf 990909030104334484) (lf 3244303)) (node (lf 121506572230805) (lf 93696104730989123407757334) (lf 6241755165) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 10200743943) (lf 22541666164741) (lf 22541666164741)) (lf 3557138469) (lf 1728707) (lf 860201)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 16577781975)) (node (node (lf 31338296188949) (lf 2031808) (lf 31338296188949) (lf 31338296188949)) (lf 1466419) (lf 53332287348821) (lf 3473693)) (node (lf 6375858207) (lf 11584834534455804051498) (lf 6510338079) (lf 3473749))) (node (node (node (lf 42334217805837) (lf 1597447) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546787) (lf 8486466157489704943750) (lf 15906717868)) (node (node (lf 46732801187861) (lf 11543273516) (lf 46732801187861) (lf 46732801187861)) (lf 97318390292645) (lf 1008921229322190992) (lf 210014640652382)) (node (node (lf 972865490711134356) (lf 14362992726) (lf 972865490711134356) (lf 972865490711134356)) (lf 12282388627) (lf 16711885013) (lf 3309867)) (node (lf 18143888220177) (lf 4094124077) (lf 53332555735073) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 4228341791) (lf 15772475619)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 8486285992611741450374) (lf 745551) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 12886392886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702699) (lf 51132995510293) (lf 3490053)) (node (lf 981871590655615122) (lf 103366241058964) (lf 6510321755) (lf 3359035))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 24741763391523) (lf 12953575585) (lf 108203214782563847118569510)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (lf 97318121824393) (lf 5436448781) (lf 1728691)) (node (node (lf 118208171532435) (lf 117660227125306) (lf 118208171532435) (lf 118208171532435)) (lf 3288702993) (lf 103366625961301253300994070) (lf 3358995)) (node (lf 8117414157133615939724) (lf 855784546461073558) (lf 123709890928797) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 11274616839) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063587) (lf 5167947781) (lf 16712016041)) (node (node (lf 29138736029715) (lf 13087604776) (lf 29138736029715) (lf 29138736029715)) (lf 102815948431523) (lf 778319) (lf 16712016089)) (node (node (lf 84626873552489231146975240) (lf 14228676692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3557187603) (lf 14564384981) (lf 3359011)) (node (lf 12819112095) (lf 138001260044443) (lf 105784551419033653416149022) (lf 3408215))) (node (node (node (lf 95117487743109) (lf 1105999) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 15638077639) (lf 909419)) (node (node (lf 117108257235091) (lf 117659287601196) (lf 117108257235091) (lf 117108257235091)) (lf 97318390243469) (lf 5704933395) (lf 1720439936224313406)) (node (node (lf 1269787) (lf 15436734566) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 15101272217) (lf 3178801)) (node (lf 10625756950164884652048) (lf 4094074909) (lf 12986944727638820388896) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 103916399665325) (lf 15101305041)) (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (lf 96218610196643) (lf 15638143173) (lf 7449960551)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 8707709974640019669132) (lf 14698586323) (lf 3187075)) (node (node (lf 32437673615379) (lf 126458065109076) (lf 32437673615379) (lf 32437673615379)) (lf 33538661720085) (lf 6241869851) (lf 3473717))) (node (node (node (lf 78582687194285503361908741) (lf 3539313) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2886000675) (lf 106115691405487) (lf 195720049868868)) (node (node (lf 3288473609) (lf 10201194520) (lf 3288473609) (lf 3288473609)) (lf 22542605918217) (lf 1794253) (lf 679987)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 12544200349672429617172) (lf 3178765)) (node (lf 85837127663781805736280084) (lf 30239992635415) (lf 6510321749) (lf 3547567))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 3557072931) (lf 1597507) (lf 9076843046387410583718)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 1044931881915941000) (lf 15906513101) (lf 974903)) (node (node (lf 7896026205551422750854) (lf 1597632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783081) (lf 9076798002144061571270) (lf 3408153)) (node (lf 4228128799) (lf 9076653868811560468630) (lf 1008927827197264028) (lf 3178833))) (node (node (node (lf 10268844169) (lf 12080701492) (lf 10268844169) (lf 10268844169)) (lf 99517413499013) (lf 14295801989) (lf 15906726115)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 1053944579064422562) (lf 1958095) (lf 3113052)) (node (node (lf 84628054252200188107194376) (lf 15435874371) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840787) (lf 123709622509721) (lf 3408169)) (node (lf 12819095703) (lf 9224218816401005428890) (lf 1843297) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 106115557138589) (lf 8302034753247350751392)) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (lf 127005338443943) (lf 1044953874766020804) (lf 131407344681134)) (node (node (lf 117110136316053) (lf 13893009460) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 8043744303020015894674) (lf 3285391)) (node (node (lf 10404369013426501156891) (lf 16644751446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464594523139899412) (lf 16846135515) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (lf 11476967587) (lf 105015911309487) (lf 195720049623076)) (node (node (lf 5436219409) (lf 123155503644696) (lf 5436219409) (lf 5436219409)) (lf 89464347790445215167578120) (lf 1794243) (lf 2023635)) (node (node (lf 47832446984211) (lf 16644489270) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 990910679573217476) (lf 3326221)) (node (lf 121506840682651) (lf 93696104730989123407855654) (lf 6510321693) (lf 3342661))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 811075) (lf 860263)) (node (node (lf 10403094675) (lf 16644276252) (lf 10403094675) (lf 10403094675)) (lf 32438613270563) (lf 15906611405) (lf 16712130791)) (node (node (lf 31337759301653) (lf 14362869846) (lf 31337759301653) (lf 31337759301653)) (lf 106114751733905) (lf 9076798002144061472918) (lf 3195163)) (node (lf 6375596059) (lf 31339638497305) (lf 6510338139) (lf 3375445))) (node (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (lf 810742502000967812) (lf 12027664488512300269574) (lf 16040943787)) (node (node (lf 46732801155093) (lf 100067101294636) (lf 46732801155093) (lf 46732801155093)) (lf 11068316686594672508964) (lf 12396644407632502292496) (lf 25502122044)) (node (node (lf 88520954912905) (lf 14227767375) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 15101272277) (lf 3162411)) (node (lf 1318945) (lf 33539064504349) (lf 53332690018385) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 34638576148527) (lf 811043)) (node (node (lf 1302663) (lf 92369177608216) (lf 1302663) (lf 1302663)) (lf 127005875298467) (lf 1044953874766020744) (lf 202317522141232)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 4228243495) (lf 46734814781461) (lf 3424517)) (node (lf 120409073885339) (lf 103366241173652) (lf 9224371956933029675162) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 15235080355) (lf 860289795624386718) (lf 108203214782563847118798918)) (node (node (lf 10805715081) (lf 94568469331996) (lf 10805715081) (lf 10805715081)) (lf 97318121824421) (lf 1679437) (lf 2056371)) (node (node (lf 118208171548823) (lf 12482895930) (lf 118208171548823) (lf 118208171548823)) (lf 3288719401) (lf 990910679573102740) (lf 3260687)) (node (lf 121506572230797) (lf 93696104730988573316399126) (lf 105180088500219139439820828) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 22541666230281) (lf 22541666230281)) (lf 3020201989) (lf 1859779) (lf 16712016103)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (lf 10994736874783114616866) (lf 1695823) (lf 16577781943)) (node (node (lf 48929945329673) (lf 1695811) (lf 48929945329673) (lf 48929945329673)) (lf 3691421747) (lf 48934106603545) (lf 3522845)) (node (lf 86441664369572614550798358) (lf 11584834534455804051482) (lf 6376087639) (lf 3490133))) (node (node (node (lf 9887797112474236461060) (lf 1105987) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239724216359) (lf 14027382981) (lf 15906472108)) (node (node (lf 46732801122309) (lf 13087637548) (lf 46732801122309) (lf 46732801122309)) (lf 97318390292621) (lf 1728595) (lf 210014640652350)) (node (node (lf 972861642219094152) (lf 15033172047) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550824099) (lf 14564368537) (lf 3326251)) (node (lf 53328528777241) (lf 4094124061) (lf 12986944728738600517712) (lf 3408225)))) (node (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (lf 8264866511433774596240) (lf 4228309039) (lf 15504007331)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486322024707295297670) (lf 876623) (lf 974931)) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819243183) (lf 12544200349672429731908) (lf 3514795)) (node (lf 981886983952621714) (lf 1499191) (lf 53332555816989) (lf 3522875))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 29139809902627) (lf 12953559217) (lf 108203214782563297027211302)) (node (node (lf 14027071633) (lf 12886179868) (lf 14027071633) (lf 14027071633)) (lf 792726454291169416) (lf 6241755205) (lf 1126035161941164210)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 3288670225) (lf 103367511432038939215151126) (lf 3391763)) (node (lf 8117414155484147122316) (lf 1107989974220161190) (lf 123709890863261) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 11275395112) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499043) (lf 5704818693) (lf 1925227)) (node (node (lf 46730922074131) (lf 11274936360) (lf 46730922074131) (lf 46730922074131)) (lf 129205167038635) (lf 909391) (lf 136905708339416)) (node (node (lf 84628054144109948558278664) (lf 14362001475) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959873587) (lf 136903762043093) (lf 3211559)) (node (lf 14966595743) (lf 7010609527555859234970) (lf 123710025195735) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 15638143175) (lf 7449960495)) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (lf 130303739076749) (lf 6107619411) (lf 16711950529)) (node (node (lf 32437673631771) (lf 2031695) (lf 32437673631771) (lf 32437673631771)) (lf 29140480991253) (lf 136904298930329) (lf 3211569)) (node (lf 88521357631641) (lf 4094009373) (lf 15101321437) (lf 3539297))))) (node (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 103916399665309) (lf 15101304993)) (node (node (lf 647199) (lf 15033171975) (lf 647199) (lf 647199)) (lf 100616656707747) (lf 14564237449) (lf 7449927727)) (node (node (lf 117108525703317) (lf 12886376500) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488437388) (lf 14295916691) (lf 3195139)) (node (node (lf 50029859659795) (lf 16644735060) (lf 50029859659795) (lf 50029859659795)) (lf 11363464596172608782372) (lf 12765570287955625000986) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 6644097059) (lf 106115691405471) (lf 195720049868836)) (node (node (lf 5435957257) (lf 13892780056) (lf 5435957257) (lf 5435957257)) (lf 31339370061863) (lf 1925325) (lf 1666396739890462770)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 121510330785989) (lf 3195149)) (node (lf 85837127663781805736230924) (lf 34638307581975) (lf 53332555767837) (lf 3178821))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 29140078370853) (lf 565315) (lf 9076870068535266164902)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 1400875) (lf 14832738501) (lf 7986798679)) (node (node (lf 1253401) (lf 1572943) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 8191327264458147414166) (lf 3424537)) (node (lf 6375612447) (lf 31339772813353) (lf 1008927826794610844) (lf 3244369))) (node (node (node (lf 11342585993) (lf 12214255623) (lf 11342585993) (lf 11342585993)) (lf 810742502202319010) (lf 117111747289221) (lf 16846266603)) (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (lf 1417261) (lf 1712209) (lf 3113020)) (node (node (lf 88520954929301) (lf 15436636262) (lf 88520954929301) (lf 88520954929301)) (lf 12282405043) (lf 16711885015) (lf 3424553)) (node (lf 14966579351) (lf 9224227823600260169882) (lf 53332690051161) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 106115557073053) (lf 1859683)) (node (node (lf 1302673) (lf 2031623) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 972891882010476680) (lf 7449747505)) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (lf 7449485359) (lf 1744981) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464596172608667668) (lf 14832853147) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 15235063971) (lf 105015911309471) (lf 1892455)) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (lf 89464347826474012186542088) (lf 1925315) (lf 2023603)) (node (node (lf 100615582834835) (lf 12886425658) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 990910679573217428) (lf 3162383)) (node (lf 86322065875085) (lf 93696104730989123407855638) (lf 6241820749) (lf 3211591))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 13745036271621) (lf 13745036271621)) (lf 3557105701) (lf 1614019) (lf 7047274537)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (lf 58826892337187) (lf 14832738445) (lf 16712130775)) (node (node (lf 31338296188951) (lf 15033958496) (lf 31338296188951) (lf 31338296188951)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 3293467)) (node (lf 4228112407) (lf 1405154423445291048) (lf 6510338135) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 1572871) (lf 24740957921293) (lf 24740957921293)) (lf 810742502202318980) (lf 12027736546106338197510) (lf 9224444023324234498218)) (node (node (lf 29139004465157) (lf 102266124582956) (lf 29139004465157) (lf 29139004465157)) (lf 11068262641749675245580) (lf 15101206733) (lf 25502122044)) (node (node (lf 720660063086346376) (lf 14228774996) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550856883) (lf 136904298930389) (lf 3195179)) (node (lf 18144022470681) (lf 4094124085) (lf 53332689952801) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 4228341815) (lf 7181492323)) (node (node (lf 1433735) (lf 94568200896536) (lf 1433735) (lf 1433735)) (lf 127005875364007) (lf 1044953874766004360) (lf 1657385142991847472)) (node (node (lf 6641530511650192507012) (lf 16644472884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 51133264076869) (lf 3449251)) (node (lf 102815008776339) (lf 99517749035156) (lf 1810525) (lf 3227961))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 12953575613) (lf 108203214782563847118798886)) (node (node (lf 11879456905) (lf 98966515908636) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 5436448837) (lf 1859795)) (node (node (lf 118209782161559) (lf 13893058618) (lf 118209782161559) (lf 118209782161559)) (lf 26941055115281) (lf 1761367) (lf 3293455)) (node (lf 6936696433977169445004) (lf 105015642841239) (lf 123709890977949) (lf 3342663))) (node (node (node (lf 9740061023700435124228) (lf 10469212167) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3557072901) (lf 1613893) (lf 136904835915945)) (node (node (lf 1220629) (lf 12886278184) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 663631) (lf 16577650871)) (node (node (lf 48930482233353) (lf 1695939) (lf 48930482233353) (lf 48930482233353)) (lf 3959857203) (lf 53332287348761) (lf 3522847)) (node (lf 10805829787) (lf 11584834534455803985946) (lf 6376087583) (lf 3539285))) (node (node (node (lf 9887797121270329483268) (lf 1597575) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628003282983) (lf 14564253893) (lf 1957999)) (node (node (lf 86321931657363) (lf 13892943916) (lf 86321931657363) (lf 86321931657363)) (lf 130304007577771) (lf 5839167571) (lf 210014640521278)) (node (node (lf 972865490711134344) (lf 15034081376) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550824083) (lf 136903762026649) (lf 3457325)) (node (lf 53328528777233) (lf 33538661785629) (lf 12986944728738600517664) (lf 3440993)))) (node (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (lf 1335331) (lf 4228309023) (lf 15772442787)) (node (node (lf 1187857) (lf 12886147096) (lf 1187857) (lf 1187857)) (lf 1384489) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 12544200349672429731860) (lf 3547567)) (node (lf 1286173) (lf 31339772796967) (lf 6241869909) (lf 3277119))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (lf 2751766563) (lf 12953559201) (lf 9076870068535266394310)) (node (node (lf 14027202705) (lf 10469531676) (lf 14027202705) (lf 14027202705)) (lf 1044931881915957412) (lf 5167947789) (lf 2023543)) (node (node (lf 118209782210711) (lf 126456320278586) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 103367511405016791359471638) (lf 3490067)) (node (lf 8117414157133615890572) (lf 1107989974220161174) (lf 121510330736797) (lf 3260747))) (node (node (node (lf 10268778629) (lf 11543085063) (lf 10268778629) (lf 10268778629)) (lf 99517413531813) (lf 11953868503918561476612) (lf 7449960491)) (node (node (lf 29139004465171) (lf 13892911144) (lf 29139004465171) (lf 29139004465171)) (lf 102816082649251) (lf 1712335) (lf 16846250171)) (node (node (lf 84628054252200188107210772) (lf 14362894422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3691405347) (lf 119311441764505) (lf 3227943)) (node (lf 10671579287) (lf 9224227824150620029098) (lf 123710025162911) (lf 3473751))) (node (node (node (lf 95118293049477) (lf 14227767303) (lf 95118293049477) (lf 95118293049477)) (lf 88858040197222780681601030) (lf 14564253833) (lf 909415)) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (lf 6936768500368374268044) (lf 5839151123) (lf 2031840)) (node (node (lf 32437539397651) (lf 2031823) (lf 32437539397651) (lf 32437539397651)) (lf 33538930286629) (lf 16711884953) (lf 3375413)) (node (lf 106113677910173) (lf 106115557187765) (lf 15101321425) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5da594c06301812c9e1b7840307c1171e27b853e896312c42e045c38b8e12942e14b2590da0272591c11f0b921522336c66d05c52c8612c82db05fd2c7e16d8236963b064c0dc4b1b80ce0b0a58cc35707de0e3258bc4fd0b9614e258ac07d041206fa381c8330e0600023d5c82f0f552c4e03482c2946715fc32d8069092d1f762fb8a330fb92c462a5854d0a12178205ac0b5004e05b40354b0f935620da586c5ad0dd11f0e3e1849e93af0da420283988f03156407685a502ca275c3c04b0b86aa0ec2584c6ad0a59076e1e083bf064e076a583caf115232a443744b058dbe09ba581c3ef0dd12c0635d853095ff10341cd4afd8d462bee3768af98e96189a57bc6af080e0e4a57ac57f0cb62bce034849295e3169428f4aef86aa2aaa576c12502421c2a575c24f136b0d541c547cf87de26d23c0c7810f9e2ba61c58a3f8d4a147a3b4ca3f0ed12b9e3768ae59522147a571c27105612b8637389fb0d312b7e1438a0695bb04a436583ae95b7109c0c883dc94bf110c522c34b068602723bdc33f0ef6022a402c6e50e97297c4024749948a1d223a3c8310e8d1c7e38f874a8e631cc40454ad98c2218d256bc9a507192b56089839483c7078c0ce47198e321da23e2c08b0f8a20cc3974ad3851e0ef2568c0d70a3d2b3e06583948ecf20c43b34acd823e104c1df4acb88d61912564c13d07811ef63de849e958f275c3e74ac5826e152a561c65b158315fc36e4ab981a62ae255fc137077d2af607685208fd30a1c1de424984920aca3dfc7e90e1b127c38687be957702041834ab983be06723c1c7fb0e911c5e3c18717156f20f43764ab5826e0f0254cc6cd0caa2a62559c6c904f20eb253cc4170d8a29e43734ab18d86173c2d286f7155b29dc37443e78d7a0f9c2828aac955f0f7c1ee86e1155b077c0cd47d9908e1f62137c36f08460f82133c267000e09ba555c3f9070d2aa62c7819a954f0ffc512479f8e6a20643cf45dd8bba14242a24aa5826602724eac9d50f3519ae33586bc8f73042c29847058e0a1ee424f4aa38cfe173c37c4aa18c22189a54fc65908e52a761ab83ef071a2a6e3ea86e6953311c453386b70c892a5e27b853c952b1a7c37b4a93849e245a106c20b041a253a548c83d0fa320c43e84a83868e2a0a547c6c5082e0eba542ca85013a064421783e0950b0b645424a8d8cfe1a42545c6d7077d2a26238854e8f771eec24f4a87880a0f82542c42d07bd2a0e12c82bc95030b6c1f24a4d884a293253fc5cf0ded29f61a0809c83630f7c0d883e694f715d4083817094f31bdc53bc845106d29d6161822b058928462d285fa901728444054a7388460efa538c65b14d929be145809c93a7274c2904a6d8da21b72535c2db060129a612e83988f6720643d94a6788e21b4c2a54a658d9a1b3c2394a5994b21302531c3bf14c31aa41f0477785e21ddc3734a5f904620fa52ec34704be0b1252dc28706e20f02142c2850579296624a849308c213ca52bc2190afa05da52ac01514a7113c228849294a326943144a4f85fe0c042688082949b109c04e4a4b900a208c3e94a41851629042148a498d5e0f0a523c28706e20eea522c7fb1081290e18e81db83b60272520c429077528fe38c8784947b137c27084948eab1c7c3aa4777907e208c3bb4a3b868a027251cc81d100320ec4004a3784b60e4a3a9c3fd0b621d4c1784a3586d60e4a260c495092613042344a338e2e1fda518c4f70a411d4e0d3877710461d4a517c3fb139d28b623886448e9b20d43a64a2b8aa21b72514c36d01f20e52513c34704be0af23b7c8350edd28961b4839292b7256c00a4a23910225bc04e4a218afe15d44c348039062200a499c93310da005250fc6cf0db92876086857502e9286e2bf8569131928663798a17908a1fca50ac36d0729284e1d8878b0ec52846423881a941f105c37b4a0d8d0219e4505c08b093e1cc441a87ba941312c42e24a07877a0f040f28142940b15bc501c5bb0a5d1fe63fd87f8940315dc36e49ff8bee20e641c883b0fe927f6281854a93f726c440e49f98d261bcc4fbc845103527d61b681010729203e418880e8f2b1c7c3ca49f38ffe2116423884493e3203c418884a93df0d9c1df49ed83be034c0a049eb8b9e17da4f4c5c90de5279e425878f90621e3a4f2c367051e0ef432286470c360cac34649e38a7a278642589df90621f723c4c71f0f112776281854493b705844ecc78113af20ec3a248278d4e1ba441389d5908e20da4e9c71d0f0d274607d85070a5d273e2d886e8939b209c35347218116015c39788330e41272e089839893931b2431b86a30761271e03e83068e731edc389c08b0e261ce24e2c5ad0bed270e123838693830fe44dfc253070d26f6118829c9377081c10d809c9373093c1c349b78dda0e243eac99b10791c7638e87d4936b0d5c1c449b3809a03024d8c83b107126be3648611049609e43138637135b1ffc4d5c84710151e2e423878a9353001400782688e53069c0d2807102fe05f4385c00101161c1c41a873080ef069c0d2807702fe1ca4384c0010e161c224d3c627134b1e144d1c823100926861aa8388933f20ec3e7499d8002127c384882f0f79266e38b8782933320ec3c0477b8e5e20cc3bd499784be0e4a4cac40907b20c0a257c4af002909f613e86810c6d16ae27485ab0bf5) (q (ReplayFast.packedGroup 6 0x8a6166861904512eae02982ae8e6f13ec090873697530cdc03782f0974f13ec28f4ba580260044004881097471b1413a8683075a2e864f386f4973f043c07e8816973b03b41c44b9b86d62e6612e8392972f0db45cac0fd07292e4e2748a0a972311ac2a34b8f8cbe2e36000877305a92e2e238863f0d6e15125bbcadd075a0ebc5bb893a9713105c362835d079629945ae83ac970f11c42474b85802600443f24859802621625bfc5cd14152d7613a8b7e882b10545ae4b838026004440b4b8185921c2a5bfc27315d92df63c987c10a7d2dee19c86988ecf1d9c40f4b798d9a1b3c4c54b77823e09c454c4b6f8d8a0eb25aec35d05920f4a5a3c8dd11b21c2a593c1df01a6051254fc40900fa0bfa547c6b30a5d2a161b782db04b20a1c11b86ab07820ef4099842d013a018c1a482bc93cb108c2008a6108860d0c522813313c929861a3844294b300dc338830693cb0dbc1dd83bf0d521b541ef82db053526f616d8b5d002525ae1bb8b470021259e27880c092c726643c645958dc216524afc37706ea12b24adc1950dc22a7a4abc35906b61c224a2c94516ae0c0c2658532928b13342648532885f064421783dc923f10041a1834b11e924263578a608a0317342e787c30e1a14043888615139923d6526809d03220f720ccc58f0dc2066446dc37507c923060bc816f0abe0512451c6bb0a6521de12788b290e70d541d7486186aa0eb20ccc6e1095a06641bb83e48c87190c3558646833306642564859802220b2423c6bb06ea20ee2278532906b00c404148338daa2792418c409150920be3658b26802b222400a482190aa208240bc891102d20564348814902321c440847fb90ca1fea416c88112b51fc644287f08fcf22343f347e590b21f923f0c85d0fc11f2e43087ca9057138454744b390fa12ca3d1c03b0f4511460258450888b21d4222482986562962411c4e113791a36024868c88e7138423947c990fa1f22237c4d908dd11b626c846c88df1124237446d889211b2259c8770965004e00984b2801300242594011802212ca00ac963002920864518014902f25ac00a4815923e0052408c94500291fee48480148fe3257c00a47e792ce00523f2c8c100291f8646d80148f9723d400a47c992ae00523d1c873002912b6256801488a3114400a4445888a0052229c4530029128e2518014889f113c00a445588aa0052388c7a30e211dd63d187748ea31e8c3a8472d8f461cb224fc7f1093d022e3f8808a80031fc4000474f8fe21d3a3ddc7f10f911cae3f8872a8f6b1fc43da4797905e1e5a3afc82f0ebd1ec641787b08f5320d43dd4707906a1c1a3d2c8350f511c9e41a87268e3720cc38d476d90661db20eac7a503a903263d280c88ed71e943b547798f4a1de23a0c8310e81009641880248e7f20ec39f472f90761cba39dc7fb0e751cce3fd87328e1f1fec38747c18ff61f8239ec8230e791d6e41188208eaf208c4084661908e19822c3c8470b0d08a642382288e6f211c39b46a7905a1a9a3a0c82b0d4d1cfe41486a68cc32054330473d902e19822c3c7e50b0d1cee3f385868a031f2c280449f8f82127a114c75b045107563ab81d481931d0406447378e760322399c73f01911cbe39e80c881171cdc045471b8e5e022a38ac7330115009638a80248e1f1c6c01240018e1e0002388c71100012966331866c8e530fc43944a5394a62962576c03f15d92a161b78a848983294c26049af8c9e26ba390c03d0e412c9e2aa8b6e94c70dbc531427d8d9209f254fc423164d2a662b38a98951f114454f4a6586ba2a3a141c041050509fe020827e850301041404501889614022edc4db0bb5117e223845e80af00f402b446f808611ba236c04308d913b626b84ec93df1b444f749bd88a22992035c04500d513ce26f84f28287011c0a14145808e05120a0c04702811a3619089bc8537012414d429980920a6214ec0490539178627185e08a1b114c286468b89ca1a2a336c4e50d19178e27185e288e711442394325864a19b205ac045016927b602389ec96eb19fc5b9c6110c6d2dc636984710c7d2dbe27b81290a792bce2388af287c70f8c045454d8b6215325b6c02d01811cd637a8693066a1bcc34981d3067a1cd42104b6b8c422af25b4c12912751c1e383800096cf018c5414a4390860f543cec7a50f391e6e423879a817702ec5214b658d46189a5b1c13d077d2d861a4809c939b211c4e64b5f85b60f7a5aec6df07bd2d6e1ec82fe96b317242a2413f8dae04fc1df411d800e047251fca3f07112d5e26684cf06052d5613082bc96a704dc2a34b51964a02741b7804700920eea592c93716492d3e0348178969b0dbc5a5c409168d2d261b78b478dbe0b741ef4b4587f60fbc45d49b78bb21754505475981161cbc4198758903319fc49f454d87f603cc4db45478a8e1ab42a6479f8da611c42a64171823e01340b847358f3e022a1f1c8190e690f761f186b507b92d0e26685c096830d54559458d8b1a163c1f04b3f927a173c49d4b3d80fa06da234c44f08d11da61c5876905552cee27b851e96731394270864694df0efc1de813314dd2cde14583bc966b082c10c85c2966700cc08e4adb88062b6a2c5c58b0b121512263c4c709861232598c67713d12cbe215842901392cb6024804b0c8d270e1aa89c294770d3451d4b2b826e) (ReplayFast.packedGroup 6 0x1a3c37a4d1f8f1e212c53f4d1d8a8e152c58886bb03d204fa4f1c3bd0782104c08f89e30df1346e2b384728e371c6c68cc72500e91ce635c83be824f159c49d86c30ae624e42bf889d10d624d468c8a9708de049c39c4d198ace15cc49d89390d86345e27b85389a2b04dc49d4d138a0614b2688c1050729343e0858531005605d23dcc4650f712e4e2758b929a1b04a4685c55715ba1a9429e4d098d4218aa5f1c24f17c5341e235854093730d544dc4d05901618d2681c4f70a3e14e4680c99f0fb533fe38e879293a703b44e94cfd939a1dfa67dc101022a24ca67cc65104f219fc1d887910c6d2b7e1b58ade99ef07d40af4cf5927a33ce37e892e99e32fdc65f4cef84c6096c4994ced8d7614ba375c6eb13f61a52675c65b0db92b9607385b115ca273a674c92f07ea31841f988bd179f2f3c47849dd8d9e15744ee4ce38642338a673c25707152d7e1ba8b5e99cb0ddc0c983e0994f2b74653882e99c708c41714ce184be0da4202839299bf0d9c1de4a7386de29ca5f9c707186d274e1e6824f17e61a8c35089d30715337623687b10f792fce1278bf299b718dc31a827719b12c8e3c187f902be2c8c2fb4cd98e7211b25e9cbd313dd335e0ec81408f231d5c3c84cd580a6038c0b24aa5965e0ef41df829715491e9609381230e150d7e1af83610e0d1c8e22f87a50e451f762ac87dd105d334e20688ba99a319fc3608ccf8de627de4fb8690999b1bf449e85a51997192c32a893f0c221b9441b883d107e26ac4018c838eb6320c3134cc98dce27ec3494cc78e8e1fda619c93318662852662c36708220e545e1825d18d5330e5f08cc1934620fc3734cbf8d86173c3794cbd8dce27ec3484cbb849e32e637387d5070d2f9e36187d9108a14e45f386f2996f0f2c4f34c7581ce16c463a89ce996b1f545814cb390821fe441e87d1106e1f64658c559190d32be2068394995b1b34322863f06530ca414c4cab958e0582654c33915c1329e3e08792943328642fa4ca58aaa16943728837107a21043ec87d10ff2321a651c8fd081e2322650c8b7081e23aa64fc6fd131d327645a8b970f9531c6465810f18e1326e45c810f1029326609e850b14cd28c62aa8a30992f15642d28c750dc932561b38396979f10445e74c938796246a648c36d06d6205a647c555167532362ac84eb03f22842645c17d03de0692644c1f51421283634c869309d613a45064c878b4a13dc36185cf15e214f40a485f693cf105c1ae8a7f13ce2b72642c5a50dca20f43e8880319092f3e1b38bc3072a00cc12e8bce990b0d9c5e183950472035c31386a115e1320e33f86c10d260a8431b4c818caa245263fc7d1100618b431282390d420e6c06b852098fb15645784c7b86ba105c5598c7993ce2ed263bc183184131d641e87d10a4931ce238898898e3232c07e87e6938f0d2c4e34c6f8c262f82636c5c90ded070e0e181d10bed31ae08780fd1059273e1fa89ce98d3184c312467d866a19f2633c7bd0c2a1c2260bc7a9186e305c5054c658eb204940af4c3187260e6c1b6836b1861318e1b6882098c30fbc4834c5f882e1bd262ec4f90a39316e0f8812502c5316633d86f48f7f110c09f8a448b6b1efc2da4c57881a102c45a4c55919203f4087801498a716bc3724c51867a313e0558698989b135c26d85f498970db440a4c498896111c28e4c4789ae13743484c358c2a30d2544c6d31511311633c863498871f6429f424980a6092211dc23b04e60aaa5aec3ad16ba0eba620c2b304420ac261fc283056119f633e86928f8b1f14276485992de216219bc337056530f603a82ee9877047c1df4c3986ae2e7261bc41f083a1cc261ac23f0c4d30ce07e8c31821e24ca0fbc1f70bf530be07e810f104116662cc85f6985b0d9c1ca469789ae137434b44b9897212dc2924c2b88a6115435e4c2989ae136c2fc4c2789d2168c2fa4c258a3e12f42904c238896111c2904bfb8eb22fec0af4c2189f216642e6858697f707445fd4759838a071c37b41fb8eb207ea60fc4dd09b61bca60ec44b089a273260dc5d317f5306620c8c178d061bd260acc030c5a11643d44c13834e149403684570071304633b8640981f1d044254c0d821e302e132839a9813104c37a4bb78af22eda567c367077a0f045038437159d301e33f86c10de5301623886489807184c3134c01823e057a5ffc4f90b32147a5fec67b0d252fee20d86f693f3194433f89f897f3189c155860f04e219025fbc9f70d252166004885897eb13ac2fc4bf38c52202440387890e3a0e2c3528abc97e30bc4176807505a21c143924beb931e2fac4c54bef954224aa5d2c94917492fb632a895097d713dc5e64b8580122e125f4c03f007a05825f3c46b0cee18fa5f2c7570f092f8e308864f0c4d2f86125862697bf0ef41e081e517bb032c0a14bdb9246004c004801110292f6629e8bd78fb21d0a5eac8010c4d2f4e1e0832704560a6a5e8ca390d252f3e07e8810979b156407385a70a3d2f2e19c88f097930c9c14d4bc7801e001c08c4bc58ace1b725e1c36707252f0653f8926977f18fc3228bbd865219b25ddc6f313c214e253fc6c314fd2ee62b38bb78caa1b725dac6c10cfe1bd25d9c7150f6211ba5d8c6550c812e0e0048b8292c7258c1c54baf8b9a174c5054bad80aa07e40b24619879605940af805515d9))) (q (q (ReplayFast.packedGroup 6 0xb9448c8cf3025214dc4978355120a1a9434f8353079621ac4988935127a155c59f853d1a161f8c38f8aa100a601541af8c3696ef0fa41c94aa182c2058c06b81f5175927a64978cf305ca24641e586c904f227a42a885790ae6159c49e8939127613dc2d28129154224145bf83b106a631943e687d916ed319628f8bcd01ae2eb665788ba96ff0b9448c8cf30d9227a42a885790ae624e42b3893b025213dc3c987c116ef2cfc29e4aa182520d544ff8cff076127a632889e9120a2a8430882e5123209e4364892f0cfe332c31b880f109634aa550c92f1ab21b724f4cd6313d224e42818b7701ae14bc2cb880515412dde172891919e60f2c6b249e99ac61b3c172891906aa1b244978cf3079621ac498893501da1bf449e85590cfe27a457887cd0fae1f443c58845139a1c7c41e8b7718ca1bcc30b8bad18a610745bf49e98cfe09e436484f50d4233e431b811f101e152442589e89acb2bac4d28aa09ac70b9448c835504f21b244978cf3079624ec09483b10f1e212c6a5c2e512321b2437e8d4a92670dac1b689329ac30f2c09483b104f209cc2378d5d0b8e34046474b7799e60b9448c83cb15662ddc49f4d5f8ab216942fb4d0b85ca246467981290d9614dc49e8b3f14fe214442787950f82342a50bc6f7142e17da2c4c5030aba1b3c4ee89fd1a46079c29785890bc12fde5fb86f49abb037407587069ab70d7c1d84d15976a19fc5fb4cf399e624ba5d0c6c50c8a18fc138867717422182679ccf311aa0b9448c86c51a2a192c32a893f04f219fc3088ccb0c6e203440788011096189c1278d2b1209345644e857f0dba1bf449e82e512321b1467988d50d9a1b3c49f893b04f2194433f8d149ab31b3449f82e5123209e436286510cfe1b3c49d86fd127a345665f884d0eae2dca679c89d0cb633cc49e8d1515821b34367893f12761b9441b867f108a32fa6abc93b1aab1b3c69c4d1599e624f432d889d0afe169449c8d150d5a1b726a9c8451769354653b8bb49a5f1f642e34b17962e34bc3744d4f84e208e415f4d4d8d5a14c269ac41303da110a699c6fd127934be4d887da999b17442e58a0a99071cc438a870712ae036c1c44aa1849e2a8251fc0ed0dd2210c41e87890fa228fa39cc653049e0aaa169c2d30cc10b9667a8ccd0a6e320c44e85e5125e2cfc36187391a5e34cc17289389a67035c6a64739925e34cc641889d0e72035c69a89391a9b03b40738905117635261b38cae9a6b333449786c30bca14dc59f82e585ca34d2699c5e5199a14dc69985a909d21b9442087f9167e17d2697c92f0b36333427e85cb0bca34cc36886c31a5e32fc424899f15e224e469d8d359a6a2352697c6d10cfe24fc3728655106e34bc36e47398e72352446a828f127e353449c82e5125d34ee32d8d3e99f717dc2b98d3a85cb333439c828f127e1b1c14582870bca14dc67d8b3f120a19fc379884913620b926a6cccd0d8e179429b8d3309ee2bc43e688451a972cfc33f86f29a77165c2d688bb1a7614d429784650a0e24ca6a4cccd1a6624c449a86c30b9e24bc6a4867f0cf61ef43d88d4b127216942378d029a9724bc66685cf0d8634d26a4cccd0b9e1b0c641889d1a661bcc424884f133e1f043fc8c87127234d63688d351a7d351e3418d418cf6282a583c4f70b4a2c1a4ffc4f701da2bc239ccccd0d861ce240cc9ff0dd11ce66668d411a8e24e427b8c830da2179429b889d1a6621b44978acf167e24140768af10f9a211439c88190de535066a088d50bca333429b892f167e1b0c69ac64b0caa34d449f4d478da234fa6a2c02700660b026a1c02b006e0b026a0c6d10cb61b742f28ccd0a6e320c44e8d33167e3504424884f133e1f043fc8c870ae624e26a0c6c30da21bdc65f84130cee19fc1de893f0d72195c3204d3f8ae61b72172c6e50dce165c1f48b4507f223bc1a38d3b05ca24cc2838d3d8ae614ba172c26100fe0c1c17f866905c934ee07f8111126527160fa89c499f71bf449e8ccd190622746998287051e24fc33f8cbf1092213c4cf89b10f821fe4643893919f630b4693c3e90dcd191e32b864688630cac2184ccd9a4e333449c4d2792761b442ae86dd0c9624bc368839d10d624d469c865511aa24fc308867f0d82349c3ff8803108a207c39a4ccd927624bc36885671a721b7466688d49a73159c6754bc5927633345e24d3794ee1b9a587cb0f0dcd320e2bf8c829a531b9441c85f49a2b165c2d6852f020e22ea56cc64d0d8219fc56c4b758c9a2dd2641c6d10dba24bc32a893f190634a468a4d338aa21b4449786fd127a1b74325865b0caa235449f8ccb0c221b0433f85e71a6534d6308867f1a67349c4f986f28e73211453f84130d861f6432a86cd0a7a1ce45f34d318d9a1b72697c93d108a1f6432a86cd0aa2159c2b9893b167e24e427b8a7f0d8614f45f384130e73047c39c4afb86ce32541ca823907d22bea696c74b0ddd34ae2cb86fd127a32fc2d285ad127624e445d85030aba044c2974d29873a1b1c308865b11aa192c4358935125e349c3ff8803108a207c33f87349a4f2f8431388ef0472093c4828d2588162f0a641c64b1a4a24ec363865b11aa184437e8b3f0cfe1bcc424884d10021d5c6414d258ad61b4449b86fd127a3474240865b02ee23541058ccb0b5a22ea691c54b0a8a079c06581409a43) (ReplayFast.packedGroup 6 0x20ca613c28f06ce0f0402386571582281a5ecc28f06ce0f04023813d025e2b3c5c2cbb70e012a1e1b48a869187230c5c24a498d9a195c36e43bb94920eea5e2c323064e08da5b4c3f107a90a9615283b0939710444e54b3f96460e2c01189049647093c1ad80db07152be62908aa58d4218922cec59d0b9a17da52ec61318cd27a633f863687870d341a28b2f013a04cc1e14941826e1b5c2af89fc92772be4373493587f61b9a498c6d51549241638187a708bd22ee099817690db05e40ec817490d70c342fd85f7015a074c38a47938ebe1c523a4c30f061618da385c2450e111626127862c814f083c0ff809c814b0294053869885cb029c05185f882a32504093c70b05ca2464679815107922414497812711aa0fa42c488ef068e097c1c9839b1266009c0168a5d057a0bfc32b868c8b130fa4172891919e605441e4890507fa21ac61888ba83df26c43734151824e235432d812711aa24bc37e893d0f261624172891903de013409388d50e1624bc3a4886b11de2974482835504b208e437e893d0f2633cc3bf87f30716054407689390ba22cfc67d486b87d2049c46a83fd07f222ec482825b04c630ca3a4c12711aa24bc1f482c5068e23bc1fe83f9117630c448247478aba1b722c4cd55127a33cc172891912762cfc09485888e171b9c42087f9107a1f4441b88450fb2049c46a8cf3125e1bf449e87930e9224e46438d568d2b08841c346338a06157429741ef83de24ba2c4c6c50f161f64422853d0a8232fc352846b0cee0ec413886330c8624fa0f7cd3303de0fa437388430e3e33cc17289190f26316c3c981ef07d21b9c4218789106e1e2c17289190d8a33cc4358931126a162434a81f903ea22ec206840f120a23bc1aa8389070e03a40a4824110e6107464146958bca21043fc812711aa17dc6aa8b3e8b131e4c0f783e90dce20fc3ad88430e3e049c46a858919e60b9448c886b126224d42d2859b0b5224e434a85d116d2058a0f7c12711aa33cc1728919126e21b44358931126a07bc1a2834d013a070436286fd127a1e4c3a389390ba224ec59f81290e16206c412881d0fb2211438f89b10a7a32fc0b186e509fa19ec0fc85a9182d1c2e172891919e621b409388d50dfa1d1c49c85d1127604a449e879303de24dc1a68345013a07042c4886b126224d43a48851109226c4372859b0b521c2c34ac1f90be6351c34a4749824e23542e88d4b127e1b3469d47478dfa24f43c9812711aa07bc436893705ca2464362834d068a02740e0858919e621ac49889350b4a1b9441b8843107a20fc42088450e3e1f443ad87f9191a1d244f480ed0e8d27a60b28bff13d21bcc6138d4693d31bc42f786948e93049c46a81ef19e61bf449e886d126e169437288410ff2323441b88450f260b9448c86c5069a0d1404e81c110d624c449a87490dee1bd42e686830cf6351c5c98a110292116464b474999e60b9448c883710861e2c38f887302c21d1e4f4890483df0b94679812711aa1bf43a489390ba224ec0f7891902521b2c49e8b2310d624c449a85cf1a16104c20e844303da058c3a187470fb221143fb853d197e17e427e867b17251d2637e893d164633cc2d28bc5088607b45ec890501da1d22604c9b10dc92f6667989e90e9305943a486e4978b049c46a84131a16355a5bfc64d1a292c8e6998793824e235467985590aae24e42e8893a8b1333cc3c9892f0dfa24f42ac8793125e1bf449e85a50b1228163e889db907a1b922c4c32f13b60fa44978a05120a1bf449e87930b1233cc076886b126224d42d289ff18fa2ffc292893b09ea1a7422c86cf0ace1b9441b8841108a1fe45918c8d03da351c6048442940b049c46a8d570f2624bc4f48cf305ca24640948555140928fe2d28559147d276e4ed893b0d9e049c69c88d493b71e4c67982e5123204a42aa892f13b624144f48a05995627a427b8cf318fa34ca4f4c12711aa33cc06b80e71176103457f839506da33ba4edc55502520d5407689db17391e4e49c8cf5024e235449785d10f260fa4679893b0aae0b9448c81290bca0cbc59f8d0b0826110c0f681630e861d1c42287f7197e1a3c2fc4793824e235449785d11a761b3449f8d371a951c2e38f81628ba31b3c69d45898b1207bc2b3893a8b1307bc49d86cf024e33ac46a41ef99e627a4172891903de1a943658cf3024a33d40f885d117b2058a0f7c2e512321b2c67981250b121d0c3858add0f261f045bf816102c6035c0f881ef038e24f445d8ca70a7a24e427a8a0496ff33cc4f4c55719e91c2e172841f12311626172891919e61e2c20f8adc824f27a449f865505ca24646798b7f0a6e27a449f86cd125e1b7437e8b3f127a049c2b981f9127216943ee412785ca246467983cb125e27a449f86cd0dfa2dfc685841f083a21ac49a87150f6230dc093893d0dba15443658589126215cc49c85a51ac1049e172891919e60f2c49789e9127e1b3437e8b7f1a16107c20e893d0a6e2cfc36e855102521b2c4358931126a1e4c5e287c100aa049a13ac27504e61c2a5e2c5570f261e3c3c187c10ff2212c0b1853d197e07e427e867b1a8e2e4c2d485f4854b0a940b04bad83ce05025bfc93b13d224fc550c6cd17711626172892f13d224fc550893b0dfa33cc0a38b7f127211c42c44b7f925e27a449f8aa10d9a2f12550c92f0dfa)) (q (ReplayFast.packedGroup 6 0x34846d68d77073e24a26d6c6cf16f226246cfc5a51b2720146cc439f847213dc6bb839f131d35de12f826304b632cc6d64d218dfa253448d895109ee0e7e3088d990cfe1ffc4d589cd073e355a5ffc13b1b2215442bc856704be098c12d8bff1a4213dc659894f081a0ffc6bb88c8996716941f48cb29a430fa449389890b4a2534377840d07fe20dc42088c7024e21143fc86c503ea105c6904bff9b2625744418971124e26243f888fb0b4a030c1b6839501ae03f44638d9f06760ccc0fa83fd0dd2325c5e68bff103234dc41b845d08b21a842e98d9b1416351c38382cf0cc1364e27b8dad11fa00541b6839501ae31542d88d929b5b13dc6d6812706d20e5406b8daf9b3e31f26d6c5a509ee2b9464e83f3196732cc3744dab924a0f244874da992260f244944da7920603b45734da5808a01241614da38f122c626d0c981118a23e42e781f50b5a0ff440c4d9f8fa2367641e8d978b4a1b926c9c3fd15cd2e562068b949b2336444548d3b0d9a1b3c45788ab1b2621246ca867f197d364e6c888a91a761b34457813b047220046cc4d919b26226c44f86fd115a16946c886e5106e21146cb4d9b8d8a30dc39888278ba61bda28ac6e5107a200c3158515104d3666308864d0c4d365e3628ceb0d9a1b3c4578d6107422ed26cac8ad0dfa227a6c9c65b0da234ec45486dd1b2315442bc8567115a363c4554a7594ea0a72698c6c30b9e1f644228a97074629fa67fcaf107021ba2347c5cf0d1d04ee09d8cff1aaa22ac69885730af222a44568d8f8b9e1694347cd8d197e1a3c6944d8d98122122698c13b1aaa0cbc32d82bf04e2196c69888ab0d8635826c5c6c116e9362636185cf0b4a29fc50b884902a6267c6474d658d86260c46285cf0b5a285a09dcd650cb604ec6c3cd750db936162bc86dc8277359469d8cff0cb60cbc1628061057e09c409d86dd1a722a9c37e847f024e36141c98397081a10dc08c800f019627bc6b484171b0e1b144c48981118e16944e781f5106e210442287f91a4334842fd4d878d8604a46b38d870f1a260c62a89b1139d361e3618129082e347c6b34d85809209c435c823306da005425787f1177e1b0c6ac87e69b0725dc4b78ca512e533d61b98cf482771bf469d865b065e0b1403082bf195e360c09d8d39186236143f883731add36166b18373105a329400a4c31921e30c44894d839a760a1c69c8d6f1ac6243c65289129ac70f246b14d6f924e0f24488413b8dfa34ec03080490cb604ec228882d002a113c2518ca509e61fc42b3848c82771bf469d8d791afa360c48789130b4a30c448186c504e2159c09d828d122a35bc3724d839afa09c41e489251252169465289270ace04ec146892b1b031b946bfc6c11add04ee2858049053a027409d8a669afb24341e489229af31bf469d80490cb60a2c1478cf512ee25ec486896f1af20efc6aa8413084625cc5588d7b87de049a6bcc67f027a25cc65f88490dba267c2b989ff12dd33d65978cf49aef2b940934d758af21c026b9c4110735342e685891a99eb33d404e4d718b5a07d440c4d658d9a1b4435f86af065e196c15f82711ae2359448d4d718cb60cbc15f82710dfa2c3a6b4c9271ac724a46528924961f1b3c36686d10d7e2c3c49589271ab224a2587c6cd0d7e1abc1e48d631ad2263c58789129ac71b3c35f86af16f2358c6b7c67f1adb20dc6b5c9ab1aad35a636686bf0d5e173c6ac891507260fa41ff8a79024d349e4258cbe99ff0cbc32d82bf04e2154467f8cf30dba1afc36686cf1ac2154436e86cf07921b3435f86af1aca1bf4693883713562dd43668b790aae263a6b3c35d082e0ed26b2c9511a162c3e33f83931aae0fa45874d279ac6155c69389129ac72444693cd270725358644f88ab115e1bf44568d598cfe27c665f89f11aaf184432686369a9734ac37e894b113e34ce2aa894c9a5734ac69989830aae2602699c5590aaa2622695c8a9115a154c4554d0b920e0f2444f4d038dfa13ca67fc55114e133ee25084df09c22d842464cf582720efa679c89b12361bf449485590aae24942e8892699df196c665c069058932be32d8067058932ae5c9868f0cc1321e36b85cf1319320e0ef814298cf179c2f88cce8bdb20fc3ad8837108a193433f8a8d0bda1bca632c6fd11d1316e0b9802702ed2d964018b65071930ce46b83cd113d309e46b8bb7878e246a5b0c02b08d12ce62d88c8e95930dc422848338c8a309c321454380960f042a1847f140e0b041618005001e0d241364351851e195c36e855110662a845648351077a1ae41a9836f0c8a049c235847f0afe34ec5db82c104722ce446388931192231445b86c30b9e03b42d28d0296732ce45b0890f113230c6652891096c30fb45b0838d133620f45864b6181e603944544b39915a244c0728a9c86a3195c36e8b2d051e0cac6138645009611fc2bf82c105860d445034b2d851e195c3208b2d0d7215fc5034ac99066195c36e828f16720014005800f06e60f041de81e51592191c23f82c1058609b418e8b6095930a3c06a466b8b5a206206ac373077a0cac1e080d5184e19ac336443186e62b221a8c37106de10e4228843104c2023c1a84c278c3619b25ecc045051e195c59c86470c8a1ac435c861d07820ef461581e50656016c04e48338cae1b741478b3906ce0f045ec8c270a86) (ReplayFast.packedGroup 6 0x19fc6784a1f8b4a33fa3d9c8ab0bca34ec4548d2b1a611e6626284f280e701cc6ca80731aaa22ac361813b0cb61e6445485731a7629b4366889b115e19fc3268d6107422fda3ccc5cf0d8613dc2a98d9d0fa2277c5788a9701ae047c0a783e91562104c1d189ef1135053e1cd839504b6098c63140738cb601cc3688d8706f20a7c039839d079e1e643d9865b14da15e42a886d11a760d9c6aa814f07d210341ff843706a2049c1de8271143e2c3c4c0896d10fe26144628d650d86173c33f85ad0832106c50c84eb07c52c3e20683e9196616944c588c708da1ba4360867f15f620dc35089ab0c79287e4c4898311920e7e27b8afa829f196c03986d114da15e42a88d3b1aaa2f0c616823904b6098c12f814f06a2046406589ef1b22104c1cf8a1f131d0e7e6c485a51a02262a0a7cbc304b630b4368819f073e363c62a814d8d860532039cd55027601cc48d89270dfa1b0c6798929029a249469d86af0d9a24ac33f864d1b062ddc66440739aaa04ec32d80731a42053c5538127082e1bf46a58d3b0d5e0e4c21e82bf04e22c3a6a5cd4b130235942068aff07260dac6354d65918a260c0fa8d64829f355412d82631aee34ec6a5882d0dfa0db40a789829aef097c131825b04721abc3668d77072a36846d189f502261f941fe87ca9b4723e463583fd118936866d081010e9e26126d0c74f0fcd36462a885731b2135de1f483ff024e105c6bb4d919b42260a6bbc26304b608e437e8dad0e9e2de46a0cd3714fd348632d894b1b0e1abc36689511a4208e412d82631aee2042690c67f07260fa457bc64d199101ce3628d550cb6143c6a58073129a361c27b814d0d5e1b344a78d2107262bdc1f48afb1179348611c8d2095ef1b344a886af15ee0e4c09383e9059f105c6da40739aaa143c6a5813b0dfa01cc4c484f7059e23245f9c40d0ea72e5c4408a3700290b3e57d8ae507fa049c67088fc80e71b142d2814d12ba220c4b88d8f118e039c0fa8d41024e338455388fb0472096c13183fd0ea61fc43738ae7103234dc039806f00e2030c41b86a109f2174c6a38c170dea19841678bf29a8307d42d286c5082e273c5728a17106e210427c85d3108a1fe460c86f5191a16ac6a04d8f881a2e5c44087f1146f0dac51b4881821e22020a6c5cf0299360e11c825b04c635dc40a4cc5998a23e2680c2391b252e56203839495f7039c567c5b115cd2206131839a82a722e45cb8393072a096c64d414f84b6098c12f8b951059053627b814d02a6053c6808af08f4316b4449414d8aae16940a6439f910203f456f8c6a829b17dc3f987f50fb2267c54b814d191d0e062648468831f13dc36385cf1ab219fc13889e282770cbc1cf818f17b2196c53685790da234e409d825b1a7636946c8823907022b3c138832f17b2196c53685790aa21b4469c8d3b0f42287c4c18d591301287e6c985a50b62232462a8d488f430cbc6df898f1b1e262a1c0c9510c2219346cc88070e3a252c4a6894f09ee169463e80d715f5063e1cf8d910276063c368865b1b0d063e50f82390dfa36ec0c783810e9f33046cc418f84722a7411c8da3065e37143688d3b073a196c6d2812706de0ef413882b70516063c3a78dc1147a159c6c1474f918a10862d28d80831f19fc36081f50b5a0fec3748837108621143c48755176a1bcc1c681a5061a074c2e6835b031e10843a787a09b8b1b4469d865b1b4a08e44bb898301da368c54e812706de0ef4138828b1b8223246e1c5b11b01370620180a70885368e2098423176a049c6d188509b770cbc37e8dbf1b762f644c74dbf8da234ec5ec89849b771b4411c80ed0ab216946528dbb024e0dbc21183bd077e08ac147898b027a1f9c13088ff07f236f657386a51b7136ee65a8b189ab31b0c6ac4bd98cb61b4436e828f058611fc32180d517b136e638b838c9b4f15642e789ff1a03340454b4a1f8da234ec48789070dfa244c2ac85a50d1e34e4488439f9b2204ec11c839f1a161bf46d48a1f1b7235546b74d6388e2124a50fc13b1ac6287c1308d91073e342c37e8da904720f2467988ed07f21b9c421883d0f12200c6cc892b0d9a34ec6d585a501da369c352838c9ac736441cf8d0b0dfa196c09d823904b208bc1158dbb079223b41fc86e7107a200c6cc892b0d9a191469d84711ac536ee09d822b045e36441cf8d0b0dfa36a432d82391b7235bc36785d11b561694372883d1006366451689149b7314dc6188d3b0d9a245433f8d9913e632fa50fcd91073e342c37e8da9143e15442b985671b56363c6b74d639ac635ba50fcd91073e342c37e8da90cb636e46d585590b4a1a3c50f8d6e9b7336441cf8d0b0dfa36a432d832f1b4a34ec2e886ad1ade155c34785970b5a14bc296844f01fe22e41e488b69b67110c19680a69a07196c249848d00ce340a1cfc39f0276097c131825b0cb60cbc6d28d91047236cc37e85791022361c4a5850713ea1b346d883e912a2165c3778db78e9636626d9cdb30aa215cc2b3882d1296260c1b68b949b671b7435786ad0d9e36b46d98981124e2de43f88db113ea165c1f48d81074236d669b8bb49b67155c6d9882d12962e565ca8da09b6736c42cb85570d1d36c6297852d0202113a6d6c6cd130600544c78d7793ea2ffe6cc83e919810e7e09d8d910472196c2878bff0dba1afc36686cf1a96)))) (q (q (q (ReplayFast.packedGroup 6 0x26f61ba89bc83b71fec0ed4b23879a2c8a6b3c3f5161927fe2ac89fe95d70f1c575422986c608a239bc3610e6d211e1bb884699f733ec51e4d1b8d8a359a562c6d71589191e3668646938f103c4e34c878da2321a218c6d708612dde36b8b7699ff33fc4744ca198ae3282635c11318d530be0828c2e970725fc5c1493386d224ca41ac04b1a35132e26588349057012c41548238096208a239c04b08e5259e03e8966988b13e427d8711188935ee118829a988b1edc3e1846d1889258e1aa80ed12c60ec26bccadd0d4f1e543534d7781461c826b7c9cd0ffd35962608d618212098c1cb414590da05126acc2dd07c9352e4d18cd883631aa435781b09a730d1c6774cf78252155c67b4d21930e140c4c64d0b884a0f9411682e29a0b0dcc40b4d03829a33724fbc42306de0ef237cc9f70df133762f286fe96ab212c3794a078dae320a355c6590daa0a3c23886ab0c8a0d341a28a0688fb153c23e8548945b01845aa46ab851e19643558a2c9597173c2e68cdc8d571ae4355828f0cb22b2a680c3330d2533fe1e68916995f17943804a39901e212c5da4a078d7204fa216c7fb140d04fe597813f01390dfe1b7828b085a0ef2154ca7f12210a8e64183be829b32bc678837f054615442b98567121e053448842a399e232bc1bf88d10da233fc4878d3f0c963204360867f0546355c40689ab1002206c6cc82a90d250a8e15382a30d2628e46cc4cff99e232bc1bf88d119fe192c640867f0b4a36041538b0e99ff29b4657437f8da20f341bf88e70caa34fc470826d1542238a1bfc67f0d820f341bf89ab108a355c56c827108d619fc36086d10de632fc5da85c911c6104c2b38cf3877a1aec2a2437f8ffe20dc1bf8d9899e3051c0394cd984a63662659c34d00b60b12657c147189331240398c63922e0f24496437f86fe1b9a624cc4912060f2c4684c4987920f344694bd9847236623a3c6cf0e8d2dde285813d0a9d2dae1318c95004e0b120dec409032606f20f2c3c103ca0ef25a8c9ad0c692b5e1298ad71b312cb61b9814294570fe4129838c93c7341434848398a0e20cc35d83969067096c1318452901714c429784570b2e34b431247fb808e01241e047e987ea22f23cbc1f50b5a17ec41c86ee8a870afc01482c2879f0dc43f442418a0e032c299413b90161a4a039c54300e604ec4f18241079e0f243cb8d55124d1e5e1e4879704da36aa3cbcd3b0d9a2ac449543cf8a8601cc12089e3027635546b7826d121e34ec3668ab1122909b62ab814c8483150c4f1824104d90aee14783c084db1b4469d894b0ab21b440a68d391299090636889e30a8601cc09d865b14562cb42ac82410f2e053413683cf057609643fd8acb078225cc09e87c88ff72cb42ac86d11a760a3c69c8c6285770f3c32d8da50da20afc65782871af21fc422884a3089e1fea136c63d0cb61b443cb8da50ab216940a686e9079e20f43e8826d01da0aec292823908ae0afc65782871af21fc422884a30ff7159c681426d879e1b4432d890d15960a1c13687fb195e35e23cbc65b00c20b14161823904c20a3c2d2863d0dd220f440182bb1b32245215dc35716d509061a3834508720aec120863d87de0fcc47542bb868a0d342ac865b0da217940a683cf077a0efc0248287057618f409e897319e918f622884a3089e13cc24843cf86e20dcc6aa87f084831b4432d85590b4a1ba442087f9189a20dc42289ab029a01841ce829f191a0904360867f183630641e7835701da2dac57382390d420b04138863d008633621e7c863079e1e5c38a424180c2005c120891512220a3c23888328483169437488410ff232342ac8c4d107a1f446248837108a0d5c0768b6b15ce08e434e84fb0582306c60c828f111623fc38a82410e112cb632d86d11a76243c1f78b5106e6355436e89810dce20dc4228cbf0cee19fc596898495ef19fc57b4b518da22d4421c8cb296a31b4469d83bd051e1ecc4c24a2b8cb61b44515812706de1b4421183bd0cb6278c2a1807302762ddc2b3813f16a22f64659c7b31b7d2d46145834d057628f45a84bd98da20dbc3d9836f0da2108c1de828b051e012448a897b166202744658caf07f62bec11c86a516d52dde4f186d106de108c1de828f04e234ec2a1813b16ee1b440a68bd89907034c6414c638bca30c41f780ed160e2f663d9898a96ef26046ac898496d703b42d28db8959736941de82c300ce2cba4f1cacb0da2150c039865b13c63614368865b122622244bb898f06a2253c598812714da1b4469d89830ace262427b86c30aa20d5c1f780ed0dce2a7441b883d139a1f445b54acb8a8601cc6d486fd1a15278e039813b13c62b2c4894b3186de108c20183bf077a0a2c1438dc1068e0d3404e88f503be2c141714acb8cfe1ecc326836f1af633224f1c65b1b091ece360867f0c9a2dfc349841310360ef44d582711aad150e6ca80730f662cc4457828f0da234ec45485e5114e215432d8d550dba2f644558d2b0b9e13dc4f186770c822cb432186b90a860f041de8139063a02724f1c6c313c62eec35c8aca96631b4469d88a90bca1b04308867f1aaa22ac69584f7197e063c42483530e7d2c3e2d2869313f727ec3724a1f88e22dc459885448f6701cc44d88990bca04ec6aa88ab156222bc3668d3b0f6622a469587cd106e13dc50f4ab18c9a) (ReplayFast.packedGroup 6 0xaa447446d9923e235a337c67f1991187e0068b21069229f22f1c2ff0472189a293c2db08120f740c8800d14bd10ce16d840908662d7c00680070a1a26f435982a90a4e14a44a245278552102400682db07ba06440d48a5f12a510ce17e85270866102416d82a906ea272c2f182ff0472254c21186ff0b7606fc06b88e9122e264c4968d99134a2baa2f1c00d05b60aa4294c91f12a510ce17e8409001a2c841a480bb063a280c21945278812003416d82fd055202ec17f82390826264c23dc70517690aa636c800d06ea272c16d84090ae60aa435983df0d6e0bf469d85290456187c1f281e117de0c0c293847b0876104c5e045278caa20a4320447b801a001c28683751396187c2b982a90d660b6c20483df07ca078436c8d3b0a5208e423d866f0826178c37c852711ca238c4738a7f0e0b27cc6cc45278ae60034003850d06ea272c30f82a90d660b6c20483df07ca078417e86d91a7614a411c847b0cde178c37c8d85082613d42878527084629ec52685970b7e01940098cd10cba135c6b48447096e36a43618d1500461b9422f88370f4e211438285d50ded36a6493898b1b4b09e46c04a7b847206fc06b8d15131629ec5da4d1594f629fc5da898e94f721444248789100236646ca45278a4e253237cc5bb0c1919be05c8d148a4f104c4a7890712a219bc53f447b881215cc154837505b61acc1ef82fd0a4e003430f83e503c22fbc181852904561b6435b8d3b000e143420989cb09ea2f1427384c50026198c23d84930c92192c68a896714f6108c4a6894f0df2254253dc413164e29ec668c2391b4a334237cc5cf0cfe1be26d2cda5124e24444c58d990d8a0d543088d6e9b4b36944568913131e24a43088da902520d5467c4da594fe2144424884d0f1226c43ad86e50b2e06fc06b8a8d1b2b2454575892a99a3239447188e70b9e334268ac413149a2f0264dcb7f11cd11ee23d864108e52fbe2b980bb063a027405b80bf0a4e2f1624b848f0caa11ca294c4090db215cc15486b706ea0b6c35983df05fa0f940f0861f001a0bfc5e280bb013a02dc05f8d3f0caa11cc24785278a52149c0df4bc1920e235c4a88bb50cdf27cc5f1461f8a061574154443385b60034003850d081206ec46d85bf00250cae1aa8adc85fb0b6c00680070a1a10241ba808100fa004c526861f11b61b7c0f0883108662f1419582fd0cdd280e0f0809c8db31ab436c82a8939709744e542a985b60034003850d08120dd447a8013137a187c46d86df0826078435e86d11936365468a823904ba2c845f784570d9e1b343688d850552280c06b86fd11ae18b43ff8809108a1e245518aeb12352a8e5da8914855336146b485970a5e035c551862d0ffe2024422878917822bac154891297832f044944aa39b0a2a8a6cac1b5035e14ba64dc31d193535a66b48d858ca619344734aa391ca238c473862d13e62a8a6b4c6e5107a200c3164d1585b610241ba800d178a0bfc64dc91f08652fbe29681b30a6123d623085bf0a590a4e115823105262a7c47a4b6f88ca04442984adb882e2dba258c4a709612a064d886e894130da41ca495f894e2822286c409032a1b844af8a80850703b428f41b181ba2e9a0cec33d066a2eba0a9c7070eba0a0a0a0c19f028224944fa81131b2a0e5435d8c4b006e14c42b9892c8283067c5cb8d95047206741ca8153021e041464d88d31b0a226c116822f045636ac56d81411b4a194c47683390a1e06c42098bef07ca065468a892b0a1a1b34496450d8d7a143468a892b153224b25f7c5e50a1e1aa45f741b18bca143c0d88bef9ad216945f786e49b7710941ee4dab833e2e5c0ce839502a6234c6ca810f1b0a23b40828dab113536b633f8bd09b57246432980d71b4a15641f985a519861a845734da5925232ae37e892c833b067c5cb8d9506d20e446258265005e098c6558929042606fc0db85b7033a026404781e11b470d3c2214cab925a067c5cb8d951896098c13288ed06d224641f98cab0cea36864958aa1124d36561cd839306d6326a6c8c24b0eed312e1b58c4a9b1f1bdc18c86f29b1307e402a816285c31b7c21282e107bd361e1fc82531b0d236e36f88da97b716fc2dc8bda9b0f1c5c58c4d8581fa097440a4d8385b20bfa602c6e1032a0f825f7c83d107e200c3ad8bef0d2619dc6024cab8c22234c476864f19851b8e61584af095a1b8a58fc3750c3a096458f4be58c9e1844364827915d62f9431c4c1184e23042614c06302dd140660e850096bb1b145ae418f8aa6063a2f6c6c10bd900c62338030959711245654adf801a2b7a542c00d150926e61e389b88e6f037439b43518daa0d4260bc4e109ca190a33ac5a50dd220dc4228cbf0aa61f6427b86c30b9e14e442087f914fe0c6454b81cf09ba00fc2fb85f501561c543d8867f08dd19ce33984a70ce9140626d85008e6b307c39a4b5d983e305a50fc4d7195528363698a1e8d2f1a5c50642a587960a9252cc3cb16b921ae614886a806300c452c4d318aa634c206ac6d501a9351e26e8d469727135c5c94ccd89b6333213ac04104e934363658d0c99f31b1467c47a5807e1e924fcc6c113f126de26d89b697771b0c5dd4baf89b62eba529ca3d14a5258e1e489629597136c5654cf5801633d2583c553160d2416223890495bf003c56f48f5880623d25a3c85b168d)) (q (ReplayFast.packedGroup 6 0x28a40808b770ca625bc6958c8493d30a7c1ce8a3d13d12a8e1b48ad4947b1b14328867f04f228f447b83390d2635ac40d4a3d84f228f41f486fd12ee12a425584a115460e4c1ca868b020203f46c0896f0b4e230a551c3e9095212ac250836906d60db449b868b07ea31ec1cd88c3079630ba51ec39d13e20a7c270809b09ca2a8c35c836906d60db449b82990f9219244bd8a3d18f623dc1e5840b0d16229c55fc10907352a8e1ce829f13d228f447b840b0726297e11c874e947b19fc3288339199127c635f86cd0da21b3c4bd892312e619fc13c89490dfa27c44bb4a0392461b142b3857312e625bc0948da693d325ec2f1c6550bc5270e2b38972846308c414c49bd8dae2afa4d2c2790611259e130802d060d236e12f839a8f030d7456d46d982263522345c25d04ca1f2230fc5cf14fe34d42fb45e389c2026c27286cd0c7e305c30e82988a53093c1e382ae8a1b138404984df0ae6123451e846500d510be1e38b4087c7115c24842fd80d228f214ec4e10136139435c836706d618fc14e42938a8e25ca0e8c3c71385073e66c864d17a102ee32a8b7080470a4c20480bb004609745e1419d839e057a095c6930cfe264a011c40905b602ec00682fd004610bc253868b02560674197861f03a21b62182cdad1b3107464a88a5f120d067620482db05fa02ec0ce841316be1aa41ba82ff04560ef20cec40905fa0b6c05d842f0c3e008c253800d0d1604ac0ce825d060a0bfa0cec1d103390c161978b7f12a10746204823905fe0744286412b884604aa05dc023094e0aa4204800d000e0b6c17e800f0176247c18182ff16ae131412e868b0256293410780c1037e019408d412b85b6102417e800d123e0bfc1158db28177008c204800d05b60bf41f1812b0a5202ec2f182590c3e0c140c88a028bc70f8c46b45299642235a095c3e308120b6c17e83dd032204aa286c32f19350f8e204837517320f8a23dc5a518110f8e00682db05fa074414f8d8512a2246c6cc861104f21b243ff89ab13d104ae30f88d68047102417e82db001a001c286801311b6064430f89bd0826008c46b891f02560bfc473823908f5008e1ba802304ba10241c9402385fa0b6c006865300460746204823905fe247c12789068047102400680070a1a26f420980230526067623d895080470034003850d0026102417e82db137a104c32e82a9123e04ac2118a4d004606741e38917121e245437e82790842244a0cec47b1255008e107809f004636642f1862d12f224ac48a898512ca222c351869b08ba1164294878d0eca20744248a5907c61bdc457819d03a2263a011c7ff108a2a8c40487890ffe354c49580231b290ece12789148757194c128845d0c590c261d9869f07550a4e095895302561b345c241d180ca259a095c2a905fa0b6c00680070a1a1024007891f05fe0974184812b084627944de811b16ae06fa095c7050f0231940e882db05fa102400682a9123e0bfc12e87810bca0c2411c8293122e087c3d3892d136a0d544c38969111e25f43bf87870f0a266c32986c5108a1c644d1883d18a6300c31686e50a2611742cb859f037630543e1817b0fd61c44399812d02562d742ed833d0dee0e9c39c47a7878e24b2149c6fd0f01074616d82fd08120034003850d0e0a247c17f825d0f020c2414983030c3a035c0df8b57002626f43318a4d013e3194209840903a20e0448b41d19956008e1aa83c70ca6035c0df859705fe08e43728529107a1e3440e88491006311c31685e3088e008c34d89a5075e031437b81d104e91e06184800d05b6102417e891f06060a4c30e86ff088620a41c046f98d8a35ba1c0c6cd17610c26204800d000e143416d891f0e0a0bf417f825d04720aa4181838105260dd430e821f03da084c10580a7041e1e640358309084a0cb45af89bd07ba19dc35484b50df2320c1e287808df314dc3d386f913211e9e17f82390f4e238446888951a062ba23d3c2ff04721e9c42988a91142194c2d28b0f0dca20dc41e88451006300c2f1819d0d361bca3d3cb3f0f4e245a59fc3cd15d21e9c4c34ae981da16942ac86e5108620f43c487d115d11e066958b8717821e044708895194a238a3c0cb3f079a1e0259fc8ab1152194c2d2868f161d1e063c0895910fe24944c0865306aa32fc42888490f12200459f862c8f0303b4652878112ba014c5db4bc19a5623944c18929115a262407683c702522bac4ecc9d902bd2ede2d28ca5181225c449387450c312e1e6188898963f20f435188030c4d20162cb880494fb2edc4834a7b8da227da52fc6531b5a2f8a501c4cd037526ce27b81290a7d2696351869b075925164d5884515b2301c2358b58863f0c7c33647a78ace2e1a37ccc730caa1912293c6d1156910ce07688b087c70bfc11c86990566139c4d942a985fa10240068375139610cc38285270df20aa4209896912fa223c48b865312a6108c526892d013e083c36283c706aa2e8c294878d1092218443986f70dea074433d83e30e261fbc3d386e5108620f43c4880315d6162401180c504e91e9e0e8897d12d2165c2c181bf0f86041c2d488b10252176a294c99913622bac37280d70b2e06fa293c00d05b60aa429482a908122d7c00680070a1a0b6c35983dd137a25140d4852712a50bf600680070a1a102404082fd13791c161448b1e8df3) (ReplayFast.packedGroup 6 0x235c45988d5119e0dbc53d84230ff60a5c05387be89bf1b0426f84ab11ce1b0c2fccd55131502e605c80bf0585137e32a86bf0db912ae03584ab06f22a4c36184df0a1e3484362892d12a60f3434d869f0ca617e465d80d701ca189c1f783f9119a200c0a8890112b620f421180230dca2d342cb8b83010206f440b84670a651a2e38b838689570f3414f86c30d820de434d868b076636142fc84ab100a189a345caa10d151b8e1f78cba8d171b0c26f86c10d7e262c32a8d3e8c8f10ec1df44df8d82137c323898489bf137c32386c315422602323c0ed079a17e634d869f049e194c4d3838a89fb1b0c36086bf12a22ee44a644df89be261a270c69b09c113960f6815e89c7194c31344e18ca62f8226fc0ed0d8a24b44a9869d09be0fa41f783fb07f2054446689010846256c5a68b8309c61384272806b0102008c10985bd037e06ec0668191102e000c52244e18d8a24b427180ed0d3a1384272c991140a31f2270c06b08462d344ad8b830102008c10985bd037e06ec0668817000600cc01384e089c701ac2118b4d12b62e0c04080230b2e16944c88213037e06ec0668191102e000c0198027148a138617f830707b61314060883089bf1a7c1e68a9b1739135623184ef091912ae06b80ed0843262c319898487c70dbc1e042fd8cae1b3450041f789d607da167c7110f6d0a761058a608137098c55f406b92fe25244ee806b0f92138426f867f11be25cc65f88490cb6200404d896f0ae6123422b814d8c221934312409b80d619fc46f8973197e213c3fc87c11092267c3e484df09ee154c2d28cb10a3a229c22b8a3280d71f244bd86cd0cae1b744e189490f92195c36686fd12ee1b7403586e50b4a15cc4b7406b8f92252432b84e50d9a138431f86fd12ee173c34589230d8a1b742a886b90d62183c323828900d60fa44aa8879013612ac41b8841108a1fe437b8cbf1b1e104c20f84170cf624dc4f883df121a0b8c1aa8347139a110c27e81ed172617e2035c7c91292255443c84e109aa138c272814d053a2434035897b0d16191c36686570c7e248c13886b706aa1b7437e85510d8a1b9c4bb8837108621043c587890ff21e0443083b1134227041c389370826047c062802111ee0914200854f0e0e0d1c2218973186e07b42e78bf480d70a74486864d0c2201ac43c84d50dce1b0433f874f0cde20dc65e8253135621140568749180e2ed40e9877a853b252414e86cd0da225ec4918a5f059e2a9c49b429d8f92138426f84e5053a08e452f897b0c8e195c31f82b70c1e1b9c41e880307c618aa14ec7c90cb61f244a48aa7126e138427286e7106e211417e86b9053a0d9c31f82bf124625ec197841716fd0bf64a486fd12ee1b741cb82fd14fe270a17ec7c912922a9c49b887d0826105c49189ef079e0d9c5e180cb087a2dac371414d93f225ec33f86c1029a25243a786e7047220dc55389ab108a24dc6ab8bb5082e09c420989230da2337a0a6c14d13f236d44bd414d9292277421083a11246053445389e905fa25ca210c9f912f6252421088a7029a2772210c9490842277637e89768843138427182fd12e62774210896e85fb1f2433a896f0aee196c17e49f98f92252427084e50d16191c3668657124618fc35886b90dba1bf43738977106e211446f89731a6229fc4b78413082e24dc4f885771afa229a4f8c7c9095633841ff8ce307bd237e6aa87c980d6237a345c06b11be0a3c32b8c1680d701ac4bf45e395da0ec2286cd0b07c112a613c8b7489430ef450383ba885f082c2214293820a30b2035c29312f60a7c03585e2852701ac491868b121a0a4c63c842e852712a440d876312921284345890d00d6248c1e38c7b02a2100c13c86c90ca21f244bb835512aa21e420e841f05260ec467c878f0c2e212c60385cd17262a32149c41312921f244bb868b121a01ac49184e109c6047c28688a7140604a4149450d8d1624340358923078e12841058443065e0ac4026857f02ed12a633f806b124609e436487c912ee1a2c4868355078e1384271878b108a0ec465f811f12e6151c2b58a03114d01ae4f8868b121a01ac4f488a7079a138427189dd12de024e1278ae880d725cc25489f113f2165c250868b121a0a7c04984df15b61434329824f0caa28f44bd8b41178a14d4088806a968318442e784570c522cfe3ff8b1f908a301a286c50d19f52b6e254829f0db6143451ec9f113f216944b749f993e212a445385cf0aae1a2c48683cd0da21394329824f0d1e1b944fc8843107a25ec3b588030caa2fe24f8c9770f931bf44a444a98afe1b44250868b121a12a41f483ef12920544105842314e629ec1b78443025e0cbc3d9897b052a1f2449ac10300be05e2254c6d10d16243436e824f0e9e19544bd44a18d16243425484ab0942230c1fd89490dfa25dc2e285ad0dd2210c41e8789100624d41e683c7114e248c36889e912e6093c4f886750ca618b406b896f08ae15dc29a49f1960e25bc2bb86dd0c962bf41c649e989c2138c2b58b52926b1a2c48684a1095212ac46183fb0ca6093c54d8935163e0e1a345c94913d2102c34549e9947a27a4491836713e2138427288f70672194c3d98cc312f6183c32a863e947b27a4491829f07d22f0c61680330d1623dc1f9826902a208ac53d468b93d2248c6168bc30dfa25dc27084e30d16))) (q (q (ReplayFast.packedGroup 6 0x13dc26c84dd09b62eea60bc36f077a2e641ee86df182e338a61fcc41187d37363518a58844b08941404dcb888e11343124dc98faa0e3a3e2c0550f89330666086df0021359601382bc94671b5c1e78a3288d311a42474b8b8da62e2a552caa50a4504d609a8176984f196c67580690d5e208c6b24a7d984e29f44684dc780c605e26e2c26504ba205a6e0c25f1a6136fe224844d0c690c1612583049b6b28f44744ad38daa2b4a6d9cdb304be096c13187ca9b67233c132825d0fc130463c588450f02304437a4dad973e23326d5c9011b5623324f0c9e1152935be0758d6e9b57008c5cf40bf817e1b925ebc5c717ae05826d4ca3707360e54131825f06da1f2a6cac3670c3535f622684470c5535ee61788929ae70c5431b42e585ca058a6b7c05302c935ae27d89cc99f304a467c4d6988b214926b1c5a309d217ea6a9c657051e0afa69ac6f50ba6351a25ec4bd0c5934c60828d7293831c5c4e04d218b8e1ebc2374d0986da03e41cb4a75953627020eec1dd0bc102e6034865b15ea125423080b8817f20f440187d11a12147205cc4f3012202fc53a80b89a3b35544884d179aaa231a07ac0f519cd2afe51b8a29105a2eb455f4a0784e2281a0e7c67f039d34561a08d829a17194c372874b0b11119e3ea89a085530aa420486bb0d661414283845307be119c16e800883c30f7c0f083e49a0b04246324cfb9542254267ccd1f10e52e9e6a386f481c303845d341e183c2066a67ac1091815334632a8ac099830ddc0c98d5900212e560828369172932ae13c8b72993709e43c04a6b84ba29aa63cc4c1006e124a314c2510c51319612e881098c303cc4d04a4d82062932167c2cf08dd0ca6322863f04560ca2314c45d0c51305e16c8d7a90670d9c0348c17021a05d41cb8d61008e096c419844f0a6130c62a98986982f03e45fac12f02e92fbe085881697a3063c4a6411d801e04724a4c137129108de1638236970b06445c24bc98b5a2a025e0c6110c9e2f822ccc5cd0b312ee612d826300292ece0818bb2976f1c1c3ae827e976703dc00a4bb184b6098c4084bad84b6098c416483b84b6098c3f8420988a620ea0fec1fd04112e763428bae87c70dbc1f18bc9077d2e661b783df077a2e1e1908d7a88971124225895d0b9e14e25c2c1fd036d2dfe01f80430a812b6e0228ada967b002c0c98b3d01392dde13280149677169c0798b3a8f6b1ed43b04b758b9e345a5b5c4d917652d8e01f80430b8e220a5afc07f10592cc60838b3096a703e40848816969b238c33a88e0966303dc081882c947b096c13188168c3728dc1ca861b0725277600789dc9477040408a8c2a8c3700cc40b44ab8c3612ac360899287870a3c1e182c289fb0fec46644ab8956186c458889109fa1afc36286c3125a263409b8a3d0aca086451d817700ca237a51ec61b0dfd28ee44883bf0776269c14b8c5b0c8f0854101809c8c3713f425586bf0c3628ec51e8a850ad61bf409b89490096291409386dd1aaa12040bb8175042a080c21f843b0c8e110406b809d07760dcc190802d00660bfc5a6461b8956186c5508b308c37186c27e4b4d92ee2a7230dcaa10c35291609b8a728c37291430d4b418d86262230dc6bf0dba292432586c311c6330430d4a458956291453783ef07f2049c53d836f009224c410a88f70d8623ea598c57f14892cbe0b98179026a018c04e420984120272588c10301ee205a02cc05902f12b260328ac895b7019404e4ac9841205e2542c6c10d8a24aa537c6c50d86249a27ec4fd12a5293607b8810948b1b0c4554a3d8d821b0c4c54a3b8d8222ba519c9a716c6205a503c239065e0afa415c64910561902418c379106124e61f7893892b7256c02489f69407263436389928a871ae414786450a860dca23bc52f08ee14ca47ac5030ab623d21b9c373159127e60088009002600524f8c4b313df0044009844e93d3004400980090fcd186e34d861a88cf16fc23349e58196045a4eec2950859270e23285349377044429949a786e234124bfc04700920eea4bdc0d708ae165c29a497784a6093c467497386ee0052035cbad0a89008e03580228d5701ac355496f80d628ea154c06b055125ae0358dc0878701ac1e1495b80d62cc24aac06b19e904fe035813e929301ac68e40a780d6029a498c06b12611efe03587be801301ac004401180d6004249bc06b12d5248e0358a44923f01ac542490d80d6247a009c06b002523de03589e491bf01ac59748a780d629ba0edc06b03b521f60358b1090f301ac4dd484f80d6293204ec06b013920c6630815088c701842318d628f93246c365894c8c37093c31344df87f223c2233c11108ce14d226ac3fb117912ae36284df125a1b044c984ab11d21b0c4c686bf09aa137c37f45dd9a061f3a26ac28f0cb2158464c84710bba191430d861d1706135440b469f8a5a00d429744df8d8a1a7c26f86c3124e157449280ed0ac624a434e8dae8d3f137c2a884ab0d861b0434f88e7131615742b18985131e03b403586c10d3a1afc2d28ae707f60fbc4a888cb02a20dbc3fd8b308d3f137c2bc87c90d3e0a3c26f856701da137c2a886c30d3a26242d28ae7129a0fbc402ca7b02a11f2634f84df0cae1b0c35f8d3f0ace260234fc06b09be154425586c30d3a1afc47188e50aba238407685a515ce0fa41fd83ef07f2) (ReplayFast.packedGroup 6 0x2f02111c3d507a605f40bf8b808443262c4c789151196031e53f83fb1792212205cc2fd0aee29c405c40219b9200841e983d50dea197c11180c7171903166e48021082e29943c083d30dea03141108b8e82cf059c0658cd688c3119423089ee8f5b2d141fa88b689671844528401388be0b5c3ba87ac802312cc00980090022113c229852c897f0bc425f862c8c7732e4351893a8a4f15ac29386bb158909de34082770c7531f619e82b094fb20c41278379053e31f4714889f14fa1b443a78cd112a131f6497835710620f3465d4c6587f229d25e9c36717a52d4625586110c9e2d445f147f78fee27aa528ca51071931166b48e1c94d322f41fa8a9092ff0dac53447dd952222f2113c5a50d8a173c27b89e102521f74417841f083a07e43f187db0e621e544cf8c7d01d6089a41cccf11926235a203c4071179099e1ca8267072520ce0fa897e90171c04419891b188a35b44a58577021a21c4373883718ca26ac500864b1a0a254430884a9101620e446b48339ada252c2bb88331a610cd619e8335141535b62878a5d1a63235c6228d0512a21b043a78af70cfe1b9c1508d6c98cb1b344a886ad0d5e15f4632883d100604341cb85310472115c308862a98cb1b9c622c3e91c6a28a4622892f07ea22f4698826518c938d647883fd1c2e2e5445e4d058d9a3342622c369080a0e541c98a291a092f361fe86ee952316c454880e70ab216c429281f50dd2210c3aa81a7003e2a043fa85fb107a2f3459c84b9188a254a719c7ab0f8d311640186a1129a2034437894712862a846aa89511b0a235c61a8c449c63008c44b4e2f8da6140c35e836b1b6138b641b86e69c57173c2a0479d8ca6332211bc35d0f3a1e541d683d304e208da423c023010201f403f884f0412211c49bcc05126d073620d83d5039a1bda6f7c6791bdd389e16e890d060536ee20480a705b236ea28fc99f1002147c35084e29c3b039c67b4b658dce2a6c5b2883c9b9310641e983130de930ce1fc8dc90dcd099e11c82671866254c69d86cd0e9e2542619c2671c3a241c26f8e1d120e00cc12c881101fe1352067c0cd019e3562133c8d71c3a241c019823904ce09ac7138107004630cc714c92f06ae20c465d4e27920e035c26a86e7153620f4712c38d1006388e35184e29c3b387446b80330202204412e8239045608bc4788bcb022622f41fe86e711ae194c41e883f10061d6c6cc869312a219dc1c089529c4315746894e1f83ea16b4198c3f10dda210c3aa877917521ca4164833105d938760808bb0838b0ce40e24cf3935621146c58ad9176a301c138846b0826172467949c993561e2c33f865104f2272270dc3550a992a2e1b38a8a828b05140ba4e198496235a70bc8f107e624ba70ac1d90285384e10b86470e0138461478ad30d721912018c40900fe00e401882dd05fd36a61738da89c1f097c64a4e0d8aae057a3eacb030faa1f3a705c5bf0b7227e24ecc9d913411c2e12b870a999b11646664e09889a1ef409187b108de171a6e6c4e70d2135a63a2899f1673039c59c45a38b4635a24cbc65309c237345f0435f86ce265a155c4f90a3d0716329824b055506760e2819c844f35741af82270e7d381e4b88e0693b304a44ec4a8b827a2a2a703c95d1106282a113c69b044e0ec23a9c75311c91cee2cf873a86c70d8c16683d29bf71b7c6fd4c5d98ba11343124d598dbe356267ec35719fa1f3a702c02311d9380e01187e698bb167c62e4e018016000c41049eb8aae27aa6ffc369080a27d46e2839293c3173c4f049f18d3e14b423089f09bfb23fc0118c290fcd347e35b861d1b61343658680e51b912a560be85d3152a2da24f0cd1f15ba27846864df586ce37d26fdc66907c937e608a8101102d37de2cf84f915cd37d64fa861a9be7094c49d4c1786de305c1df4b5b96b606da6f8c115020200526f7c6170c6937b636789fc98231b146084c179906305a67cc4ab19f1379e6f3852e9bd704440df4de981fe044400a49bb84d600dc4dd4db18d3e36c26f3c52d0d3e03fc2274de586d2101c56a4da9882236a26f1c39b07260dac6354bef81f62fba4e1c10b13853786356852e9bbf00dc2274ddd908a363a02cc10b00b1376e07f8111104137662df85b91851375e08a81011041374e3688dd29b9f104c33b8bf69b4f010c02086388dab064c1ec811b00662a7a15dc6d5057535e60c987e69983239c51b8c70875f2c446e741c9908a1e2c0e681c9152a0eba39dc4f90e752a9622c8aa4988b13dc62247c589ae1f12182c33906090f0e36a83c299571b246554b3b8aa62cea5bac55316e9277636a89dc95e719645794a458dae2912622c69d1889309e3658d78962f166c58b47c5807a1f12182c64f060925fe1fd866a8f7f25fc3df4ba3883a2e8a52ec57f184d27061fc89c0889b113452e4b3d88122cf2361c6c31b4d32ae3278caa96eb1b0c5ba49dd86e227722a1c6af0a852bce2b48af288c7196423144a98d8212a24b1c4ab12c52dae0218b6a8f7315d43dc4a6b880a29aa614c409198105062068140939708546144873895621ca430c4ab10c1236e20588da9047208c69f432186d6272a118c3210461312e1b38c4a80c7018c15e4dd58d42148a6e9c6d5132537461ad83889b9f06fc03f8816956b1b5c55a4c438ebe09fa620c77f09ee15546214bbb92e2)) (q (ReplayFast.packedGroup 6 0x2e020b3c99311ce0a4c49583cb028e0bbc47f80b5130a0624446873b033e039c3938879131e0c6c19882390d9e2a9c1c9839b127e1aec0b381ae94fb156464f473b94fa232a18dc8e7052624ac1e58147016a26140c481ed12f22234445819f0e4e21e44c783310d9e159c36e864b06351c9e0c480910132302c10e42ef85de134e4c784159816264a198c5e513162fac5638e1c85df239c17788af0496361405a8985052624ac1e5818903da25e4445831b8b4a15643728843107a210438f87d1100631fc3fc8d6f0362138c22c859908990bbe0c480b5130a239c10588cb0432263c19c8293030224aa05ac88d13ea02d41cd83950d760dac6ef8330816b0bbc47389f5016a035c08a8113021a1f9c46588af06d62e6c1c988ff045a0f7c49f821f12f22594445831a831302d44bc89651116062417788e7082a087c1b58b9b072a0e4c56a88ff01ae043411688cb115e0f7c18d893e882b27d444687e7022a0e6c1ca8ddf0d760cc6298857313250bbe4fa8a370fce098c171c115073506264c284430312264c19782931256302c4c7818111ce0d1c47f83fd03af19d42fc41818b621b9441f875b107a200c41b8845108225e44b2888b0ca60eac61a8b0f17fa1a6434184eb09d2366c5d787070f52060439d4189930a110c1978293125625e44b2888b1196264c6058b65172e263c11c8ac50b4a23fc3728837108620f441f8841108a1de4401875b0256239c6c28c6f075630d43168b0f0d32116434184eb1b362ebc393876f0e0e1ea439d807503120b5c177412b910228dc3f340b5852624ac44686b507260e54019812b127e02d4221832f03ae0b8c4738a3704be25bc3f388ff019a032c1f881eb0b9229e2171c1d7127e1ad41c983950066035c4bc896511160b8c4fa810d158a1f9c45788ff043e0c6e5c681dc85c7075c49f86b5072a0e4c35486b3130a0a4c495835d0066035c11c897912ca222c4e785b107ea20dc3cd82e314522b143f388ff043e364419881a1082e0f52171c985033e035c4578119019606bc0eecc9f132506be1fa81f5035d075e49f86b5072a035c1c98239052624ac4bc89651116232c6388ad5020a087c12e825b130a22bc47f88e707960fcc63b8837108620f43cd871f0fa206cc20a81dd131e07e40f88559192e169438a81b108ba1c2205ac6b5072a0a4c0b381ed025624fc1c9803301ae08e4495897912ca222c0eb8ac50fce23fc10f825b11ce02d41f986e7106e210c3cd871f03ba0f2c4c988af1a22295c08688cb05c6263a0eec3f301ae0a4c495897912ca222c20a81b3131e07744578105021a232c171c9850b4e0cc20eec293125625e44b2888b171a232c56a89850ab235bc30c41d78d6a0e54149816701ae003c07c89f518e222bc4c283f503da1aa435981b3131e06be2ac85a7160e20644c585c90a9e152441a899282571ad41ca83930dbe04ac00780f913ea2e5c06680cb18e20f740d78443115e261436f86e10d521acc44681d705b2334443c81dd0a9e152441a86fe83af0b8c0488099043a06ce37e8992835f0bcc18d82e282571b8448f86b507260e5401980d704722b143f3825b045a0f7466b88af03ae2b540d481af03662614221832f1b0a19cc095845709a6139c2778699131e11ec40e412b8c5a325c401898f103e1bf409541d78336026404781d71b45335e35a8393072a00cc3f3822d07ba096c56286e1020a066c04c808f0406368a65dc98b131e2fac0fa8cba99a3262c44681ed10f2263c5f58cbb8b4e1fde3e887f698ef097447f8bd387e61b9a149c29313252f0608a87e6971b092c70f429392a2302c4c78c77130a0d9c5e08395171a232c6608293053e22bc6c2855919092e3663b898506ce2f041c986d1197628a45628b8d11fe2f4c1fe8137197132ee0cf8c7706ce2f041c9839500661b4408c80cb077e0f045e98a7308260ae41af893f0dba23fc1f98d410ace262a63bc36717820e4c1ca803301ae08e4368897912ca222c56a89f5021a232c56287e7115e23fc10f8a370456239c4a88c9f13ee387c49f4bc19782263c605c6fd12a12f061f485e5178226144a883ff081a102c49f88cb11fe31dc32f883d0fa2302c5384cb98cea262a63bc9651116239c65c8a6d0c96273c19c8ca919921a0c41b867b0f36211463b8b9308362a5265cc5e50cbe20f43e88c0b8afe159c5f588ae97831b4469d88e712a20ffc206840b127e232c5e088fe9793017c3f34bc18b5a1b444bc896511160ce432f8837107a20fc42288030eb634fc32586990d2613ac27486830cf62f842708c1b175e282c35081830b0d2e366b0825b0fcd2e061cd81090fcd2d961cd839306d631c2562c26504ba1f9a53ecb97173631c460587e693ab0f544ea86e694a306546fe4a4d80fe37aa4f7c4091b7606ea48fc6e10dbe27a23cec8e7123e24aa395c6e91bba20da00ec86f1286091c19c83f90dce1ddc421883d0ef2200c176865316ca1e746018c35097e29f4654801d0d060f4405082d70ee21dcc384872b01be01d23ebc53d0a72048c167459181b63742195c83109be008c5268409004606fc0dc807f03262042152c1231a41078e2c881e2803304a4076835509561f343eb878b0f121c7c19583b1071605840af819d062a0a9400c8d76916f12ac1ab89cc8263142c098854a8cbf16b45e644659a5a) (ReplayFast.packedGroup 6 0x2e1c097820b155d0a4e0ef892b015e25441f182931971077e057895113260f8c2d28099122a0d540ef83c711ce0f9c46580f31b7208e42308d3911fd11862d28099122a0d54057895107c60f9c46580f30e2e28aa1f3c099122a02bc4a883e303be0f1c47383e719710f8e04c8915111a0fa41fd83ef07f2232c49f88ff04162c540dc884f0322248c22141df813224541aa85a512a2264c05781df08c2232c24086e90cea20dc4c5879b0f1a1a2c105856b02e6047c532893f080606e41f181be8903169454044618e2e26820efc71718c105d625d89850aa6118445781df1326154405785e516f2262c04c89151aaa1b7447383c7125604dc4a4848102e912ee23088af0aa2264c057888d0a6a270c319852f13a21aec35684530dba12240bc814512a2191c21d829185220ef2230c993015e15642ab842083bf25442a88993015e17942308099122a223420a83e907f60fbc1fc88cb127e23fc1058ac9109e05cc22181b903be248a230c65b00d229c46aa817908e6051410a800514a5105604c891511ce36141d9863a87cf082c034856902f10f8e0bd8099122a0e1412983b306fa23fc473807f01020a74528841307aa24fa1a2c2611a29091e38a8247141507ce20481f282d7191c0b58a408527223436b81371396296c520864712aa05bc02e87e6815f02bc4c942478e16300a0ebc569165502be057898505260c6c0eb811d930a026448a831b0b4a035c473811d127e0d5c58188430f120d1208ec8e70132245418d89850b4a035c08e82ef11fe091c37788430f120e341aa8b0712562544522898a823b261404c831b119619d408e88e713162de41f3892b026e0f8a1f3c099122a0f1c70d4345813224541d9838c8663169404c891515ce1a941d98db88637026448a83ef07f20fec49f88ff11960bbe07b81031c050a4e0578985115e03ec110c099122a2ba465283b31316355447340af81ae026448a80af127e0d5c4c98293044203ec142ca9b071108864c980af127e035c04c8915020e232c1108d6710861e2469d8285163108864c985e50132374c367892b082e0882149c09907de2452142c3b311cd03ee4578099050a2452057c0fb115e026448a8993015e0a161e6807311cd02be4c982851256374c04c8915015e23fc1fc80fb115e035c4a88a73023e032c14984031196045c0fa85ad006a2a0471087451c1a262a149cdd3132629cc0658a7b08460dbc14987e7022200d45578e2119c6320c58242939ba629cc06584230132001c1e781171732305c47a891e850b026448a80af11fe0fe407d88af01ae0f24131ca9b134103ee08580fb0fce0dd408380af01ae1794446826312560a144a889931ba6108c2bb8a7b077e2e1c11a83e70d661b8436f84610a590a16143870114f61bfa131c8cb11fe026448a83550cbe02c64218789145502be04c89150956096c465828504c61f9c08b82db05260fec4c9857705de24ac1aa83c712a2239c200834704b22c8452780b1015e2c345b38a6102ee20dc1388413023e1e2c1da42ef93260b6c1ba86d112a210045398423155d0a4e12d88cb013224541428263022e16b41fd87e701ae026448a86ef10861e241c789a107661e72142c25b1196035c0858035115e07d404c891507f616b44c98e211316155c4a88d030132245454089d90e8a24ac0af842306de1b4461d426392a2096c46580fb115e032c06680d708020264681891507f62c344218789134224ac2118a6284b7044407f8e02843b008c207888d1bb216fc2dc87e713d201fc71341f3804606e45268d7883bb0d5c1f7838683670fec68641af9bb206e20c4c403084610ba0c0c07d00fe020442787e7123e33920b6c0a71b760b640d58302813302644a841678d660f7a095c59b0dc902d601480c0813705fc39b40998136026420588ff081a232c1ff893f052624ac20b81b3131e197c53b8a7e8137262c04c840b11fe0ffc49f829312560d7420688cb07d225944458a85082e077432f88370f36211454a83d31b922da416881831726264c6aa8d851952239a04cc0b511fe264c04d809908260a4c495896511162a1437e898f02ce232c5b28b97047204ac4738d8506722fdc341867b02da060449f83f314f21ddc65484bb175d060604c80b511fe264c37e898f052624ac209809b02ce232c5cb812b1b0a239c19c816d150a2fdc33d868316ca08e44b2888b06d22a8c1ca898501ae29f464b85a50a3e11644248baf0ded05b6446809f09d6213c57083f3127d059e4bc896507fa197c6a08837108620f44c5878b0ef21dac4018d5511ce36141e5824b067209245d48996816b264c04d809908260a4c4b2888b0e7602d44c280e714fa16c454286fd131e302464b81f50fea212422c8a17191a167469a40f983e6069a05ac9f5158a2e6c5e0839a813722bc04c8293125628a40d788ff0136239c4c986fd131e10ec05a8339130a0604465857f020a34440bc836b1791026e51b809b0fcd02d608683950d760dac3dc87e6813303e44578167016a26140c4888d0132029c43c88cb1326355465d409982da0e6c07c8167053e062404c819f198105b607c81670312098c12d87e7172e026604c8091082a087207cc16703122234323834501f2098c12d8a290fcd03e61cd810901f205b414287e682cf0bbc47f8167115e06be5148b9b158a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a06ac0d500c50d461a880628a4f18bc41a451f9742018a280cb7100c5134e5df8062899f2a8403144bb97ce018a253ccad00c51296498806289033264031447398e6018a238cbf900c5118654c80628843299c0314297852e018a146c28d00c50a261448062852b0a54031441588e2018a1f1c68900c50f1630e8062851f0a3c03143b38da6018a198c6cd00c50c6e32b806285f3196403142ef8caa018a14dc62f05350b9632480628527190c03142918c82018a12dc64500c5088631f806283fb18bc2394049801a000c00581f3002a012442e8891018e0234025804510ea21ec01d81fd110a196c52985730afe20b47008073044d0876448808d00960114001865b0ace294a0fec8910d9e07cc04a804b008e159c43e41f391221bf44384049801a000c0058811094a224402481f30caa22320f9c0c70d8a224404a804b008a00340018047001619fc13c81f310aa295c00a85e10afe151c6c58885101e173c5aa41f3818e0f2c0f94049812e129c336804b0092190c0318891018e0114001804703e60f1c1e5886510aa28742bf84c083e7031c13c8d8b101a2004409876b0f2a025c04a808d001a000c00581c50f021f2c59284011b322f8c11c886512660e4a0efc59f0555066623787b5050106060fc82e4823b03a467340c790d204740c08871033221941f781df110a0034001800b03e61aec44880c703fa20b433a86fd111107f64388869008e01241dd841303020fbc006800300161bf400a8a7f109226c437485971a79031e4388869008e01241dd8413030221941f7800d0006002c06b86fd002a29fc06388511c021e242ee40c7801a000c0058675018e2cc43f241f38ff621a20efc00d0006002c4088869009601240ef88550a4e22420efc199001a000c00581df11221bf4681801483bf0034005800303be20b40c0819910ca0fbc2558869009601240238c390efe21141e083bb0d76104c636854e83bf012c02389fd0aba22420ccc8690006312c3fd418190d2025c04a808d00920034001804700162c941b78181078a108c408418190d20476368889081f703340f140af8f3621143c4802180421f3a04cc3f90dcd018e2698063013203ec4c9409980c602bc2f28099122a047449583c71326254447380690afe02e44c28b3502f2035c18d8b070bf1047608e8992829301a409b81d71482191a08ec57f023a29c4473411d8da2047432586dc823b026448a85e5015e165c44583b31a161b9422b8843107a1e2440184e3186a1a8c08e88cb0b860fec287838d01ae03bc06f8531120a141425a85c4823b254414f86d10522041c08e406380c6077c20a402180420e1a031c149115e264c2bf8099122a02bc2cb8063127e2c0c4c988430f12077c1ab89bf11fe077411c87d501ae052445785e5111a01a467780b902f20d040fe85c280c7077c0a488af015e165c04c8915111a018c47f86ef10861e240c08069132615fc4df825306aa0e3c49580d71ba60dfc0fe8178830302bc0a488af0bca170c4c980b98cb6208c05c406392a2026448a81df029222bc05785970332018c11c826104b21f9c377884313261e242bf8069070e0e3c1aa80d717ea24aa031c347080202bc2f2888d060e060418084cf0b8a0b6448f858f0c8e09bc530868d00c6213a0ccc401029222bc05785e5099a06640c0895f0ce106061a3840104160a74177818116b5066605784cd0bca223417c826104b219c40cc87e71852257a0efc149115e026448a8951063602bc1fd88cb07d2082c1f7893f07f223fc0c081b70b1e17945c2802303261f9c0ef8b43111a23dc49184cd13d20b7417f80291181077e4468923030202bc2f2821d06060c1c2e082d90052130c060809c829307cc0ef898512a205242ab89930526262a0a4c1df130a07cc057859701322454255822101ca03a406d88cb0b7e16e44f489930cba1ba441b88410fb21fe412d81f903e20524149898b0b9e38ac3958b6a8527174420a425b815e165c04c8915095625e44b2888b0bf617dc27485cd133a0d64280422183be26140f980af0b2e026448a8a810faa1ba43a2893f10861e244d0892b1ba6108c539811f02be07d446585bf0806256c48f8b9883e702bc4a883e90132245444683fb07de0fe4465893f11fe008c0c081f3099a08844c285b91bb227a4334890d05fe377c4c9825b0132245444685730a62140c154898b0826108c67c892a844302bc0f984cd0bca143c258867083e702bc4a88099122a0fbc49f83f911fe0fec465821d130a077e1108992837b108c1b783de82eb13ac19e8698828b210437240af9326051407d88af015e026448a895102ea0fa41fd83ef07f2232c49f88ff037a08844c24181804622340c041bd8046026444681f3108e10ec22080a7037a0b643f382ff04c2377c4dd88a302cd05d64c9814501f610540a288af013224544c980af01f628fc4c285731bc234ea0a2c9511326077c4c280af0aee14bc35684f50d7610840ba8099122a12ac1f18145052620dc586829111950a4e2e787d9108a14f45668a7e828b02bc4c981df130a15dc29786ad140214d44e88633091205120efc99312a2026448a8175015e0f8c0ef892b1ba60a4c473857f0522232c0798330852322341058ac902f205cc46f805f025e04cc3f3809d06e20a421f3ca7b14e6108c1b788f70802) (ReplayFast.packedGroup 6 0x10fe1e4835501ae08e41c5899b13b50e86464809d00fa008c1078403037e1cac62a8bb31bd21b521c4c46909a60bd40c8872a86f70fbc37341238192244c3738837108626ac422878907122ed41d08d8a81930324456812306f60e4c1cd8109109d0dee06488ad024628a411c837b109e00546888b9b119223f421ec3fd06690dee11c80c9115a048c0848265072a23f41b4812707e6032445683358e9e018a0e5ca29021a15dc1ca839b0d760dac3828530824703244568063019222b4091800f039623945dc8cef087a1c020e5c94f0ca20fa420588fd067219ba091c0c9115a048c6848015021215fc02f8179087e253a091c0c9115a018c1f48a5e819321c43c98983129e0324091830511fa072c46485b110aa1b946c08989106e09e4367856719e624a20e5cb9b033e2e5c5bb879c831b0f2c64d412387d2103420588c911fa16c423240c98f26260c4a788710ca6051c443896112ea21d4464840d0f3a08e42678989168234ac27b837b08ba116437c87e30fb61f7c4ef87c10e3e20043ad884b028a30d42718c030b3e146c351899d024603240c685d903961bda0c6c97512c21f0c3a88887066a063434986991832351c3e280ab02b91be63c98983129e21d4464840d0f3a08e42678989028e34ac1bd845908ba13dc5a088710ca6221c4b089750df2200c61a84e30fae175440346f98f26260c4a78875119210343ce8239099e26240a38d2b06f6116422e84f716820bbc43886530662221c4b08975107a207c372859f100e1be462a83c5173608ac47e879f0521201e3098e0886f71e4c4c184f710e2194c4a7888712ea31fc316883d100e1b94629871d0b3e28c41bd80eb01ba113243ac79310ea260a438c7931306253c4728bf3119221c443ac4cf10aa2622438c8e510ea21e43c98983129e2fcc4648d5519d626243578b39149621c243cc7931306253c5f988c901ce16c41f486ed107a1f446478d55131121d636086110f26260c4a78bf3119215446aa898909ee2ce43e687d3139a268c1a9887107d20e7a438cbd9072521562d88a05167120d63688ade8f2721a44a78793060a23f442a840b072a2e6c6f847938cfe253c360888712ea239441a83e907fe102c57b86e70e9e049c47e833b066620dc12189ab108a362c5da8c5f180e09fc0e98792906b28dc41a485586d6213c6f8826510aa0e6a434c57310cb0cc442ec2ef0db92156205894e909f0dac1b680148263105409848478ab6108241ac9f5002a2ee4171483386c60252415c6ad0d76191c10a8429018d0dc61e28dd306e21af2409c80d15b1203e04e83e085d70bac34947fb887219cc09983ba8fcf0dd44b947b78266025a3dac3ed07191d4e45683cd00e62392290c6cf0ace2514267437d851a025a1bdc51d0a4216c406b88c90df2244c255837b0c560e141be89cd1c590dee25587ff1006273441e837b0dcd1be657f840d1a920e5411c875312520d4c37c84e28f3f19dc023479d91922bfc1c9836b18a91d261fd8b0c8e2709e430883c706aa12ac0768963136a2f943b48129024a1dfc3c2846d13561c643db87490a5201543894795869a2ca239dc00f05b6008c0f0446787f603942338b0c8293173c4194003800605221f3c00307cd05ae001816a82db000c0b6472b800627ba393c0031c251c5e0018dba8d1b000c34647058006377a37dc0031bcd195e00186568da7000c6d842a980060aa2104c0030411191e00186468d9b000c59743c380060f0a355c003147516fe00185be8ce7000c4b7454f800625aa09fc003027d029e00180a6894b000c25244f3800630aa269c0031245113e001844e88ab000c22a44ad800612b2257c00314a9128e00184ae88a7000c229446980062432111c0030945087600188f683e7000c46f40c78006229a04ec003109d025e001809c8063000c0888037005619cc4918030812b0fc4111408d9232381445c406b8ba61d642fb404b8db6134a024c55b0a89011e19c8692808b03941fd89a0807701ac2a5400d8006105c1ae845308aa11443c588450f0229945598add04e2047c17287f10a9e19dc2e486fa801716c407983fb1b79000e02388910cb6000c02481f3011a13cc448804b008a15fc24a4003801a000c00581f3002a011c02288910092023427980c7012e0254025887510f600ec410821d0d9e1fc403984950ae611a210ec00d0016000c0238891104207cc00a80c7012e0254046887510f600ec039821d1a761fc4234c2271445011e0f98891011a012c022800308d215cc02382ef14a5011e006800b000607cc00a8469008e1fc42e780c70d961f8413c867f0de621343ab8d8a808f224402580470aba37b2234c003001a002c3f0808d012e0254511800d0006002c0f980151122031c43a887b007611a42b3857f0fe220841e5822688d301240f9808d09e6012c022800308d118be1ff815087cf18bc1f340639a0a018a346ce2f00c51a2670880628cd318bc60b46599822018a32bcd1f00c519565c5806285770aec031464995a6018a322cd5300c50ca619480628c87277403146418c5e280a2a1c54300c518fe579806287870f0c031461d9056018a231c46300c502ee05d806285fb0bf403145fb8c5e2e1a2fcc79f00c50e061c080628bbb292403145d18c5e36122dfc6ab00c516e654480628b3b1c140314547941a)) (q (ReplayFast.packedGroup 6 0x11a41f4807f0606199433186df037a24a41aa80170b2e0004472824f095600145d186e5132220dc421883d0f1626ac3b5880309520bbc198800111ca194c61a8009000a25d44b08a01052211c44568271067a178a158c0050002239411ec653049e18ea0f5c6770e69032620081ff014e134c6c14009868224f40e8894f08020bdc1a488c9001203240f5816d088507ae179846881930d0449e894f06920744464800905ee264406489130802001400088e505620cbc26983890322165c2588909063e07ac329824f05de1b94421883d0ed6200c23841eb869223240e88341127a008c4a78441080211a417a84d3032206dc5d988ad01ae0cbc00489910192244c002800111ca25d44b086510bf629ec4948355174609e43b4824d047a07aa1a4c9910192244c4c1800500020d2447242f7932203244898983000a000447282f711920d261fd80f3145e210c3c4824f071d0bde4a78341127a07441a482f708d10d261a0893d07060dbc49481d10fce01fc1bb86af1306253c0cf8009132203244898401000223944ba88870886153c106820f05b222b43cc82ff047200a401b86530e260bbc1a44383868224f44a7819f03a2002401189910192244c200800111ca048c5a58c05168627e41c4872b09921314221854f0326083416c801505fe0f7c01486b30d520d2417786db17c62f1429087fe869326440648913130622b407684ab129e0d0449e800111ca1b7424885510ace11ac29384731c2a29cc4948aeb025234bc3bf400983a210e4004412383a210040408122856307442008307157601fc3f3812283d70d2402a82b10ec6272458f811f0b9207aa1a4c67f0ca22bb44e4881b0d250d06380800500022394119c3570dc5048e0e8802300fe01f400a809d126d02e63678415094e003c01d40059322000447280c912260f1c49486d1129e0f3445681d1000a191c0918983017224f453d83e7052d048e4c880c91226000447283cd115a001410688c900170fec2d880f3049e194c57e8db8800b00144c8800111ca032448983c71252253c1e688ad03a20b9c10e893d0016110c65180b91306273c07988430f12093c58c40b993220324489800111ca0f1c49486d1079a22b450080c912260fbc00088e5049e1d3c177400b800223944c880c91226253c1e38929085610a41e688ad03a2087449e824f153a035c56d857f02f100164c8800111ca032448983c712521b444a783cd115a0744269834b0686080c099842b12aa0eec1df8233002a15fc62d4001932200140398000800b074400588c91b82244c002820d05ce253c6518443001224f41f7841307b1001600281d0815f0d241a080968017253c4c880c912260fec0cf800b06a2297c0e88347132233bc1c3400b93220e1c0e8894f068e048c17e89830192244c1c380b9015e002a091c9290002032448983fb0192244c1aa812307061d3a1c3c00100e6264205cc70113220e1c4c1800101721d4a1c3c3fb033e143c2d880f31322355469586e9131213dc0e88843107a1e243e8852308ae2bd40fe835112520d544a7838d068e02be11c8cee800b0d1c4a7400180022324002893d07ea074414f82e712c2221c37f891306ae15344c18387106e210c05789ab0f12105c20c87cf03ba039407780df115a09145db8d8b05fa26421c3c00506f624f2057c357095620dc0578842800b1c04002800111920fec4c8894f08460dbc3248a7b053b09c4131cd7f0dcd066e4d58d8a800b0a7400088c907f624a400288ad01ca098a002c00111920fec4a781d10802080c323821508760b641ee8a9b03a20b644a7840106aa000446483fb068e31844d083871306035c11c8d15149e132c002819b1552164c299429d853a26421a2c3b3082a348a14ec94f03a2100400088c9068e110c211809d1252386c4c1829d01ae039445685770a8d0a761fd8262800307444a78347033e103c000893d053a0024221429d83a2008c20780a70e2e064c0d58345002906be0c981ae80031c04000879b106e0dea000c3ef053a22b44b0888706f620dc421878b135621143c485910f9e0774074824500021d844c8824504720d5c1f784ab03a2253c1a3829f05ce25844438c19018a09fc4948d8b0c890a760e8894f081e067c1a3820d1b820a744898009127a1d4406b87938f9e266c41e837a8ea30d5c1f7841303a2103c1738961110e1d4403e81f312521e4c2cb81b902f627523c9c35707de12ac58187d50d1620dc3c5879b108a03123a8c35707de06fc0db859702f6290c58141d183a21c0648986ff8192264237ccdd313ed1b5625b845f1c6613b2337c67705c9151e10a8dc688cb0be42a3443f842a12920e8c1d113210f0e17c80690785074647e81d1125210fc2bf82530da20fe43a7885c887f074447e89910ea624a412983f90c76194c32688e5051e253c53d8a7506ae24f2213c27104b507461aa88fd07f2074445683c914e907464c888fd07f2109c4728a9b03a1109e21388fc87b30f644c8442784a60fe43a7829887b31b9c41b8845176a0a662bf85dc8133266c41e80988013232404e820f0846109c21284130806008c03e83a10b2e10fc0db8b3d07b226542c78015153e2d5c414826100120a6433286ff0dca35441c0443f8742165c4648023013a108c4948c55176637a448988ad096210fc4e384cd0ce1) (ReplayFast.packedGroup 6 0x14e61ab87b48023128c25682230a4e004227ec039026619cc11c83c317fe110a0b5c363012901e6034847302ed00e601c807904e20a1c1458169078605ac11b86ff1622370c46643f796a61bfc588891709fa19d20b5c03900f20a2c3238cdd00d233bc45d867282d3191c2a387b702e501e63fd8069057900e603480390ff60af201cca21143613dc1e1857f00061904447896908e601a40b5855104e20a2c14383f7023e04bc0998169102e025c659809f090a00e403c807b119a24042d3865f106e20f43ec89ab0fa214f46ab851d0cf21a0466643f7850e13dc1e1816f16a62c4448b88cd16761f3429c88b702a2087448083f70ce91bfe5f789868dfb2884583898c8de30fac56b46e3934e129236dc917153a054225ac4b51209081610b8205012d1b1e28384528d7f0f1414482908d1b0fbc44c44ff88e62d3a096c4ff025a14f2302c0230c091a2e44e88931c62376a32cc8d51166379447045f78bee101e1ff84068bef334c49740ab815617da318c271074e341c1494539908a1f642e786a10a7218c465f45f580d215d40bc40ab815617d2171cb9b05c5028e0af80a302c1195e290883685c727d43f2826505c519164818141828222e2314c0d714550dde14786f8849b093407489b4832f0ddc4078197012d03c6078845d1baa18a2049c3cd012518e61288baa8acb094c31d44a789562c2a1d8c05518f90d3635d836d007505c61aa852902e20ec209fc6d703e62cdc09f41db8ce60d340c8880e83af075c09b856503b50ace35b84a680a30cf402882b28423084404b45df813a0f7a00fc8450f360fcc12583390ca632a46618d9109c231bc61a84bf0c5a332435186a10142306400f81cd1a8e177c04a86390b421bc42c3463982fe060c2f24619881633d4514882c8b170ecc20a858a8c1b081c10d80968c170d542558a130a5118261e688e08c0f0fec2d6868a8c0b2cc401181b9037e064c5af4603845a1c1226cc40d172d01261d985030091117e22f87ab09b1015e39180568c03195c34645ff8e12135a051c0a303f509b61e58c7a810b02141364247810a091a113c085044d00660428018812b021404a45fd810a31722f2c08513391136042844c8bc702143bd45e1810a366a13ac08504e9177e042871a8b8b02143d245c3810a336a0fdc08503f517060428a588b7b021461b45bb810a282a2dac0850b6916de0428c148b2702145f8449f810a127a2c0c0850e19150604287a889bb02143e144db810a1cc2045c0850115136604287bc89af021438a449d810a186224dc085171112660428aec8867021439043a5810a1ca2154c433130d0a6e115829a83a3308c27b8c25136d06f635183a50c7106be20c848e82db041444b8559033e059c1bc8ca10ca632120b3c0fd021e23c42088b9b102102263b5871f00aa05840b2811f01522b8c1e04087810a1fb43f587b10f5211b46f7408592fa02144b684db09ba135c0b385a5010e02240b688a515821b3c50c855312e10226043808512da1afc36e85510ace2eea043c08512da059c2d2864b13f6311a042c97d03a2242c26e84d7010a22940e583e9010e28043258cbc810f25f40e8890b010a22940e583e9021a15cc26d84dd0d5a1afc29786f30b2e2ab2042c97d0ae621940b3808712e2155c04284db09b20224490812905521502044c97d0ae606f45364087810a25f42b986cf19d62374043864f035d021e267897c810b25f42b9849d093612640448087010a164c2c08e068b271b1c36582ef14da24822c0c97d0d82133a0b3c16712f915f614482c0835f137426c84d7035d012620a8048818b1b14062426d87e220ca006c6c5001902e617780b8844f09b41134019879200622bdce170dcd15e60208bb68ae312ac67e456987f237ca0e4c6c5039109de3288276826315a40984215842a1e522b7c6c518bd15b63628a0e8acb0244393456387a21eb22b0c5e50b01149e2f285c48a4717942e044f18bca1782277c5e50b8500063068000842f085c000421b84360002100c201000108161028000840f081c00044cb8b6e0002262c6070001086610c80008963182400044798aca000223ac561000111ce2bd800088d3181400044418c16000220cc4f100010f662ef800087431804000438f8bfe00021c4c5fd00010e1e2de8000870713bc00043498b760002108c21100010d063018000863f15c4000431b8afa000217bc56300010bce2b780008427084c00042b18ada0002148c3b3082a096a0b6c16d05220002135c579000107460e888dd0956194c26d84dd09ae333a0e8c1d1095609ac452816d00020ac44b682918ab20a42158c31b066234fa154c9df1096307a148c16d0002169462687f3108a307a135c1d105fa25b4255816d000216946c68c1e846f1bf400041d189ba136426b84ab0c2219344f1416782ce00020dec4dd09b2135c32581af8c22278a0b6c97d02cf1bf44a3412380460aa437d41178cfe1ffc4018845103e1cd2064c4170cb1029e0ce8826806311e423a8530802b105c11b4009801e001c08b400586ce102c1ca40018e02253c004800103a20de415883e907f60fbc464893d004637a40028389074200c43f3826b002a048c06481ae80630e2452681ff014e05b401882d91146059c299400583a20ac41f7893d07f6232401180091bb200544a78e0b05ba))) (q (q (ReplayFast.packedGroup 6 0x4fc47c85770e8e208c47d85cf00d219fc3268ccf09ce125209fc5a51b021b941388069107a0b044018bd8826f0a6448040e589ee154c2e784ba819b2404037c23711e1016e09b855f12821b5c2818d0f0a920dcc4de8ab503ae0c9c0f48ada803f0fcc3738837108620f43bc8803003d00e6038806f06ba05aa018c8e913ea28dc6da8df90735002620984170c5e110a003c031019a08e43a7803911d2033412f890112a6001c145805b0c1a073c1f483f3001103364a988e9000e00e41438271006205a445880cd131a0aec0a882b504c503360c789870aaa13dc06683e9081a0392066c18f130e0e6c42a8dac80b700e44748007050e254c018816900b626342e780cd031e261c1dc8674819b22c44c6855703fa0adc15c80cd0db237d446683e91ae103362b08c7880b70aec0a8803906ce23a44a9813f013e00c43608007050e09c40b488b1111e25a402d823904be36d448080c315160fcc3738611082620dc41e88450452200c60d86f70dea18ac2e686870d0a135c2dd845b0e11016e1b3813f031e0ad44c385a50dd220dc422805b019a28ca02dc2b50b4a1ba442087f9107a1f4441b884513561e6c2ac809f111e25a402d8cb30482192c06b8dad15ce271464486a50d4212e46e48b9d0c6d0aee01c836711d2254c21183ff1516186a15ac3e907ea36b41cd4241907a1f4442187550ab22bfc46680e703ea304a01cc8e90062073c4a98007051609c448b80390846153c46683fb04c500e648b815107de098a007c3e907de0026221842302a1001e47481cf12a605a401880070012261c48b82a9001e00e4458842302a2245c1f781f3013e0dfc033864b057a08e415d4039922e22c41dd83bd023e1b5c4c6855509ee00e40e081510d860fbc120840f15ca233201cc901077a1b5c4c684f7116215541dd811f122e0fe436180390483110c10980e595f6233201cc3bd122e22c436b898d12020fe427b855515f62334201803902a1003e0038009122e05a415488e9039e00c44d3836f02a2018415e826100722402004c007122e23a44a981cf006205a4004842302a20fbc69b80cc8013003c4808009077a28b44d34009922e003c48081c102a20fbc1ab83bb11621ab436b898d0482103c46680e50292002415a83410a62115c1cf848914be0afa15ac3bb05620ad21cfc2bd058608e432584b280130024065881704c2359215ac69f13ca14ba0a4c55702910906356844303da076470a8bdd056a155c2e788190b2e14bc1208485090e0b0a15ac6ad0962131429741c186de10044fb84a1121104e66a88bd2819b104c5da400f922e094c1fc874e800f23a401880070472003c4c38bff1be9003e4748953000e36d4218898d04be24040b488b10aaa13dc00786a909b223340738139185a0334137815107e6050e2aa839e82730fa4567400f91d2254c003825f120208e401889f702a20fcc3a7400792a60d9c47481cf02d20af40038397031e0d9c5cf80270232032c1dd84370725001e4a9836702d2003c00382b51a4a0e5c1c9840d0232087c00788e912a604e421b8a468273240436b81cf11d20af415f803102d20e74447814303821224245813916120cec199859709ae310c6c042b599be10dc51a41cf92a600c4474867308560d1c480832f076e0eec15a81cf15ee245c1dcc3e917850ede1a38673065e04e609c8901039e2bdc48b83e91b29063e6fc8c948063254c4748169031e24041bb81511ba60a3c2df82f9131a0dfc66f864907761a2448b86b906a61aec4d38543023e187400b80611a8a350c197867707d612ac23588b104a600c4154898718820e32018c46b12d200c423b84970b2e1544158825307d612ac6c386ef01ca210c3758b170ef213ac274859286ff10ac0f9867316350aee48b815106ae12ac447896905761b9c36d8615106e03a406d879b108a1c246e481cd09ad063e17c818e8577189c3a5837a831f0d1c6e9828f0a860b0c1de806703e5062601a817882d323a4001895282672cc4462412f830605f42dd40c786ce0aea03cc079000635544a940798006253201cc3570de1000e03c86d100720f0c03480030cb634ec2bf81fd18f101e6063820b00f2041c2fa4079818e0a7c01c80791b6a245c1e18611000626344c384f7025e2c4412c890119b21ffc0998423116e0542099c3c3053e00e403c8db5122e031c4c3812f162209644808cd90ffe1f64001898d09ee190452383f7079e047c6188c870a7904be063820b078600e403c8611053e36d448b80030c822634034823909fa13fc0998673031205441ab8169085e04bc1f485a50a2905a61db83b9031d04be063806909fa04cc339820b02f213fc001842f07d21bf2063c29f007201e46da891707861844001898d047223340978151018e261c27b80f30a7222dc3bf40c7853e00e403c8db5122e0d5c1e1850f018e035c37f82590de22402063c575007201e414f8db5122e0f0c2fa81690a8e086441584290f72269c40b80c704b2321c4808b3f19b104be03c8039025e1c1440b8679006615d40b48d4d06fd19e601c8079025e205c13089010846233414f8db5122e000c4c680690786261c59984fd07ee2cec6a587d289fb2904323816e87ef086427e412f86de108c01c807904720f0c1168a4717fe2aba03cc003131a01a4007812f1482191c03c83f702dd) (ReplayFast.packedGroup 6 0x253211fc653025225741e583b10c7212644a6898d047e18542718803107a21a411b8d97130104ee329813a88cf173c33f882f13be349a22dc611181e301a21bc45b0aa613dc33a8d9d07d21f4421b8af11132035c0a74437913e119c21b889288cf0fec33a845a886f0de421b86d112b6049c3468675015a16fc45544378b4a226c1aa86e5106e210403988450ff2270402d8347086e116e6aa88aa886f154c30f44319016227a008c74f10d10036173859708162e6c11b8431039627d400882651b66088c25184ad1042149c37286d91bca2b545ed8837024e1abc1e5800c802327d4287839b1bc60042218c40b173613bc26c8c0d085d004608a852b002110be11184ad0a4510ae322892707ea039c27b855515cd10a60c4891687ef16a437243eb86ba105c1e943cf88320002055cd8f0156136a1e1c6c5083e16f413a8d5a831306242b389110ae6243c1e18899194a09aa15ec0eb05790f0e2bf81888773100402d427f874e0ec431c849884a3136c1288706831309fc48340bd892a130424980bd031104ee09d8caa83a317642aa81d11aba136a1dbc7070b790af606e85e484ff219411b827f12060af44888d1d11a2174413c86110952360440685970b4a2004487862508ae388215ec67f046e09fc4818cbf109221344008757057a0edc4688d991b16281c55843b78cfe32fc426875709510af632d84a911a109fe5368c810cb62344368864b046e19fc13f8911156232fc424884d10021d5c6cc82a11b1509fe3088cf30ffe20dc31286e508ae165c2d28d13121d02b614f86110c9a02b413f85630dce20dc41f89ab108a1d6c33f86c10dea30646d3841b03ad09fe14f80ad033e09fc11b837b106e20fc4d588450eb619341db427f853e02b402d8347046e0ee411c864d0c2209fc3ff88370c4a1b9422b85970b4a243c69d8573161109fe33f8237135621146c5827f197e09c43688911057a0afc2458cf2877319346cc87ff100626ac422881f076d09fe2b78644815b193430883f30cfe15a409c893b15ee098c65e8863062a105c20d8243015a0aac13f43b78d8218446d38c1b0cfe30640eb439f8b9a1bca1bfc3191ae5084618a827e8403080410843738ae627c21b0c8a900e6182216fc37919fe22c2160cc6311610aee003892c85730a3458941f18bd21a42092c1f1083e049215bc473043205e2092c1250392174c0ea42b5821a17d2155c75f09ad031606281dc83af1a4c0eb8690815302a462742998b920002145c3611ad50a1e37986f5083e176a0ecc1d9012d09063738229928a20da0f4c28f05f20dfa0edc7350d261a4418681d7815a178a0e7c37b0e6905b61388b73051d04fe2c8857906b21a52066c2f90d7d01be2978a8f0a6a141c30183de80b7240403788ed00b6051c06683cb00e6233a066c13f12020334657806f11da016c0b688b518ae13640e785970b4a23e46f181131bca36cc31988ef196e23ea0e7c13f019a32bc0b68c57116a01bc47686c500b623cc42f86e5106e210c41e8841108a1c7c3e888030ff2073c64e836b146e2b541c98395119e23e411c80d70ca615642d182ab191a300c0538b5c839f04fc48080cd195e05b462b86e5106e26ac45a806f11da220408788cf072a12a435c86af06d223bc17780c882db05b402d80cd03ea16b4480806f11da20dc42089ab0ff227ac47d8d55099e12a4467416d819a16b4372413f80de23b4066805b11d60f24478813f08ce22d209fc8eb02da233c480806f11da016c1e480cd039e23e409f8d5511f5073e480865b00de23b4066805b1a7615cc3a386af0d5a1aa447d8b6f13c2279c2098151080633941ef81db0f960b7c2a7416d91d601bc476890102da23e4434818f84f22f8c4d68d8a82db016c04980cc80df033402d89010da2063c03788f911e216940b688eb0c7a340c1fd8151116a256c53d81cf119d05b603788f911e2063c1f480cd06ce0e4c61681d702da13646d941d786ce240402d814700de23c40c783e9072630b401986d1116a04641fa80cb14e60542037c18f07d224040eb8367072630b456a806f116a08ac1fa880511e1075e0c789010da2033402d88eb0c7a137c1fd8151116a256c53d88cf1a06075c0e7cc09039d075e066805b1202063c47584df1a061b441fd88b50c7a05444ad88cf14f6143c42f85a912ee073c4cc811c839f09c4211880d0eca362c39c8297065e153a08ecb230ca62004271862d186a2414351811c831f23c448086d1019a016c0c788f9039e1b644758d031a7608f446741cf9202063c47c86d1019a22d42d689010ae634fc69d88650c96233c33f8cc90e9e0a846c0418f92021b4406685a50cea1ba447d88370ace33cc267416b9a0628fa09fc559003227fa09bc68f156101be4fa81150f95016e480806f1202225c02d88f90b4a04dc46786530dca20dc41e883f0afe26ac401875b10ca19fc6c58d9905421a4a02dc897120204dc467885f11e208dc02d88eb03960fa41ff88ef027e192c0b4c0630dce20dc42289ab0cfe1b043088af7197e306c19e85c2827f08dc0e58c570b5a15dc5008a6d06623694476405b846e233c09f805b0ffe2f8a02dc67f108a301c02d8cbf0b9223b447d83c713921b3c3a38503023e11f209fc33105de280202dc67f00b632fc47d41379202196c48080cd026e23c400188ed0d92)) (q (ReplayFast.packedGroup 6 0x7bc01d82650482054412e804b03de00ec087801514d2005412e804b03de00ec087826501ae078413c822904d909e606b84f71b5d09b62ac895d1106231c2d283f518ea302453c8df70f2e116442485d309d6351c2b742298d761abc2b384cf0b4a08a4372425d801a012c0f7803b021e231413280151296102c0f08a250d7605442d686e507ea20dc16782238a4226020f7c04b01ae003400a836d01fa07bc462894b03c2097c2d686e511c220dc1e589ab046a12a4267898083df00542ac804b01fa0db4061839d0b4a30243c687db0e8a1d943fa881d109232bc0f0823904be364c2678a6f16c607bc45f8227118d07be2d281f513d615640fa8d63073a29bc64685a512ba238c2cc806b0796194c66a8b5d061209d433e823e8077051c1ce804b001a005408c84110b8631ac22287a308a2114c11387f10d9e159c01d404b83de102c2af85a314120e6c1ca815104ca1ae4357836d0fc2312c22884a304462084136804b10c9088e0f7840b0b460e6c132839506da08e40068015105a08262d286e51b6e018a0f7c00d002a10c44a581670b4607bc1328a15102107be00a8431001a252c1cd816787d210443ee400d802a07bc132825d03360824205800d039627d40b386d3095a088c251882115aa157446187f103ea16b44f587f9028907be0f7824186d210141c9423583ea27ac6638cf683df143c00a815103de0824205800d03c2378c4fa81cb07360b8c35d81151bae07d43698c4b0aa215742d686c5082e285c2e787f0841332bc00a41ef802a0dac65781e188160e4a0cdc26504ba1b1a09dc5a302760e620b3c36d04ca0e44104413b84ca1b1a05cc323063a0bfa00ac237002a05441b484050172099c4a541018b62246c46b88550dca253441b89ab095210541598344817308dc287801502a210c4405840506d228241c98167006622f408c88550b62032c06883b1129a1b9417b88370a96251420a401581720f4411b880b0862066c48d8bcf19d222f400a89cf106e20f43e88b39129a0bdc3688cf319f500563688367046e252c09d82f30202045400a84f30d7a0dc411a824117bd066e11b80b9033607844a582790fd21b9a0f0c9cf02ce22f20cdc237073a078420b835d0d8a10c441b878b108a299456e83ad176a047c4a6827108c102e61e8823703de02e412f85770fd235540cd40b9817208e4132825d046e20441b684c9072902e611b83d103de136448d88d718f6202c1cb839b0d721aec1f4819b05ee02e226cc591192a30b411c84c987d2104411b88bd0862132446b41ef846e07bc2c88c95185a08e420888bd0862235c67484c9846e1b9c41e880309c61a84264855105e62bec4a544c98e9e21920f7c23703c320e4218419b846e3254218894d12360d7420b8add03de1e3200ac6bb002a066c3638265072d066e35d825d072d005628185070a0a1aec13c82370d5607840a887e9002a140c35d8431107220d4321860911ad005635d80150dce2f7c41b864304e2066a0f0c40505b6078200aca6f04ba08dc37388430d761adc00a891a86430974382427985e6104413c834902260c8435d85070a6a1c141cc42798692044c179852e827708dc4a582f310ca0bcc11b86b319d6235c09d86670ce21324266852c827719fc21886b30d6a182448d82790276360419785970da6324c63d84d902a118263d9826707d21d3c258c2a104c5016e258805a8803100402d400d801a016a0e0c1c100b51816302805a85c70b8c02d46078c32016a002c00500b5180e67a805a8bbf1cec02d40af815e016a2e1cb9b00b516762ce805a87cf0f9c02d45bb949a016a067c0cf00b50b9e17389a88b4725fc02d457b85ce15ea2c8ce0f00b515e668a805a86bf0d7c02d45779b52016a2bacdff00b5158e6ac805a875f0ebc02d45619b8a016a26fc2e709bd008e011805a8abf236c02d454f92ce016a190c32100b51436173850c8a932a1c02d45479a4a016a29ec7bf00b514e61738bca8a67298402d44d389a6016a293cb5700b5087610e805a8a2b2c8402d432585ce0c9227ecb4900b513be541805a89d3289c02d407d80fa016a03dc07b00b50bee17d805a85eb0bd402d43438686016a16ec2dd00b501fe03f805a85b70b6c02d4347868e016a134c2e704d10d3e173834e86070c0c02d40818102016a180c30100b50c1e183805a880b101402d426184c2016a12cc25900b5097612e805a84cb099402d425f84be016a1a5c34b00b5103e207805a8813102402d44118822016a205c40b00b506f655989a5023e2e440de433780aa0cda184cd8904ea0f0c18444d994d6016a262cce100b50c6651c8d8a85b30b6402d4317862e0c6443042ff85fe016a091c12300b505de0bb80cb02f1048e1a48122861f1e2c42287810dea09c433742778d320c3c34841d58ca219fc27584e90b9e174c2e18617175e2b2c13b41c98e0a228c29986b30bbd070e42285d3083e070c0e4875903a9130620a82e4897704a46ae8d20897335743d744b382a217dc5044161825215540b044b1841a20c4195802309960e1c6148810891713dc0948add0aaa2df2200c4011b8a275c6e28a6b060e00b440b4489882e0fcc6a042cf83ea173c2ab866a825b1b145ba812d059d121e1aa8c64890b0d54303409981322aaa23eccb503b911de2aa8bd688ab0f1422a43b18d9e) (ReplayFast.packedGroup 6 0xdac1c9823907e6074a04ac1cb02a2007444a811511c20034083885b11b20fcc5e9883710861e6c3aa81db07262f0c1cd835306da234c06b87e1082e005c087836301a216c404a803901f1076e00681cb02a20fcc08a823903a71d3c2678865169a09aa0e5c107001a2824512803304d2041c5128239022a2384117822b14f6234c00e889510b6236411b8d9f044e0bbc14888e2822b041c006850f022a0f441b48659072608e41fe8010822b054400681d311ae041c4fa833b0666072c44a823707e61b9c4218755022a0e6c1ca8c2d0d760dac4698705091214c42ae88e2822b216c46c80d70226045406887e103ea16b410f83a483a700341f98af710d1041e46b88e9001a041c47083e9081a0ffc068815103a6238c11b85030cae197a0e9c86910b61d3c1318af70486074c09c8211062a0cec20d82aa83a7082453c410791d2041c11b88d6820f235c1f488e90b4a1bbc41e87d1106e1034068801d112a156457d8b3909ea148447140ad893e1dca03cc30d0d2500760568107031212ac00e8d97106e20f441f89ab108a200c3ad80630c22193433f8cd917c6369c6038bb5151a1a4c2e9805b86fe13ac2f1401d846e02b400e831b020e0624437805b0dce20dc41e883f10061d6c0e9891b00f2235c5f1886480f3211425580ad04f201e4308864d0cfe301c5da84f7116e17640ed41d38dce210c3c4831b015a0d544dc88d70cb601a40f8823904b209841c684af01e6074c0bb41f1863633bc1978af70bb9016e26a820d126a016a00ec0ad020e06241fc82530e9e08dc00e827911ad074e10680d0820f051c2188237001a143c6cb8837107a20fc4d5884510061d6c52e80630ba21b04308867f1b322a346038bb51b4e36fc1bf839f0d2602e617485d3143d02b62bf80ad0172202c4a5890703e20d24083820d065614d422b880b120e1b9c41b883d107e26ac42288030eb6074c329858883e3202c48384d50dce20dc41e883f13562114401875b04ba074e4058907095621bc46b82fd0cfe18443268c07176a33641bf816983a6075a011c8310046135205cc237015b32bc05c80ad02a208040b48003124a0a7c43f81f1106e20f441f89ab108a200c3ad85dd0cfe19343088c0719b209f42e981d6840332bc05c80ad02a205a4470886503e220f44018be283e31b9c3a486e507d20fe40688597041618120b4c189001a2e5455380d1047210f2056c0b912b221fc65780ad031200340b4801f11c105a60068abf0006177420689250cfe03442b785ad14ee2f32056ccaf02d20de405685dc82d302e44708015017221fc32981688247003c1fc84d2817321a433f86c10c22193405c86250ffe200c422883d103e1bcc0f886e481731934308867f0d82115c22380b90dca360441b883f108217b402089ab108a1d6c3fc813700d618d43798bb5073e1a4434b846d0bde1ec443540b98b2e16b429a8037820e0342011c3490046102409186fb0d8e044403f85bb0a6a080401b80b88537103c06841f983f202940b242858692034213cc31b0bb909b6352828481330d5c04c42658a7a0a8a12ecbe310d1084e10980d084830fd437340d181a223320b3c3170d260c2c186886082c710cc0b141318a06211a084c2f900d2033409884ae80bb042402e8178827b086410e40d1827a062400680d111660c140b380631125059e4348865099e23141358ca5118d04f60b3813d00c5059e44980d111660f3409e88bd10ee08dc5748869118904f645e80d110ee22cc3a7818f07d2059c5a288b90da229ec211836f14e617ec334813d155d08a64cc880113620e2c2c4897b0dc9034645e823704520cc41a88869117223146aa8ac301a2224a114c65b1a2e19fc5588cbf065e212442688010eae36646a78d8a8413173c11b41ef80462c4458e83ae83c31b9c3a584e2831708741b7843e82cf0fec1fc8b45117229ec10e8167052e191a0b3c29f031e22e436883e6823b0f34127811c825b062c3a684da81a3231c42b88bf044d012e1fe82ce80770ff40a1401587de0fcc0c4800d8096035c00680150076034409681e11236252c1b386d1179e059c1c98bc7117a0d7c13285a703ea204406583bf07820c9c14d84cf129a1fdc64741e1825a003401d804b002a102c2e181e1124a33141b386d10a8e231413281f50b5a20b40a286e501961fe441b83bf13d6211420981ef13010786096803b002a0de410486450b4a08a412081e102a210ac35d8657139d08a600a85a50472364c42a8da08413102c096804b002a151c1af823901ae16946c984cf140a16942ac8c8f190a194c471412d81a2003401d8015113622a421885a5081610dc44a86530dca32142a885ed10c903460a384310076012c0848c4b001a005420581e10b8608e4096403b8096003400a803b0452054426284050482170c11c8265185e10c4068812d8412181a068c8a910a6228444a88210f42194c06881450dca1f0441b883d1356148440184a911560eac61a85530b9e04b2114c03b086208a401d804b01ae003400a840b0b8630bc12e86071452114422987e507ea273c58388370fe22114367856b16b215b212ec04b0816170c61780d7001a005441088a9112603441fa89cf160e20dc29088aa845300ec02580d7001a00540878109112622a41fa89cf160e20dc4558845082e07be5da84ce8077)))) (q (q (q (ReplayFast.packedGroup 6 0x1482044c0af11ae031c4838093079a03b412786530956250c437855513a6117422c80cf15d60e2c48d83530d460d644ab86d109c61f1c3ff880910061f6438f8089103e13b413b85c509ae057c0e38a96819f1554076824f0ca612ac3bf87870f0a1f6438e89a303be2f8c27185b7054a1132064c6b703d602ea051c49910e6067405140af995e02ba010c83710861e2401040af84d6196c0638907003a29c444f8073123603b406480d501d6033c0c980af04b2098440840af832202bc0ca8193042e09ac32d86dd0cb61aa417182c500c22042075c0c71c36241a06ac0c7120e094c61940c9818e241c076892f01aa183c30883310f9e03243bf40d5925e031c48380ed106209b42b840cf818e241c1358a7112360d5400e889f01da01cc32d84ab01aa253427b855500322af422b80cf0c2207f407540cf81aa253427b801d113e031c483826b14e2246c00c85550506165c55e8457042e0d5407680730cb612ac198859d0202067c249848d00c20e0c220838f102206e42ca80cf1749067e094855508d606dc18487e302c3107420f871f014504061aa86b70d761acc1f084130a3e11ac18440d5842e031c483826b14e2246c1aa801d0cb612ac36781010b3a035435d850b0a12114c2b184631749035620a834501aa1512080c64d0c2219fc08089450ffe206c41b86250d221b9422b84e70a26123439f846b1025040635d84f50d660f8439f841310922ed2075c9cd09261d0c026816081ab0e241d081b88197007444f40c78196067c00684070af621043fc883d10061f4442187790bee0fa41a48431128621bc11085590b4a32340d880c70a72194c12583ab186a364425f87031a31031e065819f001a101c2bd88410ff210c41a485f7044232342d2855905de20f43e888430ef220dc3ec810107d2202c4a1886f11ae1774267894d09ee2c1c28e80eb08b2080448d8367192a031c14781d9023e0354149846b08fe14ec16185cb065e08e42c9420189ee080430a8316844300344a1886f04d6177400f88d6833f0d240cf826b10c9040606580d707d20d242678865129a2c1c13540cb86920034405832902022f0c06584cf0c85032e01982691022032c063419f88620d3400641018862097448d8329069204042ee8a3706a2133c1358c4512990406194800d1c32235c0cf8349001a0cc4218825d11ae0bbc11083c506a2202c199826b0201088612d822104e219dc0e28767008d0cce23d834d0eca0d440e283c5084d067e1a48415033d0ca61cd8c2d06920cc411c833311ae0e5435c82ef099e0ca40cfc7c908620974006853912360d241af81b7008e1f7c33b819e86bf246c40d87d9036d0d4608780fd10210d361fe8a90869300341a4830511ad0d261a683670da20d246aa8bd0869b0d2433f8431001a246c233894d0762159c67589af11ad0d26218800d04d60d2446b8ceb14e21abc1d8891b10aa04e425985f701fa2ec41c94139882e04e21a4c30500190cce1ca836d176106de20a8d3308d610544d9894c833f194c198871913462fb42384119833e0462041c19f010503460db80d0837706ec06841b983720342195c41101a10c9e1c380d08647132c06841ff83fe034203ec07d01a101fe03f80d08207040c068411182220342087c10f01a106a60d480d0841f083c068420b84160342190c40301a10c7620680d081ef03dc06840ff81fe034207ec0fd01a1041608280d0810302040684195832a03420d6c1ad01a106d60da80d08323064406841ab835603420c9c19301a108a61278228825f0fc4097431b87e62ada055c06b015509fe1d1827e862f1b2c25d431596fe1f5a08ec093023906f636481bc83871b140e140a397d2028a189c00d0801075636081d486231b0422d403987e200e2143c6c5050d0c3e1d48630833716a40cd406f99da01ba011c4df00450c26365848a85fb0f1c30540198aaa0062022c3c90089080e2d3820283a7374c0e9424d888e117a023c653008d070621181c080af0f34126401b8036015a17bc6af06990bce1fc85648423097c10842e386ea177a167c00d0ae90ace0068daa854700342b042258622089213cc3670c91038e00680e284bb20e44a9423586262e3a117cdb507350086422879b06ae0fbc25580208407039c0fa81a6826b14dc0348a1b199619cc1018134844f00fc02084a710cd085e20480d0825b00f402082ae81f3372409683d4810b0d7401c80f901090846205834705fd04265e9837b01c610a205ec98d019a10541d982f916a601a450d863f10da02f4084837d1a8504ee2978ced0275060e2d285970b62060c068420d882a123a071c20d01c6254a106cb5312a6102c3018c9107290826373883d10061ecc2588d98840b11cc10241bf837e0342102c065042e05e2100c6cb06ba1d020f8c46f0c2a12e20cdc4b71a51038e20585c281b316b42e78557079604a411a89e1138a038c06c841f0fe61ff43c5871f0611042e190819b0a61016635686b7061d00ae085805902f212940158b00818b0d541f780c50f9d07be49289271672226a0c1c409041a07ba056c3d307aa0b540c180ac83b72604094892483b30a3c6e9842c83a70ef41df829703b1072e10284790d9904be1e98b69059204ba08ac4ab0d8a240a089c2610af1041e08980d0812b23a446b8115001a041c0e58151012a) (ReplayFast.packedGroup 6 0x4a41e586c5111e25a406b8dad043e03e441b8843107a1f643b587d1105e0cdc0e840fd930e01944b4888f0142007c3298339060a0a7c075801108ea105401483b30d8a0e740a8836901d60c742598aa71b5a348c1e2822b045a1acc1728dcf07bd02fe3298339008e02fc412876b047500be09486c5003e092c182829f18a61b942cb859f037e00bc134821f017e1a0c33d82bd01f102fe0948555008e02fc40d87d9062d03e62aa833918a61b942cf854109ba1ebc396877508de0b5c2e384770fc601540298779187902fe36286530672011c5fb816110490286075898700ca01d6474831d146e08ba032c88f12d203ac00882130852094c1fc86e7108620f441f87890ef2200c3ad80650672194c1d58c3518de2dec023801f0eee0bb425f8683014201d416b876d0e490196214825311d20aec11283550c5213fa008c0eb19ba01940088429063a041c61684b310d204e40a0401184a60fe4008406599ba03ac032829f060a018c07c8429099e21942a88125017e256443f801f02a212cc55380fd021e09a422a8643045605041c083cb0cee041402340bf81d60c74329824b0b4a365c64280bf028a302441b88430282111c22e871d0ff21d941e581b1191a070c13a81c4824b214c45088a91156007c2d28d9d09ee12cc3e88ad081f3194c19c830507f208f42b48cc9079a0d8430786770cea02ec455406599ba03ac04c831d003a025451b8d5500e6019409b85dd0aa2096c0a080f91302279c0a884b3154e03f45d640f98d8a16946cb8837108620f442087d90fa21fe45b181b1191a32c40b583f3108a1e6c362812514f2105c1ae85cd01f105ae075815109662a9c07e883a826f19fc3268137130232fc424884d100226c43ad8d9905d61b9a09bc64d0b4a365c2ac8d81026e3214020895d0172249a04cc42904a60fe4373874f10861e2404c88e102d606da04cc0eb00c601cc04c8aef186605441bb892501da226a057c305003e054419080af044210a2057c29f07f208f416f80af0f4d097618e803081731b1441f875b107a200c41b8845135619fc308864d1b32301c13e86930d220e7c05c4135882a10a412988e9044a0be409a424d8a0209745de8290829f23a408f88b080cb35ec0a7405f80c6017c03241e38ca619340dbc1e311d104d629b80eb143604d40348c7880b31054422878b082e15b45328059036d08be6d68a15045d02c607980b1145d02be4c3803704162884057817900cb01943714249820e0e6c4fa82a2838f044440b4197879a206c412881d0f161e2460482270b5204720b7c29b0696134c1a18191032e071c068411f8416047a095c2f91995041619c86530496209440e876b100226c46048249180618b409585a9049900a618e820b020a0e54504839b06d609a4014802f02de06fc068858f157104be1ae812f0769040e0fa85ad01ce156457d8a111672357c29284f509ce26342e48457082a16e4081849080072384001892483d701a417c8a210bea21b433981ea844b10a415d800705822bba0aec42905760b0415489b4823f00dc2fa4103823e057207bc10301ee205a0e3c07f102d068611c829f19de0aea060c09715b603020abc3bd165a0eea00cc98d085224b400c898681f701f40e380fb037d04be1e983d5059208940be82aa81370d7407385b106361bb43e88837108621043cd809b0eaa0f4c1ea8c8b059a0b4416483a5025e136c0d084590e0e149412a81570e1d085e205803083c7018c44a4173801a038c45840d3842e01f403d80d1016e05e40b7856b164d01ee03e81bf01a206540c985230a4e01ec069416984160a6c22184d303220f7416d82f501a206ec08180f7085d034e16d842e80030a1418f803702d205e40b981b90906034c0f18000833f06440cf425d8cca198c280419d86ea067200cc0ed0032323a0dec9ab0f16156c0de804882770ac409d423187660da41ee85490ac60b6411886b10cda13020aec04d02b9096e0f4827884b3203c0c880968443041c5044201841e025a0fec4d1010502d659380d080f701ec26684c3016a0c1a0f5c2b90c8d079e272844283b3156c300858b019104ee083832b050a04ea098c4c7091a2d8424a40c98262032402441cf832a09ba0e3c07d037506de2e4811f0b71067e0dd82f507b903ae4a98023804603aa0b4c037050a14d2080c6e70dca0fdc095837b0c9a0bcc308869109d617c42f981010e861ffc6cc862500370e1400d816482031934349861109561e2c4d581671aae0cfc13d877d0ede0b4c2a040238c9a0404483819f003a01cc1798d7514e2246c14f861110de008c044c67f106e20fc4d588450eb609f460381691769008e044894b0202241c6ba86e7195e008a0cfc64d0202241c255886f11ae2f8c3ff8803108a20f440f818f0cfe073a0cec21705b60b8c0ca83e4820335d408088d719d602244a581010d5e099c1f48d7511ae177457b82630e9e0cbc13882390cb60afa080c00d060a03ae04488691295035642284ab0b9e155c06a86770de503563ec878b0252173c4f0830f094d032e2b98503068a18ca064c1e709e1031e0c98562815f017c08181788113032c0638907015e235c1e680ed049e02244a680c907161e144d18be3099d032605788d7018e241c1278653095621bc351835706aa138c3ff8803108a207c39a867f0192)) (q (ReplayFast.packedGroup 6 0x1d944248c1d134620f41138c030c5a138c61a86e50d4212f42da85850b061bdc20f827f0e662414028805303f6056a03cc009010a001403c8428810b00bc004865300f210a40068173125a022c1e5815106ba0fd420b824114f220dc2e4878b037a0212045c00900f20b3c21440058816003400285c31bf1021656e898c808719fc3ff880316a2211440f80430e6901ee046881480f30fec039c02f053e08f411b82de80e31b7c1714031801204ea017c02f0062235a027ca8f033a013a02ec6b30dc227c2018c02f046e23a2017c05d003a254c034801d0012086408f802f09fe10a45f783fb00620a74277405d81d60ac40048237116225a444782bb000e085c2148c49008a0a14109805d02a200861bd8417004101761a383b9008e0124027404587f62a6c022404f837e14d40dc807f0326113a026c00d042d012607f81c6808f067428a86e10dbe02045c1403b81fe044440a4003800600ec04a88d910b6238444a84291b2e156468180ed095620dc421883f15d2325c6d788450e3e1d6c12b82450c46116427c84fb014e07e42f28b4718b20c345fe403b800603ac0048cdd001a10a40238049124a1b4400483470cb6013414785bf0075013602384ab0012193433f8d55130232fc424884d13621d5c373816d038224e2025c691197a20741c28bd480930e7466e8009001a000c0758429008e22a468183470cb601240258d5503b62604026814913c2173c06a80e90536104c20f841d0e861fcc221818103da058a026c39d0012076c4c0814913c2035414d84130e86079a025c5510bb901261aa8009001a340c4ac887f09561844326867f0112040440d8845139a32fc27a8222808f12ac004800d086e365c2ac8d0301da20dc421883d107e2ba464b8daf108a1c7c401875b0c46111c22c84f909f62fa405381f91a8e091c03c86f4807707a42a181e502ad000e004814701c610a400188e911b2216c47085a51b2e20dc41e883f1082078c03188450fa2200c3ad87f9151a19fc2f68bb5180e366434985ef01c21c2c435400399ba018c0758009068e038c21486110c9a00ec43f800301121d24373829b041624e4299809d00fa01ec28a81328077193430880eb00120d1c2d28d971b0220f40208803011206846cc4039841605e407b8031851213ba017c2190569009617c8475082a033423284930a160184229401f87c60cb2008c07501d500260048011004a21a2008c00900220ff43738837108620f441f8841108a1de43b588030eb61fe401282ef005e092c19c865319522ea42708be1186a31bc02382ed1afa12fc31684e70c1e19dc3418457070209c4156803d009a007c24b82d70aa209ac3b785ad175e02aa017c00901d608dc00480eb004a018c00883fd0dce21043fc883d0fa2210c3aa871f106e16b404c80950bba096c6aa80730aa207bc0e1802f1152012c4c0402f8fb21b1422585ad03ee21141fe843715f62d8c0fa80e704061a8427c85ab02ca01c46a38b5d08660b2c330402580220ff4373883f0eb620f44018837108a26ac00480eb0cfe184432686c10e9e2bdc6038da7197a36fc680862506760ba425b873d175e08da009c23701d500260088969111e0ff43738843107a20fc3bc88030eb60024287802504960ce4329801f186a011c6c882ed18de18b425f868300e2004a012c0090a1e00441fe86e710861de441b88450f361e2c447896901d623a415d86c5005e0ac401d82f9004a00c402e83ff1162054420b835d16d2306401c8363009e05fc4c68129025e346c19d828105e21d7412a870680771b9c41e88030cfe1844326874f15ee32f4312825506761b52017c2bb001200441fe86e7111e25a407580b9004a00c41ff815114f212242e480491319009647482bb000e0024287801107fa1b9c421878901d610a401783550c5207aa004c01107fa1b9c41f875b107a200c4218779106e223c4b489870012092c19c8653003e32a45d483ab186a011c17684bf18061a0c16b87710ee61c243dd808b093e061c61084ec801300444c385b107fa1b9c4218755106e2114447896901d623a415d80070d8a0284057842901620be402e88b101ce00ec4c68475019a105417b802502a20ffc0278413001219cc1ec85f90caa27b419283dc801303ac1ff83b3001207b430683a1034a0a34170854502f60afc359850c809f1bdc37a85c90cee1952012c0e70b620ff437388430eaa20dc3cd883d082e021404d803904aa1174027802480bb0be410c847300d201740bb8817147a15f2058c6c50dce20dc42286110e9e2bdc5da828b0486095419d83b6815f0d5405840a1857623a44c3801107fa1b9c42087f9107a1f44421871f0f12223c4b486750172263417c8103026a02f4458406593363892014c55509ee2b746538309184e1e342ea846f0c26267c3d78c250a8100460758011046e03ac4b4888f0052143c057802901d60aec003814f028e0974017c4290582121a014c88f12d203ac0088213130e019418e80a1053e0c1400f8151005200bc0a08dd30df2108c5398295052e110c6d6834f016602dc1cd8419037e0344173870506820834641402f81d600444c3806501420a7c4b4888f003e00a445886530672092c182831d042603f44c683cb017e1a0c33d80f9073600bc41b8843107a1f643b587d1105e0cdc11d81d081f3) (ReplayFast.packedGroup 6 0x77200bc88f12d2002400980e30852008415d4013802603ac02880091162006415d8035002e01d42148a9301da009e3728843107a1e244018e230715005e00080eb003224b401a83d10576223c4b488b100a2084c004829b0b2e167c2d7807301ae0acc2148a930956009c2a885550a2e1444329898d0b121ffc4048803108a1e2440f838b0e6a1a8c33f80330902005c08d402780320aec004803500a203ac14d82130b2e01cc1598a93085216bc2cf83d1111e25a4458865313a6117428980330c22009a019c6530c4e200c40f87ff095621144e6835906b6179433d8734804f002401a8051000203ac14d82130b2e01cc15984291162006415d8a9301ae24b432989d308ba115c21180490b5e167c1b7888f12d21a8c226838b0186033c08d898d00fe00cc0138475082a06ec17f81af05b20f6c12c40498536067c2694035803224b415d88b100a205440248025085203b43ea4025916203ac109800905361b94604883d0fb620744018035004a0c9c1918341170619740298555131a12041518bc280a71f444018653186a0eac4478969001206c463f871108b213740ef84f901ae0e6c11c82a309c6120434d898d0baa0c52024c151003224b415d88b100a20194014c59701d6084c004829b00521ffc40d8025006b194c33f8d990d260cbc150844308260c62014c00901d6165c1098025108a26ac1b3800905362ed46c5841304e2110c25081bb05f62f0a012c36704260a6c6e980290c860092014c36704260a6c017847503e603ec1e740259b5a06fc0dc807d03e6099200cc96911620144075800900a601d421480ed0032194c575877f0f0e1e144cd878b0f06268c3ad883d0756162461a86e50a2e012200cc001001203ac028805300ea1b141ce888f116223a401480190dca20dc42280250c221934044402588ea002400080eb05360d1c023821305f21054012807308d204c2014c00900a203ac14d805311d20d1c023807508520d54362839d1162084c2cb8073005215442aa85170a22263401a87ff029a002417c834507661adc35d86b30a1609342a784f2806b21144e68611004900a60048051000203ac14d821300a6165c039807508520d5445880ed0d8a0e744b480290e861dfc3e687ff1036057407a80350c4628c455e898d09ea11d43268344806b09141aa80ed15f2012428986210d4d00a6004805101d60a6c10980530b2e01cc2d7859f00ea10a41aa86c512d226ac42280290c2219fc4e6864d09ee021c1434029908a1f643c5800900a203ac14d805311d20d1c023807508520d5445880ed0d8a0e744b48025131a13dc09480290a7e2734253841d0c2a0662012c475082a0ecc69186b70d761acc2858025006a13ca03ac21305360da41598073064e0c8c5c180c705460e6a029c8b102a2014c032c42901da1e4a029c15106ba223c4b488b100ea194c63d8065131a014c3a187cd0ffe206c41b8c3507561b94629859f00f2145c288851918d216042f287ef024229943c6878f0e5e212c0c285db0ad901e61d58653186a0d745d1888f12d222c4028807901ba146c2fe40798d8a1274628849b03f61e3c4258bfa80eb03ac028807480e706fc0dc808100fe064c0ca8b8300e2205a032c35d082e13dc014830903e2309a028c0eb046e0194028892d00cf03ac211836f116216c400483b903822154138898d1b0200ba032c0eb046e0194030806500a2019c1b488b101ce223c4b4829f0d8a0e742d880eb00120ee432988550dca263441b883d107e26ac42287d110061d6c25480f1154a30d423a80791bf608c43388425099a1834039406780a2019445880e7111e25a414f86c5073a16c40758009077221543728653131a20dc421883d107e26ac42287550fa2200c3ad84a901e22a9461a8067076611d420a8079046201cc1c485450872142c1894079935612a442286530d8a0e740bd89ed0e6e17e4210802b0b9213d42c340738826027437b84190531019e0758009077207b4103860d09a6109416c8231060605ec03681a280cb0144004805d001a386c0c4405d801223a402e84c50851017602288b080a30544028805d00c3002c214405d82a20fd42d88051000203ac004800d02e6102c0a186ed131a20dc23a8053125a0d9c36b8209090200bc151843b087207cc1cd84190232009c5b640538f1600240b986c5031a0162028c5b100a210a407987d480a30fd42d880eb0012003404a825f08160aec1a386ed106e1e2c3cd878107d609c416384e904220c04030806703f901260b380a3014a02a40b240379b160a9c3d94031806e00241a584430826316437b809f18320fd401880ad0bae0d941288afc806f0fd42d985a100633064004809f0696110c2098c59174e13740be877505aa0f5a017c53d0436074a015c5e50e0e31645fe833d0b790006075800900620c7c10c802b050a0a6c01b804f000100ae0188219063e00bc004804908520fec255801d111e25a4549874f0dce078411e8837107a1a8c30a87a70f362114032821d005603bc06f81510dc61c2460c81cd013e135a024c40b021a28a4085839a806301e401884290426002414d8285056201cc1f78151009e035c088868b01fe014421184fd00ba06740e780490d8e0dca028c02f079a194c12784ab0a1e002403d835515d608a45d1877f0f0e1e144cd878d0e8a))) (q (q (ReplayFast.packedGroup 6 0x5400b85970036007c007c001001600244c3800d0312340c119824f0c7605442118a7b052e008c0ff8049001d008e1008122803f00044348cdc8037194c00ac001002200240038003009a062425580150dca20dc41f8841135621143ad87f910d21844326867f0bda2ed45468da70d2601ac02d40158022001c0048001000601340c484ab002e007c326867f18ce001c33f864d0c2200042d480090006013468181890956002c00a8c07199e214442484eb0be61c7c40089b10c4e189400d86e6803f0044003800110d2000a00ac0090002000c02680071a061b440c485e90bd61a4465e804b104a00540a8871f180229ca008c009002e00a400f804d08520004008892d11a6340c434802312320fbc1bd874f004b098c57b884304ae0c2c3c4813e804700241a3829b07a2023401d802303fe083c21d809705b20f740d5819302262052011c009053600ac22185970826354437240118012005c014801f009a10a408a80110c220f243268023044e1e446d340238cfe193430883c90002002c00480890dce1b94080881b104a20744d588450e3e20046c58bb5180e36641d385e70bd60e140af4011802e0024014801f009a10a41e480110046049c1bd883710861e2c3cd88450f12089c062402380120a6c01181ff041e134c04e809705b20f740d481ab035a0bfc2b9806e8047005c0a380090046044407f8025005a032c471859d0fe100b61e48009053600044f084130092110a012c3310a562172011c331002e0f240008009053600ac2cb86e5106e0bbc06a80231a76238a011c2ef0e8d007e00b802900120a6c00f80230c9e1b043088001002e0f34127818f10ce065c119867f09c627cc39a401f802e00a4004829b003e008e1248428803f005c0148011002e0f340008009053608cc0a8801f10ce023401d8023124e155c2e780250b2e00ac0ff820f09a6025c04e82d907ba06ac0c981c905fd0096329824f079a000400580271a161b9406d80e9033620f448288031869007e0008653032e05d412783cd06aa2e8c00f859b0b52009457580d7004600b401f803d00820bf2016cb2300ae000400f85a9079a0d545d184ab023a1e343b285c107860e9c11f40258efe00943c58226805700242b9804e803f194c12783cd003e30243b2812c8053002c000800910fe24944c380030d8a0f2c0068189049e194c1aa8197174605d400f859b0b52009408e805715d62c8c3c68765109200ac2e083c304e6052c294402580021dfc3c28845134617846018540803f0f2c1aa8ba30ca6093c36280270dca302406d80e9107a1e343b288030b820f0c61a827e802f00a400b801f001622a445886d1004a34ec44a40258cfe22c40048173085200041278be30e9e1ffc00a8845197e0092014c0170052007c44d800110a618440048173085222c41aa818f0c9a0224372837b0b2e1a2c31988ab0b9e0c4427a8d3c8053002c4928001001205cc214818f0005008601088a8803b223c00e8852804b00240b98429001622a445888ab0d16008e2ae85030c6614c42cb84571a1500860318986802f002c00b801f8002007466e4019925a007444d4017915221a445840138eba136c02a833d187d002e00080090026004400681890126004c0048011001a062412780010b4a002c00b86531a16365c6048457106e20f440e880317c6138c19882ef0c1e039445585670176105433b8dcd0919005e0048011001a062401180130416005c1e3801f123a006200fc013001200440068189049e008c10e815107de0cd200cc013002200042d288670ca63024031880d103a212454681d5180d005e28780110046082c0098009001a062412780010b4a11f40a88169043a027406980d7004d004e28780030001004666e8001800203ac0088237130d00460758237002e004c075800900320aec4748007068e0b04205855f04be035c008805d0b6205441fa86ed106e210c3cd875507d60b1c108830100da134401681a7010607b4048808f086a110a008c019002e004c00380110581006600b88b1111e25a400980eb00120a7c1e58cff125a102c1b38653003216c4073806710aa1b940a8898d106e210c41e83f50dae1e6c4d588450eaa1f44401803701e230d4552802f03e610ec04f803100ee1a740ac8ae48033004c00b88b1079624b414f8cff01d6002403a80290049005e00480e3002e0aec00c801f02a2105c21483fb01e60d5444789690012273c36d883713aa091412b879b108a05fc1f582350add007e00480e3085200641fd80f301d6005c474834705760d5410c83b90a66104c3738837108621143c48bb5071a08e409540198012005c47480eb04320a6c2998413003205440848837108a2ed403484730071006610c88e9053614cc1a38007008e109404e80f7039601f405a89ca802f0024071842901d6086400987a7043a05441f78a930db61d3c06b805f056d004e009801d0012004c0718429095603ac10c8017077204f44968019152600840c18653031e009c60480d70f1a1d940398473064e0c8c2348171170609c436f82dd00e205bc01983dd032206d400f80c08067081404e40218012004c07180610033002400980e3085203ac00b813d125a0d541dc821911d20d1c299809d0a9a01f4023821501ee11a403940178012004c0718151002e2a4c21483ef1536) (ReplayFast.packedGroup 4 0x6ca003c00901d6001421484ab001e0004003867f0c9a16b41fd874915ee098c41b883f1082010418585ed108a1d6c3fc806b03ad001e43480068027002c009800f0012261c0068189124a000400183c7002d004e0078001002610a400f80150032340c1fd823d001e00041fd8749004a06ca00ac01f002610a400a800f078e000400bc24f0909005632680010c22003c0048015003a02243a44015808a003a009c0eb001200340b98217125a0f2c0098c7b059e0542009c009001a24b4362800902e60034075821707960004007888f01b2263400981511ace016441b4013801200340b9888f01d6085c000800f01b2263400081d90dc20322007c0eb001e004622489690022193456c89ad1b950046005886912b1003e008839d002e005400780130c9e1b04000800b001221fc4c3800d03122f8c6818233022d004e00a800f0c9e1b04008839d002e00240028429079a2f8c1198042801f00540008011002e002414d800b0036004c43f8987001a06243298d030466342c12786e5001e0544013883d06de108c06d80e91006163427e8c35096a2162009c01b002a0004008839d002e0024002842909560f34127847d0ca6051401386e518121fe406d80e9107a1d9440e8849100604b439a8c350d061c1c0a98013055e0554035401b8022)) (q (ReplayFast.packedGroup 2 0x54010400581d6005c0048013000a10a4003800f849e003c1fd874e802f21a400480eb00260014214800f002e22c40c5815106ae0fb44478007049e12ac0008749106e210c41f879b108a1e243ad8dc918360e3407780df0ca6078430a81750bfd005e009800901d600142148007002b093c0078001079a) (ReplayFast.packedGroup 1 0x440038009001600144c3800d031200040078002800f00240058005130e00340c480010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h32 h50 h56 h58 h60 h62 h63 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1528,(R u128 Z2471 128)⟩,⟨⟨Z293,Z3922,Z293,Z293⟩,Z940,(R u100 Z1854 100),(R u56 Z2813 56)⟩,⟨⟨Z476,(R Z4014 u60 60),Z476,Z476⟩,Z1124,Z2086,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z606,Z4132,Z606,Z606⟩,Z1300,Z2272,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),(R Z1574 u32 32),(R u50 Z2551 50)⟩,⟨⟨(R u7 Z338 7),Z3946,(R u7 Z338 7),(R u7 Z338 7)⟩,Z971,(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u71 Z1167 71),(R Z2141 u58 58),Z3351⟩,⟨Z654,Z1346,(R u62 Z2339 62),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z869,(R u128 Z1652 128),Z2642⟩,⟨⟨Z386,Z3967,Z386,Z386⟩,(R Z1020 u92 92),(R u101 Z1932 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z540,(R Z4062 u60 60),Z540,Z540⟩,Z1209,Z2195,Z3410⟩,⟨Z705,(R Z1391 u92 92),(R Z2376 u126 126),Z3668⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3902,(R u100 Z183 100),(R u100 Z183 100)⟩,Z902,(R u100 Z1749 100),(R (R Z2722 u54 54) u61 61)⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,Z1064,(R u101 (R u71 Z1997 71) 101),(R u121 Z3150 121)⟩,⟨⟨Z570,Z4089,Z570,Z570⟩,(R u57 Z1251 57),(R u100 Z2254 100),Z3505⟩,⟨(R u71 Z745 71),Z1496,(R Z2432 u127 127),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,Z1534,(R u128 Z2480 128)⟩,⟨⟨(R u7 Z316 7),Z3926,(R u7 Z316 7),(R u7 Z316 7)⟩,Z947,(R u100 Z1860 100),Z2845⟩,⟨⟨Z480,Z4021,Z480,Z480⟩,Z1129,(R u121 Z2102 121),Z3321⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,(R Z1311 u58 58),(R u101 Z2304 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z833,Z1584,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z342 7),Z3951,(R u7 Z342 7),(R u7 Z342 7)⟩,Z981,(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R u71 Z1174 71),Z2152,Z3375⟩,⟨Z679,Z1359,(R u62 Z2343 62),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z876,(R u37 (R u1 Z1672 1) 37),Z2646⟩,⟨⟨Z410,Z3973,Z410,Z410⟩,Z1025,(R u101 Z1937 101),(R u57 Z3014 57)⟩,⟨⟨Z547,(R Z4069 u32 32),Z547,Z547⟩,Z1220,Z2219,Z3437⟩,⟨(R u7 Z716 7),Z1397,Z2382,Z3694⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3906,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z913 u114 114),(R Z1763 u114 114),(R u101 Z2736 101)⟩,⟨⟨Z454,(R Z3996 u60 60),Z454,Z454⟩,Z1077,(R u56 Z2025 56),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z576,(R Z4097 u60 60),Z576,Z576⟩,(R u121 Z1268 121),(R u100 Z2258 100),Z3512⟩,⟨(R u71 Z751 71),Z1500,Z2437,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,Z1543,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z321 71),(R Z3934 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z954,(R u100 Z1867 100),(R (R u56 (R Z2880 u54 54) 56) u64 64)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,(R u7 Z1141 7),Z2118,Z3327⟩,⟨⟨Z628,(R Z4150 u60 60),Z628,Z628⟩,Z1322,(R u101 Z2317 101),Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z849 65),(R Z1603 u127 127),Z2606⟩,⟨⟨(R u71 Z362 71),(R Z3957 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z995,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨Z523,Z4051,Z523,Z523⟩,Z1183,(R Z2167 u122 122),Z3384⟩,⟨Z684,Z1365,(R u62 Z2348 62),Z3645⟩⟩,⟨⟨⟨Z153,Z3886,Z153,Z153⟩,(R u50 Z880 50),(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z422 65),Z3981,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,(R u101 Z1941 101),(R u121 Z3029 121)⟩,⟨⟨Z557,(R Z4074 u32 32),Z557,Z557⟩,(R Z1232 u120 120),Z2223,Z3449⟩,⟨(R u7 Z723 7),Z1447,Z2389,Z3710⟩⟩,⟨⟨⟨Z264,(R Z3910 u32 32),Z264,Z264⟩,Z917,(R u100 Z1799 100),(R (R (R Z2800 u114 114) u120 120) u126 126)⟩,⟨⟨Z458,(R Z4002 u32 32),Z458,Z458⟩,(R Z1102 u54 54),(R u100 Z2055 100),(R u63 Z3231 63)⟩,⟨⟨Z594,Z4116,Z594,Z594⟩,(R u121 Z1276 121),Z2262,Z3521⟩,⟨Z765,Z1508,Z2446,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,(R u63 Z1568 63),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3942,(R u71 Z330 71),(R u71 Z330 71)⟩,Z964,(R u37 Z1873 37),(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,(R u7 Z1149 7),Z2130,Z3335⟩,⟨Z644,(R Z1339 u122 122),Z2330,Z3585⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,Z864,(R u128 Z1641 128),Z2618⟩,⟨⟨(R u71 Z367 71),Z3963,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1000,(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u56 Z1195 56),Z2191,Z3390⟩,⟨Z701,Z1386,Z2362,Z3661⟩⟩,⟨⟨⟨Z178,Z3898,Z178,Z178⟩,Z891,(R u50 Z1729 50),(R u100 Z2683 100)⟩,⟨⟨Z441,Z3985,Z441,Z441⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R u128 Z3084 128)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,(R u57 Z1244 57),Z2236,Z3469⟩,⟨(R u71 Z736 71),Z1487,(R u63 Z2401 63),Z3716⟩⟩,⟨⟨⟨Z284,Z3918,Z284,Z284⟩,Z926,(R u100 Z1849 100),(R u56 Z2807 56)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,Z1109,(R u57 Z2070 57),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4122,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1288,(R u100 Z2266 100),Z3534⟩,⟨Z776,(R u62 Z1518 62),(R Z2460 u64 64),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,Z1529,(R u128 Z2473 128)⟩,⟨⟨(R Z295 u69 69),Z3923,(R Z295 u69 69),(R Z295 u69 69)⟩,Z943,(R u100 Z1857 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,Z1126,(R u121 Z2093 121),Z3317⟩,⟨⟨Z609,Z4133,Z609,Z609⟩,Z1302,(R u37 Z2278 37),Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z817 1),Z1580,(R u50 Z2557 50)⟩,⟨⟨(R u7 Z339 7),Z3947,(R u7 Z339 7),(R u7 Z339 7)⟩,Z972,(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,(R u71 Z1169 71),(R Z2142 u58 58),Z3352⟩,⟨Z674,Z1347,Z2340,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z871 50),(R Z1653 u92 92),Z2643⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,(R Z1021 u92 92),(R u101 Z1933 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z541,(R Z4065 u32 32),Z541,Z541⟩,Z1210,Z2205,Z3432⟩,⟨(R u7 Z710 7),(R Z1392 u92 92),(R Z2378 u126 126),Z3670⟩⟩,⟨⟨⟨Z184,Z3903,Z184,Z184⟩,Z904,(R u100 Z1751 100),(R u101 Z2729 101)⟩,⟨⟨Z451,Z3991,Z451,Z451⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z571,Z4090,Z571,Z571⟩,(R u57 Z1253 57),Z2255,Z3508⟩,⟨(R u71 Z746 71),Z1497,(R Z2434 u127 127),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,Z1537,(R u128 Z2481 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,(R u100 Z1864 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z481,Z4023,Z481,Z481⟩,(R u7 Z1135 7),(R u121 Z2106 121),Z3322⟩,⟨⟨(R Z621 u5 5),Z4142,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1312 u58 58),(R u101 Z2307 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),Z1585,(R (R (R u50 Z2566 50) u54 54) u58 58)⟩,⟨⟨(R u7 Z343 7),Z3952,(R u7 Z343 7),(R u7 Z343 7)⟩,Z992,(R u101 Z1896 101),(R u121 Z2936 121)⟩,⟨⟨Z505,Z4045,Z505,Z505⟩,(R u71 Z1175 71),Z2156,Z3378⟩,⟨Z680,Z1362,Z2344,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u50 Z877 50),(R u37 (R u1 Z1677 1) 37),Z2647⟩,⟨⟨(R u65 Z415 65),Z3975,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1027,(R u101 Z1938 101),(R u57 Z3015 57)⟩,⟨⟨Z548,(R Z4070 u32 32),Z548,Z548⟩,Z1222,Z2220,Z3439⟩,⟨(R u7 Z719 7),Z1402,Z2383,Z3703⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,(R Z914 u114 114),Z1765,(R u101 Z2740 101)⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,Z1087,(R u56 Z2031 56),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z579,(R Z4098 u60 60),Z579,Z579⟩,(R u121 Z1270 121),Z2259,Z3515⟩,⟨Z754,Z1505,Z2439,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,Z1553,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,Z956,(R u100 Z1868 100),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z485,Z4027,Z485,Z485⟩,(R u7 Z1145 7),Z2122,Z3328⟩,⟨⟨Z631,(R Z4159 u60 60),Z631,Z631⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z851 65),(R Z1604 u127 127),Z2613⟩,⟨⟨(R u71 Z363 71),Z3960,(R u71 Z363 71),(R u71 Z363 71)⟩,Z996,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,(R u56 Z1186 56),(R Z2168 u122 122),Z3385⟩,⟨Z685,Z1366,(R u62 Z2349 62),Z3647⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,(R u50 Z882 50),(R u101 (R u65 Z1703 65) 101),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R u65 Z424 65),Z3982,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1044 u5 5),Z1957,(R u121 Z3039 121)⟩,⟨⟨Z558,(R (R Z4076 u32 32) u60 60),Z558,Z558⟩,Z1235,Z2224,Z3455⟩,⟨(R u7 Z725 7),(R Z1469 u61 61),(R u63 Z2392 63),Z3712⟩⟩,⟨⟨⟨Z267,Z3912,Z267,Z267⟩,Z919,Z1817,(R (R (R Z2801 u114 114) u120 120) u126 126)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,Z1103,(R Z2061 u120 120),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4117,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1277 121),(R u100 Z2263 100),Z3524⟩,⟨Z769,(R u62 Z1509 62),Z2450,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,(R u63 Z1569 63),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z332 71),Z3943,(R u71 Z332 71),(R u71 Z332 71)⟩,Z966,(R u37 Z1879 37),(R u57 Z2920 57)⟩,⟨⟨Z490,(R Z4035 u32 32),Z490,Z490⟩,(R u71 Z1158 71),Z2135,Z3336⟩,⟨(R Z647 u69 69),(R (R Z1340 u92 92) u122 122),(R u62 Z2332 62),Z3589⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z865,(R u128 Z1642 128),Z2619⟩,⟨⟨(R u71 Z368 71),Z3964,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1002,(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,(R u56 Z1198 56),Z2192,Z3401⟩,⟨Z702,(R Z1388 u92 92),Z2368,Z3663⟩⟩,⟨⟨⟨Z179,Z3899,Z179,Z179⟩,Z892,(R u50 Z1731 50),(R u100 Z2693 100)⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R u128 Z3095 128)⟩,⟨⟨Z567,Z4086,Z567,Z567⟩,(R u57 Z1245 57),(R u100 Z2251 100),Z3477⟩,⟨(R u71 Z739 71),Z1493,Z2404,Z3718⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,Z932,(R u100 Z1850 100),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z470,Z4009,Z470,Z470⟩,Z1114,(R u57 Z2074 57),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1294,(R u100 Z2267 100),Z3545⟩,⟨(R Z782 u32 32),(R u62 Z1519 62),(R Z2461 u64 64),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,Z1531,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z306 7),Z3924,(R u7 Z306 7),(R u7 Z306 7)⟩,Z944,(R u100 Z1858 100),(R u63 Z2817 63)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1127,(R u121 Z2096 121),Z3318⟩,⟨⟨Z611,Z4135,Z611,Z611⟩,Z1305,(R u37 Z2285 37),Z3568⟩⟩,⟨⟨⟨Z61,Z3832,Z61,Z61⟩,(R u1 Z823 1),Z1581,(R (R (R u50 Z2562 50) u54 54) u58 58)⟩,⟨⟨(R u7 Z340 7),Z3949,(R u7 Z340 7),(R u7 Z340 7)⟩,Z973,(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,(R u71 Z1171 71),(R Z2143 u58 58),Z3372⟩,⟨Z675,Z1355,(R u62 Z2341 62),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u50 Z873 50),Z1659,Z2644⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1022 u92 92),(R u101 Z1934 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z545,(R Z4066 u32 32),Z545,Z545⟩,Z1213,Z2217,Z3433⟩,⟨(R u7 Z713 7),Z1393,(R Z2379 u126 126),Z3689⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3904,(R u100 Z185 100),(R u100 Z185 100)⟩,Z907,(R u100 Z1753 100),(R u101 Z2732 101)⟩,⟨⟨Z452,Z3992,Z452,Z452⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z572,Z4093,Z572,Z572⟩,(R u57 Z1254 57),Z2256,Z3509⟩,⟨(R u71 Z748 71),Z1498,Z2435,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1538,Z2483⟩,⟨⟨(R u71 Z319 71),Z3930,(R u71 Z319 71),(R u71 Z319 71)⟩,Z950,(R u100 Z1865 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z482,Z4024,Z482,Z482⟩,(R u7 Z1137 7),Z2112,Z3324⟩,⟨⟨(R Z623 u5 5),(R Z4144 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1313 u58 58),(R u101 Z2310 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z843 65),Z1590,(R (R (R u50 Z2567 50) u54 54) u58 58)⟩,⟨⟨(R u7 Z344 7),Z3953,(R u7 Z344 7),(R u7 Z344 7)⟩,Z993,(R u101 Z1898 101),(R u121 Z2937 121)⟩,⟨⟨Z509,(R Z4047 u60 60),Z509,Z509⟩,Z1177,(R Z2164 u122 122),Z3380⟩,⟨Z682,Z1363,(R u62 Z2345 62),Z3641⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,Z878,(R u37 (R u1 Z1678 1) 37),(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨(R u65 Z418 65),(R Z3977 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1028,(R u101 Z1939 101),(R u121 Z3027 121)⟩,⟨⟨Z549,(R Z4071 u32 32),Z549,Z549⟩,Z1225,Z2221,Z3443⟩,⟨(R u7 Z720 7),Z1408,(R u63 Z2385 63),Z3707⟩⟩,⟨⟨⟨Z247,Z3908,Z247,Z247⟩,(R Z915 u114 114),(R Z1787 u36 36),(R u101 Z2742 101)⟩,⟨⟨Z456,Z4000,Z456,Z456⟩,(R Z1098 u54 54),(R Z2033 u36 36),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨⟨Z583,Z4114,Z583,Z583⟩,(R u121 Z1271 121),(R u100 Z2260 100),Z3517⟩,⟨Z758,Z1506,Z2440,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,Z1564,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z327 71),Z3940,(R u71 Z327 71),(R u71 Z327 71)⟩,Z958,(R u100 Z1869 100),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,(R u7 Z1146 7),Z2126,Z3332⟩,⟨Z635,(R (R Z1337 u92 92) u122 122),Z2325,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z853 65),(R Z1605 u127 127),Z2615⟩,⟨⟨(R u71 Z365 71),Z3961,(R u71 Z365 71),(R u71 Z365 71)⟩,Z997,Z1905,(R u121 Z2941 121)⟩,⟨⟨Z526,Z4054,Z526,Z526⟩,(R u56 Z1189 56),(R Z2169 u122 122),Z3386⟩,⟨Z687,Z1367,Z2351,Z3649⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,(R u50 Z883 50),(R u101 (R u65 Z1704 65) 101),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z428 65),Z3983,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1046 u5 5),Z1958,(R u121 Z3040 121)⟩,⟨⟨Z561,Z4082,Z561,Z561⟩,(R u57 Z1239 57),Z2227,Z3458⟩,⟨Z728,(R Z1470 u61 61),(R u63 Z2394 63),Z3713⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3913,(R Z269 u5 5),(R Z269 u5 5)⟩,Z922,(R u100 Z1845 100),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,⟨⟨Z460,Z4004,Z460,Z460⟩,Z1105,Z2064,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4118,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1279 121),(R u100 Z2264 100),Z3525⟩,⟨Z771,(R u62 Z1510 62),(R Z2456 u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,Z806,(R u63 Z1571 63),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3944,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z969,(R u37 Z1880 37),(R u57 Z2921 57)⟩,⟨⟨Z491,Z4036,Z491,Z491⟩,(R u71 Z1163 71),(R Z2138 u58 58),Z3337⟩,⟨(R Z651 u69 69),Z1341,Z2333,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z866,(R u128 Z1647 128),Z2620⟩,⟨⟨(R u71 Z369 71),(R Z3965 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1017 u92 92),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z535,Z4058,Z535,Z535⟩,(R u56 Z1201 56),Z2193,Z3403⟩,⟨Z703,(R Z1389 u92 92),Z2370,Z3665⟩⟩,⟨⟨⟨Z181,Z3900,Z181,Z181⟩,Z895,(R u50 Z1732 50),Z2700⟩,⟨⟨Z444,Z3988,Z444,Z444⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z568,Z4087,Z568,Z568⟩,(R u57 Z1248 57),Z2252,Z3500⟩,⟨(R u71 Z740 71),Z1494,Z2409,Z3719⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,Z935,(R u100 Z1852 100),(R u56 Z2810 56)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,Z1121,(R u57 Z2076 57),(R u128 Z3309 128)⟩,⟨⟨Z602,(R Z4126 u60 60),Z602,Z602⟩,Z1296,Z2268,Z3546⟩,⟨Z785,(R u62 Z1520 62),(R u128 Z2464 128),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,Z1532,(R u128 Z2477 128)⟩,⟨⟨(R u7 Z315 7),Z3925,(R u7 Z315 7),(R u7 Z315 7)⟩,Z945,(R u100 Z1859 100),(R u63 Z2824 63)⟩,⟨⟨Z479,(R Z4019 u32 32),Z479,Z479⟩,Z1128,(R u121 Z2100 121),Z3319⟩,⟨⟨Z612,(R Z4137 u60 60),Z612,Z612⟩,(R Z1310 u58 58),(R Z2299 u61 61),Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z827 1),Z1582,(R (R (R u50 Z2563 50) u54 54) u58 58)⟩,⟨⟨(R u7 Z341 7),Z3950,(R u7 Z341 7),(R u7 Z341 7)⟩,Z975,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,(R u71 Z1172 71),Z2148,Z3373⟩,⟨Z678,Z1358,Z2342,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z875,(R u37 (R u1 Z1666 1) 37),Z2645⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1023,(R u101 Z1936 101),(R u57 Z3013 57)⟩,⟨⟨Z546,(R Z4068 u32 32),Z546,Z546⟩,Z1219,Z2218,Z3434⟩,⟨(R u7 Z714 7),Z1396,(R Z2381 u126 126),Z3691⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3905,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z912 u114 114),Z1756,(R u101 Z2734 101)⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,Z1076,Z2011,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z573,Z4094,Z573,Z573⟩,(R u121 Z1265 121),(R u100 Z2257 100),Z3510⟩,⟨(R u71 Z749 71),Z1499,Z2436,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1540,Z2488⟩,⟨⟨(R u71 Z320 71),(R Z3933 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,(R u100 Z1866 100),(R u56 Z2869 56)⟩,⟨⟨Z483,Z4025,Z483,Z483⟩,(R u7 Z1139 7),Z2117,Z3325⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1314 u58 58),(R u101 Z2311 101),Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z847 65),Z1591,Z2594⟩,⟨⟨(R u71 Z361 71),Z3955,(R u71 Z361 71),(R u71 Z361 71)⟩,Z994,(R u101 Z1899 101),(R u121 Z2938 121)⟩,⟨⟨Z522,(R Z4050 u32 32),Z522,Z522⟩,Z1182,(R Z2166 u122 122),Z3382⟩,⟨Z683,Z1364,(R u62 Z2346 62),Z3644⟩⟩,⟨⟨⟨Z152,Z3885,Z152,Z152⟩,(R u50 Z879 50),(R u101 (R u65 Z1692 65) 101),(R u50 Z2651 50)⟩,⟨⟨(R u65 Z421 65),Z3980,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1030,(R u101 Z1940 101),(R u121 Z3028 121)⟩,⟨⟨Z552,(R Z4072 u32 32),Z552,Z552⟩,(R Z1231 u120 120),Z2222,Z3447⟩,⟨(R u7 Z722 7),(R (R Z1416 u32 32) u60 60),(R u63 Z2388 63),Z3708⟩⟩,⟨⟨⟨Z261,(R Z3909 u32 32),Z261,Z261⟩,(R Z916 u114 114),(R Z1788 u36 36),Z2748⟩,⟨⟨Z457,Z4001,Z457,Z457⟩,(R Z1099 u54 54),(R u100 Z2048 100),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4115,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1274 121),Z2261,Z3519⟩,⟨Z759,(R u62 Z1507 62),Z2444,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3806,Z35,Z35⟩,Z802,(R u63 Z1566 63),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z328 71),Z3941,(R u71 Z328 71),(R u71 Z328 71)⟩,Z961,(R u100 Z1870 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z487,(R Z4031 u60 60),Z487,Z487⟩,(R u7 Z1148 7),Z2128,Z3333⟩,⟨Z637,(R (R Z1338 u92 92) u122 122),Z2329,Z3583⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,(R u128 Z1636 128),Z2616⟩,⟨⟨(R u71 Z366 71),Z3962,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1194,Z2170,Z3388⟩,⟨Z699,Z1379,Z2359,Z3651⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3897,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u50 Z884 50),Z1712,Z2682⟩,⟨⟨Z440,(R Z3984 u32 32),Z440,Z440⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121)⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,(R u57 Z1242 57),Z2230,Z3467⟩,⟨(R u71 Z733 71),(R Z1471 u61 61),(R u63 Z2398 63),Z3715⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3914,(R Z270 u5 5),(R Z270 u5 5)⟩,Z924,(R u100 Z1846 100),Z2806⟩,⟨⟨Z467,Z4007,Z467,Z467⟩,Z1106,(R u57 Z2067 57),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4119,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1280 121),Z2265,Z3531⟩,⟨Z773,Z1517,(R Z2458 u64 64),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,(R u63 Z1572 63),(R u121 Z2532 121)⟩,⟨⟨Z334,(R Z3945 u32 32),Z334,Z334⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,(R u71 Z1165 71),(R Z2140 u58 58),Z3339⟩,⟨Z652,Z1343,(R u62 Z2335 62),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z868 50),(R u128 Z1648 128),Z2641⟩,⟨⟨(R u71 Z370 71),Z3966,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1018 u92 92),(R u37 Z1912 37),Z2999⟩,⟨⟨Z538,Z4060,Z538,Z538⟩,(R Z1203 u32 32),Z2194,Z3408⟩,⟨Z704,(R Z1390 u92 92),Z2373,Z3666⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3901,(R u100 Z182 100),(R u100 Z182 100)⟩,Z901,(R Z1734 u36 36),(R u37 Z2716 37)⟩,⟨⟨Z446,Z3989,Z446,Z446⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u121 Z3149 121)⟩,⟨⟨Z569,Z4088,Z569,Z569⟩,(R u57 Z1250 57),Z2253,Z3501⟩,⟨(R u71 Z742 71),Z1495,Z2415,Z3721⟩⟩,⟨⟨⟨Z290,Z3921,Z290,Z290⟩,Z938,(R u100 Z1853 100),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z473,Z4012,Z473,Z473⟩,Z1123,(R u57 Z2080 57),(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z605,(R Z4127 u60 60),Z605,Z605⟩,Z1299,(R u100 Z2269 100),Z3563⟩,⟨Z787,Z1527,(R u128 Z2469 128),Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
