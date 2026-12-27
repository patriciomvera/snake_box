import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2236542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469629980) (lf 57349) (lf 57349)) (lf 53328528744465) (lf 1135011022429847708) (lf 7047258185)) (node (node (lf 110512261243017) (lf 12483067962) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196643) (lf 5436448781) (lf 2056371)) (node (lf 29139004465171) (lf 1433647) (lf 120960574849172) (lf 3227907)) (node (lf 6789122479188201341064) (lf 101716973625493) (lf 123709890863261) (lf 3318163))) (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 55531042054213) (lf 7449960491)) (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277356552) (lf 663631) (lf 17181909176)) (node (lf 117108257235091) (lf 1450033) (lf 66526963769417) (lf 3162383)) (node (lf 120409073885339) (lf 105015777091735) (lf 15101321375) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 136350985551916) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 1468216364241534982) (lf 8389500973)) (node (node (lf 1695903) (lf 16644694136) (lf 1695903) (lf 1695903)) (lf 58827831894059) (lf 6510223377) (lf 16846250171)) (node (lf 7822230218758660702340) (lf 97318457376912) (lf 16846151899) (lf 3326235)) (node (lf 121508719763613) (lf 136901614280873) (lf 141302345474257) (lf 15033171975))) (node (node (node (lf 40133852209157) (lf 13087719478) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499043) (lf 876621) (lf 60480387940400)) (node (lf 14027202705) (lf 486415151055323172) (lf 1744981) (lf 1139548160517701820)) (node (lf 6715326495144419672198) (lf 12282388643) (lf 68725987057693) (lf 3162443)) (node (lf 10671579287) (lf 9224227824150620029098) (lf 59930162274341) (lf 109961363914776)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469802012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 105015575691422) (lf 8121032777)) (node (node (lf 24740152582149) (lf 13423370312) (lf 24740152582149) (lf 24740152582149)) (lf 11745435815) (lf 7315628109) (lf 137454121795762)) (node (lf 29139004497941) (lf 7449468967) (lf 14966907031) (lf 3293443)) (node (lf 828750302635278472) (lf 828761849185206420) (lf 139103053717661) (lf 3342691))) (node (node (node (lf 4630618117) (lf 138549740404776) (lf 4630618117) (lf 4630618117)) (lf 3615787041520735256611) (lf 55531042021381) (lf 16040943843)) (node (node (lf 253969) (lf 116561655005256) (lf 253969) (lf 253969)) (lf 6789194545579406164104) (lf 1712335) (lf 1024123)) (node (lf 86321931657349) (lf 3288703017) (lf 12691900407449987383320) (lf 3293455)) (node (lf 981886983952621714) (lf 855785096552530086) (lf 53332690051161) (lf 12214919222))) (node (node (node (lf 188423) (lf 12080144436) (lf 188423) (lf 188423)) (lf 24741763391493) (lf 48933166948361) (lf 139104127393965)) (node (node (lf 1140957193) (lf 14227898452) (lf 1140957193) (lf 1140957193)) (lf 102816082665643) (lf 941365585509941392) (lf 68727664902236)) (node (lf 30238650343447) (lf 3557187619) (lf 1810525) (lf 3260711)) (node (lf 8117414157133615939724) (lf 1116994424628740264) (lf 1013431976714698912) (lf 16643981319))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 1679555) (lf 974947)) (node (lf 1812127763) (lf 130304007577771) (lf 48933972254741) (lf 8188248174)) (node (lf 48929945346069) (lf 6863008549520194945170) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 14966579351) (lf 9224227823600260169882) (lf 486444291670442020) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 680003) (lf 16712016041)) (node (node (lf 9887797112474236461060) (lf 14227767363) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 15906513101) (lf 2039929)) (node (lf 46732801155093) (lf 16040468655) (lf 14899789974) (lf 3178761)) (node (lf 32437539397651) (lf 30239992635415) (lf 9298167940976811278492) (lf 3219847))) (node (node (node (lf 9463472261) (lf 11543273516) (lf 9463472261) (lf 9463472261)) (lf 11476983971) (lf 112713432342661) (lf 7315742821)) (node (node (lf 9961593105864873607174) (lf 138551887888456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 1712209) (lf 1007723)) (node (lf 117108257235077) (lf 401453) (lf 6376087579) (lf 3227927)) (node (lf 414348759850500108) (lf 855784546461073558) (lf 436900847076180048) (lf 1597575))) (node (node (node (lf 1237127) (lf 13893009460) (lf 1237127) (lf 1237127)) (lf 55528088969221) (lf 3837319128084159971336) (lf 7449960495)) (node (node (lf 5435957257) (lf 136354475212896) (lf 5435957257) (lf 5435957257)) (lf 102816082649251) (lf 6107603027) (lf 141304224768237)) (node (lf 100615582834835) (lf 3691405331) (lf 68725718605909) (lf 3260715)) (node (lf 2214846487) (lf 32438948806682) (lf 1859683) (lf 85772107743256))) (node (node (node (lf 84122371432581) (lf 138550679928886) (lf 84122371432581) (lf 84122371432581)) (lf 810742502000967812) (lf 1925327) (lf 1007699)) (node (lf 10403094675) (lf 130304007577765) (lf 396363501956268052) (lf 141304224751841)) (node (lf 396330512580509704) (lf 3557179428) (lf 123709890977949) (lf 3342673)) (node (lf 2214846493) (lf 103916399599773) (lf 15235342503) (lf 92369446043676)))) (node (node (node (node (lf 1597603) (lf 13087604776) (lf 1597603) (lf 1597603)) (lf 1008894837821505680) (lf 1728707) (lf 1925227)) (node (node (lf 95118293082253) (lf 819267) (lf 95118293082253) (lf 95118293082253)) (lf 216195324652584968) (lf 15906611405) (lf 8121024600)) (node (lf 46732801122309) (lf 12819226791) (lf 53332287332377) (lf 3178765)) (node (lf 87421711769747) (lf 531454995955236886) (lf 6376087583) (lf 10470088732))) (node (node (node (lf 10000375941) (lf 13892943916) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 918844288368394372) (lf 8389501029)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 32438747504683) (lf 53331750395921) (lf 8255135803)) (node (lf 117110136348821) (lf 401425) (lf 14967087323) (lf 3195163)) (node (lf 103914654638235) (lf 101717107875993) (lf 436899747296051232) (lf 1105999))) (node (node (node (lf 13745036271621) (lf 136351522422836) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275589) (lf 936859236700815496) (lf 7449976937)) (node (node (lf 10805715081) (lf 138555109113976) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 14295916691) (lf 141304224522429)) (node (lf 12282175639) (lf 12550840499) (lf 68725987057749) (lf 3178821)) (node (lf 10805829787) (lf 549471593488007194) (lf 1925347) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 12482895930) (lf 110511187370117) (lf 110511187370117)) (lf 30239724216359) (lf 1053962173398220994) (lf 679987)) (node (lf 1220629) (lf 8707655931444491223180) (lf 120960574963908) (lf 3162371)) (node (lf 101715631349911) (lf 101716973740197) (lf 123709890928845) (lf 3211615)) (node (lf 53328528777241) (lf 139100905971885) (lf 130857454583974) (lf 102265050841116))))) (node (node (node (node (node (lf 155653) (lf 13892812828) (lf 155653) (lf 155653)) (lf 6509830169) (lf 105015911309487) (lf 7047258153)) (node (node (lf 6198790635083801870468) (lf 136351925076026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100616656707747) (lf 6241755205) (lf 1859795)) (node (lf 46731190509587) (lf 3288719399) (lf 14967005383) (lf 3252619)) (node (lf 720660063086346376) (lf 103915996881045) (lf 139103322218653) (lf 3342687))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 46734143692805) (lf 16040960235)) (node (node (lf 918820095555379332) (lf 16913031292) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716168335497) (lf 647239) (lf 16712007864)) (node (lf 99516339626131) (lf 3288719401) (lf 53332287234073) (lf 3211535)) (node (lf 120409073901723) (lf 101717107859607) (lf 14967070879) (lf 12080021511))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 55528357404707) (lf 1646791) (lf 7315497005)) (node (node (lf 1695919) (lf 16912449615) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 16846119099)) (node (lf 1237015) (lf 1466419) (lf 14967070875) (lf 3309861)) (node (lf 121506572181645) (lf 136901614280857) (lf 141302345474209) (lf 15033491552))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 876635) (lf 60480119504944)) (node (lf 7674638256168252833928) (lf 3984712917445207425036) (lf 48933972369429) (lf 1153060608667254972)) (node (lf 1253401) (lf 12282388627) (lf 68725718556749) (lf 3195211)) (node (lf 12819095707) (lf 9224227824150620029082) (lf 486445941139456068) (lf 10201194520)))) (node (node (node (node (lf 1106053) (lf 136349911810076) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 1597507) (lf 8121032745)) (node (node (lf 24740957921293) (lf 1695811) (lf 24740957921293) (lf 24740957921293)) (lf 12282306727) (lf 7315496973) (lf 991351)) (node (lf 46731190542357) (lf 11879702699) (lf 14899888326) (lf 3318163)) (node (lf 828750302635262088) (lf 846776247694688404) (lf 139103053652125) (lf 3285391))) (node (node (node (lf 2483200005) (lf 98967589650476) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 97926090784102505085681668) (lf 16040943787)) (node (node (lf 385041) (lf 123158724870216) (lf 385041) (lf 385041)) (lf 8560118009301034123428) (lf 1695943) (lf 8389615723)) (node (lf 99516339658901) (lf 26941055115281) (lf 1794139) (lf 3326223)) (node (lf 1286173) (lf 855785096552530070) (lf 53332690051153) (lf 12482723847))) (node (node (node (lf 319495) (lf 13087703092) (lf 319495) (lf 319495)) (lf 55528357437477) (lf 3837319128084159971396) (lf 130307833036972)) (node (node (lf 5435957261) (lf 136353669906516) (lf 5435957261) (lf 5435957261)) (lf 102815948431523) (lf 1008921229322190992) (lf 8389607532)) (node (lf 30238650327059) (lf 3557187603) (lf 53332555817045) (lf 3309863)) (node (lf 8117414155484147122316) (lf 1116994424628641944) (lf 1153045214564941984) (lf 16644104312))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 810742502202319010) (lf 1794253) (lf 974931)) (node (lf 5570224147) (lf 95119232770189) (lf 51132995510293) (lf 8188248158)) (node (lf 48929945346057) (lf 1482805) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 14966841503) (lf 103916399665325) (lf 486445941139210276) (lf 10201366552)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 811075) (lf 15638012073)) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 14832738501) (lf 66528373178456)) (node (lf 29139004465157) (lf 11745452199) (lf 122059885166742) (lf 3211529)) (node (lf 50031738724379) (lf 30239925518358) (lf 1826911) (lf 10200743943))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (lf 15235080355) (lf 117111478853765) (lf 8389501035)) (node (node (lf 1187975) (lf 14227767375) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 53331750395977) (lf 1007707)) (node (lf 117110136316053) (lf 3288670225) (lf 6107586587) (lf 3277079)) (node (lf 414347110381682700) (lf 101717107974313) (lf 436900847076180000) (lf 13422362631))) (node (node (node (lf 1368199) (lf 116560312827956) (lf 1368199) (lf 1368199)) (lf 29140078338053) (lf 3837319128084159954952) (lf 909359)) (node (node (lf 2951695242168969035784) (lf 138553498501216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129205167055019) (lf 5704933395) (lf 141304224768221)) (node (lf 10268893331) (lf 3959840803) (lf 51133398294557) (lf 3309867)) (node (lf 2080595991) (lf 67074169126954) (lf 7181475939) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 12482797626) (lf 92918464454789) (lf 92918464454789)) (lf 810742502202318980) (lf 1794243) (lf 1007667)) (node (lf 14161191059) (lf 130303739076749) (lf 414377900465750036) (lf 17249042680)) (node (lf 396334361072549896) (lf 3557179412) (lf 139103053766869) (lf 3227993)) (node (lf 2214846489) (lf 139100906021037) (lf 130857454813382) (lf 94568469331996)))) (node (node (node (node (lf 873787397950718084) (lf 109962437656616) (lf 873787397950718084) (lf 873787397950718084)) (lf 1008894837821472912) (lf 1859779) (lf 7449976939)) (node (node (lf 112710479126669) (lf 1597540) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 14832738445) (lf 141303956185273)) (node (lf 83418980732527781374738436) (lf 16040452263) (lf 66526426865737) (lf 3195149)) (node (lf 102815008792731) (lf 64874877337622) (lf 12913153249393756454942) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (lf 24741763391523) (lf 954873085387358340) (lf 7315693645)) (node (node (lf 1302663) (lf 819279) (lf 1302663) (lf 1302663)) (lf 58827026571307) (lf 6510223433) (lf 16980599019)) (node (lf 117110136283269) (lf 97318524526761) (lf 14832853203) (lf 3244315)) (node (lf 121506840682651) (lf 136901614297257) (lf 141302345490653) (lf 1695879))) (node (node (node (lf 22541129293829) (lf 138550545711156) (lf 22541129293829) (lf 22541129293829)) (lf 88253503491431971867082756) (lf 1044945627757707400) (lf 7449976913)) (node (lf 11879456905) (lf 1417261) (lf 1794259) (lf 1153060609606910172)) (node (lf 100615985488019) (lf 12148170915) (lf 53332555767837) (lf 3211591)) (node (lf 10805829783) (lf 105015911211163) (lf 1859747) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 13893058618) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199971) (lf 1679437) (lf 549504032302579762)) (node (lf 15944596496403) (lf 8707709976289488486540) (lf 120960574963860) (lf 3187075)) (node (lf 101715094462601) (lf 101716973740181) (lf 139103322218709) (lf 3244383)) (node (lf 2214830097) (lf 139100905971869) (lf 130857051930790) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 6509830161) (lf 105015911309471) (lf 66527500738601)) (node (node (lf 7379454313395251101828) (lf 138550948364346) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11342766243) (lf 7315497029) (lf 1859763)) (node (lf 46732801122323) (lf 3154468903) (lf 14967005335) (lf 3260675)) (node (lf 828750302635278484) (lf 846777897163571364) (lf 139103053717709) (lf 3228003))) (node (node (node (lf 4630585349) (lf 11275108392) (lf 4630585349) (lf 4630585349)) (lf 2886000675) (lf 55530236715013) (lf 15906726115)) (node (node (lf 918828891648401540) (lf 13422420040) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160357) (lf 778319) (lf 140754200363192)) (node (lf 117108525670547) (lf 3288719401) (lf 66526963769369) (lf 3244303)) (node (lf 120409073868947) (lf 105015642742935) (lf 1008928926708908190) (lf 12080701492))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 1646665) (lf 68726792429613)) (node (node (lf 927837191354318982) (lf 16913129596) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 123709085556937) (lf 1135045110511911098)) (node (lf 17044108140563) (lf 3691421747) (lf 14698569883) (lf 3211559)) (node (lf 6936696433977169445004) (lf 136901614182553) (lf 141302345375905) (lf 819207))) (node (node (node (lf 22541666230281) (lf 12214460470) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 12175328519692063703106) (lf 59380607877168)) (node (lf 1204243) (lf 486415151055323148) (lf 51132995624981) (lf 8255299679)) (node (lf 18143619768341) (lf 12550824099) (lf 51132995575837) (lf 3244363)) (node (lf 14966579355) (lf 9224227824150619963546) (lf 486445941139456036) (lf 13892780056)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 565315) (lf 7047028777)) (node (node (lf 24740957888517) (lf 1597519) (lf 24740957888517) (lf 24740957888517)) (lf 12282290339) (lf 14027432133) (lf 8121147447)) (node (lf 29138736029701) (lf 11879702695) (lf 14899888278) (lf 3326211)) (node (lf 1269787) (lf 846777897163456660) (lf 9298167940976811344076) (lf 3252619))) (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 97926681079912863791333380) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 13422592072) (lf 647185) (lf 647185)) (lf 8560081976655523119240) (lf 1827023) (lf 8389615707)) (node (lf 117108525703317) (lf 3288703017) (lf 6376104027) (lf 3178773)) (node (lf 144131132739452940) (lf 828762948696850582) (lf 53332690051105) (lf 12483354682))) (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 29139809902597) (lf 3246987285079943315464) (lf 1957999)) (node (node (lf 2214731785) (lf 138552693194836) (lf 2214731785) (lf 2214731785)) (lf 129204227498147) (lf 1008921229322158224) (lf 8389607516)) (node (lf 10256524826167014998022) (lf 3959873587) (lf 68725987057755) (lf 3195179)) (node (lf 8117414157133615890572) (lf 1116994424494424216) (lf 1153045214564843680) (lf 16912449543))) (node (node (node (lf 79791760533807327459983364) (lf 12214632502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 774711505958748292) (lf 1925325) (lf 974899)) (node (lf 3025491222364862709779) (lf 130303739125925) (lf 414379549934633028) (lf 8188182622)) (node (lf 144128933447761928) (lf 29140480991253) (lf 123709890978005) (lf 3178833)) (node (lf 1318945) (lf 103916399665309) (lf 15638225095) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 102265856147496) (lf 1335443) (lf 1335443)) (lf 725166411895472272) (lf 1614019) (lf 136904835670185)) (node (node (lf 9887797121271134789636) (lf 15033172035) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 22542605918217) (lf 15906480325) (lf 8121139304)) (node (lf 46731190509573) (lf 12819226795) (lf 53332287332425) (lf 3227913)) (node (lf 10404368998033204142098) (lf 64874877435942) (lf 6510338139) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (lf 15235113123) (lf 117111747289221) (lf 59930565189677)) (node (node (lf 1302673) (lf 14228774996) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 5436448841) (lf 1007675)) (node (lf 99516339626117) (lf 401449) (lf 8255135771) (lf 3293463)) (node (lf 414348759850450956) (lf 101717107974297) (lf 436900847076114464) (lf 13422878792))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (lf 55528894341157) (lf 110514274869385) (lf 16040943791)) (node (node (lf 10805715085) (lf 16643981412) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 1745107) (lf 139105067180221)) (node (lf 100615985504407) (lf 3959840787) (lf 68725718605853) (lf 3326251)) (node (lf 6375596059) (lf 67074169126938) (lf 6778806307) (lf 94568200896536))) (node (node (node (lf 110510650499205) (lf 13087752250) (lf 110510650499205) (lf 110510650499205)) (lf 1368103) (lf 1925315) (lf 811091)) (node (lf 10403111059) (lf 6936768500368374268044) (lf 414379549934518292) (lf 17249042656)) (node (lf 396334361072533512) (lf 29140413874196) (lf 121510733455517) (lf 3178845)) (node (lf 6509830175) (lf 139100906021021) (lf 130857454813350) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 11274936360) (lf 1089541) (lf 1089541)) (lf 1008894837687255184) (lf 1613893) (lf 7315742763)) (node (node (lf 95118293049477) (lf 16643981379) (lf 95118293049477) (lf 95118293049477)) (lf 468396903785332744) (lf 15906480269) (lf 17181909224)) (node (lf 86321931657363) (lf 16040583343) (lf 48933972287513) (lf 3244301)) (node (lf 102814874558611) (lf 101717107957927) (lf 15101321435) (lf 11275395112))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (lf 29139809902627) (lf 954875284410613892) (lf 7315693613)) (node (node (lf 1433735) (lf 1695844) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 53331750363153) (lf 16980599003)) (node (lf 6641530511650192507012) (lf 97318390276241) (lf 14832853147) (lf 3277083)) (node (lf 121506572230805) (lf 136901614297241) (lf 141302345490641) (lf 14227767303))) (node (node (node (lf 40133315338245) (lf 102266795671606) (lf 40133315338245) (lf 40133315338245)) (lf 95119098552483) (lf 1044949476249747592) (lf 7449944145)) (node (lf 14026940553) (lf 24741897609229) (lf 1728659) (lf 1153060609606910140)) (node (lf 12282159251) (lf 12148170899) (lf 68725987057741) (lf 3227975)) (node (lf 12819112095) (lf 138001528610971) (lf 15772442787) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 116560715481146) (lf 110511187435657) (lf 110511187435657)) (lf 10846892702916925472774) (lf 5436448837) (lf 2056419)) (node (lf 29138736029715) (lf 8707709974640019669132) (lf 117112082825364) (lf 3195139)) (node (lf 88520954912905) (lf 103915996995749) (lf 123709890928797) (lf 3277151)) (node (lf 6509830173) (lf 139100905906333) (lf 1908841) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 123155772080156) (lf 548869) (lf 548869)) (lf 88521357631641) (lf 105015844126878) (lf 57731139051561)) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 5167947789) (lf 1728691)) (node (lf 15944596496389) (lf 7449468971) (lf 14161600663) (lf 3285391)) (node (lf 828746454143238280) (lf 846777897163571348) (lf 121510330736797) (lf 3309923))) (node (node (node (lf 2483134469) (lf 136350717116456) (lf 2483134469) (lf 2483134469)) (lf 6644129827) (lf 55531042086981) (lf 15906726059)) (node (node (lf 139271) (lf 13893173320) (lf 139271) (lf 139271)) (lf 128105521225897) (lf 909391) (lf 2056315)) (node (lf 117110136283283) (lf 401455) (lf 66526426767385) (lf 3260687)) (node (lf 981871590655615122) (lf 7010591510958326464662) (lf 1843297) (lf 12214255623))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 29140078370853) (lf 44535120437257) (lf 139104127639725)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 123709085524113) (lf 2072701)) (node (lf 30238247673875) (lf 3959857203) (lf 9224371956933029675162) (lf 3227943)) (node (lf 8117414157133615939732) (lf 833265998702641304) (lf 1153045214564942032) (lf 1106020))) (node (node (node (lf 40133852274697) (lf 13893025846) (lf 40133852274697) (lf 40133852274697)) (lf 99517145063557) (lf 1695949) (lf 1007735)) (node (lf 1543675923) (lf 486415151055273996) (lf 46734814781461) (lf 67078129041502)) (node (lf 13745439023113) (lf 12550824083) (lf 68725718556701) (lf 3260747)) (node (lf 12819095703) (lf 9224218816401005428890) (lf 468429893160960036) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 581699) (lf 16712016073)) (node (node (lf 42334217805837) (lf 1695939) (lf 42334217805837) (lf 42334217805837)) (lf 12282355879) (lf 14832771277) (lf 974903)) (node (lf 46730922074117) (lf 12819243183) (lf 14094483606) (lf 3350935)) (node (lf 32437673631771) (lf 1499191) (lf 8265136760400524181660) (lf 3187075))) (node (node (node (lf 2508919334607006007301) (lf 102266124582956) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15235063971) (lf 117111747322053) (lf 1941613)) (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (lf 8560118005452542083208) (lf 1958095) (lf 8389615675)) (node (lf 99516071190661) (lf 3288702993) (lf 6241869851) (lf 3211543)) (node (lf 414348759850500116) (lf 855785096552431766) (lf 53332690018385) (lf 1105987))) (node (node (node (lf 1122439) (lf 12080242740) (lf 1122439) (lf 1122439)) (lf 55528894308389) (lf 3837319124235667931144) (lf 909419)) (node (node (lf 3288473609) (lf 15033204832) (lf 3288473609) (lf 3288473609)) (lf 129205167038635) (lf 1728595) (lf 8389492828)) (node (lf 10256632915856606773254) (lf 3691405347) (lf 53332555816989) (lf 3244331)) (node (lf 1302559) (lf 1531963) (lf 1153045214430625952) (lf 16912539772))) (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 810740302977712260) (lf 1794255) (lf 1007715)) (node (lf 10134659219) (lf 130303739125901) (lf 414379549934632980) (lf 7919747166)) (node (lf 396334361072549908) (lf 29140413874196) (lf 139103322218715) (lf 3211601)) (node (lf 18144022470681) (lf 139100906021045) (lf 15637995687) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 1008894837821505688) (lf 1630403) (lf 136355079848104)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 57727112241189) (lf 13758931085) (lf 8121139288)) (node (lf 46732801187861) (lf 16040452267) (lf 66526963769429) (lf 3326217)) (node (lf 10404369013426501148690) (lf 64874877435926) (lf 6510338079) (lf 10469212167))) (node (node (node (lf 13221568645) (lf 11543371820) (lf 13221568645) (lf 13221568645)) (lf 8338730055520019054755) (lf 954875284611965122) (lf 68726792478765)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 25841543503907) (lf 6510223437) (lf 8255266875)) (node (lf 117108525670533) (lf 3288670225) (lf 4501428942933745877018) (lf 3326231)) (node (lf 88521223397525) (lf 136901614297269) (lf 436900846807679008) (lf 1695751))) (node (node (node (lf 1122313) (lf 12080414772) (lf 1122313) (lf 1122313)) (lf 55528357404677) (lf 1044949476249747652) (lf 131407344681134)) (node (node (lf 11879456909) (lf 16912449636) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 14698586323) (lf 141304224653533)) (node (lf 10671562903) (lf 12282405043) (lf 53332555767885) (lf 3350935)) (node (lf 6375596055) (lf 67074169061402) (lf 13060772240729089523746) (lf 98966247473176))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 1925339) (lf 811059)) (node (lf 7748434236364146507923) (lf 8707709976289488486564) (lf 121510330785941) (lf 17249009888)) (node (lf 88520954929289) (lf 3557064724) (lf 139103053766813) (lf 3277149)) (node (lf 2214830105) (lf 103915996946589) (lf 127558517047462) (lf 100066027552796)))) (node (node (node (node (lf 872488965) (lf 13892911144) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 55530505183301) (lf 7449960547)) (node (node (lf 112710479093893) (lf 16644595832) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277372936) (lf 8707854109071898083468) (lf 140754200363192)) (node (lf 99516071190675) (lf 8781505959783715651750) (lf 66526426865689) (lf 3326221)) (node (lf 120407060603027) (lf 105015777091751) (lf 123710025195679) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 11543543852) (lf 11074183301) (lf 11074183301)) (lf 55528088969251) (lf 1630279) (lf 8389501005)) (node (node (lf 1433759) (lf 16643981391) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 5436416017) (lf 16980598971)) (node (lf 7822122132367603810436) (lf 97318457409680) (lf 14967070931) (lf 3293467)) (node (lf 103914654638229) (lf 101716973658265) (lf 141302345490593) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 12214362166) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 1044949476249731208) (lf 60480388137008)) (node (lf 11879587985) (lf 216197523944275980) (lf 14698569875) (lf 1153060609606779068)) (node (lf 12282224791) (lf 12550856883) (lf 53332555702301) (lf 3342663)) (node (lf 14966595743) (lf 7010609527555859234970) (lf 57731139018789) (lf 13087473688))) (node (node (node (lf 110512261177481) (lf 123157785346106) (lf 110512261177481) (lf 110512261177481)) (lf 10846928735012479320070) (lf 6241787981) (lf 2056403)) (node (lf 46730922074131) (lf 8707709976289488437388) (lf 990909030104334484) (lf 3219847)) (node (lf 101715631349909) (lf 103916265447573) (lf 139103322218701) (lf 3293535)) (node (lf 2214797329) (lf 851282596235411612) (lf 8121032805) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2236542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50c0c687f10fa604ac487893100360e2c130880f104a26642a485891052191436749998396140421780a4932f24a40c34993825a060a4c7c2df05ce1874162498780b2263c00e8143031a261c02e87e1000e1f444bb87ed13260ecc3ec868d0f2a1f7c48785330fce04e449888e300360e2c1fd83ed0fde1f6c357834d072a0f4c3668275056a152411b89958d0613ea4c9c059131e00740a1818d130e001c3e887950fbe243c48985330fcd2646091838692830e1c1c2812311c5244e48981391281263e4c3814300ae0efc4c580570286001c4c383bf125614cc402498d877e26244c5c12b030d26263ff880b12ef18544bb4987925e017442681430a662616429898389aa253a39cc68d0d2d14ce00380590152008401280030002053439786ff0e720654299852f09e509c63098023004209c249ac20f031109c61388377126925be1b38365003525a618a80c484e31a8c1bb8858800f016c003805d103609c439a868b0bfa1a524a8c92f102124f63468694925b0fe4130838a84e3015c00f80210046016c0668143000e01643e98271125a0ddc40883b510261a344a68824925b007402b801f004a0084011805b019a050c00380590fa624b44958377102124b61388821030e0ddc408811f10321e7400d83771022243c4a888290d4a203c4b788248d4b09844bc4271904e09c4410892d10221a8c1de86a484e3209c1388929077a2044352c961102509c641381b5127a159c41186a51051001e02e805904e21f84309805904e225a43f6892f0fae001c4b5c3b30fb20e0e3468982800f0164138892f0fae001c00e87950fbe243c0c6814300ae244c1c182af0712049c4b5400784e201644b487ed125e1f5c00383b30fb21a34138805912d21fb44c1c695130317fc3f542158b8e173c0ef8214800f09c402c80070fcd25fe24a84930db525f614582ae800f09c402c8021019a00743ca87df125e1f5c487801f036a159c3f780070faa25ee131897987f20e124b4c05904e225a43eb897787821a8a4b4c05904e2008c01086a3077625843ec493f8de21a72138c271125f008c010837684e3017449782710c262132138c92f00ba09c430987b484e309c40c6814300ba031c010802500ae007449f8889114e243c4b488a912932524455890f077e06240c3820b023e031400d88e305020aa418589758bb608da49fc613125d24ee23384a9095610f422c492f8286017402b801d125e1ec402a87a50f6a0efc49f492f84e2050c02e80c70042009402b801d127624bc4264969877e04cc489894187060e22497c3bf114e22240c48187023e04cc00d88e311520abc4a48281125e22aa49dc2710286031c010802500ae00744b4894112760ee4422885712e71a344a6494f8886143a49dc18912e624ec12e82af129e0aca4b9c85110a6252442a820b018a0cec14482b092830efc4a049718d521914365496f8bfe25b631e85ea92d325b41df896892db007402b8143128225a64158007819e033402c80a90046008400f80030002001a4a7c851061a031410588551292214c142893a9283061c08f895d11c625ac157492f84160312003c92f000e0b7a138c05d04e2184c4a742718286017402b801d128209c449a896910b2098c157889f030e047c4b5c285003525a649a86a2928324d43d880550f4a1ed449fc92b12a509c602b8143126a09c4351889f12822162138c01d00ae031c02e814304e224d4157830d067d09c649a82b10566014c11582711112213449f801a84e324d413882b100a60acc0c3811f12ba238a1c1c8e3070624c24b3c25d06760a0415649658506258e1b083ac92c30d141ba493b9276257e00d895d882a105c22d43a785060d841d3495b861e25660ee80c4927b156c0da4007927a001a138c2b3056208ac13848db877e236a4abc25f0709255632282e68e6b183c413470b8e161cd24a9c45d08b6123421e49518ace06d24a7c611115d25362ff86948e930014001800104fa1d2438387330299252e22185f69293156c28b84f4928f1cbc4a2c7910e71250e1ae811f070d2506471893f823e061a49ec6ff0e5e053249dc121030d24e639789378f221d322cfc59f0a8d249e34086e0800f02ac002874d124e001a449c893003524d61e283bf10b11a9637886a492671efc45a80c49263136407b487590ea1eb400d47518e7a1e2c3a8492f836a1224173492d925224ae099818692530f0c1df8826924f118c0c982c4800f1d8c39c80ad0152001c0018197057e1192492c78b0e91248e1db86a0924302c423287230f221d8a48fc57d09f524762c486de92371354287491986ba049c1c349178ab607f42d94915831a0f52489c385070e049c47149118d7e1a22487c35d06b6006a486c1e101ea0582485c5890dc1242626b8688920f135428549058242136427d49038ace1b32480c213018923fe267867a91fb02c403787210f1e1c4247dc13907151d7e3af872b81621c3c39548f9848e0dc247bc34706e523d617f82fb045a0b62479c3bd0d4123c61db869e91df06d40d7808d0322063c476c00901621bf43c887228e070024380c7030e0123ae1a2837291d3002423287010f1a1d92473c57b0db5239610882090189238e12f82670035238611682d708eb11d400d48df896e157c2dc48dd8bfe21b246dc385070e047c097825f0035) (q (ReplayFast.packedGroup 6 0x288625684a90b99287e2218510943b1bec3ac47278f161c9a1f2c48f09950f7e1f2868107bd286e28b851f0fd12866127883e887b105421e4a17813a099417e44e78cea139c2f34a1582a61432509c1590a192846249848f08ad283e20e8456941b09541238824941705640c44a0981f20dca503c66b09dd28163058694940719b41b94a018d521b324ffc1430a1927f60a185930a1927ee12e82cb05e927e6165823693ef06740e349f58d521baa4f9c099041a073237cc78f0df2002238ac78d0e2927c62ed868893df143c28884db0b4905f606c803302fa020a4f6c3c1071913fe26a84fe8ed71dac23249eb86b20fac1c549e98dea1a824f3c24f0c060a824f2c62f0dc1278e25e845092b30eb41d5831912b12786343838a93bf020422d49d388ba17e402b89d293bb19c427749db868a0dc24ecc149028e23b24b0c24f12c1275e1ba89d58cf213ba4e9c275053d269e29189a693a318e436547238e4602c24e7c3c50d41273609c8386939719fc2e7848d09f12726307869c938f028417e48f5816e23d24e2c10b134d270e25d8452938312ec2dc49bf82ba0eb23b2c76508c926f605b840693770cd403582a0937319fc4dbc1590a1d26d621086010bd526ce13a829a9363180c4d7c0570541078628c820302dd03d607a81e0935b045c2ad89a89357179c33a84f09353145421084f4934f07e44d149a58a3a268e0358174934305641dc83aa93270444278476784920a82383c4650e0e1d9a4c7c279072907860f081a893170eb40a1816e930b0fcc16782fc9203082c480496f8c1a12ec228496b82b20eb24b4c60f043925562fe85eb04aa093c308880e87330124025839892a3179433786ca929319cc33686e892830d141ca493b8af61402139c11106ed09ae135800f04e514f6078853d034d1cb606f80c48237002408d86f90f1e1cb249ac59d09b6142a497c90f0bfe2022495c0790866116a489c42f09f1243e34586948ec3037c18880c48df71bec3b0846491c705644a748db868e0dc23a4c7910df91ce619c84c10cc90c5e3118657063a0c5c1f0421d8886253c34185f6842f085c05a821c8a8707942a185a48ddf113c068844a8ddb1bbc33386ec83731ad41e9405d8cda19cc375405b8d161a5a00fc859049e2352003c68f072d0006066805b00ba01640108025003e015c0a180070002206c3e981b90e72236c41481ad0fe204ac0c1820f10461d244c1882091b7007402d80010f3a206439c890f037201643e9814300ae236c09583fb070e0ed4409868d0d2e060c10788230a2e263441048db803e008402d80cd000e00040d687f08ec7133c286474d8ce61b3239cc00100b6254239ac181018a0e9e0cd840507c5060616481808373016c02c80010fa6017440d80230042209c1bb881112521cd435140058886144a000c059000201743f0861300b2000400f8021004603340678007000a1fbc0d687d106ee1f5c0dc83f7074d19163b184648373000402c80050fde008400f8007019a06b43e8801d0f2a1f7c01180cf06ee1f5c48781b90fce04e41c58263074f1f544aa87ea83730164000801d00ae01743f084e103710a0635486ca83731f7c2218952800b033402c8001003a007c0108023000e01743f080050fda0ddc3eb81ad0fa21f7c3ca890f12d606e2138c285129506e61fd89408303100c1f0400592ee0ddc3eb4001800209c40a1805d018e00840128057003a00143da8889121e0efc1d3812b0302083c45582811152244c0dc88da850304ac3a488b107f60a021d3c3bf0ffe0e9c49588a8874f1ed4453888912910016000814300ae00141df898a85030efc1c3400580ae050c00083bf1256007400287b100aa184c4a9400580ae050c00083bf1256001c0668021003e00140d68804800b007402b814300020efc495828104e2001c06680c70042007c0024281911e24ea002c3bf030e047c0c481ad0ffa238c00d8005018a082c0ee8807074e145c39c87f6800b0efc14080038c260aba000c05d00460084497827112d2007402b80250042008c063814306ee1914423800110aa000c42d87491309000e42587a512de2144001800507722112002c8510f4a212c4b780030d1a00144c988530dff145c34b400587ea1afc42587a512de21440bf896303761a5c28b898910a5000e1fa86bf0312061c0db89628003007402b801f0042008c06380cf028609c44b4837710961e94322884712de214402c80ab015200140018001041e24d40c183b9023a211400d868d0d2a05342fe872f0dfe1d344c7882b07e2259c16580c5033616841f3899f8cfe14323a4c5170ab213d2322c27112d2007402b80210046031c0a183770f4a2144425805b00b202ac0548749108a0ee4322499d8dee1b7a3a4c68d0e91266e35a83d493330b2c1f34997825a26362c4898989aa13ea4b4c007019a008c010801f12d1261e39b84650e1f1c3c3b54969835a0ddc3fa496387c60f9c0ee896892630cec0624271800e050c066805d0042007c02b8271126206ac4c64931835a2622138c05d00460084138892f86ee2132322c189030e081c08e80c500360a1c4b1453387ea1b7a003c05700b6050c4c3805d103601643e9892f1022001c3f8812b132e031c05580a90a66208449583b510261a3432283ed102a1d261a687490729191640c801d0f3a) (ReplayFast.packedGroup 6 0x1a742e785fd104a12c431e8a7786621992531ca631082210c3ea851d0a3220d453c883c94c70ca453187ef0fb61fb41a68a6d0fd2145453487e094c7147428c842d1106221443b8a7910fd10b619485190a3a10b422188fd14b3298c28848fd8b261d6634785358d6a1baa216c8af116222ac37885cf0d3a12c42fe8a6b11590aee29a82bb0ff2202c1e8c34d14d10aee22282bb101e205440e879b102e1f4c4148827069a042c0fb816f02ea0524216875907a223f415e827b14b11d660468023004a06d42ad88230de21a742fe89ab104910b6197808b01a206d42ad88230de21a742fe8a6b10490aee15d87d50fde1f6c3ee87930fc61fb4194834d14b629b43f4855b03fa237c2dc85b30d1e1ad40dc85970b2a1ba4260862112410aee08581f7057621040ba80570c1e110c4a942bb83ee042c0ba816f008e017c03281430452227445f888307a2087c4a784dd0f2108a60fb810b02ea019402f804702de0aec45088c3110a0f441a682288577042c0fb816f02ea019402f8047145a0aec1a7827714b90aee43c8873028e0ca4085844513b21c0c37c82790eb2297433c84ef09e215942a9842d0eca092c15d863505c128b60fb810b02ea019402f816f069a296c1148149028e29dc5168a798de2272253bc10b0ab616e427a84a1081a276229ac5350fe61f443f887ff065201ac30682a10496202229aca77101e205440e879b102e206c3e9834d021607dc0b7817500c2019c1e882bd03710f460a3810b069a1c344ec82b907a20f4c29a86710d6e13bc2b2876a94ef29d43f78a710fd929d608581f714e705bc0ba805f00d6019444388a5106a21dc52d834d13b208a613b823b057a0e54334822894e31f543f0832914da1fa4537c55b03fa2702536c6f10b9e1a7425885fd0fd629ae31e866494bf21f446688cb10d220ec41087e714be29861a6832914c222a4534c68f000e0e54533c14314cb09d44b44a6180d6148c46386f10d3a17f4464824b0541297e41d880510421f9c52f81f70652296c26e8a611152253c531c143000d29860358a5704ee08ec14c4a5f900a1f9c1a687af043e07dc19485db14b6295c454860f088617dc13a8a5d8d1e0e5252bc8b3112201ac0ba817314ae041c4ec4a5b869a09e415c8a59872a199c1e94a57811612fc0694a55919e18144114a5387e2026417a4a518cfe13ea516c895116e1f044764a278286289a4aec35f04ba0a0c1d683a902aa100c062807b067a0aa2451c35f0755227e1658a3d0031226e1b38a2d002d225e00d85250f61224e3618546834b1b0c0d2859d0a8d149e44987e90a4e22aa449c5250a421f82447c36706ca11ca446c34906961c0a2cfc19b080a0f7a0d1c4d70d86068c2b6859e9113175433d48618c722092425c36507cd20ce33f84fc90331fc412788088ffb0d141cb47df916a0b2c16780110f7f005c3d7473587e21cd23ddc52112b9006e3e1801a8f731f3c3fe47b18f2a1f7a3c8c7cb0f211e3e3d4878e8f1b1e943c647af8f7e224a3c5c7990f151e1e3e387868f0b1e743c247818f421e023bfc7b50efd11e63dd84788eaf1ee43ab441780aa105a205c7af08151dce3dd8772809b128c207804c88f31ec423c4019803211e2008c01108f1005e00b84788037225c00d47fd9146006a3efc7df00351e4644f801a8f1f218400d478d9096006a3c5c7fd00351e1e44d801a8f0b206400d47819066006a3bfc88900351dce447801a8eaf223400d447388e6006a20bc4170035102e205801a8833106400d446988d2006a20ac4150035106e20d801a8e1b1d5c38647558eae1d523a0c7570e811cde3ab87368e3f1d5c38f47178eae1c5a232c78108c902c63c080b080131e04004473f8f021cfa3b4c7810efd1c163c587048e4b1e34392475d8f1a1dca3a3c78d0e8d1cc63c687308e531e343ae46458f22191237ec7910df91c6e3c8871a8e431e3c39044c38f0e130a392c785098511963b4846481631ca405847218e4202c2384c7250161002638480088e0b1c14004470d8e1a00224ecc04913b1272e30689ba938b1a3c4a0473586be1cd24c2c515138925763048698862f12bc18b495392ba254a47ec04711f924b62bc89ca8baf191c4c2418186be06022cdc35b1259001e1a6800684ff012c13f427d809609f2261c4130bad10b6206842c888312942cd442b881a10aa037c04700dd01b6023806c809b013422044a98942130a0a7c049029d0536024814c87cb12a41f24761895e1d82352c35b0d49021602780848107013c04144c989521322266c4a90999132e25484ca82c301440b0429180a60a422d2c4ad0b4910de20a84368873105421c443b882a10ea32bc4af0cad05f6027817c8a7b06f429e4543895a150a486c0511219293e22185f293bf110c4ef4a4d8e661c9e39380b0949705343a4c0090e921cba37ec6fd0011292603982a8948f03e40e349d78ab2145c4eb495b81be256a522c3cd0751290e0ae83aa948319dc1ba47898012175c38687570f1128fe16583e0947b1b041f04701832a0024380873a8e1f0b0c232870f0ea928ee2c9850a9473057c1d549d593aa0dca51bc49909360bea51ac1590a2128ce305890e94630d7c1f88a2c945f0d7c516c6c1059e0f82515c7d3049e1faa514c4210bc5139e27384ec944f03e40c14a258c9a17ea511c11706e5))) (q (ReplayFast.packedGroup 6 0x9d413c8969116201ac19a860d0f321bac4d282a10b2603e411c89e10a191e6628e806b0292269a15dc5a70de9025e04b82bb07fa1e6443d887d0fb61e844cfc39915251e863788aaa8f330ff43cc87d70f42027409a81cc8f430ff43f2899f0d6a1a3c1a68007072a050c13a86e90dd619342c985110a1a1a0c26e85f50f42105a4cfc39915311e661fe87990de2267c00e809d039a03e409a8849109e214c42a82030a322a0c03281749443006c4c8c35d1321267e1fe899f095a12ac52c499f8d1e1ad40038143133d269e0ff8a830946108c227499f8dd6164c4d3899f0dc1269e3238649134d281e25b8920934f1444286805509b6137400c84188f431a6c35247998dbe19fc3d083990f311e8625684ab000e050c2894799871e1a841e38a89095a12ac28542bb812e0e3c15d87f910f621f43ed884703ee042c07983f9134e0e6215dc097071e0d3415d87dd0f261f94079801d0d1e1ad4003839507aa1bac0eb846f81d209dc52542bb812e0aec378834d05b60e3c23780f3003a02ac5478a9481570d343de889111661a3c35a800715060e540dc86e9028e02ac13b86210f2b00243a982c288df22d454788028577025c1c782bb01e60e641fc879887331b7c37186bb0d7a192400842bb916a200c51088b90a32281a04bc2bb08de025c3ed884707f604d40e6803b07161a0436f86f11559025e5368399107620ac1fd8135039a025c04f803b006200f41c5838d0d021b7c378869b107a132c22f82030f410e6600e834d03561a3c3da800707320fec0a3814910922a02237c46f0ff220bc43e87db03ee042c5318229845229ca237c2bb003a0d343ca86f108de1f543f387dd0f261f8c3e887e914c607f434786b507aa06440c983950372237c13b82bf11d111be378846f0fe620ec5318a0688df0d34378868f0372001c1cc8395057a050c0a3814904ea295c4b4846e8f2b0aec00e87950fce1f4453189c914e11e563ca87f3107607dc0858a63139229ca3cac34d0d1e1ad40dc800707321bac15e81470292164c52b85cb0d3a183c237c1f714b611bc3ca851914e9295e3fd8a808f2b0ca440288a914c2295a237c8c7100e10b453a42bb85761e5423380b9018211bc42880a507f607340e48123035125161018aa08f6b296c1a6868f0d6a001c1cc86e90dd6051c0a489448f432a8441a479594da1e54028805300aa1e843d2832907f625a428787b50d061a1c33f806b0c1a17dc36f82a10d3608e41c24a6d83561f543ed8329069a29b43f4868f0d6a001c48ac6eb07aa075c2ca80e9032a251c0a647958f2a1bc4556834d122a214c42a82030d1e001c1ca8aa1028609d4557c96910992ab643e8aab90fe080c3478aa110ee183c551867300ba1ba4554c5930c9a2a9e22185f3154b1a0c2854aa3872a299c1cb4aa18a3201ac30684bb134a114c54dc4eb0b7124561e88914928b129c35a81ab06520f540c6853103920654043873d128a1c9c3bc806503fe034c2608440922b0fec48a8a9a953f18bc33249158d1e0d340038395028609d435a89150cfe14344f8c5930dd524561fd86e10c5e27c4341868709ba106448a8627046e08e454e8835136a20fa54ec32907aa06340e4808705cd27c6286850f0a86071c091841706b627c248ac4db09ba106400c849d122a072254dc34d118e22a410186b50a4629cc07c8a5f922a071a3cac38f0f2a1e661e386a08f2b0e3c1fd86df0cfe1aec1fd87950f3224340f481c702460582516c5430a191e66371850d121a072424e864a8f2b1b8c286864b092212742e7854303910aee1c78a5f05761e843d687990f2a10b45168a7495171b7c37186bb0d7a192453d4a838d1e0d34003875f0729281e1a681f7140d03ce5418a8b11b21fb440588590796042c0fb83f90d4a1e441ae8387134a03cc077894f115d2a2e16d8a8b0fb61f441a6868f0d6a001c1ca83d507a61ba413c82770322063c31082c3127324e40a64a998dbe1b8c35d86bd0c92006400b87b095172a2c3fc8885108e042c0fb83f91526269e378887f0a32156c27a89a702ea16e420e887700ae12c454bc44308b12a4e36f86e30d761af432488758032005c43a4a8b869a2a2c3fa880d07f22a4c3788a95900e146434786b5000e0e54375814304ea164c4b485110ffe10fc035896e95271b7c37186bb0d7a1924548c019002e1e2a545c34d021607dc4d28a8b151e29a653488b0951f042c0fb89a5069a1bc45348a8c940f042c0ba816f00be0194547855b0b7213d4250840d0ebe281c1ca4a8f912a22dc3af8a5c951b07dc08588ab0a32156c0f085b309de050c2c9876295171a8434e83c71512183c4584a8987f21b7c371867f0d761af432480070032005c0a18a87882e143a541c87d10a61f9c46688cb069a0fe454186f1118e1a3c35a8007072a1bac0a182750b2625a428888a9087e2a16035852312dd2a0e36f86e30d761af432487bf80321efa3afc2790ebd2a061a6868f0d6a06e41ea86eb057a29fe298870094fb1cec0ca4a7b8032005c3c8475f84ee2762251c4a30ebe013215dca5f057621bc43888130fb21fdc53d851d0a32218c53c886a94f707dc085816f02ea017c035886302861e9c42f89c90de221ac2ad85b3035e164c2cb80e90a1a053c26e84190e5e087c37e42bb8576298c40787d31052209c28c88230de2) (q (ReplayFast.packedGroup 6 0x236443888cd0a8a0cd41db87ef0b9f29c4458806b0a3a183456045458fde23343a8885a8053025c2e788830052151238dc8af0dab110c2fd454590b21fb41b788ca835318c42e985e481eb193c318865e805303d444188c10fda232c2a286bb0d7a298401483f90daa210419a88d50c0618f4125866505ce06a42f5402991961fb444180f50a8a1a9c3718a5b0c5e210446a824b0c060cb43e4889d05ce0b842f585e505360af415c80290cee09fc54e83d50e8a2b5c4054545917e1f2444e86df0db60fe41fd862f1082202c19a81f702162354301824b0cbe0cac17382e105360c2404782bd057e09fc47787450aa619120d4c087083a12c424f40f58fda21bc44188bf0f92232c44e833511aa180c07a88410c7a092c17382e10bca17ac14d86650902032c15e82b90cee19d4214827f0e8a1d2c38d86fd0162024407d8ad481eb235430183350fda0d5c44188cb07f203d440581f70216269445781a90cfa19fc35d86d10a8a110c2fd864d14761bb22a2c275051e0a3414d82d904720bdc17e80d7068106a619a82db0c06230445f87c9113a1b8431786470c92197c530852b0d6a193c32984db0d1217442f285e3047e0944213876b0eaa1c34161835507a5067e2f2829b0ba209d42fa40bf817e02d41a040f587f20d5c460819f0d761af453080a1039a0724055812301ea06a414681e30761067e3cc83f906ae230437086470c92067c53083810156176c14682370d120bbc2a281c8943b0ad417245cf812e173c43e8869143a2b7656c88528f7f00443df4adb821223da56cc8db15a7093c4644a6987f61b7a50ec7e714d2248a215ca1d085529a61db86f1118e0cd453888a900d618342918ac08b9f025c5348ad30b9d2b5e0c886fc95ab06440a280ec952300445484a19848e2862569c36f11022b461278272959f01240238170959b07dc4d24acb91022b26127837695432a842874ac793962b163078876957b091c1bb49d3849e0dd22e7c9d3012e29a42e78abc91fb214447e4ac384961792560c35705420a7c11c827507120eb407c814302e1173e49189c9109a01ac28e860d128a21542e784b110ae10842294abf840607dc403442d90a21b7c35e86bb0dc60e64324842c957b211455e83fb0fee07dc08589c9134a218a55ec6e30dbe18bc35d86bd15721924416886d049627244da88629573219c00c8011002e1e3a4e9c09713a52a860af85a50a152a3628c810b0ab613ba4e9ca6915421bc45468abd128a2ae430789d2957b08e442a88cf076e0d5c12589791079274e19a86f114e2110c1db885510ae1464301824b1056274c31785e115761b841fe87f50216156c27a4abb8cfa19fc2fb83a30a1d2ae611c884d115a0edc1ab824b12f220d2546c3350de2272c55c85fd0d36183c42688ab06ae0a6c54682750ffe0eb41fd8143070e03e40f04ab995720cd45388443076e215c3018ab09573213455bc3b70d452ad61db835707092a8619a86f1108a21ac1018aa110c6183c221886d0c062ac4125882d07f2274c31786e10cfa1aec559c5f30bee0c6c32b49d38cbe199432684b113a52ac614d82a104ea015c2fb845b0ba210742f34a698fb629a451588da955b041408c88e895570cb454cc63d152b12ec3324a938a96155c3b54a8f8c9a197a534c7d90fae29a4545c9230fad2a2625e84b314ad29a653487d89503194c3844a7b8c9e191253ac43f089529a637887e906ae0edc53887e1097614545348239070a0fec3e8855b14e707f42dc4a69866a0edc3788a710fc218343f484bb0cca0d5c53480f9070e0fe43ea863d0fd529c630786a294d31bc43f4860d0a2a29a43f54a6d8c0e29a621089aa90eb004443a4a638c1e17d2530c01114f5296e4608399151529660ca83d894af16542cb8920949701941008174948f01ac30682a0833f192432388c10b3607340e3809d14f6067c3c849e182ea05bc03289d886570cac04582e69387005c3c3499f89a613ba47ec019002e00443c647b58c9e23a2216c019002e1e32079c68f131d025e04b88cb0fda220c1b7809711061fb446588d910b203cc42087b5101607dc085842d14e605bc221814311fa14423dac3fb0f6903ce04b88d910b20e3c1e588c10fda232c1fc86a50f3203cc405826903ee042c4bc838d0d0a1a0401c86e1134a18bc45788d508860cd4301865f0c9a17ec148830d06260bd23ccc6a507f202ac1c3838d039a1a0417986e0815704d40918790812f025c05588cd0fde1d46442836f822223da055c345015621f415d87da845321ec4cf40ab868a02ac11482bb0f7a2244459883b048e0dbc084810d138508a647c87d481570d1416d82290ea20aec402810906de0934055475184520b6c1a281ab0d1e1ad4003894103720f5437586e9028e052413c82770c4214c40ca875105850aee088837284530d143f3822914461f42114c34507fa1ad41ea8373031a291a04bc097119a1fbc442885b0f32210c15d880d03ee042c2168228857706ac3f788cd057627824e1c007028e270a4f0c69d11ae183c12588b10f0718f44da42bb869a0aec34786b5000e0f543758147029214c40ca84410e821e0a4e1ca8101522a0a4d3c9c911611e663cc88cc8f4301ac30689c28f330d343f78799101a07dc08589a514d11e661fb87ef069a230c45087cd0d1e1ad400383950286) (ReplayFast.packedGroup 6 0x163e2c788150c221a72478c4bb0c1a198a43ac4bb10f51b6e31e865e8b1f163c43a885d054a21fc44086db07f22b1c42346db905e18f436d458f854a21fc2c7887d170618bc44086db866a180c4e48a9510ed163e2c789c910ed163e2c7862f066a0a9443f84bb0c1a1992114c229105d163e270887510ba0a9443f87ab10e621e437186dd0db6152435386bd0ff2163c34781fd08f61ba4375864f0ca6295c4e484c110ee21ee28a85b890eb21d42fe869c90eb21ec43a88f1110218f441783f907fa211c3fc8955849e2e2a478c2a510fe21d43178b830db621f43fc810b130a21dc30788f11596211a43ac8750d3921ee47987da90eb0a9443f8ac5066a2a5236dc87b0dc61b742bb858b17110a96378869d0de21a8444086db10fa21d415283f907fa211c3fc81170c222b2440a42a58db621f444082a50c5e255243ac8750db621f444082a50c5e1bc4114895592aa10845624955905e17f44aa48758db621f444085fd054a18bc43d857f0ade21d4323882f0c1e21dc21089558bd6255412588470782205236dc6110db52e4626a84f8958f093c4ed46db902a1bc42bd82a517221b7c44085fd0c5e2b1c1fc837f105e24ec12586da972321ec33f86bd0d7613e424a8874958f2b1c40a4b8b82120dda563c881108e093c152862f158e24ec5b2c0f906ed2b1e2fe86db883a17aa152c6f110f62e2c563887d0af61b6c33f86bd0d76294427c869d0d4221d41bf8435092e1234496817f037e085409e83ff016e037c00a82d905f20a941374ac78de22e2c440893f171e2d9442383c107f22e0440a882f0fb6092c5634b658bfa183c3088877102a10841278b650fb60ef44ed885c96cb04445b24b8f8de21a825c6c11706ed2e2e43d86dd0dc61af435d857f10e92e2635d8874970f050c0b64b858a46268a539c55b097614545394b838dba1b8c35d8b769347080c4d14b7790f615cc5bb4b8187861a825bfc57b0de21b7a5bec357076e0e1c5bdc6d90d411e8629187a096f31aec3444b778b0a21d25bac6410d952da61e08b6896d704341bb802302e90c4e1898b6a96e709641ba4a3f86ca28fa5b8c367033a0f8a5b7c203028e1bf438981750b6e034425d806e96db1a3c3fe4b6b84620b5a5b4c26306b20fac1c24b65849e29045b24b67847e18c25b2c24f0bcd2d8e0b789fd0b652d8627c84fb16bf010421c48339066124c528410780be041c0ba4b318ce61ba231ac63516612d760ac891a96b70b5411b4b5986c20d8c20a4b57869e0d4437e4b558d0613f25a9c6c90d561ab43b54b5191022d3e35489d0969b0d5c1db817302ea050c07c83ad167e09d411c8298969717dc2f9831b86360a425a4c3d501d20f4c1ea861d032a1d043b54acd82162b325a3c7f313221e025a2c7f7026a1e3a5a1c15d09ba253a5a0c3f702460e2a59fc3b706ae0e2259ec35d06b61e4259dc61f0cf507be0c781ef035d2ce6307884c8a6f064c29b45678ace280259bc5590d992cd622188aa9667134c2784b318ba62b0a597c09903992cb602684509657164c4fa41d183a2075c2d9488986a6222252cc62114b1263e1a6898e96530d34593c149072d2c963b285d50e052c8e3cc89209643176c14685f4935710a412889aa963f0d743d84b1d8c9e1ba258dc1d307a90f664038123026a006a113c67b044e0f6231fc5630c7e1b2258cc35d0f1d2c5e208840d09d92b3e5678ae312412c5645d88990f8a2482014ca3b00521f4c4108b138a3e016a588c6bd012d2c3e03381748ecf2c34381805f0ecd2c3611d827705352c2e1ca875f072d2c2602f825105412c1e1508221053d2c1613f829e960703fc47446318c7618c42f0876b0e1a134c07f84f09603231400c8011002e1ee257fc64d149d1efe45a87be95fb191c47e4afb911a1d9251dca33005115a63328a3b09821c8a241cadf09de120c2b44af9824604d43d84af78dfa1c0c39186518ca21d9257acad5069a217a579c54b0b652bc62d386910ded2bbe024804702e52bb61c5838d06ae0f2a575c4a1094e198a23ec47f08fa13d2574c3f907f61fca34cc60b0d312b9e20c841b0d110c9619286630cca0c242f0829a8eef128425285b68e0f12dc2ab85b0890713bc24184f08ad31c1c3bb85688efb1c9c3be844095cb2b7c2204ae3882210342784ae18dfa1de42204adf89a214b4277433784020cda29bc4d10a96165429b47498e92053a56bc6b503ae1baa373c4a7094a1b9a56ac411082619ea19bc065066e13040694a9d8d6a29ee2cb86ea9477199432f84b714f5289635a87998ca61ba22a2c4290df900a60148815104220a44138545102628943e988170f36207434786b50ea21bac2c985cb0f32208a04bc81f012d28963e988170f36207437888230f321d42492c64d0be923be13a8a248f331ad434782030a320d34085855b072a06e437586e9036a237c2dc83090c42032c52b475584d20e323a8c6b50d1e0d34003839503720f5437586e9028e052418482250a62065413e89250e79151640a8545102220843e987510a8a248c4084751876e2054538881b0de2208c28c83b706ae1e6441287550ea11e6607c810b070e0fec3f847558c02108425d85190f3619ac33c86b503720f5437586e908a6112c18381d500ce128a3a8c42109e11516410836f0fa5025e0088019002e1e12014c0970052)))) (q (q (ReplayFast.packedGroup 6 0x29864608a60975b1b045d6488381d6220a5cac06500be2e52604c12f04ce0e22603c2cf07cd301632386dc980709b41c54c018c7221da5ffc4d511952ff61fe86470dc5142628484588a7f07ac29f85a497f70d8c3c84bf9826e1e42524c26514911b2635486318c721b2217cc2450c610b6616c82f8850f0d7c143840307512fde27c84fb008203bc20d4bf58d0e142a5f9c46b0a722d825f8c5db050a17d25f7c1e3080d2fb626e815d0a2512f625e82050b712fae1f8819d0395109620f842511d1079e1d681e707512fa6404813517a12f4e1f68bd297cf13645f2868707112f9612f826708312f8e2c3857500212f4e5e986ca97c313f427d849308712f7e028805307592f761ae812307112f6e1558bb9067d01ce19e807304ca0aca5ecc28b07592f5e320828097ab12442654b1f93da0e1c12f8267163d2f4e35780ea92af0d6c4ab4bcd826a2f325e8c787024620225e7c6bf06b20fbc1f14bcd84ce27b25e5c5490ab629a43fb4bc9892a10f25e3c33110752f1627d84f9024e10525e1c62705ad29ee3478a7b0e4524861fb838c8d6f1c9c39e8921032a1adc1ea4061821a01840ba42c18eca0b043844bc186c20a341d64bbf8b7e06260c2803303112ef61b0841697772cd43f4882310f2233a137c00d002a09ba5dcc2ab01b60aba5dbc11702121f9a4dfc363137d2a4630086629007200c548472d89aa15ec5b041d983b21cb25dac6131767110c2fc4bb180d6148c0ba4baf899e19c44f88546975b1afc3618b0097570c5418c82369753137c0788546974f093c1a580fd06e919d627886750bc518c62f0863109a213c22a7c54f0b2a16ca592c4bb0b611ab62e98b248aab15543564a4189f213ec20e80f91482179a4bec3b912f92e8e0758883174625325d2c18b03b6061a5b2cb6509f52e8e075868b110516b633685ac974315ec4c44b9f82020dca5cec6770bcd2e6e07588830bfe2202355c44316b918de35586370d952e662ac8a0091db09e413b88ec972f2dbc2dd84fa972b2d5c3914b9386320a425c1c4d5120e246c5b781e909f614e42d24b778272247a5aac41d16a92d4607f810f0df92ac607c816c955b0f14551c6110d451ab635686cc8a9b1b3436584890a9a1d924d1c6390bd526561bb8371021a2232442c55911091a7e1dd869e910b1d3415d4879849e272a43bc24f0bd51cc630187308c6718cc35586ca90e7194c327892090bb00cc01f82ae905f00dc02182ae902b18442fc47f988d611b42ed86c50d111eb630a86a28f5714341d6831903d6101a398c24f053516b61b980f909f503ae0758b511109163e2b08a0086d30d8414683b0854b12ec2db40eb854a21fc1b4887701d6211c1e083c3102a1f6c4a287a10a4621f420e89a309aa03e427e40eb9562217434780eb0947050c3fe40eb90ee163c1b48aa30fb62ac442e83450d1e0a9434d887f01d6145443e84d50a1a164c4ca86ed0c9a17d413a839481d721dc2c7836915461f6c1e28815105e2ac442e82a50d3621fc25181f503fa08143fc83fd03da1f6c347887f0f5a1eac43c89410ffa09d413c87090e62053407280e701d616b4376864d0bea1a0c2ed850d0836150c04e8129038916b62c985ad0a1a1354277887c8947183419a868f10fe12ec22287ab10e621e44a08aad110216dc13c864f13ce165c03484a295472ac442e834515460dca5b7c50f0a1607a4077816095630a941b4887710fe0eec1db83bd102a211c3ed852313462a8e07c8111021221f44c687f890ef0da455888150782211c1dd885d068a1a3c551887695632ac43018880956321dc2c783690d360a9443f87ab10e621e45b7884707820f0c1db88150fb6217419a868f08862ddc551887d110219cc02e834f0a322ac458486e90b2e165431886530ad12dbe2c7887716de0da434d887708862e4a5b7c369054a21fc3d58873102a0f141dd87db10ba080c3478345170621f428c811112821ff4221837502ea050c11080230a22164c5b74b8386d20eec15283c508862dde26a850f120e07a42d281610ae603bc27d499586d20ef442e83c5102a17644408b77170626525c9c3351102093c558482f905e0f141e183bd102a211c42e8acb868a23e251cc5110a1e27bc34381eb14711c86390871901212a6e1fd8386889b080c25d806702ea2a6c226496f8ca61bb2296c6b117290da635183690c2220521b4c881066a0a9435185fd06d221fc3d5887310f22b2c329864f0c1e21dc25d8b930cca16e42db863b0a5a165c4b784a297270a9443f86a306d22b2c30788770976194c2fe87ab10f207b40fa820303fa08143ed87f90e121ca40268b92972b1acc4904b9388961144210805710fa04b40c544a394ae128c20f844a95970cd443f860f11e221da4b7c76500d21ca4026896e955b21fc43b84bb0cc50da6556885d0b1e0a94351887f0c1e18444408877102a148c28a87db10fa13545c184fd09f62b2c02186d90da62ddc006800f071a0da45c4c5d90d112e0e07c813312c2211a565c4fd09f6161421c4ac5826213f401b8186955b0a94351887f0c1e2ab443b85230a2a2b143ed887d0bde056426a83ad0a1a0d8c1b081eb082e16940988ac98ae613ea562c5230a2a1f6c5ae887c955b183c43b85230a2a1f6c43e815916ba17bc1d74a078982281a4c2c54b0aae2ab234fc6110d3d) (q (ReplayFast.packedGroup 6 0xbec3178c31189a28dc13987ea989b209441089b5103529161f882cb06ca176c146823704c2305c5d582fb1296110c2fd8317174e19fc18e88e314891b5631186d498630b2c1f882fb06ca176c146823704c208e460b8857146e2042547c821119218144654a378c5e2542247c1710472123a4fdc6030c721b04547862c91d30b2c5d583f105f6004c00786c31862227a247c63912a10c7e4298639136a21320b8c3f106ca0b2c18f8013001e1b0c2478c2f175605c417a822f045608e44198c4d11b22334317831711ae17d41eec60f136a22c218fc013001e1b0c2478c2f05960fc45d5817105ea098442d88d713f620a41158c4d11b220cc00a8bad146e0c7c0e680f902820d94629431f87e22eac4198013001e1b0c2478c2f189a2364165817105ea09845d68a3711d20f740cd849113f620a442d822f04562f2446b862f036e0c7c3f78879116231541088083152d3156414885b11ae1fbc43c88b1043602dc5d38a62863f0cd4301801313e60314547831e91d3003c00a81c903960504107817f13d105c600783f100261b0c1658bab1066123c5e48c4d185e23641b282f102e220a4498819b07be0f9c4ad8bad093207220b8c32111ae233416583f111d2216c4f5812b0fde216c55a817106ca0a4c2ed8237061a0d0406d85db046e0c341a080e1152d25d633b8669072923a630182cb06ca093c14d827512e9123e1f88bab05960bf44748c4d11b208bc115848f1297183c4a54ba78d82195a247cc4d11d223641f88bab05960bf412e882905f6098442d88d704560d9445888790fde2e9c07084c9099a123c10781cd01f2314e4b5896110e131465b68bbb93fa1baa5d3c8e907e22eac16582fd04ba20a4130885b0026003c36188d7106622c443c87ef0876313446c82fb04560d945dd849f0032227c42581e3174d2eee47483f117560b2c17e825d1052004c00786c311ae20cc46688b10842180c17d822f04562eec51f889f0d82160446985150976313c53a85fa989f0c4432b4bbb91d20fc45d582cb05fa0974414826110b6235c45888790fde0bec62688d904560d941878341016a2e9e4b58c3091d30fc435f86e107e20b2c0098bab05f61afc17e825d06ca0f84187834101c2036c1f381e306420984117822b047220cc00786c3043e15242c1858b087a006430c862d0c9a1b7420486f70d12133c4b58a9711d21fac45688c9119e251441248e991d2206c41184bb152123a647487d7109a214c42a84210f4123a65dd88e911e21f82474c6030dda2e9c1508b0915d6197c3318595008e18ec2d78c23112223a25ddcbbb0fd217dc43c860f115525ae1de896a8edf1dbc2544c4d9466313412e8c4a989b0fc4009800f0d860b2c5d582fd185e311446b49518c0625425d5c013001e1b0c1f880a11756227a60bc285182d312e62288249263004c4fd833d1261312646a863911b1247635f891c988f149434c4c458d162532621c3351021310637a869c987f0cd4411483389aa20ca61ecc330c02209261dc8cf1046215461ccac710d530de4568ac710c52eae1658013001e1b0c1f883650142026400c85dd10961b040f1873508122eac18e82f30c5930be3248647003120ce009800f0d860d944198c2f0032177461ac6c10d1130c61878408938f0d945d58408906720cc1658013001e1b0c1f88be1138e13e42c381bd109600624e3c2cb07e20d94009800f087212542498497138e0bec117895b03920f7434448338596004c00786c307e228fc44f86bf1066161c07c812d027213e420e8495138e08e412e8c3110521fbc4e588b0986330c440d88250c02268a618cc311867180c30688ac9863268c1bb8856985f10bc2c384f8985b10cc09b84fc80c7094403182a098571b7424c86de924f249c1c54c298cce1b2a4f1c06913c5002e00580130efd1d363a68372984f0d641c34c25822622324ccc08503051b0e1f881a10d86223c4cc42f982222dcc17c83749847044427749ab821e26aa4cfc0ff133d09fe3a2827e968b0e341c2835b168930860a78200983f06840e44b1986b62c62100c20100ca05ca425c6c11095307636181a107c528f63138a3c942b137450a4c19823e0fb410789f69213149402d43e98e4e1ccc0a7423586be135448d8907154201442a186c3121214e41f4823517ed2cb60f383a9046e0c5420346c595ce11d423986c48ebf093411e870282e322c4306833500d6147446187cd114221c459681f303fe306414f81711162307452341718ebe05c260ec25111ad306e3278482983303fc0878c18965b183419a806b0a3a0a7c13c827702ea05cc0878b5113b21d6c25f8b2c983323b414f4c1786ca176c12e89f897c713ec5f18be0982b13544838b6f03d22f840068160924b09d44924c1383d61692608c1a111252c8e3478b2289072b8c241444d8a3a11324aec01312b92d6e2ee8b5a981f014c02a85f8975f12ac25785f896471b9c5914483894a120a57bc4a715ed0c963018324955718345554b95808e2e52212c40d08492a263358bae940f12945444873894e21ca250c4a1140d23b602588ec981b14543834a57894a295a5fbc68317ed28ee1498a3a92bb0ee44ae489f86ca227a4accbdf12b11ae61dd86a28a6f1ae429b4a49867a2922605c3bb15452d6e1b28b5a96830d745a041a589ba069257cc12b15f1) (ReplayFast.packedGroup 6 0x58c26a8235115a093c5b242358d1613ec07c88f71106253c2218a7117060e8411a49d790de2ffc46588af129e110c2558051120e2a842a085390d1213e427d804116b1271e0b188c50a9219b41b88373049e268230cc1630cda22d4127861906e6268607c8989091d186633585490fca308c30c47e58cda1a4e08483728c3322d411e824d049e080c2a488c50cda0dcc07c80fd0fca2bbc3bb85b90b661c3425b859511ae23243b586190d25231633386cc9183080c333866d11ee03e407e87e507aa2bbc2d985310e0a165c39e8194917b21c443485890fed22d63368370914f199c4e848679196202c2c488d89007110c483447f8b6611fc2db47e58ff622444c688a08de7233440685870aea2c02349c5890ae6161440144af93122332256c35f075912ae2ed86830886253c4838aa100a214e45fb44678842264a05cc0b908ce230434788a710cd119e34580b98172230423385ff1179119e05c88c10de622d423387e50a3e1a4a233c0b9118222f44b9846710cd02e625584ad017212bc45388150c22219c13a85f30d06144c0a1830c8a7b0fec29e481f8dee1b723a1c11711ed096e1af89a0801300243a1825a817302e440f48b984ea1dca453c0b9103e0a2c3088bae90a304d441cc09d039502e605c8a3311811ede1fb853c8e6f1cdc54946cf8c5e0b8a361cc2506ed05f60be84588a7b04ac4a540b981721edc42844718d7e1b82233c4ab095a28d20b0c75f0ec9030e2a48a008183136420c40b9818622f405c883907f22d3c46240b9917a030c0b082930956030405c84ad08ce23141fd86f10db20fbc10c88b9120e00a455583c314e2229a233c9711179030e06189d71189030e0b086f111721b3c41c8335052622f4301863d01861b0c3078a95114d030e23884670c96030c06083b706ae2ad41c3803f04da08b411583a9080e1afc1f3853d0dc11b3e25584ad138e05844eb88c50de222e414984ab018612bc361869b0c1e1a9445382910bf61a141c283870d9e03e408f8b850fc9275e5a788bc938f2ad45f686ce92eb04bc1c641618f6e214425584ad0d420edc1e181610a15254621084ec82c312ac06084ad02c1222e4a488f88b9b190c2e647b7917a2544127833511161edc1b8837713ce1cc41a4802186962524010827f8dfa194c13f4951958e22f20b0c51109ba05824a5c357076a0e1a498c3ef070d23a655285fa913f081439542eb85d60712425c26500720bfa3b9c34d14b91bce25584ad120d1b3e13082690ee50e961d285fa8d8712ac06184af0be62ebc2ed82908b9b0ca412382e08a771a0c28943938b1615dc00c431f80ce114a178c6f10b061b7a0ebc5db050a18445d785f515460f041dd81d710b621c41b289db047208dc5ad82d10cad075e2ed83650d7e1a241fa86bf06ca0c5c0eb42d583ce0a1c06241d78bb60d9433f86e10a76162c00c82d5109618b432a83e103361022070c60f149d036e1e0895680c70d9400783f105962eac41983930bb6305c188831f05e21a4403188251042204c408826105ea0bf411b838513d62f242488275125203e40eb87d301b61a3c1ca8679152e206c210851d09e1018e07080630de5126642b88110c0a2162178c311182e176c1c98bab05960fc41b282f104c20bd417e81d70932037c0e6812b07960e12178c31f182e0fc41658bab1022018c17882fc891f232408887ea87270e4c16583f10026003c36180191096066c18888e8873719cc1ca43938026003c361801907e22eac165884b033624c444f85dd00c60c4418f881104c2271a186c39b0cda0e4a031cc170bb62eac16583f106ca018c0eb82f1891e03820ebc2f5046e0c341a04063801e0fc400986c305962eac4198bc902e2038418f831106ca02dc05a8409147e227c353847b09321244031848f05e9018e06383350c06176c10f82f101be036c11b81cd04ea018c422812b0fb22a5c2e6886280c70cd430181d71122214c459868f0dd204ac1cd86530fce276454b80631151075e34789750c72180c1cd81d7081a178a0ebc0490dd2129c32981d710e61cac2a88b5283af075c4fa40e1863e305c2ed883307e2003c1658bab06ca215c13082f505fa08dc1908bc904ea0c341a080db01c227ac09587eb152e30cc45685cd80d60a7a18fc3110bb605c41f882cb17560d942e686cf0472093c17e886d0c5e0d1418f46cf86221b3c3b0c9db10d91b3e419817106221734379862f0c061b3c43b8ac706ee13ac43446f397560b2c1f8848f05f917360b88c170b1b2184140431f846e09d461483948623305c2ed828d06220c7c625894b104d0c7e18885db051a0c7c519894b11a90c7e16583650bb60a34247823686230c4416583650bb60a3411b88330472305c0b8831f091e22b44e5858c8b3f1aa4374458d92d61faa18fc86118990c461f882cb0b3e004c4a883650bb60a3411b82f1064220cc00786c31756098411c8c1702e21b1c3798617164217dc1888c4f0ec20d045d3846d01c21a2428185cd0b1a073407c831f13ae18e44fd8c4c93af232446789d711a90c7e18f885692a30d9416585db051a08dc13083f1182e05c44198bab05f629144a8861716420c5c5d3831d06d20ea40ac83cc92a30b2c1f882fb0c5e0d942ed828d046e08e460b896b189a28dc4a888c8946f305c1f882cb06ca176c14682370472))) (q (q (ReplayFast.packedGroup 6 0x2eac01886a086c325ac2f789b6806300c45d38bbd02b212bc4d088a700622e9c5d58bbd02b2280c33688c9144622d4404823912ba083c0c28189023a1e1c1b085db051a0c445964a0382b22d7435149a19052235c501824f09aa26842dd850c977b07e45de87ee974f00c43788ba6977b229c3f5403180622e9e5d586a0806300c437a4a038cd2233446b88b1049e108430385e680632eac5d381590d4624742f7896b075e12b43438ac30a1a150c0f584070b4a02dc29c8189043219b409481870062072c1fe8a02974f07e45d34b5d89aa2d7456285ef158625aa1c9c4d507252ebe082875e975707e41de8ba7945622d2521ca3f14861e425bcc12517f12d962bb858b15712d8e0e985a096bf15dc2c58a6096a719245304abb8b0a2aea590c6090bfe22b20edc62f0bc503560e381cb03b6035410d4b0187ea0f8a561c36317792aee00b80110032006a552c479152f005c00c8414952b10cc20a44358b0e10d252ec0ef0279293e2198500948b0d7c3444a3f86c22fea51cc433026e140251bc1cf0b4928d602880550a1d0a8e151845c9433014402983ae940725741b849fb8c8e025a233c51d08cd27be2bd8234938f093c46749bd840616da4b1c4d5182a143a4aeca0d1432203a1c9c3fd0b121b8434984f90c9210e205cc0b907250b5605c82d480c702e4031431181720c424adc0b917c5256605c8c2e82e302e40b84833817220ca0ecc0b903b1247605c8a38802302e400840178172005a1ccc0b90731240605c895c803302e400c48e58172256a462c0b912b1230605c89ee917b02e4480489b8172258a39ac0b90e69031605c80c48eeb02e44724435826e10d428045ad817228bc44d801115cd15ae5248790898b04440f0447f806614020fcc66d05761a2c0fc847f0cda232c5ff837301f2042448f880a88ff1a2c0fc88d103f21a2c23f88d9118a15244428bff0b5a232a21bc28b0c262d0c22189350bee17642ed8a61086e1e4223fc9fb0d1607e434788cb17fe11fc26286c7137a15ac37cc8f7110515ae2bd84f9088a1afc39688d5092a2684370825507e6210223fc68b0d1e1b1c0fc88cb137a234429187c9113a199c3368203117a220c47b810d021203f41e983d511b6088c46086f90e0a14bc3ba873d0ad606542cb847e917b1a2c0fc88cb0d1607e437b8a030212202c1fa891c8d2713e402084fa88d70d7c35f86890bb2176c1ce84f909f601043c8843902ba11ac2868c130761131607c8109131a202a1cec5730b0a298211ac4f909f625fc5af41f98d1e07e411a89fb10d108d611a81f9181627ec41041f98d1e19b426281f9073a15f434987f6873b07e434782351026184434e84c50a921354270816310d62e0c37a820308861b1c43188bd0a4604245b141f9898a08d43368c0b03f215f434987f083f3302c11a839d098a1ae42a484d5046a208c29186c9105216243f8810903f22d8a35cc9c70d7220924e9c3f308e1271e3088824873b270c4e386a30d3a1ae41ce881a938f270c35186b90956206a4e1c6110c1e206a4dec8d909c22ffc43788af13ae15ec4e384f8934319b44c480f906e912ae2558443134126ee35d86bd14c1268648d83a30bed251e26d8c108de719a437947e58c061792379c63d0c062b0a314ca5b0afe15bc53086198d7630122d0c0e9032a251c0a743cd914e235211ac3cd046a1684262c66d0989168633385490d990f361e689fb119113165048988895f183c34e860f0d460e765a184af0c1e0e72257c0b9088624d430785f912d217dc31480510bb6106c00884378862131422b439d8172110c55d8b4300a60a341ce828f07462b9c50f85a10b7a031403a845c879b229c11ac66d0de608d41e6837501f2044425743cd849e235a11ac6f3079a08d433684371722186446381111379186605c84371722058c378869d139217f430c89a10fca20244dd8a1907fa2ff41cc82f10dc61af46178649138526ee33683748c3319b412789bb0c3222a24ddc24f137510ee19a82a0886f08d4149868f02c60dac21b886b078e2e3a21bc2350cda10ec0888437137b274c467443789c21a2c37889c9086e25fc35f887986de220a21dc23502c60dac21d89bd0de2272451a88a910f2232251acba10e5a010424a897f125a04f40df86e2937b231c26a898901f2010400d83610bb61a2435f88f710fd10ee11a81630876231c4c487e5024a201a21dc4dd02ba143c5a1850d06c6003437885a10d3a17bc2f6843b08720ec43448ba1091a1afc09289bd04290f36379823505261a3c345816306d623441e6886f13f6232c5ff8ba109f228d41b1815d137e143448d83ab051e17c42d08911080d28d602083cd0f2204f41b085db051a1a241d481e70d761af435f840714c22cb418a830f092a125c13583fd05f5271e5d080411686110c2178791126a29841b085db16f11bce33686f3138e1f94406857d057623324e3c5830d16271c3f2880a938f1bc434e89c70fca183c3ff49c780d60cd44e349fb8222280a4e3c69d0bfa0a8414987e510311bce11a866d11a61f9440385890576231a30cc11106e908d630c8519046a232423bc24f116908d64e386190a32148c2d3868f046a1f9423b84d513f511de23b85730de527ee45e8a350b1227ec4584a35917a1ffc4fdc443154108d6345868f0b4e1864291851913ae) (ReplayFast.packedGroup 6 0x12c443181cd00f22d940c5845f8c8e175c51f80430d36117a547c12b0786309a40fc9f510e113ae1278961020a046427586ad0bcd0c46188881e94df2cc41ca4311951e0c446348b371196156c50088d914de14544578c871917164c6474c878dd6017435386b5072e220c0a183ef06d129be46589170b26323c5374b37919631f442c4a8f966e2a3a634c01310de21a459bc5170d310c46188880b07c62012188c311103f208437f88268623322c46583111906322c4658c87166e04ac46a881f0b2628546348c8f115d31a62c989ff071631a42cd82690f21207e46a88cb103e32444574c9392a6010c22d4c919922110c4658b370d7e32341b4481f966e1bac35a8883103e31a2648c535110527fe1a1868713fe0e5a647c443143e32360a18542990f321c64583111195322e1f18a8e990f321c41083e3104d32261b4881a990f320c6448c8b10b22b2c1fe801f190d13a627485e69917145c547ca8f0d2932266418c8907fa1a5c565c85915962102644cc830d2e216400f834511f22104643c8db103e220a477c5930d06017437688ef0729150e186839704ea19cc02e86e90b2619344744369943e253c2a1868706d120e60948838990b03442dc4c83802621a41f1886e98d704746354abb8ae62aea62ac3590d7e31544984c8184961e0a63fc3c318d931f608b88ea913f07d444f4a6f94de22ba604c115020623b46044c7b8092012c1864c7984d21e3a4e6c58907f62734340c681133931de353899c98eb1afc4ce4c73807a10e2638c2690f5d31be25386ec98d70d9c6354c6d86b224c2613c3ed184d31ae0a98b9e98d32aac420481f8d7e267440f8b5e98cf181c2e94c658a9207440a64c6383ba102262cc1a118b10c6e2fb85f304560c6a617c359122112765cc8828814b0734370849d01492cde1f683fb1106236435a8b3698132d5c1ca4bf980c61dfa5f2cb9910e12e7e26e8bf8935b2f8402184fc8e271c4c036418986ae0ee40608189075d03060408077009e04cc1c4825f01822f821d7c133030e0e24604805104be2f9420a84fc8313047c0a881868027004c1dc805305160ee40ac89ad137e0ebc4b28189082d014e0288053017602f450c84ad080d2d861f5826904c22f8426c86c4958b050c5628be09657135c5b04a2d91ae163c404495b8cfe1b044ad4a1387e620aa501c05d06e126e61de8a028027004c1de86a3077a05644dc85ef075a12b434380eb0a1a1ad44f849b9877a26b60ac891c91c70d7c35f806317be2b9a009c01311a21eae50288228d570ed41ab815901b224745e0846b823e04bc20b40138f56004c1d8c3b506ae056406c8bc11899004e3d5801309c20ec4405858f11b211ac44186b50dd62ffc2c98a1288d70d7c2708bff02b2246c35589110be211aa1d8c4e10356318c46c815909aa2cac28640138f56232c009831197322362009c7ab104e21641d8880b002603e4094811d0f222af442083110df10ec64658859022e2af447b884111060fcc1d888cb135a22ba009c7ab104e004c61788829183050c5e047ab940a0f8c34b88210a421aac40d453f87d6210a1f1c51700b50ec622189b90761004e1af801301b10ec60ac835f11c6287c2a183698a7e0f8a009c3f506be1afc1d386c702b228b446083b100aa0314106818300e2105c1b4817100251b0e361834b173d0eae0ac84d515861eac1d542338d7e0d7c0ac84d5095a2f7c5738233122123161f7838481b305640c3818501b22312631c8cb132e202a630c24f11b51d8e3b184ee95e716545794ac38d0e2b0c4db4bad975a226a62fc25f04ce006a62ec25f04ce1eba51fc6bf147d316e4f980c49853163c466426b8b121afc04dc3f5133901f6027807c80270fd435f83a700260e7c20180c504d62d6c61480b90342073404d801898b315dc0e34c5784d2006a62ac11f025e2b9a536c1290f19046e073811a8ebf07c40fd87088d871d7c36149a991b62ebc47b498597322032361c6c306e1175604e87ae8ba7108412785d2813f027c0e645d38bce139c53685d30baa2612273c42109ce26a2629c1f50b65313608f812f0f2129be53788d09897017447c4c31848e236a617c859003e236a1d8c28f08060ec2614c0b9038d26b642c89ad11a9207e323881e984b236c4414b4984be099c3c84b1b96362d22611c3b713d130563338b36945b0d8c26e815d145a03da596c3b305160d5c2ed825f16592f264ab838717920e125c4c6bb171107e62ed81f8982704e44c64c118d4a1fac55587d4980b00c44a2881097f7049c09d8ae697f3067407b4ba7802200645d34bed8bb617ea5f1c12900e208340c145ad88f216b2018c68b00610ebe1dc828b075d2f2601f8790977b1a3c4384bab886229825d3c0170f612d76008801700321e1a51fc3f30db915860bd8952858304a408e8790831f199c33683d507a606440c9818f0e060b0223bc3b90f9615820fcc28d0bed01f603e80c4806300c40fc868f10dd07e60fc88e5155a11da4d0c871114e21b223bc68f10261a3c23b886c8caf110c4b485f90bee054c0bd85d90bb6257c22e845b0cae10c4265c0b70995239634787d8806307e401888b598161f2c3f683b9051605642b0c3ad075e28fc0c4c0770312061c472803f05510f361e688d8895f15242b084fb025a202a018c031104e0dac00f88b48063)) (q (ReplayFast.packedGroup 6 0x214c1e1835907de1a8c1c285fd0c1e232411c88a90bce0a8422482a482372b1c464402598fa156c0fe8163066a31ec02e86ed0dd616cc2da8397072a129c327865d0ce21ad43598515098212dc0a1827501d607141e1835907de24c41c280f9047213cc150840d004a1dac38b806c80e3011c188801310d201c42c985950b2e285408d858f10e1046e2ad87a903fa06ac08d88450786117c07586b510be1e9c3748a250c9e29c4250887b10c5117e35f835907de31541c2822f045a1a240edc3e107ce136c0cbc1e3034d046e2ad885f0f4e07f408b88f714460ddc1a4834b049a1c1439e8197035d01c6009811b108a0f0c2ad86a30c1e01c4431411b80ba288a023c311103e011c402811b130a164c50a81db0fea0f0c53888090ffe2aac3f98ae90d4a1e2c097875483b7164c3fd87971012151464787fe8237011c402881f0622046c3fa83c30ff620043cb8a7108be1ffa08dc345100a23e43f9853501d62e6440683f30d7e046c41b87fe823714540ed4047903e0c44023811b119a1aa44fa86e90996324442944cb8b26233435488b311221ef41408a010c3616a42ae854d12821ca413c804d191e295c454865913c5046e02383110236132c37a85610d5215645c0863110ad15865c0885a89972e6425284ca8a8b12942a244cb8dea22843e688d713921514458411b808e046c18843759922216a08dc5350dea03ac08d8a8f13ea216a08dc9c9066a30cc58a8c33066a27d457588a111ae22c428a85d280e314545924047903e0c44023807101d61ad437586e90b26046c24f885282370fec4ff85b080e3207c023831106ea214c1a288910f7a058c63588c911f220ec03187af003a1ff44a0896104ee046a023c311103e011c03884cb0ac203aa32bc12b078616c41c6818b06b62fd401a84168ac3164c00389ff0286158409583c3153515862c98511087e287c2b045b182560f0c1c345619866213442b851509761336210844a899701c40238597094a164c188881f00260dd41fa86bf10ae180c63588490f46132c28a8aab084220ac031878d003a13340a1830d072e0d445ab88ed0eb601a4026844e899b108425d85150c0629d42884071808e207c188807101d61ad4374849f8d6a0d1447c88db01e6193c11e824d15aa31ec00383d507a606ee074879480e31afc1fa85930622004c038844306d229c4307817b8a1605ec3418953001e2d2a038c34511f230cc0dd883518d6018c3bf809d0016221c3d9859316da15840a18035006e01c428685d7099a136c008858b0c92127a0ddc4a50b2612ec28a8c6b066a1afc1fa834511f231ec5b689ff028614442868055099e136c2d8806315ce04a404e8be30376073432b854912a106ee35f83f5113606ec54f86e08caf027409483f5039a060c2c580350bae2d722d8c515106220fa2b0c129066a1afc1fa85970b2a12942c98b6d128227fc0a1827917c6060c44d81bb13ca15a22a2c51518cd011e1888047184d13a61fd83fd105507160e289690a2a21320e2c849109e07145574047903e0c4400983f5008e0dd427444eb8c06092c31e8b0d0a8a17aa274c6bf109e21243d1845f09971e944268b3908860da432b8a7102f60a464a9845d08b6003c21884cb0521117e28a81c5854a1bb40fa820512de193c0e24375825631fa0e2c72b15262c92023c047062105e635f83f5023a0d9c0ce8b7107ce0b3c1648c63038a071c0508577002d01e61b3819d180e005a023cc4b07ea011c28a807902f213a438341798a2a22b4619824f06e901e635f8b18808f0fd43cf83f50d7e076c19a817900f2011c02587c50c060a7a0bcc06318d61afc1fa88a502f21d5a03cc3f50d7e076c0318c6b09d601e420b8a710c1e15841b440798d7e0fd403c85490dc220e432486470342004203cc079013a04a41fa85b30b6207b425881cd0316162c2bb845f00211c1e0318c6b0d7e0fd43c38179825229c41b48179166113ae0318c6b115a1dfc619888702521c1c59881ed0b662bcc2754b31813a1afc1fa81cd0b1615dc0088647059e1764316864d0dd9076e2228c33066a076c58ac04700960a7a0edc2a5040a07d42228c3312de1bb43278c6f164a227c2a485570a962a4c3708b15081a104c0ed479f98961afc41f879f163320d441bc4a306d11e7e62588370f3e20c64188c66903f0c4400988690fee207c0098be516322114598851510c61ea419a8c6910d92cc658c88450b2616545984b1982560f0c1fd8c87071a0e1c4368863163209a4555882c96632cc40758c6110d92cc650a87a910ca217c3d383cf0e9e20b4031886d0f1e04a463388631662316c5c9865698d31cc413a86568e9f2af447c888b02320d2444686530c9e17363a78765058a173240fc01318d2207a648c3c313d131a628a8863190e31a4422465794e2183c32b4c5b8d7e0fd43d483e116020b3c164819b16ca316a643c3c314e131a643684e9849e180c1bac6eb00ba19bc2748374903f004c40f4b3188862fd2176c6bf07ea0b3c1768b650dc1207e40f8b31108a04ac1e183fb070e0d64613c53501d52cc63d48c4b0a6a20b407583fd00c61afc59885490dc219243238ab9034220e43c7888f023a2dc41f381c7062a318a598c6bf00c60ff42d98b3103da1e3c08e8367033a0f9c0e382cf16c92cc604e812907fa16cc2d88b2503da) (ReplayFast.packedGroup 6 0x20412088910f7a058c42980e7100a06441fa821c81cf058c0d5894104ea2db44ed88eb127a050c07382390056088407c85fd03061bf4156872f01be05340e7821883230114429824102c6064410ec12910f9064602288cb10a6034c29088a90482128c35f836881a7011434b88ca808b0904022800b02c608741fd83ef07f20f8c45f889d0f92202c441884103fa1ad41a68537000e0f540dc8a9d03220ae415e82bf029a1cbc39986450dfa1c9c04784b900020cbc069421d877e0f8c29a4045815e011412081630aba145c59b821d0ac115762ae83fd00b6158659b880a843b0fd410e455d8d2e09ea022c045015f0f8c42c404587c6090459b80af008a09ee2b08840808b1454457880b0016004c0b18045043b220c094c6b5068a24545b640af87c6090459b880b0016158442080af0a92155c2a5800b11aa1f2444e88bf068a004c5b681290aba1ab463b821c825323540748129008a266c4414129915e1084094421d868a23fc62841d18b2e314a057c9c516da0d1446a855d02c602bc1a2827a815f074413a81430f92227445f80af097a22bc309821c8ac3235412a89da84f704141b940af815e053413d8a4c8abb04645b9454d877e255c4a187af18ba25d229ac957189a0e341c3835d1691129e1fd812b13222d241c64129820a2cca057c70d0e0a1bf4399814d015e02a40e88a7b0d622a4a022c3fd01021b1c0b881790f22099404e85d716be20e40d0812917560112252c4a7094a1bb21bac3f518b109060058aad1905061e3fb80bf07f6264412f82670f1d02fe3fb83fb13222d12042c88d04820dc2005c00b06ea215404287ab19222342042c0bf00160dd442a81331046004c4358085078614d443f854d107a0ca41e188cf0496001c0a189b1030d15361fc859b071a246462b43758016004c1ba40bf8016004c04280bf06ea324442a437586d630ea05fc0850016231c411801310d61f0c0b188cf017e21541e186a30bfa0cd41ba883d07f21a9462a887f0d6a0d340798545072a0e5c1e983d501ea09dc56b82c3032224e22a2c80707b2264462b838c86eb0f0c5388c81115502fe61c8822810b002c468801310d6295449e4047935a0e32005c0bf010a011c00588290d52004c40984d51922314440840bf810a011c05f854506ea163c64887f48a8b004c0058047010a02fc2a2812d09aa26242c38575192223f442d89f50b2617644ff84cb0d120d3436080ea8a8b324442240bf8026021405f8545158e28b22a2c8710b1e1fda090c83307e21a1c33f84d709b210641f08435059e004205fc00b025a011c4c485750b0e135404280130242151405f80eb0d6a314205fc12d09aa13f451a8c6b07e220cc20a8c2d013a0044021895b059e0bf417a8625017e1a242d289fe8a8b0d1462886a911f2210a090c549140221c2042c0130242204c005804708aa02144084535826631fa0cbc3e1032e0f9a266c4950c950486023800b0242115626a8a3502660f0c5c0898909fa1b641c68919070e010c1b2c35b082904860058997008e13540098365108a1fd40fe849d109a12ec22a89890d2604843c6844901d612be35a848b9776001a22ac4d50a9215cc2c285b511fa164c4ff8b8886cb004c0058365010b13545b688eb028603e4287850d131213f429c85a5016a077c0c1803708aa0212224c5db04090d963d38865132e1fdc42f81fd0d860cd41b285930b2a165c483844310c623c430684bb0c9e194c2b487650e12122c03480d286cb280c127886c840b0d944884047808e002c26a8449095e20a44088133040912be22484af0015132e1cb89fd13e912be26a8a0511b212bc500449d929e117e2218c8c8893002c0238449104e204426a813309f615cc2c2809709fa2e241ae835b0f0a10cc3dd881a8893002c0238013140a13544378859026613ec1ce85d9171230bc441839b8d6a27c44ff4311816e1022106c0f911d5081e2c787f7025a081606184fa808f002c26a8013008e204c41386970a42206c5b68143129d011e009804706d625044ed801f052e1a520bdc92f1015046e37b8a3e808f21bc34a860510d9002e18880130016204c410804718fa20441e188210ab607f435188751385011e0058821093a002c3f880130f36205c40e8311008e164c2ca8597142a046c408812b07860fec32b838d070e1a8c103820d0d0e0d6c2fe8825146a1e1406282690602203c31e83310ad1046e2c9811b1036270c538844302f6287a08dc593023507d6439852d0dd1046e410881316da050c288843f0976145441280718c021332023c31100161fc40238811151e309a023c3110016004c409882100e207d4102811b008d071637686eb0d6621ca08dc79b102e207437686eb0ca63034296407180160c444108013102601c428a804680e3204c1528047903600965b68a671389002e188804700e2002c614855b18fa28041ba400b804a164c0058a1513fe046c42983c30d4617f419a860f1152232425d86650c7a20ec3528c7112f1002e012859303fa156c63e81c503fa156c43a81fd066a0f0c35185fd0b2e165425285930356058c50a860f115a221c00580f508be0e6c07585af069a1ad400383d50cca064431d898702990e6e63d85970b2a237c2dc84c109422c8c13c839a838b323c43a884c804b07f401286eb0cde1ad407583350236))))) (q (q (q (ReplayFast.packedGroup 6 0x158630184e68a9b15743f586030a9a166c13487b106ba0e1c27387e108862724299c2930d3614ca2aec357076e0e1a2a6c7eb0faa1e0c3f086030526183c2218533863617442f244938026123e3f486ff0fd9121e327876489071c5c3b8442b805a01bc35886fb0e210e9e0ca86210a99091635f8532805b1ba412286ea804b00b4012836d919a081e14086391191043602f817481371d341b9855115f500b6012809b002604340168013021a044437a820710461a7c2b0420795a2233a086c1570fd1009609480130fce026c012810d01d6081c2438804840f1f9c0d583fd074e20ea086c3f5021900960948013013600943f3810d900a04241bb8ad31042302c4758868804b06ac09480130fce026c01280eb15b220843a88c0b10d10096086801302521f9c04d836d0d7e10040128321040e1b8432387bf0342136c44985930b4601745048492804b231c012848f090621a2086c01302521f9c04d8821066a2b4c1bb89cb021a10aa249c1a106ea072c04c821a840f018c35f8577040e01e42ea4025918e0094247c6bf0406148c25d89c10a9223243708601153d10ae45488b311222324301873101ea09d421586e90c9a183c5d9442b8cde1acc2f385e50c7610aa1b6c01302521f9c41d81ab01360db407583a7891e21a41d382930ea1123e6058c3110410db6009812910760db443488eb13b609542474025804a22a21d3c86910422af4563848e86db1afc1e7801302521f9c463809b06be0e9c2ae882107760a1c49980c706da148c241c1df11510db61dd820316d60db4145898a86db22cc44887bd09260db402e85970905124e1b882390925157641d88c7116622443de82471116193c32988f9189626541a485950b9904a600981290fd2026c2ae880718fa21ac1398c0b0acd15762ae851d11560444475827310d6077c2b3c9c710451586475886a8abb06ac3638111057619e402e8c1b1291148632382cf05ed07062bb8c1e82ef1afc200806306be28c458081a10b5904a60948013005b146408883730ce619e41a2834906961bac4c98273038205dc0f08597005a1d2228bc557096e16e2193c87303ea0c9c0e24493877618441458bda864f0c9c2d58660848b165c43941df87761eb2094c1290026077c1fe83f30fa2121c3ed41df8136004c0ef82450fb5121e5db88f6848b236c51587eb048a23dc3c987dd023204143828733153a302c0a687fd0fb1077e00987930fba1f8c0ef87d1176e07f42ad81b506ee0dcc01386730cf20d241a5805d0dd213cc38685950c9e121c3b541df802604a404d849303be0ebc07c88eb0a41124e3f587930fba1f4c5158335158e0ddc1b88731023204141a4827f129104a6009809b0faa145c24987db18621f4c094852198161f62249c0130926026a28bcbb718fa156c55e87d90fa60eec4ea87ad0a2a1f82249c3cf0faa124c3c987dd0fc60dc44ed805d0fb216543a784c598161f4a249c2550fd5120e1b8888d15022522208c2c505c110062c583df8c921b821d7c6bf0dc219243238ba703bb06841ba81cb01320bbc10d81dd07bd026e009809b0fce231c48488ca8137026c00983af065f0cbc46843af82ae22141b2c5190d2e23620abcb990fdd026e0ab80130fda232c468836f11061afc1b285490ab6026c40543658026055c3f688d11196146408889d482af004c0ab88c7065f286c34b42fb8ce21ac424141578026055c34b42198a9231d2103c58b0aee1efc3ef864705f5077e36381710d7e162c2bb8079174e1ec432382cf142d0706208840d1122264c3ee417780921ef4262879282af149450d87e6822704ac49040c18ace201a009c00b155a004a015cc5f0719004e01588d1002621ac4b988ce80e7250c00d404f89ae2b22022c64707e60b3c2eb82f7067a028a015c045001600ac08983bf0266135427e84fb009e124c0bb81c10b2214e450a80c106b20d6c5fa850d0802105c0ab8219149217bc039417789aa13f41c6891912ae099c51a84148227044c005802b0ad1044e015811310b6157442c4113808a1354009802b02260d140bb84cb11b105de34b81770d520cba0bbc97311ad044e43884d5040d00ae0058aad0056011400583bf026613544cb84fd09f615cc0278113142a03041ad8bf50a1a28d420a817704ce145c15485ef056503061df80c1075d044e0ef85a4809f0efc099818b030a013c03b80c102a60d92015c013008a00ac422885909aa1eec24e884c8057002c5568561008a058c4cb802b113a1f24405894102032db40a184d513b623ac11080f90202044c27d86fd0ae615d2015c045132e135401585610a4224bc4a0804b13b623ac11080f90202044c27d85730b1e1274443458f96da050c02284d502c61bf42bac72f0a1a28dc0a6402b8ac201140b184d5132e1a5c44e87c9101625045b689db11d6088401580f902021bf427d872f18c9046e323811a8ac3004c437821d91ba1a52022c21d008a002c2b088cb0ad30f144f44561919a1576354805b065f1b342d489f4843b0874197454d8e822a4a28bc18b174a037c10c432f808a0cba25cc0f907190cbe5cc824187c6236210ecaad0015073e300863d097629da073c7ad1099034e3d687fe808b002c55682410016011446580d30a4222a4073854d07de21f435a819199161baa073c00b008a232c06985211152) (q (ReplayFast.packedGroup 6 0xd4c0ca8226812b152407586bf06b21b8418b85490d7e1b84317855b0406146419c84c10cc219942db85fd0b261b9404a85b102ea05bc52580670286034c4098337991e206a04ac5490d7e1b841ac85570ab6146407c810f01fe1574176838b0a2202543f8880f181e018c13482f317d62b9a04ac0a700ca0cdc1008299012a0e4413b871d15aa1c0a209c01300d20c7c04880cf0a96155c2b484130d6a14642528a9d0dd2289427ac64f159d102e3fd8123026a102a209c54901d61afc370862f06b2156c10185190b622bbc0b7841309ea050c252854b0aae156c4a285cd029216b419345cd86b220b43fb87a900c6048c09a8ae68827080c28c8aef082513d62e680db07822da427a83848b9b1fc440780630b6b048c09a87848b630d641db855d156a16a401f85b1066a05bc0a183ad04ea08ac14d860317a116c63f8880f0246238a2b4c01300d20c7c04880cf0a96155c101851901f2157457784130d6a2bd40164413894a15742a585570ab6152407586bf06b21b841c5862f0a2216c41cb8149064e104c2b445b18ce619dc2b4802c8b5f0e5c58581430b5b0da44434511905a1fdc2cd82f304d22fac3c740cf8a22033a2d5cc8502e9144628c8203082f13042dc40d38782036c0698bcd1322105c28845a985da0f0406d8ab5056e13d601f8b46819f080c06780eb0a322bbc17542ed81b60f044f6838704ce098c1ae878085d71ad437585950a2e2c5c01640cf8406146417582ed09ea033c0ba44f585d60bb4267c203060314642dc8af306010bb61ac80f9070e0f041c5810b0d7e080c28c85b30b260cd440787f10b3609a420084cf00f21e12175c2030a3207442dc84c10a3216e45798aef094a0d6435f830101f2042c08782eb0aba0e1c1c58b17179e0f841e0890d045a0bb427a85a302ce1c8a27ac359101e1fc41348b9f0f0911f625281f48603146457784f513ba11f4206802c85d7146457984a506b203e4085855d070e0e2c1e08b1705d6145c0fa42eb81f21afc180840918c6078c1f382ed02ce203c17587f082cf09e414c816706190bb641682ed0fed168e5ab8b0a8b231afc1ac83e10dc20ad436742298dbe1afc11442b786ae0ecc4bd40918dfe0244405855b00d2042c3e4889d040614644ee817515e607442dc85170dd203444394091863e01a437b83e3117e22743e4858f1082022619881ab0406146457985170122152453482450dc61a9c441862f011200b2048c5190406145c579833103a216e426081f5005a1a9c33886b1133e1b74277876b0c5e043c38f870d01220adc171458f94b618645af408985ce0b8404480c9057e0af458181748ad310342f4889889cf0d645cf8b49071510f628c8aee863f01a40128855087a139c18f854d9022153440881ab07ea03ac3a885619816211218fc02510aa01a421e881109ce0c7c2a6c7f509db156c101851909da245a18fc025087a2044273831f08bf213425b86bf0f5a0eec422845f06d10c7e012885500d210f440884e70a66152c2ab85490406146442487a309760a942c988570c0210843c1882b0a9a03ac35a831f0059153635f8471099e100457e4533840614642d984ed9382039e2c9884d01ce0eec647884489cf009442a806912122162267c577128d12de42680eb0d6a1ba43758b391551124e012849310a910f621e8069004a215425b8293188625144268b390886215c301829b04ea17e432686630b561bb225bc02510aa01a421e84938406146442487a3128a213457985b9096212dc260802d167219c42218a0f09d910f601288550dfe21621f2c7e915f230442ba4291921a0352034c0130fd200943eb849307ca156c3e883af0fa601a428a82910fc10ebe1fd85610ad101a600980250fae1fa424983e50ab61f441fd85490f261f743f1806915f21fac1d787e10bb6183c2218ab30be61aec31186e0875f180c19a854b0aae12ec2108a910ca6193c5498765113e1ca41528a57009a1bba034c293002600943eb87e909260f942ad87d107f6152c2ab85490aba1fac03487e10c1e110c2c787eb0c061574221860f05260c6c33e86850dbe1b841c3862f0a6501a6301833505261fa43c987dd0d8e12ec55587d5075e00a40f682a50cc6165c439806905410f96012849300261fa43eb84cf0a2a1f844bb829187ca162c007c60f08862dbc3418b4b0bee2acc007829108da10f21f2c7eb12ee1f4c3f487930fba139c20e842707ca0fec1fc83ef0fa21f54075863d0d6a14dc2a643e592ee183c221845b08ae03745ea83e5010600d449344e792ee1f4c3f5860309ce0fe44b687d489cf25dc3e987eb0c060cd42ae860f0886139c2c7c38b0d0a0d6c5a544e7935e324a267c0250926004c3f487d709ce133c3e983c10ac21f440fe87ad13821f822b0c3fb01b62be2267c4e7004a124c00987e90fae1fac2b087e1099e162e1db8a70899f03e42218b6f099e13ba2baca710fc1139e012849300261fa43eb87eb09ce1f4c1e0856907f21f543c187ad0fc115a61e08b1e89cf1fac3c987dd09ce0fec1fc83ef0fa21f5407581fd0a6e18f435a88df0a9b0cac01644e78fd615341c5868506b203ac35a84e68acf110c5a544e78c06139c37487e10c9a03822a6c55d0fd60a4c2a6862f0c7a1f5413485610fc2110c307831b0cfa1b845088953087b10f404180dd08ad) (ReplayFast.packedGroup 6 0x85a170c2b101d62e64034823900261fbc17087d905c60bee1fc82ed8faa092c3f542e3869a1f743c986b5070a0d741ad87b1003a0e5400383d5153a11ba170c0130fba2e643f78793056203ac35a806904720d5c55a8b3f12f20fec07c87d50fa207f42ad8537036a022c047802c85632e64034823900260d6413383850fde0a661f6829884cf0d6446241a998421c8a0b2c8410352202a0abc51903fd01a62708025009a05940348b9904ce0f040ab42af8d6a1ba4101851915e62a740b388c311421f342dc84bd0966133c07f8c0b10e20d343b983090d6d0a660b3880c84db09843dc426789c201344f4816484bf0fdc1c28387132200fc13086c4809301241f442018f5a21d43f041ff9496133a0fac809107e018c5e8415782ca01340ab882903ea25144d341f5809a1bd20f9c519021a07ca056c333064602b2086c10f021907ce58580ad0ce60d441a786e90e0619420abc04d0026055a034c01310b61f5c28c8559040621243d1851700d106f626e815d0a1906a603180aa82cb004c026816482d704d43dc416582ae2e641b240698d521bac2ca8417005901360098069063e01340fa81650356085c0b581a90662302c43583c1052606f41f781f2837b0a4c0de81f390fe1ad41a68773165206e451283d50dd60af40f7c19304fa11043b4874a837b1afc1ac8c6d070a317c07888cf07ce18f415a82e08353302c43583c1035620f41fc897b04c60bb41a1835d027e00cc1ca82750c220aba0b5c1bd10d6208c08581f7187e26940b581a8837b042c0d581bd03a306ac16d81d107de21fc35a81f70f82225436380290dd215240d781ef036a064c045808f10e507462ae8ab5007e04fc00a826c837b0edc1ab8823107a0fe44bc855d119e00fc09f80ef075a09d461f8603053505960fa804d063e201c1fd816501b7036c1e08bcd14410596026831f03ea01a400981d1037a21ac411832902ca14740b5c8ab0402050c0b58a650531059645b889510460ca4435825f03fe07cc0b286c704ce194c37482fb0dd9099e43588230f82225445b8723119e180c58485a284bf225445b826700ca017c585825f0ce61e62133c1730532050c13a8969148e22aa12fc895116e2c2c1a789d9148e080659a8542837b201c1fd8357076e157455a83d9045a08ac11783ad03ce0ea436381bd080e02dc18e821b00521a8405c86d30dae18b20dec3fb0d7e0f9c61781bd0a0e1b8418b85fa83a3208c40383fb107a074461f83b710d6080428e8b35119e180c2a1816b054108064118807107a0fec0e883b710d630fc44a88b7035207fc0f988cf0c0626ac14d82a1161609e45ca4165821e03fc0b288ed061906a63e08895116e233c30189ab05360a840d4827904ee01944f08b51161603fc391867700ba1c0c2cc87e50bce12143b241f5809a004c4688a1b00b507463528544809b0c7c0348013009a0fec10b81d102ce078e1fd87970ff6200457483ef01d61ad41018519153a1ba457981e30fee0d340038773028e06e41ea8309044a0afc0ca873b0e7a1d0438187271526043c2d541e398160edc1f786c716f600a20e8c31f009a053c034418786ae0e24133825f1692290c0ae84dd137e03dc18c8bee829f0fec0a781678ab6042c053c2030a32029a0a7c3e31015025640d878310490246048880f10261fc435285b50ab902462d48186809b0244034831f012a080c28c804d0216156c053c5ab099d01361018519009a03ac35a84a5153a2bcc053838f06ae0edc2ae8ab501f205bc0a185a1075a0f541eb822b0cf20d5415f840b09de1cdc0a740a78406146457986b50dd22a742528a250a2e193c05384f514961d4440983c1030d029e28c82030a2e0cc4577810f044e105c2dc87210cb60b9a026c04d01f2059c1c783590d7e080c28c833102ea05bc02b8143014e105c5258067019215242c886e10c5e1ce417185fd056a0f9c0f1840906320c3c64483c10561029e101851901f2029a0b3c04d05b60226101851901f205bc0a1835901120f045ec818681131afc0a18089102625141b4886281130d641db8ab5075a00fc115826c809b0d642ae8c6d071601340448519040631b41e086bf02ea05bc0a180cf1496034e0338c88819f080c28c80a782de052428b8af3094a2bbc35f83010a921b843178ae3064d02261e086bf0d22080c28c87a710ca217c3fb881301122514525869b10c62bcc28b80a7005a1b84337862f0fca21b2056c4a51616168c3398a7a809b03fc0878c6d07821afc1018519066212945778af30a2e02b4069854909ca1b8431780cf09821ce433085b70c9e164c3728167102e1914647875b10360134226416780ca08043018299072209dc56a87890cf5033e06985190406145c5798aef094a033c40b802d064e19cc59340cf8a32080c28b8af315de129408789450b5e01742c98597019d034e28c82030a2e2bcc577841703a216cc43a8593066e033e252816703ea323c44340ad8a32080c1988aef094a31b41e083590716157435f869110be1fdc4098089128a1a6c43180a70dc218bc18b886d0c06067a053cb650bb2110c18d4095812201a418f8013019e104c04a86b5015202b4053855b0406146437486eb0c9e164c113817502de292c033814301a6287c40d42278a96155c2ad80f9021e03fc272855d15ea2a4c3b287030e82))) (q (ReplayFast.packedGroup 6 0x6ac354802510aa225445b806907b215740164069801220f4270804d11a6003c07580c103561aa40128855112a22dc1308ab5005b21ac011c34d14021b2c2b18551003b2c6c003400f8012138402688d30d522dd42708025001221541ac8013009a234c06081ab107a018c1ec838b04d2006c00e8549001d00760ce80d517d603dc050867f09be01e2007c00909c2013446986c9119d00262708025001e02bc00984e1004a003c3eb85190406213c42487a31732216c034801d102215340048af30a2e02b4053808902ea008c016806708bd00b601683270d62165c37d82a50e2201ba053c63d10ad022600984e1004a003c3eb810f01fe080c28c8069003a204400480ad0662213c42487a3014e1304330864f0111029e00984e1004a003c3eb810f01fe080c28c8069003a204400480ad0a2e2bcc42788490f4600b4358808995261c3412188568013003c270802500261f5c28c820310921e8c004808901d61ad4053854b0aae12dc587802c8113002400784e1004a20ac03480130fae2e6442d801d0a9a02243fa85190406213c42487a30d7e100405385490a96155c238862f0c8e215c47e81a1151205d427880230842177c39c842a8013003c2708025105601a400987d7003a21243d180f901fe043c05a80eb0d6a033c272885711120022067c5190406105c17540b5801e138401280130fae2e6442d801d0a9a02243fa86bf080202d42a484710c8e077447e40b589c2009400780130fae00742998810815b16cc43a80e6811313b4408401d802613840128069001e2e6442d87d70a32080c42788490f4600743fa808909d20fd4124823b01d61ad43748a9d15e602b45d884b6815b146407f8b510e021cbc1ea83d7069a0c1c0d44089801e13840128b9910b6004c3eb806905261464101884f10921e8c6218945092615242a58557096e0434238862f10ae08fc30180f50e722a4c193870d01fe05140b7401d8a32042c2ad81fe801f2e6400780890482053c1f18069047202b4007808900260e2c1ac834315da0e341d98203087a146444e8b3d10de220c00e86b502ce2ca41cb839507aa2bcc11081470e0102b65cc800f0112090405a814f015902d628c8696815b02d407c8069001e02240568203087a146444e88bf104e202c055821f12ae0ecc43780a70a96155c0b78175028e008c38187650d622c7205ac1670111028e15b884b05fe0bdc09f849b01460b2407880b508122f3a056c089001e2e64120814f00d2003c0448013040610f4149851904722bb407c8a4b02ae152c2ab80ad07c6227444186b5005902b6034800f0112004c11c8b9904820a4c57680f90432055a044c013091e003e5cc81e10782003c0448829015a0fec0b387f0815b02240f083c1001e02b40758167076e1d4440940ad83c2003c1db83c10112204c5cc88290a32080c034823906b21afc1c580f902de050c06780d302e902260078519040607841db8b9900d2004c270808915de043457981c301d6059c05641c387de0a62044c00f0a32080c0f083b7078201a411c808901d61ad40b381c307161a141a1835b03c62bbc5948007131e1dcc37386e9021a2bcc0a38277052a05d457a81f30b72139459d822683e71c14250873d14b1078e4a288630c1e159a0e1c00f03c2022407586b50a32080c1db806901f2070c3b9829502e9070e28c8a4b0f4e217c267854b0aae00b2044c1c3001e1464034823906b20e2c07c8a4b019e003c0f0851900d208e41ac838b01f2292c0e186bf04060edc3d484cf0ab62f2c5d881750fee022434d886300ae048c09a806312bd070e007851903c20edc5cc806904721f3445088c310e2078c07586b5069a2ca40e180f9071607cc27282270cf6187c37441f3840616cc2c989fe8387080c28c8af30385078e5cc81e1001e0edc43882030a3222843e68af3118601a411c8359071603e40e1ca4b02ae155c0f9400f83c20f045cc806900261fbc3e982fb002607841db87d907821f4c0348239001e1f440f180eb03860e2c34281fc838703ac57c85db03f902e60e185770172256416682fc83fb1ad41a680f30fba1e4c0038773153a1ba4375814304ea0a5c14a864d0c9e16544b485fb09421f8421f851508a1078e00981e107821f4c5cc800f0fa201a411c835907162be40b882ec801f004c0f083b70fb20f043e987dd0f2607f42ad800f01d61ad41a68537000e263c3b981b9153a1ba40a182750c4225a4250887b0fc1003e2ad81fd002607841e083b700d208e42708359071621d400787e083c3004c5cc82b101d60b84100816700d208e40f081e3156a1d4405f41e380d208e45cc82b101d60b84009820103c2059c27081e283c3059c35a88a1118620a40f08871069a2ca43d688b1055e152c00381b907aa1ba40a383a683c320345ee8b3f01f205ac4b2814303c108063f787d3075e1f440fe855b04010b8615880eb173201a400984e105c2080c28c816705c60c04577810d15e602b605681e387f6085c0f140ad953a1ad4450880d10e202b41fb834d000e1dcc42183d5028e0a5c3b38a7c86030ac417082e301d6059c0348239070a0e34343835d06b62d14205800702860c0409a8a868603080c28c877701f2292c00984e1027e0074541416b82d62032171c519173201a411c801309c22ad459f80f91496133c2a48a3b037e) (q (ReplayFast.packedGroup 6 0x1bc456688090b060fec12282f101d619fc0ccc6a70915059e2bf86490dc50586210806b0a3a0cd457589ab08a6113c207816702c1048e035851d1866048c42b886d076e0472091cc330322048c19a806b0de22b343fb858307f60bc437186bb0d7a2ae41508649049620b20c8c6f1188601ac56687f50b060a84125882b09d210b2091cc33076e01ac28e811d866a2b02072c009003a0394378811d11e630dc08e8c330de223cc0918345158e23e441f8b6d13b623ac0a180f9022e20642c183fd041e27cc1cc8998824721b4127842111b603ac43b87830c5e28fc416411d98661bc43f087eb1456236c075842110ee1e0c3178a3f0fa903960728009003a1bc4619811d1702211442b81231099056e41583cf0d7e28fc1148c2b0c8e056a0b5c5830489048e42787a310920024378814f01d6048c125882b147e0fcc32486470452056e2b788fc824726d43c1862f147e20aa08ecc3300121e4c3ee87e30fae1f843ec87eb023a053c3ed411d8de21afc1f786dd0dbe30ac2b78ba71902191c3ea40e58012007437888f315150196186834f04f9007600e8829023a019456888d681c32c1c5824065803a20a408e885b02ae21c446b833511421f343018b0901c2019407586b5069a2ca43b9800707aa1bac13b814714fd0196070880d066a180c07a8b09118622843e6835907da056c31d863d108605c4091838b047209a414d82a10f7209dc03280e5161623b4381805d0b321d92091c80d024605aa0b3c3350c062c2428e806b0842114c32d84bf12922c2a0adc80d066a180c58488c31142197c332864d02b6210c0b881611162183c0cf823913d62d040b541618c06108425f85e30cee2c2a0adc24b07ba056a070c3350c0603d458488c311421f3456688b101c218ec0c886730d660e5c1ca8765028e09dc38140e18c06197c326849d0d0603820adc603066a092c069863d0c9a067a0abc335076e173a08ec01d10521fbc08e800911ae0cd41278ac713ce0ddc438805701f2045c1de818b041e203208ec009003a230c45087cd1052216c1e18a710172235c619808910e20474075814f869a1ad419a80f50ee6263c00383d307aa1ba4375827715ae14c4074814f0c7618f4387414f936a199412884bf096a2bda08ec3c306b23204421800f12860e1c1c2812f04d9007600e858c81370f4c112827c803b1aa4373809b0d520074088859f0c9e1d3415d82730c7e15441a5824f023a1f140b0401d803a026a02fc3b7156a15745388239007e07d44da87ff106a26445fc401d8d52240c19a86e917ae18fc31982810d9a196431c85511132215c41f8765023e21b400e880911321f140318be913d608e4134829b05421e1c13b805f01ca1c0a08fc80907ee2ad42ae826904c22f4204dc6a90dce163404d814480f3067403c81c681371aa45eb89030c7e0a0436686330c7215443e288990eca047c4d480eb013621b44758baf13b5026e1de835f11321f1404d80f901b1047e0a7886d023e226400e414f90ae20243db883e828b0a0431c87ea823f215c5478808823b103444c86031801026e1bb824d013501e62b8858100f21b0400b401d803a03aa089c581039903be1ab83a9075a079c0778b491792099c1fd8407027e0c3c01982a881cf056c0cc80f6815b180405640db90c21b2a06ac0810c26110c4ef845d12a6324c263812f105e0acc1c6828907f20cfa069c3310db5033e08e8a6c81831afc0ed8c2e817329c45c788b0816b09a4130879080fb22f40c2818b02aa01f2057c3b101130d5c0298ab712d603641b0828d011102b621089a2814f0d5c0ac80d9014e259423540a786ae056406c89b700a62594044c12f023e1062034c3f90d4a31341c3404d901220fc1318112805b08e425c401b9692209a007c3ef0a7d0026004802d09c2009442a806911a60fbc43f86b500261fa41fd8abf100e01340078823003620f444a88b70dd602244358c0b065d022608586b5069a2ca41ea81b90326110415f82dd0ef206d42b2864480d30024270802510aa00b400d883d12e2233a016c009001e208c270802510aa004c01688d3009a08e419783c101b62ad44f68267070a21ac075835d027e184445c885c805b0024007882309c2009442a80130182036c197400f8012004c197800900261fa4270802510aa003c00d883d052600b446983ef07f603ac403821702162b3445581d107a221aa016c4e1004a002442a800f003620f4060864117a5006e1fc83f70182234a007c009001e28cc468400f8012003c00d824b119d008e3b989250dd1006e004883d09c2009442a800f04722ad4435801b13d60e2c1cd80ea8037008c07c80090036234c41e84e1004a21540078239156a21ac00987e901d601a40d583d9017228ec0f680070ee626940164069900e001c3b98acd005b050c13a89691155008e004801b11a620f4270802510aa1afc01181ab02e20f62011c00909c2009442a800f04722ad443580130fd2201c56688ab166a323c1b4850516dd006e004883d09c2009442a800f04721f0c35480c103562d0401183d90036027450086cb0a9218bc42881cd05fa0bfc18581d88047002406081ab0d5220f4270802510aa003c11c8ab510d6225445b8063004603aa007c4e10012013446986a916ea003a00ec34d0039003e00484e1009a234c00780eb0182) (ReplayFast.packedGroup 6 0x180c0d5810481db007403e886f03b621641f780a702320cd41ac889d0f9212940048195022e07c40f180ed01f2040c08a838b047223543018c81052a1c4c15040ed913a1f2435f817101da06bc0d9808d0a92154c370862f03ea2c343da865e81db0d44269814b01d9078e0ea81d300ba0e5a0cac3ef06b21afc0fd808b02e203e41c5823906560b7c31782b50dc20f9c2a4818d036105c635f81b5035a15240c686e107ce18bc50e4117913a1f2443784a50e46302443781f5161a045a08cc65304f229ba08bc89d0f9212941e785a701621d4c08c8195038a12940588753022e05c20cac4610c86023c16282e482e31294384875d0e4614b423e846309a22b7c39284f30a5219ec2118b568233154c2b2847c822f18f41258635082101162eb80390089041644e87c9020a1bac0e2866f084e18ec2f1410586b222fc3e485a70b261df42958a15016a065c4f580c185963132053c8270fda090c42c407d8402029c03e80c1020a035c0fe86970d2a1ad41a388db11ee138c2ff86eb0dd20f4c1ea867b0c9e088c0ea8531032a1cfc26140d7820a007444187c9113a1ad41a388f711b61bac1e983d50232088c08b40c183b60074060892f03fa1a5c29e86b50a361bac2c982208183202c29e885880fb080406080a703b60074004807d03c6243a03ec6bf0d8e202c29e820f0b060fd442c81711082058407c81cd0f960ee41458287049201f403d80d7115e0aa446a82390f05030606081ff03fa1a5c48786b50a3617f430586eb0dd22aa440d41ff8182029c10081db003a220c41387c9113a202c35a853d10b2236c1a3823d049a0f543758105022f075453f40c1803a085c08b40a78402007406081ff052e220c053874310b10a5e48781fd0c121ad43758593014e1d0c110c84d02b2287a0ffc22103fe1a52110c0c111061d0c100801d10b202be1da80ae840308841004295865a13aa144c5d90da909261af824884ff0df45b040ff8d1e03fa136c03118a1096e3478c8e82270fc4089425180621a5a048cae901210116236804484932f7c16a407987e201e2123c3fd0b1d05de1fa8176809b0efc0264245877e129a121c3bf0a69039e1b180e684830ff420041c187ea070211fc3f30a4108ee0288bf6819f04ac06742298af62aea113c4451879086624b8c72822f03040ed8009003a080434a86bf071e1b1c44e87c9104e202c2c1853d07ea21640b88117108105c63e581710e6a0b044f94117866a04141238abd11f2222c14d8119069209fa060c0c103b6007410c8221022e078e2ff83b906be00240f1840508062f7c06288bd00f6282a110c01d13021fb210cc01d042f07fc41381f58c062352060c1db0402030400e8695022f0ee40fa853510b2045c0b0884112021f2c1dc835f051612b416a81510ad507d61f783f310b2210408b816186ee095446a40c183b60074060869506be209c420816110b2045c00f837682c30ed403440c1842e06ac00e81610d2a252c09781f508060ed44a1826705b60d7c3e58c4d11c208bc0604217803a0fbc1f98161108228144074161803a1a54413816110b1080600e86950fd907fe30585ff10490416082834b06e507f65cd869483eb0d7c35f83ef179e0ed44a583e112862864133812f045a11cc0d38155114506ce2b2808f0365027e16882d305821e4404f8a6083b7076c00e88d90d2a07862ff88d683b71aa40f081da83e70cec06241ef84c605944f5411380c61f2c60e83e116e20b2416787910eea298404e8112814f0efc05341e384b61faa0f0c2810dd2196434a41dd8a3e1a5a0edc01d03b3312414041d1839a039604e8790803b0394004801d0353184449f416783ee042c0b7415b9426056a087c7e11702213207fc30d0dd209d4326881481d7147421086010cea178c07f810f0d590396072801d01d6215c0b38111181623ac4364167803a2ab43f540eb803a00240758b4f10b61844605887102ce19c423388b1139229c40d486ed0b26128c50f41a98c9a110c5538bb50b7a0a8a0b3c01d0c22059c45886e915521baa0b3c3450222230c45087cd0a3a108430082f90ce9019632788730c8a05243a28065072d03ae00e80eb078a2d3c3f740eb95460072072c01d012f0f04551401d81ca002400e816703522044378836f04e603ac04b895c8353002400e86f101ca06a407586b502ce169c0c88813069a1d440e1cb290ee606e41ea8a250dd608940f741a98d7e05ac04b83ef0dba1b7c615856f0019059e0728009003a1bc43e988f3102620940d488111392206c0e1880f18fa1fc42c183fd17fa1b7c0b38b10838728343c141a9801200743788b80812f1afc1f98a3f02ce191c36f856f012d039600480e514f200720b0c247171901b612583290c0618f419582e705421994046848100da120c254400d8c96189c1ac83e7032e003400a80f1180503960d4816101ca2b4445641a9801200740b080e5033f1bc44e58acd048e257440c858307fa0dbc114416182c2213419a88ad0f66221c61980e50012007437885a7033e218c58481a901d61ad41a68b290ee6001c37583d504ee051c2988ae083530cd43d98887114a169c35f83ef02d61b7c36e87ff0a9218bc0fb810b0cca06d406584810b461dba0cfc009003a0646378892282c330cc072801d0012048c0b0819110ad058600e81610012)))) (q (q (ReplayFast.packedGroup 6 0x9d42c9864d00ea22bc4d2802d148d00e640583fb06b21afc1338c6d0dc20594055862f062e23542ed822b01121c6a01ac01d004e2b34457844304b623bc24e40298076009c029805f0cd61a2c01488d10dee2a344058247008100a6029805f0d16009c01d86c702c6138401a80290b0628ec01c804190821bcc46a40398f961dd414783fb06ae18a42df81bd016a0e2c05585db058e08da014c05f0d16009c01d8053006a220c336835705261b1c0b184e110162b344578443168606e415a88d50de621041fc8629016a0e2c09f8041007201c417e86d7005101c62e2817c806b1f2c1ab803480bf009c0ee800900a6009c19a829300761b1c0b184e10f96017c44186b500e2202c1fd8583147607b43ba828f0dd61ba42c9864d00ea22bc4d28a4701f208e45764075888623a2038c05300be220c35a8357004e0cd401d8acd115e110c37586e90b26193450f8aa70a1617f434188d50bf609d41d1829b0472092c4bc884080bf014c3e5800906ae00ec01380358d7e0fbc01a840508060314038880b0b061dd4370805f0c5e0c5c03e8075115e2354044c24b136901d63e584c708862d0c2e489350bf60a2434185db083629844a7843100ea142203ec39f051a02ac636407188061afc0d58acd115e110c5a18935032e01c436e86e10afe16ec5308a1f0bb218ac1d240718d7e0c5c3138a610c920c4c5f682d680bf202c4208165165d00d63e583ef06ae1afc1f08bcf0526058c46a805f10162dc42c18c1d0dc218bc51e831714c20904248849510820c4c12589b5115e110c2fd84590bb6106c055803515d9017e0d58acd115e110c5a18935034e057c0f28a1e80a70e3c013803b0d2200741db866d0cce19ac0298883171e29c403888ab040614645468af30ffe0fec2ae83d501f22d8c0b74053876e0d5c1338c6d047203e45c78a71066a30cc4e588ab040614640b7814313660eb201dc1db007600c442d88a710ad00ee01d81db0d1e268201dc1db0d160f340ed86670076302c06d88288077076c1db805306ae199c013805f007629c403887ff1162097c5eb883480e3009c1db851d0c1a01ac08e405f804e0edc538805f07da264455a855d047204d44e588b10efe2f5c031883480bf009c0ed8667007620345eb87f3023e0fac31c805e8077240c0ab4027804e00c4347868b0076022403e8859108a0ef40ac8b8f14e2247442a884d10ae10fc28a84bb00e101f6044803b004e1a2c347807d10de0f0c5c78aa314e221ac409886d10c62aac539882d0fee02fc57486a5132231e203ec03b004e1a2c03e83b0811300ec013868b0d1e00c40448859015e21ba044c03b004e1a3c01886670112216c42283bd02b22f040498687158627a43508bbf0a19024e06c80cf12061fd2044c03b004e1a3c33483c300fa21c4538886d10c618e4043c601145101f601d83c3011100ee013868b0d1e1f643f684c5004e1a3c3ec80310fae1a2c3f683b700fa2e3c3f48093007501f603e802700621f5c34787d90d161fb41db87ef06ae2f7c333808717ae097c3ea407d804e00c43eb868f0fb21a2c3f683b70fde00ec333807d010d027e5c786aa812729cc3e883fb07ca1572043c9030fa101f61f68ab5047202b43f5403b8aea1fb2013c1db004e00ec03e8093019a021a049c01d0fda202c413824501ae216203ec03b004e01f40ed801d0012027c05280a7125e1a5c34a8973041e024c42b8b6d02860d141b980f9030a060c1e480811641029e0528009003a076c03e802700760e0c04f40a5801200740ed807d004e00ec043809f90de1fb4405820f0b060fd4053827b07ea027a01dca33014a00ec01381db003a002444187ed10160d3435a820f0b061ba406083fb0256297a01dc02700fa00240ed801d014a28cc3f6880b041e160c1fa803b1596027e0bc80630582074201dc3f50b06083c35f8359183204ac01d83e10dc20dd41c58113013e08b45e140a580fa0074043886e80770fd435f835902561b840e6838b038e00ec179819b06220292013c0270152031c06480cd92e62204065c34d0d6a001c512809b15ae1d2c38583d501d2053204dc34d0d6a026c3b940c9946602a2063c0870153009c03e801d10de220c3e4889d117e0d3435a80a90ee6001c1e983d5144a1ba411280e90c42064c13e87450e8e24dc37e86450ebe0b0c0468565022a06d2054c01d01522352060c01d093e2162054c603004e220c35a86eb0b26007403e886f117e22743e4814f04b622ba013c1db0012009c34b86950bfe021c0498c7d10ad024e2ff860b0fd6146c2708825115a0efc06a408780fa0872013c07d003a21bc63e801d00fa21bc0ed885907de029c19a8359113a1fb425286bf0012169c07688410c52235430180f5010e02a40f881e3004e03e41c58239016a0a840a98a1500ae16fc0c14027835a06bc2a485530aca1b8437d862f0e321db433280930952009c4da4087803a076c1f788d50c060cd407a8359113a1f2425286bf010e03e40818115071608e414d82a104ee23b406680d101921c0c332862f0c761b843b285490d6606c429886ea810f007400481db07de23543018119066a090c1ac86bf020a07ec04385490dc218bc33280d101960a840d68239031a27ac06083e6810f031c0d781b5031a021c06580c907ce199415082c90c5e08e41a082fe820b) (q (ReplayFast.packedGroup 6 0x1f5c0a287ef0fd6009c56387d8804f0a4c018801d0fce28ac46d87db06be009c2c28573174e13545c440278fd60a4c5158603006200743f3837701f214041b8841d1739002e002800b004e232c3f683b512522354437868f002604cc5a788d90af6241427d85010d0e10740198029108100ce1fc80b5071500a6301824b12d9009e1e187e707861fac1e180290fde00d402783c10fa600cc3ea83f90b36009c27d84fd0b0a2e9c5c4864706860d741ac83790f621f6c01e86b507a60ad417e40278d0e1364013838a8067180c125863d00662d542f54035878600a43f783c10fa60edc017837f06f61f6447285db00661f5401a867f09ae13dc4ac86e0806b244434481990fb500ce30183350496011c069829b0fc2193413a8a6280530f0c0a2402784d21ec2005c005004e00cc00588cb0f9621bc099868f0026169c01a88d9005215ec40584fb0d0e2f9c0348827108223541948603008e01b201ac00b169e2352005c033004e00d400580370076004c3478aad102500ee0998b8f0f9e20a45f3803a806f1b1c4f48aad006d00ee27d803b0316170c5c0403b810201dc5f0403782661b1c3ce8a710d422f5c01b880e801700cc01a8027052600ec01f800b08aa2ef201fc133171e1f3c53886a10172235c619805f108600de01b803e80bf0cd4023c63d049617ac15084470cc900ee0198035004e00ea01bc68709f613f45f085c3006d00ee09986c700761a3c5a787c714e22f5c41f803f06861a1c5628396807f0e1c13f838880771aa44e8886c806f00dc0c54035800a00cc01388690d1e004c1038b8f119900ce00287e70fda00cc55187d2806705143f783350d462e3c3f585fd0c1e1fa43f084bb0cca18f43ea84d507f21a940178046805304e42c483fb09f61a1c1c34027800a00a4019802711960624413402786ae00140198029004e302c4104033805213143f6402980660ec4019809f000a00a401989b9119900ce00280290fce1fb43f781910fd20cd43518a710bfa1f843f584bb006600bc5be898880671a9453587d4805f04ec09387b0805b08bc5fd4029828a00141ab8207004f04cc06c4001869a06e415e82b9000e026c3a2874b0dfa02c408a808d04ae10a4000802e800b00a4002802d10f2009a002c0271626001442c801d0d1e2114605800510b2007434786690f46213c4248027188620440198855040614646028b39109a110c01a8856806700144088859003a1a3c01d80270de224fc4e48123167100b60138b13000a00cc018868f10b221146058027006600c4002803b0d7e00b43fa885907ea0bc442a868f108a2044602884d14e20da442b83a10de605dc4154033805a001401d802702c61384004801d10b2202c0888033007e0584420403f8b060fd43e586bf00c600fc0378791013a017c19e833b018a1dd40cd81c880df1f2c1b3819d16e20f9c18a82cf0eea10240e4807903d602845d48a6080bf0fd43e58265013a08fc17a82ff059219243ba81c114c100fe2c183f50f961afc39a805f0422026419e81c9039a06741ed8141007e294a019c01d0065017e1fa835f183a1afc5b887cb0e6a018c0898a2f067a1e445a9884a805b009c589802c8073074c0748048805b00b4013810b000a00ec2708039006204a400e837311d619e443788d508ce10dc457403990b200743478560805b009c002802d0a3e094434c8810805b001401d8027005a00ce013800510b2209c00f8272805b00743358031151a204442a8acd167224fa002c02716260012014c68b03ba009a00dc3b317b100160138163007600b401c8029104e21bc3478009000a202c1fd801b00661d4444140339016160c1fd87cb06b21afc02f86e105b60c5c0198211113624340db84e68067160c1fd803316920e044fb40338b060fec35f86e106b20e2c05585db050a30bc2fd8b5b0a06192c24885c8800b00b401c886f0d1e00242d3802700520014441834d0d6a070a002c027035600b401c886f0d1e002401488270076058c270803311aa001428e88af0c26010612d849d0b261a0c57f86ec80670fbc19083311082098c31489eb0082098c11f89eb182e0fbc35f87cb0dc2192453081a50b3a136c2a38473185e243401985130be217b4156400580760fbc35f8027021600b401c886f0d1e00240b38143000a1b7437085490b761d8a002c027005a00e4437816702861a3c004803b0c5e01bc42086470c9229842ce84db000a30bc45785d1010d01be013802d007221bc0fb810b02ea059c0a4803b07de0d6434780090b4e22fc44e87c9005205c4045808f011a071456f8ae501d61dec38a806e80bf07bc420405384c627aa020c6d70145006e4138957132202ac00d838c807300a400e868f012e204a016c027005a00ec01488270766058c270828b01de31b40c3402d871e00a401d8027003a0edc3358b8f005a06ac1fd8091156a08e45388c0b012900b66058823151a1fc2014ca330052009c19a802d001219a4347885f0f4e2194437886b040614644a288630c1e110c4368035821a145c579860301ea19143a280350bc62d9c2f340358c06107422d845700ae12c419280e0805b00a4013829306d600ec016868f10de24fc307812310c500b60148027066a0a4c01d86c702c6138400e886f079600d440583fb0b0600e44418a3b0d6a07b43b986eb0dd2) (ReplayFast.packedGroup 6 0x218c025c68f095d00ee45684d5146a0edc1ab803b156e1a842f686890da62e44043841d0d4a00a441a403580d6304c55f8163066a00d42918a85169a10fc5c14035866a01ac14f804b054208e44678895008e20f401a83f9156a21aa016c02d014a0254055805f957e028c2918a8500be0a92051c0a310a900b635f8359014a13546178a35016200b44d640b189aa28d41ac83ef0d7e0e2c2248bfa814b30cc056806b000a0cd446487bd1122231c101852309761e8415082a50cc6107c2f085970b2a1ce4439400d801e002c0b186f1171e003444180a5078e0e3c058801589aa2e84396857b046a1a4c27c846d125a125410c848d0dc606fc09e821507fe005413780b701be0b62058cadd015a067c09140a5971e1bc41db80a5015f13545d0872d0af613e41bf84950dc502960028c33015a21a446487bd112200d61a686b501e60cd40358047000e06e41ea8b09160e03d40dd400d8de2058c00680a5006902b600288a8801b1bc40b586bf07de2dfc36f8c2b0dba00142b787bf0c8e0032012c02510a502ae42688ad12aa1ffa034c6f10d7e01a2054c2551715029e0198031004a00745c783bb10d1025626a8a350d7e16241c98094814b1afc26a80a50d421a741e3835f007617b448840a3844e0cd405140a58de227ba051c06b0542093c40c88cf02122e1204ac3f500da1b845c882050bba133201ac033006200744648821049e00d203cc06307e2073403c80e4812702540318587014210d4049409f92322f2204ac3f106be28c460e8a6081271e440928bea801f003c037408d84960232048c84d0a46215203ac4d5120e2e5c34e407181f223da011c68f004500fe60a886a806b001419a8a471151003e01a803f105201c401a803f001e002c03a88831052302c438808f0ea101d601a800f11ae008401f882900ea0954421800b181621c43e7808f101a15f403184d500d9023e08488ea80eb002c61287cf1716203426a81d700ed00fe00780351162002c035803e80db01d427d403f91ae22c4303824f087500f609b81cc806b003c0108035169e21b435c800f0042002c5a788ad09aa01ac01e806d119d00f60078021006a2d3c43688bb11321f1426a803d1012247c07c8abd007e20fa036c0310a4601b2045c41d1721003e045885b001e025c414400f80160084045885b001e21c45de88d71162181c005806b09aa0cd4023884313960a7c11c8275095e220c1ac89eb0276049c3dc85db13f1003e26a8c2316ee20340078c0b1051003e55b85fd1162235c035833503ee0edc1ab87cf054208e41258ab5167e003c07c813b024e05b446086c4811b0ca4150408b969e215c04580971049022e01088ad0016058c045886d12c610fc0468a85119d01b6101806c811b1a3c456800b00d613545bb8809186607dc19a82a1099608e45eb834d053e20fc4418391156227aa045c8ad00d613541ab83b718462adc5bb85fd101207dc19a82a104720a7c59f827501f202265c383ac810f1a4c5e240778afa247c03ac4f90d26049420a40718c223102036c9f513fa05ca01fc4d5146a15f448f8b910d26049420a843916b2018c3fc403b89aa241c5f98aa0804f00741034021800a0db2005c021004e1fb400588590062004c01d87cb00da01d42bd890500fa1e4400f88270102235412a803f108221bc03888830c26259c45e8007144e23aa038c031002615ec03e8905182e1e42036c021004e1fb400588590062004c01d88d5003e0954413884100ea15ec03889d3110601b4065886e80e319243238b2b14c10086005802710b20084038403f804e1fb401d800b10b200c4009857b00fa0ee41d580270fda00ec00588590062004c2bd890500fa0ee41194021916a01dc1c78027104e23543018335001621643f6803b0062004c01f857b120a01f43c8821f0f9222741bb83710e620084150407d8262293a03bc02711aa22bc01388270c0e002c42c803b00621fb4009803f0af613845ff8a4080eb009c037403f804e002c42c803f00e3276c437403f916a00fa037c1d911b101b60ac828b08ed00fe01388d9001621643f68031002600ec27088bf0f922274413803d101604b45ff891e807b1aa401882810d9a155437484890c361b0c3b2403b804e00de00288ca804f00fc0058027006e00ec0188013007a235c378857b13922e3c03486bb0d7a29445ae817f125901a62bd84d5046900fe0138aad007d017e21f8593120d00fe0058027006e00ec01e8031002626e401f88291026017c106857b0de2013c49d8a5112fe27ec473405f92ba276a01fc24f0062004c46d8883158e180c19a88710de215ec35f89c90dbe218c1f98047105900f60058027006e00ec5a789b9006a21b201dc8570076004c5a7885b0de2273c01d8013169e216c378857b11e6211440889c9021e180c19a8013109e2124023811902b603d4423834d0d6a1dcc1ea83d30dd609dc2c985310586172c2e387530426119423d84c880771a3c4dc8844806f009c01b8031003a00ec434801311922d3c46686f1158e273c410403b806200744648031003a0ef40098b8f169e233201bc00b006700144294027801600dc3f780270fa61f5c018801d0fce302c308869d0de21f643ee8793006616243e88101138900de3eb8027006200743f384c50fb200d635484d504d900ce1068988804f))) (q (q (ReplayFast.packedGroup 6 0x2984038804e804b003c003800d00162354405802710b21f2c012888309aa112403b401f801e001c1fa83fd0076220a005c00b000e0e3c00684e1000211144eb400b8002001c007800d004215ec00581ab11aa1f2c0b1802710b2042405488f71082220c1af83f313a6060431486470c92298426b804f03461a4c09e80c5175203c426385bf07ce0bbc1748b8b01c6007c03f8826804f001c1ab8001001e0034010857b09c21f2c0118bff0d1100862bd867f122626ea00ac57d0f96024c031840316f21dd403c400f800e01ba006c037000f00040058163000e00340ef800f03520052007c001000e003c30a8c40801f00040038615001a077c0058163088601d2006c007000225dc30a8021000a24fc01640078002002c0b18007001e00540078001000e0034538400f800e009c0078034804f000400288690c1e1a3c0204007800e29e4000401d8d2613e42178aa4800f001c00080270052216c018801d119a27a40058163006500a600580070002058c0138c23177a007400a88cc804f001c000800b02c6001401488cc800f00040058163004e001c01a89e9006700341e340078002002c0b180271846005400080271846001c434868f13ea164c12d40278002002c0b180270053135451a860f1392110c4a7802900ea07e40ae8a94804f00e40198031004d00e6000800b02c600e43078443156e01d201cc0050002183c55b88690d1e009a014c45b08ae037404185c108fd008e34185db010d00562218b82801f162c000400d8c1e12aa003c01d0d1e00fa000c00b001a22743e488bf115e000442c8031000e220c35a8347001e2344101852307aa06e454e86e90dd601840118621060e165450385b9002a088c46d40158e021c0c2af8764801f00340078015174203e400088590df2001e0078015000e003435f8029007201744204039801a000442c800b001e001c00a802911aa09545c5826b101500a635f84d50af61b8427c84950e59008e07e80e902dd001e006800110b2001c441804b11a9001e006800110b2002c00783f510160fcc42080a911a9000600688d5001a011c01c8029004621bc27082930002234400788af117e1f2444e86c70016011444180491082098c003880b10ce1a0447d4007869a1ad434785230406001c3b983d30dd61ba42a78147044a0c143108425140e1e5446f860100ca016422940458052011c01c8001001e0034363800b02c61afc02f81ab00922104131899d13d601141ce405f80461384405886702720a442734049801a22bc00081cf11a100a602380390002003c006800b02c6232c004868f005221bc1ac828b076626fc5e44047802a1354270800d115e002c413806b0072000400786c702c62354303808d1082017c023880b10ce04e4123899d09fe2bb44e686bb0da2086411c80b50796073415080e704360c8447a40478016058c007800d000200e400a88d10406209c457806b0c0e0234420805f11061ad426a8523117e22740b981431762041c07c80fb15da08e405a829d05420d7407b83030666063454180470091017e35f805d933a046c1ce40478b2e01741ea4039801a003c1fc8841115e000446881cf11a900060068001001e00144658bff0af613e43e580870e5a086423684950dc219f401c88410d4a098417e82ff0462313c2fa82a70c2d00e6006800f000200145ff88cb16ee202c2bd84f90e5a125437086bf110611ec45788d50c0210743e58087043e22fc3e4889d066218f402385eb0cca209c12b84bf004600e2014c68f10de0a2c1d980ef030d0006006800f07f6202c1fc884107de220c3e588d5000215ec26a872d010e13e423d841d043e003400783fb10160fbc44183f9108222bc45f87c9113a180431e8331005219942f58827097e095c5968039831e12bc43740018016003446a81f70d6a22bc45f87c9113a232c28e842102162b340b3817509e2019c33c866b09a60f4c1ea8ad700020ae401c404b801600340078adb10160ff401dc841004b095446d402386ae0ecc04f4015806e0036005800f001a008c0d48aa30776184401284d5146a00ec44186b5009600c402f826d0dd20054326858917e201b202fc86b00d208344c6404b89aa012c422403b812a2afc02f8069002a00ec291808f0ffd00ee26a8449012a1afc018808f00761ffa00ac86310da219442f87a70fee148c25d801480d321ac047880680bf025455f84d508921afc426809110aa2114347803b897613544de85930a1a27fc4e086890a9208ea012c0970019008e006800f0046029c347801d03520092011c00d001600ec056805f1106001446487bd1166231c29184bb181621a4011843f0d1e0d3430084bb0a461ad44de85950ee6001c0dc86e90896051c112864f0849008e30886b5137a03fc0118593028614ea02fcb69000a2324463883b0c022f1c54c403b801a0f045c7800e806b001401640158062080c0848b8b137a0dcc12c85950ce6223446f84870dd10036006800b001e005400288211036208c2918203044e12ec4de8593120e270421f85490116112a00ac1630de200d44088031003a00544104035971e1bc405783b71042204c347801c805b214c0188024802b01a400a400d8016003c006802d110600d4052803b109a3184456403b80be263407c8b8510aa318446740359866029426a80350076) (ReplayFast.packedGroup 6 0x1d82001c0010052003c01d88eb06ee21b411c8002802b005404c800d00ba000400780290076220403e8c31002e209200ac001001a007402e868b0016215c4408015068e021c03e86951466004c2fe8825010202a44be802d10d900460008011121200ea008c023001a0004345809f0d2a004403c84430091008e011802580d60002011c027005e008c0068031013e0092018c00d031200ec0188022805f009c000868b129a00ba018c909000100be4128031007600bc011c023001900c6006803100ba0142018c055001900be6238000804f00e40f08000804b13544c18803006a07a402780828043028c017400987720022008c0070931003e0008029001e0084017400f801a058c084800f04a20094292806b006200442a08802801f003400780290356058c1b5825100be0094035805d10da2e444c48433168604f2007c02911321f1446b82810c6e15545008489001e0212008c36b0022135c03a84fb0d26009c036813c804f0dac01e88f700d22202008c36b002200c40178a390086010447b8069004d00c656d809110da220426a835f011a025a008c06f00e600bc0088adb01221764013c86d110213545224015800200a4000803b1212009c2b986c70062013c03880ad002a2202018c57309ae0dac01f80770a19009e0138031005e00ec56d8ba31101009e0558033002202bc04d802700fd00ce2c280b4806301840588052802b018c00a8125026e019a013caf1000100860028021006621b2010c03100021a540108065164201bc5a18a39004d00ce0188025012500b6019802d006e1d62036c077175101ae3458b210d2901a6014809880cb182c2ff8b210116209202dc139005d0156099804f00f1010e02a806a807b01bc03180a500b601ac02a8137013a00f428080690086023a029c0af00210026004818b030a01ec036402f800e05ea00dc0530166006609981270276009c01740178c260204045801b00c9004600c8010800b00144644011802e0044050c0270f61023e18a830f0141014e029808e816b0f7c047406180c2023a023c047011d02ce60b808e807b00f40474015802a023a00fc01f011d02c6120808e80c7018c04740af8c8e023a04ec09d011d02b61fe808e81570fcc04740a984ba023a053c263011d02961f8808e81470fdc04740a185ea023a04fc01b08860204309808b1256019202dc08f00de016a04dc05d0dc1025e5ae8045012d026642b8007188a216203fca3f011d01a603f8068812f01cc27c4095886604ec27e407989aa01e2049c6970001017e02f8000812300a4000408b8c26022a011c05d003a008a047c001188a20fa03cc443129e01e4483408d8bb230d203cc1e9010500fe3498a5d09f500260048079007d015626c80548117176c138408780ba2412034c069007d00de1a686b501360f543a585310ed21102011c023006d01662528058810b12943b2402d8d6a00b2019c6b50065020e2d385a48013084c004407f8412002203cc20b001101de2ce800880eb15b400440738af20022037c57d001101a6108800880bb15ec004401d8cfe1aec35e801c80b7018c034806a808f0cf419d803e806b110c5b7402b86ae0ecc1c440098012000200dc443008d00260048a3310450026467805b00de2154004803500560df462f8151003500260378855006a058c1df805d071204cc004405d80de215401a835700ba21aa015c06f10aa0efc4ab894300e600aa01ac005118e01bc01a885480b725cc435403580b600d4293407380de21540978072803b08a400e406f800e2344018894d119d000e1dc828b000501b60aa803e80a304cc4c4401580a2005201ac051006900de0288036808b0144022401f80a2007a035c05100d9008e028802280d30144090406780a211ca032c05112bd01560288418807f0144062401380a2009c3d8846908e611d402a8013007e0192013c05108d211cc23a816300ce1ee40038a61004e016a033c051000a1ebc033878d0832030c5e2406780ce0944000406780020dac00287af02c6019c44b403f8b4e08a401f406780a2105420c8077027a13f2013c0510f62105420c851f112e009c3d740558d160002028c0bd017602cc02a8051000a246c4994065800a1eba030c3fd1215017e292825080bb1a3400940598d5e1a3436586cd09120d341ca83d507a614bc18282250c3a19143a28a0504f900f604e803c809700c434a40038102000a024c031126a004a023c4dd02a6143a00ac1a10396005404e888e808b10cc2178a9680831a0c2ee801c807f11e400c8011002e105420c84f8807700044c08039921e000201bc4d50d120d6c043403589aa110c4a7890703d216942a08539010e008c1ad868880670f540ea86ea800f1a44003402d87a60c1c374402980622532013c57b09f100965b6816911d5003e0078253132900862928696803f2ee40f982aa801f22341b980fd001d00560e581c7014202645d6400f810a1c0a006c0051192002e622800080130004345801300121f9a000c00d0002001c005886f09c21a3c5ff849c8017003c003800b1016005400f88410dee091a00fc007002a003c006800b1016235400f885904aa236c1358882803f001c005880b001e304c0064015801e1b1c00684e1000e002c433880b11aa0004010802710b2007c37080251082005412086471106)) (q (ReplayFast.packedGroup 3 0xa002c015014e00140108013009a0e2c00487ea800b00540538005000e235400b801106ae0ecc01580f9026600643f5828303ee006c15480570111006e0f38046802f005c4408015000a000c00388d5113217f400d805910d9006e0538357076600ac00c828303ce007a00bc0150036001200ac00711aa1a2c00388d5140a2092009c05b000900260008687001a00240b1835b06ba028404a806a802324f44364009801e0262001c027004a0004011868b0022005404c8695000200a43058825001203e40014009801a0174007803b00fa021c00980010052182c41282850bfa013c280804517e22d6c32a82390012) (ReplayFast.packedGroup 0 0x5800310ae0034000800f0fd6012c3058b21013e2092001c00517ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2236542 : (runProg 6 (evenMask 217) (s2236542,get4 s2236542 0) p2236542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h107 h108 h114 h115 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2236542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3969,(R u1 Z3 1),(R u1 Z3 1)⟩,Z776,(R Z1550 u96 96),(R u56 Z2659 56)⟩,⟨⟨Z187,(R Z4059 u114 114),Z187,Z187⟩,Z944,(R u37 Z1909 37),(R u121 Z2941 121)⟩,⟨Z446,Z1129,(R (R Z2169 u108 108) u122 122),Z3321⟩,⟨Z593,Z1328,Z2370,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),Z1726,(R u37 Z2716 37)⟩,⟨⟨Z293,Z4099,Z293,Z293⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z470,Z1182,Z2240,Z3382⟩,⟨Z635,Z1373,(R u107 Z2415 107),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,(R (R Z1791 u43 43) u51 51),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z331 71),Z4127,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1038,(R u56 Z2031 56),(R u121 Z3149 121)⟩,⟨Z490,(R (R Z1233 u96 96) u120 120),(R u101 Z2316 101),Z3449⟩,⟨Z694,Z1435,Z2475,Z3925⟩⟩,⟨⟨⟨Z156,Z4037,Z156,Z156⟩,Z895,(R u37 Z1876 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u71 Z370 71),(R (R Z1098 u30 30) u150 150),Z2117,(R Z3209 u122 122)⟩,⟨Z540,(R u121 Z1276 121),Z2345,Z3661⟩,⟨(R u71 Z742 71),Z1495,Z2560,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3974 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,(R (R Z1604 u96 96) u127 127),(R u56 Z2664 56)⟩,⟨⟨Z259,Z4080,Z259,Z259⟩,(R u115 Z950 115),(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z452,(R u7 Z1148 7),(R u107 Z2214 107),Z3325⟩,⟨(R Z597 u108 108),(R Z1338 u122 122),Z2374,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3997,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z833 u145 145),Z1732,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z304 7),Z4105,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1017,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z477,(R u32 Z1193 32),(R Z2248 u43 43),Z3388⟩,⟨(R Z651 u69 69),(R Z1389 u123 123),Z2436,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z876,Z1833,Z2799⟩,⟨⟨(R u7 Z335 7),(R Z4134 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1051,(R Z2060 u120 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u57 Z1244 57),Z2329,Z3503⟩,⟨Z702,(R Z1442 u96 96),(R Z2483 u108 108),Z3933⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,Z907,(R u101 Z1890 101),(R u57 Z2920 57)⟩,⟨(R u1 Z398 1),Z1106,Z2132,(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191)⟩,⟨Z550,Z1282,Z2353,Z3668⟩,⟨(R u71 Z749 71),Z1499,(R (R Z2566 u58 58) u178 178),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z799,(R u37 (R u1 Z1677 1) 37),(R u115 Z2682 115)⟩,⟨⟨(R Z269 u5 5),Z4085,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,(R u101 Z1934 101),Z3052⟩,⟨Z456,(R u71 Z1165 71),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3351⟩,⟨Z605,Z1355,Z2379,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z849 65),Z1751,(R u56 Z2754 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4112,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,Z2011,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z481,(R u56 (R u32 Z1197 32) 56),(R u37 Z2291 37),Z3425⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1393 u123 123),(R (R Z2456 u64 64) u176 176),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z880,(R Z1843 u164 164),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z341 7),Z4150,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1060,(R u57 Z2070 57),Z3186⟩,⟨Z522,(R u57 Z1251 57),Z2335,Z3522⟩,⟨(R u7 Z710 7),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2488,Z3939⟩⟩,⟨⟨⟨Z178,Z4048,Z178,Z178⟩,(R Z915 u114 114),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨(R u65 Z418 65),Z1115,(R (R Z2141 u58 58) u170 170),Z3302⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2359,Z3696⟩,⟨(R u32 Z761 32),Z1534,(R u115 Z2636 115),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z808 u96 96),(R u101 (R u65 Z1703 65) 101),Z2700⟩,⟨⟨Z287,(R Z4091 u114 114),Z287,Z287⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1939 101),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z460,(R u71 Z1172 71),Z2236,Z3372⟩,⟨Z626,(R (R Z1365 u28 28) u155 155),(R u63 Z2398 63),Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,Z864,(R Z1761 u114 114),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1025,Z2026,(R u57 Z3124 57)⟩,⟨Z485,(R u56 (R u32 Z1202 32) 56),(R u101 Z2304 101),Z3443⟩,⟨Z681,Z1428,(R (R Z2461 u64 64) u176 176),Z3919⟩⟩,⟨⟨⟨Z152,Z4031,Z152,Z152⟩,Z884,(R Z1866 u108 108),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z365 71),Z4165,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u121 Z2100 121),Z3200⟩,⟨(R u107 Z529 107),(R u121 Z1268 121),Z2341,Z3632⟩,⟨(R u71 Z733 71),(R (R Z1473 u31 31) u157 157),(R u121 (R u115 Z2525 115) 121),Z3943⟩⟩,⟨⟨⟨Z182,Z4054,Z182,Z182⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57)⟩,⟨Z440,Z1125,(R (R Z2164 u108 108) u122 122),Z3317⟩,⟨Z578,Z1316,Z2366,Z3752⟩,⟨Z771,Z1544,(R (R u115 Z2645 115) u123 123),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3970,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z777 32),Z1590,(R u56 Z2660 56)⟩,⟨⟨Z188,Z4062,Z188,Z188⟩,Z945,(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨Z447,(R u7 Z1135 7),(R u107 Z2207 107),Z3322⟩,⟨(R Z594 u108 108),Z1331,Z2371,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),Z1727,(R u101 Z2729 101)⟩,⟨⟨(R Z295 u69 69),Z4100,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1004,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z472,(R u32 Z1187 32),Z2241,Z3384⟩,⟨Z641,Z1375,(R u107 Z2421 107),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z871,(R u115 (R u107 Z1799 107) 115),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z332 71),Z4128,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),Z2033,(R u121 Z3150 121)⟩,⟨Z493,Z1235,(R u101 Z2317 101),Z3495⟩,⟨Z696,Z1436,Z2477,Z3926⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,Z901,(R u37 Z1885 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z386,(R Z1099 u150 150),Z2121,(R Z3210 u122 122)⟩,⟨Z546,(R u121 Z1277 121),Z2346,Z3663⟩,⟨(R u71 Z745 71),Z1496,(R (R Z2562 u58 58) u178 178),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3977,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,Z1659,(R u56 Z2665 56)⟩,⟨⟨Z261,Z4082,Z261,Z261⟩,(R u115 Z952 115),(R u37 Z1915 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨Z453,(R u71 Z1158 71),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3326⟩,⟨(R Z598 u108 108),(R Z1339 u122 122),Z2375,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3999,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),Z1734,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z305 7),Z4107,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1018,(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57)⟩,⟨Z478,Z1194,Z2276,Z3390⟩,⟨Z652,(R Z1390 u123 123),Z2437,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z877,(R Z1839 u164 164),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u7 Z338 7),Z4137,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1054,(R Z2061 u120 120),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z505,(R u57 Z1245 57),Z2330,Z3505⟩,⟨Z703,(R Z1445 u96 96),(R Z2484 u108 108),Z3934⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,(R Z912 u114 114),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨(R u1 Z402 1),Z1108,Z2135,(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191)⟩,⟨Z555,Z1288,Z2354,Z3670⟩,⟨(R u71 Z751 71),Z1531,(R (R Z2567 u58 58) u178 178),(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z802,(R u37 (R u1 Z1678 1) 37),(R u115 Z2683 115)⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,Z970,(R u101 Z1936 101),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨Z457,(R u71 Z1167 71),(R (R u107 Z2222 107) u123 123),Z3352⟩,⟨Z609,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2382,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z853 65),Z1753,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,Z2022,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z482,(R u32 Z1199 32),(R u37 Z2294 37),Z3427⟩,⟨(R (R Z677 u30 30) u142 142),Z1422,(R (R Z2458 u64 64) u176 176),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4025,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z881,(R Z1844 u164 164),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R Z360 u136 136),Z4151,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1064,(R u57 Z2074 57),Z3187⟩,⟨(R u107 Z523 107),(R u57 Z1253 57),Z2336,Z3524⟩,⟨(R u7 Z716 7),(R (R (R Z1469 u30 30) u31 31) u157 157),(R u57 Z2493 57),Z3940⟩⟩,⟨⟨⟨Z179,Z4051,Z179,Z179⟩,(R Z916 u114 114),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨(R u65 Z422 65),Z1121,(R (R Z2142 u58 58) u170 170),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2361,Z3727⟩,⟨(R u32 Z764 32),Z1535,(R (R u115 Z2641 115) u123 123),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z809 u96 96),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37)⟩,⟨⟨Z288,(R Z4092 u114 114),Z288,Z288⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),Z3096⟩,⟨Z462,(R u71 Z1174 71),Z2237,Z3373⟩,⟨Z628,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2404 u43 43),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,Z865,(R Z1762 u114 114),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z327 71),(R Z4120 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1027,(R u56 Z2028 56),(R u121 Z3136 121)⟩,⟨Z486,Z1209,(R u101 Z2307 101),Z3445⟩,⟨Z682,Z1429,Z2464,Z3920⟩⟩,⟨⟨⟨Z153,Z4032,Z153,Z153⟩,Z885,(R Z1868 u108 108),(R u56 Z2862 56)⟩,⟨(R u71 Z366 71),Z1076,(R u121 (R u107 Z2102 107) 121),(R Z3205 u122 122)⟩,⟨Z531,(R u121 Z1270 121),Z2342,Z3644⟩,⟨(R u71 Z736 71),Z1487,(R u121 (R u115 Z2529 115) 121),Z3944⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,Z928,Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z441,Z1126,(R (R Z2166 u108 108) u122 122),Z3318⟩,⟨Z580,Z1317,Z2367,Z3753⟩,⟨(R u32 Z772 32),Z1545,(R (R u115 Z2646 115) u123 123),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z778 32),Z1591,Z2662⟩,⟨⟨Z190,Z4063,Z190,Z190⟩,(R u115 Z947 115),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨Z450,(R u7 Z1141 7),(R u107 Z2209 107),Z3323⟩,⟨(R Z595 u108 108),(R Z1336 u122 122),Z2372,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3993 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z823 1),Z1728,(R u101 Z2732 101)⟩,⟨⟨(R Z296 u69 69),Z4103,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1011,(R u37 (R u7 Z1973 7) 37),(R (R Z3104 u108 108) u122 122)⟩,⟨Z473,(R u56 Z1189 56),Z2242,Z3385⟩,⟨Z644,Z1384,(R Z2432 u127 127),Z3904⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,Z873,Z1818,Z2771⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4129,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),Z2048,(R Z3155 u127 127)⟩,⟨Z494,(R u57 Z1239 57),(R u101 Z2320 101),Z3500⟩,⟨Z699,Z1440,Z2481,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z158,Z4039,Z158,Z158⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z387,(R (R Z1100 u30 30) u150 150),Z2124,(R u63 Z3225 63)⟩,⟨Z547,(R u121 Z1279 121),Z2347,Z3665⟩,⟨(R u71 Z746 71),Z1497,(R (R Z2563 u58 58) u178 178),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3978,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,(R u37 (R u1 Z1666 1) 37),(R u56 Z2666 56)⟩,⟨⟨Z264,Z4083,Z264,Z264⟩,(R u115 Z958 115),(R u101 Z1932 101),(R u57 Z3003 57)⟩,⟨Z454,(R u71 Z1161 71),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3327⟩,⟨Z599,(R Z1340 u122 122),Z2376,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),Z1735,Z2748⟩,⟨⟨(R u7 Z306 7),(R Z4108 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1019,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57)⟩,⟨Z479,(R u56 Z1195 56),(R u37 Z2278 37),Z3412⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1391 u123 123),Z2439,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z878,(R Z1840 u164 164),Z2806⟩,⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1056,(R Z2062 u120 120),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z515 u43 43),(R u57 Z1248 57),Z2332,Z3519⟩,⟨Z704,(R Z1446 u96 96),(R Z2486 u108 108),Z3935⟩⟩,⟨⟨⟨Z163,(R Z4044 u114 114),Z163,Z163⟩,(R Z913 u114 114),(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨(R Z410 u137 137),Z1109,(R (R Z2138 u58 58) u170 170),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨(R (R Z567 u28 28) u140 140),Z1296,Z2356,Z3689⟩,⟨Z758,Z1532,(R u115 Z2623 115),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z805 u96 96),(R u101 (R u65 Z1692 65) 101),Z2693⟩,⟨⟨(R Z272 u5 5),Z4089,(R Z272 u5 5),(R Z272 u5 5)⟩,Z973,(R u101 Z1937 101),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z458,(R u71 Z1169 71),Z2234,Z3353⟩,⟨(R Z621 u5 5),(R (R (R Z1363 u28 28) u31 31) u155 155),(R u63 Z2385 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4005,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z856 65),Z1756,Z2760⟩,⟨⟨(R u71 Z320 71),Z4115,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u56 Z2023 56),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z483,(R u56 (R u32 Z1200 32) 56),(R u37 Z2296 37),Z3428⟩,⟨(R (R Z678 u30 30) u142 142),Z1423,(R (R Z2459 u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z882,Z1848,(R u115 Z2845 115)⟩,⟨⟨(R u71 Z362 71),(R Z4155 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,(R u121 (R u107 Z2093 107) 121),Z3193⟩,⟨Z525,(R u57 Z1254 57),Z2339,Z3525⟩,⟨(R u7 Z720 7),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u57 Z2497 57),Z3941⟩⟩,⟨⟨⟨Z180,Z4052,Z180,Z180⟩,Z917,(R u101 Z1899 101),(R u57 Z2926 57)⟩,⟨(R u65 Z424 65),Z1123,(R (R Z2143 u58 58) u170 170),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2362,Z3742⟩,⟨(R u32 Z768 32),Z1536,(R (R u115 Z2642 115) u123 123),Z3962⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R Z810 u96 96),Z1712,(R u37 Z2710 37)⟩,⟨⟨Z290,Z4097,Z290,Z290⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1941 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z467,(R u71 Z1175 71),Z2238,Z3375⟩,⟨Z631,Z1369,(R u107 Z2409 107),Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,Z866,(R Z1763 u114 114),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z328 71),(R Z4121 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,Z2029,(R u121 Z3137 121)⟩,⟨Z487,Z1220,(R u101 Z2311 101),Z3446⟩,⟨Z685,Z1430,Z2469,Z3921⟩⟩,⟨⟨⟨Z154,Z4034,Z154,Z154⟩,Z891,(R Z1869 u108 108),(R u56 Z2865 56)⟩,⟨(R u71 Z367 71),Z1082,(R u121 (R u107 Z2106 107) 121),(R Z3206 u122 122)⟩,⟨(R u107 Z535 107),(R u121 Z1271 121),Z2343,Z3645⟩,⟨(R u71 Z739 71),Z1489,(R u121 Z2532 121),Z3946⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R Z940 u51 51),(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨Z443,Z1127,(R (R Z2167 u108 108) u122 122),Z3319⟩,⟨Z583,Z1319,Z2368,Z3754⟩,⟨(R u32 Z774 32),Z1546,Z2647,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3973,(R u1 Z7 1),(R u1 Z7 1)⟩,Z785,(R (R Z1603 u96 96) u127 127),Z2663⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,Z948,(R u37 Z1912 37),(R u121 Z2944 121)⟩,⟨Z451,(R u7 Z1145 7),(R u107 Z2211 107),Z3324⟩,⟨(R Z596 u108 108),(R Z1337 u122 122),Z2373,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3996,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z830 1),Z1729,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z303 7),Z4104,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1014,(R u37 (R u7 Z1974 7) 37),Z3105⟩,⟨Z476,(R u56 (R u32 Z1191 32) 56),Z2243,Z3386⟩,⟨(R Z647 u69 69),Z1388,Z2435,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z875,Z1831,Z2788⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,Z1050,Z2055,Z3158⟩,⟨Z496,(R u57 Z1242 57),Z2325,Z3501⟩,⟨Z701,(R Z1441 u96 96),(R Z2482 u108 108),(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,Z904,(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨(R u1 Z389 1),(R (R Z1102 u30 30) u150 150),Z2126,(R (R (R u63 Z3232 63) u64 64) u191 191)⟩,⟨Z548,(R u121 Z1280 121),Z2348,Z3666⟩,⟨(R u71 Z748 71),Z1498,(R (R Z2565 u58 58) u178 178),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,(R u37 (R u1 Z1672 1) 37),(R u115 Z2681 115)⟩,⟨⟨Z267,Z4084,Z267,Z267⟩,(R u115 Z961 115),(R u101 Z1933 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z455,(R u71 Z1163 71),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3328⟩,⟨Z602,Z1341,Z2377,Z3866⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4001,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z847 65),Z1749,Z2753⟩,⟨⟨(R u7 Z314 7),Z4111,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57)⟩,⟨Z480,(R u32 Z1196 32),(R u37 Z2285 37),Z3424⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1392 u123 123),Z2440,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z879,(R Z1842 u164 164),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u7 Z340 7),(R Z4147 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1058,Z2064,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z519 u43 43),(R u57 Z1250 57),Z2333,Z3521⟩,⟨Z705,Z1447,(R Z2487 u108 108),Z3936⟩⟩,⟨⟨⟨Z164,Z4047,Z164,Z164⟩,(R Z914 u114 114),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨(R u65 Z415 65),Z1112,(R (R Z2140 u58 58) u170 170),(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1309 u28 28) u30 30) u154 154),Z2358,Z3690⟩,⟨Z759,Z1533,(R u115 Z2630 115),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z807 u96 96),(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z284,Z4090,Z284,Z284⟩,Z974,(R u101 Z1938 101),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z459,(R u71 Z1171 71),Z2235,Z3359⟩,⟨(R Z625 u5 5),(R (R (R Z1364 u28 28) u31 31) u155 155),(R u63 Z2392 63),Z3897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z859,(R Z1759 u114 114),Z2762⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1024,(R u56 Z2025 56),(R u57 Z3123 57)⟩,⟨Z484,(R u56 Z1201 56),(R Z2299 u173 173),Z3430⟩,⟨Z679,Z1424,(R (R Z2460 u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨Z141,(R Z4028 u114 114),Z141,Z141⟩,Z883,(R Z1865 u108 108),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z4156 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u121 Z2096 121),Z3198⟩,⟨(R u107 Z526 107),(R u121 Z1265 121),Z2340,Z3613⟩,⟨(R u7 Z723 7),(R (R (R Z1471 u30 30) u31 31) u157 157),(R Z2511 u51 51),Z3942⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,Z919,(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨Z436,Z1124,Z2150,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z577,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2365,Z3746⟩,⟨(R u32 Z770 32),Z1543,(R (R u115 Z2644 115) u123 123),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3989,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1724,(R u37 Z2712 37)⟩,⟨⟨Z291,Z4098,Z291,Z291⟩,(R (R Z995 u28 28) u148 148),Z1957,(R (R Z3100 u122 122) u123 123)⟩,⟨Z469,Z1177,Z2239,Z3380⟩,⟨Z632,Z1372,Z2412,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4011 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,Z868,Z1765,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z330 71),Z4126,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u56 Z2030 56),(R u121 Z3138 121)⟩,⟨Z488,(R (R Z1232 u96 96) u120 120),(R u101 Z2313 101),Z3447⟩,⟨Z690,Z1434,Z2471,Z3922⟩⟩,⟨⟨⟨Z155,Z4036,Z155,Z155⟩,Z892,(R Z1870 u108 108),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 Z368 71),(R (R Z1097 u30 30) u150 150),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨(R u107 Z538 107),(R u121 Z1274 121),Z2344,Z3651⟩,⟨(R u71 Z740 71),Z1494,Z2557,Z3947⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,(R Z943 u51 51),(R u37 Z1907 37),(R u121 Z2940 121)⟩,⟨Z444,Z1128,(R Z2168 u122 122),Z3320⟩,⟨Z584,Z1326,Z2369,Z3755⟩,⟨(R u32 Z775 32),(R Z1547 u96 96),(R u56 Z2658 56),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2236542 ok2236542)
