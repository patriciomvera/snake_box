import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2229633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201366552) (lf 57349) (lf 57349)) (lf 1351139265060642828) (lf 1540278906820018198) (lf 139104127525053)) (node (node (lf 82209907429036952849055752) (lf 138550948364346) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104466222637226) (lf 69825498701915) (lf 3277079)) (node (node (lf 88520954912905) (lf 131955623329876) (lf 88520954912905) (lf 88520954912905)) (lf 1614019) (lf 131407143297191) (lf 3195219)) (node (lf 1318945) (lf 7315497029) (lf 140203907735783) (lf 3506553))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 16040452263) (lf 1794139) (lf 17114587327)) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (lf 69823350956091) (lf 9371954918371161129118) (lf 3522851)) (node (node (lf 102815008776339) (lf 16912449636) (lf 102815008776339) (lf 102815008776339)) (lf 56630687899719) (lf 15638257865) (lf 3277149)) (node (lf 88521223381137) (lf 1712335) (lf 13577312605488242360368) (lf 3506559))) (node (node (node (lf 13490135177) (lf 15033172012) (lf 13490135177) (lf 13490135177)) (lf 16174686353) (lf 53332555816989) (lf 1157564758318907584)) (node (node (lf 14295408787) (lf 17046683715) (lf 14295408787) (lf 14295408787)) (lf 140200686117047) (lf 123709890961569) (lf 3178809)) (node (lf 10478164982626875818004) (lf 12101532530700077006856) (lf 68726792478821) (lf 3539301)) (node (lf 1368103) (lf 132506252353737) (lf 1007715) (lf 13422362631))) (node (node (node (lf 1302673) (lf 12214632502) (lf 1302673) (lf 1302673)) (lf 12819292311) (lf 139103322218715) (lf 3547567)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 106115691421857) (lf 59930162520133) (lf 3293511)) (node (lf 2080595991) (lf 1695949) (lf 131957302051020) (lf 3375473)) (node (lf 127555161342088) (lf 1531274456545771588) (lf 8389615723) (lf 16912449543)))) (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 7449485359) (lf 123709622509781) (lf 139104060407996)) (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 12953559227) (lf 69825498701855) (lf 3195163)) (node (node (lf 972861642219094152) (lf 14362116182) (lf 972861642219094152) (lf 972861642219094152)) (lf 55530505183301) (lf 62129454243941) (lf 3391829)) (node (lf 35736342732817) (lf 14832771277) (lf 8855513644349823500462) (lf 3375485))) (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 35737416622125) (lf 6241869851) (lf 141304359002337)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 12986944728738600452128) (lf 3309863)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 127008023060679) (lf 7315742763) (lf 3342687)) (node (lf 123708011454621) (lf 1712209) (lf 132507192107185) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 16912449580) (lf 24740957888517) (lf 24740957888517)) (lf 3959840803) (lf 53332555767885) (lf 3227907)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (lf 140200551866551) (lf 9445746397716005191888) (lf 3522875)) (node (lf 121506572230805) (lf 8560262142083443769540) (lf 62129722662989) (lf 3457383)) (node (lf 10847144907794593103878) (lf 8265082710607389065360) (lf 811059) (lf 14227767303))) (node (node (node (lf 1433735) (lf 139650191573046) (lf 1433735) (lf 1433735)) (lf 450585) (lf 139103322218709) (lf 3211535)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 141300197728417) (lf 13134568226422340206660) (lf 3457353)) (node (lf 6375858207) (lf 1794255) (lf 62129856929895) (lf 3482023)) (node (lf 58826892337187) (lf 1531274456545656852) (lf 8523833435) (lf 10200907800)))) (node (node (node (node (lf 13020315782) (lf 105563585773596) (lf 13020315782) (lf 13020315782)) (lf 7449600047) (lf 119311441666201) (lf 69827243663423)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091067) (lf 105785658223678075989245982) (lf 3473693)) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (lf 46734412128261) (lf 62129454243913) (lf 3539285)) (node (lf 53330676293649) (lf 15906611405) (lf 62129856946257) (lf 3473789))) (node (node (node (lf 1122313) (lf 12885426220) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 104576584825608357357961242) (lf 141304358772929)) (node (node (lf 46731190542357) (lf 819267) (lf 46731190542357) (lf 46731190542357)) (lf 69823216672815) (lf 1585320401323032608) (lf 3440941)) (node (lf 18143888236565) (lf 1646665) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 123708011454609) (lf 62128917192777) (lf 141303419347121) (lf 12214255623))) (node (node (node (lf 13691486349) (lf 12214362166) (lf 13691486349) (lf 13691486349)) (lf 1499191) (lf 53332555702301) (lf 3326211)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3522881)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 68726792429645) (lf 3391851)) (node (lf 1035927981531652230) (lf 6107603027) (lf 2089175) (lf 15033171975))) (node (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638576050203) (lf 139103053717709) (lf 3326223)) (node (node (lf 7896026205551489900678) (lf 16912449615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9445602264933595480224) (lf 1892455) (lf 3244363)) (node (lf 14966595743) (lf 1925339) (lf 69826572574767) (lf 3424627)) (node (lf 12483674283) (lf 120960776315028) (lf 2072701) (lf 10201096216)))) (node (node (node (node (lf 4630618117) (lf 10469629980) (lf 4630618117) (lf 4630618117)) (lf 11745452199) (lf 123709622395033) (lf 1720444884831944766)) (node (node (lf 5570207763) (lf 131954281152576) (lf 5570207763) (lf 5570207763)) (lf 139101174472861) (lf 140202833862871) (lf 3211553)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 112163609419970) (lf 7047258185) (lf 3473751)) (node (lf 106113677910173) (lf 663631) (lf 62129454063665) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 647212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686383) (lf 122060556427418) (lf 141303419248833)) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (lf 106115691405471) (lf 123710025179297) (lf 3326257)) (node (lf 18143888187405) (lf 57729796874309) (lf 130857723322538) (lf 3391845)) (node (lf 2886000675) (lf 123709085556937) (lf 8892402629997261095088) (lf 12886007872))) (node (node (node (lf 647199) (lf 13893025846) (lf 647199) (lf 647199)) (lf 4228309015) (lf 68725718556701) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362592305) (lf 7181492323) (lf 3162439)) (node (lf 1302559) (lf 745551) (lf 110016382146554406048989228) (lf 3244399)) (node (lf 11879637129) (lf 102157552558725185994768402) (lf 1761463) (lf 15435874311))) (node (node (node (lf 5435957257) (lf 123157785346106) (lf 5435957257) (lf 5435957257)) (lf 11585104749883086422042) (lf 9298167940976811278492) (lf 3227925)) (node (node (lf 10330320810210796666888) (lf 117661971955796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 565315) (lf 13208364209916567371846) (lf 3440973)) (node (lf 12819095703) (lf 6241787981) (lf 110621361578709332567638062) (lf 3408249)) (node (lf 59926672416781) (lf 1761367) (lf 1711436586065690716) (lf 13892780056))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 1433647) (lf 1540282755446259734) (lf 140754468831452)) (node (node (lf 9731940489) (lf 139650460008506) (lf 9731940489) (lf 9731940489)) (lf 104466222637210) (lf 53332690034719) (lf 3293463)) (node (node (lf 119307817394313) (lf 138552693194836) (lf 119307817394313) (lf 119307817394313)) (lf 1630403) (lf 15503777959) (lf 3227987)) (node (lf 53328528793629) (lf 7315628109) (lf 132507192058031) (lf 3539321))) (node (node (node (lf 188423) (lf 10469802012) (lf 188423) (lf 188423)) (lf 16040583343) (lf 6376104027) (lf 140203773386943)) (node (node (lf 10403094675) (lf 1597519) (lf 10403094675) (lf 10403094675)) (lf 35738356211743) (lf 9371950412022486253726) (lf 3211559)) (node (node (lf 120409073868947) (lf 17046683748) (lf 120409073868947) (lf 120409073868947)) (lf 98530627489893313900199942) (lf 16175145161) (lf 3211615)) (node (lf 106113677893785) (lf 1695943) (lf 13577312604388730732592) (lf 3539327))) (node (node (node (lf 900803498022609030) (lf 819244) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607889) (lf 68725718605909) (lf 3187075)) (node (node (lf 10537345173) (lf 17047249022) (lf 10537345173) (lf 10537345173)) (lf 140200686117039) (lf 123709890896033) (lf 3309881)) (node (lf 10478164982626875817996) (lf 110514274869385) (lf 59930565189677) (lf 3359079)) (node (lf 56628540137507) (lf 123709085524113) (lf 1007699) (lf 13422878792))) (node (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 12282290327) (lf 139103053766869) (lf 3383707)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 141300197744829) (lf 59930430971973) (lf 3342663)) (node (lf 6375596059) (lf 1679555) (lf 138554371817676) (lf 3408241)) (node (lf 1400875) (lf 1531274456545771540) (lf 8389615707) (lf 16912539772)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469343260) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 119311441764505) (lf 1153060608667254972)) (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 106115557187741) (lf 69825364451415) (lf 3277083)) (node (node (lf 972865490711134344) (lf 126458199326806) (lf 972865490711134344) (lf 972865490711134344)) (lf 55531042054213) (lf 7047274597) (lf 3424597)) (node (lf 53328528777233) (lf 14832738501) (lf 9372022478413690945710) (lf 3391869))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 62125695688749) (lf 8255168603) (lf 141304359002305)) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (lf 69823216705591) (lf 1585320401457348640) (lf 3326247)) (node (node (lf 981886983818403986) (lf 138554572243056) (lf 981886983818403986) (lf 981886983818403986)) (lf 7896134315035445444742) (lf 7449960547) (lf 3375457)) (node (lf 106113677861009) (lf 53331750395977) (lf 132507191877809) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 17046683692) (lf 42334217805837) (lf 42334217805837)) (lf 3959840787) (lf 68725987057749) (lf 3252619)) (node (node (lf 954848893111279762) (lf 117661166649416) (lf 954848893111279762) (lf 954848893111279762)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3350935)) (node (lf 121508719763613) (lf 7969930299079227113608) (lf 62129722662957) (lf 3506535)) (node (lf 12282355879) (lf 8855378520966094717072) (lf 679987) (lf 14228185172))) (node (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 532505) (lf 123709890928797) (lf 3244303)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 869299194305052832) (lf 1603338648727339076) (lf 3490121)) (node (lf 10805829787) (lf 1925327) (lf 69826572574827) (lf 3506545)) (node (lf 58827831877675) (lf 121510599237829) (lf 8523833403) (lf 100065759117336)))) (node (node (node (node (lf 872488965) (lf 10469531676) (lf 872488965) (lf 872488965)) (lf 11879702699) (lf 123709622493385) (lf 69826438225983)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 139100906021021) (lf 123710025195735) (lf 3490077)) (node (node (lf 32437539397651) (lf 15033204832) (lf 32437539397651) (lf 32437539397651)) (lf 55531042021381) (lf 7047274569) (lf 3359063)) (node (lf 87045020344130017658339344) (lf 14832738445) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 13745036271621) (lf 548908) (lf 13745036271621) (lf 13745036271621)) (lf 11215908654132681342992) (lf 14967087323) (lf 141304224686305)) (node (node (lf 46731190509573) (lf 1597540) (lf 46731190509573) (lf 46731190509573)) (lf 69823216672799) (lf 123710025212121) (lf 3457325)) (node (lf 51129505521691) (lf 44535120453701) (lf 16040960235) (lf 3514795)) (node (lf 7084274890716363292816) (lf 53331750363153) (lf 132507057660081) (lf 12214919222))) (node (node (node (lf 253969) (lf 13087719478) (lf 253969) (lf 253969)) (lf 4228309043) (lf 68725987057693) (lf 3350935)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 9371810785588751483038) (lf 6913040483) (lf 3547567)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 68726792429613) (lf 3457387)) (node (lf 1450151) (lf 5704933395) (lf 2089143) (lf 15033491552))) (node (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 11585104751532957909034) (lf 139103053717661) (lf 3490065)) (node (node (lf 7896026205551422750854) (lf 16913129596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1153027620231053472) (lf 57731273482311) (lf 3260747)) (node (lf 10671579287) (lf 1053962173398220994) (lf 69826438324327) (lf 3506547)) (node (lf 15704899755) (lf 118761551593620) (lf 1711436586065690716) (lf 13087473688)))) (node (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 12819226795) (lf 1008925627905638600) (lf 1720444884026638398)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 16980091037) (lf 123710025162911) (lf 3277089)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 116561655931074) (lf 7584161865) (lf 3490135)) (node (lf 106113677910169) (lf 647239) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 10268844169) (lf 1695788) (lf 10268844169) (lf 10268844169)) (lf 132504104607919) (lf 1810525) (lf 1157564759124345056)) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (lf 140200686117051) (lf 123710025113761) (lf 3359031)) (node (lf 51129237020685) (lf 12101532530700077023300) (lf 1941613) (lf 3424613)) (node (lf 3422871587) (lf 132505178579145) (lf 9445818464107209818288) (lf 1597447))) (node (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (lf 3691307031) (lf 105180088500219139439820828) (lf 3490053)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362592289) (lf 6913024035) (lf 3211591)) (node (lf 2214846487) (lf 876623) (lf 139104396091627) (lf 3285391)) (node (lf 1450121) (lf 1744981) (lf 139653413519542) (lf 15436144742))) (node (node (node (lf 3288604689) (lf 12483067962) (lf 3288604689) (lf 3288604689)) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 3326229)) (node (node (lf 84122774184073) (lf 123159530176596) (lf 84122774184073) (lf 84122774184073)) (lf 581699) (lf 13208364209916567371814) (lf 3457357)) (node (lf 14966579351) (lf 7315529805) (lf 132507192090855) (lf 3424633)) (node (lf 1351106279510458380) (lf 52232641372183) (lf 208915598770268) (lf 116558433779736))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 3288719403) (lf 122610110881991) (lf 140754468831420)) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (lf 855787295844155546) (lf 69825498701911) (lf 3473689)) (node (node (lf 720660063086346376) (lf 139652204838996) (lf 720660063086346376) (lf 720660063086346376)) (lf 1613893) (lf 1071984270166769830) (lf 3277139)) (node (lf 53330676293663) (lf 100344827939109294114897932) (lf 140203907735727) (lf 3187075))) (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 6241869907) (lf 1153061708313116862)) (node (node (lf 10403111059) (lf 1695939) (lf 10403111059) (lf 10403111059)) (lf 69823350956087) (lf 1843297) (lf 3227943)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 98531217785703672605851654) (lf 1925227) (lf 3293535)) (node (lf 123705863938201) (lf 1827023) (lf 132507192107241) (lf 10200743943))) (node (node (node (lf 1155085) (lf 15435874348) (lf 1155085) (lf 1155085)) (lf 1080969475564880016) (lf 51133398294557) (lf 3195139)) (node (node (lf 117108525703317) (lf 13422420040) (lf 117108525703317) (lf 117108525703317)) (lf 140200686117023) (lf 141302345474209) (lf 3359035)) (node (lf 10478164982626875768844) (lf 114912455614601) (lf 68726792478765) (lf 3408231)) (node (lf 56628540203047) (lf 132505178546321) (lf 1007667) (lf 1105999))) (node (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 104465886920854) (lf 139103053766813) (lf 3178761)) (node (node (lf 100615985504407) (lf 819279) (lf 100615985504407) (lf 100615985504407)) (lf 106115557105825) (lf 13134568226422340206660) (lf 3375433)) (node (lf 4228112407) (lf 1794253) (lf 138554573168844) (lf 3441009)) (node (lf 32438747504683) (lf 1531270608053633044) (lf 8389615675) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 123709622509769) (lf 2089087)) (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 139101174472891) (lf 69825364418591) (lf 3391773)) (node (node (lf 972865490711117960) (lf 131955757547606) (lf 972865490711117960) (lf 972865490711117960)) (lf 55530236715013) (lf 57731273498697) (lf 3473749)) (node (lf 53330676293661) (lf 15906480325) (lf 1974385) (lf 3416479))) (node (node (node (lf 1368199) (lf 12214255660) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 6376087579) (lf 141304358904033)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3195179)) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (lf 8486430125394151096454) (lf 7449960491) (lf 3408225)) (node (lf 123705863905425) (lf 62128917192781) (lf 141303419347177) (lf 360455))) (node (node (node (lf 10470162573) (lf 102266795671606) (lf 10470162573) (lf 10470162573)) (lf 1548437) (lf 53332555767837) (lf 3285391)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 9445746397716005126304) (lf 3375425)) (node (lf 103914386137229) (lf 8560226109437932765320) (lf 68727060930605) (lf 3539303)) (node (lf 15503581351) (lf 8855446076609906966672) (lf 1666398938913718322) (lf 14362001415))) (node (node (node (lf 1695903) (lf 12482797626) (lf 1695903) (lf 1695903)) (lf 171528109342744) (lf 139103322218701) (lf 3260687)) (node (node (lf 7895918115861830975622) (lf 16107044943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1153027620231151792) (lf 1603340847750594628) (lf 3162443)) (node (lf 10805829783) (lf 1794243) (lf 69826572574823) (lf 3359091)) (node (lf 10994736881380318601250) (lf 121510330671253) (lf 8255266875) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 123709622493337) (lf 1720444884832075870)) (node (node (lf 1543675923) (lf 12885721152) (lf 1543675923) (lf 1543675923)) (lf 12953559197) (lf 140202833862875) (lf 3522845)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 97926681079912863791333380) (lf 7584161893) (lf 3408215)) (node (lf 87046201075363972919787536) (lf 15906480269) (lf 62129856716849) (lf 3539325))) (node (node (node (lf 40133315338245) (lf 1597484) (lf 40133315338245) (lf 40133315338245)) (lf 11216124835161333678096) (lf 14832853147) (lf 141304224686273)) (node (node (lf 10182728842672787832836) (lf 15435874371) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115691405495) (lf 123710025212113) (lf 3522861)) (node (lf 15944730714125) (lf 40136939708425) (lf 15906726059) (lf 3228003)) (node (lf 8264866511433774596240) (lf 62128917192721) (lf 9445818464107210014928) (lf 12483354682))) (node (node (node (lf 385041) (lf 109963377180726) (lf 385041) (lf 385041)) (lf 3691405335) (lf 68725718556749) (lf 3416479)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (lf 9371806279240076607646) (lf 7181475939) (lf 3178821)) (node (lf 8117414155484147122316) (lf 647245) (lf 59930162339885) (lf 3309933)) (node (lf 1368201) (lf 6107619411) (lf 1892567) (lf 819207))) (node (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (lf 11585104751532957909018) (lf 139103053652125) (lf 3522835)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 1153027620096835744) (lf 61029942616135) (lf 3293515)) (node (lf 12819095707) (lf 1679437) (lf 69826438291503) (lf 3252619)) (node (lf 15704998059) (lf 120960574849172) (lf 208915598884972) (lf 109961363914776)))) (node (node (node (node (lf 9592613174099549683717) (lf 116558702215196) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 16040452267) (lf 1008925627905638552) (lf 17114718431)) (node (node (lf 5570256915) (lf 139650862661696) (lf 5570256915) (lf 5570256915)) (lf 1135012671898730652) (lf 140202833862815) (lf 3359011)) (node (node (lf 102815008792731) (lf 15435874404) (lf 102815008792731) (lf 102815008792731)) (lf 116561924366530) (lf 132506789404873) (lf 3539287)) (node (lf 123705863954585) (lf 778319) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 14227767340) (lf 110511187435657) (lf 110511187435657)) (lf 12953460881) (lf 53332555817045) (lf 1157564759124345024)) (node (node (lf 10537312403) (lf 16912449603) (lf 10537312403) (lf 10537312403)) (lf 106115691372719) (lf 123709890961617) (lf 3408183)) (node (lf 10477894764999764770828) (lf 12101532526851584983048) (lf 62129722712165) (lf 3457381)) (node (lf 3422904355) (lf 132506252353741) (lf 9445818464106941382832) (lf 1105987))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1441187619047604256) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 4228128799) (lf 876635) (lf 139104396091597) (lf 3309935)) (node (lf 1908913) (lf 51132995625029) (lf 3080296) (lf 16107044871))) (node (node (node (lf 5436088337) (lf 126456320278586) (lf 5436088337) (lf 5436088337)) (lf 105016045559979) (lf 1826911) (lf 3211543)) (node (node (lf 119307280507029) (lf 14227898452) (lf 119307280507029) (lf 119307280507029)) (lf 680003) (lf 13208337187768711561254) (lf 3178833)) (node (lf 14966841503) (lf 5436448781) (lf 140203907735787) (lf 3449251)) (node (lf 1351139265060642858) (lf 1540282755446358086) (lf 141304224653501) (lf 117657945423896))))) (node (node (node (node (node (lf 548869) (lf 138548666662936) (lf 548869) (lf 548869)) (lf 4228259887) (lf 999917878962077846) (lf 140754468700348)) (node (node (lf 10805715081) (lf 13087801408) (lf 10805715081) (lf 10805715081)) (lf 103366643761306) (lf 53332690001951) (lf 3490073)) (node (node (lf 972865490711134356) (lf 123159664394326) (lf 972865490711134356) (lf 972865490711134356)) (lf 46734412161093) (lf 1908841) (lf 3375445)) (node (lf 53328528777241) (lf 14027432133) (lf 140203773485231) (lf 3219847))) (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (lf 1450033) (lf 8255152219) (lf 141304359002353)) (node (node (lf 84672462880915) (lf 14227767363) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956079) (lf 1585320401457348688) (lf 3260711)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 98531217821735768159698950) (lf 7449976939) (lf 3318163)) (node (lf 106113677893777) (lf 1958095) (lf 132507192107217) (lf 10201653272))) (node (node (node (lf 24740957921293) (lf 16107044908) (lf 24740957921293) (lf 24740957921293)) (lf 3959873587) (lf 68725718605853) (lf 3219847)) (node (node (lf 14295441557) (lf 13893173320) (lf 14295441557) (lf 14295441557)) (lf 105015911309487) (lf 123709622460577) (lf 3440955)) (node (lf 103914654638235) (lf 128107668906181) (lf 68727060930661) (lf 3424615)) (node (lf 10846928735012479320070) (lf 132506252353681) (lf 811091) (lf 1695879))) (node (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 532535) (lf 123709890928845) (lf 3162383)) (node (node (lf 118208171548823) (lf 1695844) (lf 118208171548823) (lf 118208171548823)) (lf 141300197728433) (lf 1603340847951945826) (lf 3408201)) (node (lf 6375596055) (lf 1925325) (lf 1957999) (lf 3457393)) (node (lf 32438613270563) (lf 12544200348022960848916) (lf 8523833451) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 123709622509721) (lf 69827243663455)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 12685107357) (lf 105784551419033653416149022) (lf 3440925)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 7584161895) (lf 3490133)) (node (lf 53328528744465) (lf 13758931085) (lf 62129856946281) (lf 3441021))) (node (node (node (lf 1630343) (lf 12482723884) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 6107586587) (lf 141304358904001)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 69823216705567) (lf 1585320401457250336) (lf 3375405)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 8486466157489704943750) (lf 7181459499) (lf 3440993)) (node (lf 123708011454617) (lf 53331750395921) (lf 132507057856721) (lf 1105964))) (node (node (node (lf 13691388045) (lf 105565330604086) (lf 13691388045) (lf 13691388045)) (lf 1540244) (lf 68725987057741) (lf 3318163)) (node (node (lf 47830433718291) (lf 13422592072) (lf 47830433718291) (lf 47830433718291)) (lf 140200551833759) (lf 9445746397715736690848) (lf 3408193)) (node (lf 121506572181645) (lf 8560262138234951729288) (lf 62129722466349) (lf 3359083)) (node (lf 15503646887) (lf 5839167571) (lf 2089191) (lf 14362402902))) (node (node (node (lf 1695919) (lf 13087752250) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 139103322218653) (lf 3293455)) (node (node (lf 7896026202252887867526) (lf 16107823216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1153027620231151776) (lf 1603340847951945796) (lf 3195211)) (node (lf 12819112095) (lf 1925315) (lf 62129856897071) (lf 3391859)) (node (lf 129205167055019) (lf 120960776315076) (lf 8255135803) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 119311307448473) (lf 1720444884832075838)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (lf 16980123837) (lf 123710025195679) (lf 3178785)) (node (node (lf 10404224882845128286226) (lf 131956428636256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111747322053) (lf 62129454227529) (lf 3424599)) (node (lf 88521357631641) (lf 8707854109071898083468) (lf 62129722695761) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 13422362668) (lf 40133852209157) (lf 40133852209157)) (lf 12953460911) (lf 14967070875) (lf 141304224555201)) (node (node (lf 10182981044251920580612) (lf 15436636262) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106115691405487) (lf 123710025212065) (lf 3309873)) (node (lf 51129237069845) (lf 57729796874311) (lf 16040943787) (lf 3375461)) (node (lf 8265006124671624773776) (lf 101553901283135817486237712) (lf 9445818464107210014896) (lf 12885426183))) (node (node (node (lf 647185) (lf 12214460470) (lf 647185) (lf 647185)) (lf 4228309031) (lf 51132995575837) (lf 3449251)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 1581121) (lf 6778806307) (lf 3195205)) (node (lf 8117414157133615890572) (lf 745549) (lf 68726792233005) (lf 3211631)) (node (lf 1908903) (lf 5839151123) (lf 1892535) (lf 1106020))) (node (node (node (lf 3288473609) (lf 117660227125306) (lf 3288473609) (lf 3288473609)) (lf 11585104751532957843482) (lf 8265136760400524181660) (lf 3195157)) (node (node (lf 1677910025) (lf 17047347326) (lf 1677910025) (lf 1677910025)) (lf 1597507) (lf 61029942616103) (lf 3342667)) (node (lf 14966579355) (lf 5436448837) (lf 110620845065368920025317422) (lf 3375481)) (node (lf 59926672416811) (lf 990910679573102740) (lf 208915598884956) (lf 10201194520)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 977398781112287384) (lf 17114718399)) (node (node (lf 82814444134824463330082835) (lf 13422362691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1564735) (lf 8265145767599913156766) (lf 3391779)) (node (node (lf 102814874558611) (lf 16107044964) (lf 102814874558611) (lf 102814874558611)) (lf 1630279) (lf 16175145191) (lf 3359067)) (node (lf 123708011454623) (lf 909391) (lf 111225344864161882050265136) (lf 3473791))) (node (node (node (lf 13490069641) (lf 14362001452) (lf 13490069641) (lf 13490069641)) (lf 16174817457) (lf 68725987057755) (lf 1157564759124213952)) (node (node (lf 117108525670547) (lf 16913031292) (lf 117108525670547) (lf 117108525670547)) (lf 106115691372703) (lf 141302345474265) (lf 3522871)) (node (lf 85837127537679366701088780) (lf 12101532530700077023240) (lf 62129722712109) (lf 3506533)) (node (lf 10699552943005631823907) (lf 132505178579089) (lf 9445818463007429755056) (lf 1597575))) (node (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 12819292327) (lf 123709890978005) (lf 3522821)) (node (node (lf 87421443301523) (lf 14362992726) (lf 87421443301523) (lf 87421443301523)) (lf 106115691421873) (lf 57731139264581) (lf 3260743)) (node (lf 6375612447) (lf 12175328519692063703106) (lf 138554573168874) (lf 3342703)) (node (lf 1908873) (lf 46734814781461) (lf 8523849851) (lf 16107233392))) (node (node (node (lf 5436219409) (lf 131953878499386) (lf 5436219409) (lf 5436219409)) (lf 105016045559963) (lf 53332690034775) (lf 3227927)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (lf 811075) (lf 13208364209366475784230) (lf 3260753)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 132507192090799) (lf 3473785)) (node (lf 1351139264859291660) (lf 1540282755446358038) (lf 141304224522429) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2229633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f64508935926a04224eac3cf13aa177251dc5df1457154c2fa49ff821e033403c8075002a005c01889b11456106451d89fe92cb259427e4a3b915227ec4574a3984ce216a51bc26710bd28d64fd891294671164518c5e50bed28be385877d0d1d28ae08480b9143d1a5608780cd00f201dc03a8035006601cc00a8017002600c434a8a2a945b1fac2e9880894571fbc3fa84e992f2148c29088010fd2200c274880492f31fa43d387f312f21fec514ca29132128461008a110be927c63b4879092f31fe43d38a2b00e220044f88807052e28b411f8979100928b64fd87ff033e18dc17a4a2b846e078410f880113f627c43ff88070c6e25a2514c011049a029a513c2f502de0bb2512c89714472254510c4d30a1613aa50fc011143b0c04181834e8cbb1c3c2ee865d0f01286e15c807094331cf43b4870c8d2b01dc01a801700261a54444883713c628624e0c1cb1381278e28387c311420efc4f188d4943300d441b80cd00ee01d40398015002e004c01889c88d271a4c50bc7330f251a56066807900ee01d401a8073002a005c00980310d2928562698a1389d6281639c8a038caa27863bc85dc93bf08540b78070879b0c041818363114a0f341a549c7920213a447f49c1857a09924bcc54b0a2a271a3b5c2370396078234ac69513be20c234ac76b110e1ee44ed893713a2224c20c824d0211198633086948ed727044d889bd0ed6141c2918521140622a445788bb13ae152c2d187638e121e343b1476b937a27044d8876b140a0c041818363114a22a41a689f1079a22fc11f8635052e25a417a81e1043e25e23b5c02d0f961f4c0f089d713c21c3c2a585150b4619743b54a05937a26c41df8a05137e240c22985530bf60804508c7910ed21aca502c3bf13e224644e8c9d113ad278e50288ce939322843e183bf11aa231c4f188cf0f86231c4f885531192272406384d3020a23440cd81cd00e1253e4a78738941f08dc03849df937a21044fd89de941b1d8c505c78d0e71282645d84e9116d280e50189370fbe13a43ed4a0394062264274889694070a5c5014a0785760a0a501ca03140b154c4e3c201138e13ba501c92709d224aa500c91509d2245a4f8c55308b227c410049ff802202e405349c1936227044fd88fc93cb27941f449fd8caa1a0e39684b08c9f193c341438786a20d3c1c3831c93f7275c22689e493f3195c39749f7879e0f924fac3c10c7216fa4f9c1fb13e3051435987690d2127be283852109d6134c40149ed8f0e1a224f5c0c1014d27a614b824e93cf02e412749e1847e08dc3ef88bb11de278400849e58962266e4cd870893c70784008823713c302e4038819b0209277e4ec883693bb20c411f884693b726c444749d9936220f24e8c44d13a1275e22683e893ab0f944e9c95f0ef1274638586570d1e05124d5c055000a1ab44d689aa8d4f014c02a803304b61a9a4e7c8a9002127361e0835093971f2c46d807089d3134c2a585090402271c27449c9840213b44e3c6b1138b1df439d486f90de1ed400849c38c52224a4e0c9131382106408549c1912a06bc48949bf936223ec44789bd883226ee0d7810a9373195c38583e8936f08fc44a49b5847e07824d9c8fd1363031c20b8108935f08fc2de49ad86ba04540f649ab8dde1a2402b8053000e000c08d89a983d60d7a353c0050006000406c81c70d021d6c35349a78f2e1caa4d2c0c7049d268e1558618934301741af86690f0e1bba4cfc37108f11cc63998730933b12ac3c5899b8f1a1cb24ccc95d0ec51d863cb8760932f030412747478efa1d1a35fc6610d7d26562268993831a12aa3cbc7990f2d264612780c10021263e3be879c931b1df43bd498b92c61dda4c4c4850955261e3ce89858efa1c5a4c1c5cd0bee1db42d4c7990f11022604485810b5223444c0c50b119d25fe05d83f092fb11642fb496f835a01c24acc2c112b116a62d488d5011216044b785dc92f71db42e64979833601c24bbc3cf08b20f8a332c23f03360bca01cc05d0072199c3c2866492df1de432a873911a220dc46784d312dd25d621d85f28ce31b8c329c05d0ca619c24b9c453095525c60cf81b100e12566162823f00e200ec4ac496f8aa6139a4b6c3cf0b9925ae32e870e92bb1e343c545a98112174c30f885512ba16a44b5495d8c0a0a5c4ae496b92ba25a614b82ec92cf13ec4b2c73712c71e643a146bb8f321aea325c00b00ba19143c386688c93002c325864892c31da439e46d18cc21b424afc78d0e1102262e9885501122576133888892b7018403182d0929b002c1af86490eea1bc2044c08911aa174c4a6885492af0a5c302494d8f86228413487f5077f0a5c49b40898ba62154312829f0b9e1f0c46388a112ae222416282c3057601c44388243048e179404485dd0eee1de433186550d8a1e2c13982750bea17dc0f1810f0a7610ec2dd894d08720efc1b940898f86141c2de808912b307440f049578ba6255613388548ca3002c329865092a717942fa49518f16253e3c68778929b15f429c494b8a3e073c0f0494990e221ec43a894786160f824a2c1f306df0dbc008456f838a15bc27d4943875a11442584941888211fc255493f926609ac1338853126e1faa49ec93b123a143c48f493b8a2a142c492493990c214544324937849e24d605c801092671ecc498c2670f71) (q (ReplayFast.packedGroup 6 0xefe2a98800858f1bbc1af41ed93221fea02ac033000e004c00a8075048a000409e80538d121f9a002c00700660054009824500ea000409e87e70fe61e9c001c29b0859000634886590d661a3432a86cf0066001c009807500ee015402980050006000416e826701b21fac33e86470ba61ab440482a103da1fa2003c245019a01e403b8075006a01cc00a8017002600c400382c7018604140d181a5110e1ee444489db112612b44d4889a858f0efc44482c7102d0efe4d883bf0f561ee43e589d1137a1f4a1dfc9b1079a276c40e88a9137e04f434683bf0caa240c396845309610f364d883cd0a52274440884ad102a0efc4144529947e1d0c517813c879b0f3449a4007848a033403c8075006a01cc00a8017002600c400387c3114214a40618105034a233435388c91452051c49b46a7818612b44f188d48a531f0c45082d7102e04f434786570e1614a446480c714520414084816b082a06da294c7c3114227ec4fb88cd1196103c49a4007819a01e403b807500e6005400b80130062001c06186a7136214a43e587d3095a278c3f145298186042408281970d4e26c435889cb147226c429481cb042a26cc0f085d713b2148c4e346b181861ac445784ad117e278e14d824e8d63065c358807111c612b447989a9853624da358c41101861ac42568267049e0a6c487886713ee14a4384829f0caa1b3c16e46b18e861c2432a86cf04ce0b7442f829f0a51001e01880cd136201e403a8015002e278c20c80070f561f2c4fd87d2800f278c2088419006203344d8824500f201dc03a803300ae014c00a80170026001c001800113ca205440e8821103e12b44fb88290e121c2c13386550cae24dc06c872d0d620a4433e84af0962203c4058647084611240fd86ef135127962088419027a1a3434786550cae1cb438589e511f623e425784851437099c48289f38ba6216a4f2c9fb0e85278e01880cd1362091403a8015002e004c4f187bf005e1eac09e87d7070e1a3c29086570fb61cec51049e3806203344d881090172273c01880cd021202e44e48031019a091403a8015002e004c09e868f0cae1c2c4fb8267126a22b42ec885293932054008473984ce20321e6c887137a287429183cc8dbf0adc50d4695890a1862294c1cb04c910a60b58283050e05bc34a42c7906e278c4e4427183960b1c13241ed83f6080429481ec848b00cc2148075019a043c12287e70f4e1fcc03b801314521fec51a87090e16195432b86cf0d621a2414782950fda1fa43f7827103f51a263318683817a093a331c7a70fe60042256c44b13c910b612780bd002110a608780cd00f201d401a803113e6030c08281a5085222843e188cd145224dc464829b146a2354341870888530334018807500f227cc06181050346290c214825104ce24cc44389db146a24dc384829b0caa12b444d44299486033401889f30186042420889b1002e00d403a8079048a00cc02b8053000e000c00080d90cfa1a04323864d0d121b7c08c842f085a10a4395872d0cc6195438987090e7228d447c83fd064a28844d94a43819a00c4039807500ee27cc0618105034606944d8819711f6224c47187d3146a099c038870910be19540e586cf04ca290614f82dc93e700c401a807500f20334122803300a620543d588171362207451a87090caa1cb45208267102228fc1df89f3105129063d58815019a000c00080d90cfa191c34481190852208420c89348d071954256c44b0d0510a62168429095928fe40889bd104128f61e0841909a128d6122803300a6005400b8003000227dc06d867d0c8e1a2408c842f08520f9a504c7970f11280616182c500e127ce22584b0935b08e40f046a7883206940854695843601c2122c0350066005c35387f5048a141c2908803142a2002122c0330d4e09143d387f3021e0334514469384ce1faa122c0330d4e1fec4d68015002e00d43fa807500f21a544fd87ff081a1ff41e783e50e16195c358868f00ee01cc0098031048a1fa41008693028a14ec21d84590c06201a122c267048a1faa4d6c6a70066005c00a807500f21a543fd89fb0ffe00d43fa82d7025e01dc039805500a6004c01880050006000413380d90fd619f432386890d5a09141e087e90d26280421d814513e61a344d6865502361b3c138c27105b9280626484d102e206ca349c62d0c66202440384590bbe051434985f6848b0b5c0668805140209940f08215048928060e788030a1e174c404856d0b4227fe3b289d58cae1dec2ee49ab871a0e2c30147438832104447d89f7120d1a9e4d585070d2a0b5c3538035002e27543e185230a421f5c3ef87db09a6288439b86630e8613ec2b689330ba61f924eac9ab0a0e043c066807900ea00d400a8017006227fc4508a29119227ec4668935081e275446549ff9356033403c807700ea005400b80130062148c29089b1140210644ff4a01935614842918077002e004c50088b3141220d2500c0cd006224d24ffc9ff140227ec4e389d89403280442049ff946a23f24d5c0cd00f201d401a8015002e00c44d587bf005e1f0c4d887cb070e27ec20c87d29357043c0668035006227fc4508a3d1452232441b8695006a01e403b80750066014c00a80170026000c00089fb119a103c46583cf07ca1c2c32b868f0d6205140fd84571356191c33e826701b1) (ReplayFast.packedGroup 6 0x1bd63c686f48d3f1e3434f466b8f1a19aa040c7330101196e399865a8e071ccc38d46eb8e661baa350c7690d4119ce3b486728e031da43b346fb8ed21d22374c7690dd114c63cc853088631e64218466f8f3219ba2e6c7730b991be63b885cc8deb1dbc2e645318e9e14c2350c7530a611a7e3a8853089bb1cd426e44318e3e10c21ecc70307b11a7638283d88ceb1c041ec43858df20e12339c6fb07090d7e37a835e837f1a840df466f8d3a06fa335c69f037d027e33a809e810319cc040405d8cde0172333c66700b9197e335805c803b197c00e465b8cb6007250ec02b14e11bbe5338a6c88530e7c377438780da10a201cca1d070d00860108038927f0b5c49f4a578a46295a322c1af0c89190e3138642885b142c21641c7804a071a06cc02301b1072601281c887b30bf41ec44dd85fe13722bcc39f0af10ede1cc83b6862b0be418a4577873e15da248c39d0921123e1ce848e864f009c1934325804e0c92191c0270645037601180dc81b7008c06d4529874e14a232bc3a50cad010e014804287970e841e543c987420f22076c02b01d903ce01580f281e300ac07841d1843207422c4c3a70b111a3e01681d089430e94250431986020c6218dc3010635128e1d284a2893f0e9424f432f86060cba195c3030655162e1d3858a865b0c0c19640ef805603ba080c029020105260a4868e957b0b0431782f280eb15b403a4abb879e28f62ec8908931f27bc2fb477b8ef617721a7c329069d19b6336805c8c8b18e451e4225839a0892005c64500151dee2b6877b131e185a364c6d30d911b163cc86c493bf022c4ef47098e12177255cc779156f144c2ee45ab8b5618924bdc79912f51bbe1af85770dde1e1c3ab4ab594a22ace3cb877684431dec2ef82209563175c50b8844955f29a41c980508257028c0954aad81d2101a3dac8730f692aae3c585f2955328c4283878a954f0e241c885ba954b00ac016826495470ca444b4aa18076041254fc9510bf12a7615d86249537146c2ee4a99891a122c4d04a97950a0f8254ac4a706660ff234bc7cf08fa101a0c9c05d0326199c3c2869695270e941d084ce952325442fb4a8f819a041a336c75b0cd92a362428a5094fb21e4441848510ed29b65368a7c863b0c0418e4a8b8a3a16042de447b825e11ea544c03f01212a1e2ef85f6950b171c1ef84ea95070f3c1f14a818152041a53fc0e1020929f62de85bf072214cc1b94a7b90ca175c4924a7990aa17644654a778082042a53ac5d7100529ce020810c94e30bbc17a8179141d29be15f82bd00e129b61808303069129ae11e8a0e859b0b34167807094d300ec0484a67874e0e842de4a658ba61faa50bc50f0bb91c3e3878a170bf51c263bd87790efa1e343c7870914c717dc2e183e094c30c7c52fc3cf080129762a9854d123d280e2fd878b94061e2a52dc3b10b451ed63da8070844308842fb4a598bb2224252bc24114ab00fc0f04a5387aa11fc1fe4a518bbe1862527c5150bb9293602081e093f31dec3be87648d33064c36b87870d311c5e4fc8716948f157430149fd93fa1e2a080c0870202010a521c9630f1128d60b5816d146a04043f288c3148528d65238a35010e1f940cd804294971794524c4530bed291e44e8a4584d6202237bc6f706bd290e0538010947f14ec3044a3582de05b451a8a2910d128d61348041101128be23184388e7b1cf421d87690f2217e2514c1d504c9276e4ed89f0941326f427349fb879e0c2c1f28a1909c90d3e020834e93e3112c1f149ef8b860f8a3f9c30b0fe527961e789e387c6276e38787330f2617da4ecc5f913a7001c1f149d1864213f24e3c9bd09c926fe0c384b0937b27c439e4687942e1a1a4d9c5470be919a6334805c9353134c27c4991852e26924bcc0c9049d25be07180a692db17744a7842c926f274c1f149358a9624b2454c17502511bc6378835e902b0f3c1f047f389a613923b6c4d3079e0f944b687070f321db23a1c30b0a2e13ba39dc30b13ed1c4e226870b86160fa2379c23f0b7d1bb6390864d86be193437946cf833a25ba359c619141217da358c4e70b8217d2356c46307e91a9e3cc87128d230ad4141468f814610d4093468d835608f417946898a2a151c32cc5dd12a217d232bc1710cab022c0384055852e0152323c2970c0d190e2be855b0b6916a62d486c48b8b08e4038452b8a4616fa11dc243047601c2294c08b042e01c2274c6430dda0d7a256c56d090a186a216c4d309cd0efe1da85a2848b177c2fa42218efa1e3a09fc5270a56139203cc3cf07fd01de19e8079067501d626984fa80a717ac13940338b8a186200bc9010c6623ea00ac585047216f2009c221042e0782003c78f00071df43854001848a01dc03a8033002a004c00380010fde000c4038017052a1fa43f3813d0d22196435983bf0401005e00b803300ee01e400380350fea00c4009801500e601d406680010006201c3f78245027e014a0f6c21f03c104fe3d387f3085a1cec32b868f027e11640f6442d8cc610b44f78800885b25e4051824e800700cc00380310026005c00a8073006a01d403b8079019a00043f787a70fe61fd414b8003049e1f9c00880a309d10f362b6859a80ab18ac3024005823e029a000c033000e004c00a807500ee0914000813d0fce01543f48005100e0a3c3f685e51422))) (q (q (ReplayFast.packedGroup 6 0x17862f085410be92ec61f285c709c92ebe220848109552eb61d884a68f5313543d44bab941228ea5d4c4410902129a5d3c0e5021505b6086816d02112e9618583e49747069c0cc8070974318e41e085bc973f068c17a4b9d970617d25cdc5230b792e6601f834c93fb27f42fd4b978bc215142fa4b958a8e09125c9c82f0aa621ea342c9610d092e4621d8b7a971f18644d384aa971b1e6c50584e4959f22cc2b68ace97171e5c4594ac589ca2b1419d4b898ada21fa5c3c29f03020baa38bc717094d11fe243847f13412e1637d870c970717042724b8188760fc25bfc54d0bf52df615382a913412dee18283f496f315c42b589a093b70f3c22589da933b26742fb4b77830e25ca5bac95d0bf52d1e5a3872c9487290c1224b73812a03625b8c731152a0f8238bc71707f92dbe284856d135101d6284807496db17045554b6b937a17ea520c18114812da61c5831c96cf22cc2e084f893371134536899b09552d9608680a101e52d8e1d884ae96b7179c5ad4b61879e0ff25afc33b09f2258c3724adf8a7a2b7a5aec56d1166186c2f3866e96b717a44d04b598186093a5abc5c709f12d5623183f096a717a430a4853876a214a5a8c5c709d92d3e39b84d3169b258c27c42178b7e16d410b858a9697152c2ce4b4988c6181a5a3c95f07c52d1624284a6968713e43a587470e061e741fe8b198b862c8a507cb41163229bc0cc8a0f05d92d060d38b3f847a0bd259ec95f12912cee4af87149673139450cca1907c12cde0b884a292930f3c1ed8948966b03044374b33882e0fca598c84d0bca219a37cc6f90f1d274e058845913a628ca10cc21903e5171612085c4965f0c141a54b2d86461b643784b2b87820d4a594c31907dd2c9e1ea83d712992c9614a880e8ec318543b0859a933309144cc859c9647121430a4b2187d22b4c18389a0937302c422c89b914652c7e14a824e963b13942e383e09637202c3418724963329bc1774b17822a057a4dcc9b90f1d2c563c7800307c12c4e41280bd0e69056e0ad816709552c4612484d70de92bf612583d30de92b862e384fc8f531bc426b86488eab1ea440989a08ddb0b1c57e8ae113411566155861686bf15641af875488b71bb422d4b0f852a202a586c821017a1d6a585c399073a129a584c2fd05f20f82583c399073e166a582c8e511621f544d045698ad213e256cc2f515b20bba581c8f3001e1d4a580c47d0c311dce46d877295ff22842ae88989147247c473855d11452bf615982b10cd12bee0c584b0916f168c45b83b50cd12be605e866295ef2b94123885095eb0a5c14d881095e7120c25549c38c5618dc48d477d93862272274c6f709d2194436a82490efa0c52578c399073a12ba577c38107d12bb631b8635122d2ba61e88115088a2ba42184aeb95d62274313889895d718ac31a892c95d30f4421183e282bf0f4421e8481086105760ae815f0c312b9e1cf839d0c292b9617e82ff12f52b462f5848915a122de2d1859d075a22da571c5eb055a2b862b8861695bf15243784add8542186256dc2a113912b6615f823a95af1cac2554ad58ada1852569c3d1087a0f8a568c2af0c312b3e3b0859c959b0a6c3034acb922a2b2c48548a1911a2282565c3cf14d92b2615382a90cbd2b1e1db84e90df92b1650586e695871d042754ac18bd60a8434a4abf814203b2538c859001e1d42506ca0d0b3929b6058844d07c5273e2f58694939317ac45949598d2a2172461c615130e0ff245fc30b09d522ee1d983ab0cdd22de2b582c6916715b430b48af8cbe1b6419248ad89a613f2337c4810912268226dc1e709b619ba452c83b108e157441a48a3801e1cca450c00f0e9d221e2a5874290a70eb44d04835801e1c923e9c7970c2d1f2e00787668f8f07ac214467188fa12aa325c1e50c950c9e1cd8671064d1efe11785a28103011c1d980808f7b05cc05280f28f770f1c31684d08f5702ec0708775020a09c401d80708f33101c2ea832c8f1b00f41e280908f0f0e441c683f48f0b13544bd477d89ae25ea3bac0df0242029a091c12306d91dce00787688ee30c041fa476f858625621c3c067070d00463ef80108eb71f4c3ad47538fc61d4a3a8c7b30ea11d3e3dc874e8ed31f2c4e747498f9e1d2239ac7db0e691d9e3d589c88e671f5c39947278fca1c9a392c7af0e491c7e3e1871e86e71f1c1b947058f8a1c12365c01f0d950c0e017830285ef1ef417b41d1805a0742197c3a3065d0cae1d1832a865b0e8c196471b8f8e1c6a193c39b064d0c961cd832486470e6c191432785f60c9a192c2fb06490c8e17d832286e71efc1b9400f801e0dca008c8bb00211d6e45780108ea722fc008475190a600423a7c88700211d2645680108e6b22dc008473391660042393c8c300211c9641a80108e3f2284008471b914a0042382c8a300211b2e3dd801086db0db400843038606004217bc2f700210d8e1b1801086030c0400846b98d961ae2355c6cb0d5519ee365867a86bf1c9c1af405d8e4e017237fc7270e491b8639386e08dbb1d6c37f44dd8eea13721ecc77507b11a963ba86a48cff1dd433f46798eea19e236cc7750db919d63c38674858f1e1c163400b8f0e002a36bc7870dad19de3c386768ccf1e1433346d38f0a1b620dfc6d3037d027e369809e803b1b4c00e46b58da61ad237cc77d0df1) (ReplayFast.packedGroup 6 0x106446388ef1076099c42c8c5311d6144c61e88e6874722341d183a50f96237c20380e918c51f2e47988f70bbe22341b4836b06c2099c42c8c670f9631ac05480c713ca236a635c1db0212038438d4c67834a030c0ed810c85cf1b341d383a10b5a23bc03285b50b720b9c42c826718cb08fc44642e798c20b9c2e9863e8d9b0e9c1d085ad11de01942da85b90c6a189c319888d0d9a09ac3fc8c6198c2093a366c8e3044e23dc446836906d60d84133885905220a6c43987cb0542063416e86cd0f2e2b042ec88de80cb16b447783a1074e319447980650c6607742dd4ab78526182a032c8e711de2adc63288f311c60b5c283836906d60d84133826b10b21fe429188c70bba1de44af80650152030c06387cb0e26236a032c06d00ca093c14d81df036e319a634c291049d319655b8c630a0e239c2e98c6511ed319e53f871a83230644329434787ea0fc41a3831898cb30f441d4ab78b5a23bc1d083a7111a147c291823f11ce23ac2dd862f0c6a23dc55b88f30ef2257451d883a98a3265c38d4b8781922c7a065c2970196093a549c4850d2a2e1c2554a6781862c7a2d8c3a5074e16c24b2c1af1525228e269832112ca1fca2fec5d311ed16c616086248b5b23bc6288a6718ca22342d685b10a760da41b58c6711e6228c2fe8c6907460e841d3826b04ce1fe442c81cf11d6093c55b81d5018e2f8a634c88d0ef2282c1338859039e10b44754c6786d60d842f8856298cb0dac1b086350ac5299e4778c5103ae074c5334c6384ce2162630c0b90e3531461b583610ac623bc1b4836b11463144475853b18bf142c4b64c5d941610b262dca0509cd3166037836b03e5315e0d484cc956f2adc4634c5593aa1e3c1224a9d874a0e9c54e4c538a3e2c860e78b2098a3147c5904c238c5618925a0c28b16821b7c6114a0d941a2f2a627c79b0c2d31364a7842c9897122c30c4c49925a2a34495495992b2217a623c54709dd311630283910c0d267e1b3899e9887118c2388a7098830aec1404a0d8ada28324a8c95114752aae2258aaa987f112c1f44c3d8f1628ea61dc23f05d530e630c82110c2930de02e875c986b0bd41778243140130262a98c0893df257c4ae89ee986708fc17a4bf38ab629c206ec66d0d0203724f2c45913c92de60618bf28f5700343d54b2785f62c9a590c3a3074e14122b2c44b0bbe17dc3c4879716461a9c1e7848507fa1e3c00183e10f261cc454a8695042201e40b2839f004612ac253807d0cbe1b6419283770cce1bf42b683b68abf157c1b3856489d30be427446ed95ce1bb21f3c3e7164122ee1ce88ba965b0e7c5bc48538732214a23fc39d08fd2a661ce8a9895d317bc574466f873a19ba593c39d16592c5e17e8b268eab20643aa40818316020251ac08714692be62f78b1689b7092426d47f38a1a1fca0afc5e902bd0c9e0138326870f01841c349c381862be23bec9c30ef920d641d88348eeb02ec3ba432f805e0cba196c02f0659086e10d82230a71194620c8b2a8ad30f441e986510dc61bdc1918568985b0a546164c0388b2300a5c2c30b0c0a181c29d843b14321fca1f2c4d3079e0c8418584fd170a0f92618c0a9021103ce0b680f2946b28d40db4c2f80c200ec079810a985b1a0c3934c2b89a6143427342b785060a1c15b81f28a2314441908b578d4e258c5ab8400985317640524b2d890a12045964c278e8e1e744e4432b805e0caa021c06300861daa612c54b1795308e17682ef046e2e8a5a1c5110ada2d0a610c0b10e2522b628688ac8a6307ac2984c1f8bbe185a45fc50d09a622fa60ec3b3032212c260dc3b3095d274628684d313a1306612d84fc982f121434a85c307f930562ef8614982714cc2df4c0986163022608c24709a6070c0f384fd0cd61d12607c4010e061732606c3cf08b202c44ec40f781ee100a605c7030e7d30262fc878f0006271458e4a6392be25745314b6b87e60fc4182843b16d61392603c3f307e20e2c18c49fd830e114c4fe4c0581420fd2570cae10801300e2f289d882e7153412240a5814a05ca27fc4d312c6177c4d0865f0a8215cc29886a509fe30060dc81c697ff0a9c2ba861697fb0f3c5a3c18d089a2d1a5fdc44b090a177c3c7872f0f3a17cc253859116452fe64cb872697eb15b42848bf497ef0aac4e74bf58a8e26625f9c28f049d1c3e05884590e1e0f8a5f8cbcb12252fbe058845913c52fb614f8b8e97d70a441414be9901a0a6c5f3c80d0d061d425f2c43b0c0d0b6e16d899c97c716e41a68be1871a0c725e0cbc10f352f7e447822f10792f7644b822f10892f6e3cd8bd992ba17ca5ebc3f107de03041804bd5938a1e3c51d4bd3856a0bb25e8c3cf016211642a989d89787177c2428bc2979f000c3c7844b150d266e242899a979b0a54341499b830e266a276c54717950f7e2f9878f138a13b41ef89829797134c28484e69793095c4594b47968e12aa5e3c4850d4e1e5c03c82590d291a1e34380f8978b14cc2c54bc388a6061c4ce4bc192ba28ea5dfc24705560972521c5470ada290c269850909f52ef64ae8a3287cf0bf417c83e682e705cc07647d38bbe15b412289990f120b643e94bbb890a2ee60c685df176f114c4ce4a498bbe29225dac187090a25ca3e5c81b0f952d0e1908485168617042e388c2976718d44d7465582d619524f7c9ef0be5)) (q (ReplayFast.packedGroup 6 0x19ec24288f9174629f41508c6f042a207c0c6844d15e20a842f587770f061e043cb86d10e622b6c30b82dd096224342b3822707522f8a5d1c41711f22de440f844d15ba243c2ef85f70f1e2634578c5dd0a16242256ec291049e02e43a4467b8082105c45585dd0a0e142c57882150cf6208c47e8c59134f269c4ca467b8cf621dc56e872a842b030c0d08105032e237c12f821495e32de4484877515aa240c5dc881c95ab159449048ab8eee1e043cb873111562b5433d8c231582265443a4ad581860e8c0d081051746065c528829f11bd22ae3c087310ef225745bc867b0eea1f344818a4910391f363c08731132a159441447758522093c05480b90ece2ff43b4467b91f2265440f463f8bb2175c07a841b07b6031c1278c7516e21dd431f839d0902121445588cb107e1d24484881f0126029c0c6810f0bba1e0c3bc866114162884615830506120c342a183f50dee10ec33d80b702811dd64858845123a17743bb87790f2e25745608a3b10fa0a44493463f8bae31d42ee85d90eee1a9c4b187970c7e31cc14f82a104ca21dc438887b0382274231fc5d90eee1a9c17d87810e621de450587970836031c2eb8c7516e2093c148863f18e20a7c15482a7154a09944c981d70d9e1dd40c081b7011a2bc403684ab00e610ec3e683f518c60c1418c8b5b14420d9c3c38ad5042e247a638c7970d4e294446a8c71121d2dc61d18b7916e2177263ac98111a2146448e49818a26260241dc6a712c60ff42e185c70c3220ec27e4c678a26319a3e6c06d15e21f3440f8b5b0ca62ebc30a85730ded264e3b887670876264a639c6190bd621c443b8c718642305a0d0c03b0342041256ec79715b931be28385dd0eee1e5c2918b89090a29f456d890c91bf2a9446f8264842b0b4c10a81e09713141c29185dd0eee1e5c30c861b0bd62e22627c72b0e5e1a9c3cb898d07fa186c27a85dc95bb17ac56e4a1989a60c2c50c84ea89b313642b986f5189d31b61d584a685fb159449342fb85f60bf4455848507f931ae4128321102d318e01180270805318605c874e976f06345db4b718eee1de43cb895d17462dc451d890918b32b0443d4c578eee1772629c98d149d306e0c58c1a98a31b843544c41890a2d82457c39b115d30d6011802714be1f32611c81f1582203a5d1c90f158222025b8c83f158220ba54bc79715811c2e1858a0b12be2a5c3854987890a273c4c3807896830f3c3cd87a112be1c0c5b84b21823e0542002c0e100092bfe238897095170f145454ad98082301a537c0a9020929ae0e78264943b06ac0cd8070941f00f40864a0181c604224efc30b158925c6007866292cb003c39948f78b8a252a36ac5b5011f023c2db46d3864a1b4c36a48f3962a2a1a475c51f0b021412473c6270c0d231e23888c691c7238c48f851911a5238e28d8515119d237e0e5807091b7003c3a448c7801e1d6a446c373001e0c02439c3c50ddd216644c855b15fd20ee0e0881b853e0992394c47111411246394849080cb01945a047f980ca29aa3d5c0651869195603286548edf0194507471b80ca2e8a2e2c0650b891b7e0328ad8801f019400746cf80ca1eaa366c06514dd1a8603289de859b019416645fd80ca28022d8c065143908ee032823a874b0194367437980ca25c21b5c0650dbd0da6032876e80e30194038436187de26ac18c428b92c21392036c4ab06f212ba032c06500da177450b851b11d6231c1d2885904d2099c3fc85b1111901be146860480db0da4446806d18c60a2c47980650b1a0dac1b0806f10e60a442b0860880df1ddc3cb826f00dd01b61b4888d0eee1e5c036826710b201be2fe8873111a019456d8c6e80db0a2c479829100de01b41b5824f03e6052414343a58a422c821d0c56b0d410da61d283a111ee0b041b443a5874a23dc1d0c5b10ff20e8446f883b0f021cc43bc895f051623cc12788db0152182438d86cd0d06206a1d0c5b10ff217641d048db80ca16341b583610ac120ee145829711e50e9e0668264874b0a2c47983a5074e308a2d8c28b0b6223ca1b4c28b11e60da42d8c29718c10da663688588517259447385b110762234439828b06d2314446d45b18ef225742d888e318d623dc41d888d1036292c439828918b23102473c0650bca1a244734a9d8bca1a224b2cc6b11ee019450b8c708b630da446d8c6b11ee20ec44686310b621fe420a89648b6331ac47b883b111a16c41d0c26910b10da663588f700ca20ec44685cf11d6143c2ee877912ba0e844398a9d0ff20a241b44a9d98d623dc2e888df00ca173c475850f0bba1de44af83cf107622344ae83a110e62a7431888e3057629b440d828b18a50e862f28a33103617dc63588f7107622341d083a50876112c471863118ad31c62e788ea98df175c475422184421772635cc6b11cd31b613487f898d701944ccc5df0d1120ee63185d311ee01942eb88eb1076143c2b6822f0a9a2662633c9d50f39319619083fc98a731641404c298a9a17d21b4c36900da0dac4f38b79024e0ada5a3cc2904c923be0d182ea8f97121403c46cd88762a0c46d846911c612140c384aa8b5b0f3c2428b46800f0f8400385f287470a6c5ac42e7819a100a032c5ad11de0e841d380650b720b9c3fc826b18c90b9e36688f3074e0e842d688ef00ca16d42dc82e70c7218b444688f70746) (ReplayFast.packedGroup 6 0x1d42537c9c500062d441f049d78212261e0718752917711f45b9465d8a32197438947bf931a177428c88608d53099c43385df105a21842a985651556217428c841110a9145e2868b8489ef08bc2a58ace87cf145c2a583b10f7d002e0058bb9111d002e5378b2f1772312c57a8291089a21ac2f582ab001612144c389cf171e03345a0818114ee2222005cc4b052221ac4188af51122002c3bb85dd062222241d7c0410a0e225401c850b15450c4628c88948017224412382ab0bd61edc442888b01ea1aec362879715f209d40298ad10c2e044c0f281e703d60ebc396872f12be26342ee83e7177e036c33e800b058e02cc18889d687cf13dc2ea8896875f044c5688891055617ac22687b7110a222c07a83e7177e036c33e8681058e19b41d78afa87cf18643dc87b7110a222c0e083e7111201042ea88971166226429181e10b8a09340b643e7889a22ec258818b026201741f386a912be2ae40e449a98a1626a2537cb2f14de313e133888e9847279c3b44a6f965e2ee46258af5052211344358c23055617ac20d8891008212141e78987178e2e3c0668707030229bc1f14c4b93ce1d3a611c4111112308c57a844d112a1c2e28c85dd0e161de2611cc23112a1de4618c5190bb9308e5f18811089a22545fec5190e152f8e341874e9773099c59745cd92d617325d1c44d0ecd2e261cf839d0c352cbe05a884f10b62cbc51a80fd17d20634226884d0bd62e3c242885d08fa1ecc5b9c75116e302e4071810900821e62597c0b5105a02d442788510f622fa40c6844d146a03f442685eb171e121442e841110aa218428c830b0bba1ddc3c187790f021e5c3688a0b0e62185c16e813f096208a445d4af1890a2eb253ec28114fa0a1a56dc8530aee10a43af83af0ca52a3e5968b5b0c2d29f60ba8126946b31a405c87508d67156c3b942db8bbe0b6c2ef86b2918f118c4634137826e0f820c8c0a918d106160c281908cef0e0c277428b8e1a1704145437d80f60df20b2c843061620da07ec2a50542213205ac0fd0eea05944828165123603f433b882b089a29f40208a3511ae02d428985dd0eee1de4353895f0bb224441e7832107c6297c0548a8e94fb059407e8a588cef094407a812f0746176449789110896296402088d7012a02d62eb8928812b0f3c28983210bba1ddc3bc86a712be10041fe83e307c2059c04a801b16e602d433b867c94b32aa439349a787522cba3bac99515521f320b2c5d702ca224c44b8775008222244558a588eeb059407e8aa90e9d059607e8775132a175c0b2499580821ba60638c0682cb1dd401d80fd02ca02e407080a7020e093c0b58147036d05962ec804100621ba44ca874902ca1cd2374c91511f6233448389130a160c8418585dd067a1ba43bf4995934e24723bac0fd15521f342eb87748f9b031c084802b06020fca3bac0fd155229f42ec875b065e00e42838adb155217743b487770f2e2b043c087310d4e121403c8995019a042406187cd0eea203a53ec0fd15521d6c2ec8af1090a2dc448e88ff11a2146453e4b71934e059628588ab090a23242ee87770f021e5c3988ac1132a21c45bc816495e3176456dc749155302e4070810894fb0c2c2ee87770ef21a9c4af807913ee033461849a79212264e45588ce9153144c19088a8930b18fc2ee4165902e31ac2898164926f00a408448ab8a2622aa41dc523107523864c584fc91570c8424288a98bba05943bb42e796861c7a0b2c6a705ce059241dc3c506a11ca623187288fa30f3c49b85dc8cf701b44a089a086fb01fc2574215875212c20a1c54b109503f607e814301721c9a0a1c0fd02860384393414381fa175c49485d9123619ec20b890500820cc448888f5118204140c0821510561134393884b1246029c285810f02d617740db87830ef21e04039866114161cc40a1842d096225041be854b0a862b1a10ac3a316f224bc441821508962aa2361c78b0bed19ee488891b11ea230446b85130642212c49184d30bba1ddc3bc86a712c6282c52989d109f213ac216820f0612152c2a182c705fb1d5c2bc40fd81fa0bf4327c0e10eb50bf607e82fd070302e43ad42fd81fa175c44982fd0822241c20b88fb079e0cc43e888e1122a1d6c42089130126142c2ee87770ef21e5c505895d085a288451d83810a860c4c48c824f052221e42f582a1189613a217ec915119a144c2ec890708360c84063824f10821d6c48980a70bba1ddc3bc8963141625744568a2114760704182891904ca0e8c14886ad1151068600586a3038d05963cb883a81fb03f40b280e10e9d059607e85d7112e1764448848505fa318420b888f079e0104242825101ea04140c081a110221134255872b0e5a313c353895f00f20f8c0b280ad04da036432786c28343010408281a116f2065c46f8215053e2e2217ec8911112144c1908c670bba1ddc3538963112a0ff445685c30382206c30c40fd8bae0bf4066802b01d2038407e867b082e22ac3a48769090a01e435389850e561ddc3ce89950bba2094611850b0aca1dd449048ab87461d243b4848500f226143ce8ac10aca2de4440467b88361d2463a8b71090a17744c9863f8e621e0217ec5d70bb218fc20b80410cf623fc48584851156177428382fd10fa085456089a710490bf624288ff16f21dd417e467b8082105c2eb85d9065e)))) (q (q (ReplayFast.packedGroup 6 0x282c19e450f8bae247428c85dd0ef2257451d8844867b0f3c4fb83e1016602b422b84450f5213aa06cc459162a25f204ac2a7008a025406c80dd09e21764197833d0bd6143c307841900822aa427f893d0bba1de450587330ef71c9461280108d0314ec216467d95ba21da307c871052215464f3871e8a1f235420c804115521d4a19ec4f101ba0cbc19e83a30a1e10640208aa909fe24f42ee87770f2e22cc008450f913e1f0446788cb102e20dc28583cf0bba1ddc3c187790f2e1b444af861717fe18642b9842f1532135e22b830f07c110be0c484d6867b13c4197892111aa142c20c80410bba13fc3bb8b8b1255036602285d90a2617743bb89630d4e094461a842f11520c8406c85c10c1e13e206cc48d09160c841e785130bba1ddc35384010f2e2e243c086eb0ef2282c30b8bff0ae60c8428988bf11621ccc049833d01b1135e11682dc885f144c2ee87791416143a19ec67d0d020b1c336830700ed02561538045085e025427880dd067a154420c80411552135c0084551919e28ec41b433d89e21e3c4c685dd0a0e142c49e88cf07821064020833c89ff148c4e644d78a460f0419ec3510bb20cba04ac4f106620cb42ef82a704a2011406e85130bba1ddc3c187790f021a9c3cb86d1141625743758b8914a2185c5ff897d08fa15cc26b8c3509fe0694061850f079e0c842008095019a11540828031067a0cfc17c830b1532210c116807d05b9143e45f890889ff208c409881f06161fcc190848b091a154403b84fe89af103c556442f8bbe07a2154c50905510f961e78c648553151c3e942a794ea200406e82a7055220140228807074a1fd41e085230a1618cc2ee87770f2e317c29d85b50c0a159c14886170bd61fb21d2c50b06162852154c7e90a1e2004117854b14190a9e53a88010a1617743bc895d14761fa20f4c50f0ef5078e28683e4808b0a9402281e301fa1fac51a886683c70114150829f01ba078c0f489e710de279c552824f01861d4c1b7836d17d60a04093806b03e507a614f8aa5054209340f4886f01c209940ea81cb074907a61268aa505222dcc3a941e38fda201c6348beb0146198a0dec5dd13162742022ca6b05b20a9406e85df03c610bc07e87b110ae21443a88861012602e451d85530f2a284435a804503fa06f4406828f034a2c820dec5df05520a9c22c80490096011c564864909ae07a40de89a107a2260a217c1e316a2093c4f380c3085e1d9a5a8c1e30bbe29ac150829f01ba0b5c2eb8b8116a20a3c43d887d137b28ec2a989bd08592d4612685f1053a208c5ea8b50970309342f8812f08b20a742fb878f138a2d465528b5116e70384132827103aa0e961d2810496a31ccc39a8b2b8aa610b2217c5df08b217dc3c78003015202e454185d90e91078e2ef8a6b054a0a843f687eb03c60a3c3f384590bee1e3c4e288010aa610b453a411b885e0f4c08d41e385421fb415287eb05b20a7c4008a3b0aa61e543c786b5138a07f421681e310060a140e78b4694d70a8453587e916a220bc148884894d70a945b387e9105a0a8441785df053e0374147880b08b217dc3c78003131a176441f83cf07c2177418285070e4a0384421816514d624ec20c804116552d9e3f48b5193ce1c9206ec0dd05ae18340058b2f84d61ffa2d6c26b100d037630682d70b59008e01180dc8b5b16b4135800b100e099c2b289950fd52ae655c85f2946f02f400849d58152093a2d6c26b00161ffc13387eb13aa02a44e187e70b5a26524eacc69049e1fb414d85eb05421f9c0c6844d171e12144cac5d90ff911d610684fa83f311d423288a0827b07e409e495987a20f4c08c48bb808e04f23dfc30f07d11a7e5ad89a1165a135434f46778bd2120430c437f86fe19da05ac16d0b89002e00580b510d219ee133889c8943279c39343af90be099c44943118ada258c3cb8b6685b70c8428684d30dea303c3a28c188267279c3ad400b8016224c05a8a36801702d400582db109e031c099889b1176224418883f1087612142ef80c7133a06045974311882e22241888a8d055621ac5bc8811149222543c7851913a90c463ce898d06221772099c00b05b6312c06380b5109e2bd4634886b10620aac123813309422d541f88891087611c44508525090a17ac3db88851116273c3d187a1171e1b2439881810306062c13a8053094e043408a81e5008226841d58888826717ac3db88851116102c20b8891111212144e787a30f421b24398827500a6306c088811503ca07ac33d89a1026631b216dc00b016a1efc45d8267018e219c42e83af090a105c1f8843b05b50ebe433885d10aa177c2428bb7101a2de407e83af12b122ee063840b07e60fc45a8838b049e052c23c843313291efe00580b50f7e099c45d44a1818e0fc42318b51094226565b887cd932a1f325b8c00d16e112860b884a096a3031c597c995021922ee0638a3517d203f4426818d0bd622ec42e848517022e3a45dc0c707e210ec51a884d0bd62fa40c680fd0f6622ec5c747bf816a002c205841704ce217442a8a35109a1aa656083af8f7e1e72005c00b111e02d451c400b801602d4354889b0896159454388910f1e26342ee8b2f08220eba597c31111111aa656786a904ce112c2b287b310ba22ec16d4afb84ce2172567c26710cd2ae6537878e9547087c1404a7793ce) (q (ReplayFast.packedGroup 6 0x279c39a45a984ea16a42fa434180620d024e6c5df150e27343c4431580360c521d0c5eb03d60e821c7c38f0639303e2298b7e98030bd417681ab06d5192e2f5827500a60444089864a97ff06ac17a4bc197822a325f9c0c1180d03be05080ee97cb174c3a84bdd832e2f563f78bb984d2213a5dbc94f09c92eae134886486e70dcc007830107dd15662f58558972f11642f98793016225ac1f44405880a0caa0fcc8110ab607e25c9c72f13112e36147881097172f8c4084b8596b2093a37cc6f90bf1263e4af895d131d025604a87fa97030abc13a81630c312bfe2318afe96eb174c005420b855a09cc105861696e70d941b8856096d70d941b8856296b303043a74b5181be02e408247a98a961ea2512c3ff07fa035c05f42078c2a186c1038b5a926f114c36145938192093c14785d304ce2b3c4168b3110c2154c2fa878f138a10b42e78862832f09ac3494157912a226c418886b0aa6254a079c0f3021105560158936825b174c5a683050b260c641b2812d052a173c63a85dd0ef2282c512826712762884430412d96f203244cb815702aa065c0964b4d81920fd22f0c5e1172e210a5a5c7351677142c3994b218bee17ec2f28b92962b1b0c2f285dd105e21ec3bc855316e92bee510887a95ef031c20a810c95232a4450b4ae7835a28740054add8642144c27e4adb873e30dc2bc4ac3932e1c92475c1cf11d52aa65ab8736814b0a0c2ec80a495132c4418a48a5914a156c42349ab816225da295c3c50a551efe29186428dbb11243df468b82de0b422c4c1df0121087629b821d0b1115a61e883e2814b02942b444f7873a13da287c73b16760f9227bc39b16c22372217c5c515110cf636e868a82c32b9c2ef88f081bb09240f38052808b02543fd8045103a037414d8c2281bb025441e8095120623f43fd8aa901b9011604a87fb008a037456188fd0f922364133885b0bb220f447c8c23052221d42f585d711fe0cbc27b89010a1e05843bb878311921e5c36889ab0c322ffc21786a5067913de28584f695872b0c41e49ab8f2e258c5ff89ab13a209240e34ac3920623f4554ca3b0f1e2634287c26710b630c4464841900822aa43b4429393ce1d9c149886e824f00343314045853e0a841528045012a1fec43a80e510b5048e2eb893c81cb2a941d1829117d6279c091856901ca049a022c04501bb183416b800b01ba1fea154c13711f9011615280450ff623f442d89030bb2175c47c88ff09a60aa428589010a1e232419088a90bba184c5a68776955b2f942554aa18a460d32547c3ef111b0c5c44644ff8a1213fa53ac28f101500ce2f58111091200cc13a4a6b8d061da2143c535050d15162ab85450ded28de22183d113c52866060875a942b0a3c4bc4a1181820042506c5531755143e20c80410bb2175c28749cd8f2e30e24e3c55d17e526ae36289630f2e09cc4e88bff1801269e2698b6a915f030433141618832148c4574027804e009427e402382c2026c011486d90da17ac57b456985220a045f58569049e2a94051836e8ad30864132429385262d62057c3cf0ad100de0578036915f010445744d98bce13624c5c50d14310d3e290834e918f2e245474037861a00da461c39f15b522be3ba80388f53142450642ff85fe1ea2451c50d11450d3e208834e8f5718bc3d540bf804e22ba002c0bf000920ee01f883a8ca306ac550460f88d2231a2c9c38f063115264e18c688a7b02e43a944ff9166134c5c6448d946e093a1b3c00f0e3d0cf6246865e864f23741e7839b073e0e744614189905202f43a9417385f20bfc272413784d6025206cc9ab063902d62de85bf0ab6162a01bc049006e00745614095808a025419e869304ce04dc4be851f05ae24cc06e83db10c205cc4aa841900820f0427f865106520c1457d83cf0312203406c8acf0c661d445f080b9016a16fa06cc5df01b106260d280c3021905ce42888570f62146418585dd0ef225740b98acf17d2183c2ea8afa82e728ec4164137864e25542c683db10a2215c3d880dd10c224e40b98acf146a2fa442685eb06ce2bec52781370eee1e0c29e85490f2e1b4430b861915c6164c54c818905b90d9e020852108320ca401c41378bd60f3c52787770ef21b143cb895f1416185c30c81370ad6122c187831309d2092c089827482e7163449c878b02e50c9e42888570f6213c428d85dd0ef225740b98acf146a2fa442688610a3617743bb87970bd6185c57187810dd61de4505895f0f061b44362830b0c1e04dc2c9859105ba0cec0ae8189064d04de2728bb10b92171c09b827482e705cc416433d812a011419e83671277099c431450f865e13fa1b3c50f12fa037430683db113e24ec4aa8367159d25f6133886486cf010429183c10c6619445f0831d06ce085a49dc89f12aa0374287826700822194430852309a6142c328882d060a28ec2a989c6913f099c3e94813879e0b6a3e9c3a510c1143e2878acf04ce28d442685eb03d1143e2ef88b30f362574154817310850cf604a8692854f08bc5a54095854e025428785d705ae03742ec87d911d222d4468832f1216106402084ff123a24ec49285dd0ef21dfc4af8a0b12ba1c043e98927074620944228bdd067a152c4d385a28fa705cc422450f8bb2143c2eb87d911d222d448e890b124e0c2c28c83a30bba20943bc860f92be) (ReplayFast.packedGroup 6 0x23ac01940b589e202d22c0ca8b006515ee47b8032869f0d3c019421789e2085a112c225006507360e680328a0314040194329865200ca290c5830065147e2bd8032839f073c01945038a0600ca28ec5cf006514162ea80328887147c019441b8a4200ca197c5d700650cb628e803283a313c40e842d389e21a3a145c50500650556278893c824f1604019406989e20cba033c4f10b15017e278832c805f252c019402d89e2176a015c28b07c100a61448a06803f110c2b4400d85a6099c02f806900ce00344e5801f05a600a43dc8127035e2bda006c01f005e00ac1ed800d0f9e00b413587a7081e101c24c89250fc900b63dc82d3003e00343e7802d024d04b6144824e805b00a4015840f13750036006812d02aa1ee40168289052e0a543bc886f0fc62ef43b3415584ce0b4a096c7b505a60034016877912be04b43b38593024d00b601685dc825b04b43d3801f035e00a4015810501520f3c1f1897708761f8c31b8606825b09a4169401f805e00a4015800d0eb605544a2812d0ed21f1422687b3060a1ed401685dd0ef21e043d7895f0e621f0c3e7841b150602a4056801b0fae04140c084b11282007c1d48aa10fbd1f0e006876908221f0c18587d68f670b4c1288933001a04b43b4875b0f8a113401685dd0ef2257c50583e10b8e24c2016c02d0052141c0f0823f0f651f161698251126600343b389450b27068c014802b01860412096c94502aa105c033805f005200ac00680c70f8a1d3c0058105036e04b423985928f8b25140aa84170f8600343ad8947122a1e3c4c687c50bb9251e4d28945824e0b4a498c4eb0fad1f1628c87d6803f1e04398877914161f1400f854b12860bfc2734927864a31440e4415585a60554093c269024d24560068289052e0a5443787e314961d9a34bc62b0c8d055600689270ed21d6c017802d005200ac3da810b02aa06040d180a90ece113434b85dd0a0e078411f803911c51a5e017802b0ef21e044af873115061a5c25547b592620b4a3d9c7d70a2a1f7a169c7b300d21ed413785d300ce24541698aa4922b1ecc015802d04ca0a7c3da85d30fca17ac2eb80330f5e25143f181e90fbe24542ee89510fad25163d9802b005a099414f85d7001a0a5c3eb8b4b0f661ed42e987e50bd6175c01981e90bba1f7c3bc8635141624ee3408604925311643614915805a00a428389b48f6b1ecc033805f00d21ed42e987e5001a245415a874f1252002c49d4929924a24a449dc26b024d24a620a8927818e0552492c00d123b04dc3b44915954a1eca485c28d18020bbc11e836a91ff179461448e98446162a1f5c3eb07da0432468c2b5050122962258a30912f0a64304420787622ea4578848508a212bc60d8183165a081c2d0487d88a6280a38dc44d0e35218e59682070b39178e2f18a36908b0bbc17a824306d5209623188a490070f1403185230b7a2f1429547db8a3230f23ecc40b07e11eee1e7894681cb298c39640338066225c072893a8f1b189c30146458bc610fc2f945ab8bd6268a1b4c06300d606d2019c033124a242c144887d052e249c2f2868912390a1e1188200806700cc48a85ab1006242c144887d052e249c4228295104a1f6c43189290c8a0a1c20a88ff047e11644688639035e179417983690a0e1f621b4c7db06d10a1e3ed890b052a16ac4018033122a18e40d78287093a08ec17985fd078e2abc3dd46458c7206bc20c8645050e127411d82f30bfa188c3c68aa700a1218e01989151216211414b8927051221f40728863123a0aac2f28a3b0f121e3c3cb898d047e185c618856711a2148c5d048b588b230223eccc09123900ce4858297124e0a5441285ab10062114144887d01ca218c52587930e621e243cb86c508a616342f2824711d222d43ed87d90d86141c10a8929055600cc0298a510416185c0f584810aee230c3af84b10316194a10ac23f06d218bc332868d05e601c40c08215002916ae072826910c50a1e31c84cf078e17f42d582f2829331a415c8149050e0ada485c0e510c609a460c88028e6b08dc176471b830612aa1bcc44d137d0396612837910fa0a2415a87db0d220a0407281cb0aff0a2412780a312890396612837910fa0a2434882b504ca2d1c0708734814b039405243798afe3094493829706f2265c39a43798e36200c612857f124e0a5c12787db0ba624a42ec88ff16261cd405089c106f2242c31b8a2b85ea0bbc15f87f89217242c48a8acb030e28aa1bcc90b0fb606041bc8915159628ae22689f580062e4a38dc57f184a249c14b8c188aff28ac3c7898d0bba1e4c39880030f121e5c2f285070bb2242c61287db0e6a24f463a823f18d6200c38d857f01822c4c4d588fe8e3717644858c25157a24a438d829f151a185c48a856717411c6e6128abd1252176448582eb05e60a5431c8825176a24522bfc7db184a31ac401823f0be21764485871b00c601ac58f8825036a26ac5d089f511fe15fc3c385628e3717644858c250fb60de438d8915104a2ddc2428c3698d7038405c8041138228740824a2b8bca2114515891c956b2ad42ee4b9d8aa62e72630c0d9069529fe05c8a7e8fa310ec3e84c258ba624a444b8c25026e23fa612cc25122a318440184150ee931861358896984b225c2528c370c1a002c6124c378ba624a2612c26b10050abe15780329833))) (q (q (ReplayFast.packedGroup 6 0x2334445829713ce1c12466c8cd04ce176442b48cd91ba233450c83fd0eee28762ee8a19919a0d6c1ac835500b6016402b8a078a162c124f2c46909920f041b04951934610544a849cb89a6142c27243fd873a0e6c1fe49bf878216fa356c6ad07e6127c20a49bb8a3a23d2483c39b0732241a4dac53b0c092336466888b065e260a4d1c26b0fee099c3ba8856933f04dc445498384ce215a4bbc41712a309ac3fb48cd86b60d641aa805b00b2015c46689511609233614b88cd1226181c1ce8399087626142534951873a244c1cc8297119a181c21d84a70e561e5c28a88ed0a3a08fc47a82ed053e2e22489c8cd052e244c3038c4508c224c2489c8cd052e181429d855b11da24cc489494b88d2181a466c63511da24cc31b85dd0f02252c39888cc92670d6c1ac835500b6016402b8932929718d44768297147e0d6c1ac835500b6016402b877f0e022c1c499c5151609218e038823b0a4216f23ebc419035e13423dacb0710c516a62f285a8841717ac105475b8bd62e020d0c0250341183e209860e885f018421746418a461d6a0d5c1ab0fad162e317858a8c77018c3da44a5894a18ea20ec4a5083906d625281b4836f12940db4479894a11e223bc4a508ed133e2528640879312941e4449f894a127a005c4cf00151336266800a8997132c00544c98992002a268c4d1001506b60d6800a836306c4005419d833a002a0cfc19f0015124e249800a88c3118400544c5898a002a22fc45f00151306260800a835f06bc00544b98972002a204c4090015103e207800a881b103400544198832002a261c4c3001512f625e800a898f131c00543c7878e002a25dc4bb00150f0e1e1800a87830f0400544b7896e002a25ac4b50015126e24d800a893b12740054497892e002a24ac4950015126624c800a877b0ef4005446788ce002a236c46d00150ee61dc800a8c5b18b4005446b88d6002a0d2c1a5001511be237800a896712cc00546398c72002a25fc4bf0015105620a800a88d311a400546338c66002a314c629001518c6318800a835306a400546378c6e002a209c413001524c6007870492370a3431a885e922f0cbc42b4609851a1822489c9ff160d241e28c830b06761bac3c085dc91f7112c58548cd88762c2a449c4f711b121061cf839b0732134c286830b16bd2086269850d0cc90ff6353896307fa171c33247ff8ba6215a3c5c777142d1d6e11f8a4c8ccb0e6c1cf84f88cb32f7c48045818756113c25843698c5e241a0fac52b0d021602099c50b065d002e00587ff026609ac44941338cca20841b4813311f61164420800b0ffe244c2a981f50f1e271421686588ccb0a54341875a826704cc1b488410aa6244a099ca19122604cc3c789c5085a002c3ff8659865e24c2327c5150d120ebe2e08c5a8703179432c400b870221041b489130aa6002c09983ae8017002c1d7878b0a0e142c28c8515119a245c020862f047e07842c081cd0bfa199403843af8c9e0eba483c7a705da06ac2fe487985121eca42fc23f0f6507d62fd836882670da42fa85e5025a21e2005c00b03ea208414a813283eb0da448d884103ea23343ed891283eb246c0fa8369108226f448941f5808224cc1b4812f0c9e217c005891b0be2106c48380c7082e0fc4086824f133e0b843d582e5051207d40098224920f241c1b485df11f611641e786c313c623cc0548369049e0a2443c8913048e137c4c14933926614124a3c40b0dd124ce1b4891b0bbe210449985f70f1e2714595891292670da421d8459100623ea327cb750c9e0da42e9891b14ce20842ef85d9120e251405480c7126525164e086510f561a845148104927b1164501493393ca23ea492c2110af124761c5838906a52466185876c91d323a428bc19b04750da61b483af0a2e0da45ba491588860a2a28bc369165e224a1b4c919052e247447d8925161a04bc09987ff122a245c576823f0b260bb41b4816f00e2021c48989310ba615ec2c188cd0bb2241c1e78516926309a442f4915922a217c13487fe924b27a448c491d932e1d6a48ac8411226152c1978a4f129e2fc2485ca0509dd183e3078a8e91ef147c29c464b81ba192a475c7ab0215195615a82810d2200345e982130ca923a636f82ed057a1eaa422c28d0f65206e289832e85071a84179411d85d60a0c08e85da9007031c3ec47f98642297c60587f28fcb14ec52e805512551f8e353896315c11f7e4f380108faf08f453447cf9422093a006c00d14551f16006890a8f8700344224215801a08522bfc00d0afd1ee60068c6a8f6b003457347b3801a3002217c00d085d1ebe0068bd68ee300343b847ab801a28722bdc00d0af5019600680648f4f00343d54655801a19523b7c00d0edd171600685c48dbf003436f4301801a0c021b6c00d06d91e660068a1e86df00341b74363801a0d8a366c00d0f311a8600686cc8d1f003435042cd801a0b322fec00d0bf914a600685288477003411d4657801a195a1b5c00d06d501c600680708bb700343fc421d843a14722ebc26910090576244815d0955173e00682d704d6198c306800b06c60db41b785cf1239175614886068b9f129420a860f06e5144629183c517310c4619085130ada1444066881b0621164e14b82f48b171614161862489e313c4474458389e2200a10ac4f104290876278821c8067) (ReplayFast.packedGroup 6 0xa0410e86248ec3067c0d880708c2b2acc30a46f184d60112359c55d0d65005e48080170c0a181c622855b0de11d2e61187fa8beb1cbc253453592060a5c61142858f92229c3d98b9f05da0bd443a881d053e06043d585e508a6292c10182bd05861e243c9885b120a1b143cb8731048e09d42ac82af00a604540f58b150962142c4614225878a0eec48185230b6e158c29a853b050a317c28282250a3a23e414f8bc112090a1629d828510ea17942fa87890f1e1e5c4e2842d0a0a147419788f9120a2fdc42d42858a6a01c41b58289050a05ac178435187820d423a3c3c700150a0e1e384c705051c6629189be8e0b17142de46f788c211b40b046f188c21dca372c6390362067c43146e18dc21d7234fc7d912fe03ca341c3051705192e197884e806700cc32542078066081a336c03315bd19a60198ac68a8b00cc2a2466780662532011c033004519960198b7c8cbf00cc34f465780662d6a17fc03305fd06160198184832700cc0c940af806602ba329c03316b919360198b168c7b00cc45b44f780662b22274c0331341116e01984e886bf00cc1af44058066116a1cfc0330c990b1e01982c6873b00cc37b439b8066194a1ccc0330cd90d6e019866880bb00cc02e43598066199a1aac0330de10cfe019865e804300cc0104327877a134218bc1e9108d08560d886a082c3228400785ce81cb23a436f405b8bfa0b0c160850b0a26055446782d314ad00fe22585f1007e0b0415d8b310d86142c430403f80b600fc072405b807e01641e781550bba1de44af89d513e100fe2258289007e058450b8a910ef2179402d882e82c3174c432403f85120a5402c83cf08962c8401f878f0f26141c28580030e62208c53682151001039631780d3847e0bb202dc95d08962dfa02cc5d30ba2217202bc16b087100fe2258b148067015c02c805b06aa0d641ad80e50066281c18b403381ca0d6c02b805b06aa0d6402c839b073a00cc46c803f11ba2d8419f8718807f1a0c069849911ea05843cf86fb01ca0d6c02b805b06aa0d6402c803e81a703941ad805700b60d541ac80590066236406988c510822c12069c5d910ae034c133888a81a7103407280d30d060d6c1ac835500b6016402b80f7064e17f447a81610f3e0cfe37d803f807e2c12193c0d30bb2215c07382690fed039e2068041035e042c17980e70bb503de1e181b10015039647289130732239407288c50a3200cc46c830b07360cec37286a70a0a00cc44940e581ca00cc46c868311e20e741cf83c111f61cac353879709ee305438240e58066236434188f101ca110c19f88c50a3a23d42ef8161064e1e8407b873111f50cfe19f88e481cb0c1407284430809039634188f10066236422580e511f51016019831d11ca034c01988d90d0623c41c5838d0b6a16fc093852111ea177c1938907118a103426883438cae132218bc68311e200cc46c898511f503de194840d0691034e34188f10066236407b80d311da0c5c31888f50bbe0584193879d131a285c282431781ee034c341888b0c7a174c4c140f78d0623c401988d911f61cac353879709ee058438240d3806623643168639133e23d2019c8e50d0623c4019839d073e03dc28c850b118a0c5c585872b0f2e034a18bc0330d0623c421d8453103203245c383f112ee222a07bc8e50d0623c41ce839f0bba1ddc4b18797007e034e60a89ba807f142c33240338d0623c41ce839f073200cc01f86310c7223d447685df12661d8201fc951111500ce07b88e50d0623c401985071266146428588ed118a0f0401f851f0b7a171424e80d2807f0c5c1e0841301ee0d0c2de85c50472125c01f888d06a50d0e18b83c1082603dc290803f06a6223421987ae807f104c07b803f068601c441081711262119c26843178782104c07b883b06920d4418b81d90a42147c0388497126107662de81d9051500ce07b88e50d0623c4019849901a723d40b0879b12ba28ec41c4033943a23b407b88e50d060e741cd88dd01a6105420984050fee00cc46240d391ba239406988c5067f286419f40d381a6268a332c4d30cc9034e50e88ed01ee1a0c472839f0736245c26984f90e961d1c381879d02c223d424e823b01a61fdc06381af021a0bcc01e85fc81a70e741cd840301a61ffa48bca1d11da03dc1968a1f0fee09a448b4a1f8782031c0d7810709a205ec22f823b0ddd287634188f111ca0e7c1cc854713fe166a410c43307dd03de472882101ee231450cc50b09a619944b18777186103de341882111ca142c26986650e8e1e740b088f5143203dc1fe83c10992002c22f89310afa18943478b9a90431a0c4788a1901ee0ff4410832d07821324005843b08be24c4377851f0d1e16d4312853b11ea177c5ed81609043231419f88e487fb0ef423384c8867f30c434187770f2e05844dd40f794321a0c1ce839b0812105420988dd0fee231419588e5006703dc61887770d4e1e5c201816101a623d4019885681ef14641ce839b07320ff441086e50e960cfc38180f69347268c4454a1991ca244e34188f111da151c499839f0732166c62987648ec31d842a68838919b132c04684c88d071a0c466888a8c1f183c3aac55b0c051a0e34189128e0b174447a468394321fdc466888b052e0d6c1ac835500b6016402b83990e0a265c34188d90eaa0de431f8a1c9433)) (q (ReplayFast.packedGroup 6 0x13e43f980770676059c107813f0b222b6a009c9230026241402084a10832104448883cf0286142c034802d0cfe17741c3882b0ef21e0444e844d12be282c398818d07c212c418283a9069a148c41089351095050e197886908ca050c415446594ce19ea0a1c32f10d2050c496884b0082106c3df84a10832004c4828923089a1194497855310321e3c0018a6f060a1ffa0a1c4a10832004c48289230a2a293c0a1867f0ef220ac4ae844d0bf6119449744a18082128400987b908360cbc01c88690a060784126816d0bb619ea3dcc7b90082296401647b9894209343dc41438286248a40cc44d0bf51ece29183c106a519fe009890512461ecc33f892f075e2aaa3ffc013120a104448883cf083201042268a830152119449785fb04ce1e2444e86a70f561c9c0828b51019a01c4200831f0a211fde086863b00e11efe0e689ac8f730104208810901c61c9a3d9c9231096154c497867f85361282334c013120a248c18585190cd21de4505867f125e128414d884b10561b7c29d854b125a195421d844d0e9718cc30146df8a320c2c277467f8ef225745058013120a248c28c830b173a212a334cc31124519564af8a0b07c22a141f445a992be282c58e458389ca02cc05682fe8027212c39389231182004c15c87750bb2227420a841712220cbc46b850b09a60c8461887770ef21dfc353896314161c0452989d109f210b41f3820f0aaa149c1c5c2c705f9004e434867b0942031c491829705120a544978883105617942bd88d70082031c49184a1052e24bc14a882b0512220c2f2857b11ae105c1f9872712fe0e2c4d880df021a176c0d787ab05d211e449b868916d6141c49680130b6d15ee1988519180e24dc20a446589420a5c33d43878e4e0ae605c80e1128908962348602839317142dd40eb88ca2b3206dc5df0bba1b0c49b877708760f1c3cb8b010999026e14486df17a60e1c11d4017857e03ac1324015802a005c2c1888e802f20f447e82b9002a005c11287fb088608fc197887910b621d404d851d1209026e2f282470aa616341558a3b0b521e2435d86c50f2e082c06e82730b5615643ad81eb0ace15dc2de87590cfe1a940e48bbf0136036c3ed848510ad0896134857a802f005415c89030b06223c14b8017044a0054142858384ce15ee197885a850b14d44474225857200542218903047e0a5c112859305da018c0308087011a23942bd85bd024e0b520dec3770cd1005e2c6801681cb067c24d800a802b00543fd80e504d227ca072c0150ff6039446482b903ea06f4134885a844b240c14b859314d60bb40b781b483eb09042c141bd920a00543fd88fd0a1617743bc895d0caa0ae447e883d047e1a8417682971476240a00ac01503ea206200ac85b189e07d448280e511920ae400a81bd11fa20f411f86410a6a17c41698585044907d607a88fd0a16134c41e8045111e283429a401581ea039446482b9002a2414022888f0a46010411f86410b7a1da400987b905a5005600a80e511920ae40fa823f1116223a0fac0410a4601ac0f085d305a5005607288c911fa142c26982b90a4601042e280150b7a078403885670382259c0fa41bd81ea039446482b9078206f44478045120a0a140ce81ad00e200562918014850b0ae407288c90782106447e850b09a620f4268843b050a154c50485fa850b03d40de888f008a241415c80e511920f0420c800b09a210cc481846d0f7e1dca10ac2130a7106f615c80e5119210641e081af09a2002c2198523047e1bba072c2b901ca23e410a888f047e06f429a8879050a103c0d782f3053e23f4285874b099610ec58a474b88fa126455a8904850b0ae410a888f037a14d411f887910ea179441e88fd0a160a1449b8295103906f60de87f710b5085651c81bd81ca176447c40e5837a20640de80e5042a1956135888e842b06f447e883d11561f6c15c8903052e1b7c10a87c881cb0ae447e883d0ff6011444780e5052e1f6c48141bd91fa20f442d81bd120a1bc444782690ff61f6c29a41bd864219540de465f861a13aa32ac85b11fa142c15c883d04ce09a412d888f0ff608fc29a836910f2154c14a8875103a179449b81af05e617f41e381ab00a210b41ca8737108216ea0dec8fd0a1606f215cc65f10ea195442d874b11ba24143ff88d90572176c3d987f691cb240c03781490c8d236646c82ec91bb216c3a58a39111e00a415d821d05da05dc2ed474b8512313a32cc28905761f2232ac65f10ea196432a874a91b30bbc1c385da8cb3197c43a88fd05220a24481865912020cbc5fa8818918b0b84126810c8e97223c37888188cbf197c47e874b116f223c3788a1a9117099c4f9474b92020a5c54e89028cbf23f432f874b0f92222c453c2c50bfa176c0d882f491171f24449885b111614d43fb48938d4206c4006488b920224142f5868890c7044c08a86668f930bb4177819f0bb51d2e447826b0e95197e611865e8edf0b142ed465f8cbe20743fd826b111e09a43b7885a8cbf1fec1358187111e04bc48088fd0a2a20f43e488a70bba1ddc3bc87810efe1e5c4ae87310e0223fc481865f120a1a5e34b8055188a15841b884768cbf250c2a58ad115c62ebc31e82310cbe07ac274485787822322420c56716ad20e650b832e904310b419748198ba624123ffc6f1111d1fde13487fa843b) (ReplayFast.packedGroup 6 0x95413d8beb18d202a405189c317462a0a13dc86b10fe034e31a80d284ab09ec22684ab094e0f8c2cc8597015204e41008c69105d086628384850d4e1e5c03c83ff0806035c2e1831f1646159c14581d117d631a414080a306de0862103c6910955064e24287770d4e318c1fc82fb0f021cc43cb8207017e28945298b1900db15ac596885300da129c2288192840f12143bb86a718c60fe417d877f0e021e043988797040e064c5b141bd890a318c1fc82fb00fa0ac415985c30cae28941c187708323117425541198c1a09441fc802c81af21d43f681d1018e265c3dc407d80fa0464134826701ae177c2f581bd0bba1ddc3cb85eb0bbe0a1440c899703220746148829710d506f62858155112a2484400891b10f5035e03e811904d2099c34a87a30f361e7463386bf141626342ee850b1002142c467850b0082055447e88950c82031c20b89b103821ccc1f980cd132e0c145df828915f501f603e811904d2099c242860d04a2035c2ee87770d4e1e5c1f28bf7151a12b462488811136201c46a864105120b4c0e88aa281af01f4134826701ae177c0c840d7879e046424286950f361e8438180791882095427986f480fb099c1348857052e0f3c08c848507f2035c383872b0eee177450b85130a160a4c3cd87a10e060bec03c8c4104aa13cc26c86f50bd617a413d844d07c2129c255807d03790a4e14b83cf090a2fdc34a861b04f617a42f3857509ea113438d871707c212ac03e83771609035e133826910ae0a5c1e78119090a0fe43538797178e0bec631807918822fdc30d80d704f615d427a844d0bba1de43c0895f0e620f8425384ab00fa0ddc32b411984ce09a418e85df02320646149889a82330c742f5811906760f3c1338269090a215c14b827b089a0dd447185dd0ef2257c1f1819112910dd614b823f0c6a164c17686470c0a06042558149167a1cb218ec11906760f3c1338269090a1a545e3879b0f421c1c39587770e06177403c8c4104aa1bd42978375063a215a297c3cf16821b4c18a4375889623546188920863b0a5c471823f0c6a164c0c084af09560cdc22687f5173e205a08cc26704d20cec42b833107b612141fc841b02321a9c3cb8bc705f631045fb861b0bd2179c149831f064a159c14b86db051609ec163844d06ea093c05481d515060c741a68003075217d208cc26704d20cec42b8331079e12141fc87070e561ddc2ee811905261a543cd87a10e060bec03c8c4104aa0c9437a86db0db21b5c18a843d089611241aa84d512410a4e2ef85eb100e22043a9828913cd0466383826704d20cec42b83cf052e04642f5827b089a27541f1427b85261f9c2a487ec8233099c134833b10ae0a5c3bb85dd0e561c1c19883cf090a0fe434a87a30f361e84364870305f601e462080d701aa095419286f50db61b5c4f68315087a112422682c7023214bc26a827b0526200218ac3e307c2129c26f83770629215e1e784850f6e22143f78c4b0aca226c57a8291089a20c443585eb048e2fdc5e38b8f0f461c1c0c586c907c602cc01948418082105c08647718a362614578433b8ee209a41338819132e0cec3f788010fd20a5c5e08806867703044cb82670c1a210444a88311782226c148886b0bd6091c5fb87a30f3a1b244c682750bba293c618810f0a0e226419d8888908303044cb84850c1a2f3414482971082248444085eb048e2fdc3d1879d0d92263413a85dd149e30c408785071256235419dc0a70082105c06f833a908329443cd895d149209145878553104520663fd888f0a6a20f45e088fc8ee3099c13482850f361e744ae898d0bba1fdc3b48663018e1c943a987330bbe1dc42a989748fef1d3c2f887ff0fee198c180873307e6146420b871e8fff14d43fd428597ee2a343a987b90fee0a143fd47f7818e198a3dccc6910dd1df640088fd0186265c3b8473d83d6079427446ef853624aa348c07d094d19fe31c81af05e50df6242837c8cf71f9c20a87748cd317ac2ee87770f2e1a5440f81e90a090e9e2e9882b08ca17743bf87010cd21ddc4b186a705da18d441385d9065e207c03a848503820e9c03c4669844e08fc413880b0a9616742b6832e88cb18dc2324085847e021431c82ec8b2317743c087310eee1e5c4c685df05ae2aac2258bfb0aa6277454940858c72224a041c08501060d322bfc7ab0219140e28c86c2870f14042dc433b8f7e1fda09fc0c10f5e0fd42098318802704fc0098a44827f2274616889d070e24bc19d813f056a0a24009869111a22d1c0e5857e870f20ac44e813f002620241c3890512460cbc2c88503113a0a5c1e78a6d0e1a257c4b087791276285c5754591852e1df4232c8930f910cee44e882b027e140c4418591125a119431c884b0676179433488d7047e04fc0098809181a24145fc824d1246301c28c82830cf61e1c18c83f50e7a2082141c639050519ee2df85bb0886159c1908b4f185519a631c823f0be204fc00988090a460cbc1e087190b7a14ec29984f105da09342ec856312221e1c60689048b23212c47f878f131a20e409f44658bca1192281c5d912211286289893688cb04fc19789370a16248a1c3c29717f10cee2a9892282cf0f04377414388d60fc209fc869002609a44044013802619a446b40778642134c18587770ef21e04353896314161bac1f28a5f13a2))))) (q (q (q (ReplayFast.packedGroup 6 0x17642e9800481f7285c4fc83e6800b001440f8911074620fc484890f01c3154c51d878f138a2082002c0e91122244407a80451212031c3ba8417082a1d24465818d107e03840538519000a0cbc08785dd10ee1ddc3c187790bd60a8436286d1141609dc16e81f70859001619b8271000a1054084810700760a02002c005021200ec07d8748800b001440f85d3122209bc20b88cb065e19f448785df09410016002874881f7029c090827100e102ee38f80e91112260407a80bb0ba6235c02285d90eea232c08184150bba1b3c3bb8a9710e102ee074888901ea02ec02280fa81771c7c07080e90176029c082810902d610544cb8147036e174c31d40fb8ba6235a074c14d03aa03ec07f80e901c20334020832f06021d2438f8513064217743bb86a714be0fcc3b4414d8572072c0a6832f16762814399877b117e190438f4219942e152c62641cb84c6097c10c81cb0f56074c12682ea829b053414182b90ed10a0e141841506ea0cec19785d90e920bec11f80110ba60b9a17dc375050610540f081c106760cbc2ec87490e3e0c5406682190ba60bea141c37506760cbc2ec876b0f560a0c5d380cd0bb6078438f874903820c521bac33b082e1e620a6c14d06ea100e20b877486eb0534291890111fa0cbc5278779141610b42a5883c8623282c3bc8a4e83d306bc03e414d83ae0dd41888769065e03842ec89c104ca174c47c87ab053e0ad4482810b10ea22ac2f5814d03d22402188c33b0622174c3934311867617641ba87490c1a0cec19785d903ae07741be81af082a2e9c1b684a308060044188878a880706bc33f86390e8e1a821f2caaf09a10df6455832e86f70c242aa8ac486ef06bc20a810c86eb232438f833b81c202ec10c4283938223aa10cc9c10f5604120a6c6a1047a27043d581d5020a021431c828314d2053410c41d583aa00ec3508264866f02ec3a4421980a20e4c10c432580821064085431d8bba2acc4e742e785ce1c9a18ac3210a261f8c62b42fb8bb202ec3a4871f11561c9a178c459131d0ac62ee894f110d0a4e27e834e850b06b4140c19d00e109ee1e1807084b3133426583c1083d054e06182ef05ea054c0ba823a84a7104c1e084d084330d941de84cd02fa128a036c06d031f09a43f3406d80da099c408411d882a11a44bf406d80da035e14b89e70ecd01b6032882904ce01b405c876680db20440d7807d00da205a03ec41914e501b640587db1045019606b807d05660aac152829f090a183408e806d0326063c1e7826904a6096403c87150d4e1cac3bb85dd04320194403421992be177c22586f5040e12ac34c831480cb226c44080651051063e036807d05560a9410c8269031d08660c98219134a207210ccb7912f221d20c7c7fb0fda28543f3406d81ae01f415582a5053e1214306825900da113403c85650d4e226c440872b0512236425584a5030230ea036c26900fa0964129811d01ae0ac415982ab054a01b444d888112060a2410c406d890a177c229806d0e561cb439786a70f2e25744c68403182a17cc2ee85270b1e13d419286e10aed01b622985df090a081c253818f0d4e1e5c5728c6307fe100c60a835907aa02fc37e806d09ea0edc2ee837b153d063e3c48a86823b063c2b2811d04f5063e0c780d700fa0aac152829f090a226c440828904f611343b8892b04b201e461d86a703022b5a08ec18f01ae01f4155811d1102177c229850310f504760c780d700fa0a9424282891136177c2298a49126e1e243c98259023909ee0c780d700fa0a9414f84850c1a08644478903002a129461d818111fa25cc31f8c308433093c0638269115d063e06b807d05560a940c98219031e20a441185190b22207412ac9970ecd063e03e82ab054a064c0c78a15132e21ba0c7c21900fa063c15582a503260a7c61d81a301ae09a43fd8565100d086603e82a5102201f415582a510d6035c44d8a150aca223a0dec269100d063e03e82ab054a064c06b829f031e08645a1851b076217743bb87810efe1a9c3cb87310e022c8c2d0859b06fa06f210cc60d094a226446c887e831f183406b84a500fa0aac0c7887f0c1a035c252818f00fa0a9444c82ab03260a7c46c418f80fa184415582a50326146c3b8856b0bba1ddc3c0877f0d4e1e5c3988701031d064e0c982891719064e592886a831f12145b1818100fa0aac152829f031e0bbc435418f80fa0a9414f818f11b220420c7c48516c6318c1fc82fb0a36035c03e82a5053e063c46c889a831f10ec03e82b10566112c21f844f0dda0df40c7863d0a8e1df2032c1a300c90476353873108060cdc2534119846e1eaa032c06505d608fc25240d7890a01f414f82a5055609a406b85dd0f021cc40c98219023207446254119890a01f414f82a50556046413480d70bba1e0439887770d4e064c10c877912be0ac408e81d104f50476242828d1236047412a8207079e0f8454a8a24823b246c146811d104e113412ac7cf120104760d1811c84331fbc3f68805051a18d411f82f103022ab20c9c0d70bba1dfc38087810e6209a408c807d05620acc15582a5090a18342c6819306fa081c1da843b095e168c0c5853b043221ac2678ab71021086629d86090a76225c40740d784d2046403e82ab054a0a7c242825904321abc383872b04aa035c5f58c6901461fda12ac1d1079e) (q (ReplayFast.packedGroup 6 0x177c1af880b00ca292441f87890f2e22cc282402982ca20c401482fb0fd2269417483a280530594418814f105a00a42fe82c301de0594418814f105a0c5c063803d0afd03be20b8316805317440b28831005210bc0bb81ef0b0e1d8429b821d08d614741b8838f08261014424814f0c3a03dc038827b018e0304077817f02560a2453e427b8506210a0f7c42f005205dc10e843b08261014424814f105a189424e84b703de01c418b80c7141d07be29c851d03de20bc2f28a90843b104c3d7417788260594418817706ca125422f83f1027e132c31284390192067c294812505120bb20bbc41302ca20c441a888d08ce0ee413d83f7072e018c064804c80531014424858d02ca20c428e8a170ef225741bf8a4b105e0a24014821d086e05dc24f437f87b60594418837f101510be2c6855f080b0594418814f105a0f9e4c8831684f71d8426584d1093a09ea1f2c40907e10e8e0638840871f1454421437f970e20f21afc12f161e2b0a173c28915850a4e5e6830082cb053c133882c825b200c41f814f105a031c0b2812d1095059606388430a3217743bc8a0b0a3a134c1fa830509d5020e0638082825b0194041c41507e1007e0a7882d05260b9c00f80a9025a007c05887e908b20b5c4178a33162a1e243538082803f053c416801f02ca112c4f787150ef2177413482670fd2020e418850707b6210c28a85190a16211c41b80410f7e1c943d580b916a2041403880cd01c60f14217883f071e298404142eb8bb6076c5a84165803e0594423864f108505960b2884b05d604dc41842eb82ca212c2ef801f029e20b4419823f0c720bac17982f5053e0a2458782450bc60bc441784590f121e3c3cd82470ab216ac4ec86c30d8a000c2b383cf0a0e014c3ad83e90b7a14b424783c10e4620dc18382c685d7053c1af882c82cb053c41682eb02ca0d7e0d7831784d21fa20b2c2eb047e059441f83cf0c5a007c17982f505762c3c601882e85d7053c149882c82cb053c41681650527099c41841658c5a12640a7882d047e162c3b0826905e61fa42fe840f078e05320a9c1a50c72054a00fc01f0a8e210a00fc01f0a82210a00fc1650bbe211c17d87e90a76053c416883304ce20c44ee801f0c7206bc1ba887905ea20dc4178b0f0bc628cc22c878f0d86000c28c82eb06bd007e0a7882d02ca0bec3f488330f5a019441f8bcf003e0bac61f89f106aa0d7c182830b062613841e986d909c620dc32483230bba0d3c0e188e082cb211c17d87e9029e20b442581650526000c3c78267106227743178879114a20ba149c16508960bec3f488330f5a007c1758c3f13e22a0c1aa835f060a0c2c18984e309c20f4c41f86d9106e177432483230eee258c149814f105a070c28241659096211c31682fb0fd214ec0a7882d04ce20c44ee8659035e0dd4179882f0bfa091c2f283c70b7e053442181650886103c3b6883e85f7053c134882c85d71154577414f862e20dc0a782818a32210a0a7c28105d60c5c41b82fb029e17743bc8a0b010a1194421884710920c2c6234281829e0a0418b82fb029e2c3c1448297105e21240b289b885d70bac18b8837065e1764455883e862f053c14082fb0bb220fc1e78317029e174c425899b05cd0c5e2ec837f0fd20c5c3bc83a305f620fc1e7814f161e0a5c144884913a620ba1d1c3a3029e0e0c5588846862f20fc1bf87e9029e282c1f383e5062e0e0c423840505de18dc424884309da0cba202c14f0362067c55f88de862f053c14f82c1056a212c41785eb03aa021418b43e792be0bec0a78b0f052e26ac42443e586fe0f921c1c63905de0e0c17643e5829e0f94232884887cb257c41f87e905f626ac4058b1f029d0e0e0cf823a86ff03a40a742fb907a053c16b8ac3052e0a24424882f0bca0dfc3bc895d05f60e0c4ee42fb86fe1de44ae814f107a2b0c14b8849051220bc2f282fb108e0e0e4d9884285f7053c41e8ac3052e2124144882f0bca0dfc3bc895d0bee10ec5c3880b1496282c17d832f01d209bc03589c10bb203b44218c05060a28821bfc32f0706177217dc14f107a2e1c40582c1056a1a84425882f05f60dfc1d1c14f0bba0e8c40d8836874707541c1c50b10850dfe14f85eb0eee1e5c30c847d0c2e1de44ae807310661eb414b82e105c6212412285f71496149c21d8383099a23341e38409108e20fc5718a9883ab073c20d81d486eb18e438c43618c5e162c3b084cc86a3134c2b68b6f09ca0ccc2cd433788120fba18ac4f909fa083c0e3414f9062053c18a42fb958620f20a7c831029e212419b883705f60bac42185df107a031c2ec883f049e20cc28c8c310d861ddc3bc8797141625741bf85e106a229d441782a115822944245840486a3031c2ef857a829f20c417d883d066e20dc2e9884b065e176441f8315018e22ac0a7433b908e189c47388250c090cde41882fb107a100c18ac26b0fd10bee418813705d7174c42542e7961e2c6a15cc46306c10a0e2a389a6850303a43f442778092011c138c247006509be31c876105e5098e35082e303e9097e25f84c105e507de0c386871491075615f86a10bb62952090c5230241072e24a84610999053e20a811d08d20c041fb414d835a00ec048810d07ca053c2684121808210641a8410f8a1a01de03b8c308207045408884e881ff17242e08274800b) (ReplayFast.packedGroup 6 0x15418a81ef0ab615f432185b70daa12d410a80710c4a0b1416782f8862b1d2c2ae855b12e2125418a836106671fbc1338a64862b15742ad8971092a18cc1e385a70c4a174c2fe82f985f21faa02ac63300aa1d5402a86330ba6291c3c687eb12e216bc133849506c21fba186c3bd0391015653281ef0ab6015417cc2670fdd07be230846d12e102560f7809505cf22bc12741ef85ce201c150860d03de2002174c55b0aba0582173c2e7003d0a8600f82a1100e0b9e13387eb01c22002150c8010542142c2ee877f0e020b9c402856d054e007a173c50b0bba1de450580950c661a0411242a1865e1a4a0f7c80904ce1fac0f782910fda0a8413387eb0eee1e5c4e789948413168c104859a83230f040c842dd8c2a17720cac3990d3606520a9c43b08b2208c14a815285b3103c374409d80ca0aac12385e5150e1b0c3c487930a26146c36287970e62037413982750eb619dc30b820b03d610a42bb85810eb21d5c3af84dd13da0e6c4bd818b12b2027433a42c787821f5a152c4df14dd08b615585fb0f121e5436286b504ee0802114c26b100108464a184e8841f15342ce420d8a362a6c4fc8a5a83f706bc31882f2837701a409041b9878218b42644191850a002a029c2470556014a0c2cc39040e0d6a068c0d10f69053e0a787ab05861cd20b4c54b003d058e269830b061e02ba09ec13d105217943448822827b208c09e80d781ae20320a7c2ef0ede0bd206bc26901ae1f9a09ec51505ae2bd43b385d308ca265c415881d074e145414f8668814b0ad405240fb8d4e0f544bd842b18c9029614880a4816f150c2aa82c68103146432f40098a3203ec2ee87770ef21e044b18a0b0e620c5c17c8309029e06340408229045a002409e80b706ba0a9419982e6816f134c28c8027016d04f626985190bba1ddc4b1802706120be43c087310ef2282c2558441016f0d7c2744009829e063428c85dd0f021cc4004844115e5002628c85dd0f06053c1358267010208a40c68317061a0c2418582f90f021cc43bc8a0b0cc21ddc4b184d302d213e427d8333095e058c1af82c706aa1a8c33c81c7001202dc09e842c82d314642ee814f010208a40c6831706120be43c087310ef2282c07d8169066612bc244835f071505a607d85190bba1de44ae831705f20c2404082290322053c0b4826b04ce282c3bb87970d4e1b141af82c70eae15e41578c17008a061400288070fda22bc63441858372219a0b4c2d90103053c0c685190bba1e0c368831709a61ddc4b180270f021cc407d82dd0422061445689d109f60ccc19a81bb095e02040b48613041d06e63f58a351099061628c84d30bba1ddc4b1814f031a1e0c36882dd0422099c18b830905f2009c3c087310ef2282c35a80fb085a150c17482c70d461d5c10681b903f6011c274866502d22494257833309f1053e0c2831706160c1428c85dd0ef22574505814f0aa61ac2152c33b09610a8e2408b52829f099c13582fb000a201c3fd814f0fcd06ee28c85dd0f021cc41bf835d09a61ddc4b18027071e1a941518adb0c26184415284ab095e1094199897b115a06ec18a42a38a3217743c087310eee258c2698483054612ac2578427084a0ccc4bd81bb11590e3e3ac84f70af10dfe60e83b30677108c25742a382d20a8c25783330629083e1cd84908323154c51d86450bc20e2a0c2c5190bba1de45058b2b0a3217743bb896313a2134c19084f9041e1a9c529831706120c2c17c80270f021cc43bc8a0b067608b42168543073e0e7423f8721030a064219dc5190bba1ddc4b189d109a60c8427c820f0d4e294c18b830906160be401387810e621de450587830da203ec19d835f8a8610b219dc2c7073e0e743ab8721030a15e422e82dd183a199218bc4d30a32284a188c43d07c10bee5f488668423084423a420d841a071a174c4410a3217743c08731183a134c3bb89630ef2282c07d818d096212ac17482f909d50ba62aa854309a61464173833309d50b9e2698027115a13e4107866f0af22b6c3ab8483058d0ace2f5827501ba218a149c3d1088a0f82141c30b07d20a063868961117d023e04783c883d322542ff801f16b207a42a5851507ea0c14485427b940a208210ec54b062220820f4c89915d607a431941ef826617720f4c1e9109e04cc2ee894f03d2213c1978b7b144507a603288910fb205fe13487ee82ef069403e416584620efa0a7c473169904b62b683230dc61b6409683cd0b3a01fc1d6839b0566194a096c53f0a9e2c9c5a98354825704ac447829914d504ae0968473025504b614d8be282570a4c5a64119847a0daa07bc1190f8900a60e68a4c803f00a441e80f7003e212207bc14f105a09a40b28831052e2d9a014c1651062053c416802907ce2122014c029106e04ac41785e505f61fa4096843b01ed04ae0b282e7106103de14086c281df1054374402982ca20c401482fb0fd2031c0f4402981de00a441f8ac302ca20c40a7882d161e0a5c1448849105e292c3c789c504d21fa406383f3060a14145108842805300a442381651062053c4168065109603dc4248ac3161e0a2441785e5126e09a43f483a30c82210c3d5850b039903de0b28831052e0cea077c14f01de20b201ec28911b100a60a7882d062e059441880c703d2053c41680291096059441889a5051220bc15589911092))) (q (q (ReplayFast.packedGroup 6 0x142c41140a1807e1f9c41580a101af209c3d3851706d10286415805b014a20a42258a170ef227544f7403f9056016c052882904d200fa02dc287031e016c413863101420d8202dc0a5105207ec15d82c1101e20342f2801f048e016c41180d70bb907ee0fd82878ba620320fdc23f03f6063a06bc77912ba282c3bb850b09a6154c272897b07ba17e2052c0d7014a209c11f863510460b5c57a86470ba60bb421d86a10e160a1c40b40a5814a0d8609e880e814b029406b435f832609521aec3ef06320d941de83fd166e13421abc36b03621f0a1a5c28910bd0cfe56a892285d7001442e42e585a60782152c52b17c21442132c7a50f6203a43db409981321a72116c3ed16d102be182830b1112010420c87b3045a02a41328891012e0044284830f062610ec26988850f6e17743bb877912c6257c1f180af0386174403a889c84cb004428487d0845b0c1418588890832010403e84c3069507be1e980ad07c506564fa8a8282c7213c13587ea829f0c4c0b14143801e09ac3314119818e22ba070c229112901ee1c6839107dd004603d880500220cbc5d5407b802201ec44c832f12f9032e28c830b0e1101ee03d82890fbd0286144887902322362008c011100a0284495807b0fbe0a2400f889904ce21942e9814f1259028603d82910fbd00460aa891f014224ac03d80e1104e09ac134889910ca0a2400889970bb2007c480890d14ba0ebc5e840a180f609ac44c80a5175501ee03d80a1028621fc07088270f9e0cfc495801f0bca114c525878f138a032c402891f14ba140c21688d30746106c3d582e50051032e43f80e1104e01ec0508143067e24ac525878f131a09a443281230bb901ee03d8865065e050c03d88650ba624b406589e91256007c0a7c9bd123d032e50880a080f702840a7814301420cfc495891f10fe1794070882700f6234c2bd85d680f702840a1833f1256007c52e891f10fe179412382d701c2209c45c87dd08261ebc21d85f90f121e543c786c50f2e19844e2842d0a3a24b415580cb04ee08b43ad820b04d2051403d8194829f031c2eb40cb8142050c0548269100a105456c83768157103c26540a18142175c065814310fe02ac49585e5029e02e4008414f815624ac0d7890100fa007c46980e1104e247c47188b48197032c0a7851d1259053e050887f1202038441380cb028622e43ee814f149624ac05585d6829f113412387890f261b143cb8af90e62014c105875b0ab214b42bb88c30ebe12c40c5839a819721fc050814f125a17ac480814304d220140aa80ab0195053e0a1887f01c2209c0a781ef125617940aa893683df18ac14b8696829f02840a785d6830b0a5c0f7414f830a050c3188297029d0616495887f0bca050c0508247003e24040c285d112190616070882708b20f3c48f87e509a61be2050ca7b12022194091891f014207042e984d301c2209c43f814301d22014058892d0bd6032c14b8465089a061c2ee870b0eee1de43c0896312be1cc427d84fd0dba12ac2b98b26819703840c2882681430384413887f1202050c43280e90246174c49685eb0142032c0c240a190fe050c2e9892d0bd603a440280e1104e176448683cf0142274c49540a193d20a5c050846504ca11340c3848517d90616494892a828722640a1835d12fa247c0c28775082e234c00f8009065d050e1ae88990286061613588048287226420a877512f903860708805030a09ac44c40e181860d5c070889901d221940d18143052a007c008891f14ba265c175890111de2e7c152807d03de234c3ed892c854b17c422584a50e160aec469887f082217941238953121a2aac4ed878f054a0f7a070c97d06ae007c48f85d301c224b20a1c91f06be050c3ef829506b90d7e1af890107e60fc456c83eb02961f3a1afc35f021a010447188d30616007c1ab844b0aa617745b68bb686bf0f6c0d1835d91321bc449685d312f90d5e37787de81570a5c3ef409f8496044c05583d7013e1c74200433f852e1f3a188c00b05bb132c1c483ca830b0a54246415f83d607fa098cc2700e903de07b8844822f0c041f94097800a213a00dc3d1090217a41ab82dd0bba15c43bb87790f021e5c0af895f0e6205740c28ad306222eb410384ab067e1b5c4f6801b0262025c3248a89022d0cee44d885904490cd606383e48667042c050810c86470f0420c863308d2031c12984c916aa067425142a388c212540dc423384d60f8c0588af483df18c40f7412d89a615b43bb877f12c61e5c3808b6f0ade0a8c191812d0dc61b6435c866d0b3616741da823285cf0a5c1734095812a1fba150c3ab06f50a1e31a81f5065d098e0b4880904c60a5c1994263866a05a440481ef0fde174c49f41ef914e1f220b4c2a10fde0a5c232833505421fbc14b880104c620143f587c9053e0cec21d846f08d207bc3f387fb0a4a18140b4801f02921fb412385eb0f4a1fc41ae87370e82271414387970d6a0c3c0258617040216541c2435d8a2a1e943f884ef06260c3c1598c530d8d0cee150833a850f091c39b87410d8a1e5c35a82750eb6082c13b8115050e231a1adc51505610cee19a86470fdd0cd6314863710120a843f743158786107a17cc3c1065a1b92131c05510120a843f782f90c66191a0eac26303a90be60f7855b00aa202415087ef059f18cc4ab40558c66) (ReplayFast.packedGroup 6 0x484034813c82571edc4428519025504f622183c1024201042de850103c104ee1e789f707c202cc09d815f0ccd04ae1e7830b09de1d0439f86b512d627dc26b83e1016602b409d81ff010f079c0f5866680af18cc01a846100ae180c2d984cd092e171202bc633006a118402b85c502e213242d9860280af00d423084b900ae171201ac055002618cc04382e9044a00d2026c06b036500d602a8013010e00d4319812b02c20ef402684430b7d013602a8013010e04ac0b086f70c661bc40a382630c160a6c1de82410472013409e839708320c6a0a3c087006a050e1978bb8827b0ef41a18326825718cc01a8605088618cc01a851f11ee16dc109829103e100d63198035025611a4307412b8c6600d41e080550026021c2c686f110b204f402a80130c66005437887b7110a01fc269850b003e149430186050876074457a81430256224420680b10c661814301843b0782015400987190a4617142da81590ace126c06c800b063e060427c874d0e8a1b24330895f028a08cc2b4804b008e01242e582b3055a13a2095c0b10bd61edc44284d3079e2a0c383870d12f62584125824914460f3c2f5830f062604ac06b414384c606ec31984190e3208e42e2849b032104f62918216806b015400980870c6600d40b086f7148d00d602a80130c6614942ad822500fe005437888850f6e222400f86030c0a10ec0e88af5061a02c4131813d012e22fc39b87410e7e271436286b5006904f61e7898a8257218c245843080ff0aa444a4035848e0aac13b812b061617ac100803504e20acc03f8457070900d618580b30cb60a0c01a8457011104ae18585eb0aaa0acc04480b3006a196a081c1af05e9035e185830f0626116a045c4d50a86139a044c27304ea07940814087859e0154009808702d209a44e382970109021e0d78633052e30ca02cc469082a0dca02ac18500aa0164236878c80b304f402c805501ae228428e808702860d9a043c12b0ee5016602a84610f19015602a813d0c6615740438215114212544f281b90992223c44483a900b2022a043c55d00aa04f43198267028e06b424a846105720224264808b010e00520d6c00f17c9051e09e82a30287003c0a183030241021e1d480598ba6016202ac13d0b1a015424a80870aba21640a18419082a0d9c359812b0a39021e02a84b30f190156319808707520f0425e85d300aa1054044808b002a0166319851d0c3e180c02c853b0642051c43082671129051e269850d13bd04ae1d28964811718942d3860280ab01545dc85d1010e0ef409e81430c6612f4263825901ae28bc2d3862502ea252c56681ac810f04f4319812b0c4a174c2c28147010e01c404584c1050a05ac52384390285022e319813d099a072c1664087825618cc3128147027a021c26681cb08de11b40a1824100a229a2043c12b0c6618942c285d30a3a130404580870c06169417241ad852204fc09241478b0a174c319813d042a213c266828504d20152095c633027a17c42c6812b03e6085426681ad0d1e09fc447833b04fa051a13fc05504fe0b241b4427f87b618cc28e895b0bb201a4152841e83e704ac0318633027a09ac13181ad099a072c237846d028e003c14881f314f909f64a5827f145d051e2e9895a825704f4319827d002a252c23480d7082a13342ae816f0366051c0958a2f02850b36236826714e109f6319851d04fa09ac131841901120b3444f42d184ce218213ec2cd0c66147409e884f112a0854266868f0ba2187c2dd88910a7609a413184191112096e3fc825b11450856230846d114104f6319857d0ab60d84301813d097a085209ec57d0c660d84312827d027a17f213ec6330ab615f41b086250c0a14e413e821b0ba6035c345800b0782005404482d10ba61f4c28e42d184ce0d84319857d0c4a156c302853904fa086c2e9868b00160f041bb808901ae005416881790c0610ec28e8a8106190dde2e9805506d309a40b143618ab615f41b442158c66156c2dd82150c4a181429c827d03e10c36141889480b318cc2e8830d0c4a016444885fd03620f1c12184cd0b76156c1b0430d892a127431985d106ee236c2ae830c86ef156c1b4c78d0ab618cc24e84b503910166133805886c3118423688da8193032401f4349860a154c4e541f786421f8a06cc0d90691008601081f686bf1d643ae86490dfe02cc541848e86af08ec33f4339853600fc2268bfc85e31134178872d0ef212c42ee833907d10b1e28e8012850f134c19741a5834a00fa12ac03b066630ba062c0c5007d07ee235803e835306a401f413d83621d1a036c63906ae0e0a01fc01f007e207403682d704aa0d7c57a882903f61f9c063813d104e208c2a989530f1e27144c68c31102e19044208b330f560c1451081cc827b01b416b803f103a04f41af41fb84d2203403682d7007e207412a8af510520d7c00f8823065e063e2a9850b070101b64088823003e063c0368009102e00fc40e826b04ce1f9c201880c831f2044133880d007e2074135867a81af18a4112406d80da2042050ca0b0e8501b61978738807f0284406803f0a3a1414415806d103d02962f6878481430cbc01fc03f102204dc4158267050d016e31c82c6807f0294414803f003e26f4411403f814a20a4415805b089600fc3f3801f031e02842a680d6831f0b5c0c985e50d86)) (q (ReplayFast.packedGroup 6 0x112027c19d098a011626187048077005c22181fb01be18e40d684bf098a015404a803b008201f4116804e8077015404a804506de00ec19940df83f60dc42218017072214ec01a82c703b216cc26183c7097a0f0402282f506de0a545f9847a808b015404a836f0172041c06f80e300e20cac02241d9888600d42de823f0472171402a8095050a0984005817b09360c94085832b03b1098602a80950876105420c807f0de2226c4448519140507ee01a83910ac5074e21d8a0282cf09f40094017872200d42b182e9010a0e4401a8371002e11ec14a401785d202142998371047e18e4036824d06de005c2d784bd02cd005e0fd823f0c72074c2de80170a4604a460380a704c2097a174c2e90a7603840ebcc5f065d074e0eb81d30b790ba617482f10ee90ba6074843b116e0cbc00283f901d214ec01a806902420ba2178c0e90a7610ec01a8415083222dc19782e9930206cc09bc1370bba226c3bc85df17b10a2e03f81b2839b18e40d782870d420afc1e3800b0866176415d404f87820cb41a9403f809e00fa06cc2691001034e163802f852e18d430280d3005e18d411f82f505da05bc19681530b7a0d140fe80d882a714842808a5700e103661e285b3144e01c2069c0d90c6a0ba401781cd01a6054c03840d3847e18d4069816f05e9036631a860505d200bc19680350516169c06c86410a0a1072174c0350c6a2d2430384710c0a156c28288db00ca0cbc62142e38a0a1d22080c55508a2012c1848672805f18d411f82970c8e255c2c989e905da04040b78149005e07f416042df83460bd216ac4430de50b3e44a85dd0ef225745058547059e01543f780c70bf610ec344868307e90b3e44a8b9503650b3644a851913c20c2c2a385191416257427285c11365049e09389148597104403442c9882a03140fd83f080f701ec59440bf879e02fc200429d8b8a2e6a097c12f053906d609781b4836f04bc0db42c5825e11da0a8c12f08f101460978050825304bc0944125825e049201fc151007d06660cc803e8297052c01f41a7834e00fa0d1c1a3007d0a6e14d803e85330a6401f4295852a00fa05ec0bd007d030e061803e823f047c01f42c38c1a1292160c60d05a900b6306802c80cf183403342bb8c1a128a009c62500250ae624e8012855b18c400942a98b0e004a152c2cb00250a8e1628012851f0b0c009428d8576004a143c2c1002509fe310801284fb1614009427b8afa004a093c127002509c6311801284b318bc009424b8c4e004a120c62b002508ce2e8801282a709041524149851a0522075c44b02a5033e17180ea813f033c04f41d9888607620ddc44d037504ae2f6812a832310640c841d585820752112c53f0741085e11f8374842b14d445b42138ffe22da0fec4430f7d072e120852a808703a4021417f88c2072a0bbc84f111e05dc109817e82ef007c0fe81771111084e2ef8459150e032c3c4878f11121e5c4e282131122085449b850b0a09085610a88990a0a177c5e48a42842b10440208121003e1ecc1a48328842701042ef8065079e10644798689060a1ecc44c417784d21fbc01f81930186084c0328176842728ec3c487970b5611f413487ef112210445b8874e83e307c444d41fd8a32223c2ee87791416257451d889b0672221c0f841f591221edc44a8889130201da0f9c86710c2063c42640af89a610ec0578b3883e300d400841458c52004a024c141028a012443141678f5e2fcc22f8166839718dc32341bb8162061c0a241b9851e00fa0d9c5d3002506b63168012830b1264009417193ce1cca0b5c0b90e6505a611f86390205058602084110e66008e05c8a00803710f400d402180fe20040ac80850be2183447e833f147900662ef844b0bee1e4c39887890f2e05743c780030f2a198436289b917de02c40c385cb05e205040a2820b00460064010415980fe23f42ef8295007e2aec5f7413d90c201fc31c88fd079e0a7c11f815f1002056446786410082148c09e821f05c9057e134886082b301fc11f863911fa040c0a3c0351242177c3ea88b10512007c14a815310f600fc59088f313c6091c0598789060e1b143cb8273056614b430b408f811e16d2099c521043e0a2a095c5430a6103ae35082df078e16fa05ac20103fa012c39e406d851201b2055c493015501160e6828a806b18cc01a84610c8e0112026c5c90496092401b8648808b011402680578bb2015607a8368809b011407a8369006a118402280f5016a11f4095863304b2015400980150de22244075803f016201fc301853b00ae0cbc28584d313f6013205ac12b0c6600d42308055002600543788891008a03ac01f80b100fe03d402b8269109e04cc12c832f0a1e013644483c10a460cbc05a81f5009904ce02a8013025601fc0998055006a18cc23080130c0614ec022812b00fe00543788891092e03ac01f80b100ae0dc40a3871500f20334143832f13f622241e0852303ea16f427888de828f282c410412b808a18cc01a84610c0e180c29d812b082609341f8412b825609ac44a412b84d6222428c826904f6213a022c633006a118402a8263008a105419a832306b9011613180350c66118407585d500aa004c03f8045002a04ac249840f16e210e4265816b024904ae319803508c2181c0e886030a7603ac01f801f00ae1084448812b1112) (ReplayFast.packedGroup 6 0x3603f88950042247c006805d0ef22574044801f181e0a5202ec021123e177450b81230a0a0034430890900ca0b1a006c00d100205ac03f8895001a20040d78021123e022400f828910f623fc3c7898d00fa2a6c467402180fe225404e8639004208fc0ed402180fe22540068801013a06bc02e802101d202d4484813d01d7031c1d18415180d02d603f8895001a200404e806d10f603a44308247047e18e4081801f00ba0a7c01085df0b1a22c43ea8161119e0b6447e80eb1466051c36187890f1e0f441e989810d8a1e5c001805301ba082c30c8c1f0eb607ac1af8576813b008403f8895001a200445887d501d221840328909016a0a54061884302c21ccc46780e3132e029c47e811f0896027443d40b5803e114c010807f112a003440080e910c20194484805d11621f540b088cf013a21ec1b587330172038c328405d80420034400807f112a22c43ea805d0cfe022400f8289052a21ec22980e910c2019404e890902c2233a044c00d02e2200202ec07f136d008603f8895047e01740068801004201fc44a8259069621ec06d8a4b0f261cc422982f303021eac13e8671002501760068801004201fc44a8259069621ec06d8a4b0f2a1ad43c486c50bca163445887d5053e0a1c06f886100e6091c00f827304ea07ac0f281150222022402e85570d6e08d405a40db84b20a540d182ef05ea0a8c11d402180fe225412c80db01be008412181da81b701fc44a823f0cfd008603f8895035e096406f8243078e29a40288395072616ec13884cc801b01fc44a800d004218e40f98861024601fc44a800d00420ab431c801f14ba3152010c1f310c206cc00685f10586036c12681f310c203d40e6802081b707cc43081b3029a093a006c1f310c206cc0fa800d00fe225406d832f02aa260411f81590e32104c00b87ae81b7218403f8895051221ec14a801f116208842ee84470ef2257447f8245123e14ec2a2823f0e321aac46781c7053e0b8406d86a0838f01fc44a823f0bba1ddc3628861065e09bc10189c10bb2033448481f7064222a40e38b570c2603720fac00d04d221840d9814d80fe225414a826903ea2182006c07f112a07f4006887b056a057a006c26903fa01fc44a88610d4201cc0fd814d001a069c5e18019039a23f20fec1fb0bbe053403f889505da0bbc1348861065e176c11f8155126e06620fdc1b302bd07d65e18a3c829b05340af41f381ea03620e6c9970e65059e0d88b3e829b01fc44a87c900fe224c44a411d847a037a08bcb730589040614b817081c301fc44a89e9017a1cca03fc2d105ae0a2c03f8229082a099c3ba886080ff0b5c070807f0202099c4308005177606ca080c045022d01fe11482d7020201fc08b41018202045e0d982d082030b241688403000a264c19740fd87560402079c0170abd02464038055865e0152014c0290f55011637882d7008a099c1358091012a0a4414d80c701e6105c1d1804108060fc4084816d01fa213423485ff0c021f340db80e30396217449c831c81e71bc416b826b012a1ba4378809105360a4400f811708d2063421d82d704d6025420580f3000a1214255872b065e1e5c05d800918b1045e37882d704d60254063880307ea0fc4182841501e6001419780bb062e319c62c40f384ce255442686a910b902464cb85ce809f104c0638041023a03ca022c6f105ae16b40858045009e001420a837d11a9017e0dc824e809f16b420b804585ae1dd4085403f80be011401a89210e8a02443738017042e235428c81af0c7208fc179816905b200fc481804f06160ea4083c3411189011601a89210e8a024400b82170089024601a8017042e235411f8639097a103c2dd82d5121e159c19089a880bf00d44908017042e235421d895f00be105420789030f76243a02fc017042e017c022c03f0089017e0d78639047e0bcc00b821700be05f40bc86cc80bf00d40d78639047e0bcc00b8217009e12d41e38071044616dc221805f130e101a027c357047618e400b85bb044605340384045835e18e411d82f3006a013c02281cd10cd013e00b800b0b7610cc15d8270808b08ec31c81af05e60f1c038822301be00d41b588810bd6091c10f890f0656245449088d50dd2204c481403f835e18e411f82f3002e085c0be81790016041c1de804501720db201dc041074607f4142402d8ec20a3c31c84b702ce1d82007c45f082a031c0078116802f0e4401a80170a66158a00bc1fb0076005c1c8803506e200fc5ee8639047e076c028847b009e130425e825f081216f40ef802d0122037a0edc1a9052a0bd2027c017009e2fcc1b7417b8186093a01fc39106e2005c027803f0a0e011401a853b026f10ec501810b959e226a022c03502d20a54022841508f5037e151828f00e100fe00b804f06e20e4401a803f0c7208fc0b485bd097a011614a86e908f500fe00b804f007614ec21d8035007e06b425f89810dd2042a01fc017003e0e440278371007614ec21d8035008a037c25a83c7097a0dbc05c8bf316e2041c23d87bd007e06e445b8981021607d413381f2821704dc45b40df808a0dc400b83910a7600d42de85c501be12cc20a826108f6004c0bc81db0186041206fc00b02f6076c085404f8a4607645ee804f01bd076629183c10c7226ba06fc419008201f411687b280ab09a44334045833a)))) (q (q (ReplayFast.packedGroup 6 0x384006800b003e017416380090176255202ec05d003e028e163807f8432003202ec05d001a002c00780a30022148c0c68041015e01fc45b40af8082148c06383a30806105c0b6869f123a17140db815103c2018c1e2883b16d60b941c340a380220634070824b0a46010405188b7018e0e8c20b8b5507e205b42e28873036d028e020852300ff0b1c226850b0bba1de43c08731096219541d4830500d101de0e581b680d30d4c165834c809f07b4172400f809e01a400780770fde007c0068219028501a60348077809e0a6c0bd405f8192093a027c05f009e017613381b302c5013e02780af00bd013e006800b003e030c02788b701ca01fc006800b003e0174008805f00ee0024163407f84ce017a03bc85500fe0fe4002405f80be01ae3f78269024d017e005800d003e030c03588b700be312c0ab878f131a30c4044888880d7226c027c5530896013c501405d801a007c005806b00ba16b428a854b00ee032402f826b153a1fb202ec00d0a2a002c00f889b059e0174006406b8016007c006854b014608bc06280c304ce01ac072c3a3082e0fc40a589a480d708340358854818b0174057c2670366219a02ec8b70a2a152c02e40a3801a226c6258a9d032502261d1841702960fc2041c233093d01e60ad848700f101ee18785a880ef22dc02ec44b140500f63028b4910b100b66228605022e181a007caf511322bac04481f90c09002e007800b052e0ab40b380df055a0bbc0628013096e181a015c11f0019002e0d9800d001e00ac433802d003e06f415681af0d1a0bcc113823f0bb6004415c80830a2a152c009890f0ace00f41d1841900fa240c265800b015210ec1d48a830ec6167a01ec7e111aa0c4420a803d120500b6006800f005608cc15680df01ca0a8c43381b104d202d405780e711aa240c13f802d00ba0f1c008405d921e1f8401ec077058d00b60d881ab099a0e4c028402b8366028c00782ad001a00f4008823f009e09bc33f82f304fa01740d4802d002612e425d85bb003e01ec134802b10a901ee00687f5005700ac03d8014807b028c007800d007a007c07881af0d12179459882690fd903c600685150146003c15682f3044e176c15c80130ace27fc107403d855a00f2051c00d001e0ab406f81b104fe007c2a980a30022013c1e381d30999028e080801f04fe003c06f82a3050e0a341568233001a06c407887bd025204941b28435014604fc26584cd0ca20c52080c00f01cb0a8c15680e481e7176c534839500a103c6078868904d22cc2078c55301e6005407380f113d6198a073c1b101cd03ce28a893c81cf105412a40e58bb6076a062c2ef05da067c2944083835e0bcc11f868d081e039407382dc80bb09f40ec404f8a160b1a007c04f00ba003c041826b04c5020e2348082801f013c135800f145a099c027400f80ba10540638ad907e204340078285098a12dc154801301e6086a02ec23300ba00d4008800d0a2a007c027822f0a9622dc1358263028a17c413382eb149e1ddc3c187790efe1a9c3688701186a168c15383a90ace031408184190016290400940c583660bec42a830b079e257c505873b0526135c2c1405d81c222dc00f823300ba06cc085405d809e00340d9805c80ff0cac05d810080d702ec197405d80d600440d6805d12aa1464185807f0bb901ae03581a5018601f41ad8954815f010420c8b65064901a60d98196809f06cc5ea81b300d21054057804102220fe402780c70746131434f404f818a010420a80c7009e0e8c625869f025e0a1400784b7054a0aa4009411f8a2a0042062c1a5018a2102088c233112102be034841517e61d3a034c1b3023e10640068111113600d400885151062152c0a288b7110a1edc42780d918960a440e88233048e22441e782c709a601a4057860316e6048c08184c909960ee40ce88a1025214942998013053e1d3c1268bcb0126029c39b87410e7e033435d897b0d6a25ac12e85ef09ae070c33383130275048e2a58c5d0e29047e0d9811e80ef145403b411f91120034088889b006a0044418854b116e213c119811e822322dc418800d022206b400882cd0245049e0d9884e8247222428a8553127a0362088c1b3116e003408880d9046601ac44c805d87820484034805d02a60a72088c8b7106200344448519022200ae22c88b50b8600aa088c8b71112213c00688310aa6044408fc89104b60b1a088c1a51112003428c88310aa617c40c2840f026e132a081c3cf0082106423e8b6107fe0c7c066832509763182035c51500d504060e7812681c306cc5ee40d9834a030c03e400f88ce003a035c45900d500ae2a9830b00563022035c54714050176035805c816b098c40340898536181a03fc779141625745ce405d85720642010c1c309b5003603f8895001a2484010829708ca0172037c5d5029201ba010c021001a0384490402180fe22540068921052e00844af87790112247c0b888011072057a044c02112be1de405a800d124201fc44a80d30c6a0a5c11f859313d20bb4399816f017206d4031808d0bba141c04485bc816b0034490807f112a06cc43089e90e6602e406c409d84762ffa044cc1300cd0176430817101b1008602e802111fa022440080b11506242413485d910c1022603f8895001a0404490405d889a23f4010c07f112a003449082970399) (q (ReplayFast.packedGroup 6 0x14143fe400b801a0014011800914921e243cb86bb00ba141c4de8565089a177c2818057005a00242ef800d0aa600bc55c83050aa21414175823f00120104014800b013230ec5a8829f06d6185c1e2856701e616e2016c009001a00144de8565089a177c281805701d200bc025885d005a2152025c005089a002400685df0a0615944de8057005e0a24524878f00062c243c987310f121e5c0ae86c50d76017428387910aa6002c4388af90556014c2ac81e50a5a10a43e0827711860c3c339400b847e19040208029001607040828411019a2efc43b402f81720b8a011c057001a008c40382970c6a0234069402380ae0014004800d01d201a40258867005e019446a890f0a46010420880230f31012e074823f0c6a034c07b89e70b260bb443786cb05ee0dbc1b683630ea21eac0258367043e1902034c0e90012003414b8867005e019446a890f0082104412689d680af00241ed86f1001a015c44d856500bf26f4282889080af001402f800907b61bc40c3844d0162065402b889080bf00241ed86f1012a312c00483db0de200140e8800907b61bc4006802f1112148c020805f0a0a2244032864a80bf00242f583db0de2003444287b7005e222422684d30a1617743bb87790f021b1457c8a0b00922bf43988a23060a0c4c03480870752014c5a28096805f11343854005800a024c04180c9017a1da2002c083005e22dc02f808f017e00240068a3b0f1e263461887890f2e06e4044888912aa21c4560800481130324044408f801a26f400440838012003401785530bbe2aac2858083011e024a04cc663069e1d22047c295018602f43318269065e2f9a041c083049e00241ed86f1001a0cbc0bb4083818602fa017c0990012020c047802f0311023e04780998106024e14a824e811f062400680830c6a0a54046c9b518bd020e004804511360a6c5c5407f8b260bb4037816f0582018c0da406b915603f4035804d801217ac3cb86c5001a0d541cf804d12f6082c1ec809909d2044c45d407b8a5a0aca035c57302550186017804f865e219a024c4490aaa01ea01ec9a5001d0026004801e8043102c60340138042004c47c802d8822002e020841b00160432010c0c70a0a23e2009c41b10821eac11b8028801f03a442d400b82da176c0144009858e002c0068009001e0084024850b04b2004c02e81b310ce09a412c80130a1601744034013852a004c11e85db01be06641774013852a0bb400982f480430024006800b001e012412089570ab600b401e824112ae156c14b81b30c8e08fc17680df051e0b4c52b8269188621540108014807b090414b81b30c8e10ec4ab853b188a1fc43d287eb15fe25c41198015086a1ff415b83cf01761fb2016c241052e08fc2c982ed0027069c06f400f801e01fc008400f801203a4006850b0026003c269800b0b1a096406d834b005a01743f088bd10ce22041238233121e0c841508c11007a150c02787370102193416d85ef0cce024c3a9404f8a860c84269896301f62b744d480b7038a0bf201ecc5f001900b602e88d48027002414b8241005a004c01e402d805a0bb428b82ee8097091c28584d3089a0c2c054804b0aaa150c14180ad0166199c04388bf038606fc3a0402d8546027406f400f801a003c02440138012002c12089570c8e0a5c1c8802d132e0dbc2b0400f8016002402080e9047e0964291800f009e0b940cd82ed04fa16dc009829716d6020a024c219002100f60d1824105320bbc08e82de801f08fc12c8523009e0bca004c01f01460024007806a80430a04610400f801600240248889001a1464007801f00ba226c1638011001600240248889001a092c01088b7007a031c1488947018a14ec30184710e5209ec04783190e9e07740ef85bb0792018404686ad14fe256c00940c58a3225b2010c009009222243db800f003e002c0068c4b0042043c04b402183a2221400687b7089a0c2c2698519048e012c2aa8543061a02cc05680a91446199c010873681530f4414985ef0b99012e185844d09a61fcc59c87370e821cfc4e285c307a20f4c36286b512d61c4c059804b010e02a2025c04b07560e12054c1ff026a09e2024c01f001a02a402440bf865e2f72054c219058d01e602083310f6e11342ee87770f061de43c086a70d6a257c50585a90e6207bc182830f06260d3c4488a830152113403c84e7017e250417f4049801201ac02482c6817f06040c58139020a08040ff80cd040a02fa024c009001e007c005800d0a16012444d805d8aa621f2024c1b30022092c006800b003e003c00487b7110a312c0e88077116e213c02e82331122031429d86030a8615541e78247089a134c020852301c21c1c388870d12f619844b085ef14460d5418980210c9202b402440e18a861554123844d0a16134c0f78a83102a02cc182806907520eec1628421016e199c3ab81e70386304433586bd0e8a1cb427d84a9124a0fec12e40c5879e113405dc4d30a162ce4189830f048e10b439b873f014a25ec4b585ef03de02ea02ec0091896074442788b7001e002c125800d0a16010429188850f6e007c62f85dd089a1de402e895f03dd01de0208011018e0e8c20b8b5502da216403b40bb8042199a02ec18b030611341ed87790eee14ec2aa85430c061954182831300d20eec162842109d2199c0e284da8013) (ReplayFast.packedGroup 6 0x84200dc003001a152c2c6802b001217743bf870102ca1ddc3cb86a70ef201143db8885003601242ec8891090a03443e5400f8a96100c62588b715ea086403c400b80160024032890f117a1f84007400b804600240328025001609a43fe402584d21e92005c003001a152c2c6802b001217743bc8a0b02e60194022800a8047008c14b89e70012019417b86cb0e92003e00785048047002403280450006003444882190a090066001858d00560ac4006401384d202d2008c0030012003426a8224801f000c004858d005600342a587a9179608ac1188737138a258c3cb876500ea0f3412b83ad0ca5002e0968504800b00340018009055604c40128004800f1aec36286a7177e014c06e840103ca249a002c00d000614242698247001217ac2a589c9026213fc3cd879f03861bd437d814e80070044006800b0aa600240018005048a26f43c7898d0bba09a428c832f10a90016006800b0012001c00289bd0025001e007800304d6050a001c005000e18e40018023002a00643fa8009001a1f6c0054023800a001c03680030fda0034005800914761e3c4e285530dbe1fd40c78012800700340058009000e001431c823f03b628ec3c4879700da06bc074867f053e307c2b381d9000603ac00a4003801200340058a3b0f121e5c5288c1f10da1e3c00186c50bbe001422c80cb0f8221c442a80dd048e014c13a875b041607ac089811506be063c2bb40078012001c04a40178616242a003c005000e005c010c0ef116d005e0058009001a154c1ed86f11112146462a4007801e002400585df001a154c00280d9007610640908041116e1bc419487b308b2224418283cf000d003e047800b8022001401a800f009e09a4005400f800a00d4004804503e2003c011801911aa002c31c80f5001a142c13488670bb2243c1908017033e1d844e08043019a03b455f8bf30982131c1a38c050f0e0c140e48a210ace2aa200bc005010a18e411f81db006a002417986a1057e0af41e380210576133400b8467019e01442c4402180120dc45b58067039100660028639006a00241e081d9042e005c2098b6b0a66094c264888d033e0cdc15d400f800a00d4005800f00a9004e036823f0c720f0417c81d9042e0cbc17980170a4213340be82c0801f0014004804503e218e411f81db001602c401a806d110217ac45e87e1001a134c285826910ce003c46a803700261764350890f04de0c8448c81e30406027c12481a080270034185807300c609bc14f80130012003439b873f0d8a25ac01985cb1749004e510800c801f021431c823f03b602c410b852303aa14ec13782f313821dac0c080cd006203e4342842c80170014004804503e202d40d7800b01d6008a005c009000a01140f880b5001200d431c834b110217ac0d7800d02d200fc11f80e9052a016c33f800b0886003c1958133058205e40ba853d014e1d4a007c40f0156132c24d8753025202e44b7400b806a00fc02d88d50c720d2c44080e910ce091c0058813121d002e01f805b006a235418585190c7208fc33f8169035e103c05584d1064e132c1d483c71606126c038800b0e7e1bac083400b8fe614ec10d4005802200140058019001a00240078bc304d226f4197850510b9003e01382d7001a002452487930e621e3c4e287890f2e114c2ef85030aa6003c047811900260194242826504da2734103815d06b21b02009c0130fea00844654013802600a2007c009001a1fec464800f00ca10b40094027801222dc0168027012900b6006800904d62f0c02f402788a6002400685df0a0617c40578889128e2eec4654023802a18d448140198032002c0028009004609a40308269030e009c48188670012003428585dd0f021cc43bc8a0b0ea603042ec890f14422e444c440278012061c006850b0bba1e043988baf09a61ddc4b180270ef2282c3c186610f2e1dfc11f80f5052e18d40168047049e005404d896901822cd414f871f05ee2b44045831d01fa0132023c23f052e18d403f402d8a4608fc14b8635005a164c17683c502de06d2011c019001600240228005116e226c011884f170a07440f4832f0f6e22140c38009001a134c28585dd0eee1e0c3c0877f0f2e19843988ad1175e011c0358888808f0024006850b0bba1e04398877914161ddc3cb84d30bd6061c29185d91122121459184af0ace0ea42da853b09cd008e1348019801600241098019005e008a01ec0650042243a017c29705ce265c08c803d060201941f9840b0e91008e004880701d2031c4338065121e102c56c810901c61f3200cc009008a002c1098005001a221444d8095189607440f48077111230c43bb877f0d8a1e5c07e80190c9616ac12380530ab2120410587c6803300340048c310efe03f43bc8a0b0eee1e5c36287b7110a134c0408019109e22ac04b4019848e0aac029807b0ab1002e0028009001a11340058187016219740ca80230aa6177c5248b970e1e26744fe82690f2a0c3c2448661037605040238019076e0cf408d40238012002c02b826900c2002c004800d000a09a40118187089a02c40ca865d00ae142c2ee87810e620de453c83a90012148c01688670bb2243a016c23f0c6a2ecc2df82ed0a66088c0334023800a00240058057030e11340588195052e243c13485d910cd002e004800d004615944de800b0053))) (q (q (ReplayFast.packedGroup 4 0x1dfc380859b0ad608240b287810e621ddc3cb86c5008a1edc442889b15ea074407e8ba9055e19bc3da4001801e0004002886680030004007800b000616340158009001a152c14b8637000e11943e480b50f6221445f48023053e01bc52780b1109a1ddc3bc877f0bd61b144af8a0b002203745748bb106260c3c431866701fe2bf2007c00f11aa00040058013035e14f403e400f8002002c0098007852e18dc0b381af13ce16c4192871e800300240228001109e0016001821d001900061288bdd04a20024022889b1112002c20c8041000222dc23480c70d3d000600480451136312c0e882ab048e17ac44480410016106406c87b7110a000c2c6802b001a0f6c002841b0a0a22441e780390bba0c7c3bb87830ef21b143538797000e02944af8b1104ea082c13b8b6101aa135c08a88631532035c05980010039002e001800d0016003c10e8866801f002c0078003001a152c00d81d700470a5c42d89970ea1006e00680030a9616340158297003617743bc8a0b004620843f540238046075c5f4402380061634015800d0a9617743bc8a0b12be29b42e384e6803703a453b400f8016002402280030b1a00ac006854b110a1edc444884f001e02542ee87770f021dfc36287970e621c040b2801b116e2e1457a81d1030e0abc0088ae3175e) (ReplayFast.packedGroup 3 0x34001854b0002002461887790142002c008800f005d004600680030a96000461887790142002c109800f84d20cbc011400780020cc4001858d005600342a58007001e005c0778902801f0014003829713ce05fc000836306de016400c8c22800f001400083310012001c00c80e9042a219c063803c800f0034001854b001200046188779000a028414b80f5005e308a002c0010006163401585dd00160cbc00680030b1a00ac00080050a96001c5ee400b8efe1c043bc8a0b0eee258c00180090b1a00ac006854b06a1001e19880170041001600480450002006445b8b85000600242c6802b00020ec4006854b1862)) (q (ReplayFast.packedGroup 1 0xc4cc800880030004001858d0056001c00285dd00160242002c00500061634015800f0bba1de431b829700020034001854b0142252c00a400f800a) (ReplayFast.packedGroup 0 0xf8001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2229633 : (runProg 6 (evenMask 217) (s2229633,get4 s2229633 0) p2229633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h82 h84 h90 h92 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2229633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3954 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1102 u18 18) u30 30),(R (R Z2194 u44 44) u59 59),Z3204⟩,⟨⟨Z360,Z4063,Z360,Z360⟩,(R (R Z1495 u89 89) u125 125),Z2385,Z3427⟩,⟨⟨Z583,Z4136,Z583,Z583⟩,(R u101 (R u65 Z1692 65) 101),Z2639,Z3699⟩,⟨Z758,(R u37 Z1911 37),Z2837,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2276,(R u123 Z3256 123)⟩,⟨⟨(R u65 Z415 65),Z4080,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1557,Z2432,Z3486⟩,⟨⟨Z637,(R Z4156 u114 114),Z637,Z637⟩,Z1773,(R u84 Z2683 84),Z3746⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64),Z3885⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4010 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1227 84),Z2333,(R Z3315 u124 124)⟩,⟨⟨(R u90 Z476 90),Z4101,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1586,Z2474,Z3581⟩,⟨(R Z675 u30 30),(R Z1844 u44 44),Z2758,Z3783⟩,⟨Z917,Z2054,(R u57 Z2923 57),Z3915⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4044 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u123 Z1386 123),Z2358,Z3339⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1635,Z2547,Z3649⟩,⟨(R u7 Z716 7),(R u101 Z1889 101),(R (R Z2802 u86 86) u114 114),Z3826⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1139 7),Z2250,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1527 90),Z2392,Z3443⟩,⟨⟨(R Z596 u92 92),(R Z4141 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1724,Z2648,Z3708⟩,⟨Z772,(R u101 Z1933 101),Z2855,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1184,(R u37 Z2285 37),Z3293⟩,⟨⟨Z440,Z4086,Z440,Z440⟩,Z1563,(R Z2457 u44 44),Z3505⟩,⟨⟨(R Z649 u69 69),Z4161,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1799,(R u37 Z2710 37),Z3757⟩,⟨Z800,Z2011,Z2889,Z3897⟩⟩,⟨⟨⟨Z264,(R Z4015 u86 86),Z264,Z264⟩,(R u57 Z1253 57),Z2340,Z3321⟩,⟨⟨(R u90 Z485 90),Z4105,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1592,Z2482,Z3596⟩,⟨Z685,Z1865,Z2765,Z3789⟩,⟨(R Z940 u20 20),Z2059,(R u57 Z2927 57),Z3921⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4049,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u60 (R u28 Z1404 28) 60),Z2367,Z3384⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,Z1648,(R Z2564 u18 18),Z3656⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),Z2807,Z3830⟩,⟨Z1030,(R (R Z2143 u44 44) u58 58),(R u57 Z3117 57),(R Z3941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3965,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u7 Z1149 7),Z2258,Z3226⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,(R u90 Z1533 90),Z2408,Z3455⟩,⟨⟨Z602,Z4146,Z602,Z602⟩,Z1730,Z2653,Z3715⟩,⟨Z778,(R u101 Z1939 101),Z2862,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4002 u86 86),Z141,Z141⟩,Z1198,Z2299,Z3300⟩,⟨⟨Z453,(R Z4091 u114 114),Z453,Z453⟩,Z1571,(R (R Z2461 u44 44) u64 64),Z3530⟩,⟨Z653,Z1818,Z2722,Z3762⟩,⟨Z804,Z2028,Z2900,Z3905⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4036,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1341,Z2344,Z3327⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,Z1600,Z2487,Z3619⟩,⟨Z699,Z1869,Z2770,Z3803⟩,⟨(R Z969 u81 81),(R u57 Z2070 57),(R u123 (R u121 Z3037 121) 123),Z3925⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4053,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1461,Z2372,Z3390⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,Z1656,Z2594,Z3665⟩,⟨(R u71 Z740 71),(R u101 Z1901 101),Z2815,Z3837⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z2166 u105 105) u122 122),Z3158,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3969,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1167 71),Z2267,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z396 1),Z4075,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1542,Z2414,Z3470⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1761 u66 66) u114 114),(R u60 Z2661 60),Z3721⟩,⟨Z787,(R u37 (R u7 Z1962 7) 37),Z2878,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4006 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1215 84),(R (R Z2325 u105 105) u125 125),Z3310⟩,⟨⟨(R u90 Z469 90),Z4095,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1582,Z2468,Z3551⟩,⟨Z663,Z1830,(R (R Z2748 u113 113) u125 125),Z3776⟩,⟨(R u1 Z823 1),Z2048,Z2908,Z3910⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4040,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1347 28),Z2348,Z3335⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,(R u28 Z1611 28),(R u57 Z2499 57),Z3642⟩,⟨Z705,(R u37 Z1879 37),Z2776,Z3821⟩,⟨(R u84 Z1002 84),Z2086,(R u123 (R u121 Z3041 121) 123),Z3929⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1472 u30 30),Z2379,Z3415⟩,⟨⟨(R Z568 u44 44),Z4132,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3674⟩,⟨(R u71 Z748 71),(R u37 Z1907 37),Z2830,Z3859⟩,⟨Z1092,Z2170,(R (R Z3183 u30 30) u58 58),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R (R Z2195 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4064,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1496 u89 89) u125 125),Z2386,Z3428⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,(R u101 (R u65 Z1698 65) 101),(R u123 Z2640 123),Z3701⟩,⟨Z762,(R u37 Z1913 37),Z2839,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3257⟩,⟨⟨(R u65 Z418 65),Z4083,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1559,Z2434,Z3500⟩,⟨⟨Z644,(R Z4157 u114 114),Z644,Z644⟩,Z1787,(R u84 Z2692 84),Z3752⟩,⟨Z796,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64),Z3886⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4011 u86 86) u114 114),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1228,Z2335,Z3318⟩,⟨⟨(R u90 Z478 90),Z4102,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1588,Z2476,Z3586⟩,⟨(R Z676 u30 30),Z1848,Z2760,Z3784⟩,⟨Z932,Z2055,(R u57 Z2924 57),Z3916⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u123 Z1387 123),Z2361,Z3341⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,Z1636,Z2553,Z3651⟩,⟨(R u7 Z720 7),(R u101 Z1890 101),(R (R Z2804 u86 86) u114 114),Z3827⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3961 u86 86),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1145 7),Z2253,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1529,Z2394,Z3446⟩,⟨⟨(R Z597 u92 92),Z4142,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1726,(R u60 Z2649 60),Z3710⟩,⟨Z773,(R u101 Z1936 101),Z2858,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,(R u37 Z2290 37),Z3294⟩,⟨⟨Z441,Z4087,Z441,Z441⟩,Z1566,(R (R Z2458 u44 44) u64 64),Z3506⟩,⟨⟨(R Z650 u69 69),Z4163,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1813,(R u37 Z2712 37),Z3758⟩,⟨Z801,Z2022,Z2895,Z3898⟩⟩,⟨⟨⟨Z267,(R Z4016 u86 86),Z267,Z267⟩,(R u57 Z1254 57),Z2341,Z3322⟩,⟨⟨(R Z488 u66 66),Z4106,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1594,Z2484,Z3613⟩,⟨Z694,Z1866,Z2766,Z3791⟩,⟨(R u84 Z948 84),Z2060,(R u57 Z2928 57),Z3922⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2368,Z3385⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,(R Z1653 u92 92),(R (R Z2565 u18 18) u58 58),Z3658⟩,⟨(R u71 Z733 71),(R u101 Z1896 101),Z2808,Z3831⟩,⟨Z1032,Z2154,(R u57 Z3118 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3966,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1158 71),Z2260,Z3231⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,Z1536,Z2409,Z3456⟩,⟨⟨Z605,(R Z4147 u114 114),Z605,Z605⟩,Z1732,(R u60 Z2655 60),Z3716⟩,⟨Z779,(R u101 Z1940 101),Z2863,Z3878⟩⟩,⟨⟨⟨Z152,(R Z4003 u86 86),Z152,Z152⟩,(R Z1203 u20 20),(R u101 Z2304 101),Z3304⟩,⟨⟨Z458,(R Z4092 u114 114),Z458,Z458⟩,Z1572,Z2462,Z3531⟩,⟨Z656,Z1819,(R u101 Z2729 101),Z3763⟩,⟨Z805,Z2029,Z2901,Z3906⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4037,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u28 Z1342 28),Z2345,Z3328⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1603,(R u57 Z2490 57),Z3620⟩,⟨Z701,Z1870,Z2771,Z3806⟩,⟨(R u84 (R u82 Z997 82) 84),(R u57 Z2074 57),(R u123 (R u121 Z3038 121) 123),Z3926⟩⟩,⟨⟨⟨Z334,Z4055,Z334,Z334⟩,(R Z1469 u30 30),Z2374,Z3397⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,(R Z1657 u92 92),Z2597,Z3666⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),Z2817,Z3840⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z2167 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1169 71),(R Z2270 u124 124),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4077,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1545 90),Z2415,Z3472⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1762 u66 66) u114 114),(R u60 Z2664 60),Z3722⟩,⟨Z790,(R u37 (R u7 Z1971 7) 37),(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4007 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1217,Z2329,(R Z3311 u124 124)⟩,⟨⟨Z470,Z4096,Z470,Z470⟩,Z1583,Z2470,Z3572⟩,⟨Z670,(R Z1839 u44 44),Z2753,Z3778⟩,⟨(R u1 Z825 1),Z2049,Z2909,Z3912⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4041,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1349 28),Z2351,Z3336⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u28 Z1612 28),(R u57 Z2503 57),Z3644⟩,⟨(R u7 Z710 7),(R u37 Z1880 37),Z2781,Z3823⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2117,(R (R u123 Z3050 123) u124 124),Z3930⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4059 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1473,Z2380,Z3420⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3675⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),Z2833,Z3860⟩,⟨(R (R Z1097 u18 18) u30 30),Z2188,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1132 7),Z2201,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4065,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1497 u125 125),Z2388,Z3436⟩,⟨⟨(R Z593 u92 92),Z4139,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1712,(R Z2643 u113 113),Z3703⟩,⟨Z768,Z1931,Z2841,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,(R u37 Z2281 37),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z424 65),Z4084,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1560,Z2435,Z3501⟩,⟨⟨(R Z646 u69 69),Z4158,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1788,Z2700,Z3755⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),Z2886,Z3895⟩⟩,⟨⟨⟨Z247,(R Z4012 u86 86),Z247,Z247⟩,(R Z1232 u86 86),Z2336,Z3319⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,Z1589,Z2477,Z3589⟩,⟨(R Z678 u30 30),Z1851,Z2762,Z3786⟩,⟨Z935,Z2056,(R u57 Z2925 57),Z3919⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4046,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1388 u89 89) u92 92),Z2365,Z3351⟩,⟨⟨Z525,(R Z4120 u114 114),Z525,Z525⟩,Z1646,(R Z2562 u58 58),Z3652⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),(R (R Z2805 u86 86) u114 114),Z3828⟩,⟨Z1025,(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1146 7),Z2254,Z3211⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1530,Z2401,Z3452⟩,⟨⟨(R Z598 u92 92),Z4143,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1728,Z2650,Z3712⟩,⟨Z774,(R u101 Z1937 101),Z2859,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,(R u37 Z2291 37),Z3298⟩,⟨⟨Z447,Z4088,Z447,Z447⟩,Z1568,(R Z2459 u64 64),Z3519⟩,⟨⟨(R Z651 u69 69),Z4164,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1814,(R u37 Z2716 37),Z3759⟩,⟨Z802,Z2025,Z2896,(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z4034,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,(R u90 (R u82 Z1331 82) 90),Z2342,Z3324⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,Z1597,Z2485,Z3614⟩,⟨Z695,Z1867,Z2768,Z3792⟩,⟨(R u84 Z950 84),Z2061,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3923⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4051,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 (R (R Z1415 u20 20) u26 26) 28),Z2369,Z3386⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,(R Z1654 u92 92),(R (R Z2566 u18 18) u58 58),Z3661⟩,⟨(R u71 Z736 71),(R u101 Z1898 101),Z2811,Z3833⟩,⟨(R Z1049 u5 5),Z2161,(R u57 Z3123 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1163 71),Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4073 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1538 90),Z2411,Z3458⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,Z1735,(R u60 Z2658 60),Z3718⟩,⟨Z783,(R u101 Z1941 101),Z2869,Z3879⟩⟩,⟨⟨⟨Z154,(R Z4004 u86 86),Z154,Z154⟩,(R Z1207 u20 20),(R u101 Z2311 101),Z3305⟩,⟨⟨(R Z461 u26 26),Z4093,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1580,Z2463,Z3534⟩,⟨Z657,Z1822,(R u101 Z2736 101),Z3769⟩,⟨Z806,Z2031,Z2906,Z3908⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4038,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1344 28),Z2346,Z3331⟩,⟨⟨Z509,Z4112,Z509,Z509⟩,Z1605,(R u57 Z2493 57),Z3632⟩,⟨Z703,(R u37 Z1873 37),Z2772,Z3816⟩,⟨(R u84 (R u82 Z999 82) 84),(R u57 Z2076 57),(R u123 (R u121 Z3039 121) 123),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4056,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1470 u30 30),Z2375,Z3410⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R Z1658 u92 92),Z2600,Z3668⟩,⟨(R u71 Z745 71),Z1905,Z2824,Z3854⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z2168 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3971,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u71 Z1171 71),(R Z2272 u124 124),(R u123 Z3254 123)⟩,⟨⟨(R u1 Z405 1),Z4078,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1550 u86 86),Z2418,Z3477⟩,⟨⟨Z628,(R Z4153 u114 114),Z628,Z628⟩,(R (R Z1763 u66 66) u114 114),Z2679,Z3724⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨Z185,(R Z4008 u86 86),Z185,Z185⟩,(R u84 Z1225 84),Z2330,(R Z3312 u124 124)⟩,⟨⟨(R u90 Z472 90),Z4099,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1584,Z2472,Z3574⟩,⟨(R Z673 u30 30),(R Z1842 u44 44),Z2754,Z3780⟩,⟨(R u1 Z828 1),Z2051,Z2910,Z3913⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1367 u59 59),Z2354,Z3337⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R (R Z1630 u30 30) u64 64),Z2511,Z3645⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z2793,Z3824⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2122,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z3931⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4060,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1475,Z2382,Z3424⟩,⟨⟨Z576,(R Z4134 u114 114),Z576,Z576⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3689⟩,⟨(R u71 Z751 71),(R u37 Z1909 37),Z2834,Z3861⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z2191 u44 44) u59 59),Z3199,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3958,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1137 7),(R Z2218 u105 105),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4066,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1498 u89 89) u125 125),Z2389,Z3437⟩,⟨⟨(R Z595 u92 92),Z4140,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1723,Z2647,Z3707⟩,⟨Z771,(R u101 Z1932 101),Z2847,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,(R u37 Z2284 37),Z3292⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4085,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1562,(R (R Z2456 u44 44) u64 64),Z3503⟩,⟨⟨(R Z647 u69 69),Z4160,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1791,(R u37 Z2703 37),Z3756⟩,⟨Z798,(R u101 (R u71 Z2000 71) 101),Z2888,Z3896⟩⟩,⟨⟨⟨Z261,(R Z4013 u86 86),Z261,Z261⟩,(R u57 Z1248 57),Z2339,Z3320⟩,⟨⟨(R u90 Z482 90),Z4104,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1590,Z2479,Z3593⟩,⟨Z681,Z1858,Z2764,Z3787⟩,⟨(R Z938 u20 20),Z2057,(R u57 Z2926 57),Z3920⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u60 (R u28 Z1401 28) 60),Z2366,Z3382⟩,⟨⟨Z526,(R Z4121 u114 114),Z526,Z526⟩,Z1647,(R (R Z2563 u18 18) u58 58),Z3653⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2806,Z3829⟩,⟨Z1028,(R Z2142 u58 58),(R u57 Z3116 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),Z2256,Z3225⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1532 90),Z2404,Z3454⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1729,(R u60 Z2652 60),Z3713⟩,⟨Z776,(R u101 Z1938 101),Z2860,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4001 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,(R u37 Z2294 37),Z3299⟩,⟨⟨Z451,Z4090,Z451,Z451⟩,Z1569,(R (R Z2460 u44 44) u64 64),Z3527⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,Z1817,(R u37 Z2719 37),Z3760⟩,⟨Z803,Z2026,Z2897,(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4035,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2343,Z3326⟩,⟨⟨Z497,(R Z4108 u114 114),Z497,Z497⟩,Z1598,Z2486,Z3615⟩,⟨Z696,Z1868,Z2769,Z3801⟩,⟨(R u84 Z952 84),(R u57 Z2067 57),(R u123 (R u121 Z3036 121) 123),Z3924⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4052,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2371,Z3388⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,(R Z1655 u92 92),(R (R Z2567 u18 18) u58 58),Z3663⟩,⟨(R u71 Z739 71),(R u101 Z1899 101),Z2813,Z3835⟩,⟨Z1064,(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),Z2264,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4074,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1539 90),Z2412,Z3469⟩,⟨⟨(R Z620 u5 5),Z4149,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1749,Z2659,Z3719⟩,⟨Z785,Z1957,Z2871,Z3880⟩⟩,⟨⟨⟨Z156,(R Z4005 u86 86),Z156,Z156⟩,(R u84 Z1213 84),(R u101 Z2317 101),Z3306⟩,⟨⟨(R Z464 u26 26),Z4094,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1581,Z2465,Z3550⟩,⟨Z659,Z1824,(R u101 Z2742 101),Z3775⟩,⟨Z808,Z2034,Z2907,Z3909⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4039,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1346 28),Z2347,Z3333⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1606,(R u57 Z2497 57),Z3633⟩,⟨Z704,(R u37 Z1875 37),Z2773,Z3820⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u57 Z2080 57),(R u123 (R u121 Z3040 121) 123),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4057,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1471 u30 30),Z2377,Z3413⟩,⟨⟨(R u28 Z554 28),Z4131,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1659,Z2601,Z3670⟩,⟨(R u71 Z746 71),(R u37 Z1906 37),Z2829,Z3858⟩,⟨Z1080,(R Z2169 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u71 Z1172 71),(R Z2273 u124 124),(R u123 Z3255 123)⟩,⟨⟨Z410,Z4079,Z410,Z410⟩,Z1553,Z2430,Z3479⟩,⟨⟨Z631,(R Z4154 u114 114),Z631,Z631⟩,Z1765,(R u84 Z2680 84),Z3733⟩,⟨Z794,(R u37 (R u7 Z1974 7) 37),Z2882,Z3884⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4009 u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1226 84),Z2332,(R Z3313 u124 124)⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,Z1585,Z2473,Z3579⟩,⟨Z674,(R Z1843 u44 44),Z2757,Z3782⟩,⟨(R Z833 u18 18),Z2053,Z2911,Z3914⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u123 Z1385 123),Z2356,Z3338⟩,⟨⟨Z520,Z4117,Z520,Z520⟩,Z1634,Z2544,Z3647⟩,⟨(R u7 Z714 7),(R u37 (R Z1888 u5 5) 37),(R (R Z2801 u86 86) u114 114),Z3825⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2126,(R u57 Z3106 57),Z3932⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4061,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1476,Z2383,Z3425⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3692⟩,⟨Z754,(R u37 Z1910 37),Z2836,Z3862⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z2193 u44 44) u59 59),Z3200,Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2229633 ok2229633)
