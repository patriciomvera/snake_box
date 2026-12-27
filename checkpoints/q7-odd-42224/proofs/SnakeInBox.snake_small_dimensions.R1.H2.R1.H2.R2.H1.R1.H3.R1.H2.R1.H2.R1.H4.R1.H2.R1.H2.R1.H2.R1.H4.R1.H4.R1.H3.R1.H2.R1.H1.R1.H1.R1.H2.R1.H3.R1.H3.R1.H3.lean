import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2479010 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1761367) (lf 139104127393965)) (node (lf 7748434236364146507923) (lf 409620) (lf 9224371956933029675162) (lf 16980549845)) (node (lf 120409073885339) (lf 1144016572148727966) (lf 123709890896033) (lf 17114718431)) (node (lf 15235063971) (lf 5436448837) (lf 7047274537) (lf 102265050841116))) (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488486540) (lf 9076798001593970114710) (lf 1144046262788341934)) (node (lf 954846693886673028) (lf 16577388695) (lf 139103053766869) (lf 17114783927)) (node (lf 103914654638229) (lf 1459221260487196741) (lf 15504007331) (lf 3244363)) (node (lf 125905692565637) (lf 62128917192777) (lf 128108608430249) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 5973385241) (lf 1085498367919587504)) (node (lf 1253401) (lf 9224218816401005428890) (lf 9298154428528259072156) (lf 17114816731)) (node (lf 1302683) (lf 127008023060679) (lf 9003056068993060733092) (lf 1277980)) (node (lf 1035927981531660455) (lf 5839167571) (lf 16040943787) (lf 126455380754476))) (node (node (lf 11879456909) (lf 132503030800529) (lf 1008925627905638552) (lf 2023669)) (node (lf 101715631349897) (lf 17114341563) (lf 1144037465621446814) (lf 1139548161054703836)) (node (lf 123708011454623) (lf 119310502125705) (lf 135805189808295) (lf 92369177608216)) (node (lf 8560081976655523119240) (lf 414379549934518292) (lf 110016382146554406048989228) (lf 109963645616186)))) (node (node (node (node (lf 9463472261) (lf 123158724870216) (lf 9463472261) (lf 9463472261)) (lf 216197523944275980) (lf 64877494992983) (lf 69826572574823)) (node (lf 5704458261) (lf 1499191) (lf 68725718605853) (lf 1040503)) (node (lf 981871590655615122) (lf 4362469408) (lf 1013431976714764448) (lf 3227925)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 7047258185) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 131955757547606) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 5973401685) (lf 508967238281003088)) (node (lf 118207768879251) (lf 101717107875993) (lf 139103322218709) (lf 2056315)) (node (lf 121508719730829) (lf 125908377215173) (lf 59930430971941) (lf 3178833)) (node (lf 1026915284316102788) (lf 132506252353741) (lf 132506789159081) (lf 126455112319016))) (node (node (node (lf 112710479093893) (lf 139654083887216) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849709) (lf 5973286937) (lf 1085497268139327664)) (node (lf 5905842201) (lf 103916399599773) (lf 1576312652513886294) (lf 2072701)) (node (lf 1826975) (lf 1646665) (lf 531485236149411938) (lf 1523770)) (node (lf 6979657764) (lf 14698586323) (lf 1941613) (lf 102266795671606))) (node (node (lf 14026940553) (lf 1466419) (lf 1794139) (lf 2007219)) (node (lf 6789122479188201341064) (lf 17114341551) (lf 53332689952801) (lf 9335178535360133824700)) (node (lf 106113677893777) (lf 128107668971721) (lf 9076843046387410583718) (lf 105563317338136)) (node (lf 1400875) (lf 121510330785941) (lf 139104127639781) (lf 125356808634426)))) (node (node (node (node (lf 10000375941) (lf 138551887888456) (lf 10000375941) (lf 10000375941)) (lf 103915728511141) (lf 122609976631495) (lf 132507192090799)) (node (lf 117108257235091) (lf 966711) (lf 68725987057693) (lf 8523800679)) (node (lf 18143888236565) (lf 12953559201) (lf 1859683) (lf 3326241)) (node (lf 6778331173) (lf 14832738501) (lf 7584161833) (lf 131951865233436))) (node (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 1433771) (lf 53332287348761) (lf 132507192107241)) (node (lf 100615985488019) (lf 101717040758936) (lf 139103322218653) (lf 8389615675)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 468429893160960036) (lf 3318163)) (node (lf 100617059377319) (lf 123709085524113) (lf 1080992018976014504) (lf 100067101294636))) (node (node (lf 918828891648401540) (lf 106114751766697) (lf 123709622509769) (lf 974899)) (node (lf 101715094462613) (lf 139101174472877) (lf 140202833862871) (lf 68727664902236)) (node (lf 53330676293661) (lf 468422745127460932) (lf 131407277777095) (lf 1753174)) (node (lf 92919941079177) (lf 14698569875) (lf 68727060930661) (lf 117659958689846))) (node (node (lf 7674638256168252833928) (lf 12550856883) (lf 14832853203) (lf 2056419)) (node (lf 7969822190145161576584) (lf 17114292407) (lf 436900846807679008) (lf 69827176611950)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 62129454243941) (lf 123155503644696)) (node (lf 129204227498147) (lf 119311307415701) (lf 132507057823949) (lf 139650460008506)))) (node (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 130304812884109) (lf 8191327264458147414166) (lf 140203773485287)) (node (lf 117108257235077) (lf 12282388647) (lf 105180088500219139439820828) (lf 7986798647)) (node (lf 86322065875085) (lf 1613893) (lf 15504023779) (lf 3350935)) (node (lf 125905692565667) (lf 14832738445) (lf 128108608659657) (lf 100066832859176))) (node (node (node (lf 900812294652502148) (lf 126459138850916) (lf 900812294652502148) (lf 900812294652502148)) (lf 1958063) (lf 53332287332425) (lf 132507057856721)) (node (lf 819742003801809042) (lf 12685107371) (lf 139103053652125) (lf 16980599019)) (node (lf 10805829783) (lf 954875284611965060) (lf 130307766132901) (lf 3252619)) (node (lf 127005875298467) (lf 1008921229187940496) (lf 16040960235) (lf 116559775957036))) (node (node (lf 1433759) (lf 132504104607917) (lf 123709622493337) (lf 811091)) (node (lf 101715631349909) (lf 1135011022429847708) (lf 122610245099679) (lf 139104664527069)) (node (lf 106113677910173) (lf 110514274869385) (lf 127008828350631) (lf 1966192)) (node (lf 128104984289445) (lf 51132995510293) (lf 62129722466349) (lf 131953610063926))) (node (node (lf 14161191059) (lf 12550824083) (lf 16846151899) (lf 1859763)) (node (lf 102815008792731) (lf 17114259615) (lf 123710025179345) (lf 17114816751)) (node (lf 8265006124671624773776) (lf 1794253) (lf 7584161895) (lf 139648178307096)) (node (lf 837765199746654370) (lf 9003002018649834406036) (lf 132507057627309) (lf 123158187999296))))) (node (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 531476438982516818) (lf 8855504637150434525356)) (node (lf 1220629) (lf 3355738132) (lf 1810525) (lf 16443547861)) (node (lf 120409073901723) (lf 1581121) (lf 123709622460577) (lf 1148555360443678942)) (node (lf 11476983971) (lf 6241787981) (lf 7584161893) (lf 105563585773596))) (node (node (node (lf 110510650499205) (lf 123159664394326) (lf 110510650499205) (lf 110510650499205)) (lf 8707709974640019669132) (lf 1777753) (lf 1144045712696983726)) (node (lf 954848892909928580) (lf 9076626847213796245654) (lf 121510733455517) (lf 16577781975)) (node (lf 103914386137229) (lf 117111747322053) (lf 15772442787) (lf 3260747)) (node (lf 774711505958748292) (lf 1513271052884082760) (lf 132506789388489) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 6510288969) (lf 8892402629997261095088)) (node (lf 2147688468) (lf 106115557187757) (lf 9298167940976408625308) (lf 17114816699)) (node (lf 14966579355) (lf 14362935495) (lf 9003074083391570215076) (lf 1376296)) (node (lf 1035927981531652258) (lf 6107603027) (lf 15772442795) (lf 131952938975276))) (node (node (lf 14026940557) (lf 132504104607889) (lf 977398781112287384) (lf 2056437)) (node (lf 119307817394313) (lf 12953510063) (lf 1144036915530088606) (lf 1139548161054703804)) (node (lf 88521223381137) (lf 128106595147913) (lf 9076870068535266394310) (lf 94568200896536)) (node (lf 8560118005452542083208) (lf 121510599237843) (lf 132507057873125) (lf 116560715481146)))) (node (node (node (node (lf 10000343173) (lf 125357748158536) (lf 10000343173) (lf 10000343173)) (lf 486415151055273996) (lf 119311441748167) (lf 1648379043718709350)) (node (lf 5704491029) (lf 7919296562) (lf 68725987057749) (lf 974951)) (node (lf 981886983952629915) (lf 4362469408) (lf 1013431976714698912) (lf 3326229)) (node (lf 1351717) (lf 14027432133) (lf 7047258153) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 1450159) (lf 48934106603545) (lf 508967238281003056)) (node (lf 100615985504407) (lf 106115288604825) (lf 123709890928797) (lf 8523849851)) (node (lf 6936696433977169445004) (lf 117111478853765) (lf 59930162274341) (lf 3277149)) (node (lf 96218610196643) (lf 123709085556881) (lf 1080992019110461640) (lf 131952670539816))) (node (node (node (lf 112711552966797) (lf 139654889193596) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 123709622509781) (lf 1007735)) (node (lf 48380659310612) (lf 139100906021037) (lf 123710025195735) (lf 68727664902236)) (node (lf 1318945) (lf 468422745127460932) (lf 531485236149411938) (lf 1572928)) (node (lf 6979715113) (lf 14295916691) (lf 68727060930667) (lf 105565330604086))) (node (node (lf 11879587985) (lf 450611) (lf 6376104027) (lf 2056439)) (node (lf 7969714099905612644488) (lf 17114341535) (lf 53332555735073) (lf 1139544861982818492)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 163834346553387) (lf 121510599237829) (lf 130307900350637) (lf 126456320278586)))) (node (node (node (node (lf 11074117765) (lf 139651399532616) (lf 11074117765) (lf 11074117765)) (lf 130304007577765) (lf 135804653068487) (lf 140203907735783)) (node (lf 117108525670547) (lf 12416639155) (lf 68725718556749) (lf 8523800663)) (node (lf 414348759850450956) (lf 12953526449) (lf 6913040483) (lf 3244331)) (node (lf 6778363941) (lf 15906480325) (lf 62129453998121) (lf 138548935098396))) (node (node (node (lf 756688309946753156) (lf 131956428636256) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452267) (lf 5973401673) (lf 132507192107217)) (node (lf 118208171532435) (lf 1531963) (lf 139103053717709) (lf 8523833451)) (node (lf 8117414155484147122316) (lf 125907840311429) (lf 486445941139210276) (lf 3309933)) (node (lf 127005338443943) (lf 132505178546321) (lf 7449976939) (lf 102266124582956))) (node (node (lf 918828892453707908) (lf 97318390276241) (lf 123709622509721) (lf 1007715)) (node (lf 119307817394327) (lf 139101174472861) (lf 123710025162911) (lf 8389492828)) (node (lf 53330676293657) (lf 114912455614661) (lf 128108608413863) (lf 1835104)) (node (lf 128104447402149) (lf 981902380739747986) (lf 62129722662957) (lf 123157516910646))) (node (node (lf 10134659219) (lf 12282388643) (lf 16846135515) (lf 2056403)) (node (lf 7969822190145161560200) (lf 17114292399) (lf 436899747296051232) (lf 69827176611934)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 7047274597) (lf 125354526933016)) (node (lf 129205167038635) (lf 121510330671253) (lf 132507057823917) (lf 109964048269376)))) (node (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 9076798002144061571222) (lf 131407411994799)) (node (lf 117108525670533) (lf 12282388631) (lf 123709890978005) (lf 7986667575)) (node (lf 103914386186389) (lf 55531042054213) (lf 15772459235) (lf 3178821)) (node (lf 95119098552453) (lf 15906480269) (lf 128108608659625) (lf 102265856147496))) (node (node (node (lf 1155085) (lf 131956697071716) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 6510288981) (lf 132507057856689)) (node (lf 963857191877664914) (lf 12685107355) (lf 9298167940976811344076) (lf 16980599003)) (node (lf 1319071) (lf 1026932878649892996) (lf 9003074085041039229124) (lf 3187075)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 15906726115) (lf 117659287601196))) (node (node (lf 11678236816) (lf 132503030833297) (lf 119311307448473) (lf 811059)) (node (lf 101715094446217) (lf 12953542839) (lf 140202699579551) (lf 139104664527037)) (node (lf 123705863954589) (lf 119311039013063) (lf 135805726941383) (lf 2064508)) (node (lf 101716168319113) (lf 414379549934633028) (lf 68726792429645) (lf 138550679928886))) (node (node (lf 10403111059) (lf 837769598262853778) (lf 14967070875) (lf 1728691)) (node (lf 120407194837147) (lf 864793395251757214) (lf 123710025179297) (lf 17114816735)) (node (lf 11208532131) (lf 1925325) (lf 62129454243913) (lf 92369446043676)) (node (lf 1053937981860438178) (lf 9002984002601856041108) (lf 139104127590605) (lf 125357211287616))))) (node (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 26941055082509) (lf 531476438982516818) (lf 1957999)) (node (lf 1946361877) (lf 3355738132) (lf 68725987057755) (lf 138554908639444)) (node (lf 120409073868947) (lf 532528) (lf 1013431976714764496) (lf 3187075)) (node (lf 12013854883) (lf 7315529805) (lf 62129454227529) (lf 109961632350236))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 53332287348821) (lf 1974385)) (node (lf 954848893111279748) (lf 106115288719529) (lf 139103053766813) (lf 16577781943)) (node (lf 121506572181645) (lf 125907840344261) (lf 1876069) (lf 3293515)) (node (lf 1026915284316102818) (lf 132505178579145) (lf 132506789388457) (lf 123156577386536))) (node (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 1369155862660481064) (lf 53332287234073) (lf 1085498367919390896)) (node (lf 48380659310612) (lf 106115557187741) (lf 1826911) (lf 16846250171)) (node (lf 1302679) (lf 15436677319) (lf 9003074085041038983332) (lf 1409068)) (node (lf 1384489) (lf 6107619411) (lf 16846250155) (lf 138550008840236))) (node (node (lf 10805715081) (lf 7084346957107568115856) (lf 1008925627905540248) (lf 2007267)) (node (lf 119309428072601) (lf 12953510047) (lf 1843297) (lf 1139548161054572732)) (node (lf 106113677893785) (lf 128107132035269) (lf 9076870068535266394278) (lf 100065759117336)) (node (lf 8560118009301034123400) (lf 119311307530437) (lf 139104396091627) (lf 117660227125306)))) (node (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (lf 103915728511147) (lf 122610110881991) (lf 132507192090855)) (node (lf 1243039678521868309) (lf 7919296562) (lf 53332555767837) (lf 974935)) (node (lf 981886983952621714) (lf 12953559225) (lf 1013431976446263456) (lf 3211553)) (node (lf 3020234789) (lf 14832771277) (lf 57731139051561) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 53332287348809) (lf 508967238012370992)) (node (lf 118208171548823) (lf 105565532897448) (lf 139103322218701) (lf 8389615723)) (node (lf 8117288054694580748428) (lf 125907571875973) (lf 486445941139456068) (lf 3211615)) (node (lf 100616656707747) (lf 132505178579089) (lf 1049465172316979368) (lf 138549740404776))) (node (node (lf 774704907479523460) (lf 132503030849705) (lf 119311441764553) (lf 974947)) (node (lf 88520954929301) (lf 139100906021021) (lf 140202833862875) (lf 8389607532)) (node (lf 35736342732825) (lf 57180510822468) (lf 64878166204514) (lf 1638472)) (node (lf 57177826205732) (lf 14698602707) (lf 68726792478821) (lf 109963377180726))) (node (node (lf 14027071633) (lf 483379) (lf 6241869907) (lf 2023651)) (node (lf 7969822190145161576596) (lf 12550856879) (lf 436900847076180048) (lf 2089087)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 96218878664867) (lf 134705007239381) (lf 139104127639725) (lf 131953878499386)))) (node (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 103915460010125) (lf 122609976533143) (lf 132507192058031)) (node (lf 86321931657349) (lf 12416639143) (lf 68725718556701) (lf 8523800631)) (node (lf 103914654638235) (lf 12953526433) (lf 7181475939) (lf 3260721)) (node (lf 95119098552483) (lf 13758931085) (lf 7047028777) (lf 139648446742556))) (node (node (node (lf 900803498022609028) (lf 138553498501216) (lf 900803498022609028) (lf 900803498022609028)) (lf 1433767) (lf 48934106505241) (lf 132507192107185)) (node (lf 118209782145171) (lf 67074169126954) (lf 121510330736797) (lf 8523833403)) (node (lf 8117414157133615890572) (lf 125908377182341) (lf 125909316706469) (lf 3211631)) (node (lf 127005875314855) (lf 132506252353681) (lf 7315742819) (lf 105564659515436))) (node (node (lf 1302673) (lf 132503030833321) (lf 119311441666201) (lf 1007699)) (node (lf 119307280507017) (lf 139100905906333) (lf 140202833862815) (lf 139105067180253)) (node (lf 1297089471455658008) (lf 119310502125765) (lf 131407143526599) (lf 1867876)) (node (lf 101716705222823) (lf 1744981) (lf 68727060930637) (lf 125356540198966))) (node (node (lf 10403094675) (lf 12282388627) (lf 14832853147) (lf 2056371)) (node (lf 1269787) (lf 17114292383) (lf 123710025212121) (lf 69827176546398)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 57731273498697) (lf 131951596797976)) (node (lf 129204361715875) (lf 9003002018649834406084) (lf 139104396091597) (lf 116561118134336)))) (node (node (node (node (lf 7231862348606289805445) (lf 131955623329876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486564) (lf 9076770979996205891734) (lf 140203773452463)) (node (lf 702645114753925252) (lf 12282290327) (lf 139103322218715) (lf 17114783975)) (node (lf 121506572230805) (lf 1459212463857270853) (lf 15369789603) (lf 3162443)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 132506789404873) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 53332287332377) (lf 132507057660081)) (node (lf 963870386419859607) (lf 12550758555) (lf 8265136760400524181660) (lf 16980598971)) (node (lf 14966595743) (lf 1026937276696404100) (lf 9003074085041039229092) (lf 3219847)) (node (lf 819750800968704162) (lf 1080987069898653840) (lf 15906726059) (lf 123156845821996))) (node (node (lf 9731940489) (lf 106114751733905) (lf 123709622395033) (lf 679987)) (node (lf 119307280490633) (lf 12953542831) (lf 1008928926708973726) (lf 139104664395965)) (node (lf 106113677910169) (lf 128107132035271) (lf 135805726941351) (lf 2080894)) (node (lf 6789194545579406164104) (lf 414379549934632980) (lf 68726792429613) (lf 139650191573046))) (node (node (lf 12013723795) (lf 3422855189) (lf 14698569883) (lf 9224480056518695862450)) (node (lf 102814874558611) (lf 1144019870952046750) (lf 123709890961617) (lf 17114783983)) (node (lf 11476967587) (lf 1925339) (lf 62129454243881) (lf 94568469331996)) (node (lf 1053944579064430763) (lf 9003002017000365523092) (lf 139104127590573) (lf 126456722931776))))) (node (node (node (node (node (lf 10872832132) (lf 117661166649416) (lf 10872832132) (lf 10872832132)) (lf 59926672416805) (lf 64877092331602) (lf 62129856929895)) (node (lf 46731190542357) (lf 294932) (lf 68725718605909) (lf 2023543)) (node (lf 837756402579759250) (lf 532512) (lf 8302034753247350751392) (lf 3285391)) (node (lf 15235080355) (lf 6241755205) (lf 62129454227497) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 48934106603593) (lf 62129856946225)) (node (lf 100615582834835) (lf 106115288719513) (lf 123709890928845) (lf 16577650871)) (node (lf 121508719730837) (lf 112713432342661) (lf 59930162520101) (lf 3342667)) (node (lf 1026915284114751620) (lf 114912724066449) (lf 128108474212521) (lf 125355600674856))) (node (node (node (lf 95118293049477) (lf 138554572243056) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783085) (lf 6510288921) (lf 1085498367650955440)) (node (lf 5905784852) (lf 139101174472891) (lf 69825498701911) (lf 16846119099)) (node (lf 14966579351) (lf 15436792007) (lf 1892455) (lf 1490998)) (node (lf 57177826205732) (lf 14430150867) (lf 9224444023324234498218) (lf 139649520484396))) (node (node (lf 11879456905) (lf 8855301943827497287824) (lf 1008925627771322520) (lf 2007251)) (node (lf 119309428007049) (lf 17114341559) (lf 53332690051105) (lf 1139548160517701820)) (node (lf 123705863938201) (lf 119310502109321) (lf 8781695141208057757862) (lf 102264782405656)) (node (lf 8560118009301034107016) (lf 121510330785989) (lf 132507057873069) (lf 123157785346106)))) (node (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (lf 103915460059301) (lf 122610110881943) (lf 140203907735787)) (node (lf 86321931657363) (lf 7919296562) (lf 68725987057741) (lf 974903)) (node (lf 1286173) (lf 12953559217) (lf 1013430876934635680) (lf 3277089)) (node (lf 55528357437477) (lf 15906513101) (lf 7584161865) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 125359358771296) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 6510288983) (lf 508966138500743216)) (node (lf 118209782161559) (lf 105565532897432) (lf 123709890863261) (lf 8389615707)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 486445941139456036) (lf 3277151)) (node (lf 127004935774371) (lf 132506252353737) (lf 1080992019110232232) (lf 139649252048936))) (node (node (lf 918820095555379332) (lf 132504104607919) (lf 119311441764505) (lf 974931)) (node (lf 84122774184073) (lf 106115557073053) (lf 123710025195679) (lf 8389607516)) (node (lf 53328528777241) (lf 57180510879817) (lf 64878568865895) (lf 1736788)) (node (lf 97318121824421) (lf 14430134419) (lf 68726792478765) (lf 116560447045686))) (node (node (lf 14027202705) (lf 3959873587) (lf 14967087323) (lf 2023635)) (node (lf 7969822186296669536392) (lf 12550856863) (lf 436900847076180000) (lf 572024230805094494)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 1908841) (lf 117657945423896)) (node (lf 102815948431523) (lf 121510599237781) (lf 139104396091621) (lf 138550948364346)))) (node (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 9076798002144061571270) (lf 140203907735727)) (node (lf 117108525703317) (lf 12416639127) (lf 68725718491165) (lf 7986798679)) (node (lf 121506840682651) (lf 869298094524989600) (lf 7181492323) (lf 3326257)) (node (lf 125905424130211) (lf 15906611405) (lf 132506789404901) (lf 94569274638376))) (node (node (node (lf 900812294115631236) (lf 139653010145376) (lf 900812294115631236) (lf 900812294115631236)) (lf 16040452263) (lf 5973401625) (lf 132507192074449)) (node (lf 118209782210711) (lf 67074169126938) (lf 139103053717661) (lf 17114833147)) (node (lf 10805829787) (lf 1026937276964864197) (lf 130307766132933) (lf 3285391)) (node (lf 100617059360931) (lf 1080987069898653896) (lf 7315742763) (lf 109962706092076))) (node (node (lf 1433745) (lf 106114751766673) (lf 123709622493385) (lf 1007667)) (node (lf 88520954912905) (lf 864795044787617948) (lf 140202699612375) (lf 139105067180221)) (node (lf 88521357631641) (lf 128106595147973) (lf 131407143526567) (lf 1884262)) (node (lf 101716168335497) (lf 46734814781461) (lf 68727060930605) (lf 126456051843126))) (node (node (lf 12013707411) (lf 12550824099) (lf 14967070931) (lf 1859795)) (node (lf 87421711769747) (lf 17114259631) (lf 123710025212113) (lf 69826908110942)) (node (lf 7084274890716363292816) (lf 181426532859980) (lf 57731273498665) (lf 138548666662936)) (node (lf 129205167022243) (lf 8117540287063797563540) (lf 139104396091565) (lf 117660629778496)))) (node (node (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 1144046262788374702)) (node (lf 954848893111279762) (lf 16577388711) (lf 123709890977949) (lf 17114783959)) (node (lf 121506572230797) (lf 1459221259950293061) (lf 15772475619) (lf 3195211)) (node (lf 125905424130181) (lf 1712209) (lf 132506789404841) (lf 109962437656616))) (node (node (node (lf 95117487743109) (lf 139653278580836) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 5973385289) (lf 1085498367919587536)) (node (lf 963870386419851410) (lf 16845856923) (lf 9298167940976811344028) (lf 17114816747)) (node (lf 10671579287) (lf 1026937276964839556) (lf 8707908163813707907236) (lf 1245208)) (node (lf 1035923583082487970) (lf 1728595) (lf 16846282987) (lf 125355869110316))) (node (node (lf 10805715085) (lf 132504104607913) (lf 1008925627905638600) (lf 549504032302579762)) (node (lf 119309428007061) (lf 12953542815) (lf 1144037465621479582) (lf 139104127525053)) (node (lf 123705863954585) (lf 114912455614601) (lf 131407143297191) (lf 85772107743256)) (node (lf 8560118009301034123428) (lf 396363501956268052) (lf 68726792233005) (lf 105565599039546))) (node (node (lf 12013756563) (lf 409636) (lf 16846119067) (lf 16980549861)) (node (lf 120407060603027) (lf 1144019870683611294) (lf 123709890961569) (lf 17114783967)) (node (lf 12013838499) (lf 15705260236) (lf 7047274569) (lf 100066027552796)) (node (lf 1053944579064422562) (lf 9003002018649834291348) (lf 130307497500845) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p2479010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d429d4a1f90ea0ff250bc6730cc6285a50ec191110d286e339866307ea037c1fe4a198ce6198c22c8a178a1e0e2c1fa4a1582860432509c04b044528460a8830a941f0f041ee4a0d872a150a505c23d039928262cb853c940f0e842794a05816a0a8a501c68f0fb91c8639083769403053418349ff8a2614b24fec0af0839161618d85850a6510f621e81530189274603d89d093f7022c24689f988720c6c1f046eb90b60b4c37549f7829e032a4fac165026927ce3e389f18326221a422c68b108927be45387c693db166c29e49eb8316221a4f4c31b0a59279e045889693c7022414149df8d7a1adc3f8826d126e1ae433189df0106022c04487950ef2216c4f1880313ce1bac16a87c713d2213442449e98ce2198c455827f0f5e062c0c9883f0b4a14f24f3c6b70d72216c49b85f50dae0e6c3008849026a1f1c12089e582960c2a4f1c2d302ca2786373839b0269277e35b86bd112e1fc24eec25f0c91276e2d4864893b3029c0034973926e1ae4339866312e5275e19380110739275613688748e570cbc2a147238e561c1e1bb87070e45274e025822493a304fc08649cf8892031a43dc67f0ce2146c43d86e0939b194c29749cb859607cc11149c984da22aa4e3c9a1033e078c29e85410726003c19c48b182be22c24e2c0af054603b4078800b1189270e2c989c187420d3a4dfc0af054526f628c86a3068216642b449bb8bae21aa4dcc52f0ca61b324dbc577038d24d649a86e3072224da4d2c4a1134906a60448286834b069400181a8936b0e5c2de837e936701d423a81089363174436649af833e078a4d6c13d135701ac02d49a98342066400349a7865e0fd24d2c3c907f9268e28c83290b3215024d0c683033e0cd42a0499f8c261a7443285630e0613441a1499d815a106a4cdc6130c8e26661758970932f19fc35b85190c3217a42b285c70a7a06bc0d982e1033a07e24cac60f1327179431f49918c1a147c2b1498f899626361e68416931702ac02d498982960c1a4c3c26b114d26161e483f49307120c3674981849a016a4bfc6ab0d9525f62f1897b8a3614ea4bcc1b50ad125de04c83fa92eb009c195837092e7220c19183f492e3098c127805a8e770ecc02d471d80d608b402d431f86ee0c7c38e873b0e351c16382871d06ed25be0578341083925b630484c70de925ae289852e92d30d1c2d0834292cf1aac36649658b7208e430f49358dce1b942f285f51269258e1a089130cee15a24b0c14308f6137a4afc3c108091bde140865d07bd1bd637b864b0de9257632886570de5256e020894a92b3185c126864692af05940b387f892ab094449d49538d2a0a32373c6e70cc61baa4a8c26b0f31253e32b86ce929b134c02d494b85da0bbc02d4949846a07924a3c3290a752516304862892870d0421049418e3e0dda49fc2f305ea016a49ec26d0509231613988c4927706540ee492783de0b02480c0970b6f12dc34083c707f10b7616e89008417131c3794209858204ec49341eb8412082c2db81ea927319dc1fc49378d7224d635d837e92671a04498c4b705a61b92497c3af08ba143a496c2e905d6016a495c1e502f6079a494c27904ee001a493c23100b524960cb81e292470b4447849218a3214ea48fc87f0f3124762fe853c923717bc29e491987260e443704917836a078a48ac6b70dc1244e1a086a30839244635585dd0d99243e35886ce921b04ec18b490b8d060ca42a04909835a09cc151490790fe1f3a482c68f1119240e43f87d292030b7c02d48ff845623f609d805a91f7092c0d881e491f3092c02d48f783ce07940bd81a691eb0f241fc48f386e60dc41c5833e91e31b8c37586b91105237e34186770a3a237c1fd48ef8be609641d7864891db1a7c20d48eb91d6094412a87fe91d71ed412f87c291d319fc2fe86e291cf116c04880ee91cb0ebc1b948e38a2615cc29848e1875e143a46fc091000d23761e5808091b710a41ef48d98f3a05cc3d243e58cee0f942a048d789560fe246ac4b70dc9234e25483f891a30f1c20e48cf81ea0ada466c5190b361592465c13f00f602e2464c14d0615231e26286ee918b09d400348c3878e106a460c4b70dd122fe0a08480917b12bc24f837e917710dc40348b9831a1eda45bc3c7082d22d604883cb07f122ce13f818b03cd22c60b8805a901b1604406454b8d32152c32d828e915f010411248ad831609fa455c18d04fd22a60208070914f064c13f48a58306070a451c6530a9522860b0817500b5227e2e486d0913b144c2a5489b8d320a32438c2ab05d6097c02d802b10e122660c8827e912f09b41404895844a08840be81fe9127129c1bf489182a60c1a447c68b111b09ac146488b82a20c1a444c513031e14ba443c26d04fd2216135828091071284440c4b306fd21fe135828290fb0b9c17882d690f71274256837e90f3064c297487789521b8243ac083050121ce2e486cc90e307940f3817b038521be11d830490db0ed4130864690d71ac4366486981160a02433c2c9057a0882432c6bf0d820dfa431c16b02b6016a430c59f036a079242fc7e10fd21f8c42ec31b07b5216e25284b906fd2166202865d0519215e42b842f0886201a42bc8230866202242ac42f088e1dba429c815085e205a428c32907e9213e42788390af220ea427c5830ae62102426c2410609) (ReplayFast.packedGroup 6 0xdfa08fc047023e24a416043d78cb20f5c29849c58152106a4a6c5c90a8b120c3694159890629dc0ac8a810a8a29f44014545890629f42a248b3890629f22a2c8b30906204c2a287dd0906243c16d87f08a8b10fc135854506320c6c41f86d3115609fc2e487af0316169429f461b8d0e1a24346868f108a1de441687dd0b3a2a5422a8a47068202bc30d82a7138a107c01681bb129922ce241894f0d9e1b4c35585dd0ef220fc2d188ab0f5e0aac018825f11652a6e3238649072e16e41bf4a9582ca05cc25f4a89802e028a540c15909062a0453e88489503120c5404a798c0a1bc2523c4550d460d044cd84bb145f11c42378416908b1a24422461b88ba1a8c1a0898f13360dcc517837f09ee0ec430d8a9b083d266e1c8838d06d5219617282e300b507a616d879a82b3120c4328a9502b207a454b8a810f552366268850d076224b20f4ca810fb105660ac8a9d152a219453b81e911b22aac13f48d9875e13940c6899f0ec223642d1845d15421434323864908de2a224a8c59d133507a624181e912a2267c51687d50bba1b4413f499f832606343d3499b948e266a4a8c5970a32266c1d4899e83d32544553843f14f2022c55485ad03d209ac55241e991562a8c35f85e30a36171c0f482e10f361ac415a4aa58f3227245524aa995522aae135826d15492aa645588a715461e9c2f18a470c7d2a9e3cf8a970f9925463078aa701160a1c140818d12a12a9e551818d139228b4552c2e10f912a8e45e877a901b20342ca857f0f512036406879e954305cc22e850d09aa25c254eca9510ca1e743e58a97831a28b254ac86505ce1e7417889c90fbd21c64e4876690cb056453b887110ca0b9c3b448f984ba23e2432c2e7152a08042418a9710ca05c454f486595420aa43508483153a13f427a8a9f04c22a4c1cc88650e06183c1bf849f00a6004400980e9053a0772550c02b153f0bdc17c805a953b03cc0788083015e283c3fb4a9585521a84211843f08521fcc3fb803109a202bc078841b02e219ec47e4a85815e03c2438c87102b229dc2418a85152a120c54b82010d9213f428082ab125a0974015831701e60b8409382d8953702b402d4a8590e229dc2418a9510e205641008483152e2a1412e892c953318641bf4a858d922a62438c15914ee0804364887104be291c5428a9982e60aac18b82e105b204a44968a93805601c2542ca4704be120c3b2826b05c21d9c3588a85113e1922544c3970c1e0dfa542c5a504fe29660c98772948f0ed449648718f9609ac43888690f0521c60ac84af093e0dfc307886504d628b4453818b0ff616942f1851b0c7e14f427b84c38cc21c0a0acca770906130c21d8a8515262a640ac879d0b4a2a1c2a2818b0632291c29f41598d920f5424184bf02b22a6c4388a850e8521c6155825f062e049c094825f0b4a0aac17582e705d2016c4388a890056146452c80f300e20d6c1a14a9b85c2243c3b34159897e05a40ac82e900b52a662418a990906243c36985dd05c21fa254cc7fb03262a1a54bca810ffd2a5654087749527120c3698a918bae1d622a2c6cf0caa0f6a29fc5450cca14fa547c3c1080d2a362ee85d710752a2e0d9861d0ac92a2612e802b01d2079c49580a9033e001a543c94f04fd2a164a788aa8987130c3fc4a838b4614ea261c2e7120a1f4a25fc4c306f212fa4d7c029135d2a062eb86d294ff19441404a7d8d561b3a53dc51914b129e62418a2094ef120c2208089144129d64a7828094e7146428d862294e317040fd4a6f8cfe067c29e4a6d832a07bc10d4a6b83de0622534c6610cca06cc30a856494cf098401781e492f31984332897894cb1aac3794a638082298a4adc94b12b6298e0b1813494c3195c1404a5f836a297601881e494b70c641ed4a598d3a184c2b14a578d3a148433e4a558cd61984529c5f50dc1294620e841f079a137a527c08b144328841404a4d8d0212dc525c3fd07ee0f1c2324a4989221b3a393c72706ed291e2e486d2948b17243744a43896e0fe2520c3c7089a0fe251fc4a1090123f6151823511f928f6330866706c3106c1b084209477169441f43ff810a032a1fbc3f70cce0ffa51cc095146f023c00346d18cae1b4251ac3c1084e28ce18d83de946300c41b84a2f8682263c2b1851f06fd28b6135827e9457064443f49ff863627fa511c283144319741ee428d8d360a3250cc16905b9285e12b824700b527ce22289f693df090418549238d6e1ae44ef8821110624dc35e89230fe11bae35b86b913be208444189370d7a1fc4375883f12470cbc51146eb8d6e198c49b89df10421bac40189230f8e1af44f887f09247180449146eb8dd60c1a41bc23d06151bae35b86bd0fe2275435b89df10421bac3bc86630d721af43f8893704da220c0a58a19106e27cc3ca8151100619cc1fe8393065e23c441f82d113dd27ce35b893713be208435c88830dd61de435e87f10ce6198c04b83fd07260cbc478883f05aa27ca375c6b713be208449b86b91106052c33186bb0d7a1bac41b8a1708ae204c51084230fe219cc136828101060ff4514c3190699288635b89df104224dc2c48a21065e20fa513c085112d28960a484e28dd7052c0a781530f2a200c37582d3073604c40a0813500ea0432511c6730cc627541fe4a218d6e24dc33886630ade163c2c48849107e)) (q (ReplayFast.packedGroup 6 0x1d220acc2cf05ba010453181590262020c04780950316219c2e488ff15b6240c38f804102b2247c020815903161c3c14187d90cb626a42c8852f0fa9247e0c5891e9207062c4814adb891610ec51148ff94da001a035c06b11fd2b6628e818895af19c42b24ad58cb614ba569c8970fbd2b460208159026a04c400b80fd01412b3e2978acd8cb60a0a55dc49515752b2e129805a9593122c53e4a4784b6092402d48a983e2062239bc48b121d1cd62ff85eb06fd1c7e0208a63076a143c06e80708e2b1314379460b86ee182c38f873d0e691c3e164804114c605640418a4682b30b2409882bd0435049638a87370e1d047e0ac811f024a22a43da4abf80562a4c07983990022014a454c48305b6243c3d94125823e22a409249b5872e0e6411048a989060b9c16d88a8824b04942418abb0f0522f60c5821a824b047c09288bd157e26d255cc0af083126d64da889f0e9126d6241890f05b60b3c24f848310ca010455c876708820224511818b044a26d410d4ab9859e05b446cc2a7062d22f60928ab9045622f408f84831592096c02087ff11b209c416486c503e60bc4160880301fa25fc2e485d1044626a43fd4ac9823e120c02d82ef11b12b1e01880f29573049408f848315720b2446c4ab9893e120c55c85c9136a25fc40182f1153e1f7c020826d115a086a55cc4831572236254ac25710c927a6136895781120a02092c11f13d20494211843b0fce266454a80af12ae0a9c562c0f1158700b44324125824a2192560c191107527a64f487df157f120c48749e9823e0bc4459880291b3243c3ef489b8be614fa08fc159023e1d123f5c187030b061433e411f8906047c482889a863f10fc3f0411f91b20c7c24189e9120a1f343f58483023e1dfc55dc08b14e9047e161889f117a1b140f9811f1572086c2e485e70bd6062c3ec85850fa92ae645e81f30d8a047c11049e991b20c7c24187f3087e293c3c188bd02ce243c3ef82c903e61b1408f8ab9044617242f385eb0d961ffc3fd86530b1e27a255cc2c9087e062c5118083025603f44d487fb0b120c6c1ebc3d707b5047e164811e91b323640ac8744956f184c32048d98906243c46c874895471464351856c91b31d2c18f88d9152b10fc21d880891b3049416e471b8be6067429f44bf8c0a190218fc1590e960c7c25f88d90ca21a3c38d886902da1dfa477ca4f0e812366241888d1137226c3b2489f84ae0b7244dc08914e9225602b805506011e9644f8220897f0f543648a950e3612fc44687b08e37186c46c8a02897f12fc12b871a883f18242a74419883219bc20f44bf8d920f5425f871b925a0b7424188a889831a8c1a0841e897f117454a83b1005a23bc237850c863f05643a584c10692120c3d28999097e1ec43e18763011221fc1ee83e10caa0f0c365852b0b96175418f455d8e0a1c6a25fc99909061574092c6c907aa12fc167805702d2095c0208125025611d425d837b072e219c44a47a582b21d143d2874a8fd7243c3e447a58f4a120c3f547a58d920f5425f82cf152a015c12b802d008201c41c684bb08ea04ac0478095000e2a8c04186c907aa12fc092843b0fce1f4c3d2826b10fe062c0c8821b105e226c0c189bd10612a8e15581951256255410d85a11149130624184c10abb0b7427fc90f0e91130624184c10aba2a8c27f86c907aa12fc167825902d200bc558c2b1062d2a8e4cc87b10ec6022443f818b07ba0f8432a83190d96172429587bf0b4614fa27fc4c10d920f5425f848309fe1faa092c4830106049451183dd0316195444f8224948f062c43f44ff84b205a427f47eb85ba24b43f58a038d12280a4ccc43b08821dc23f5c90f111a1f222aec4c10fd600b42ae495183221efa454c90f15611fae3f589050f611fae26086c907aa2a5412c84bf09fe157606086c907aa0b742ae87eb0b3a291a3f5c483121e1f2444787ea8abb0f542ae47e7887610a4411455d8906243c2ae461b8d1a1a3c3e8455d925a1b2430d8aa305ba1f9c3f884c70fc913fe1d988a88983120c1ea86c9075e25444cc855d0982030454a845d1576186c286802d098a2ae2260c25909060f5436482b109fe13040b68ab714e9130612c83170a1a052416782c308de0c042608239157b17e432244ff890613fc18b82cf14ea29f40458794957709641d784830d92030454a845d0c361434262846f11de2ae64878aa295631b3c35587f09547299416e87f091df01c41cc80410981157612c83af0b5219242f3855d00622ae22aec6c907aa0ebc12c85a90c92191c47786850bce2a8c55880010006066c54d81e108e211cc11b86230aba155c33e82dd04f52ac61d785a90c920e5c1ea8ab108ba2ae655a88bd156f022c044875e956b120c53a4ab1867e0dd2551c39700ae01540ba802f0c4601c40208217007e13040f0847108e60c042ae8557125219f24ccc95111661f1a4a8c4831562254455187c111b21eec2148999149e1df2558cab104d6120c4878281075e0964553808b05c222f43c04ab38b3a184c3234ab1875e09645538483117a2a8c3bf88d9155f1f44556c429149d26661d7849f117a183c4cc8a9b0c8a15bc2d485a30b921e5c3df8aab832225aa554c10f09812a9e30785e70c892a96045888491b3114446c4aa382ea24b2550c2ab062d2a761358898950317443694a778d8a) (ReplayFast.packedGroup 6 0x3086607852e983f174c3d94c1d8876306e2468a4e922f0aa448b4b8786822e1a60cc099000d305e1548860982b03cc09c80ee8def0c6c21f86f690ef1a0443b43df887e0f7a609c6870d1a1a3c34487e50f921fc422981b5055202bc2688c11854619ec4764c0f8cb62262606c8690fc5302e0188372981309fc32d8530980f17dc16b4c058b2e300a51ac08b1469300e28c8c018cfe14ea5ffc4b90bea1ba25fec60d0a3e2b425fdc60d0a3e1592052c68101492e7633f8b9c8e772acc5f9873a97f319fc3724bf782ca2a8253dc59714f52f5e5eb86cc97170d045c54bf589a21c0a4a3c683128d2fce309869d02921c0a5f8cb7308052fbe1358b6297db09543204beb8d5a173c366428d84d60a325f4c28117a61b3a5f3c699086a0a3e147865d080d2f9604b83f697c719bc1fd4be1890a2f7e35786ce97bb1b3c3668389090a1c825edc4e714c92f660a380be97af194c2964bd5810a0a1a5e9c08309060fe25e8cad504fd2aae2e88aaa959b0c6c5664bcf832214ca5e6c191038d2f2e0c582869793062c5e3c083050d172e2e586ad0d992f16005801703c52f0e4d487b297830f1c4284bbf810603125dec41b054608d40a482fc95c715c43488ae297770e4419f4bb9831a07325dbc41902922942316c62d0a752ed61e383f48cb319642a44bb38a3e19f25d8c09907f6003c0774baf89420fe25d6c32b12ed2eae21888589753192431f822d0c4527ce04289f2974f101432a820a8c5b006c19c45938742164c3164b9f8d76128437240a591e217942fa8883173e0dfa04fc09f000202925d2c1691747097418b4b19847e2c62582c23d16092b360448acc974304f42714b9f8d761b925cec5ef0dc624d4338853a96b717a45ad4b9b8a3215a25ccc67b07f12e5e3758b5c9237169448d4b9588b60fea5c9c0f101de058c05142918d2a0a424c0c26113012b360c88acd032214c25c8c01906752e3e25383a90a1d2e3624d84cd0a1128fe51f839115fd2e2e35380af11a107de0fb8188957b096c1d68abc97131a0c1948b850a812e1e26888b6970b199433b83fa97071a4c26386ee970308dc0de4b7f86361634296865907b52df624386ce96f7175c3664a0f816a0f3c489442b8856283a5bcc5f10bc60dfa5bbc49514f92dd6308864496e719642a64b718c1e1afc3814b6f84b205625b6c0f5025d1cce2ce85e18d4a14840dc856486ef17841bb87328e47112440244998e4612625b5c28f0e8d2da628c85990a792d9e1e6867c92871a8c4a14b658a3a150a5a7cb4f0e9d2d8e042828096c3226440c4b5f8b22071a5aec67f0bde1b825accb5916b717ec1bf4b59962a20ea5a4c5f716912d5e346895e96ab1f0c2f787be960f2c1c3da4b53847e090c3da4b4f969e1d225a8c08903220a1a5a7c9e90e7d2d3644b8083025e03d45a5c26d056d0f86121830487030e0c1c083e0969317f441d4b4784860c225a2c3c309912d0e2fe867f0dd10f0e1e1846b07b92d0618c801c967f0b444a84b3d8006028259dc6090d221bba59cc07501412cde31684e90de92a0e1928a82966b0c942cc853a966703d42628480952b1ae42f486e892a32a5418b4729831a2542382c18d050d0e8e1d187050e512cc611a81be965f1ad41054b2d904a063c3dd4b2b8d6a240a594c31b0a612c9e302862a964b0c641a5420b8d26082a481c69112052c8e289854c96430e7c3174b1f828205242404b1d85a22c6e2fb86e69633164c0e64b178f862c562fa837e96271804588c5ed06fd2c3e2e98584961b106c1e6837e961719dc20b4b09847a0c12222c44513852c1e37286e70d721aec300837e8e5f1cbc2644b05831e26da581c69d0c32158a461c6871186186a580c2c90082086a57fc6630ce60fe2457c2c9115d2bf630c851f0b8d24e6332893895f700ac02d4af9876201c257bc6c709011de63bc8449102522ee57b88bb0ed52bde21984490edd2bd6579877108922022579c44708861daa578c41908361a8c1a24aef8d06146c33e4aed805a0ecc03848518d062142575c39707260ff2010c02100e12ba63418542951709dc1604a3f8cc619cc1fd4a078cd219ec1fe456b8ef606443c645678ace19b42b549978bce0dfa4a0c1f306fd1cf62cd89968e73110c50347318d362a2a38cc6bb147d1c5e38c87168e231c64388470b8e321c2a1bbc73106ed1c2639c87088e4b1cf44a043778e4a0dda573c2c912b5265e34e899695cb10a450748898aee2222545c42b12bd23fe15588fe92c71a8c4b14a678b52299a538c69d151528fe1e48a3e92eb116c4ba49cb8bda272a534c57312d5254e137895291f70a9447d49a58b3e29a24d1c6831345229634089a490a708bc45247e78fce214a4d9c23314e1047608e89b295c7182444e4ae189a214220accabb02b21d0256fc26b12ad2b4635183410ac528c61a08a3092ab122c36748d9892a293a0accad10e960f5408f815911b20b3c17182e510ca0104098813500ea02840868003002e0df44aa4add811229fa568c15911b224143b289e90f9123660ac874b023e0f5446c495583fe086a48fc02103b923661678ad105b905663a582cf11b20562481c6090de123fe0158954919f162c2c8883a90cf07c410e44ff891613fa0acc74b059e047c43381590e91219e13686b1112e020c467812e8e3f0c6c299470f912e))) (q (q (ReplayFast.packedGroup 6 0x345468bc3050f3934560c88d1695832b043d54d0785fe0b2468e8b0119fe0afc68181410006249c0f78d091a0e1724110823b113e345468fc3050ffd34561648003124e07bc17f8d090b92088444f8d150f4e345e1f087fa9a2b0b24001892703de0bfc6848b0119fe0afc68185c904420504115805b00de088c0c085710ba2210c289888f0a621f6c18c82f10c42171c1bf84b50739341e1648d1d1a0a285c68b4d059a2a0bc468287a70f5631a43d44d059a0a341c68687fe9a0f341c241813501060f8443f87d89a0b34143d64d159a22345468ccd19107629a44204d199a320f843fe4d1998ee346268bc5710592347416d82e105ba0c5c158809714c6120c6898d15908e20f463488429a271b2c32986ab0a5e20fa580c2c90006249c0f782ff1a1201ac580821b19de062c4e3ca190296345417889c7168f28b43cc49c7938e28b43ec49c79a26345c5a389c69a2b052c68a4d1d8d7a346e34088d49a2b344468b8d15109234661f088029a2f20045a388469a2b34443ac8c771a272d1c3fe4d118f4e1eb43d58c6b0f51343e25585069a1b1ff44e3c9c70ff53416400884704863412685c7ab0f5e31dc3d44d0983321cd41114d07860a1b4c3d68243108d34163d6883d136e210a681c27703de0b24160814105fe000c4938a4719dd1cae0cc85ff0e553406355820a99ff07bc0018927059204c454584b506fd0bfe0f78003124e0b2413b804b00820dfc16e893f0a462a2c362814112960bfc6238239042e171a580c1ef0006249c1648277032a29b4580804b06fe148c5458c470282016a67ec003124e0b2435e84b719f72c4c3744577845633ea2b8c5710aee20e42be883a8aef15dc2c388408ae31e9c3d585710f5133ee44f82fe99f32a2c1bf4cf78dc60e5c3724cf58c961b32493c2c902021b1c494892699e70e2c1fb4a07866a281a678c647071e1902677c997044133b62e4896699d7122c53a4ce983260a1a673c4c708052d2e35a8b4a99cb17943734ce38f3233864e487c899bf011c1124ab581062ad2545c6c5151533762f1853c99b705040864cd98bca0dfa4e2c4d1079e271266bc5db091e1b4a66acc9b031208c417e4cd389a2114c2844a6b84ee14840ca8a6a932f17e44cb4cd183e6179c30685c695ef040457b4ccf8d062e1429d4ccd928e0ca422d8b8499971bac654c68109421b82650c1930f8d3216155802b01d12e963328ba492df1a9c4b748d3878e234a0fbc52303ed1a4e3498ba690b31a6c42c4bab8d362eaa32cc6970cb131e60cf8c7898ff0a9463f41098d8a04225d2c67719512aae1528ba4938f15f455549af935e271a4b7c45512dd2df63418c8484970a9412549ff8d5e2df2433c5eb10cd04163638104923f094c48f497b8d0625ea2bac57513fd31f62d38c7c91a71a044694bf58d3e2fd24fec6a713f9282628c8a08923719fc48d41f784ee07da59ac51916692a0e2f88a8296af10a45ab4b1796262c5a502c6a7140930163538ca097fb16745fe4b558bde301254ac67f15292d265a48b5495fb1afc57e4b038a3e2c0a624c6c51891219e0cc8866999319ac33682310472171a57cc04115f1331e0c181be998b120c1ed4cc388de138a660c5130aea2ca265fc08b050932f660a80be9977019401b4cb983e60b0265bc32907f527de2f686e2886310c44fb4cb587420d2a659c0bf01e131b60a4847709bd04160828279000a0df463682c0996315ec32cc659080d320633686610a7931e62d3832d190231e429f4caf836a1a945cd4cad84ba318a48fc19b123d31fe61a8c7e935f169c4d74c7f836a168463f497b8652169c4bd4ba5974a21925cdc59b173523ee2f486e2849723ec0d8824b195a00340ef4cad80ae00d447d4cab98aa00d40f14ca987ea0fe400c8073000d329e1698ca589721b9a625c6091895328e19d83fc99430f3c05a8420993f0b2407e8132993b15d45914bdd98822f725d3c4c7174d326e0a282a299331904323838f00da0ee264bc64918ce191a64ac2d50f69324e00781dc9923174c0c98c68990b268419a8c850a36323e25a84a306fd32361fd83f907220cea645c6530a9932260ef800d03c9321e0cd81e6990b268404d8c838cee0ff25b9cb73080d3206014832d06dd04fe2eb896680f701ec09f4c7f83ca00bc4324c7d805231ee0cf81e698f30e3c1de4c778d56240a63ac393067d31ce3fb82410f7531c63fe82410f811c5e38b872698df0d041b84c6d846207ea635c5d118d3144c2b8852e98cf16e43114c658062079a631c02f03cd04fe09f80ba98c3025c22d83f691a7112c4694c5f8a3e18342b64c5d84e606e41514c5b806e03c262cc0ed001603c22a9c5530689315e007833e959b1254215458d8b1a2b3262ac1df00ce078a084c37d0b820b0403d810898a7022c042876c959708ac5654c518d562922502c2751409313e0cf8c4d832e001a625c693098e152432986ee935704dc4d54c498d8e0dfa623c231046a06225b3c6c10d3e2d9a506c39b141931161e880750901310e3d8818d0f31238622b88e098831ab42e686cc987f177461ec19317a130ee2ee8c398326160c5e84c37810a053c22380ca986b09744324c33814e239a618c0af0d4e113c4684c2f892230b60428a7497bf12245ef4c2b83261774614c27f184f195c3664c2589061b9a611c5d112cd) (ReplayFast.packedGroup 6 0x3424312835684cf1f741648003124e07bc17f8d0906fe2a2c07c8267044608840c5823b113e291c15f835d09760f8468644bb908226dc41d435d84ce07bc1648003124e0dfc54580f9022e15da15fc1ef0592000c493837f151603e417f82670442291c69085230fba34241ae87aa84cf0b2417f81ef0006249c1bf8a8b01f234843ee8d0904ce12ec28a87a70f3a227c3d2821b057e1ea228ac2c905fe07bc001892706fe2a2c07c8d210bce099c25d85871a121c7428a45878592000c49381ef05fe34242b885870f4a1fea38ec2c90316086c44f81910ff5145625d82670592000c49387dd03de0bfc68485150426343228ac4bb0006249c2e482c905fe07bc3ee8d09113e1e9416d851505b9161663587d68a2b14543ea888f107114560b48c691a0e1f5c3298d248977099c001892706fe179c2e482c905fe07bc54580f91a42342441d87ff113e1e9410d85711082062c4b542678006249c1bf85e70b920b2417f81ef151603e4690830304ce1eac25d82c90006249c0f782ff1a121f7469382130dda346225dc003124e0dfc2f382c905fe07bc54580f91a42099c6848ac084cf000c493837f0bce0b2417f81ef151603e469085231a121f74133835d842607063d387a903820afe0c58c6a838307bc13b8189188e07041788d0a84cf084c1818003124e0dfc2f385c905920bfc0f78a8b01f234843ee86c91a12099c4e3806b1179099e1648d151a09084e3d282c90006249c0f782ff1a12099c15f818b0322084c3fd42bf859207bc001892705fe34243ee811704ce0afc1abca2d0fb21f542e88bcf0d990afe17f81ef0006249c1648d0319de1b14523837f01f217e4111806b03162f1c09542678f4a29ac08b82c905fe1e743cc826b03de22b4109c86f0435045e53581171a2e0b240f782ef022e291c11d8003124e0bfc68482770a4206e40c4818b04262d7c41d4213859207bc1778117148e09dc29081b903121454001892705fe34240c582f10fba084c40e88490d56233c60782870a620f6436742138fba1b2428a82c90006249c0f782ff1a1209dc29081b903121a9408b82130d0a099c1778a4704760bc40028b270ba20dfc58085e10ada0d5c1a0835d073a0f4c241867d0d521b2a133c2c903de0bbc08b8a4704ee14840dc8189042608ec28a8003124e0bfc684818b0d4a0bc43d28a6b0fba1b2434285b10bc215a41168b010e3a0d0c1338b3706f601bc33e84110816143425d81350106161468f85d1164e0afa2c2c81915b620ba08bc1ef05920bc45358003124e0bfc684822119de045c2d889650bc10afe3d387a10f5616143cf41178592000c49381ef0a4206e417f8cef04421a9417887dd0d9214546848685022e0d044b2856c822f241c08b82770a421a9416482ef0a2a0bfc0018927000a0f4c33e82ed057e016c09981630141045e0f78003124e0b244da811719f1241e0f782ff0592088435281b90a421f7436485150006249c48389b519fa0dfc2dc894b0bc215b450c836315f128661648003124e07bc17f8d0914d633bc48389b506fe08842dc85b10bc1241e1648003124e07bc13b8521037229ac17f8cef04421a9417782f10a2a3424002813501420bb402d89650bc215b450c82a3015e033c48383429433036c2d8890786ba01c23d2c2db0f4a07bc17f82c90a2a1f7444f821b1432062c18189068f4b07bc17f82c90006249c68487dd14d6227c6778d2314321e92694c11f0f411e961648083026a120c3d24d2385920b8432986ab109220fc3d785871a0d344e3d0858b1031241e0ac890699fb26d425d4b278b0e17443628b270b8d15de0f782ff05920884001892706fe2bf42bb4bcf8b0e17444e64bcd872e04c25a3c06700652cde36286c30c3d2c06116861e86132cdc18447dd8006249c3ee8b011626265c4234b018fba0b24001892703de0bfc68482230442065458087ad108e291c07c82ef1a4601ac041812a96031af468187588fbb0b24001892703de0bfc58087dd04412c065a3859104762c045e4c18b03992d1e58081950e852c061648003124e07bc17f82230fbb2c4c3ad45158592000c49381ef05fe342467e8b0114d62d1c5e48515107a162c6078d068a2b0b24001892703de0bfc6848b0114d62d1c13b8bc919de14845e68189031608842e488cf0a8e1f7441d8d270dda1aac3448d1314ca1bc46838bcf08d614541c3860a9a4f21241788cff920a1f623eec2c903de0bfc5e482210b92259c5808a6b05fe2d1c13b82c903de000c4938d090a422f340c4818b179233bc11085c9119e1f741f0874a8fbb0b8416d82dd0fba05a46898cff10fd349651586cb19ff020c2418134979309dc0f78b010a422f340c482ff0592000c4938d090476227c109806b19fe05045238d25179204d424184b51a4e2bf41bf4d27860a200c3fd87ff0ba225fa5e4c52117920622692c89f047633f41828800979b2c0453582ff168e0b24001892703de34240bd81b9043608ec5e689050fa92f362c58bcc9a4720f451587da94d706bc5354b479a2e33f43d682c903de088410d85c903162d1c4b387ae968f0bc45a34d178476227c68b4d078442086c2e4818b0a5d33f63408cfc96030bfc1648d1d160233fc0a08d071a432b2c5364d0785fe0b2468e8b0119fe0afc6818003124e07bc6848d070316086c11d889f1582)) (q (ReplayFast.packedGroup 6 0xb5437485c90c0217b4296837f063222926b3c5190652251c4528b5a9acb35242a04d11879e19f2119c6890d1a20b41e38687108a14643418a030b1a06d42cd89a1118a19f4491884b0aca16fc05a8d11000e313c0c485410466352436381fc9ac70b1c6b0ca270e91357e44986bf0c321c0a6aec68d0ea12ed62258d491769356e56e88149aaf020c53f4ab58d121a3441688450a32280c3438683078e112c33e827504e6001c19a8ab5195501fe03f8106968f19fc2568b469a9b0b9c30d4d35831a2c6267ec5950b16202a006c3410b3214641e683cf000e0dfc1968b35071e1504006836e970f26c4417458d9a721a3c3a382e70b192d8634184b3168f17ec48a4b37865214642cc8b55128e20a45ad83c709422c9a470c8a506fd1ff665580068f53184c5fa458d8b1a1ea456e87a08f53353469c868d0b1a1e8c268868f0f321a2c3d4844b0ffa1eac3098bf50d7e1b0454f837f076a2cda3fec58d1a9a34e434687a3089603046a887ad078e192c4d88d3d0f4d1636346868b1a9a34e434388e108461104224858d0ffa1fdc3fa8b870fe523866a68d390b1a34d434687f709a21a2c3fe8687089622dc1a088e10fe52cde253850491c316544e78083010a1e0c2558cfd0699163656e8d4d1a72030432883e10b1a238459b8b471aae2d842688687078e112c45b83450c2635665fa86631a45355e347868b1aae206c3e788050c2616545fa8a0b0d7e1b0454f87b9157a0dfa6abc3c7089634f63418d22968f1a343458651178234f259bc68d0ca220a440e83c70896348c13f868315812386346868b0c961a1c47083af166e134422889830a092cde34686511aae34f2470c829103a356c420458d87c21a3c346868b1a9a34e40608687168e23842c6881f108620ac423883d078e112c309819117ea2f5433186bf14da2cda2c6c68b01821a1c35b8d590d1a201c2c688290b2a21dc2fb8a0b0f752386346868b0d0e238440f88431056356e22b8b8691c31a2c34386b711c2356626887031ab235463408d5091c31a3434588150c36209c414845709520ebc47082f7156626b42824b47968e2f042688d5b103e1f6c4218847078e112c28c85970c2623b414e85649ab7134435b867f0e0635446acc81b0c2620726a8c6b709a20f1c22584a911a623b465586e50a1201cc090809c97830d0c4138a7b10512d1e6ab84511aa22d1c5e088469aa3354440d4bc188a212a45e04d57902a20a422b8b478d060ca41d785a306ea0dac5a38347078e134468583fb11da002c6aac07301392d1e4d18ab3001a2d1a6a9c39f069d354640a881d068229ea6a7c32b07ed35363a988910e95352e0a980c89a930cbc1bf4ab5956a0fea6a3c64b0b32146443989469a8b0b545a14a4585aa29126a1c8870fc135062ca8591101d34fe2fa83a50c7d34f644c88249a77255c4104d398d121d7269bc6511a2d34d656e87f491ab1bac46a4d33902e12c43c34d3195ba2012697c81111d21eda588c4a5162134b6241812c9a2b062c68a4a0b831a282a695c6130ac9349e16a88e89a4b12a45c84d238c9619445f44d21933e1ca43cb4d1f866a001a68cc67707ce150a68bc957103d34562e4853c9a2319c40ce853d0b9233d22e2c5c5031134363258a489a1712ac684c3c7164d31be28c85f3128d2176327848b10b900a6014832718dd341e0a481450835295e361827714ad3416095813508ea0432681c5d10a5d0e9e4b0841a8047008c19383a706e90cc619883f699fb0c641fb443d811210f2007c19b03c2003c00583f699f3003c19d4cef8b3631aa66fc2cd1a3932ae1fa801907f12e461fa83f912322e42635c519189e26bc6554c6980d201bc0f24bcf948a14b25e6c8970f352d7e23c867c966f194459b83f89693147c3628cd0966f020c1414b27889a21422c6c807102a16344124b0180ca00ca57ccb490f8a17cc4234adb8c9626c2566c32907ed2a2e41285fd0f7513be277838309e129b640f8c8f0f2528661e78584938f09c415149b785961ba24dac6b1136125ae128815892bf02245664927863214ca004c12b001200da483c4c712bd233e0c181bc917b053c1ff47a5814e0a8a38ec483025d17e625882cd0dcd161e32e827e8b0b03f414b80808aef066c66f45158bba29a225dc6610dc50d760c881c886af1a9c45b42ff832629a215fcc9b05da016a109c2130381099e46787aa84472064044877283830b240f782ff04ce07041778223148e17e4110422385920bfc0f781c105de348417887dd0006249c68482db05920afc11185c9044208ec18287fd100631dc3ff42bf8592062c560821b06ba0d5a111c6c91a3234420e0c2670fba0b24001892703de0bfc68481c1113e088410d89b50bf2062c16e8169026a020c43f87d90b0a1f520e0c2670fba0b24001892703de0bfc68482bf038201ac25d81951a42088c07c8bcc89770b2417f8003124e07bc68487dd04ce0afc3ce82c910de07060f78a6d0442086c2fc818103821eaa1abca471a150afe15f82670fba0b24001892703de0bfc6848221043617e40c58356857f0afc0e282670592000c49381ef05fe342411d84bb044617e441d8841158226da25dc23b0592000c49381ef05fe34240c583050ff626dc3fe42bf8592000c49381ef05fe342415f835d87c21c7215fc7dd05920bfc001892703de) (ReplayFast.packedGroup 6 0x109421c8806885b205421688048e7700b439d4779805a016a39dc16301e5164e12185928df31f543ed8adb0fb1163601282a9036a0a8c39e8bc500d603a22a8c59b135d092e0128c5901de01ac00b81dc80fb16cc305400f801e092c347865105ce1cec347800f04961be46a682e70ca201f43c5424b8d1a003c37c858d0d12030432586871406211441681b518fe1de441f8add1042112c1e38551109626c4424859f17f6092c45087d7171e132c1bf47d798fe167c12588a1054a06d457880b711f22184644803500d214323bcc2a5036a28142cd8c4f18aa219203ec44b02da12ac570400f8ca2003c3458779001e1a2c34787d70df2211441184d10b1a1a1c22583c7116e106c1a280b700fa16a41d789810a0a126c54d407d801e1be442288230d1603046a8884300fa20e456d884080fb003c345868f0fae1be4422882309a2163406086510d0e01f43bcc957103501f622583c70d0622dc20d8345016a0ca468585a7164e0fec253849b013a0dfc28d89a0801f1944007807d0d1e1cee4ab87ce84671adc381407d801e280c06082af0df2163432586870d1e186c2688d510896230c3ed88b7068201f411987d513621f6414bc613052d08ce2cd85190d0631ac002802880fb186c2688687089622dc1e3855f1ab100a61e386831342001c03e80730cfa2d9c51f86bf06fd003e39d8233001e16340da86f90ca21a1c44084d1114e1de43098d170052194444989571039224e2c6859b0e461944698858f04fe33d40c585c9145214fa3bcc6870b1a1be44408651119a0a5c69b80298ef200a2391c4410e451de63258651050226c4044881c852f167c44940298182088c140400f8ef21a0c333866504661cec2c681b50df2194434388d709a2112c01488ed116e02d405b893b0c26359c4ac800f15b60a5a007c6130df216343288281010a1e3467a800f151a1efa4acc6f90b1a194441e8281010a1e4c13f800f03261f1214bcc3f05021f0c04282970f2124ee39d82330ef2198c2c681b50cca1a0c46b8bf50df1235e346858d0c961a1c41588250f82184c469c9b110511f062b689690ac91de6119873b0b1a06d437c877908960f1c69187c090670f1c41987bc8f831be43288281078e112c041808511ae1e4a3bcc68d0c9620ac3e088250ef20d0c4d888290b3e184c2b347798d1a1f0441287790c262b6c41447798b421a343e088250d0e15943388adb0ef220a2449cad717e920ce36088928ef30ebc5f9886d12b2016a119c73b0d1219444258d3b0d121a34416858d036a1be4060868708960f1c46988130ef220cc2cd8519156a1a0c11985650b7e2bc4265889391262ed2419c651107e162413f883319e9234e22585a10682258c2b4898f0a3e14841bf84a717491cee37c86870aa21adc17c82f105ee1cec44084d10e06184c56e88d29263166c28c8541033e313c4628d1091a71be4272864b0ca2016c3f187f5103a0a0404180851a661e1c15b884d02d603d43dc82d5025d229e22885a106822c2c2b448818d1a356a39dc68d0df21adc364858d018219446a884a90d021fdc39d86e510520a040428789109a0b543dd48638b921804639862a906b186428f856c8aa31a243288d3b0d121a3441686f91aae234a14bc4d108960f1c01481b515e202d417b8a9f052e218c129891f1a1e001c034893a801f12ac30e855100b6218c1298d0f001e01a4003819503c11be632889570df21d3a417c2d31555209e2f4854290471a2c34688268df31a3c37c8d3905ce1d1a404c64b0ca209fc68a86cc8f172d8c3bf473d836a3224462407f878e166c28c868313420b9c3ed86b712621cf45b0867d06fe135c38c8929028201fa37cc74b0d161d5c34787471a721be4309858d0b3e208c3c580c10c96194434381b50052159457a851911222024417858904fe1b34419c52b06991be634787470f16208c69c858d0182192c343802915ea1be43418d4b170e20ca37cc0c10d0e163469c882300522bd40da83c70f16192c6a58833136220bc2cd85190f7a1be42b24029836a0f1c2268a0f0682168420b85691606135c290800700520dfa411c78b0d1a34e42c6864b0d0e186c41181b5185e1e243e08825136220a453f859f0c26020c5fd85670aca0d0c3328677191e20c61fc835507f91f063438d4706862e6a3c5c78b0e951ef62cd8519134235a23c5c68b1a721a24328878b0f7a210c3408831172e245441c85f70f8120c63458651096e2d8c3c747c1914e1f023dec68f0f7a22443e947bd8b1a34e439d859f0c261a1c0da8bfb0aca19c454f870304c2135c678837e8e77167c309868d0c3620ac0da86b70ace2fcc17b834313021cea3c5c68b14961e2c44888308f170f1c3478d390b1a030432686510d0e22443e98835106606d435b8681110220242c78281010602143c5827f096e293418c8b7d105e064c2968a450f792df62cd851916fa35a6462867c91030f1c22683410b42244c20b85691606135c29088811749359e6b3883b0b12203a6b3c58f0b06202a5e7c3d5110629b2525c68d0d1634e42c680c10c9a1944343861b1046209c4158829036a054c35b86811ace0d0c4038b9b0b1e1ce441282810616120c041808518e6292c3c482d506322f3a6b3c68102a61a3434588270b1a19342d08a7f010602143c484b71ace20942c189ef0f76)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c412807f15b620aa03fc68d0d0e1dc40da800f0ede008c69c82f11826119c1a18b9b104a201c2c7864b0ca201fc40a831b050210b4041808b03261e243dd816709620adc16a8b6c80ff34e401186b70d1a1a1c3b881b5001e1dbc1788c1308ce0d0c5cd88070b1e20d422c8681095221dc5c8867707921f041bf860510c5008e0068d390d1e003c34388ed0c361d943cc895504a60aac03f80230fb2184c12f859f156e33c464c8647147e0dfc1dc80690d7e147c2f382e903ce23dc5258017135d008e34788ed00fe1f5401183eb95b61f6a129c68f11da094c03f87d484a71a3c47680230fa61a1c69c861b001e1d94006879912aa1f343ed864b0ca216243c589b1187e1f3c3ec87b1089e0f1c309859f04aa348c13f8d0d0d9a26940c5877f0b92094c321407f8d1e23b401187d3001a1e643ed85190b361a3c404868307d5008e34788ed0d0e34e430d800f0eca00343cc89550f9a26343ec858f0d92193440b87cb05d20aac53f82eb125a23e4015831705a20b4c3d8877f00fe008c3ea407f8d1e00343cc800f0eca0aac3438d390c3619442cd807f03ce1f3c0c58cbe902f23b434786871a72186c0068799131a1f64007876512aa1f343e98959102e1f524c6c6b70c26167c5f9898119e228fc66c864092b31624221800f0d1e1d9430d865112b1205e35b85190b3624743d8884d0fb2184c40b4959874225643e7831b0695256622783c70d0224043bf815105022f4c39c495588aa0d0401885a114622c0c1b9838b06fe135c4c648ed9a720b9c5778d390d0e357405782f90ee20aa40da8a05054619e4334867b04e625bc43c88af12aa23b43fa87f9000e1fcc3fd843b004a0c6c49d8cb50ffd23b60da82a91a720bdc17882f911da001c012893b0eb125562b78d2b1acd23b642688ed110e0c140c5823b000e00940ee48ed8f66016c48f8006915f02bc2278bb1000d21e63348679036a15444624771801a1d0a233c0310b4227ac48b40238ba621e2006c4670ee2003469c802306061a3c00786870c361d943ed84d108a605cc570811f0f9e2e346af410d893a0dfa011c7710d1e194408684670fa61f6c4ac87cf0046186c2278b10902f19fc45747718d1e194423380231a721adc00681c50d1e194413f8c4309b70b4447444679a720b9c006410d9a720034347800f05ce1d92006c00f001a357408684530e7d0436086874a87d725643e7410d8ea600340868aef1aba113c26d874e821b25546ae800d0d1e003c08687650fa6113c52d87ce821b19fc28c85251a721adc3648d5d001a108c3278651021a113c22a8817050209fc455818b07d62be42a18a09063220743e183db0116120c6a2879087d7194413f818b0ea619fc3a683a115ea2c942a1410d8cfe146469c86b7001a003c328877104fe22ac0c587630bfa2da42a18a0908ce0fac3ba8b4304860b54508875e801b34e4347868d0ca21a1c577800d16161fdc3e584d1138a02bc47683c7079a0bdc3fa88b105f20bc454f810d1386200408f88690502141c3c1808300c604b24e1c4d1046618644e14b0b8d1e2bbc0068b0b0e8d2c461e38d3c961734e46ae84d1015e23b433987a907c21d624e1c4d11162334c2568b0c801b00344aac65111af09fc0c88754804722643ea400d8c96003446b87f9004625544004023801a357446b87f91a722bbc34787cb00461fcc4e186510502022c3c188ab1929270e4e187ff0b2e2e724e1c43b13852bd62e485fd16a618ba52dc43b0a32071469c868f0c9e194435b867f0502022c3bf827f0316310c2fe82d51686150c2418a5a91af00343a988d709b725643ad4023815e0d044b78a0f0b3226f42608b03079a06ec0dc84db000e016c011837e91af1d4c33f8d390d6e1b2428c85250c9e194421d83e10502022c13f88ab03162be450485430f221f0c18c82d5198a2d0a40bc8d71a811bee04a801f02c603aa006caef1a721a3c3468687001a1fdc3e586fb0fe900365778d390d1e192c328868715ea2c443e78817015e2c2c40f800d0cce25bc20d880509b616542218b27103a184c2cb827f11561b340c587b90b92226c5238319149a190a006c68f0f9e146469c800d100a2c9c404859710392c2e40b86b70cfe00344028b2716162072593c443138500361a0896f0b3226f458181b900192c46577868f0d0e34e437d8683078e2c4469187da96231a3c3438d390df61f4c34186b712021dfc57d87d91617184c457c5ef115d2bee1218a108df70f1c4bb86830a3202bc20d88c50df619f24bbc68312ed2bd669c868d0d1620541f08bc1166e351c4154aef801e1cfa56ec43f05021b3c1ec834c95af0aa40da858d118a0a8a4bbc33512ed2ad61318648955706d461a81e495330cd40d08ae894ff05bc0ae805a949b0e7c1a84a4b8e0610342b14a458b3e2fb251fc6c109ae1c0a457c5190b2e2d54568863f0c82246403783b884a7025c12983b9096a33ca129c05504a622bc17d491d8cfe067448e4a03889e24024d7c0ed01e602b457d498f85961b8a4b4c4d1046612742568a9892c71dec588879692b3192c4aa45938c0a164a49dc98110c1249625b8be491af184c2cb85ef153e228631f889380de1902440c095000d21760dc8568908306b44924823833e00f400e417980ae05e23ebcaef1a911e2e21c885c885b19342984425885a) (ReplayFast.packedGroup 6 0x1a3e15481b50d4a02bc50282a301c61a1e13483070502052c041865181d2009400340098e9600243a9464d8e9e2b24483882a8013002422d874f0846192e22a803b951e1d42004c00900761d743a0859398a21d6a2c2cc1d074f2b243c9403b807600241d382cb0e86119e3a2823d061605443a0403b801200ec1d3c00f0eba1d3c22782b591161e245978780807700243528271007507ae1c8846680771af4007874f0d021b9434084a109660f8c1d3400f983a1d02004c00f0012161401d875d0592151c2c9844f056a1eb43d187970d5629f44b38beb098e121424781ea856b0b242a38745047a22ac18586570eb629f415a89668b271e8440f87b90d5629f44b38837056b2fac2eb8485091e0ad22c2c75d0e9e113c159c2b3081729f41f6cbdb060d0ace4158b2f0fdd00ee1388009001e1a942a3803b0f5e1e843d6844f07da1aac53e89670f46102c5c18485091e131c3cb85b303d7175c086403b84e20acc08786a501821d3c04b83ed08161d1411e818d06160a1c0a58135007607ac38984e98e120232205c09712b50fb61f684b509460f8c6248bb306fd0ad6273810c8013003c00482d5059a0ad420587ae856b0ad43a7844f09d215463dd8b2f0f65102e3d0879b089e012659787a28013102c007874f012e12dc02480091a3513a64e4874880131a9433a86bb01a600244e8812e8093039468d84b7012e04d435c86bb0092286c6a483950675102e00784e91612102c274cd1d0f41102e20584e9015e347422f44e981c628e4138800888170bbc06f82ed1a3a1af4402805b0f72298c25284b906fe250428f8cd10bda171c2c9881c801f003c19b860b0eb90cde16a82cd04061ebc15ac7c713921fc2101c1af0f361e5c13686b5110e0ad41018304835f2c243a2400f8eba182c00781af0cfe0a5e30d8742835f1a941ea845f015e19a40d7842308160a5a184c4df08410a5e33f86690cca0c2410981a5052d0c26057830901d20cdc4a543098cce19a42c280070cfe198c33283d5129600f412981350316069424184a509721b641bf8cd103e6359c11085c704761814184880f07ae20ea007c3d508be02bc007840b81be023c04a800701c71a9462e400f8c1613a407283d508be1a9400780e30a4209cc0dc842d0cfa102c2b686050de2195c35a879b057a1542216c0050d721aec66d823281c713a407283d508be02bc35280e304ea0f3c014808101fe0dfc25c89e081c7003c27480e507aa117c35287430c9a192c33c8269000e1b2421183d50c3622ac13f818b01c6119c2168d2e8c9b0124003464b857a186e67e88d70cb609b43f087e903222ca215ec5190cfa0f345ad86e280931aec35c837f0972012409a400f8d9213a407283d508be1a9421182710d7a186c15e852103721f7414b867d034a102c55180230b2e003a1ebc31b07ae27e230dc27114310af63a182bd000e252c01e81350906288413e874d0b2a072215ec6bd04e20f5413f818b000e252c01e8253026a146424182bc89d313a4305cac90eb513a61ea845f015e0024134867504e21d0c3a6842307aa16542168bff08ce154435a86f3060e13a41a7455191321fa2233cb550bde0ce400d8a08885b1b943718483094a17245bf8b5b07c220ea004c6a501a60a8c07481bb037210b417e805502820022216c2ef00b60cde00f805d066e001a1f5c6bd0dc50eee15481b50d4a167c2b486790546326c06a893a821b182c37740d381a604321d3c02906fd0cde07e812a81c70124199801d0a86038c1cb8134857b1a9433e894b077e007c01e8b4107b50a5e0dc818903ee0af4119425382c6007c01e8135003a12e419b423390b604ba0d7c0e5021b058c47e40ad879e02d40408961180901fe13a83cf016a0e9c04040298d722eca011c52110b9003e35e89650dc50036006868b0ead0036347800f0d0e34e4006802300fe186c3b2879909a2114c4aa89c5015a1f640148303055605cc570850d071a0eec02b825d135e0c5c170810d0f9e047c4b487da821b049c254809905b2001c0d788fe815b114c26886130b3e1ea414b886d0ce608d44ce805a80531a3c03f86871a72186c0078765004613443288625005202b43e786f904660a0430e808b11621dfc2588cd2815b01fc34780290faa1a1c69c861b001e1d94006879912aa008c22983c707d61adc3408d2480531a3c03f86871a72186c0078765001a1e644aa87cd0b1e008c22984d10c96194428c859b14e222c408687db00521f3c21f82810d9e120c1ec8a4d0a0d00a628c859b14e2186c343845309a20f1c34188c3005202b452b82fa821b13441198b4719a61864086407f804634e43438771036a01fc2688253015e0aa42298c1084a71a1c69c80230ee201fc17381b5052e003c3ba800f0ed2094c3b9842d15b61dda216c00f0d0e1dc40da802300fe34e426888a70ed6193c32586511aa21db4178843f06361d9c44382810326020c6298763056e0c1c1ed875f05aa03d40a5871c84a7003c3438771036a008c03f8d3909a2229c3b5858f0c9619441298777085a2b743b6442d836a233430c86831065094e0da88cd0c32146426888a70d6e354433f8931168e0ce41bf855105262d9a03fc771004634e4346825310520b9c03f42538c26167c4368a9e80ff34e4011868d001e1dbc3b881b50d0e0bc460984670686)) (q (ReplayFast.packedGroup 6 0x70450587b881c30384057829281c300240708293852e0a0e217875081c3151c35382ed05de29441a2877910690346070808301a22b4c3ce843b0526020c2a38095011e001c0e087050f69034607080d101b7020c38740d188760384041854701a22b2460e87ad0ef60b3435e8095011e001c0e083610de61e5c51040d18876038406c80db01a2002460e890706c61e2460e83a70d7a1a9c2c0843b01060f542a382ef05da119c27382cb083e016c3c88a47076601c400880a300f2106c26284df12ba11bc1418b430ad50d8e0708095011e151c584800703821d121b0c6570caa0a0c1ee8d2109062fe2070c0e10e950a4e60d878281c310ec48380e10ea108661cf84f281c303841ea800e81c30d8c1b080090a8e208c42f8027043200b407088030d4e01fc057829286c30bbc10c435f8f5a27243f7429395920164353854705260a540a481410836106451e8677077e0f34003835f03120f6c1b081f10c462c34025858d05aa08343d6883d032215021b0c26503fa34842e08540843300242a3882310be009c07088030d4e01fc0578a510ef2218c1af88c5000e08ac11c8c470a2219dc28e83611a42258426f846f025a04bc10c8643158215c4304854890bb15cc59148038012151c41186a700fe02bc0c5885d004e218c401835f000e0bbc0a4841b079a062c56488870f361fbc2c08b09083e07343d98b130fda08ec0cc86430fd2181444e4803815e200a431c0af0d4e0024528877906be08ac11c82ed0a832b24443879b0fde1604584841f0f661fb42fb864287b7150429e8319064a1cd41ed80511a590d8e0048547104602bc42f83631005217e004885d815e20d64c480ea904702bc1a2880393fa31b420c400980121d72325c84919221f1a0bcc13b02f20bf2101c6b50de10026004875281cb0cb44118c79130231f2004c0090e95034e01280950ff203a40ab805a8013080c00440ad815a131c3a840ad8de6195435a84050fc90026056800908b61d3a004c0ad0c96002426388030ea1002632584c7098a00241a280e50ea20aa43538421121219ec51c80d28c9702b4325880308462022419c57f17e1205e4ae8280901310243a84803889e222c3c3464b80120d1405680e50552108c325845f012e1fe44a586f30d6a1a4c3f247f98056058c074464b85521a9c22789091472034c13886510fc502b6211864b07aa0024056808308be02bc353842309cf0d143dd83dd05020c1c273895c8f770efc32a8715084102b607283d508be02bc15480ad04ea09cc3dd40ad81ca0aa41ea845f015e1a9c15181ad00120d1405687bb8f76001a3e9cc1d0f1d1eee01287b1931203a2328c6b50de5034e05786a705520a8c06980ad035a19423cbc4e7060d1ca62f98a4704491c7659889c6885b1af44c74337845e331a072c0e50ea507de3c38c51103d03963ae80e503ed0a5e5d3875081cb113c3a7875d0c1603943a54253891a2ab210bc157025503963a9875d01ca080e05781f681cb1d4c3ae80e503ef1d442118ba6837f00ec3a7404980921e6a072c0090d4e113c22a834501ca19d433d82710842080c00782d5098a052437984df0d6a12943f18b43052d0396227800f0e861a9c07282a3001208d40df8187198e1154406834503ee080c17e8337029210843338673085907de35380d3054608d422a834503821af416682ef0582016c4b084210cce07dc08e86e483ef0b34074805d039204d43cb872881cb002422a8345089e1a9c06f80e503ee19ec13a827304e21084101800f12c20b5438e812a83ef113c007825301ca037c211800908aa0d1422786a703ee0cdc10187b1042e19943338421098a258409782330db207c42e386050de91ec633986b90f6110b633e83cd16261b8a10bc0ad0d4e0a542c6842d042e1eec17e814902821084119867711511eee118822b188e087433b85bb0f6310844b082328f5f17f45b24217833206040be82170cfa1ba41df848310b6217c2e386b514f107de1a286a703820b3414a87a90cce19fc21081a512c207dc11947a9859a0bbc353829505da016c3d781f70466216c08087a902691ebe16686bd034a060433e83cd0f2e04d454a87a980860dfa3cbc2cd0d7a1e2e47d885a84a7113c129800f9116003c3c3477191161d02129c0df001211541a280ad01ce039422786a70ee20b3412982ef0cce10844b084df094a04ba3b8c0e501be0cdc2c682030e3b011c003458d9a0a05040954253868a02b417782ed0b1a001c16686bd00b6094c01e812b003a040419988fb06fd163600382cd0d7a004c0958135020212e41bf88fb13ee069206ac4c716ad0026211800901aa200c3fc858d0f061c745d387f68e3b0aa40da86a5015e113c22a82a30fea1fcc43c848d011627e43fd458d81aa1fe440180090b1a1fdc38e8b2f0fbd1c7606a87f9100600242c687f7098e1c7422d8b570fe91c763fb87f90ee20b3438e458d855206d435280af089e115450282a301c61fd43f9800710f20254012858d0ff603a42cf806b0ffe07740c5819b161e1ed23b8c7f70ff2117c68e871d9a02200206ac0d50ea5044613686b5060e225c08882b681ab002406a875c8d1f1a0416a88d481ab1a3c06a87138ea2082e597874881ab1a940da82a9138e0354182823b03ba062c13f865704161d4237cc2a9036a00c42d0886f03c9) (ReplayFast.packedGroup 6 0x3f4097849f095e070653b81c087b30f64143479792320cfa07bc0b101ee02023c5c5a91302318c02d471d88ba00c438e80ef015e0d1a39dc02b01e51ca633f85a50bde21ec29d471d8b522392389c3c1084e100a21ec6ed06060f5421e4339802a0ce237dc1a10e511bce2f986488c9b0f3c05a841a84330864322461b891a288a21ec43d0e9507ae5ae81eb16a907ce2f681f30439163628d853c8b0b12e42b5c6010dd110f63a980090e9e10f439f4541888e26643b645358132237a298c5f519b11306537833887db146c41343a78d020f245d74363930e2092110c1f304410d662c48c3c857b10ec2c483d68013223400442b5833a3202159c09118310a5e2508d4884f322cc1fc421785aa2c6a0fbc5e5162d070613c80fd19720dfa0bcc5810a9d0026004874681b7005419d40d18ad2158c0bd8b80815b17f4216405d8326302200fccc1107d0026004875c801f19fc3d740098ea6003c004805d003e036c1d3801f01b60d1c00782a9001202b421787e710ae20ac04b8031035e1aac10b8c15104a034446940ad803e036c00480ad0cc219bc0bc809707f2120c40484c714fa20aa0bcc01f01b61932056c01f01b6003c004864d02f202ac0e0802b015907060bc80ab012e0aa40798163015b016c17680ac82f3025c15480ef01da1fe401288c511f9036e00782a900121a9c057858d01b605e44848345006207042c281f68527242407781c191ce306203cc68100f1007e0e0801e8507166c627891683830024007805d852606d435282a9015e2814484824b000d007e00f867f0d02070402e8819183a1e320e0c01f0d021984007800902f21f9c14b41798552163404781c081a300c4068401f88ce007a068c5a9130225d4068401f82f2007a119c031035f0ca42d3837082f31a9c3a84079812e290a00fc079003e05e20c3c5a9022d05e63ab82830ae61d442638bf081a324ac003401f801e0aa400f80af035e00c403c890902f2017642e805c803f003c0d7803100f214941548009042e07040688097096e249400f873b182a03cc1fc8aff12720cac191805b0cf60f2400381b105da0dfc66a806b046208e40c588f70b8e15bc2e48927124903461a38751098e2cbc0688b570fc503461548031042e149417682ef00b61cec04a88f301a216a45ab881d1036039664887b880f3003c00480e5035e01e41a3875500620aa42d3884106e60dc41968007118a029c078806d11f901e601882a9001202bc2c6890900f21e340bc8c1d103105e605783c711ce22ba03cc2a9006202bc078817900d601e463e88e7030d01e62d382a9006202bc07882710d7a23f4035806d18fa079c1ba80a30a6a01e433e41af80120d1406d8751098e215c40440e5801e00240d780e50ea9070615480af0b1a242444040e5855200c410b85a71082001c0e08095068e30540724217814e023c07741c1947216320d7c009068a036c0d788251072202c263842f106506be004834501b61c4c35e82cd0f161b920abc3bf0805045e1d9837281b702bc5db40d18426001a007c753001e1d2a00fc681012e0b5425b8aff0dc9003e3a1800f003e164c3058741012e1d3a00fc01f01b6003a02ec7d31035007e3b886c9001e025404780070fba06ba007c7431116007c3a0800f0566007c007800900ba2c242a0405d8fce06fa007c01f0012003c305805d0e9d01fe221874c80bb0f1c024848307f21a0c1f6856a809329f43ad400f801224043a7801f001e0024024805d0cea19ec4fe87570682186c69381ae80bb007c00786a7001202bc0248b090eae1d1416a805d00fe244c63684c080ff186c33f82bc80bb19cc35c86bb0836258426f81570465007e44584670e8209c4024800900ba007c2a8875080bb1d4400486a7015e01fc3ab82ed161201745648a7d090603441fb88d1078e0c641a083f90d062b9c3df8d2119fa0386607853081a31ee408b82c914c6001c02d804702ae04d202ec2ed0f8a045c1648007008e1bec02d80f9042d007e3a882cd04e20bbc36486a7015e01fc176805b02c603ac02e801f0256001c4b087dd0836199c3d440498ea61d2c07081c101a2002415a808301320d641b1804886b31a9c05783c7118a2ef215ac0e1038203442a38009056a0acc1ac86690aa10ad607081c107aa151c004868106b20ad2233c42f174d061e13886a7015e0f1c4e38007030e119a2b8c3290b460daa1d3c297085e164c3c441c183820e9c37941c18de61c743d085810a8e15c40e087868e3b00242a380d10e3a1f9c01d471d8d4e02bc5db871d138e0d140028003036e0bbc02d877917251bce068874f0a8e002421d858d120e1d422c6c0af104615440778027118915c660e874e8aa31a9c05780ef01da019447e40d181a21d2a1acc0af06b1102e2d18ccc81a3038406883a781060e9c5e640d181c203442a8874300121d3c15980af0a8e0d64341840b0ad71fbc50e883c8aa3038406880090aa202bc15ac0490b021d3c15a8a0b0a81154607080d10a8e00242a887a10d020d64024455181c203442a380090b02282c3a786810a820ad41acc6a711a20f1c1a2841b07f20fec237835909be04f407545418d02240425b855115fe0b5437240e181c21d0a273c49114e9119e35e86810cf90f6e3418cb681c303841d3c08306c716041b0c2810cb615320e0c0971472))) (q (q (ReplayFast.packedGroup 6 0xa0232dc52d0cb60a024b2c3a706fd257633986bb0d722bac1bf495584fe0a1c13680850fbe0b343c14941877e101a49ac2310b8d10c60428430925f168c5ce492780ce015c1d98c968ec70ecc323462784261d8a03ec6ab0d122994378830512ce189c03e49178b122f42483c6cd0d9e0e2448b837687d70b1c1f546078c0e241a48fcc8315d124664b3877691730ae411881f890f71a74695457d8d7a1b922a5c6090afa152a379c5a50de5210e65e80ee8fcf1fec3da818f0f3904e61e484a30fcd02ee09c80ba906f238c3f447e78d82120208bc5a3022d00260b88a7f00111f76346857f0a991f4e48287468f8b17c432447c3859610b437284a1162516362f5858c8f6f352448f47af832e077a1c1c3830931017e099805f025d1ea65898b170bca1f0a23cc47909c51e4e0c981a88e6327a43f44729873e18a238ec7db0cfe1f5238bc3b313b51c462f28afc8e1b09ac13687c88df30f3426b89408d372d6c5ac85e510750a3e34d828e8def04ec17d46f5805e0dba28bc9ff0ca6144c28b86cf12ba1b32316c0890ded17e63ee88248a5f17c42d1863e898309043ac4493923217ec601448784d20a0219cc8850fb5091666c86e284432b7c3a341f7898a1cc20f9c71704890706362895482ab327c02581c0824b0e5419c40f983e61d640fb870f007a03e4110815503ee1af40568b5d0906049221ec62d0a7904965278125087e22e20aac5f9044207dc08780f9007a10f418181550e8617bc33f87290b4a1f9c16b893482ab1af45ae8483095a05543cf83d9887e293a0aac5ef10f60552110c43d007a03e40fb85f90cfe17bc2d1887b0a7a062c09241f783e61d6407c843d03ee1d042588217842e1d120fbcb0901f207cc3ac8305047600f421e86890bde1d042588b5d0d521bc430287430b4a19020aac7290b4a130207cc75b01f229f424984870d561a240f9803d0a4a1bc44b0896681f3259c53e848716ee03e421e84e5124e1d0c3888155106d03e63ad81f7038a10f427281f316ee03e20fbc75b087a13945bb8a7d090e124c1838beb02aa1c94386403d8e9e241401e874680bb07dc3e6403d8eaa1cfc01e843d0bf2088429786f503e61be402e83d88df3064c14380830e861d3415486f90e391bd62c4831b0dea1f4c3a046f59812064c3a2452f83e6022c09286f7032601743a64221943a064409281f704410f663c287d30f6d0886584858b03e6017429787e083ef162c18d80e0824b022c143405d875e117418283070476052c497850d093a131437a860503ee1912023c5a90c8d00f63aa8965087a139401e8047024a1d6a023ca1d07b21fba01ec9650e7e1a243d7843d09ca011c09287930f5a0c1411d803d0ae6162442186f9102100f63d682a902ce1a243d782ed05de016c1da802b1526010401e87c511ee16a402e412583e6244407cc305060e09140928154808f2c241ec87930f8a059c164821314721ea40038047025604d408080f9095e265c523822106fd0f662c583d914f925965bb875a8bf307cc3ac452f8322303c070852f063617242fc87848093120c024443d8d121bb41818009087a1db21ecc19107b203824b1c74505921d02070c19101c101764888811063601724b0c5b306ed2576249837692b70c8c1bf49598796001a4aac5bd0581250621088cb090101f64b38a7d071211ac03e493b92ce29f45f5893187121262493c5df0b9e1c9a48fc5f10a752476363867c922f16cc483c5170a91100e1fc8cab0126001a1e2c46b078a100a480c51b19b914d619485a7121614d45c448ff8d7a26da479c5a9130224aa476c0991a9d239e19a809907ed239628c8597141214ec01188d78036001a3e9c5f70fa5235606d812c91a7024c04d800690af20ac057877683e7206c0f948418112031a0f9c689120a07cc3a3478f85aa1d123bec59b10ad07ce312843d108207cc183814b109a1ebc3a2874109620b543a486b516990afe0da86a5055219c433a89bf0f8107ce31287af1082213421e873f10460aa4181830503e6230c3be84b10e8a084c3ab86a5036a2b9c15f891f146d1df613882a90efa1e3c53582ed05de016c35281b5123e2764151484190821c3e045870e8d33279c3cd41798d3205e21ebc43907ad1c7e2c4871e8f7b1a0c3de48b18d4a22c215fc271057d003e0cc800e8e571a0c39547bb871a0e3c373464f8c9e1eea467c2a5155523363408b9091871a4420f47bd8d4a1ef2457c3c7115d22c62cd8ad6914f1a5c65847a985921ea244ec39712c503de13a80f68b0b0b542c247138d2e1c4a446c45b1759061e017818691031a5c64e41c18592070243cc44d17150f9634183e490ef199c68c486d8b2e31ba431c16f19091cae28e872a815b19fc056464d8d4e19322a0c4e50a810fb633f83ec80471a94011485f8a4a2be206dc39501b5213e11788ce83e7163c2bc856f0d7a08ec42f82cb109e2d0c0ce84ad093a07cc1bf484f855215bc4278a5f1acd217e11d82a918e2297c3db48578a322472420c73f10460aa4182823b01160a1c140818b0cae240c176875705de06d402d802b03b920e605b805a8f5f1d6c3d78758906b1004214803a8f5f1aac37887af0d99209e3ac882387c21d0a40dc0891013110406348038d4e26fa3f3c5fd10f624723eec5c90ae91f4e25882d50dcd1ebe31383048f53) (ReplayFast.packedGroup 6 0x1a5634a865092e70a9c55148ed854a2782297c3a50a5d1d4e22b89728013015c004471b8b4a1c6a272c45b11d9117e272845e88c3139423044bd89ca12f2232c4e508c90ee627283b8877b13941de43b789ca0eda26fc4e509bd137627284dc89c31394270450d8a1a1d4a283c5070ea5142e28587528a1314243a945058a0a1d4a287c50f0ea505c60b8875282eb05d43a9415b82b61d4a0afc15f0ea505860b087528997132c3a9449f893e1d4a24ec49d0ea5126e24d875282e705cc3a944fb89f61d4a225c44b0ea5114e229875288a311443a9445d88ba1d4a27cc4f90ea51406280875289fb13f43a945038a061d4a1d5c3ab0ea50ed61da875287630ec43a943af875e1d4a27bc4f70ea5134e269875289ab13543a944cf899e1d4a266c4cd0ea51346268875287530ea43a944a7894e1d4a257c4af0ea512b62568752895712ac3a9416782ce1d4a0b5c16b0ea512c6258875289eb13d43a9445988b21d4a254c4a90ea505b60b6875288af115c3a94b938c1a264a5c7c58b03222e3a5c8c5e9128d2e3e37085c918412e3633f85fb15bd28f6163825f14792e2e35183410ad1297612f8a5c9713146c4ba4b8786b60d4c1fd415d858605725c0c32908b6237a5bfc005000602725bec66117c521862208a2084132ca4430405f80be08240974a678b5231923d2c2750f49270e4e188868e7705bc39d45a18b4200c44674535836a0a94533886484670ca434185350466065c0cf8347000e0f1c04883fa96db14740034a5d855629721f2c68306522e241f283fc96d3146433e4b67868202a25b2c6770a852d86309870296b3167c2b34913889a244a5abc08308460e9a5aac6b90a3e18342e3497b8bd225ea1f4c59f04be1794306864087c70aac1f183e914c62ca4079498d88b626325a9ca7f01e12d3629086a504e619f25a4c08311490a4e149834518612d0635b869d16812d1e2e98c389683184c2cf8b378e0619044508149127e08ac54f82fa966b051405c4b31844e26aa593ca63164d2ca60158864964f0a9c592c31704c6219247dc67f11f5227e11f8bb883c70aa40da81e282bb227c4d7815d142d2c6e12e8a92890f020c2434a23845206f250ccaa50fb110ae043842a93fb113420b43098d4e27f4057845306111bd62d483b30de91b4630488a6892b125404586d10509151e2a38a22938f151c50c49278a8e249a3abc9c70ead05ee0bd8756937f26fc3ab41e383c61d5a43dc87b0ead1c4638887568927124c3ab4b17982e1d5a4c8c9910ead23964728756857f0afc3ab4b11995e1d5a3bec77d0ead07ae0f5875687770eec3ab428385061d5a068c0d10ead21e643c875681c7038c3ab402980521d5a39ec73d0ead29165228756908b151c422492192421d5a3dec7bd0ead008e0118756919f233c3ab48b191621d5a3e0c7c10ead0cde2a3833690db21b43ab4b0d99de1d5a585cc7f0ead2c0e5a487569287250c3ab496f92de1d5a57ecc5f0ead2be62a38ba895a32b443ab4af598061d5a577cbfd0ead2b9e5fd8756941328243ab4ae596aa1d5a570cbf30ead29ee53d8756941f283c3ab4adf966a1d5a56ecb690ead1cce39987568bc317843ab49a5934a1d5a406c54710192ace559875692f325e43ab49a393461d5a4dec9bd0ead244e4898756837706ec3ab41b383661d5a2afc55f0ead06e60dc875686830d043ab46158c2a1d5a30ec61d0ead186630c87568c1b18343ab45558aaa1d5a290c5210ead06d60da87568ac315843ab469d8d3a1d5a351c6a30ead167e2cf87568b37166c3ab45a18b421d5a2d6c5470b591a9635287568b3316643ab459d8b3a1d5a429c54710a5070e2a381c28adb15b43ab45678ace1d5a2b2c5650ead15a62b487568ac7158c3ab46138c261d5a2adc55b0ead18862a386208ab315643ab45578aae1d5a28fc51f0ead146628c8756868f151c1a346238a8e188a2d5c5470b550d162a3834490c321843ab45978b2e1d5a2d7c5470b5d2b6e2f1863e8df31a7c37c40f9903603e203ac07507291016219840495af0aac16389af04ba0b72560c49515590cc604c8330956f064c38f4aab831a2f52551c03114c62942542c42f19cd29de11d81ca94e706842a149f785a227da538c2d5118129be0c98ace94d7122c5404a6589221b4a531c2e314fd08ce22d823294bf0b445a14a5b80620aac0f34a57858e19fc2be4a5188aa2a1244fc89f062d292e34088fe94870c5c51fc26305b928f615589ae94630b4c5fb4a238766015c2d4864718ce1c5a50dc02518f51ebe0d687ae9433097c2f785a50c8219fc05382e305ce188c539886506f6218c38b8091087928561e3844f07f127fe045848d08722882460c6811181039e1b780e706d51b2e35784850d9527e62e4897e93db01540338cb293c330d418b462f892a2b92275c329096e31821c1c5d70b961b34369862f0d5e13ac1c149db8e6a2d924e3c59d0c1a19024e2c18d0bae30a20f1c0310b42078a4e1c26d12ae1ac4136800d121e3104236c6cd07121264293846d0cbd26fe28c89ec852700c422782a90d4e02bc149439588f6285200ac015072a0cfa4dbc00d04da1ad432f40a9879e02a420e49af862e05bc16e499998b2316a4cbc2d10dc5263e386827e931b14d42d389a1189905ee0d2817b0f8126265ad897586522f2c2a149698e1a)) (q (ReplayFast.packedGroup 6 0xacc14dc57918960a6a3cac4330cbf15fc317c68b16e5168653f82a90e76262c076457b8c5e1e54461879087c720a44168b2b0fc90afe0698a368537208451c82530f290826423884b10221b4441542039832207a0bdc57b08661962014c2a9036a30d46248b2910ca015c467856f0506062c61a8209036a1a94154829b10060b9c15f81950a4205ec302861f0b7216fc1018029001a233c2b78283186a082416d8c55151a0f8c61187ff13610f8e1d5884a876f24f43f840298d4a1a0401483e30dc1080e16d85a118aa0034101865f07571bc44e686b5183d0afe0da82a90536200c173800d0d4a0a8c053886502de015c467856f0506062c61a820905b6168446b8007002e004c0cd802101e60e7c15f86050c3e0dec1be83b713a2116427e812d075618a43d98203907e080c3f447b3801a197c2e986f10d6a1eca32fc81310422c3c3e343ab901e20ec414881d146a1e4215fc16f055203cc1418c35041206d435285a1057e1f0428886650a3e0eac30183b708b213f4370800d119e15bc14182db0182315432f883d0fd226ec3df465f9a06212c42b881f0fde1ad41e0826d0cbd0eae33b8665071a0eac1fe845e853709cc13a886502de0aa414d80e918b7005c0034a8d907a1fa43df8a8d10d5315661a82090eb131361548c499652077216ac2d50d762e5a5a4cb49050d0f962d383e4880725642014c4382e2057c02d49df90360f544ef8043007930e61ea80f885af080416b4b978d022e5a614c66118431c0c54f893f04721bda60dc1710762143260bc3b10a1d30562858509075e118a609c4e30a15304622b8c0f875e143a512c379075228942854ac788b212a445a48d38b4a1e423afc45d158d055e0ab88308c4f1d9c3af862711a5302609780110261300e28c853c8f57166c2cb87aa97ff0b1c3b6877507d615f42f288828e5f00c422d80f28e0f1c1c397490b875e059c22e850e8b6b221c3f845b38b4e242a2a4c5b50b661522114c22903852ff62d483af06e91fe652880af001223f207bc0a7011e1fe407b805a97f71a0425486e091632a743e746598c121962141c8b1014e0a0a2a4c57f0a9105ae0b5805a871714ec1c5863e97ef1aac3678a4909060ed438a850a97eb133433a416182c2134c2864bf384c2151a54dc5a904be2a6a5f8c509071a14325f6c4ad0dc120ce21984c710652f96432817511d92f8e1a1856285fb185430982fc97ab11442824bcb885e20525e0ca470c892ea60b0817500b52d9e0218b5c96c300f40c98bd496bf0ebc1b94b31876a1432581c3b510c92b6e0b6849f0a152b162d48ba892c30e244b04a13886e205202fc6c70202017a4dec49d095a0dfa362c5190c1a24044be85e30d8a171c581877f02fa235a20cc45d015e26f41a0841903762f2a506c0af054e05cc56249fd88f6137a4fac17502c22d9a4e9c683120235924dfc3c909362142491c3291a1225f4184491b878e1a8c1a089fd0b3a2f023ffc6b10fe11cb63068ada8ceb1a745b0431d8aba0c72261c1f10bda087223cc4c30dc50c26253849b06fd010e021872d0d7a1f7c4f5830887bf221c3f24043926e19d43ff839b0612062c35e8479110e0a1c044891b0972219402183de8fff1af4386800d16d51ed61d4850e8eff000400281a28dab2c440da8a05068519d6169830903160e6c35e855384fe09b448d828688f3221c3f143df8106246c4fa87668667163c3cf43098d761ae41bf86710cfe17ec2a1832506320e6c35e83090502197413687e307be1f82184c5fb0daa0e6c35e830904da329c48d43098ce219fc2fd85430716283436a839b12461af41848ca712361ffc4f0886508f10c263da867f0ce217ec2a18333064a14f436a839b12461adc35d86b90d7a26fc16987ff0622246c041839107160c2423cc9530efe022c3e743098cea19c41538309015602bc0538479000e142c22f80f3053a00dc0c4805703f90c26153866b0ce619d415180ed05ca154c184847908be142a4dfc6710cfe17ec2a183910dcd246e3f1808b0f011ffe629878712ae1d7a3dac6710cfe17ec2a183910daa0b4437346d587361aec35c86bd0ce219fc36a872d06fe1e743fa87df0bf628341368543072227243da82810106022c3c182d513a6284c0998b3102691cb61cd89230e4b03e43a746d58ce2246c49186bb0d721aa433f872506fe17ec36a89be8e4b19c448d839b12461aec35c86bd0cfe03e41bf87e3103a17ec59589be8dab240c3ff409d821e02721cdc6bd0e9209b435c86bb1a9219cc338867f112e09fc041818b07fa1b542a141c187620db208cc11900220e6c0508077020a07041bf447f88ee2d7a23ec47d08fe19f2303c72d0c0e1c925edc45315712f4e1d881750a192f2e22a84d300b61de41d8837281c3162c0704bc1875e115c265834115de256c1b54bbd82e603b25dcc97115352ede1d484a70a092ed61da892c928f166428c894697671424036850496e31a7c2688b70975f12b43734bad895214141d785ef0c662334337870297530ebc3244ba589a21c0a5cdc753172f12a43724b6f8a0a143c09e817516cf016c4b886150c8d2c6e22e81730a1d20ce3488832886b0c0c5b7428f886a0a3a4b5c30312d5101634b84048f6f0de43db420985560822119c45b046529762d48a5c8e770aac39d4aa388aa2d9a4f0c16f1635) (ReplayFast.packedGroup 6 0x2bc3538a050525004e008801304ba029c00f8c5b00260b8c2d0401f80420aa417288f903ca007c2d48011032e065407281230ade00a40c582db05ce107c32583ab024f0354414401f85520b9447c8011032e00a417380e50246004c12e80a70316049c0798165003e1e24412880701160c6c16d83bc803f04a4419801e825303544094127832e0f540c58083151233ac518883d19822042091c01300420aa417288f903ca004401481730246065c09385ab05ce1e34271846f10ca0ed4287412785520044009817301e6097405380e507aa2a24154817301e623b44328127182d048e0088013055205cc079801713b20972009c02105520b9447c81e50ade03940148011084604a400980a70f4a0b8c10a82e70cda19843358083011e0b6c091862102fe11742d5819d0a7207e42e381d3041215ec1f1417f824604a400980a705b6085404182e701ca0f54014864f05360f8a091c1290026029c173802101ca0f5452e845f024504a6531802105ca23e407283d50022000c0bf8195032e06040e78a5d05ce117c581812317ca21941508a9310c6014c51881290d0a142c23f84e2839f00440cb819500420aa417288f903ca00a42d5845d05ce0b6c20f83e30c962cbc4b687ec8027298c01082a905ca23e40f280e507aa00a4008800710ca067c009836908be0ed42d54021853a073a009c0130041073e0d88a7f039e23b20ecc68b07b9074e4de86e0839f0b6c15481b114fe085404180e50022062c0ec81cf167e24f43f741cf842a004407283d5035a0aa451c8a8905b60b9c00b8083039e074c014818b11ee0b644e383b70d1624f41ee87ec83b30b6c0d88a7f035a1b244b58a3905b1039607282bf03b20c8c00380a7042a020c008818b05b624f43f1432381ca0044154832283b30afc00882a903b20c8e00b8215015623e414e81e4857f0aa461a892a83b30afc00340e580520044154856f03b225cc2d485a7068e0e34072845b18660c8c1b6839f05ce2194003873b010600440c58029032a0b6c1b2841f0c9e174c1d587c68c9f00440c5893d0fd90eae34586090755107e41f883b16561fa21b2ca69107e251441d425d85520972191c2a91866004446b836506460654531841e8b6b1ad45c1441f85521cbc04b805313c221921dec93d106d03960ec8973102a039416d87e305ce2cbc41040e5855200a400881d912e616a42d3838d02e61ecc0538007032a03921c6c3470036005c0cd80e508b6139420f873b06da0e341de40e5903a039440c41d98022074c0ec80290e9a16d43278697033e005c00985ab042a0b9c0578821102a20cc0b9886516062a4a34bc01103a600a4154800702fe06540cb88030f7220642d5881505ce2084419891102e6207c432882f076a230c4f0464f80520aa40538a0505ce205416d88210fc620cc35a8123120620722dac64f0022062c17382db0b69193e3278029068a30c43a68751057e0aa434b8459083e025c3c280068f1b05cc59888648f0b05cc00881d900520aa40ca81970b5621941da8abf0a1d1a5e41980288c9f1d3400882a9002e107c01484430022067c2d58b270622004400981d90ade21946a980208a8f20cc3a8441f82e6116407942bf814e024410a42939212316c10a425d85c62d4a10ac2a905c629fc074412390ca097400882e314fe0aa459480e9002e2f945818a93042a048c4614011802200a4345828505260afc4b983dd101d0afe14280290d16004415f882907bb15e420f4293850a00a43458011057e15fc149841f10510a4e014857f050a0044531885705522ca4074808301e2108c3ff81ad05261a9c229854714720f722a3c68b083e20721eec349068a15fc345841f07ba1e42142c2e70eb9004615f8a6310ae0aa459480e9010603c4173802904be079c16d85a5002220b43f8883f0526114c136882119d6212c1428b3f19410046154802914c61ffc0d68857165203c4074825f14ce0b6c0f385a5068a0a7c041842300220acc2a3845f100a28e41ee878480230aa401482e714c623b43ff81ad10ae2ca407880e9057e097c432884508a62c0c51c8a930f1200444318bf700a60b444154547868a020c21182b308be151c40c8a390f1a0f76246864f07b9151e289864f146626dc3f142bf94c6215c1548b2911da0b9c01485470f660c3c0f387bf057e204c424888114750afe15f87bf0552298c42b85470f661a5c469880e8d2f0afc59482a914c623b401482e710ae03a42a387b3061e219434b840116062a4c00888cf10c62204029878505a22fdc40848cf96520aa453188ed061e079c2d282bf119e1e3215fca6305521ffc42b8b2901d206b40d882be91a700a453182a9165222043df88ed061e079c4e688d30f19273601488810f7e1d64467cb290552298c476802905ce215c0748547061e079c432869708022c0c2d28bf7152620f40088b3f1187014c431c39914491efe1548a6310ae151c3d98b2911da00a4173830f03ce15bc34b841f0f2a204a3d9c03108ba03c22a3c02914c623b417387b30f7e219416d830f0a8e212459787ec8f7f100442b8a6305521efc432802b08be03c23dfc7bf0ffd215e14e87ff94c623b41878c4c8f7f298c15481ad05661efc012829d01d11efe00380a710c621923d9c2e700521efc62681ad10ca0a743d988628f7f298c18788ec8f67))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c3fa878307b21fca48fc0f100e603ca484c745105620943fb8a8b0cfe010c4cb48fb875e168c324488d8d0619dc4468b8091db310c3da48e98c9e26f246ac5f511a713341bf48cf93b61d12465c82b1022342440f48c38b9217f4461862a8f2f0c9c3cb48c3847e1d1245bc95904ea19f2451ca5f0e89226e265850891270ec4231487b899a2bda431c6810531215e4f88766842b0854585484b8b4a10f210cc30b047608621c5c5f10715212655e8744908b134433a483f88ae214207ac0f5169520ee5a18744857f0f1c1e589590686313c15f4219890608622f9c5f30e8920de41287d1153a1e8a417c68108ae12a4651482d89521ba236ac3af0da9208634084b312290ad62d282b4833b169c0ce8a5a852f2b9433f8b67052e07aa40bc3af1635204e371866115cd200e4fa86490a16133c4b847ff88ba14220ccc1990e890e5e1ed8acd07920e5c1bf477390361dca3fcc76f103620523f8c04311d11f1e0ce8744838724ac0e147bf8d16228a3dcc3af0a091b56621850c885b198433482a705ce2b0c3fc441391361d120f5c04303d51046539874485872cfc3a242658daa06d4586425984b21d12116c4b314a508461618744822f10b43a240d38b4619fc021845d173a0ebc5fd86e10c9218fc258849d095a08b41bf8c431202183c5c9851b0a1a084408b826500b6034c2698346822f168c02a892709c6045c2098415082203ac33e807715111ece18b8895028a08ac02d47b1936607e4117856485a30b443a247a59ac21d022aec2c305a21fba190c55d06411e4649b8bfa8f1b112c45b47898f461d8461887a08f0f009461887a28f0b1a2c64e477b8f5a1e8c3b0877b14061e823c0c6a10d3e1f4239dcae10d3a184c3208971166d05ae0ad816a8e5f310c28744eb91260ee2077c0ed197603ba0c0c52103721a94399818087271d142e2874f07260b4c3f982d3059a1f7c25b89d50e5e13ac4f887fa8e5f09b4455879d0ed227c44aa87fb03160f921c9c74f072624dc68d469793e21e6a343c6810ce61ae435d895b07f91a160cb82be87271d3c3a583930e8916d630485b487271a0425b893319be0e4c37386730b9217d45758083112e1fa43ac858314dd18a664887588bb3176431445c58b8a1d3a33dc9c90fc5193e35c88fa8c430d6440c4227812e1a0425b822702ce1164563839511aa24922e2c6210b8916de22585b68c430b4c3a545b387fa16cc1fb45c58e961714310464b91561d0a310c681096e1b9c4ae89328b8b1d142e289d51a361af402187e88b8b020c25b81930b122b3c2e486e68a6716240c985328b670f1c23245ab8ce2147c3718cf70c050ade13786b5056e2ccc34a45a187960f1c05f457b8c4a23ac2d486408aa31a0c5b28a1e8a7317442c18bd68a0f310c28344c9878e112c1fc441f88ae26fa1f1c60f0572171a1eec81b007909de28e82770cf90f3e4658af0877b19a45cc416f82de098c03843b78d5a1abc39043ab8c0e13221c9c04317f10a8602182a080df05cc22e8a0d062e0b9c172886500de306c661850e871b25f41bf436988920ffa1b2c5b117c50c8e35886830d9a1724191436185d22ea42854323910e225c487818b0106120c48f42bf8a3a16ca150c67f16d10a6e25086bb0792233214cc4a113090a4e25488cc84bb02bc2278c310d4e0f1c1a28bb10836231440187f9046a05243bc424b88b22ef2113c16708b212ac284421597e62192104c44b11a107f66558d5507f1077629185c50cf9074e267850a839f006c64941b184aa299a0d6c4cd093a142a0d3c87b0c2616740c0c3430ad904a622c8ac70952235c1fb40f787261ba2069c03108ba2d7a014c6f500361e2a012c2a90ea202bc35389090252069c22a8025068a06d45028687100500963a881a7004a09d41548a05036203dc04181b5015e1a9c0e98421098a11540948817005100963a880af0d4e0aa448480070ea202bc0d3844f030204a4154802503ba034c0e781ac83bb1d4401281a7089e04a415480c103620bdc11581dd033e00f43ae41d38ea2069c227867b079e1a9c15480af1212001c40181b101a600940c08129060e073e0a5815101d21e1c04180f90eba225c1788780834f069c0a581ad860e04a20d3c751015e0aa40788c59006200ac4628803036206d40d6805a83031d4435380af0552114c0c088c5100606c40da81a711fa016c3d981ad82920d1455c41a7805605c407841818ea2114c35380af055231641258171053223f20bfc00d10b904a6008874a81ef0aa42a88453015e0f3c07b8081180a050423d89fd05e2042a091c201034d039640a8193198100a60148a9f0eb900a6004802b0052020c055c68b06c100a605382a90f6100860128c8680130044154856f0af215fc2b9880f0fe6202c00980210012001c50d823b04c22604055802913ca03a2014c099003e2a7c40940098afe15e4407857310160aa42b7802100221fcc004801f10260bc417c87e1130227ac0f340098afe15cc40580a704ea15bc2bc880f00421a2c154809111ba03a409b898103ce07940c581b1110e016c3f082f10011008600980110fe60094015800704ea029c54f8813003e024446e80f50282016c1768b4b0fc1007e07c880480270aa413981ad032e2b643d782271302095464d866105de24040fe40119652004415480210026) (ReplayFast.packedGroup 6 0x18427a869d16e20d1c15684b10e82120c4d685a306da2754079417d8b86135430785e5046219144c089710d6e08ac4e38bfb16e20df40d3833703021b8c1f188b905f60014139817d03b9069e0d3884f03720bc40fc41818cfe0184258874109ea120c30785e50462191426a86b70456016c03389ad130225c44ca89c717f62dc41a385ad06da27545dd800303f20bc415680f381e604b639f8773014222c43d040a188560732030c60f0bca08c432284d50d6e08ac02d8061135a26044b889c7132a2fec5b88b5d19ca245433285c707c622e417d82d7000a000c0c083950b5a04b448580a0846313542f286b709ee0ed448a805b0cca24d2106c6b70bca191438184790cda198418785c7122a0ae410684b105ad073635b88a9039a201c118859a839b1adc45483d5075e1e042f289950c8a15bc2d185a904761e8c2fc84d5138e25740e645f98d6e22a403585f90a191e0635b88a9137a1e042fc87b88f030ebc35b88a9099a0dfc55c85f988ba1fe2118c4cd09aa1adc4548231137a0dfc5ae85f50752209432289c70b1208ec4c08193038e1e8a118c6b711520d2426a85e50bf22d7448a8ce50cca171c1f1823100b60ed44508645138e26040fc85ad030220da2fcc43f090612c4477459b8d6e22a433a87030cc21e042fc84b10b3517e635b8b5d0bf2245255cc5f5095a19143da822b13592ace3ed81790f592a9e3a18a99831a28b43a34a8d8f9e2a5c3d04a8b930e1d52544c9050fb5103e07980e9081e2f62539c75d007a1d2a538c9b30336086a537c7cb130e1fea531c799130e1e9a18ec31d0a59297e05380ee94b70f1c22683da919f0ca420f88ce8f2f0dac1b9879718ad29364c3879894730ebc55949938d022e6c6038bfa892b2fd43ae4267892a1eb40c983d50a4a29343ce8c1d07ba277c38f8bd1168e1d743cf856f04ce15cc51c873b075e19d44c988d4949b064c52681a90ec129365268a53968e1d62526c4950f5a022c140826d04d61d243cc82c7164d12560c98494949714943ae83d507ba1d2a37ac6f500b5291e615875a948b022c67449ed923e27b2521c25105a20c5a51fc50f198614324d0c48309220fdc04bc0970e81100e2018740859f0b3c3a0483b808620ea44dc49d113526363418329131a02441e58b948f7b08dc0f0459b954a1d0215fcb110b3614643de89a1057d262e25587408b43310c07980ed0056262a0f6c0850e8106de0db81ed15b100de01b80550b4128ee0b68740947315cc2c186130eb128de50e8748898715bc2b985830eb20ed43098646842305d459841ef842207bc16e825704390e864df800683ab130c0ea878286a30e842218350946717cc5044913878e244a0cec251033928c63448a198d5629e250bc2a714c60b0a467c199119d281618c8a4c88c7143c28584cb08c51f161d487c492471a0441645f1868a26922b8c457075e1a0c2d183290ae2107c491897d06fe0d1c2f88ade92471a0c49145778aee001a501c26b0e8d27f61fa8cab06760de41d48bb71742143a4fbc2dd02ea290a4facbdd19ae0eda46fc5f3082614ec667801711bd279651f89ae892b177424a49db804a1f42410c6ed199620841bf4717895605ac28741e58d6e17dc5fd41c383860792014c0550e2e1bd40148c7493b31cfc291c7470e9600443a141f18a4607c42e349018b4a24024eac3f300322eea4e6c7cf10361d923b9c7731031272e2f6837e9353256464647b18d7226a23a2c7350a7906ae0d58744856b0ad43a2419d833a1d12010c0210e89080610087b0872708041c945ab840216aa2e2c2010b8915762ae8744836306c43a249c797821d122b5c56b0e89130e2618744937f2a643a242d585aa1d120aac1550e8905760ae8744936f29c43a249b395961d124a8c9510e89046610081188eff08043bf49a993ee1d1221ac4350e8921b64368744932f29143a2498594961d1245cc201117125ce67d87448f071e0c3a246f38de61d123f3c2010fcd1f0e3e187448b1b16343a2471b8e361d122bbc5770e8902b6056874491ff23fc3a2477d8efa1d122c2c5850e891bee37d87448d1f1a3c3a2400f801e1d12109c2130e8925b658987448e6b1cd43a2486790ce1d12395c72b0e890416100810492d726a43a2495d84022cb24a2ca170e8924f658e874482b305643a24937948e1d12493caa70e8924964e5874491ef080447b404180821d1201fc03f0e8907b60f68744841b08343a2425b84b61d12124c2490e89091e123874480a7080402941f183e21d122f6c5ed0e8917ae2f587448c07080430141ef83de1d12128c2510e89068e10081a2809b08040264051840201420fdc20103f507e610081f8843f087c3a2404b80961d12022c0450e8917fe2ff87448c0318043a241a58402069210ec21d0e890896112874490fb080443e42d984020b622f3c5e70e8917de2fb87448bfb17f43a242cb85961d120cdc19b0e8906560ca8744834306843a2420f841e1d1212ac2550e89095e12b8744859f0b3c3a242c985921d12454c69f17491ff650c881c8fe3114c28441dd87a607723c1c5231151136e4b5874483eb1fc43a241ab8086136a0c4c523035607d40c4470b889e0f1c45a87fc85cf1c2c046421b84361d1212ec0250f421e8c3cf8879085a0b9c12e43d98f9600943ce40d38bde2d9c25484b101a6)) (q (ReplayFast.packedGroup 6 0x1e7208ec75317f5033602280e5068a05f41bf89bd0bea0ea452a86e715f216b408e874f0d022fec33986a9019a07740f2816b14490796022875d0bea0ea4344824d14f219120eec34501ca01140be837f137a29542fa86e7023a1d3c3408bfb0ce6033435e83a915f216b416b82550c8a188c02b805903b9033622584c911a21ed409080cd03f9077634080e5008a27f422c81771825047607280450eba0f5408e417d86f617943c8817d0e9d0736258821682fb01143ae85e506f61e4408ec109008a292a084c7fb07ba2062072c0e502fa1d0408482c7023a01820e3c7050f3506b63868179933e09fa08ec0e502120b4416385e50d722fec08e801102f219ec072817d0e82047408482c705a200440f2817982fa1d042f286b917f61a643d0411d82120b1c0be87410bca1ae45fd811d02e305c43e7411d82fa1d0408482c705a2046c08e8171811625a208ec5e50d722fec3d080f302e2261c40c411b952e3382084c17d0e82179435c8bfb008a193c37386e3090619943348661023604740e681ad062e071c0ee81e90e7e2c9c10681090602052436a8343042205e455787ce842317945aa884f15f905e60bc85ad097d083627e845d0c8a19242d6860c83d303040f441dd839a179437381ad062e046c0be874103ba1cfc0f4c2b105b635820eec5e50d721b8c33286e7038e19a4327817d008a2c9c229810903ba0c020e6c11d02fa1d0412c81cd03cb022c38241dd8cce1984269899c839b179435c8bfb02fa1d04327811d039a1cfc59388b11031073612c80c118a61c1208ec11b0c9e179435c8bfb0f4e1e8408e8259133e2934593818183521cfa08ec5e50d722fec08d87a10dc6199c33086690cca1b9c241864f02fa1d0402281ad062e071c55687a303021cfc59384530212341c1804109835a0b7416f83b50c8a192430685c1021216b4160802d023a03aa0c0c0c1144e07a4158411b8bca1ae45fd83e917ca046c44787ce8237097c2f286e70d72069c39f83e901e60d1437186670cc2120c0be87410302046a0e3c611126906b65d4850116e9069e0b98aa083032f940228423087e10a422088070e7e10740b98a3d05561eca0bec4b105a633920b8c5e506f6146c33f884a82830ebc2ce8b9281e7097c56240e58a620dfc5d78ca7058e1d0403084ad008a05cc3da8453144901866b0873e808b018407288d501e601145da83608237021c51040e581ca01844de804506c213544b887010c8903ce03089bc81cb2ed4022c6b7008a03945fd80f3095a0ea43da811b1886028208dc61704561912079c06106fe039402286b7099a12742848bb318522452072c0f30bee064c07285c914d203ce2fa85ef008a018435b837f099a12745d687b90a122ecc40c880b02fa3082072c5f500c21adc4698674808b018407984cd162a1adc5fd80a101e61adc27a8b5d008a2d0439d856f09aa13e430989c70c8a08ec072819304fe071c1368a6305e21e6a072c7a7133e071a022c45d01e613d437386b717f62d7426884c5008a0b2c072811b10321c4c405411b81e6134435b84f516ba2fec22e86e7008a0b2c07284c5023620140c985870809046e07984f50dce011416582cd148a1d02072c82501ca201a022c0f309ea1adc5fd8b5d09f213ec26684d509a201843a7811b104a0dfc0e687e50c2e09b413f805b0322064c02287a3126e2a4a08dc6b717f61d3c22e80f309ea2d7426283c102361014405411b8d6e2fec3a780f308ba13d437384c50e261f84136827f03261e3c4f3874081e7018435b80f307520ed41d784fd153e046c22c874d0e9e05f438186330c2e245402d8667028205c20bec6b716ba19d433089150b9215d43aa411b8e7e1adc07984fd16ba0ebc1da83a90a0619d403081810c0a22a43818c150cde24fc5fd81e50b9218f431c8171172e0f540a0805b046a0b5c157811b072620bc644883714c605f45f38b051015060635b867501e60ebc1a284fd075201841bf86f901e60ea4030837f0d6e13f45ae83b50a0619d460a8b9717f6079438c83c90b9218f431c893f0282016c11a82d7055e046c4178c8914c605e40bec8890fa905c6240837e825b314c44240f381e60184096881b02e21cfa096c0f300c204b40b8c171137a142a096c061025a20843a7412d81e6015c35b80610bde17d42fb837f035a05ac09682f102fa1f3c4c3877282fb2e5c15d8718825b1adc3a782d7172d03ce03086b701e61d3c5cb84a917f6116428585f5027605dc08a871906fd03ce03089bd0d6e19d440d873f08ba1d345ae850b18421bf40e688810ea9018635b860f0bca01843818661122a03cc27e820c81e701840798211125903ce35b80610cea183c2f28bfb08f21c0c33685c705721d3c0e68cc90d421bdc28683af0e9a109c1cf857f069d02863a7806790361cfa030c6b70bca183c26a8231138e018425880a10b8e1994371887d00c2179435b860f0142171c28d8bfb16e21c441a382310c8a1354115805b00ce13d44ca89810b5a0db45dd800113aa12c43a08483135a02fc075812c8143018427a860f0bca08c432284d50456016c03389ad130225c45b8817d0d420ab44f680f302fa1a8430785e50d6e2fec0308b7109621d04241873f139a028440a828f100903ce0be86a109aa183c2f282310c8a25c44c086b704562fec4ca805b00ce) (ReplayFast.packedGroup 6 0x1d5207dc44709a2108c3338661082e1a0c07a8447084619a43328657050209fc041808503160fdc3a0832b000e0d4c623871681eb26c43aa40e5865a1042066c68310a2233c33b83cb0741031604180851316132203cc7cf0fa2257c3b2406589961fc2028c6150c8100f6028874100ca1cfc00f803d076a0b746b0404580c21d0201ec045019a127401e806508c6052c02887410e7e1c8c1ff4045819a12741d7804509962f52022c0cd093a007c032873f00a21d040228d630dcd011601e80650e7e039403c80c5003e011410a40e58882284a062c03d00ca1cfc0288741010a031406cc8850f9d031600f83af019a1274032873f00a21d04042893d16ce039406c80c5029607dc28540e5803e033424e893d16ce0d8c3e840d9948a1f5203cc5c900ca1cfc01e80cd093a007c49e8b6700d6267c0d4406b83d22062028c04500ca1cfc066849d003e00f449e830316ce0de4169816d07261b9c2e4806b075e142c23d8051025e04c408c889517ca01e40c980b90b162b544f140b993d21e6a03cc7310e7d01ae066849d0d76007c16986e50cce19840b6807900ca00f449e8379008a118c1da805108f6040407d80ff10ca305418080b9056217c42104065819a1aec24e801f02e6205c0328453068601ac16986e70dca2c9c3a380790cca198406f812f08f62b6c31c8633111e158a035c06b0e81035e26788be80f3007c066849d0dce0c5c4b8863d03a501ae066849d003e205c01e893d16ce01ac0c9807901a7221c3a4407983260b1c56b86e70b922f446898cfd04cd01ae066849d003e24f435d803d16ce1b2440c89e70fd20b1c56b86e5164e1e9c54b871c80cb033424e801f02e600f449e8b6706f2143c28483b5099e11ec4b8805100d6069c59382dd00ca046c3d3406b819a12745b3801f127a00f40b988171136142426783790a1e0ed423d805100b613141a182c700ca206440587e9104a09b41e088ab080a1e9c30a81b316b101960c9855280a30b4c0988c0900a100f600f80cd093a2d9c01e881708b20a6a01ec0cd0d76007c39f8b97058e24cc3d2401f819a01e41bc87910bee0f24340801f093a2d9c01e873f08b222d414d88f51956001c608808301b2035c0af870511e622143cc403d808a1d7401e80cd00f2007c3a386bb079212741358a01051a0a043a0808319be16dc15b87e4807b033403c83790f2217dc00f849d16ce29ba00fc079007a033424e8b6706f21e4422b85c90bee007c3fd83590fe5007e022875d007a116439f80cd0d760de43c885f70b920f24211849d16ce1a2400f80650ca2131407a8480803f00f422c873f019a127400f845706860de43c885f7060e0c140a5814d047a1d0466f87430b3e06d42b3863303a60bf2032c0c9029a1d0466f82ff0fd100f6066849d16ce01ac35d8379007a030403c868107921e445cb829b053223d465585c90bee0ebc60883190a0a052c09084cf16fe05dc0918065060e1fec0c98c3d11c6034c2b781b503c101e6066849d16ce077201ec045019a12745b3873f01ca11dc01e807914e500f606680e5099e1cfc00f8045093a2d9c35d8741007a0ebc51f8c4314e60bb44c9403d8eba2d9c01e40e58e7e007c022875d019a12745b385090a0a059c1d78741007b0a6c084803d0fea1fdc51a87f2803f033426583cd0d4e007c39f80af08a6106a00fc0cd093a01145b3801f01ca112c08e40e5819a127426586bb079a120435385090a0a105c0b58115075e0d1430a81bb0dce1b9431c86650ac9007e06080cd093a132c35d83cd0902007c284813701c9007e022875d019a12745b3801f0d0204242288102823b11443ae810902071d3c1ee862d0fe5007e06080cd093a132c35d83cd090201145b386e10dca17242fb82d702060394228801e81cb14245d98176803f1d7422581090326245c00f87f2817702ec03d83d1090101ae022875d019a12745b380e5028201ac2fb81cd0dce1d04165874f07ba021c569406b808a1d74066849d16ce050408480e500d61aec0f286e70dca172431a863d0c761994330850b099e04744c083dd03d3344c61e41e5808a1d74066849d16ce050408480e500d607943fa862d0fe6034c1d781d3130107963ae817d87ba1d3a0a0c0e5019a12745b3806b04761aec1bc8791172e17dc31e850b099e260418280d281cb01ac066849d16ce1aec39f80e507921164608829281cb01143ae80cd093a2d9c072411d818230f42b9858b0aca1e740da890513990396084803d14961fd2069c7e712a90336072853102820f54254811d019a08ec0be814b01a61cfc0f2821706160e4a0f2c14b04761d0418583690fe5034e0be80cd01ca14c40a08bfb0d7a12a4373811d01a6089c62182d7049105f60228531028212a43c883a90a1e112c51240cd808a1d74298814109522fec35e86a90f220ea406686890c8a181430a817d0e7e0794463850a83cb18540b587a482fb11644764141808a03940be80d3819a2d9c33f85ef0a32165c25684a9137a050421e40cd808a1d7407280cd16ce12a43928b6709621d0425484830fea022c06988610e7d033606685e501ca0dec3c881dd808a05f60ee874e819b03341d780450eba03941bf89bd0bea1b9c57c85a9023a04240be82cb059a1d040ee8b610fe907763ae8a4b021105f6022875d02121d3c1ee87df143a))) (q (q (ReplayFast.packedGroup 6 0x1a0411641b7833206da004c0091019004e2d2801284e31174506426788ba306a12dc5970e59081628d8b9083fb095437941538a4a07f20a6c5f3056904e602188a282271a0456341098d462a8a081c5e516a903ee224874c81931b9437185ed13790316446898c8187009458884010685017e0488a5e803f017c3ad80c90eb2030c40d874f0606007c0628b6702a6120c25b830b0e8202140898205050d032602f80c3109a1d6c062c81b0e9e03041cd804480bf03246a580c910361d3c0618683018a032440d80fb14020424133827f0316030c3a781030b1e017c09c87351452154209cc81b04e1017e500874110361d3c08184690272000c12d85cb029a099c43a805f0e9109c6120838313dd099e2e58657129e1b342ea849884b7030c064881b0e9e1a0c062c0c5018d055604280c68273206c3a7846901f6040c00680c30d06043c09c8759018a29d414082870cae062c36681f70712152424c4139821e0f2423486830b9605542ea849914fa253c09c875c82ab0f2434189670d9a1d7432b8139899a04e450f80ff1a3d0536133890e80bf0f24494805f10f609c416440fb81f61d3208ac4cd0eb903ee40d874f0206030c341845710a22b3433b808312ea033614085c9184d0326061881b0e9e108c2248447086e1d342b88759019203ec06685d70a8a1d3c684875081f7107c34184a910a22b3433b808313110336223881b0e9e030c224874d0ae21d6421184370192090446584ab02a9030e061875501f60c0c5a387591122053205bc6a7016e134c20d40c3819a1d0440d874f01821d54061878f008a096c35d811506fd03363aa808519d203320a6c01f0eb5033604288970e92030c40d874f01821af402240c98d06107c39a80cd0956129c3a0837f010a2e22061c0fb0eb5011639f827d008a05340648b57018505360a6828f0e8109f602284a10e7e09f42fb875907921a043ae82af11221f4c5718b4d056e03240a682d50e810ade25083c90d02108c22484370e9a32ac3a88a0f000d0abe02284a10e7e09f42fe875484fb26dc4c287a4808b0abc13e8044855f09f434082cb05320dfc2f6877110590a6634084b30ad509f634089b70b0a272a12dc6b90bda230407c84b10dcd085e341837b0f6d066e2cb851b0c1a159207cc7d304e61d3c60e874101f20a6440d873f001a10ec12d82170335096e07c82730e9e30743a08299103609f439f800d0876120c276839f10b6096c0cdc19b0eb1096e493825b153d0a663a7881b0e7e10ec0068409004a0a4e584874284e709cc3ad40f984e603e43a7827d0fa60bc43a4427d98721d7207cc4c50e9e003413680f916d610ec006881b0e7e066e13e882281f31d3c07c875d0eb21d6c006843b04da30743a0881b13be066c4e4873f16d61d0c13eca8f0049066e3c785f7042e11e4307885a807f01544d9803f03360892139c00d0e9e03e43ae848b0e6e1b3c32b874905e22daa10fc853043d084e071800683db09542cf802082ab23243a041158c023292062c759018215c406288bb022a00343a8874d080e1e5432e88ad1465045606087590ae2031445d8343010a206c08a8a7b0eba24ec53e846b04e504560608571018a22ec00681150afe2dcc3a841158ae21d3207dc81b001a22440aa843708921d3407d85d10eb221740f640fb91220554224874d086e206c10987591362259c32b874f0ea21d7407d8114842705fc0aa84370d9a1aa435586b10eba21143f282f1120a1f420f6c74f12361d420aac15505020a4c0f641559882206c32b826d129e1b3424185db04fa0a1c042849908d21b344d881550b1607220aac287010a1d0404185c90eb230ac3a1874904aa084c16481550aed09f613e80c685270034620810f1386206c13f82930d52194c32a86ab0d5e1d7414c86d309320e1c29685390b1215cc3ac886f1472130c48287e112961f3214cc00d0ba214a43ac854d108a101c3a84293988211b4367428f8dda1a3a084c6af10362f844d8875502121b3c23582730d5e26c43aa8109018d09ce006874f08121a0c062875082130f84224874d086e108c5f086af08d2206c36786cd090617242eb80cd0f42169c3e3853f064a0dfc2c68109120a09ca146c4d10eb909ce3d088150f9e0d045884271827e1d72133c93110d5069e12f81a68477021404485c50e8108c6275863e84570f2422c849b07f1039e319863101cd04d609a8740844f185411a8566842b219418783b50c9108361d98ab481af12845b340d1816a0f1c23e847f01020fc432640b18d06248419a8c030a3218543068ba91a920f2424d8803076a016c267850908960fc41a180d10d4a231447280b108fa0202068c0d10cd6035a0fec69b16f2211a0fbc873141107a64e487ec83cb0b1c4748a5683bb093c117864306a6159a0e9c4a50e810736138891c82ef1aac5c1416d807a20420b5c4a30e81059e194866715060f241c641418d4a0d04551896f0cce0f345bc88e4826f005c0d1412396b62fea090c4d300b5047626583cf0901046e34184a7134d04660dd8564822b031414041098cce198421b8447084604543ae8119021213441a28416823310dc3a841158af21a2c3558967167629f42ea846b07550426220874f01f7111c07d8103890612ac616874081f7108c3338661088e1344341841b01f601cc1fb83190a72) (ReplayFast.packedGroup 6 0xcc237837108c22cd44a141878c6a18cc18b8b0106dd04f6069859d005219942b186150446199c00e8379125e029401e8b270e7e061c373863305b607ac230829d045e108409e805b1ac205a2117c295164907ae1b58c5706e5061e593801d014a00f40e981798a8204ba014c01d0d760294069859d0dca074c238846f02f200a4059818703d60a744a141eb807a2c9c39f814f0dca120c497846103d5061e069859d044e06f20c2c43b179502ce2908184805305e400e86bb0dca11bc23880a501a624bc2ce803d0a6a06cc0598421045e016c014818705561182117c25f0d761b940e98483007a04ec18b82ab03ae11841b981fb8a820e7c279814f0e7d07ae3cb839f0a8213ca059c0b303d6051402d41eb80aa00a415580bc81670de45178455016505e600e86bb0dca11bc23886e306f20294069892f0b3a00f42b386150c661e5c0bc853514ba11844a180b3966a0004059833f0de905e600e86bb01a624bc2ce86e30ace1b9423a85690cf217dc1be85210c2a07ec1608605004f069435a879b146e1fa200ec0d30b3a07ac00e8001004e05e41bf83a50bea34fc10686e708da18541c8836f00662c9c0de82230dc619c4335856884471994330856882f31ae42f284bb1321009e0f580d30b3a009c2af85610ab234fc1bf85e5020608343ab82dd04020962013c0d30b3a08bc1bf80d3074a16742fa863f0c920964236820d078224bc16e80270cae05e20f5c0d3125e167401e81eb0682088c117837f074a17d41e0846d0c9218fc12c8605052e05e432b826b17061f42111c59d0306157c0818d3f06fd07ae0f5852101a6167411185670ac6060c330810319ee0dfa111c0d30b3a0294302860d06fe17d41e0820d05ba069432b86b5181907ae069859d0d521ae41bf83a50bea18fc30281a5801a1bc2013c60501a600f41a08026803b0294069859d000e07ac111822f003a0dfa013c29717061f444a987e4803b034c1d2859d0bea192412c86e7073211b41068327078224bc05281a505ba0a5c1578027003a0cf60418968855f1c346298280852f00f45938c370e7d08be35c85e51025088e2ce822307660e941bf860d0bca040c16e8641045e07e412c42238b3a00f45c9837f0bea0c9c23686490c7e288c2af8b2708c20daa0f5c0d30b3a00f4577834106fe0e942fa83c1064e0dbc1b58027084604be45e873e820b1a045cf40d3820a034c16880a481a7063c082868107aa189418180d319fa063414389c9152e04bc40587e90faa08ec1638b2717fd04be3408bd10b920fac3a440d3820a04bc069874c825f063c09787a6831f00f402182970bde165c157860d046104be1f482970ea9034e0978193031e0b1c069418f8e861a040c781eb0dc6172448b41eb8d7a01820c7cad70022263a097c2d3014904160f5818f0e9a0dec19e85c90bee188401e86bb13fe0b4c0e986e5156e19a43d3825f134a0af40828223112e1fa2082c37d0202041416e82c102d207ec59e812e867b00f43a6818f08860f5c3a7833d149d0dee3a681eb19fa0dea1ebc2d308710dee1bd803d0eaa06443a7833d07ad10e60e986e686f707142e485f7133e1d5438f874e857b0aac0b28316831f1d343a781eb0eaa00f421c85e506f6183419e83e9057a062c3a1818f127a0b4412c8225021e191402083b888db167c4ee4439807a10e41bf8805087617d423c44398e9e00f4312843908da1a6c1bf8479867a293c1e0446d86fe00f42fa89fb07830b4c1e086e6867b120c246814785a61b9a099c59d0ec501ee03d8719028e0ea2098c6810af903de02081308033036c0998019067a0cec34080f688c721043a7445188b2025c4c583f88893025c50a443781362562215c0930136001a213c16b11e910762de8224883327c43ef4411883a051c1d5440983a60dfa0adc5091766056c02d40479302011a203c5e7138d043e08784bc85b3043c16c40a3821e028a029c10f00a5013e087804e809b043c026410b821e042a083c10f020d027e087809e825704ac3a0413182621d02099c1330e8104be097874087ff1e3c3a0415b82b61d021f1c4b10e810f86257874087bb127c3a0404180821d0204ac0950e81026e04d874082d305a43a0416382c61d020b2c1650e810f3e25b8740859b0b343a042c5858a1d02169c2d30e81023e04787408127024c3a0404b80961d021e6c4b50e810f0625c8740820304043a040ff81fe1d0207ec0fd0e810c06376830087571bb426f43a98dda13821d0c6ed0c450e6e376861e87271bb4271438d8e061d721c3c4d50eb90e0e30c875c85e70bcc3ae42f585ea1d72175c2eb0eb90ba6174875c85ef0bdc3ae42f985f21d721b6c4d70eb90da630e875c85c30b843ae43638dfe1d721b0c60f0eb90d66309875c86a31c043ae42f185e21d721a7c69d0eb90cde360875c864b1afc3ae43078d3e1d7217ec6a10eb90986361875c8433086401e402984c200a2068c27501a10976153825c83ab1a24377405f8002017a0b3c67702cd06560ca81d485f71a0c46f426581860992176c6650b550b7e346854885af165c36241238086048a16ac58f06a107be0cc81ee85930aa42d042bb88ba1b5215cc1990e8904a6340812880df0a9c03742b78d1a2a1215ac5990831032e22480ca855f19fc249428f8d021f0a0f5c67f03d509f634188ce845b)) (q (ReplayFast.packedGroup 6 0x2cbc50e8a410f4502963e9820b0049025635c85ed124501ee35e8299022e04144e5407791160c1401e84c080e70144286864508de0e4c1a8406d80a21902029c2d900a60b741da89e080d30a34183838c80c300f43ad4051807a25343ad404d851a0c1c3c6402b84720e840e1802b00670bac174805a8053001424a837e80372194171830f076a0e843234005866e0c941bf4001800200741ac834f0dd60bac4b882e900b604cc14282e1071a0014237836d127a1b941a186650ac6167c4828ce2800b00741ac82eb12e20ba402d800506fe00f400e834f0dd60d64175838d09ba0a144b882e900b60014000801b0266063c1f485e519ca0844322810f081a1054034806d0e8e0c5c15880eb01060254047800703e2267c43f401b8d0204141224001803a0d641a786eb05d625c4174805b050a0b841c6803d05a20b4c18683110036167c00084dd000a0dfc2f282110c8a103420a806901e2009e6b08026800b17d41d686448003006c2cf801d069e1bac1ac8311061a0b4c16882eb12e20ba402d8133031e0e34262828505c200f41bc846f08ee0db41a1802900020014029833b037a15b433286e10c7201c401c8033084a20dc42c8ce280670244452402986f21bac01e80bf0052233466584650c7200cc4528cf901d100ce04c80dd00a605ba014c45f106e338c5d5802701da3164051402790e21d8200dc01d069e1bac1ac8311061a0b4c16882eb12e20ba402d8133031e0a141c6864119e2191c2f286db00d20dfc23b836d0686159c05981bd11ee079c000801b002e103c452812d0f9a1f3c3ea862d0ec90076069859d003a0b1c16882d3004e00cc69f804d00521674352873306fe147c1008102805314c41bf86b90dc21a04014404d8066009c5b3801d05a60b4416380d30b3a01444b881330c8e016c1718029009a159c0d981ac80a3015400e82d3058e01841e4805080c31aec0138b1e809b0d4c1ad88628067009c30a80d300660ecc02d83a50c1a0dfc35d86330dc2199c58f40338c1a009c5b3801d05a60b4416380d30b3a00f402685f50dae1b6c0308077017601cc22680d501ce00cc05286a5004625641fe895b118a01ec33e8557061a0a8a019c44d07e202741b7837f188a00cc02a83a881cf0cac1bf836f0016229206ac0d300c200f400e82d3004e183402685f50dae1b6c05d807306fe156c2aa835507922294243867c80e70dfc1d3886307920cac04e8c4500e6244c58f83a8817701dc030804d0c6a00742fa8615004e2d9c16982d1058e034c2728a7f00a62bb443281ac80ef018400e804d0db61b5c2fa802705a60b1c069859d00ee02ec22d8c0a8177034c29a802716ce007416982d1058e02963868281131e021452c40778a6a18341bf855b0abe15541e48a5d106219f403b809d00d7000c13d4061803a0b4c16380d300c214d40144061803a009c02686db0dae2d9c16982c70eaa1d245c7826d10d21e82026c60d004e007416982d1058e034c2ce820d009a01464328028809b1a0437086bb0d0e256c1bf839d13ae0132013c01d01a6167436f802700a201845c9888280a3093c0284061804e1284259801d05a20b1c03081f902060dfa030c06101a6009c25084b3003a0b1c2ce852106fe183408187330306159c2b2835b067a2df2030c0270942007436e86df05a20b1c069859d12b60fcc1f3860d02062e4c0ee8b8703f2060c2b340278e9e007416982c70e1d00763e98015803a17dc2e4802701a600541a080a5125e00f459382a50e7e0b6c03580d513d21f9200ec0d3003a02942ce820d07ae0b740148b2700c1009e069801d0d7602942ce8027041a0f5c37186690cc20b7405d897100522c9447e829d193502ee32083170c2a04ec4328300804f009c36c86670cc21994069801d0b3a02ec2b280e7062e04cc09d823510ca0b7418040e78d762c7c4b840bb804e1b64330866901a600541a0801d0d7600f430a855f0c6a0c5c53f813b0752016c05d81690546034c052802905ba26bc0998605034a314c5304027803a1aec37281d3014a00f40bc801d0d761b940e980a5164e04f200ac01d0d760294069892f0b3a00f401386610d461a9437186e503a6005411380e70f2e118409ec9e50051039e1d9863d121a016a00ac01d0d76009c33086e503a61a9435180a501a624bc2ce803d002a11843cb83b305ba00a200ac01d0d76009c33086e503a61a9405280d300520b741898015026500a64828170802b007435d80270cc21b940e986e30d46034c49780a50b3a00f4302863301ce1e5c1b3801502de0b740e84027803a0de405280d3125e167401486650446158c3028615027a061c0a282ab037a000c19f80e7041a0b74013414581a6167401486650ac618540c38a7f0c0a199c00e80a5007a279418b89710c6a05140a483d7128607460d286b50fc6094c3f24187827a034c2ce80290cca158c30a82230cce0074052818704be07ac0eb81d1121a1e2a0f5c0a5007a034c2ce892f003a0de401486650ac607ec31981eb08c2108c1118667027a061c12f800d0c2a181423483490c4a0dbc63a801500022cd421084c509b2016c038814b0dde13c427786b3074507ee069859d0052088c052801d0cce19942b1813d030e00f41eb86e708da120c0fd41878c2a0de4497859d007a06f4158800500060cfc0c3820d0dce) (ReplayFast.packedGroup 6 0x26e42e685db11320a1c5f0894f0e4e124417340638a22144c1a7867c80bb058c089403f8e9603e4001403b84e61d2a001c03b01ba000c0ad875500ba0b44187803e80bb043c01940038006037401e80e6807f00f43ac85d3022e30f2001c0dd00760174155873f0dd60b445cb803f051a0b84175803305d20c5403486e70a1617b403180031ac203dc59c813480d30b84155873f1ac20f8a01fc6eb05a22e5c15582a505c20bac0198315017a037c04f813300d20aac37582d1172e0b84019831501be027c15282eb017a127408589bd019217b43348667007e02040ca8006826700cc17582e105a204541a8810b026605d64b686e682671bac16884ad037a19a433386d9010200fc4de81f1000d037e1f1807500d32ecc449850a80bb0174142803a80bb0ac406e86eb00760c543aa805d032604cc032845300d22fc406f838306fd04ce02e803b05c2338c01d80330326099c1a180dd007a16c402e86eb061a2e5c18a82e10eaa037c1a782ed0ac60e0c0ba803d07c604cc28587bb0c05064e02e803b01ba1bac1868b9700660b843aa828d06c60d440c983e302ea338a0c9c03d0eaa1b9433281a506ca037e01e862880bb00ec06e86eb061a2e5c18a82e900660b843aa80df0e92064c13381ad00b906f63d8837e835b1bac5cb81bc80bb06b402e87ce837b09bc55288990f41064e3758b97051a04540c987cf12da30945574193972e05d65528a370f41037e1f180de822f160c08b8758825327c43f740dd8eb61d5401d803302ea037409485dd03261d641da85450a15064e0948c3b0ea904a606e803b006605d40ad82eb11f206f41da81290a160d841848192837b00ec17081d10ea9051e1f0837e81bb00ec019815b05c20374087814705b20d4408a81bc832705d40c941bd80760b843aa81bd03a31d644da8748837b0bac0de80328327136c3a74147807600cc0ad80dd021e1d5416785dd18761d6417f814681bb00ec142815b05c21d540c980dd0e1a2d8a06ec7550076056c1868285022a00cc0ba82eb11f20b8406e89870e8d0376020807509ee0f8403881db01ba0dfa03ac04101ee01d409a419385560a141a8803302ea0b843b287670d6226c43ac89870325045e2b78573022d06f61da8849080e0dfa0d6c2850f31056e0ad803b050a1d1a0c9c25905d6064c01941a587622c6a0c9c3b51092101c094811506fd056e3aa8a9d0e85037e020813501ee023c06f839502b5041e12c8ab0808f0a9c088403b8eaa1d2c01d80470dd600f45fd87590b92064c0838241034a232439f41a5807a1d6425484590482160c4f7814b1642143a083c6eb008a1bac5fd86010bda06b40834193807a1d643758b97168e0ffa023c74b003e1cfc0d28755120a06f402387db05e227c43a44047968e1d640c98c3f0a2a162402341bd801a1d6c01d8459034a1d540e8875904aa21740d981bd071e179c01441d18a7226c454083190cae120c43a83f6820f0dfc08a81070e31011e1ac874d075e011a0dec3590b3e191a01dc0a1034a00ec2008183804a1f4a01dc74f10361cfc3a787d3004a10a4346803a82270bd40c1404780b2011a083c4a908b2044c08341b386b2265a0d2c1a50e8506b613082cb172d06963aa8a37153a0bc43a3415f85fa0e34133836905f2016a02cc05902bd061e22e8c0e83070bcc02d40e781ce1d62081c2f505e6040c09a41799166205a0b8c369188505be124893702bf0e1c15d4149887e23620a3c25f0b3e045a0a2c2eb1289041e284815f020d04f62dd85b915a1040608080f705b9000e00181ff14e1019624e817300c904ee2d8834312a6158c08a86050e52142a099c3e3028d04ae35d8ca881d3059409a80e90256074c4e8407380e6143a094c50b00a21912025c3cd009604d208bc3590c8e0ed4019411192a205a4432410f82ea2e8a081c04100b503c63a5807d00f503b60b9850c81d70f9c19a88c50fad038628d8199137e22dc4b540dd883a086a06ac56300d20d0a05fc09b179e04d2059c003178a08a450d40a58b1e20442c887ad0b0620f42bc80a50eee007c4008b0b1511029601882831511025616d87da80f71d6c0528755012a05f434080bf0eb2035435e80b302fa01ec0c986bd003e1cfc340815101a6037437084b309420dfc3a684430f0a183410c40dd8b9214c414d844f17a2162440340d5812a222c0be80bf0eb203540c9801f0e7e1a041e78097142a0d0c06e8b8f0dc2172429882ff0536263c1dd869681bb007c39f817d0ce62bfc1fe8319131e238c1dd888701c21e6a06ac5f701ba1a0447840bf8d022d1c03d80d5079e0ffc37286e7020a1ae4300837e80f71a04165807a812b007c39f817d007a12a422c87590eaa2d1c04a80bf01aa1af407540bf88b212a434080bf0ce6114204ac17d003e1cfc08984590952001c04c833107ee04a44b280db012a249406ec0d507fd02960be80a508ae00f425487530eb2037400f873f0226139400380e701d71a0416588ff12e617241e483a710c6020c18c80eb110a0a043ea865712062d32075c5830cb5037601e875901ba039e5a3875481bb05f43a984a908ae011405f80d582221d2205fc681012e0ffc1d38972814b029400f873e814b05f4052888b017d034e3448466817f1af405dc68101670f3c16686e4814b1d540be80a50e921a0408883cf012e)))) (q (q (q (ReplayFast.packedGroup 6 0x165c10b886d0be60d0c4df88e5118a264404880a711ba11f41bf408d80061a0c2d94087859e28ec09a807d8082219203dc0030d060f240e6406980062c2c152826480cb000c28c89470b3221b4099403f80062f244d140158a4a000e01f806500060054628807a807f1d2c01f87d3051203043aa82db146e276202fc011054e113c43c80af00be038c457403f80ca00fc223873e807f1cfc03288bd002b0054043874f007e000c07b808701ce021c0648755020201a42b9807c80d31d540328015003e01a439f8117011a1d0a03ec07d00050406043874a81ef1b241ff83cf0d0201ec58340e7828a0326001807b100102fe4e0874c817b0b6c3f240878eaa039c3e98743007e0b3c1528110803305ac1fe401580060f540be874b00ca0f5404380bd003202fc06480030d121d5403283d5010e02f400c858b007e0b3c3ad875916460052064c74700ca1d541ea8087017a2a7400c40bd80060f5408287d3017a000c3aa80650e862b8c58580f70e9902fe3aa80bf00c902f63aa858306b9021e09e8065817a1d3c032810a80ef00f43ac4065810e0194064873f007e019e02387d280cb042c0328087147600fc03384350eb1019e0018065010e28ec01f80bd02fa1d540338159136a095c16e879a80cf01940438a3b007e136a032c113010e28ec01f82cf0eaa02f400186250b06019c3d683e30dce01dc2e4896d0cca19840808b4f0f36058c0ad806516561a5409d84c50ffd019e0438a3b007e019c1558a430eb5021e05e80870e9d03265a88754810f032439f80871011057630289c6819303243aa810b011628dc51582db0e8d0326085803f01920574387416382e6004415382c30f59056e0b987990fb60aac52140658f5a01940ba410b800602f4082c17d0e9502f605e875501cf162c1ae40cf82da203a05ec0030eaa02f406780e70f3a308c03d40f58122029c12540e7819e02f4001803f01ea039c3d640f585a212a4082817481cf1aac07a40cf817a039c3aa80cf0215039e05e8755019e039a0a2c967000504c6254813081cf00fc3ad82d117ca1f4a067cc23000502f63a180bd00060a443a340bd817a116401f875904aa0aa406785a9006206c461980e717f9033e05e802508020aa401f84590eb209541a181450b3e1a9458b81b503da25e4011873d0546033c4d44145804a1d54440874c817b051405e873e828b044c0a2800302e6003422c86ab0d9e120c38a8508828b1cfc01f815b028a1d1a0adc291000505165f282db1ac20b3a09ecac90005006600c874e803b28bc208841680331d0c001817d120a0064291801c813f13140ea401d8eaa18b439f4019920a00fc001817d11d610ec3ac801910821cfa00cc003013e0aac00887db0f9a00740188018813f000c3aa803f10021fcc3e583d90bee00c4263857b162e18142b987bf03a901de3d8809f0d7601da01fc755168e00fa099cad1027a2e2c11b839a82532a5c3ec403f800600fc4888754822701843ac40f185a62c9a01fc03f0eb2000c3aa8a8b01e200743a382db025103c60788002821f0b6c13687e28217000c03d874a8207024c00340db8106225c31340c985561d0a05fc1910191011e167804681770b3c12882bc80ef0dfc30083c0808b0b3c0a280448007000c035c2850fa5018e67b84090dc901763d080110f9d011618b8169006500fe0bf8754803316a400c400380061d2a00cc9490385000e00c8755148e000c03b801880070114001803f00321d54375805d0e9e02ec20c405d8f261da2001c003008a1d5401f801901f21bac05d801f10ad01163a580190eaa294c01f800301f21a041e780970eaa1bac00c86e10b9217d42f288e106320114299874c808b025c22d842712b500fe00c8a470ea9006601f875500ba00643ac85f702fe06ca00cc74b0006222c3a5805d007e1d542c180190dd6011200cc75507fe1bac364800301f21a041e78299012e112437485c90bda2f440c588e1063214b42888513069e018c15481b503c61f0400c833b01b60da405f89ab039d011602280a080c71a041ff86eb079e1ba42f685c905321d5404b810306fe0f241d388a5063214b4031845b00320cec07f806a81ef0c6c16a405d8e96007c3ad874b007e000c3aa810f04e6044c39f805d092229944a7852904fd01763ac858904aa01742948a2d04fe221c4a7848302160aa407b874c8217042c3e4405d812e241443586d30d9a120c32b827f0316058c4b1805c822709cc39f81130266176c2e6819302a20c2c0e2815a832704cc1ea808d801a27d4384808d0316149c3e9874d0a9a078a046c08d050d058e3e487e1055206c2099c3d50da61b3424784850ca61ab418e4113838a044c2e685db026628440adcbe103e504ce08983d5022f110c4fa8709069a02342958286822729941ea86d318821b3432b8281091e1b2c2748720821f000c3aa85d114d62a04366848f0922195c1db84e90501042e4b18103812e017207bc45b006216a45338c331342039e49588d6807f00fc3a140df8e721e7a04fc3ff0dc62274372403f8e9600fc11e800314221d543a5809f0dd6000c07c8681079e2e3a01fc09f007e1d3c3758755051e28da01fc3d5007d03761ff86e30dca074c3d440c98876022c30d405d80ba040a04fc09f017b007c3a5409f8e861d6c01f80030eaa0f54034c58b0322) (ReplayFast.packedGroup 6 0x2bc1e380b70332106c49b870b09ee1922032c023001a1f4c032875900e602c6061807b90461d2a039c00d08b609140c58199034225645e382b480cb00340538135047202ca02ac055076a098c03940238eb61f4c032802319da1aac3448101001a017c00886a505460d0c03d89c5012620a44b384c70b9e177c5f0810c812708a43bf822680f709443d181770c0a04fc14a856280cb33b43e9800d0202017c05382a30686094416182db054e231403d80f500ca032203dcc51008d0036006873e807f34d4408400d803e1d2c03587d3001a1cfc01f801f00860afc3a58093033e05d400086a504a20814182807b014b06340e4407b803e1e7c1bf823b00f62f32049c2a301f60554034c04302020f3c16986e8807f010c12882d10d4a040437082d10086040400cc4a1096603ac0a180e106fd003639f800d0fa6040400f80190126200403487ad014a20441518291007d0296080801f100201a43d6818d0d4a094458c80fc8127007c011874a810f1a9408082510546056c0528342804733b4355813f0eb20a8c080806904a208d405881f702b617843bf88d680331d6c00f800d0fa61d2c676801901f605541288101003203ec16180691316021c0418093112e001c0f781990fc21e6c0a18319061d0066151824504fa05f40d68018801b1cfc00f874b001a2bcc3e986a502020f5412880690046039c3d688111a6a03f64e488470fde08d410b807b04de0dfa073c9670e861d342e785df17c20a74187402380461d6a068c275078e034405a8c0501ce0202011c1010fa601a40068c2f01fa172409a817d035a25fc24187590136054c232834306fe23d41e4809307ea001c0cb802282a7026c3e986a5020209441e3815301a2088a04dc169013602320a9c5c910d61a941118277039a1d3207ecc2f001a1f4c0808251058603f4232834302a6055c1e5809304f1055e462815701931a941288007036e06e406441538d4a04041288235042e2644113837f0126109a07ec25102021f4c16188c5185e01a40068af3078e02cc0a9818b110e055c04980b5010203f43f087ed039b11143cd41578332001a068c101000e05ac04980d10119054e0808069060a09440a183190eb232d43a640b38d4a04041288235042e0bc4118815b0332183446b80a581a2079a032c9eb03a5003615185c912321f4c00682a30b92007c18886a504a2259c3d689c90fde01ec01fc153014a00fa006c447048a0924151800d0fa61a94080825100ca08e40be81ad033206844ac82ff10560dfc00384c7039a09d43f7867d144e02cc239842b02ad0c465858967100108160858249048a094c1028310807f08fc01f4313833e0dfa188c18b16920dfa187c5950699045e08b8758861b06cc0d6837e86132a444b34305860a1d62090c23516de14241da812084ef1b1c13b43059a820cca180cced03650bfe151824502fa06b40cc801983422564085810106fe001c1488c5101260062059c6a504a215a42b181bb0b7e0e6a001c0b3000503ae0758002831f063c00142fb96da000a070c0e1000507de0fb8002842f085c001411b8236000a091c1230005035e06b800285f315c4001416782ce000a058c0b1000507960f2800281cb0394001415382a6000a17aca070005066e0cd80028283050400140c38186000a0f7c1ef00050bce480800285e328cc00142bf857e000a062c0c500050bb617d800285d71f1400142e994b6000a13ec27d000506de0db80028343068400142e78f8e000a171c97b000506760ce8002802b005448442d9911a000a16bc96b00050b56461800285a317f400142cd8efa000a0fac1f5000506ae0d58002829b053400142cb91f6000a161c9bf000502b6056800285730ae400141998332000a160c39700050af641f8002827304e400142bb9076000a15ac3db00050abe5b3800284ef09dc00140138026000a154c68500050a8615080028547251c001429d802a0c8214dc64f00050a6619180028087010c00142978716000a14ac7ab00050a4620f8002851f0ad40014283802a258213dc9d30005096e12d800284e70f94001426f85ae000a133c28300050816102800284cb286c00142338466000a130c97d00050956497800284a72e3400142518a32000a127caf50005092e56e80028493166400142459346000a120cacd000508e64368002846f1ebc00142358b2e000a117cc01000508a65048002844f239400142238e6a000a10dc015120d07f60fe8002842314bc001420d8e36000a105c43d00050806473800283ff1bec00141af835e000a0fdc40b000507e61f68002801f003c00141ed92ee000a0f5c8770005079e6a4800283c7342400141dd90be000a0edc8670005075e395800283a72f0c00141d195ca000a0e7ca950005070e00a8376837b2d6c00141b58826000a0d9cae9000506c62f18002835b17ac001419f8bd2000a0cbc537000506560cb80028327067c00141918b46000a0bfc32d000505f62ff800282eb17ec001416d865e000a0b4c3350005056e29d8002828b14f400141438a86000a09ec51d000504ee28d8002826b17cc00141178b4a000a089c5ef0005044633f800282170ca400141058b4e000a080c683000503de00185970d060ca44a3845b12fa0e5a073c1430755038e4d089f881931e0c1cd856c814f000c35285190d06)) (q (ReplayFast.packedGroup 6 0xca017c001001a0d1c033804500b601d4241802f185a1d82017c06708ae06bc017803280eb115c08582bd048219dc1e58083013a005c06681b280b7019c02286ab13061aac22b810b057a090433b83cb013a005c43981b2801b019c0068457051a2f4c019405988b6042c0c882ec8097020c27340458eb6019c022845d14760c0c03a804b011e028408a8059138a047c0d28509070e016c17b812880b3205c1d7819100b22ee2050c07502f203ba047c075038a028404780e28143117404b898b0481023e050807480970004033804500ea160451d830300961d3c53b815880eb01d40478759015a0b8405340ad80ea023c18440758002023c3ac845d14760c0c0ce804b0f42035408f879b165601d2047c30305f2205c1d783dd153634a2022c75b00ce023c0e28045138a063405687750352038c22b898b178e0902056c18d0302028617c80d31531011651d80ad008a0c0c05b4045816602b440e81390002071415887cf0a960112047c0670fa6023c3a182850d560284064408f8fa628ec181808f015a1d843d080d5017102ce0c880b2816f03545a740ad8202042c22b898b04fa0fdc21b83f48143000408280f317ca06c400d4093854e2b0c528404b82ca0b3c025407b83220404085845b012e07ec13082c080970404085845b012e0b6415a804b084e0f2c16b830c80cf01ec0908066811f041417382a5195a219203dc2db0fa5019e3a787d30eb6042c16d82990e91019604180c701b5017e09d837e800b0aa408581010009003645981e2800b09cc1fe819312b1000600680010fa6028402f8005031e02da006c06700021f4c050805f000a010c088800d049201943a580f90e4a1174147811901fa057c1e98387169a1de402d8007076205fc1ba4067801a00043a787d301420014021811105a2019c03d808b015a1b842418897063e288203dc2d1001a1d3c02181110d4a094412482530496039412781990632231400382a102120efc1e8837f011601ec392838303ea083c2e3407b8e9e236c3fb4067800a0b44021811107fe1b8a000c7d30142017c00680050512000416d81ab00ba019c136864a80cf022c0e3402d983a0172000c00500021f4c050805f005a019c18280a50e85019e00282d303e900b6000802d0eb2015c02f8742805b092416982a702220b4416d824f049621940cc88d7008200b404780e880cb044435282750efe0a8412583d10379015e2c8889e800b019c3e980a1001a015c03280050eb21d2c02f882280cf015c049405f818600c413340578fa60a1402b87d3001a04dc40f808b05b604ca02bc06b00be02843e980670eb601ec184816506061a94144800d04a208d459382c500ba047c02b83431462158a02bc2a7002202bc229810d00ae266202ec67b00b901ee006807b0e9d019e3ad80a100ce2b243e98289001a0174069c10f1155017e3e9805f050901ee0b280de80bf1d6c05081650fa6017c069807b0eb204fc06fc30302b2095c43240d382ca061c1d7825b01bd017e0508ac90d121f4c1538011001a09440698141085a02bc084805f01c6039410940d3801a034c40a41198d4a09441b4811882730b6c5a7413796ee01ea099c8970fdd028600680a0824313fc3ad4115822a0f74284410d9752114c09040fd869e010c24e81150a1205c41c640f7808604440ba8bec8147247c0514029808604441f182d30dc900161ac8235000a0ebc108825b0051008e09a802281eb2aec3a740538556097c17581a704ca014a077c9c50eb1038e3d089c51039037e1ee814680eb28ec28482cf147601d401940d582b2095c16e40b3875e096409a864880ab015416e4005800a02ca064cb7b0eb10016331825106b20a5c00240b3869e09441ac80d4814f26ec3a44093801a1c943a5406380860444169829b00c501ee006874e80cb03e43a5405f84a209240994023836a049411240198b260b3a006c0230fa602cc09187d300320034049828500f5003601187d3008602cc35280c901d607440068759079e120c05380650e962bec0a880de801b1f4c011804301661a9406480eb09660034134837f115a07e2006c101001a1f4c02f802301661a9406482a1037a0efc0f5818b05b60adc1ef40c980461f4c0598101019103864e487e48193010c0de86e081671a94021800d02020f242508b4d054209d40598006816f209c3a540b381320bd2058c101079e112201bc20102020fe4421803701dd029e1028022810f24143cc4019804600643a582cd05a20a8c0c788268033008c16887d30d4a010c0808251003204e2039c3cf07fe0aea011c0230fa601cc04380650e96209c049c065069e00341288359046a17842b180930686091409b80f68127003422780b2810f01cc01187d3010e01ee3ac806500f5021e1a7810104a20d6411a8217026a0bc42f08563000a0b0c0708087000d01ce3e9828500471f4c011875b00e60c24006845900ca1a940808251046a0be405983430ad2158c04981bb0c66014439740738612019408080730162029c059c23504a2085c03286a5001a040405783c7083607b4462847f04f60dfc0d181b9033502c6032800d0202113c053c967068617240494073801a042c22d80e30545019600680c50185008e3ad800d0fa6008c03280730eb202c467682a280e7003422c86a5020208d4053813505e2) (ReplayFast.packedGroup 6 0x19ac08e400d80161d6401e8019001a00ac0008759007a000c1a28453004e00c43d6802f16ee1e82017c6ab020230c41e3802f0f3100c601e811700a5009e22981730eb200f40018303004e1eb401887a1023e2a9c28782a7015e0ed44cc4027822e097c0138060801b00640058759007a0034015c82b0f46045c12f8026801b00643ac802b0e86002c08b825f0036002c01e800d0016009a00dc01b17c900be1358be88057006400587590e8628ec08b802f0055006e000801b03620852015c25f022e00f40138777103e022444b87ef058a2f9411040278d561b3c4b38beb07121724320860503aa11ac38340198002002c3ac803d060604d412c804502e6006441587a302b2045c1738011055620540138640803300040b980c10eb2096401e8003068a0c0c22980190f5a05643c487d28033000412c813500060d1408b814d05ce0044155864104ca02a400c81df0056001c08083c70b7e1faa022c0010eb209640058003068a011407d88bb0ed61d8421f8117029a0b9c3b682eb02021e3417984cb06fd011600087590006011440380470f4501260008759007a000c40887ad008f15fc0234045800200cc0058759007a000c1a280450afe011c3d687610d56052453e896717de2f7c3d087990506112c04f8356808f083450281fc808b000c3b5879f010a07f444283b510ca1f32019c759001600143a140318202262c224402f8202112c1e3898b1956142400e84cb027a00b60ca827a804f00ac08082f2800b07f41da811701760b3c4328004801b1ddc5f787da801700340354005800a002a011c11104160e44117400d801a008c60e80628047182c00640198002000c1558759022e097c173820d026a077c092821e8017000c3ac825f001500363a7800d0fa600640008003068a30c401182db0a8e000440385b50fc1008e0008003068a30c4088802310661e1c4148113142e0fac070402380220444001880f0f3e044c50b83eb031a350a00cc001001a1f4c0018af3003220340118111005a1d6408981ab07d6009a016c3cf055e1d6200cc001003215e4011c9c1002d0066152804300061d6408b8113055e097c06b822d005e192407583b9053e31a2006c74f001a1d6c007cc77000100363e9800d001e005c0008003068a30c44198787139202f200bc0030e99003e0008003068a30c40238c51102220cc415400d801a00040078003101a2bcc07380a50f5900363ac8003001a1f4c00b80490006119400c8af304b2040404d801d03ae076c1bf8065084d00760808402802f000400c8003026a0d141e386a70046005c1e6816b003a017c1f782c301a2001a011c13504b2008a00bc0030136040c00b4023833201f4112401780021a9c1e3834501360234003816d118a034405a8c0500be11ec040400f802e003c3a740178002000c3e9801115e615e405f400f8b2600043e9800300220a943ac811704be1d34419823705b61d443a4810104da225c13f808303160bcc0078483121e29b2007c3c70202026c50f816d118a001c05a837f01fe0202006cc51102227cc3bb400b85ce1d6408b8022800b000412f8003059e04d410682e7044a05a410e804110a600d40f04003801a0114002800b005206ac0018289002201bc1638077050a0174045870500022cac3cd4003801a011400580290356000c0f28a8d154a338a001c001000a00340b9845d008a002c0018028801b1f4c142800d000a1f4c144800f002e00c416d802c806306ac00540178002003c3458165012606140df400f86920f5400782db00ae0004008868b04ba16d43cd400f80160b64085811105a2003c072895905662e52006c0050fa60a140068011001600c40d58c1d001620743d0867b058e005a018c00b01e2059440e8093024d00360188758800b014414280050e7e0144000800b035600a4022808500ee15e4304805b0882019c01986590019019e1c085d880b70214087828080a3002c002873f005202140f28968808b002c07b804305220c4c5fd40058e7e0014142800b00c601140428c1d01b1011639f8045001610c40314045801600140318285088e053c0228bef0fa101165df82e88067195c4ab40058e7e00142a08462802f095400540058016042c00280310066005c3ac804510aa04ba022c0010af2182416983cf00d2073c0ba82d511c2020c16d8bcc802f042c0218111078e078c17486a7094212cc02f837f0cfa07e400b88c4806700c40028cff0002021c2a587468063042c0058191005d001600580310fa60b6c002800110aa1a445d3876f144e1f92002c2a9079e10ac002403185c6220c0f1402f8086044c116822f0256017a005c00b0eb50036000857908821a2c59d83c30c0e2d12005c00b00d5000e08282ab0005002e0058045001a03d2001c0310ebe000c051400d85b2042c0068067027e09f41808a7d0342120c4ac82bc801b00040338045006600341a3802f00ce11740228817075e06444cd80ed08de2aa2006c06708ba011413887fd102e0ebc006403385f21d62006c16100a20032005c00b01ea0112017c81d158220a2006c9710595002e000800d068e019c22b82f90522042c022802f00b6002c24184a70066271453a8a870106062c5c2830c80671dd41bf808502762aac1438223031606ca005c06708ae042c02282bd04820f2c04e800b0382))) (q (q (ReplayFast.packedGroup 5 0x543a1800f00021d6403d811700361d342bf800480370004007807b068a040418383c7089e07b4054842705f600b400340198016005c248815117c2292418584f30d5a29941c281f2802f00540008759002e1d4432f800f0eb201643a640178002003c02c8345026a040418383c7089e07b4054842707f6001c0f38361064a07c200ac00f0202314453e848308921a4c3a8400f8e7e003600f800b80061d2a002c0110ea1000e0358001001600142c0800f002e003444f8001001a18240e2868b00060d1418181ab10222acc16d87ef0d6a05ec3778015098a2f6a006c00d0032211c0f281e8803300f40e2835f152e0252006c1ab108e00040d5868b120a1f6c16d87ef0d6a003200bc0050016000463b80010b0202943ac80010d561a2c00687d2801f00040028581038a002c001800f002e189430485af003208fc31585c9007e04440218bfb0dc2008c07b849d00bd00660d5875a802f002c39f80171556002c00b81c50052211c4e487ef058a27dc16d82b0802f000c06781c50356211c12c801714760b3c08382e510ca0ed4020807103fe00e200bc1ab0e7e07140428a27019615743f7814b05b6041a007c001000a1604001800f080222ec008c62f0001003e0008c77000200142c080a500021f4c0058003068a005c00788290d4e0064008824704ae251441c820905de2d3a00cc775010a273a008c003060628ec167815900322072007c0010d561a2c006c13505ca219437883b502b90016000800b0006003400d800f0c12001400e800f0006004421984291022008440282c70261004600086090006004456b88a70043000459587e0802300ac00040058016003400d800f027e0012007c0010d161d6401e800f0f5a00443ed8a030515003e3ac8743022e097c000868b12ce172450c8640800b06ac002800f004d00763cf8433114d00160d58759000a1eb400080030eb200143cf8433101a05cc200868b0d5610d43d0845900aa1e6c48783c5043500160008259026a045c0fe800500220aac173802105d60ed40ef804f043d006e006800b003600740008003080222ec39f802f0052079451386d10fc100be000800300571b44408401d803604fc00e401b8eb21d0c005811700361f4a00ec0010006003420088bb003a06ac304802b114e2042015c00f003b00040058003001a100445d87590066012400e879f14fa259c16f8489092e070a00ec259026a002c0018117041a07f4173801b0c820ed400e812d00f10076000810102d20bcc01a87bd0741003600e800c804f058c544401d83b2000200cc001068a040422583c71316046c655801d03b60dfc265878d06ae) (ReplayFast.packedGroup 4 0x250419282fd01d60fea00bc00f0002001424182330e9a0d1445986cf009a194c3ee89da802b000400782330e9a0014080822b08b222d410084c907ee0fe41de800713b60c640f383bf032a10cc1a5840503120e7c2628506801b1d0c00780050eb204041158459022e00340c58195032625641fc83fb0906079c5168a870fb60b24126861100d90046007800508b2040445a84c9006d00363ac8117001e0014080822b08b20bcc13d81e7170900160008005001a1604005824303950016000800d0016001411e858103950016007800100161d6400685810d16001402c81dd0032054403f8017055e0864302854e801b0034445800a801b003c00283d5012e005400b80b1079e006c482800d000215e4008877b0f3e10bc4e04011801e00042bc874d13b6110c008401b801e116c1204019800a01cc3ad40158eb2005400bc0050eb500561e782ae800b003c00b8005002a0714411800a802b005400280010af20044000800f00320d143c387d28033003c17480c50f4500160078005002f012c04b4005800a108c3ac807f056a06440b34005800a005c00180010b02282c3a5401780021a2c0028581002e322c5244005800a00562178443002a1e7c17487a2802b0004007844304661d32002c00b003200145248a110cae09fc1038a64800b)) (q (ReplayFast.packedGroup 3 0x40038083000a003401e80110eb10036000800d000e020c008c579015500363a1800f0eb2001c048808307aa00341018013067100360078117000e024404c82fb0106040414086570d9a0a1c2e4818b0289001e0078005020208ac091800d038a002c41180070eb60004241800d0b021a2c64586ce800f003c00080050eb20be40068581038a0404115800b08b222d41008aff07ee0ef449c800703ce0044505800f0362001422c8101036e0ae40f88c430c6e143a008c003055a0042006c00f000a040411581230e86003c000800d0af21a2c00281010456116411989050e9a0054253801706fe1f6c012843302f6) (q (ReplayFast.packedGroup 2 0x1a2c41a8183001d000e00187d300160a4c0008007001e1a2c41a80248007001c3ac800d0eb21f4c001800b000a0024007813502de0b2a004c75b001e001c00080090d16145c2a64005800a1c92006c111008600f421d82af0906293c06e4003800a000c01d40078e9e00160038083000a00042c080aa800b) (ReplayFast.packedGroup 0 0x16000c41180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479010 : (runProg 6 (evenMask 217) (s2479010,get4 s2479010 0) p2479010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h58 h60 h64 h90 h95 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479010 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2170,Z2799⟩,⟨Z436,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2325,(R u121 Z2978 121)⟩,⟨Z635,(R u95 Z1605 95),Z2476,(R u95 Z3257 95)⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),(R u60 Z2656 60),Z3964⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1126,Z2222,(R Z2857 u103 103)⟩,⟨(R Z490 u90 90),(R u95 Z1386 95),Z2361,(R u121 Z3038 121)⟩,⟨Z690,(R (R Z1737 u2 2) u33 33),(R u121 Z2529 121),Z3665⟩,⟨Z909,Z2028,Z2683,Z3990⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,Z1197,(R u60 Z2239 60),(R Z2907 u128 128)⟩,⟨Z546,Z1498,Z2380,(R u121 Z3143 121)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1799,Z2591,(R u3 Z3897 3)⟩,⟨(R Z968 u67 67),(R u57 Z2067 57),(R u101 Z2742 101),Z4012⟩⟩,⟨⟨(R u71 Z363 71),Z1227,(R Z2272 u124 124),(R u121 Z2930 121)⟩,⟨Z589,(R u95 Z1583 95),(R Z2433 u103 103),(R Z3205 u128 128)⟩,⟨Z794,Z1853,Z2640,Z3940⟩,⟨Z1019,(R (R Z2143 u58 58) u170 170),Z2776,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4107,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1097 u30 30) u150 150),(R (R (R Z2195 u11 11) u35 35) u171 171),Z2811⟩,⟨(R u26 Z456 26),Z1341,Z2339,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z647 u69 69),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2484 u128 128),Z3415⟩,⟨Z859,(R u37 Z1913 37),(R u60 Z2661 60),Z3972⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,(R u71 Z1161 71),(R u60 Z2226 60),(R (R Z2880 u64 64) u184 184)⟩,⟨Z523,Z1428,Z2367,Z3105⟩,⟨Z698,Z1752,Z2554,Z3689⟩,⟨(R Z916 u90 90),Z2051,Z2692,Z3994⟩⟩,⟨⟨⟨Z291,Z4164,Z291,Z291⟩,Z1212,(R u60 Z2243 60),(R Z2911 u128 128)⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1534,(R (R Z2404 u15 15) u39 39),Z3158⟩,⟨(R u95 (R u71 Z751 71) 95),Z1818,(R (R Z2615 u35 35) u179 179),(R u3 Z3907 3)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u121 Z2096 121),Z2753,Z4034⟩⟩,⟨⟨(R u71 Z367 71),Z1235,Z2276,(R u121 Z2934 121)⟩,⟨Z593,(R u95 Z1588 95),Z2444,Z3209⟩,⟨Z798,Z1861,Z2644,Z3945⟩,⟨Z1023,Z2150,Z2784,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4112,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1113,Z2207,Z2836⟩,⟨Z470,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u31 31) u155 155),Z2345,(R u57 Z3010 57)⟩,⟨Z653,(R u95 Z1635 95),Z2488,Z3475⟩,⟨(R u26 Z879 26),(R u101 Z1936 101),(R u60 Z2665 60),Z3976⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,(R u95 (R u71 Z1169 71) 95),Z2230,Z2886⟩,⟨Z531,(R (R Z1444 u90 90) u124 124),Z2371,(R u57 Z3112 57)⟩,⟨Z702,Z1756,(R (R Z2565 u58 58) u178 178),Z3756⟩,⟨Z948,Z2055,(R Z2699 u124 124),Z4000⟩⟩,⟨⟨(R Z296 u69 69),Z1219,Z2254,(R u57 Z2922 57)⟩,⟨Z575,Z1541,Z2414,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z774,(R (R Z1844 u4 4) u164 164),Z2626,(R u3 Z3923 3)⟩,⟨Z999,(R u121 Z2109 121),Z2764,Z4042⟩⟩,⟨⟨Z386,(R u121 Z1274 121),(R u101 Z2307 101),(R u121 Z2939 121)⟩,⟨Z597,(R u95 Z1592 95),(R (R Z2460 u64 64) u176 176),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z802,Z1868,Z2648,Z3953⟩,⟨Z1056,Z2158,Z2791,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1122,Z2218,Z2843⟩,⟨Z481,(R u95 Z1378 95),Z2351,(R u57 Z3014 57)⟩,⟨Z683,Z1712,(R u121 Z2516 121),Z3613⟩,⟨Z897,(R u101 Z1940 101),Z2676,Z3982⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4153,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u95 (R u71 Z1175 71) 95),Z2234,Z2897⟩,⟨(R Z540 u67 67),(R u95 Z1475 95),Z2375,(R u121 Z3136 121)⟩,⟨(R u71 Z736 71),(R Z1760 u97 97),Z2580,Z3854⟩,⟨Z958,(R Z2059 u103 103),(R u101 Z2729 101),Z4008⟩⟩,⟨⟨(R u71 Z330 71),Z1223,Z2262,(R u57 Z2926 57)⟩,⟨Z584,(R Z1551 u90 90),Z2421,Z3201⟩,⟨Z787,Z1848,Z2636,(R u3 Z3931 3)⟩,⟨Z1009,Z2135,Z2769,Z4046⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z1280 121),(R u101 Z2316 101),(R u121 Z2943 121)⟩,⟨Z628,(R u95 Z1598 95),Z2466,(R u95 Z3252 95)⟩,⟨Z808,(R u101 Z1891 101),(R u60 Z2652 60),Z3959⟩,⟨(R Z1070 u69 69),Z2166,Z2795,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,(R (R Z2191 u35 35) u171 171),Z2802⟩,⟨Z440,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2329,(R u121 Z2980 121)⟩,⟨Z641,Z1606,Z2479,(R Z3258 u128 128)⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R u60 Z2658 60),Z3965⟩⟩,⟨⟨⟨Z180,Z4140,Z180,Z180⟩,Z1127,Z2223,(R Z2858 u103 103)⟩,⟨(R Z491 u90 90),Z1391,Z2362,(R u121 Z3039 121)⟩,⟨Z695,Z1749,(R u121 Z2532 121),Z3666⟩,⟨(R Z911 u90 90),(R (R Z2034 u8 8) u39 39),Z2685,Z3991⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1200,(R u60 Z2240 60),Z2908⟩,⟨(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140),Z1528,Z2381,(R u121 Z3144 121)⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2592,(R u3 Z3899 3)⟩,⟨(R Z969 u67 67),(R u57 Z2070 57),(R u101 Z2745 101),Z4013⟩⟩,⟨⟨(R u71 Z364 71),Z1228,(R Z2273 u124 124),(R u121 Z2931 121)⟩,⟨Z590,(R u95 Z1584 95),(R Z2434 u103 103),(R Z3206 u128 128)⟩,⟨Z795,Z1854,Z2641,Z3941⟩,⟨Z1020,Z2144,Z2780,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1102 u30 30) u150 150),Z2198,(R (R Z2829 u23 23) u39 39)⟩,⟨(R u26 Z459 26),(R (R (R (R Z1363 u19 19) u28 28) u31 31) u155 155),Z2341,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z649 u69 69),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2485 u128 128),Z3420⟩,⟨Z864,(R u101 Z1932 101),(R u60 Z2662 60),Z3973⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,(R u95 (R u71 Z1163 71) 95),Z2227,(R (R Z2881 u64 64) u184 184)⟩,⟨Z525,Z1437,Z2368,(R u57 Z3106 57)⟩,⟨Z699,Z1753,Z2560,Z3746⟩,⟨Z944,Z2052,(R Z2694 u124 124),Z3995⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,Z1213,Z2250,(R u57 Z2919 57)⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z1535,Z2409,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,(R (R Z1839 u35 35) u164 164),(R (R Z2616 u19 19) u179 179),(R u3 Z3909 3)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u121 Z2100 121),Z2755,Z4035⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u26 Z1239 26) 57),(R u37 Z2278 37),(R u121 Z2935 121)⟩,⟨Z594,(R u95 Z1589 95),Z2450,(R Z3210 u128 128)⟩,⟨Z799,Z1865,Z2645,Z3948⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2154,Z2786,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4113,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1115,Z2213,Z2837⟩,⟨Z473,(R u95 Z1368 95),Z2346,(R u57 Z3011 57)⟩,⟨(R (R Z678 u30 30) u142 142),(R u95 Z1637 95),(R u57 Z2490 57),Z3521⟩,⟨(R u26 Z882 26),(R u101 Z1937 101),Z2666,Z3978⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4149,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u71 Z1171 71),(R u60 Z2231 60),Z2888⟩,⟨Z532,Z1447,Z2372,(R u57 Z3116 57)⟩,⟨Z703,Z1757,(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨Z950,Z2056,(R u37 Z2703 37),Z4001⟩⟩,⟨⟨(R Z298 u69 69),Z1220,Z2256,(R u57 Z2923 57)⟩,⟨Z579,Z1542,Z2415,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z777,Z1845,Z2630,(R u3 Z3925 3)⟩,⟨Z1000,(R Z2112 u97 97),Z2766,Z4043⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1276 121),(R u101 Z2310 101),(R u121 Z2940 121)⟩,⟨Z598,(R u95 Z1594 95),(R (R Z2461 u64 64) u176 176),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z803,Z1869,(R u60 Z2649 60),Z3954⟩,⟨Z1058,Z2161,Z2792,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,Z2219,Z2845⟩,⟨Z484,(R u95 Z1379 95),Z2356,(R u57 Z3015 57)⟩,⟨Z684,Z1726,(R u121 Z2519 121),Z3632⟩,⟨Z902,(R u101 Z1941 101),Z2677,Z3983⟩⟩,⟨⟨⟨Z247,Z4154,Z247,Z247⟩,Z1182,(R u60 Z2235 60),Z2898⟩,⟨(R Z541 u67 67),(R u95 Z1476 95),Z2376,(R u121 Z3137 121)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1761 u97 97),Z2588,Z3866⟩,⟨Z961,(R Z2060 u103 103),(R u101 Z2732 101),Z4009⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1224,Z2264,(R u57 Z2927 57)⟩,⟨Z586,(R u95 Z1580 95),Z2427,Z3202⟩,⟨Z788,Z1849,Z2637,(R u3 Z3935 3)⟩,⟨Z1010,(R (R Z2138 u58 58) u170 170),Z2770,Z4048⟩⟩,⟨⟨(R u65 Z424 65),(R Z1282 u90 90),(R u101 Z2317 101),(R u121 Z2944 121)⟩,⟨Z629,(R u95 Z1600 95),Z2468,(R u95 Z3253 95)⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2653,Z3960⟩,⟨(R Z1072 u69 69),Z2167,Z2796,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1088,(R (R Z2193 u11 11) u171 171),Z2806⟩,⟨(R u26 Z452 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2332,(R (R Z2998 u90 90) u124 124)⟩,⟨Z644,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2482 u128 128),Z3318⟩,⟨(R u65 Z851 65),(R u37 Z1908 37),Z2659,Z3968⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,Z1128,Z2224,Z2859⟩,⟨(R Z492 u90 90),Z1425,Z2365,(R u121 Z3040 121)⟩,⟨Z696,Z1750,Z2541,Z3668⟩,⟨(R Z912 u90 90),Z2049,Z2686,Z3992⟩⟩,⟨⟨⟨Z289,Z4161,Z289,Z289⟩,(R (R Z1205 u8 8) u23 23),Z2241,(R Z2909 u128 128)⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),Z1529,Z2382,(R u121 Z3149 121)⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2593,(R u3 Z3901 3)⟩,⟨Z970,(R u57 Z2076 57),(R u101 Z2746 101),Z4015⟩⟩,⟨⟨(R u71 Z365 71),Z1229,(R Z2274 u124 124),(R u121 Z2932 121)⟩,⟨Z591,(R u95 Z1585 95),Z2435,(R Z3207 u128 128)⟩,⟨Z796,Z1856,Z2642,Z3943⟩,⟨Z1021,Z2145,Z2781,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1104,Z2201,Z2833⟩,⟨(R (R Z462 u2 2) u9 9),(R (R (R (R Z1364 u11 11) u28 28) u31 31) u155 155),Z2342,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z651 u69 69),(R u95 Z1633 95),(R Z2486 u128 128),Z3470⟩,⟨(R u26 Z875 26),(R u101 Z1933 101),Z2663,Z3974⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,(R u71 Z1165 71),Z2228,(R (R Z2884 u64 64) u184 184)⟩,⟨Z526,(R (R Z1442 u90 90) u124 124),Z2369,(R u57 Z3110 57)⟩,⟨Z700,Z1754,(R (R Z2562 u58 58) u178 178),Z3752⟩,⟨Z945,Z2053,(R Z2697 u124 124),Z3997⟩⟩,⟨⟨(R Z294 u69 69),Z1215,Z2251,(R u57 Z2920 57)⟩,⟨Z573,Z1536,Z2411,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z770,(R (R (R Z1842 u4 4) u35 35) u164 164),(R (R (R Z2618 u19 19) u35 35) u179 179),(R u3 Z3915 3)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u121 Z2102 121),Z2758,Z4038⟩⟩,⟨⟨(R u71 Z369 71),(R u57 (R u26 Z1242 26) 57),(R u37 Z2281 37),(R u121 Z2936 121)⟩,⟨Z595,(R u95 Z1590 95),(R (R Z2456 u64 64) u176 176),Z3211⟩,⟨Z800,Z1866,Z2646,Z3951⟩,⟨Z1050,Z2155,Z2788,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1119,Z2214,Z2839⟩,⟨Z477,(R u95 Z1372 95),Z2348,(R u57 Z3012 57)⟩,⟨Z681,(R u95 Z1638 95),(R u57 Z2493 57),Z3548⟩,⟨Z891,(R u101 Z1938 101),(R u60 Z2667 60),Z3979⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4151,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u95 (R u71 Z1172 71) 95),Z2232,Z2889⟩,⟨Z535,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2373,(R u57 Z3118 57)⟩,⟨Z704,Z1758,Z2577,Z3820⟩,⟨Z952,Z2057,(R u37 Z2706 37),Z4002⟩⟩,⟨⟨(R u71 Z320 71),Z1221,Z2258,(R u57 Z2924 57)⟩,⟨Z581,Z1546,Z2418,Z3192⟩,⟨(R (R Z780 u8 8) u15 15),Z1846,Z2632,(R u3 Z3927 3)⟩,⟨Z1001,Z2117,Z2767,Z4044⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z1277 121),(R u101 Z2311 101),(R u121 Z2941 121)⟩,⟨Z599,(R u95 Z1595 95),Z2462,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z804,Z1870,Z2650,Z3956⟩,⟨Z1062,Z2164,Z2793,Z4070⟩⟩⟩,⟨⟨⟨⟨Z87,Z4136,Z87,Z87⟩,Z1124,Z2220,Z2850⟩,⟨(R Z487 u90 90),(R u95 Z1384 95),Z2358,(R u121 Z3036 121)⟩,⟨Z685,(R (R Z1734 u2 2) u33 33),(R u121 Z2523 121),Z3661⟩,⟨Z903,Z1957,Z2679,Z3984⟩⟩,⟨⟨⟨Z284,Z4156,Z284,Z284⟩,Z1193,Z2236,Z2901⟩,⟨(R Z544 u67 67),(R u95 Z1487 95),Z2377,(R u121 Z3138 121)⟩,⟨(R u71 Z740 71),(R Z1762 u97 97),Z2589,Z3868⟩,⟨(R Z964 u67 67),(R Z2061 u103 103),(R u101 Z2736 101),Z4010⟩⟩,⟨⟨(R u71 Z361 71),Z1225,Z2267,(R u57 Z2928 57)⟩,⟨Z587,(R u95 Z1581 95),(R Z2430 u103 103),Z3203⟩,⟨Z790,Z1850,Z2638,(R u3 Z3937 3)⟩,⟨Z1017,(R (R Z2140 u58 58) u170 170),Z2771,Z4049⟩⟩,⟨⟨(R u65 Z427 65),(R u26 Z1296 26),(R u101 Z2320 101),(R u121 Z2945 121)⟩,⟨Z631,(R u95 Z1603 95),Z2472,(R u95 Z3255 95)⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2654,Z3961⟩,⟨(R Z1073 u69 69),Z2168,Z2797,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4106,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1089,(R (R (R Z2194 u11 11) u35 35) u171 171),Z2807⟩,⟨Z453,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2335,Z2999⟩,⟨(R Z646 u69 69),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2483,Z3324⟩,⟨(R u65 Z853 65),(R u37 Z1910 37),Z2660,Z3971⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,(R u71 Z1158 71),Z2225,Z2863⟩,⟨Z522,Z1426,Z2366,(R u121 Z3041 121)⟩,⟨Z697,Z1751,Z2548,Z3670⟩,⟨(R Z915 u90 90),Z2050,Z2689,Z3993⟩⟩,⟨⟨⟨Z290,Z4163,Z290,Z290⟩,Z1210,(R u60 Z2242 60),(R Z2910 u128 128)⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1530,Z2388,(R u121 Z3150 121)⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2594,(R u3 Z3905 3)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u121 Z2093 121),Z2748,Z4016⟩⟩,⟨⟨(R u71 Z366 71),Z1233,(R Z2275 u124 124),(R u121 Z2933 121)⟩,⟨Z592,(R u95 Z1586 95),Z2439,(R Z3208 u128 128)⟩,⟨Z797,Z1859,Z2643,Z3944⟩,⟨Z1022,Z2148,Z2783,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1107,Z2203,Z2834⟩,⟨Z467,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2343,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z652,(R u95 Z1634 95),(R Z2487 u128 128),Z3472⟩,⟨Z877,(R u101 Z1934 101),(R u60 Z2664 60),Z3975⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,(R u71 Z1167 71),(R u60 Z2229 60),(R (R Z2885 u64 64) u184 184)⟩,⟨Z529,(R (R Z1443 u90 90) u124 124),Z2370,(R u57 Z3111 57)⟩,⟨Z701,Z1755,(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨Z947,Z2054,(R Z2698 u124 124),Z3998⟩⟩,⟨⟨(R Z295 u69 69),Z1217,Z2253,(R u57 Z2921 57)⟩,⟨Z574,Z1540,Z2412,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z771,(R (R (R Z1843 u4 4) u35 35) u164 164),(R (R (R Z2619 u19 19) u35 35) u179 179),(R u3 Z3921 3)⟩,⟨Z997,(R u121 Z2106 121),Z2762,Z4041⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z1248 57),(R u101 Z2304 101),(R u121 Z2937 121)⟩,⟨Z596,(R u95 Z1591 95),(R (R Z2458 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩,⟨Z801,Z1867,Z2647,Z3952⟩,⟨Z1054,Z2156,Z2790,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,Z2217,Z2841⟩,⟨Z479,(R u95 Z1373 95),Z2349,(R u57 Z3013 57)⟩,⟨Z682,(R Z1658 u128 128),(R u57 Z2499 57),Z3551⟩,⟨Z894,(R u101 Z1939 101),Z2674,Z3980⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4152,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u71 Z1174 71),(R u60 Z2233 60),Z2891⟩,⟨Z538,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2374,(R u121 Z3132 121)⟩,⟨(R u71 Z733 71),(R Z1759 u97 97),Z2579,Z3823⟩,⟨Z954,(R Z2058 u103 103),(R u37 Z2710 37),Z4005⟩⟩,⟨⟨(R u71 Z321 71),Z1222,Z2260,(R u57 Z2925 57)⟩,⟨Z583,(R Z1547 u90 90),Z2420,Z3193⟩,⟨Z785,Z1847,Z2633,(R u3 Z3929 3)⟩,⟨Z1004,Z2126,Z2768,Z4045⟩⟩,⟨⟨(R u65 Z421 65),(R u121 Z1279 121),(R u101 Z2313 101),(R u121 Z2942 121)⟩,⟨Z626,(R u95 Z1597 95),Z2463,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z805,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2651,Z3958⟩,⟨Z1067,Z2165,Z2794,Z4071⟩⟩⟩,⟨⟨⟨⟨Z178,Z4138,Z178,Z178⟩,Z1125,Z2221,(R Z2856 u103 103)⟩,⟨(R Z489 u90 90),(R u95 Z1385 95),Z2359,(R u121 Z3037 121)⟩,⟨Z687,(R (R Z1735 u2 2) u33 33),(R u121 Z2525 121),Z3663⟩,⟨Z906,Z2011,Z2680,Z3987⟩⟩,⟨⟨⟨Z285,Z4157,Z285,Z285⟩,Z1195,(R u60 Z2237 60),(R Z2906 u128 128)⟩,⟨(R Z545 u67 67),(R u95 Z1489 95),Z2378,(R u121 Z3142 121)⟩,⟨(R u71 Z742 71),(R Z1763 u97 97),Z2590,(R u3 Z3895 3)⟩,⟨(R Z966 u67 67),Z2064,(R u101 Z2740 101),Z4011⟩⟩,⟨⟨(R u71 Z362 71),Z1226,(R Z2270 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z588,(R u95 Z1582 95),(R Z2432 u103 103),Z3204⟩,⟨Z791,Z1851,Z2639,Z3939⟩,⟨Z1018,(R (R Z2141 u58 58) u170 170),Z2773,Z4050⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),(R u121 Z2977 121)⟩,⟨Z632,(R u95 Z1604 95),Z2474,(R u95 Z3256 95)⟩,⟨(R u65 Z845 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2655 60),Z3963⟩,⟨(R Z1075 u69 69),Z2169,Z2798,Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479010 ok2479010)
