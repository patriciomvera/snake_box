import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913399932) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11215841098488869093392) (lf 105180088500219139439820828) (lf 3457321)) (node (lf 14026940557) (lf 106115557073053) (lf 59930430971973) (lf 3375461)) (node (lf 10805829787) (lf 927851487757353094) (lf 68726792429645) (lf 16912539772)) (node (lf 783718705347707014) (lf 745555) (lf 136905708339416) (lf 123158187999296))) (node (node (lf 10000375941) (lf 417811) (lf 139103053652125) (lf 3522871)) (node (lf 10537312403) (lf 516155) (lf 13208364209916567371814) (lf 3482023)) (node (lf 6509830161) (lf 8560262138234951729288) (lf 139104127590573) (lf 138548935098396)) (node (lf 58827831877675) (lf 121510330671253) (lf 208915598884972) (lf 1966147))) (node (node (lf 2751602697) (lf 20804255794) (lf 123710025195679) (lf 3457353)) (node (lf 50031738724379) (lf 12953559201) (lf 57731139051561) (lf 3539325)) (node (lf 11476983971) (lf 14027432133) (lf 1076488969238724782) (lf 102266124582956)) (node (lf 95119232770189) (lf 729161) (lf 3227907) (lf 14228774996))) (node (node (lf 918828891648401540) (lf 9224227824150619963546) (lf 1013431976714698912) (lf 3490133)) (node (lf 88521223397517) (lf 55531042021381) (lf 132506789159081) (lf 12886007872)) (node (lf 11611218085) (lf 1958095) (lf 679987) (lf 109963645616186)) (node (lf 16040468655) (lf 14832853203) (lf 3326223) (lf 16107864148)))) (node (node (node (lf 1204359) (lf 132504104607919) (lf 139103053766869) (lf 3244331)) (node (lf 11879587985) (lf 16980091053) (lf 13134550210374361710628) (lf 3506533)) (node (lf 12819095707) (lf 44535120453641) (lf 139104396091627) (lf 105563585773596)) (node (lf 57727112241189) (lf 14698569875) (lf 8389615707) (lf 16644571200))) (node (node (lf 13221666949) (lf 1466531) (lf 9298167940976811278492) (lf 3473723)) (node (lf 14295474325) (lf 106115691405471) (lf 135805726941351) (lf 3506547)) (node (lf 106113677910173) (lf 1695949) (lf 8855504637150434525356) (lf 11274838056)) (node (lf 102816082665643) (lf 990909030104334484) (lf 139105000063196) (lf 16912449603))) (node (node (lf 110510650499205) (lf 1581225) (lf 12986944728738600517712) (lf 3195211)) (node (lf 102814874558611) (lf 581699) (lf 128108608659657) (lf 3441023)) (node (lf 1351717) (lf 15906480325) (lf 132507057660081) (lf 109962706092076)) (node (lf 6936768500368374268044) (lf 6510288969) (lf 3350935) (lf 15302516836))) (node (node (lf 1433745) (lf 106115557187757) (lf 6913040483) (lf 3424599)) (node (lf 121506840682645) (lf 112713432342661) (lf 7449960547) (lf 1695879)) (node (lf 15369347237) (lf 12396576851988690042896) (lf 2023635) (lf 123157785346106)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 3473689) (lf 126458870415456)))) (node (node (node (lf 1597603) (lf 132504104607917) (lf 139103322218709) (lf 3457325)) (node (lf 10403094675) (lf 4362592315) (lf 1062977070778040516) (lf 3424615)) (node (lf 2214846493) (lf 99135754527527676485877768) (lf 139104127639725) (lf 10469629980)) (node (lf 57727649128457) (lf 12544182333624451366932) (lf 16980599019) (lf 14227767363))) (node (node (lf 581639) (lf 1548467) (lf 6510338139) (lf 3440961)) (node (lf 153933775536136) (lf 1441187619047604256) (lf 8781695141208057757862) (lf 3187075)) (node (lf 123708011454609) (lf 1794255) (lf 1957999) (lf 13892911144)) (node (lf 129205167022243) (lf 188022394601542) (lf 139104060407996) (lf 116561655005256))) (node (node (lf 24740957921293) (lf 1531963) (lf 123710025179345) (lf 3342667)) (node (lf 120407194820755) (lf 1630403) (lf 132506789404841) (lf 10470088732)) (node (lf 55528357437477) (lf 15906480269) (lf 1085498367919390896) (lf 123156845821996)) (node (lf 8707709976289488437388) (lf 136904298930377) (lf 3522821) (lf 1966287))) (node (node (lf 1695919) (lf 12685107357) (lf 15772459235) (lf 3277149)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 16846266603) (lf 15301927012)) (node (lf 1368103) (lf 132506252353737) (lf 2056371) (lf 16644522042)) (node (lf 1450033) (lf 68725718605909) (lf 3326235) (lf 126459138850916)))) (node (node (node (lf 78582687194285503361908741) (lf 8855301943827497287824) (lf 139103322218653) (lf 3408183)) (node (lf 5704425491) (lf 532543) (lf 1062977070777794724) (lf 3228009)) (node (lf 4362346525) (lf 119311039013063) (lf 139104396091597) (lf 125354795368476)) (node (lf 10920940892388331913224) (lf 121510330785989) (lf 16846119099) (lf 15301640259))) (node (node (lf 1630343) (lf 1351829) (lf 6510338079) (lf 3178821)) (node (lf 1261056276323008520) (lf 175926222913568) (lf 1908841) (lf 3416479)) (node (lf 6644097059) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 126455112319016)) (node (lf 1417261) (lf 5973385289) (lf 210014103650366) (lf 16107765832))) (node (node (lf 112710479126669) (lf 105015911211163) (lf 123709622460577) (lf 3375445)) (node (lf 1286173) (lf 55530505183301) (lf 132506789388457) (lf 11543830572)) (node (lf 11342749859) (lf 909391) (lf 1007699) (lf 16644407340)) (node (lf 7449468967) (lf 1794139) (lf 3162383) (lf 16913129596))) (node (node (lf 5435957257) (lf 139100906021021) (lf 15772442787) (lf 3440993)) (node (lf 2214846491) (lf 8412670172895966150788) (lf 9224444023324234498218) (lf 1966215)) (node (lf 6912532515) (lf 1728595) (lf 1126035161941164210) (lf 109964048269376)) (node (lf 35737416605737) (lf 68725987057693) (lf 3227943) (lf 16108011622))))) (node (node (node (node (node (lf 1204357) (lf 16913465468) (lf 1204357) (lf 1204357)) (lf 97318524526761) (lf 123709890978005) (lf 3506473)) (node (lf 10805715081) (lf 139101174472877) (lf 59930162274341) (lf 3391845)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 68726792429613) (lf 92369446043676)) (node (lf 1035923583082487942) (lf 679955) (lf 2056315) (lf 125357211287616))) (node (node (lf 11074117765) (lf 3959840803) (lf 9298167940976811344076) (lf 3359035)) (node (lf 117108525670547) (lf 516143) (lf 13208337187768711561254) (lf 3359091)) (node (lf 6510092321) (lf 8560262142083443769480) (lf 130307497500845) (lf 94569274638376)) (node (lf 10994736874783114616866) (lf 990910679573217476) (lf 208915598884956) (lf 1966275))) (node (node (lf 4899086345) (lf 20804157478) (lf 122610177917086) (lf 3490121)) (node (lf 10404368998033204142098) (lf 12953460897) (lf 1621353597059760200) (lf 3359103)) (node (lf 12013854883) (lf 14832771277) (lf 132507192107217) (lf 105564659515436)) (node (lf 130303739125925) (lf 53332287332425) (lf 3252619) (lf 15033172047))) (node (node (lf 918828892453707908) (lf 9224218816401005428890) (lf 1013431976446263456) (lf 3539285)) (node (lf 121506840682651) (lf 97926090784102505085681668) (lf 9150634525732254580904) (lf 1597575)) (node (lf 11342749829) (lf 1712209) (lf 1666398938913718322) (lf 12482895930)) (node (lf 11745452199) (lf 16846135515) (lf 3375385) (lf 16644735060)))) (node (node (node (lf 1335431) (lf 97318390276241) (lf 121510733455517) (lf 3309867)) (node (lf 7674638256168252833928) (lf 16980091037) (lf 13134568224772871192612) (lf 3539301)) (node (lf 14966579355) (lf 44535120437257) (lf 132507057873069) (lf 10469531676)) (node (lf 26940786663433) (lf 1744981) (lf 8389615675) (lf 138551351017536))) (node (node (lf 13221798021) (lf 1466515) (lf 9298154428528259072156) (lf 3350935)) (node (lf 14295408773) (lf 105565935485086) (lf 135805189808295) (lf 3539315)) (node (lf 123708011454623) (lf 1679555) (lf 9298240007368015970476) (lf 13087604776)) (node (lf 102815948431523) (lf 990910679573102740) (lf 139105000063164) (lf 16913031292))) (node (node (lf 756683911430455428) (lf 2040001) (lf 106389051217826615441096736) (lf 3244363)) (node (lf 120407060603027) (lf 680003) (lf 128108608659625) (lf 3506559)) (node (lf 24741763391523) (lf 13758931085) (lf 1085498367919587536) (lf 11543371820)) (node (lf 8707709976289488486564) (lf 123709622493385) (lf 3449251) (lf 15435874383))) (node (node (lf 1695889) (lf 106115557187741) (lf 7181475939) (lf 3473751)) (node (lf 121506840682637) (lf 125908377215173) (lf 7449960491) (lf 14228185172)) (node (lf 125905692565637) (lf 132505178579145) (lf 2023603) (lf 125356808634426)) (node (lf 16040452263) (lf 1810525) (lf 3490073) (lf 16107962464)))) (node (node (node (lf 873787397950718084) (lf 132503030833297) (lf 123709890928797) (lf 3522861)) (node (lf 7748434236364146507923) (lf 35738356244511) (lf 1062977070778040484) (lf 3457383)) (node (lf 4362346527) (lf 99135754527527676485861384) (lf 139104396091621) (lf 13892812828)) (node (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 16980599003) (lf 14228676692))) (node (node (lf 1122439) (lf 1466533) (lf 6510338139) (lf 3506497)) (node (lf 153937533730836) (lf 175926223028272) (lf 9076843046387410583718) (lf 3219847)) (node (lf 864779649745649808) (lf 1925327) (lf 7449960551) (lf 116559507521576)) (node (lf 837765199746654370) (lf 188022797303878) (lf 210014909087838) (lf 123158724870216))) (node (node (lf 24740957888517) (lf 11585104751532957909034) (lf 123709890961617) (lf 3178833)) (node (lf 120409073901723) (lf 1728707) (lf 136904835915977) (lf 11274616839)) (node (lf 55528088969221) (lf 663631) (lf 1085498367650955440) (lf 125355869110316)) (node (lf 3288719399) (lf 123159866671304) (lf 3547567) (lf 2031695))) (node (node (lf 927837191354318982) (lf 16980091067) (lf 15369789603) (lf 3318163)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 15906726059) (lf 15435874311)) (node (lf 2751782947) (lf 132505178546321) (lf 1859795) (lf 138550948364346)) (node (lf 26941189365801) (lf 68725718605853) (lf 3391773) (lf 16107995236)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 139103053717709) (lf 3424567)) (node (lf 1946329093) (lf 4362592303) (lf 1892455) (lf 3211631)) (node (lf 6509830173) (lf 128107668906121) (lf 139104396091565) (lf 126454307012636)) (node (lf 1400875) (lf 117112149942421) (lf 1135045110511911098) (lf 15302418532))) (node (node (lf 1122313) (lf 12684927125) (lf 778331) (lf 3227975)) (node (lf 1269787) (lf 12953575601) (lf 57731273498697) (lf 3441021)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 132507192090855) (lf 16107503656)) (node (lf 59926672416811) (lf 729173) (lf 1720442135247568958) (lf 16644636744))) (node (node (lf 95118293049477) (lf 7010609527555859234970) (lf 1013431976714764496) (lf 3391829)) (node (lf 18143888236565) (lf 55531042054213) (lf 136904835899593) (lf 12482723847)) (node (lf 11611185315) (lf 1712335) (lf 1007667) (lf 105565599039546)) (node (lf 11879702699) (lf 6376087635) (lf 3211535) (lf 123159530176596))) (node (node (lf 3288604689) (lf 12953559213) (lf 1876069) (lf 3490145)) (node (lf 4228128799) (lf 1630279) (lf 1941613) (lf 2031623)) (node (lf 6912598055) (lf 696403) (lf 16712130791) (lf 12885549120)) (node (lf 26941055115281) (lf 68725718556749) (lf 3375401) (lf 16644882534))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 139103322218715) (lf 3522857)) (node (lf 11879456905) (lf 139101174472861) (lf 13134568226422340206660) (lf 3424613)) (node (lf 12819112095) (lf 1035941177349128326) (lf 68726792233005) (lf 94568469331996)) (node (lf 1384489) (lf 14698586323) (lf 1024123) (lf 126456722931776))) (node (node (lf 13221601413) (lf 3959840787) (lf 8265136760400524181660) (lf 3391803)) (node (lf 14295408787) (lf 516127) (lf 135805324288167) (lf 3391859)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 139104127393965) (lf 102265856147496)) (node (lf 10994736881380318609451) (lf 990910679573217428) (lf 1711436586065690716) (lf 2031683))) (node (node (lf 4899282953) (lf 20804255782) (lf 1843297) (lf 3539273)) (node (lf 102815008792731) (lf 869299194305052832) (lf 132506789404901) (lf 3383707)) (node (lf 15235113123) (lf 15906513101) (lf 132507192107185) (lf 11543273516)) (node (lf 130303739125901) (lf 6510288981) (lf 3285391) (lf 15034081376))) (node (node (lf 9961593105864873607174) (lf 9224227823600260169882) (lf 1013430876934635680) (lf 3359063)) (node (lf 121506572230805) (lf 117111747322053) (lf 7449976939) (lf 13422362631)) (node (lf 15369314469) (lf 53331750395977) (lf 2056439) (lf 13893058618)) (node (lf 12819226795) (lf 14832853147) (lf 3408153) (lf 138552693194836)))) (node (node (node (lf 1335443) (lf 132503030833321) (lf 139103053766813) (lf 3326251)) (node (lf 1204243) (lf 139100905906333) (lf 13134568226422339960868) (lf 3359079)) (node (lf 14966841503) (lf 99135754527527676485877828) (lf 139104127639781) (lf 13087506460)) (node (lf 57727649128487) (lf 12544200349672429731908) (lf 1007723) (lf 13422362691))) (node (node (lf 73735) (lf 12550824099) (lf 9298167940976408625308) (lf 3375425)) (node (lf 954848892909928580) (lf 105015844126878) (lf 9076870068535266394310) (lf 3252619)) (node (lf 106113677893777) (lf 1794253) (lf 9298226494919463764140) (lf 109962437656616)) (node (lf 129205167038635) (lf 1540282755513466950) (lf 139104999932092) (lf 13422420040))) (node (node (lf 900812293645844612) (lf 2039977) (lf 12986944728738600517664) (lf 3260747)) (node (lf 120409073885339) (lf 811075) (lf 136905372803303) (lf 3539327)) (node (lf 55528088969251) (lf 15906611405) (lf 1085498367919587504) (lf 13892943916)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 3482023) (lf 15436734566))) (node (node (lf 1433759) (lf 139101174472891) (lf 6778806307) (lf 3490135)) (node (lf 6936696433977169445004) (lf 117111478853765) (lf 16040960235) (lf 15033171975)) (node (lf 15369281669) (lf 132506252353741) (lf 2056419) (lf 126456320278586)) (node (lf 16040583343) (lf 53332555817045) (lf 3522841) (lf 16644833376)))) (node (node (node (lf 1089541) (lf 132504104607913) (lf 139103322218701) (lf 3309873)) (node (lf 1220629) (lf 4362592315) (lf 1044961022799544484) (lf 3506535)) (node (lf 53330676293663) (lf 114912455614661) (lf 132507057823949) (lf 116558702215196)) (node (lf 10920940888539839889416) (lf 121510599237843) (lf 16980598971) (lf 15033172035))) (node (node (lf 1237127) (lf 1548453) (lf 794719) (lf 3522881)) (node (lf 153937533632520) (lf 175926223028256) (lf 9076870068535266164902) (lf 3375485)) (node (lf 1008894837821505680) (lf 1794243) (lf 7449960495) (lf 123156577386536)) (node (lf 1053937981860438178) (lf 1777753) (lf 210014909087806) (lf 125357748158536))) (node (node (lf 42334217805837) (lf 11585104751532957909018) (lf 123709890961569) (lf 3211601)) (node (lf 120409073868947) (lf 1859779) (lf 136905372803301) (lf 11275395112)) (node (lf 55528357404677) (lf 647239) (lf 1085497268139327664) (lf 126455380754476)) (node (lf 7449485359) (lf 136354476007636) (lf 3383707) (lf 2031823))) (node (node (lf 2214731785) (lf 103916399599773) (lf 15772475619) (lf 3375457)) (node (lf 8117414157133615890572) (lf 7822338331541218279556) (lf 16846282987) (lf 15436144742)) (node (lf 3154452519) (lf 132506252353681) (lf 1859763) (lf 12885450816)) (node (lf 35737416622125) (lf 68725987057749) (lf 3178785) (lf 16644866148)))) (node (node (node (lf 11074084997) (lf 483379) (lf 121510330736797) (lf 3473719)) (node (lf 5704491029) (lf 4228341807) (lf 61029808136231) (lf 3244399)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 132507057627309) (lf 16107405340)) (node (lf 32438747504683) (lf 121510599237781) (lf 2072701) (lf 15435874371))) (node (node (lf 2751537157) (lf 103366039732372) (lf 6376087583) (lf 3375433)) (node (lf 32437673631771) (lf 12953575585) (lf 57731273498665) (lf 3473789)) (node (lf 11208532131) (lf 6241787981) (lf 132507192058031) (lf 16644374568)) (node (lf 11068532859376786292772) (lf 6510288969) (lf 3187075) (lf 138551887888456))) (node (node (lf 112711552966797) (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 3424597)) (node (lf 51129505521685) (lf 55530236715013) (lf 136905372803273) (lf 12483354682)) (node (lf 125905692565667) (lf 1695943) (lf 811091) (lf 12482797626)) (node (lf 11879702695) (lf 6376087579) (lf 3244303) (lf 125358553464916))) (node (node (lf 5436219409) (lf 12953559197) (lf 59930430972003) (lf 3514795)) (node (lf 6375612447) (lf 6912811079) (lf 68726792478821) (lf 2031751)) (node (lf 88859811084653856798556166) (lf 6107603027) (lf 16645021926) (lf 13893107776)) (node (lf 35737416605713) (lf 68725718556701) (lf 3408169) (lf 138553901154406))))) (node (node (node (node (lf 1597573) (lf 132503030849709) (lf 123709890977949) (lf 3195179)) (node (lf 14026940553) (lf 12684992669) (lf 13134568226422340206628) (lf 3457381)) (node (lf 14966595743) (lf 1646665) (lf 132507057873125) (lf 102265050841116)) (node (lf 26940786663461) (lf 14295916691) (lf 8389615723) (lf 16107700288))) (node (node (lf 11074183301) (lf 1532083) (lf 9298167940976811344028) (lf 3440955)) (node (lf 10537312389) (lf 106115691405487) (lf 131407143526567) (lf 3424627)) (node (lf 87046201075363972919820304) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 105564391079976)) (node (lf 96218878664867) (lf 972894631594852500) (lf 208915598770268) (lf 2031811))) (node (node (lf 79791760605864921497911300) (lf 170428463464486) (lf 53332690051153) (lf 3162443)) (node (lf 120407194837147) (lf 565315) (lf 136904835916005) (lf 3408255)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 132507057856721) (lf 13087637548)) (node (lf 130303739076749) (lf 5973385289) (lf 3326211) (lf 15301640271))) (node (node (lf 1302673) (lf 12953559227) (lf 1859683) (lf 3408215)) (node (lf 121506572230797) (lf 125907840344261) (lf 7315742763) (lf 13422878792)) (node (lf 11611185285) (lf 53331750363153) (lf 2023651) (lf 116560715481146)) (node (lf 16040452267) (lf 16846119067) (lf 3424537) (lf 125359358771296)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123709890928845) (lf 3375405)) (node (lf 1812111379) (lf 1564735) (lf 130307497435301) (lf 3408231)) (node (lf 1318945) (lf 99135754527523827993837576) (lf 130307900350637) (lf 109961632350236)) (node (lf 57727112241161) (lf 12544200349672429731860) (lf 1007675) (lf 13423370312))) (node (node (lf 319495) (lf 12550824083) (lf 1826911) (lf 3408193)) (node (lf 10604437638) (lf 1581121) (lf 9076870068535266394278) (lf 3449251)) (node (lf 123708011454621) (lf 1925325) (lf 9298240007367613317292) (lf 11274936360)) (node (lf 129205167055019) (lf 188022797303890) (lf 1139548160517701820) (lf 13893173320))) (node (node (lf 1155085) (lf 16644571304) (lf 12986944727638820388896) (lf 3293515)) (node (lf 102815008776339) (lf 1614019) (lf 132506789404873) (lf 10469212167)) (node (lf 24741763391493) (lf 14832738445) (lf 8892402629997261095088) (lf 116559775957036)) (node (lf 8707709974640019669132) (lf 136903762026697) (lf 3514795) (lf 1966159))) (node (node (lf 1695903) (lf 12685107373) (lf 15504023779) (lf 3539287)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 15906726115) (lf 15033491552)) (node (lf 8412490009117514285188) (lf 132505178579089) (lf 2056403) (lf 16107651130)) (node (lf 8781505959783715651750) (lf 68725987057755) (lf 3244315) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 123709890863261) (lf 3359031)) (node (lf 1946329107) (lf 4362592287) (lf 1062975421309026468) (lf 3539303)) (node (lf 2214830097) (lf 119310502125765) (lf 132507057823917) (lf 123155772080156)) (node (lf 10920940892388331929608) (lf 119311307530437) (lf 16846250171) (lf 15033983072))) (node (node (lf 1368199) (lf 1548437) (lf 6510338079) (lf 3547567)) (node (lf 153937533730824) (lf 1441187619047604256) (lf 9076870067985174806694) (lf 3391869)) (node (lf 1008911880453079184) (lf 1925339) (lf 7449927727) (lf 125355600674856)) (node (lf 1053944579064422562) (lf 6510288981) (lf 210014908956734) (lf 126457259802696))) (node (node (lf 95118293082253) (lf 11585104751532957843482) (lf 123709890896033) (lf 3342673)) (node (lf 981871590655615122) (lf 1613893) (lf 132506789388489) (lf 11543085063)) (node (lf 95119098552483) (lf 778319) (lf 1007715) (lf 16107536428)) (node (lf 7449468971) (lf 136354006204616) (lf 3326217) (lf 16912449615))) (node (node (lf 3288473609) (lf 139100906021037) (lf 15504007331) (lf 3408225)) (node (lf 1302559) (lf 8412634141899923931268) (lf 16040943787) (lf 1966087)) (node (lf 6912548903) (lf 8265082710607389065360) (lf 1728691) (lf 13087801408)) (node (lf 35737416622121) (lf 53332555767837) (lf 3457315) (lf 138553766936676)))) (node (node (node (lf 13221568645) (lf 417827) (lf 139103053717661) (lf 3506487)) (node (lf 5704425477) (lf 4228341791) (lf 13208364209916567371846) (lf 3342703)) (node (lf 4362346513) (lf 8560226109437932765320) (lf 139104127590605) (lf 16644276252)) (node (lf 32438613270563) (lf 119311307415701) (lf 1711436586065690716) (lf 15436636262))) (node (node (lf 4899020805) (lf 170428463464486) (lf 778271) (lf 3408201)) (node (lf 32437539397651) (lf 12953559217) (lf 57731273269289) (lf 3506557)) (node (lf 11476967587) (lf 5167947789) (lf 1080995317913600174) (lf 138549740404776)) (node (lf 11068532859376786243596) (lf 794713) (lf 3195139) (lf 14227767375))) (node (node (lf 918820095555379332) (lf 9224227824150620029082) (lf 1013431976714764448) (lf 3473749)) (node (lf 10478164982626875768844) (lf 55531042086981) (lf 136905372803241) (lf 12885426183)) (node (lf 15369281699) (lf 1827023) (lf 811059) (lf 13087752250)) (node (lf 12819243183) (lf 14967087323) (lf 3293455) (lf 126458065109076))) (node (node (lf 10805715085) (lf 16980123837) (lf 59930162520133) (lf 3539297)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 68726792478765) (lf 16912449543)) (node (lf 127004935774371) (lf 5704933395) (lf 16712130777) (lf 116561118134336)) (node (lf 35737416572945) (lf 68725718491165) (lf 3424553) (lf 2031856))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc45445bf8d6616fa2e8c6b10ba1006631b80188c0b18dc30246138c6e184a2eec6af0bb9176635c85d88c4b1ae4312464f8cfa19b2321c67d0c8504ee350813a8c831a8434945f78d4219022b1c6a90ac5177e35585628bbb1a9c2b145d98d4a158a193c64f064d04ee2fb813a80cb177c03245d18bb201922e3c5dd00c900662e880188003171c00046bf8d7e249a324c3590c910f0e1e188fa90e70b3c44b4827910221ca409c4bd104d14e61dd88b886ef0b544094369843a22c20bec02f02f90d4e1a9836885ff0d6429c42e3858e0b8a023c02d008d00c601882fe85eb0b444444183859e0bd2025c033009502be1ad8376806b00d40574037806e060a0c0c03703010bde16782f68a7f0d8429f444386be110a182c2d106090c0616883008a830d842a0430385a20c0a026c03300991b1607288d0894311a425045bf8b7e0002311c6c50c450226044887a840f084c1038072927706ac12e45ef8b2e09722e0c0c3000217042f74649864e14e432486b30d3524e61a6834f039922ce45985a286870d0c1a68550926f145c24c4143828615e249ac43f087621722fac0650bb21ac42fa493380d2019c156493186be0d6c23142618b0a168a12dc2610ae2096a497c3e307ca097a495c4350ed1249e493892a85f30b3c17c442b81b210aa496c28f04b924ae2a98555069a13b419c49298a6216d2493c2cf05a20c7235fc36106b6154a330c6610d7e169a492c5a30ab20e32491c37b0761248628187f2885b135c2484427885a0cb4213491f82ae06ac0e4491d8356051a218c38108620eb2334c5850b6d0c3618683ad0cca18f22e5c44d0b9619a248dc617016d194632883269233089c137823c922f02dc46d82b8922b11a425e88d511ea121a489c3a7122315dc11e490f8cf2113a486c3f5071d242e1488909843a0ac4410c8210481241e2ac838e90df0b6c43749058ac20e3a471c5a5116722cc1c74885841e081403948098b3e1a1e44286868bdb0f2447145e78d5e179a2e9c5d30bd9176e2ed80648bab1754404460189a616022e6c5cd0c01240e1a283430b61240640d81988bff1abc2ff48ff82d208f247ec4c5092523ee04e88e29037206c2ff464b8c960c9a47cc119056920f630086a10bd1196e41e865a91ef123447ac6830bf921be23484848d4711a41bd839110de196436286a291e70f1409180b291e312242ae839091db0f0c47648ef85b621c2476c2db0725238e08d88e291d71594474c3d111cf136c2c048e5878e238e02280b88ce3046c05c464d842a15522e2c671064e171432648e180ba07422f5c67d0bd5204e2b68471102616a246fc2ef0929237615888db9036179a2abc5a50aae121a46cc177047d235e2c582910b4220ac15948d5897a05dc0c9489982ee12fc0ca4897912e16ac1a38898909f048c42785a091a710441e683aa8ccb1b1433248d181220f9406b48cf811201ca466c2f10745232e13f85ac919311bc17584c90929231e284854a918b14ec23a84ac91870a6415948c1903e1ad245fc50708e21242323c217041201ca2dec5bd0c8e0c9a45ec5850b41225e2d885ad0a12146444b48bb80ee01d415b48b986f60eba45bc58f04a522d62ad85b691671aec32ec6af0cb922c61508240915f156c2d148ad85d61242455c473092522a63248326914f1e0c2898786914b06ac131487f854e21fa451c4350b6d224e12f8263020a224a101c20300e5228613c85ac913f13742c0489d85d60eaa44dc573074922662c888978b260ce244ac1ab0395224e0f28072912311bc248488f82b608f2290c1690a42124a2f9c6b90be522361a483470b51222e2c285030b41209641284a2911315ec18248878aca097a442c6a10d79220e175849491030b3c168832090ff0aa4039487d8d0e1a8432f46bf8cfa1afa43dc1df020a01ca43cc35b06ba0c8a308c6a10c211a0e35c868290ef146c2d54875870a0e92439c32306420d0417c45cb8b9619e2438c37b072121b6052886c8c0f1acc30347938f26004a437c37b0ac521b61c380928d0b1abc342475f8ebe1b74009486b842a154a41fc83f056521a62bd84c70b01208e148882290cf212c33a4865886a0eba431c81f0bf52186239849490bf07e43a446178c2e1b142f1485d80ca0c9c2ed86b30c910e5e2b983970929216e31682b490b3104c1d2485789aa1602428c3cd10a121562ca8853883e16b2428c4110749213e41582b88cf719f433d46b7889a1adc35c8676907f16d4361c83f0d851a4635786908c43174c310484d87ee0474226484b8d8a1b0a424c4350899211e364861b8d5e186a422c6c910871abc334484182460ada41fc6c50c5920f635c85e490770ff42d145e1815208f22e4c0650b92178241cc3f9089920d626a8834906f145c0b48492906b145c24945cf8b9e1982419c37b071d20c60e881cd027e06da416c123105920be41582b4905b0ad42d1882b8c5e20a635c86b6904f11a40a88177090e1284412c6810d1b1b14346482383f205dc158823f104318b440fc6c50c2d2076001800d02dd206e35786309033000403285bf0d66176a2e1c0010b83170c2e048178d421a1a31ac5d30c69205635c865a9027101420a83389023025411e480f80020c9c2e086ad0c95203620885a8901709fc2d548098c2e0902403c3af0ac20902402c2eb0745) (ReplayFast.packedGroup 6 0x27e63b5837b13ea27dc3b083d10b0215942d483eb08321c1c1dd809d0232205c1c749f787720b6c1458707013a046443888178cc6174c059465f8cbe205c25c846909120b6c3b084dd0edd27d63b285ab0b62164c2c884150ebd27a63b283770ede1354249823513d127ce1d78967016527be1e8858090e7144c2d588730ada124234ac64f0d2927a63b289ef0b2616444f4875f13e310542d849ef8b5a16ac20289e893db10442d6483d898201140cc883d016d27ae126872493d31d94286851f0ebd240648082b893cf18d44ca48ed8aee0e9214bc297022a0ad243ec2db098223b443e848c927708b449d49e5845e032412f49cb8482272c29c42c98b02133426e82c893c700fc40c49e186e20c924efc6410c3927762ad85b4887b0ec41d983830b86192c21e85c693b7087c11085be93b30bac24a8573074d172e1e285cb0a71275e2f386788d7b275428188170d7a16824dcc4350b6520ee04e83fd137220ea4eac50312d926fe1e289be93a715ec25984ad03d707ac0c049d18722273e32d80b4926f05a449b49cd88e620da4dbc37107a21192273c25304aa139c06185f10ca1239604e811911c90df61be83f1136e168a4e5c64f0c3d1a6638d80a70d3121c61dd887093930a1c050823c938f0f141fa89c59372167a4e1c5f70cbd270611582290d4d20ce1dd8832937f0dec4324949854225224dec3c5121920b61fa882c93770e24115857893731aec32e8392936f1aec32e838c934b1f0c4d2484f83f2213a34cc71b01421a62149c46f106d03e614980f9056926d6111846d0bb1064e0ec81d5032520ee2c5883a81f303e412a49b383aa19223ecc21d0fb126c6325846d0b8526be0fb829b056526b602d80f491e31a0c40a82e102a623c2112c22504a526ae10e88d893530df41c645358a6a16d24d3c6f70f4221724d2c6ed0f2a21724d1c1ff023e0ae24d0c71d050e1d5a2e2c717050e1d42200c5c50801267e38b80a1014e1aaa165c2cb058e0e324cec5b10a3214242c98978933719941d84999823e171a4cbc307030513ae27581a28fb30a7c1204225844a170a354c7d90022001c00786a8932b048c15a46b18f821ac24c9c5130b5126462c885931289252e4c5894a931f07ec0cc498d928a14643c341178082045c05c49898a3614944c4498b8a26147c4c4c7d10022001c007801292971fcc3e485190022001c4a54987854a0a8c2ed4985823a0ad21f6c3ed0899260e01680b6867b09fc145870886770cf419d839293030a24145870492ff0b4c16a85788beb044c14982b4824f17d409349798e6225e24bec531095d25ee1da887092f3001c008800f0ce510b6173842c92ef164428685ae8d63001c3584975852a23e24b9c28b0b5925163be894492b70f1c4ad4693800e1a4a4b7c02d01690a46316884b05210f0e04e83f712de0f0a4b8c68b091125be2f2881511d925b60a8848692d7048c08c871692d320544b149678cca178a4b2c8150725258e1e2809d07ee0e3a4b0c46f098e124a29fc4ad096607ac29f495f8b8e18ec018495d88d2128a4adc4c105b623c24acc42f0a711d7e003875e92af046c05949558faa16c428485191112164c2d64953850624f628d85b09113001c44448978faa24f444b4951886610e442e494f83f601440df494d8c320902458c74d0eae146400388b09297003c33e4949843a163c12089478c361b2445149458022003c00386a492870abc1274941814e02843534291852224fe2c788a2927b16b42d885910b26149400349278af61802487c8a911f71e8c31648d1848224ac45a48b1801e0044315481182922042454c1f90565225e2d685b10b22164c29288888ebf0044007875e8d27004400786928e1b1ddc3f046b180221ac214ec29d0e191e3e3c782b29113004400786a6910f092c39e419d833a2062440c151122921ee02287a69047092c3ad48218c3e193c1d847ab8bce243a3d3c0b50bc61e8e40f8368829705cc0a581948f3f0874148882111f11e6e263846f0f2f1254249834903051e4e0cf88b68f1f18c42f380b28eef15ec26685808e8f04640fc890a8e5705440cc470d843a05d411f47018ade0e9237cc7950f861bb440c46f5835617bc00846f18b320fa2375c4710af11ba6117822d06691b9e1a6834907511ace2cc86b304bd1b661348205041e1b62371c56b110d1b6643f8073018a096a35cc3e50b321ae436ac22d04c51b462bb83a88d73166419a86b3045e098a258c4b10ace12d2359c0d506691ac600786a08d5f145c28580110cf91ab610e882280271be400946ab8dde1aaa354c7010d511a9e37e86a68d4b1b8435246a18dd61e4a34cc6f50d411a4e36886988cfb1bc434946738daa19f2315c6d90ce50ce6373862a860b1ba419c42d180720b4217ac35d05e90c0e1ae830486030d7418042c986ba0c0a018c355059200c219cc6e3067100460088338800f001c19c400f801e0ce2009c7a300251aae3cb80128d531eac00946a78f4e004a352c77700251a863cf80128d331c3400946938f36004a33ec72b002519ce3a380128c571e3c0094335866a004a168c2d100250b4e169801286570cac00942cf859e004a16ac2d50025000631580008c1b18ac30645f18c5617c22ebc62b0bad0c9e339832680cb19cc032466d8d5a1a622fcc6ad0bf118ee356863a8c6f)) (q (ReplayFast.packedGroup 6 0xdf62c4837c8d671664359486f897621ba194c32910f123f623788fc939308ac4e4442d8a2a10b2458c989116120662898818931314444c4498b8a1a262a444c7d511110bd601c82f4860700e41814a2f84fe21ca3a0c041007a1d02516c241145718842ef4a298ace1e5a383c16d0e0e1242513c1ad04c52896043804a944714442d54957877e255a510c16f0479197e0bb865e943f11a425d8486827f0a9c131813f0369280621a89ca8d670354117800d00060cdc3598a0104c50c0601c830086cf0d9c1c64a1d88ce05c425949df93be1b1a50dc8290b4d286613a80c901e51a5623484bb05b6270c34a84888b6716142d949eb8aaa27ac2a94a138e32029c5094a1784e2285a2b1c3b10c9e158a471c37b07fa02744714a15865e285234ac64f0d11127e17e8695093d249640a88291249285e50b85a091830e9c1d2834705ed14de460859e85370a6c29b85b486930d242aa4a178b160c4249fc2a1127d285619b84248cc302741fe8661071d22ce04e83fd1165284e33e80a10e3128462ca822704e6097a507c34905f1281e1d283a3014a0b3a500c1e5036927d632c89ef8cca26fa4a3c2a1128e091a4f5c4ed0a81277e414888a848f08741508246936f0eec1df87da86530ca41ad835d12ba0c723b8c27304fe1dc414a8788896f11d429d84b6936323042d1495d803e0be2389c3fd10651a361fc868c8d271c4c34948cf8faa143428f888882030404467492b8faa14642848888920b07940f4814691c30bb4489483f920e167a416c2870bc1208e1c8855d09091d7623589b087e70fcc3ae4819898a2242149c4c505251eae21085190b5d06de0e881c90a1606da3b5c12d0ed51dce29d8475095d1dbe18887708edb0834470476b825201ca3b3c0ef01da0d3c0304761903e2054482824086230c444f5470783060cbc4fa45878b0e13fc2d046c38d86265236ec17502e62062335c9db130d197e25f864086230c44411464187820bf432083b10ac2157412189df09451906337866b0c421904121855f09450c4614c83110ec21eac32f87730dba1c1c17a876d0ece16144f7876a8edb1b7438382f506221d841e787ab0b011dae41687688e83276c2ed470786221d843d581850e0e1dbc041c3d106e20c74191801f0096020c04289b708c60f7c35f47078cbe1dcc2c28769125612d645186cd0d96188432789f686231eac41f81f90ede1d0414c83110ace15ec3b68177097e0bf4122861d106e19044ae876a894f048c45180b70ba61b32188c65f0ee61eac41f81f7060e1b7418082990b0a1604188876d094e12b4259853102e227f2253c7ab060e20fc3b781f70dba0c0414c858106221db4503876b0982197c3b985850782011423384a7096a14c42da86cd0d8e1b2c2e986210d06193c05b8245100e04640c3892b0e0e280424444a783e205c425382450a9a186427d8a0d905222f2188c3c102ee0c4412287690c3e0f3432789c30ecd282e2b083b090cf16dc433844c941313f40a6880e907f0c1c3d5883f097e13043b6876b140f11bc2bd865f0ee61b7418084b3095a05c42988585053227f62da8847048920fe14c883e93870bf4491483f808a0c1c3d5865f0ee61b74180886302e205dc3b6857b096a14c42c2883e90b302a442c4863832e218c12245bf8132027c2df47ab8f5627f2488c287113f02a448888588f5705dc14c87ab1073188412247ab89721dbc26e876109aa1dac23481770d2e0bf425147638ad20e9a3aec5890b450ae60ff812505711b6e1e7889e8d6f1eac05c468d8d6e168a2fbc84b0cd1111e15a843191b602da1dec11b10710ece27e88bc86cf270c1894365940e19a2188c045097e0bf41de86db0eba1d8c09180b70bc617942f486650d1a20a42fb843107620ecc18885590aba10dc223836506ce1dc424f885d0cbe13942cf8772940f21141d94a0589ba27ba430c4d510c1280e45e8299105d280616b82db0ece0f34054841307551a5634a83b28d7b11a435e49ff909624a24fdc34705f1234630f861b0c9e1b24468485190a212421d6c37b075927e620483a493ef0efc40349f589aa12441a081e18aaa152c0f0854093d30efc4ca862d0cca212c468c3af0ab2228a32fc24b0eb6197c468499b85f60eca468c76905322654316881f10962342428c02b030518062bd83cf0c011d962c885aa8ebf0dec1c783ad0e4b2054333465f8cbe0abc411465f8cbe1d943928767079a10442c089e90ad216b411b88508e4b1d943af876d0af616041e887610eb6266c3b589f705b61b742bd858107a20c043b083b506f60934392804513a2025404e8707083216b42b685710966274c09e823c93371d943af876d0af6160436e83d10602197c289850d08de14fa3afc75f07a21d8432f84fb13ea12ec4cd475f8eca16043ad85650cbe13ec3af85ad13f227d64fa876a93f3093414487250e8207e4440499b87720bf41bd846905b612144cd86808ecb197c3b289f58a261dba3b2c65f0eca146c3b747658ed6197c27d875b0e820934392815103f224544fe475f8eca1054202875f0a121dba4f4c7650ade164c2c883a306921d7a32fc9f50cbe1d9c1e684110b5208dc380465f93ea27a43b5875b13f20934144828b0e4a1d04383815103f202744fd876d0cbe23543b785fd09ba1a0c4ad876093fb1db44fdc4cd0edd) (ReplayFast.packedGroup 6 0x290444448d1842e15520b5c2f302d6125a452c7590a3a224e2858888910b145428388888a4721cc38f450f8a46143c444487f800e003c008867c84ef09dc2d54879881e2222439c40d0842222218bc3a5062e0ea220dc41b105521561788494908303bc079810300fe04da415c00f000e004435542f185e60bc4412c305001e00441674823842e0dcc35f47d58b5a292c20488888fa3004419c47cd8f0e14244c647c98a320dac2a547c58f7a21dc3a447c1827a06023d7c3c10f6d01ae035872d09761ce2035c4c1097a1eda005c06b001500de03580368efb01ac517410180d604023b5c06b0ed51d9e0358872800f01ac003400f80d6003a3a6c06b1109004603580108c8f01ac323437780d60dda398c06b11251bd6035887e80e701ac03946d980d624bc0078007060a25fa36ac50108011abe13c88548d230e8c01483a48aff102420d888889bf11d42cb89e8894716442c9888888f323d4244445d878e1eea1b0c7e30e3e107c401435f831602da1aec43511a10d6e13685aa868b00ac17b4333814e016c07943318dba090a09fc13f04bd0ca60af816d070e0b4a176c1c30479080e420862d103e19944fb414182820602035c7d500d61f441ad83610a96137c26684dd0e620bb43e64133886a0a642fb407182d22462037c177048901ae3ea834509f61f44198833300d61f244a585170d221d34101813280d70d1427d87d100d601c4037413384961df2038c4cd0f9a1d34038824b03f21df2038c8810e9901be3a68151030a13ec1ad83610aa607c403789150f9901be1ae807106c201ba035c345030a1f441ae833100e20d844c489ef00d61f34266806f8af612b44e18477030101ae27d84bd00de05dc099806b05db197c3d7406b830a1374035413388f613ec3e082ed02661eba176c46905fa2094437413389ba15fc194406f830a092c3be806f0f5e137450287c5024601ac3e083f5086a172a035c35d00d60d6c1e7831d10f20bb4025406f84961df422e87c105fa01bc3e284350532128a037c06f00d60d6c1af83cd08b624c4209813288bb12f443782db0d12190c02283c705fa0c3a1a2c731049a1f5210cc1191215082e3458605040f011444c420383f2077e461882b1179071e00d804a82ff189430c415d883216b20abc3d10601002e01b800b000a01cc062876681130acc415888a806f09d40d581c708f200dc0bf820b08f2298428e8a5b0f0e056c0448919012a08b413a81ab038e072401b847702fe296c23c86af14c2147410c8085028e05c40f88345000a002c452815d08ba283c27d8a310fc2055c52688230f71055e3f08a4f136e1fac1fa88f3107e1792044c2750356071c23c815b039e14743ff403784ea002c0d581c70db211e413a800b0356071c01b81df040e022436a81570406073c0628a508dab09d40e381ab08f200dc105c73b0a3a082a103c1ab123e081a0efc03708f209d400581ab038e096c062820303be081e0e6851d0e75077e103873a806f06ac13a822d030a1b5401b81df127615b40ad81468dab09d40d58a5683bf002c23c82750356071c10581850a3a077a01bc1dd006d11e613a81c70356002c00288a500221b5406286f508f2056c52942198392051c0ee8218904701141e382db032e17f440a868310451abe13a800b000a22940d581c702ba00340ad81cf0d5e1fca530c1c7035609d41054a4f87a2134c19246d98db2293a52fc9390845296e13a800b03561b6452bc1c7149f056c0e44a31838e06ac0058005114a09d45278a310415293e002800b114a293c52d880094a30d340784a4f949e20020efc1df0432019c5284a4f84ea06ac00581c7039a1b642ca822d04ba077c52782629463296c4f7420b82b6073a0e3c00b000a229413a805d038e1bd20bfc17f1461080e005891f0416080a22ec22d14b107b6209845c82bb05740f681ce920b161445141ed8a1e295a0e3c1ab001600144528275045a017402b801110fe11e436a859702120aac48281ed038e13e252ec4350bed296e292851100210d9639a872d0e7e1ce421a82fd06c929660ad882c94af148c0084a5183be294252ac73b0fe612f43fc4a53835609d4116800b120a0724528c6d90555293e08482aa949b1fcc26087b887df26bc1f74a4b8b560d342d64a4981de03cc523c07f00c1229613a80cd0b321ba44524a45879e2012478c09f11e1290e17986d09483154c1a2854c836306c436a4a3f819a03c251ec15f047928ee28485b09473048402080b6946f165c0d7c2a7035e097241fc815105220fa36ac5970da928d628185850b4928ce28384928bdf13cc2f746a98a1216aa2fbc9950bee18b21f7c585076622f42d1850107de2172348c5150a0e1aa2251c46902ee12f425186970d22188436488b511b128c6116847702ae2472395c4c10e55185e05b8617048920e60258826902305dc41c43918cc61a2c1c88811091125f60b8897c93df147428586a893d306b4285853b09f109962cb84f304c91bc606686f085930bd416446b380121aca4e1c35d06c212c2297c3f50b0a168c4f786b48a4f149c197852e934f10d44f44741805a1d0224fc3c1093d1b7601786dc926b0d5c49a495186ae254234ac3c10d29251e2c789468edb1f3c4d346af8a3a1aba37ac22d0de90ee61dc89c28b1314743b6408389ba020a164c0390591))) (q (q (ReplayFast.packedGroup 6 0x26dc15781d5013e0a641c580170fde20bc3a88037044e03644cf823d02ce1aac04680710fce16143ca86ed020603dc15b862d0c5e18c440f884b105217fc33485b50b3e037c46a84fd0a020bfc324869d0d360f6c2e189db08da177207bc751006e1aac064808d04a21fbc15786ef03e207dc0ff834f1052167c27e813b01ee0aac03481e5026e0454077413b8dda1f0c2ed813b0c0e0692081c2af03aa0a641c580170fde20bc01b822701b2267c11e81670d5603244f2825b038203b40818034869f18642f2835f048904ee3ca86ed0f86176c36e86f900f2276c236813b0c390d0e1578185049d0cfe4b285e48677250438f402d8eb200b438f41d585320cea0e9c1d303aa27f219dc435140214e4185c84511690b1e47f8575106d045635c8a5e805b00dc4a04017802e00b408a8299049a1cd4185875103f2046404e82c68617027408c80d905120b1c165c1f10fd621dc28d85950b2616442d8842503cf24e41a7834303ce20c2163c9b70f1d04560168299049a005c08a8735058e243c3b442c792be1c5a146c5fb0bfa207c47880788323248c4b380b4822b1c5c3a8807d851a1faa016c7ed002f005c01682730622011e14a8656805b005c145871f0ee20fdc04e8123078a01f200bc047002e0a6409183c5005a02741fb807d930a01f408a402d805a299a08ac6330cf6048c1e28115032100b62ca8123078a093401682c703f21e3a016c24d0b2a0b1c3148123078a07e415b86310bce28e401642c78e7628c4381402d878a0cfc091802d013e07e415b862d0c5e207c42588150b72037c16585da802f0a6400b41258142029c00941058e061c8c01b80a1014e19ca00bc047002e0fac2d685930b2222c42d8407d8c6218cc2f3867b14b602e203bc431056d005e00b83c502460c442c7843510cd005e09183c50616041408a8125002e01f403b86b6824b165436b88770ded045621c811510ce19dc40a8906802f0c2c0828123078a049433a867f0cee207c42585d3102a02e41c98907058e005a092c1230322265200bc0170b6a07540924191878a113c1f6862d0c5e18c442588150bce0642082c59502460f14126833f005a0cec0ff8104805b00b40178616867f048c21c811510ce19d42ad85d4867709342ca8123078a29d433a884b0b72041404f81f70bb60ad4316862f103e2054165c2cb00f10c2e09182b70c6619ec2c641258b7204920c8c3c5130616e405c839306760b1c29a412580f2176a082c72310ee1cea06fc175048901e64ed8240808f0a64082871f07ee027437d87a50fa6048c1e28047130a18b431786310c66212c2f988150bce19ec06f839301720fb408a844f067e014429a40478ffe041438f83f7013a1bec3e98123078a01e436686c70d9618d42e988150cf60adc05c8393022a113c092801706760c2c1a980470ca607dc2e84079820a1c7c1fb809d0df61e943e98123078a064431786310c6620542f3867b072602e41f68115089e01e419d853483231d64082871f07ee027437d87d302460f1415b85890cfe19dc2e988150d0602e41c988bb05ae241c43385b5087207540328045032214cc3dd82df0fea135c49b4533886616d437d87a50a661fec4d9829309ca13a424387f48b13213438f4535861614d2082c7ff0d86093c4f383eb0b12228c2c1858f0f5616bc3b7892b044e1acc066891f1422098c11e81e5014e0aac082806700c228fa2c4c1610b5a162425149e794ea279c33f4a75824616361e288488a6b0d4c32a86530c6e17442c6853494cf0c4432bc12311f60ad22ebc23d0aea08a44e94047878a0e4c22780b900f20cec1858353008e175c32b4945884210344a2482f8e2e25ac40cc3fd105d09e62ca827914cd060e4c981831031257e2ca895e947f103451f462987d616b2308c6110c5122862ca88a086530bac19488c894e70bac489832986520e9a538c503140529be50785b492bf09e42d68a6f1496257a537c6a90fd527e61c289f889970bf426587fa822b10e408a4125824a0adc03e844e8b730d641ab85b894db1a0c2444a6b81da03bc02e81c10d72108a084c25d0212098a08ec11d07f220ba286c4c708de15ec0f5853f0a1a2582177c2ef0931042608480d694d305d417f48478b1e091c42385b694cf16b452585ab081a14243584a6586021e6a30ac22f0192289c00744a182ee1282100c177048d01960328615040122560ad889494c70a644c2484d886a2132530c9e90479296e03c844e8837102420d4a578fd6294e26a8766905f20bc13049778b5a25dc2b7859305e20ea2528c02505ed293e0fc80888f3715ec263879a820b04141554a41897e1eea50ec21d0b1e091c50e85d883d712cc256813d03d528c62d68a4b0b56103428489788f3711bc4e984b3000a04f43cd4a2f82ce08f2507c53102e212c24f7c1750c91279606489e50ade024a4f4c16d02be1a9a187c63f061d270e1db87e2909b0edc426498d88d212f44ea498985d6135c18e43ed88660fb2299c5b5053614cc4a8428d851a21dc28d85910b2616c4210882a92bf103441542778b2a09da1d6c43507590d561aa895e927705342e14183868e060a08ac1150899060e40c8513030600ac47e49318d0e123240dc52f0f15064e32489af1036064a148c29505222612346c5850d19247e0ac81630d4d23d6014849491e7) (ReplayFast.packedGroup 6 0x10fc04480df062208741b48a2d0c36119c36489290959037e3818251020a037c20383890de1022614c85850112222c0e981fd0d6a171c40f85f90482091410f817c828b0a642c283b90cde199c421863510521b2415982b5117a098433485b5053601ec272814480d716143968299034a133426a87390e6e056403541058e061c8c1438251020a073c06f406b88d20dec34a8a2d0292087412883108013054c004806a832724d41d740f98b861704304825703ae13aa004c4cd0af6005c5028581076a002203cc66f108618843648a6f048900c628084fd136500261c58a650936161414c81d903be00240c984c10f5a1e34372807906f6140427e847d09020df432586510c7600c41d885630cde087c11086350ba60004155809f016900260d280170f8e1e643da8753008a0a1c0048311043a0da408187a71396186440f8261013210ec312862d07f603e20c9c49b0716299414c81df03b20c040ed87ad0f1a1b943a4807906f6140427e819306fa0b2c32583110c760da40188820832701e427e850106f61614170847f09060be43168665109614e42da843b03250be64d182b5135e044c1aa85db13b6158a155c041056a26bc08983550e82158a0edc1a50936161402282db06fa076c1bd89d101320b2c188821d05560da44e585010c320d5c21f86250bb20b3427342cb850e1614113803713a6119c1c886350c420acc122818702e2122425889ff0d01076e16d837d008a16143a586d70e8a01e41bd850109fa076a0efc1a50b0a1c3c36787110e161c641bd8079008a0b6c28084fd06fa076e4e886510132027c000875d02e6087c515824483b316140fc88a9011218b43178799103e1994425882903be201c2da85870a0a091421d81bb83b21922035c01702a601ac041c3d10592020a035c15300d613542c2837b077622cc14c81db0de61e743db82cb0eaa07e445481df037618b428284ff103e1994122880702ea24d2165c71b106e0a1c4e685750d3223fa0edc65f03b50b1e27d88bc856f059c48c41cf839e286402e81c080d701ac3f8865f0f6901ae03582b70f6e076e3d6878d0dca076a15bc3bb06f6161402282db06fa197c37987cb0f3a01e44e8850109fa026404f864b0eba170c0b9821f029a065430285de83a3044c4cc41539002074439d87a10b0a126c00b8299034a1c740a984c7058e13ec4b0889101ee05a411c816d046a1d5c00988a90a0a13fc316862f056e20a418885a301920fac07980ef0696291a163c71d0b0a16840ef81f90eae040c092831082a70a640d2871d0f421f3c37b8585002e1fcc03c89210a0213f43ab81250622040c15b85a30c5a0fc44d789a30bea1db2092c22704e200dc0924079853216142d08a0303be1ad435d8113023e07dc40f884b0d0a17242ed80790b6a1a7c170815305fe13a424542b7843a161440f862310960a7412a85b50cd20f7432442ab8b0a168446b86b50d76207c3428247030e1232128c723020a2462004c2270e321d4c01b8a131232059c004867c83ff03240e780ee83a307444004197808a065a0e8c73b0ff21e843e786f703b50496092891902ce004c004c00903a1076e14c858503ca26bc15a89a3022607fc0ed86b5117a168c1fd885d09ca16d440886cc83ff0fc42d181db0d69079631681db903e01ba0e8c0c9039e2864077805d00ae1cc42cc81c0839f101c20b81c18c2a165c00740f98b0a22f407c84e68377047c0218916834b046440c4155911a0be200cc05302aa00fc00c897082c7255420a8405111224ac3b241599116140c35d868510dd05161fd89348277059c0ad86a6826f140449a40df81be05840ac81630c55037e391816702b619ca03ec5850c4a20a445b81bb0b41005e0ea87ed03aa005c1268734802f07543f681d50532005c03e875103f2037c3f7827305160c444b5890881bf075414c801700fa1d440fc882f05660224138862d0c5e1f9c188881f1052285c27d823512c208043f4407d85120a1c41787ee802f07543f681d5002e01f40a887e70292037c52b87ee8203207c425824712fa16d206fc1f90532075415981df0c5a13ec40f896100de1fa203ec10103aa037c3f78751062201f41c5871705960862080c1d501be1fbc3a8859510ee1faa06fc1d50ea2005c0a482990dde161441780d91392037c4cf86ab1232016c188810304c216841f584fb066603d40e781d103b6040206fc1d5053220bc2c28751002e052401b81370621005e14c80df0622243c0ea82af0716005c3f780df06220a6441780d90b0a1d4409d899f020609842d083fb07e223ec3ca86ed0f8617d44d789a30fd6217427e87e709aa0b1a09dc1d50ea20abc1c580170fde037c18882990b0a056c09bc10304c216841fd83f111f613ec3ca86ed0f860acc2fa89af134607c43f5885d039613f40a288350fcd040e3d186b481bf0abc0ea82990716005c3f785850f2a1f0c06f88a90c5a18bc40f884b105216d4130858707f60fc431b869b00de29a412240f782be22aa06fc2af071607541138299002e1fbc41780d90dde1d4401b899f047a059c35580c914d6043c081811507d6037c07b41158192210450c809300ba15bc1c4861482070e2c4db40f78f1e02cc1a787610bc5037e1c581d50dde0abc00b82990fde20bc3a880d9006e267c113823d02ce1aac0648a6b021e)) (q (ReplayFast.packedGroup 6 0x5ec126873e82f700c43de83c105ba011414c817b06aa1fba0bdc7bd0cbe1ff41af8800806300c416e817b049a1cda0c5ca0b048105ee3da80450b0a05ec12b87e682f71ed432f87f106be1fca089c691140d00fe12b835d0406062c122403180620b7401f8113049a05e6099873482270934021c73906be1cea01fc0430226093401f411f8532269a01fc735024600fa021c0430227093439640438976010c0878119049a0f3438183c105fa02a420988590756119422f837905ae0d8c217830c8087093401fc46909760d5c369872907820bf414c8a030c82111c15a850109fa05e40bd803f008618b4332843c80630b741ac80310f6e1eb43c686e505321ee41af87b3052e2412018c35900620b7203cc8590e3900c602281850b0a0c041d68377078201e4018814902a2044c12b87eb0e2e17143a884cd015208f40e7857513a5044e1ad87e880f3095c3ca4031808a13041d88031099a0f042c2829904ae0cfc22380790dda18b435a8113023e26bc2d083b30a02269449a8381075d00c63f587a10f9e1bdc01843b18de61f2c3ce80310fd10dde1d68045079a0ec41af80450e3a0ddc14c80a90826043c52783ab134206ec07a43b18f5e1c6c054841305320eac527844703761d54087828701e90eb6022811906ef0a641e0844686bf0f343bb43598b0a197c3c686e5053201bc30c881f0c3620a431686c90b420ecc09bc9a3135e04dc334435786b20d5c24f42dd849a0b7400487b10e661f6c02283c906b70a641aac123088d00c614c81230b0a0a5c2fb8a03120216d4219803084af0a6412b434b8a06213a16ec24d05ba052419980090f621f7439981510e9e0d5414c8733008a055c1da865f0fbe133419f85e3016a02dc04a81190e2a0a1c2eb42dd866600243df87910f621f943ee873302ae01142608299149e1d3c1aa83b50696059c0ad865f0d421f7c046857b099a07ac19f84670bc617ec34080b7032a1224089811f05ba1b721aac777069f197c3ef434b853201140ab83b50cbe1f7c2bd84cd067e178c2fd80b5016e065404a811902e21c5425982870aea08f219fc81f0562283c122433380121f82188c47114650bfe201887885f300ac16742b988220ae2176c53f095a07ac276896085c315bc2cb859905e20e8a15cc8570aca264a0e0c115083a102c0e042978d9a1b1c31a882905720a5c1f742cd851221da165c4bd0d7907fe0ff813a85931404242415d82ba1d62158c81f1096277412042ab800e00444bf428d847a23d43cb42798d6627a200cc09b003109de1db83ac84af0efc253401985ba0062128c2a1108d0886166875c83ff09d40ff41f78d5e09e20efc4bd094107661378894838309d40e041d78822106a0e9c59506b5073e1148a5882af055c16441bb869629420a0c1e30281061e00487fe82bb05840168918820b146c13b408985160572035c2990b0a0194316862f103e212c4148925048a16d41d983fb0375019614c858511860ad40e98064802f140c04481131405002612680170716002403581050106037a0bec3c711dd01ae0358737002e00241c58105010605bc3968311078e0b6c2c781870e0602740be87770e720874351417d80d6005c0048105030e1c0c041872d02fa1cda0c3c419051626740ae417d85b60f1c08c809d102e25ea082c73b00d7005c0048105010601ac47488eb09b6159c290818704e60a2c188871d0e8e1d5a035c009002e0414041838b00d60c4414a858f002e0f4449387f30ff2054e234821d11b218641bd85d881230464356406b8b2a01ac13985ad0b56292c2028227012214440078007021202b4176401382ce004a048c52909e6089c1318109000600340488a20820b005c00481050716037c3dc817d039e0c440a9871d083205742d881d18b26262a0e7c595030f16ac2d68405131505f614582730622054c38e4105802e00240be8105071605bc188818703a21c3c20c815d0b6228ec2c98519039d07460e8816f0e8e0c420e8c59d0f8a1d242c8859303a2073e00780070fa1061e14582890e1e1d1c3a44105802e00241c5816f06220a540c381d9020a16442c9894b13e221fa0c3c21d052a011426082db030e07dc0eb841902ba16c451d81ce83af077c382887703a2075a0efc04503bd07de022898103bf07e439581db8baa17ea0ecc28b05121c643a9811911ca07e446e416f8b2a09cc113806b10ee16b42d58a4b080a14240078007002205bc056823c82fb1ee452687f302fa00220ebc5910b261a4a0e8c4150a4a16c20bec2db008a005c0be8311030e1c7420c828b02ba16c42c881cf8b2613ec45881f902a223dc39541878532046404e88e50bc617942f3881f102a1a0c318824712b6061c158417d878e1654139806b0b5a1c741f5809d067e23920a9c8e511b625d2082c5ab0b5a292c284840510fd037e26a851306ee2994383849280d710644504009802e054c004837b0fae1ea437f873f0716020c3de83c7008a0c0414c865f0ffa15ec2668a650fee130416d89d1013a026404f872100d6185c05b81710bc617942e984b3103e119c2ba8a1d072209c4188406b8226047c36e886303ee01ac49d81d080d71b742ed828d0329019608f80648013054c00b80090106005c2c2872f0e521b4c1c5872d05320694035830106f6051439c857b14ca01e439b8539085e) (q (ReplayFast.packedGroup 6 0x136c1e8823713b102c617584db148a0eac2b9823b110500f601880770716048c3b782950b1e05f440087a10f9e26843f989750c5a18bc41483b30b4209841f9850107d619442de864b0c1a18e4058824d007902c62c783d10af6134c11b889b020100f639d89750c62179c31786830c5a212c31181190fe61bdc3d0858f052a00c418387f914aa0a6c234814d007a026c058414d85c612240a681a3044905f6091876f052a00c403b824d10021fcc527873a824700c403b82710e3a09bc018807702321d5c0188077100229c43f9408f80620ccc03bc24d010500c6091876f011e01dc018859d02fa1fb40ea82910fc61c7c1b0828b015225da0bec03100ee05bc03b803105161c7c08c82890eb2048c3b78295011e0c043dd82b50c5a05f4163873c82fb048c3a3876e824701dc3dd83c1006216742ca81870fda0754091843502fa16b41f58361089a19fc31a8a6282fb09cc018408f80ee1eec1e0808f0fda10d414c816386ba090418589f6811f00c403b87bb07821f4c37d87a5030e1dbc14a858f02fa10440fb816305fa0a2c3ac871f02320874485824103ea07f430d861f0c4e17ac45b8255016e02cc0cf80bd011e278a0fbc0770ffd05f60c3876f052a00c403b87f50f761f8c3ff816305161c7c04e817d0cc618d447c4187806201dc139816f82c61ffa03bc24d00ed037e279826280ef0a64018807702de1dbc06f80090e66061c0fb82e0830f1cec06fc0df030e294c144828b0cae086638b87470ea1061e19f80df830e037c0fbc3cd0571061e199808903ee1ee20b7c16f04e6294c39d416f84e6294c3dc8a53060214341a74077853200c403b876f030e05bc39687b9043225243d942198822086417e885e8433022410c870e82df061c0b7835504ae0b8632b873484af163c02282e1083e0a2c4298a3b0b62164c28c825710550b8602282e112d6111a1aac16f067f25243f542fd851224f20fbc73b0e3a01141e0811912360da20b7c187011207dc022816f06be0cfc08c897505fa18b43d7881f13550cfe32f871a85fb163c15a8411079a18b4318884b0bce16dc05c842f012a116c46989f90e020db417b880d0a12001a0fbc79f0e0502261e680890ade21620b7c3c1008a05bc38e418783ee061c17e433980121f6a17ec00912921f6a0fbc0090f61061e19980090e6601141e0818701120a2c20c85910b2616c428c86b0830f1c540b7c119088d01de0b7838b0b2a09cc4f682e1030e07dc52585ab0b5a25ac2848409001e001c4bc801111620ce402281f900ed061e3dc859504e605bc4f682e10fd61cec022835482df002439987b10cbe1f7c0b783d30e1905be0b787e0828b200c0d281870e3e13644e68837050e25042ba88fe80d7145424c403180620a64401806b0f760c044d387ed128605940a287e305fa1d64163862d056a043c08c871f082602a44168287135a2702163c3c10316132c16342fd8fc61f4c3d28299134e05943ff84d906220b1c31686b5056a22f41308587023213ec282840109320f6417841ff844e07fa163c3c103160cfc17e87fa828b200c3d2829902ca1bec0c3814509b21fec19f88fd0d6a0b1a1abc0ab014a1a9a176c50509fe19420acc5970dd501ae018880300d604cc3f6406b80621fd440187d30f4a11140ac876f052a0bb40358169843a090407cc2950b0a186440f861b0c4a20a431686c904aa0ecc45e826112ea19a41ee86d480d7061401888030f761f4c37d87a5078e0b6c1be883b052a051407c80170bea01aa07cc37b0b0a18b431786231096205441489b50cd216d4438888b087e026404f80f882b300c43dd82ed030a200c3fa822702b21d640b0826f06ae1f8c0b4823d0156029450186a709f6076410687fe86af0a6440181a502b9056611387d30df629c408c871f04e2005c44586bb0d0a140c0ac8a1f0fc605242f042ed8062250a0ffc2710bc105a63ac810f02321c7c01681ff105900c612681690e7e05a4176835700610d664a4876e86af1fbc18087bd008a0f2409183570ffa15ec263846f096605c414c861686af197c3de42ed849a05a400487e500621cfc3de83010cbe1ff42bd84c708de0d7c1764169849a05a214bc515092105a60b48031052e21a41ab82e187820efc3d9429782d20a5c2c2803106020d643b7829502f20b842bd84c708de12b40f5853112c216d427d8a0d0d8d0b8614a8a5d05c10d6618081e5076a0d5e14c835706c907962bd84c708de12b40f589d3092612541cb822d03c90d5e14c858505c210d425a42e18f66197c3f441e589da15e42cc82f082d3093414b803105c21dbc14a81690e7608741e688570ad2090442c881f061a1c0a0b4c295079a16140f2857b098e11bc1af81010c5a22a44ba87570e3a05a448841e586ae0f3426a88570ace15a441b885903c90b8614b8031079a0b841af84d510ae159c2b4883710b2079439687390e060a641e082fd02320ad4316818b903e19940c541e583ca1d5432f874883cb07e40f287b70f5e1c6c0228119122d079614c81f903ca230a170c3590e760f342bd84c708de0b842c28757053207e4159862d109616d4298830109590b86113816900e212541cd83a105c215e21acc73b06af1ee41a7c65f0ff10c3608c885a852f00c4126829705bb0024399429794ca00241a787b082f714742aa40318062) (ReplayFast.packedGroup 6 0xc8c16b836300261dfc29c866f0cce174c31088151472090c0378987043e16fc438401385ae0efc21a87870eee1e14393801b00260e943c183eb08d212f44a484490eb6075c33b401d8f02006c3c3824d0eee16042b58569086a0efc042804b003e00741d3823d0efe22e4297866f0f16174c0be833c80371e1c00d80290ef213740518077049a08dc3bb87810606073c0258085810a01a41b989ea839f10d404a87870642073c05483a10e1205bc08d89570f16179c1fc86790061073e1df877f104e0dec45c89f30cce046c40a890d0f160cf43b340a380521de41e7877f07a21e041da809513ea020e1bd8963121a20cc3c583eb067a05ba014c0290f02020c3c181ed0792028c434820c814708e43c1801b0f0e0e7c43081cf086a1a943c581f7014507b63c3802901061e0c26a8307003608e451483d30b01029e33c83bc810700a43c08307012a0c0406f877f01521c244ab85e3109607b400d80a50d4a00a43c087870cbe1e142bd84cd0eee11dc1ce84ad046e05bc21a85310b661e2a014c0830efe00a40fc87828107020c3c340298f0e00a43bf8083879a09340414029849a1c9c3c3838b02ae0c1c3cd81d480371e1c013801b0052029c3c082030ef207f43c184d5092a11bc106c785049a197c393420387a213744f041fd814e1e04055877f0f0e01dc3bc81f9812a037e1e382db06f6274402281ec814f025405580a70efe1c241fb80de839f1e1c3c188a709aa126209cc229111d0486113826f039e024409c86a4811f0fd42c2843506f600e42e58539054a0a8c090866f0cce176c3108815137a027c04741f782361a320fac9490eb507b6126872683af07045364013849a1c9c009886903ad020e39380830eee075e3bc81d58cbe1e120e0c149123205820d2c65f0ef1067e1b98552831709f405480f4830f1bd42f7417d813a255a009c3cf00260bd447340a381461c220bdc5950b5905e619683370a5905be2d885ad0b261f320b4c4c113a904e6051813882c7029448c41618f061d0c0a8872682bb05b40af82d2829b23240af816d05a103ee07d80b6828b107436c413984ea08bc0e0413785e20a5a079c6a90fa901fe079807f01dd04ce2f280b681bf037c4ab4125902a048e04e8712823f0d44444411d885e272a08cc88d0a3e2242080c305001e0aaa07cc36f042605ea047c5bf13b6023c2ec40df8cb620ca058c50f0eb102460538a2e811f04e4121408984461e4a043c5130b5501f62cb80de808f011c11084891412121203cc597144d01ae428849280cb0b9c035404787e226a201ec4d70ffd005e0048299002e00e43f64017807a00240b78016807b002400b82730ede0a2c3cf871e80630efc42440178012005c08f87ec802f00240188017007a1ffc03283cb06e2135c4c488ad008e141c17f4065879615cc23882ff1009011e4028303070e27a4464403d8012200c3fa8031002e0f2c2c280470eb20a6401e873d02c2244438f811914060ad427d87ff0c5a0dc4270820d109624a42a740478012200c01880170796222c35a884b053229c4334810f02321ffc217871f06e207b200bc0090fc6005c14c82af008e1d640a2824e808f005c00488030fc6011c3b788fb008e1dbc10e8299118601f430c8368808f002414c81a50e3e00c43ff84d70b0a0abc1138271049e059411e8095128211cc07b849509f60b5c2d086bb0cba21c2021c0f713d20bbc353403f87760dec330401780121f8c00b87f4807b00241a140178012200c0048299034a0eec3e986fb007a061400b815d0ede08741b489cb103e10fc3168064802f0a6400487d30df6222c00b86b5103e0ac40c5849d048900f6004894280730efc21a81628013093401c8009007d004e1e784db006500260048013007a00c436d85650b5616b4284811f03ad00fe08f87ea8013004c16e8039007a0ce4004843505322524101876f03f2165419988770e9d00e6009803d006200e41e8841113da15bc2c885930d220e8c1728824807300c4041833280670bac190831d010e012c00e801b13b1004e018803f0c0200c401f83cf002600f4181803301f205e401c81330fcd00e614c811f0dda1e543f4806f0c32207c30d88290c5a1b241d981371179004e018803f079e011c2bd84d300262324237823903d600e41944013808e126c01f8043006201dc400849b006201dc1e7803d0f421fcc14c8a4f0eae022403c871d070e227c0e7801281130a6408c82b5140618b4317850109fa207c1588829048a0fcc4f74047806200f403b803f079e0e2c18180470067136c1758321063a00cc0438a730156012a023c8010e761114023876f05321e843e781690fe5011e2c287f90fe60b2c0bb82990eae0914092881f061a1c7201fc0890b0a00243998299011e26dc19c8435007d00f61268091007a09cc144828b0ede011c10c87348123093401e80f90202024408f803105d60f3c26d803d0e6a1fac49b80b10ea20fac0fc8299056618b4317881f105222bc1204101807a002408f87da812300f404880f9823e1fba048c03d01220e2c0bc81330f2a1f0c3f38299149e1d44137876f043a03e41b44091807a02242c280090fba1f6c399834b05321d3c08e82870e29022600487e4807b023c018803d0c0209340448273051201dc3b787f90e761c740488756807b023c018803d046a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a415482c486ab0c040b7434f802e0d3c3bf4353825604c4039434f84961f8a01ec03d132509b613686a8810f09fc01e8086869701a4057430b89c20c2a03fc599019a01fa1a1c2b9060b04c40958304867f0c4442a433d870a0b7440240df83c2037a093c131042e0b1203ac137001e032c2058a48802701d40934009807a0024009824b00790ce60048012807b00f414ac0170f1101ee14a807a811f0a540474047852a011a176c29505d90cd614a874086670a5436e4127852a049a198c295130d0c9e14a832685170a542e441db852a192a0e8c2950b8d059615a82e2807b00f40e8833302ca052439e81db040e04543ff41db8b2a1dbc150821d03b500f601e81d184fe0ccc0af81d10b2616442b6849105160cc400743338b2615b4149827f0496233c251849706630d1c2d8432b909624fa01ec03d0f750ca600b87428643067414c809f05d607b4190831d02ca05b45124315833a0514456430d855616c2185c2b90aa90a5614a824b0fa5041e17282e3020e04c4182c073044a07942a94137865a04da181c44507a904d6222813485ff111421442fd888a109217cc445084502be22280ae85eb1114213410988c60422177c46102110b9e22f810885cb116c08442e388ca0422098c131021104ae095810885c3101c08442df880a042216ec40302110b5622a810885a7114408442cf88ae0422166c45302110b2e22c8108858f0dd408442b986e2042215bc44102110ad61b681088567103c08442b1882e0422155c41502110a7e209810885371044084412f825e042214cc3cb02110a5e0f088c6852b005c3bd4293802e0062111c319062a0e9a10cc0ab056d01fe03f822301dd07760ee87c082af05142bc409f813e029410c41098212005c3c0410984961fb2044c59102ae078427c407b811201ea01bc22104bd003600681ab006e04220fbc43503ed0a460dc852682bb092c3ff40f381e605720c3c0f3030d0a2e07982f8822703cc089421981e6086213ac0f3140d09ce079876a84e303cc374426181e61d3212bc0f3059d093e07982d4849b03cc19a423b81e60b4a11ac0f3065508960798646844703cc398422181e61bd2039c0f300e505360ee8180813f053404f41198232027a10fc8c5013d0866194809e8307060c04f41eb83d6027a109c4df013d083625b809e84070a4c04f41fd9122027a0fcc773013d07d647e809e83db232404f41e58a7a027a0f0c53b013d075e23b809e83ab12ac04f41cf894a027a0e0c4d1013d069624d84e2833b132404f4199899e027a0cbc4b1013d0656257809e82fb12cc04f416f895a027a0b0c4a9013d055e23a809e828b11bc04f41218936150208ac4c5013d03f624d857c81e71bf400b824b0dc1037e283854a817f037405b40a78506288a04fc0a7013d02f6115886c814f092c3fd40a3822202ca04fc0170f09021634188290aad006e00d898c8107255407985910afd01ee2c78255116e02f405f819c80ef277c482401d82d2006e281880880331e24009c7870036093439380850ef20114009801d0efe0c041e0865f0f0a15ec266835f0f0210d44a4875b00ee070400c407786be1e04266857b0242246438481eb023615b405b82cd0bce029c3c540198e4e1e1c32f8785118a25243ad82270f061b843bd87750e86006438481ff04e207ac40e856d0ae611dc17c803907520a3c0a24019886a0f042608045023620f405b81fb0bc617a440f86650b9a27dc1d78195054a15741c180190db900760098783049a1c9c0428779008a1e1c00e87810106028c0b084cd00ee1e1200ec24d0e4e02143bc801d03a901de23482db098211e444c401d8f0e055c1268727010a1de4009878305b60f1c260804500361b7c3bd87750af61334462837b01be027404f80990e1201dc3c5801d0eb607041138271047a07ac233848907221a042e986050cca02dc0ca8199117203f403d86dc803b16141bd821d05420da451689cb0c3211ac236843b102a203c1fd838c8027093439380850f0e1354009801d0f0a29941e68781060207940fa409189ae1d9a042c78709ba004c00e83cf07a21e143bf87810af626fc33785d302fa206c3c38077118a14ec18c88c681070e2c2228083060e1e1c1e9865f002613343c240838f0e1de426e801d0f0a020c149878281071e1c3bc84dd010a20541bd89630e1200743c283c5088a0e2c00d86e10dbe1dec3ba89bf0cde199404182870ba6188433a809f013204e451c816f047a024435281970eb6137c064811500ee29ac1f5810f071a0b7c0d282430cd609120d2c099013e0f140b986dd0b7e10dc32a83530895065e10e87d9066105be3bd87750436089c12082430eb60a7c36e40a387161114009830707a5021633389be803b00740d240778e120cf44a2816e803b007400983cf07a21dfc3c0807701461c24042881a81470dec0be89690bc902164a2897280ef126c3c3852f0f1626442c987cd06d6078200ec17700261e1c00e85910b2e13c427a878b0eb61534150824703e2187430d85cd0d9200a43bc83d1120a1e02014c4bf032d00760098787003a14242d585a9051606941e783d1142900763c580130cbe1de41e783d10efe14bc3c040138f0e004c3bc87770419004e3c380770f0e1b7c3bd87750f02007412687770b021c9c3c283030ad210d40bb83bf0642) (ReplayFast.packedGroup 6 0x222428d85310b32035440182630b0a070c2da816312321b343f18095005a174c1e28670801700043fa84c10f761ffc0c784b902ee05c40c280510015016615080768017005c3c4800b0e3e03fc13f8059100503fe03a80598fea161400b878907221f8c0fb83428017005c3c4827d00ea16740dc800b0b3a06e43fa80170f12016407f876f05420da403b861f025e0ca4173864f12b21f8a07fc27d044e00dc131821706e604b42aa80f102f213cc08f4059802e1e2413e80bb00fe1dbc11380c5044a033402c827303ca06bc4794059818a0894113827d01b20b1402c8259067608e40eb814680b30314112822704fa03d402c81e1035e154c040807280ff161410e82a106d205fc12a405984fa089c03f80c5111208941b583510aa9002e00b878904fa15b42b8856502fa06540fc82fb03ca09cc07f80ef047a03d41f3881d0046166c444823500b2002a07fc095015206443f1407592aa200a028c0010fea13043dd87ff002e1e2425c817700a21c7c13e8075100621cc061c5910d5101d63fa81710a06030c14782a100ea1dba072c435077e26e4298836e80eb089c2c280170f1209f41f580750b3e1ad442580e504be1b8c2b681950a6226e2072c0e3018a0e8a061c3eb01860236046876e8187005c3c4803900eb089c13e82e1056201d444484f103c206bc072408d8fea040c51a407585720b84158854b00a70784444405187d600043fa87a5031a062401780530ede0a8402888030a060e3451a405180a61dbc2c782a10ffe005c3c484b902ee05c413f80830fc601442d5856d0aca128c0be8195061a0bec298843504ee015642285ba80a31ffc029876f0b1e0a8410e87a5031a06240bb8175005e13ec49583d905be01d40d0808d129e06fc02a80510c92254431286c70b7502363d1860e80eb22dc30881bc80a7089c00b878904ce0fac00087f509821eec3ff87a5031e06340c484b900ea1f8c04188030b0a140c2d286c10ba6184c4a781bf037a014c0cd8111076a0efc16e82b3104622242cb825c80eb0fac02bc09d0776273c419404f85be0aac444400180021ffa004c2690b3204bc17080cd01e20dc402b8270800300240bb8145031e12e40b8818500ea0004199876f002e1e2425c81b9009e009c3f18145011a125416b8267044e08f404a837b07762742046c1b904ce09e2013c145067a0b741c2808d05e6125401383a8811b0b74196830104d6065c03181e50a8a150c1a982ef056e01341af404f8372099c13c836c80031e8c150821d00ea04642c2800907b20cb40bb814508f61e940c68189097200bc2f1860f106e01ec1b486190c36189436488b704aa068405d8001009e06fc27d850501ee0db40ed89e90cda0e24261830700d60b74089404f8542005c3c487a500a2013c097871e800304642c2821d054205dc0a284b9106e01ec12a80bb116e068403a800907b2005c3c4818d031205cc0ba802f000206fc02782cb060900061da85850f4a12e427d82ed0a0a0db42f8864913d216ec04680ff0186000408b828a809f0a8400b87890f4a013c028871f04fa0b8407840758232161400483d9066e0cb40bb8145002e1e243d2818d031212e40ba8171005e20dc03d82fd0ede0ec438f827d00ea0cac30786b5037a06fc2d3819b009e0fac1fa87e303160af416181ef04e501d638f8145097220dc03d847b0f4a13ec27f850501ee07f41b681db067600ac4f4866d00ea265c26143b1854216141fc83b109fe141432485b50d9a18841b443b18542169c1c6c6b50d82188c3098051037d0bf60a28267044e1acc4f4836d092a08f427d82d7012a271c3f180a903da1c7c3dd85ed07f2286c2f24119802e1e2425c88030efa1ffa004c4b902ee05c400487ff007b051444288ad071900261d887e30a5e0ec400b8789097205dc40180090ffe00f43b3811905f90ec60bb83b1028a005c3c484b90ffe22141d98889085a0ad418281fd068e0ede1eb82e28767051419780df057201aa1d8c4b902ee05c43ff8321110a0e360fe82f103c208ba168c011000e003c168419187760642199c83700f5093e0eb824e830700240c1433186660914198824286cf13041e382db102a1a0c478838c8593011426083c705b60d9c189863f102a1a0c47882c8871b0b241c642fd850a0bf21d6c21100f50eae134807a8663276c198437f850601ea1b2c81f0cca0d94121434386860e0219ec29906790d161d486e7068a08f21adc145092a125c08a852a84d709ac1ad40f381e608f20f7c1e503dd0b262ae837f0592011a1d1c22505890e6e16382ee865304bc14f838080f70ca4125875880a3014c028821d00f50e5e124873c83ef0efc0fb43918776140c4714383885e042211dc2c7011506c61c3823a81cb0924113826b01ca0c0415c854b0aa60aec2f740e5844e065c3e081810362039411e42e785de0b9c15c83d687030a641bec2b905c50de6086844286b70a7c097835b044a03141bc435b853e04bc1ad82c504420b1c1778443019a0de605480ee86ef0c1417740d381a6096a1bac2b90a950dc6077802101e10dbe0b8899b032d0db60a2849286cb15841d740138166004c05a420b82a2082c4c6422f8602065a088c0b5012e02dc0888332822f026c08b40cf845e00dc067807284e309c401b435f811601ca12ec22104b90d76163855286b7)) (q (ReplayFast.packedGroup 6 0xa61e38028802725bc009418b8776238a0bdc0fb02f501d607d807481e715dc079413b81f62552006c22d001900be0a2802e81bf045406f402d81f600b2089c1b104e903de07d88a480cb135c0324099844e026206ec0fb1109034607d813a810f03ec04340898a120222055c0fb1255018e07d87ba805703ec37d402581f61e9200fc0fb1005005639e82d70432005400280ab003e00ac01282f30fea083c0688063060a154c177808b03ca078403982b7111103463fa81ef10060fac16e888903c2153427d88a502a212343438a3480c70d8c3dd873d03de200c08983b50596062c022815b062618f4322863f103e174c4148369016e02d43b780dd146a06b200ac2190e7a07bc40189c105ee018c1ab839f074203dc0af81070a860052031c21905ee270439e81ef1006018c06889e880c706fc0a28493067e08f402682c105ba09f4031801503ca150c177808b056e01ca068c145091e15342aa81d903ca0b1c16e887500e60b4c068830103b9086615a8348842b13ec28185ab100504de197813683470cf414c82eb0572135c4c488bf05a204dc2b981a2814f15dc0534213874a23b405342118ae208f207ac0f502b5074e0f281e9032d05ee1338227100605ec0e9892f125507fe1238245125a1dba0fec1b50edd044629788028137221418a4097877e219201cc37311a100c61fc8435077e00c401c83bd0136025c15286750cfe207c2e9811083bb0fa42b281ea83b307f41b680fb05e200f40f081dd0a99009e0f081dd03b21f0200ac145060205bc0cb856502e2051424a82f301f622143dd8185042201341e08045002a1dbc12387a700fe187c04a85eb047a02dc13e80db02b500560a2849505e6008428a81ff004e099c0318141002a097411281310475084621a82510ede07fc133815b047a0fe404a8030841f03ec3dd84c10fe9081e206815a83b7102c0ad41a385662332060c25304aa068c06081da83df07bc2c982df11960a4a102c2e305de0ed421788b8840707942a641ef81f607bc14a41fb842a0c2a0f7c1ef03f314242c8880a83df03ec495888904fe0c32054c0a902b5027e2f0815a8067027c01940d5863a0c8c06a895c83cf221c00b872683b70c9c3054147828e056a0b1c29f02b504be14c805106f90416097815a80ef041403b415b81f61c7a005c353001502661c2815a80f7093c0b74029808a0264014407782c601dc2d580170b2203ec3c4807b0945020e07d808283b30d2c2a741d182a2140c04240478d0620544788099008d05ae055816b0aea06da0e6c22b014a06da0e5c7250a71054e2c782a102a506e636880a7075100c608d803113ae255a0a7c0ab029e23820adc56f02b6071400681b0814f04e411e814f0361023e2c880a680f7023c03d400b801601ea02bc05700f5009e0dc8026839306e41ad416b82d601ea082c10500f5071610c807a801b003403d40a7814e01ea0e1c21300f506fe101807a82f306e40bc41bd8372207209cc13900f501e603c807a827704ec03d407180e201ea0dbc8ff00f504fe0dc813e836b06e435941b384c201ea0d7c89700f506b648c807a8357071403d41a7834e01ea0d4c20500f5018e0dc8062834306b403d419b837214b202dc05b00f506460d5807a80c306e4030418f837206d20c6c1b9036506260e6807a80bb017403d417f839601ea0bac50b00f5059e28e807a82c7146c03d415b84de01ea0aac15b00f5053e0b3807a8297083c03d4147850201ea08fc28700f5046613d807a822f1ffc07dc24b067101be40a8683071e15744b640418082263a014c177008a081c014814b029e01bc0fd81f30b8603ec0e8411194720cc204cc0990169040e0ec807a81ff06a403d40f9839201ea072c2b909ae155206ac2e902a900ce26b803281a708a451e408f8a4a0a0c10881e712a501de144807a80a30ae40cc8304805f05b40ce88de8043145c03d40158552034a005c21104d20b12004c65b00150006000824b0011002e1dd80b480130ce4000c0010fea1ffc005807b09821eec0c784b902ee05c40c28009002a000c3b7858f0542087400b878904f60844120861b0d9200840cb85310b7610bc21a82b9060a042416282ef053224cc4fd804b063d0086120861b0d92005c3c4827b04220bec03b87e3010602941c3880304460c5c482855505660b74449401582ee12e40c780010fea1ffc26087bb001600243b782a1043a01ec00b878904f608443d28171027600bc2ba856b045227040be8195002a0bec0f281b7048201dc02d8021004a187c3f1871f122617ac1da829914720442017c13b0ede0a8400b8789005e1a9c1278147034e014203bc37b04820eec41040518ede005c3c4827b042208f404a87a7076a0efc15c835302120b1408682ac805f1dbc10e827b0482187c2f58005047a02541ab80b507761f8a004c07b002e1e243d28171005e089c028813b0012015c10c87e3011e041440140578d4e093c48e40098426084415c83050aaa146c28e88031112002438f80570fc60b741c0405180f6005c3c48227042609ec10880510572155428d851d100622242cc80d50012098c38f81c302c61f8c02bc3fd00ad014603d80170f1209ec1088051058a043c21a83bf016e178c332884b075e1564072405180f6005c3c48227042609ec108828f04420dcc07c85550aa6) (ReplayFast.packedGroup 6 0x47c0b18212809706ec07a403f819203ba004c0fb052a00a4004800780f601a400383eb03de03ec16e81a30e7a007c07b858500361fd2014c00707d607bc07d8029069e0b741cb80fb100603ec2c280dd0fea1eec07b8469003900a600384fb07d607bc07d8035007e0084025824910061e9437d80dd0f761cf4111809d107e18642f285fd0051012e00380fb1482060a01fc035000e13ec1f581ef01f6200c3fa87bb10de0b6c34485cf0726027411180f704160e5a01ac0fb08b900ce07d88030f4a1bec39e87f50f760d9c16d8045061d003e07d80c2800f002403e84f302ea13c428380070ad60924019819901f6003c01a4033800e15ac03e81750a0e01ec07d8033032e0c0415c80510532154c0848225021a042c13280358e7a07bc07d88030ede0fac07d80350002091c3fa8619105228d201ac21d054203ec3fa8235129900ce03d834d03aa00d40a681810aa6074c16782cd057200cc162403583aa15ac03e84f309e2141c03d8005027a00d401f82cd073a154c15f823c807f15a42b580fb1182025400780fb007e079a01ac2dd05720a64411804b0645001e03e84ef09e20b7403d834d00da02240ca830100d20a640038823000a01541cc804b0069001e0a68006811301b40cc830080db01f427984ef02ea13c428380fb043e083425c85470332070403681810452003c0f3803f02c607bc07d88030ede022406d807e80db05c41f581ef01f601b42bc821b04861864401873d03a21fd2036c2dd00da110c1ca8109021e02260f780fb10061cf43fa87bb078208d4022813280fb0d3416e809080f70d3407d84ed00f60b74444407b80120a4a034c4e1057221aa024c1210aa500d615c8199064900261a7804904ce089c0048337146e17bc0c3835305520b1c2218035021101260f7804909f6019e07d802e80930d3407d8223009205d44444049869a0fac0f780fb04462224283808d100500ee0348067055a049a01ac0fb07ae0b3416a834d03de099c1138009066e13b42f7818700fa10ac15d80e70aa60c6c0454009869a099c11381ef01f622241ef83e307ca0f8416e8223125e098c01b834f054e0aec15e82a9058e042401a83d7001201ec0028049031e06ac045400981f606d404981ab012a022c01d88030012048a03dc24d015a0644069819a801f099c1a6825d04c6019c163813107ca110c3628109047a0f5c0b180d7001e141c0de817480b315942b581cf02c2050412e821706b900ce2b4801101f60774019842b046e00543b1403f8f761dbc1e0887a8067077427d82dd069e00be01f8802800f154c2a68011000e0f8401782b9059e00cc16281190462055c0bc403383d206040eb8354805f00cc00383e10aa600bc057806900aa0602017c01102b607742a68141033e01ec162805901d205e40a280d3005e26ec126407b82e208844a3876e80b303ec008815b03ba153427d83eb02e20b1407580f90466200c0ff85850a6d00ce00383e1066e154c2a6801103b60b7402a818100d201b40f480af0066066c08c8088806700cc0f68145063207aa003c5530282004404f818100da07a400381dd045a0ae411881010602087a003c0110aa603542a682c5059e08b4071825b006a02f402c800705a201ea02cc0fb0a0e05d440187f500b21dba06ac42b05f2077416782c4813f154c00881d7045204f40b7809f05720c02061c7a50df61fd43dd82c90e79027e11682f903ba027a048c0fb111101d61048202802309fc03a82fb0022164c07d808303de0d3c46583eb040e027421a89c30ebd01d600885930b5a081c2d5808300ea02440cc81ef01f60c0c06a83730a86065c12480c3000a20e2061c075033207bc0c0814d00d201b40e9808981b20b1202ac1d70285004603a81990022022402a80c3001e0dac28c87c904a207940c085ab0ada15940be40558022022403a81990186003c1b585190a96292c2c1859500a900460c680c3149600420c6c1d700ea06642b285830b2a1644008836b0a3200e40d682510a96015418f81eb038e084202ac531010607bc07d80548113020c03a819903de03ec0d880890186001c1b585190a9614c4525856d0aca160c2ca817d00ab0bec3f1876f086a09dc1508054811306640fc836b000e16440f08509011209b42a681e3031a0eb20fcc199052e001c28c8251029a15520d8c0fb0d4d01d603a827f010501d603a818381f60e5a03ac0630362164c0c1834f00ea02740fc40758b3a0864103807483f307bc1a783f703de03ec3fa827f00ee054410a887c80df01dc465880b07d613ec03741b183f203ec444834f04fe03ec0c181ef0a32240c0d880630fea09441e1873c84a3070432641b1843206c42d8419f8332067a127c78703de1e2a11dc19906e902d61e080b4846b0fac0e84135819201e206cc0d9026908b606c82fe815b0364056415b81b20bd202fc0d900bd035e06c80d681db03b40ad40f181e2056a077c0ef02b5047e08f815a84570ac40ad422385c2056a094c12902b503ae075815a80b7016c0ad40e981d2056a096c12d02b50866142815a83bb09f40ad40a18142056a02ec05d02b5076620e815a836310840ad40cd819a056a071c0e302b5039e073815a818f031c0ad40c5818a056a070c0e102b5032e065815a819303240ad41ad8b5616c41f18591068e003c003801104ad))) (q (q (ReplayFast.packedGroup 6 0x3e010800080170bac000400790060a4c1cb8001000e161400782670ede002c19080290f75003e00381850016003c000835702be0c840a287ff022a0cfc0fa849505ba0e141cf80150a92041a007c00106421eec2c2818501a6003c00980110ffd004e00082dd070a0ea4179802903fa1a9a008c001022a00f406e80750301003e00080d3039a06dc353816b14860b74058400780020774054800702c6041407780bb00fe1dbc11380c914c1001e05481850ffe0d640008115028a04dc0df8227047a27a40da803d0136222406e80268003009407d801101f60a4c1cb80070002002e37d803080030a4c003800b0002051c07d87ff001e0d64096812900e602a40a382bd027203ec0e2801301fe1a9c07b80cb04b5003e000800706b202a403d813901f60714113800f0d4e076c09a88888027051c094812d0366088403980ff01860622005c34f01f6002c008c803000201dc3ff400d80221ffa005c52f000f002c1a780fb002e006400e81050002051c0038227005a003c11582231112165c0d0800d026a01e405f80d101ce03e2007c0f501de017402d80c9019a222400686a6800f005c00c801d020a1dbc150821d0ffe004c00480070572047417740078ffe004c00480070036002c00b8019003a041401a83b706c6003a009c76f000e005c00c800101120eb401182b90026155434b81990c420802011c017003200740828001075a001c0c2801b006a003c1b185510aaa008c0d2822b0446014a011c00b076d003e3dd804501120b6c10781850df61e94007831307f6191431f85d3008d007607d809d0036007408b800900460ae41dd81230cb2198c33285d30a7202cc217810f05dd007600e801b019e00ac00b801900020eac0448117075a008c15c80130aa2155434784b903321a0c2348487029205fc07f81a10241008e04e86fb0f4a033c0c2801b07fa1674044800f006a083c3dd80330612008a015c09d07fa005c00c8001011213ec3ff83ad00561eec00981250d1d00ae04486fb0f4a0114011c3670bca02d200ec76f0036163c0c5876f0036033c04484fd0a0203ec3d2801d0cb2048a00ec21d0542163c000881f0c460a7412381730181006e00b8019000203ec08c8803011e013c0d74013857215442aa853103be0662005c293003a002c000801b01f604643ff83ad00260ae401d82dd056600242a8802309ee222200dc00b0532033c0008089075603ec04c87ff075a004c15c82dd0566002435f85511112040c25c81990a6213dc1ab846903be05fc1d3868f02920b5c536400b8036161406780fb003a1eec005876f00530a8410e804507821e9c12086190c3e18942f5825501b602da005c00101f6046400e87ff075a033c0c2800b05ba0acc01488890342070c0158022801700040e28227013203ec08c87ff075a1eec0678185001602941ab82390206197c07b80570b32016402a401b800203ec401837f0035002e0008119037206ec05383ad019e061411381c5068a013417b8189068203fc1a9800b01160882015c2c7034a1552006c597001900760008119020a012a00dc29b035d004e08c8299029e01a41d6838102260d4c0988155034e03e40bf816700bd001e0c182948003045c0038063052609240f3806f041e009401580010112140c2c28151003a0f0402280ad00361cac02080130aba11ac0f98192803b0ffc16c89310b49006e0228169003a1a2c2e9809e802719bc33385d3013e0212000c0fb00261f8c0038001052601bc08281dd02c602a407a80ef037602ec36883a900fe15bc1c2876f018a088415480828027001c031806f0b0a022428180bd011200040378293000e018c1c5803505b603ec28181050492079c0a8820f008a123434086890cca190c18983630a720f5c1c1400780020a4c07d80130fc60a640038051025e024405782dd00a5001e0378001052603ec00987e3000e079c14c82b90b0a0224281859d00360fac1c082e50256089422181790aa214c44094069820a058c1c0401381f601bc04485030b3a00bc00082b9052601bc044810503ba09240f3807d03320eec0368377085e14e433786670ba6188434183690ede004c049824080270414157828f05460a94034808d002501b600080fb00de1674036822b0446014c11d407d8112054400082b9052601bc281859d1026245429881f10aa20b1403e817906f1020e221839a800f00040f782b903f6001c14c817907020b94095844280df000400b824f003e07bc0ae4001802e00640ae806f0112140c06788bd01121ad435d86650d0a00044ea855d012d000600083bf086a0d92037c0fb004a005c00c801f04fe020c1e280ab0236033c0448011097a09fc055809d01f605dc0a9876f02f61654147821500de220430c85e503e608fc05c80a30669033e00b8183003102ae09d80fb0156164429140838ffe020c3f140c5858a097c06282248187038412d40bf828e052c0d981a9018a033c05f80ec815716ac09d8207015502fe02d86a6817b02741fe83c705b62712057c2b302c902b602285fd0c0607442f5809f816a0f0405f4093848a157c00089d481230ae40cc823b0012041a046c09501dd022607d87f480fb0bbc004855080d3031408283a2809702a4034816303720a64025407b83b2017407a4023831205fc011805e80db002414840698152) (ReplayFast.packedGroup 4 0x140f787fe800b0a5400c8013065a001c3f18019006a1ffc015802709f6019c00687ff003200d419680070056009c0048011052a006c01e810503ba0edc01d85490a860b14117832d03d20604002804e80330064019801b0ede0a8410e8803052a001c3f1800d0ffe0ae44e58241085e18641bb88150246088a00dc29500360084009c00d000e00d43ff802b0096009c0098075056a0d1c1a983b68043006c00cc00d006a00643ff401b852a099c00d87ff044e001c01a802b002200840da801c803700cc14a801b04ce001c3f180350ffe00440da802f09f6009200dc599066e0cb41338227000e1f8c00681050446006c06680f101de00dc09f80950102010c16b82ef085e072c438403d84920a5200cc2b9007a0064444402d814200fa007c2b9075a003c2aa400d801a014200dc02d0035014640180070a5e1f8a027c06100e6031c078400781f61e94003800d801a0a52003c0fb000d00060328000809b068c000404b81ba0002023c0e5000101160798000808707240004041810e000201ec0df000100d60a28000806706740004031913a0002015c115000100a60ac8000804f01ac000402580860002011c311000100861468000803b27a4000401b80e2000200cc42d0001005e0b68000802b135c000401389220002008c3330001)) (q (ReplayFast.packedGroup 3 0x42003c003009a1ffa001c01f03ee000607d87ff000e200c002800d00021dbc10e8015072e003c3f181dd020a161401d82010542186430f86250c9e095405d80110456002401280030142002a008c2b90409000600a81dd020a000400b801d047200b406480ed0456002401c8060801f0a640b180a9006100363ff8015001d002e03080ec800f04440034001800a089c00a81dd004600044448599019a097c01b82a705760dcc02440078fc6001400581dd0152001c1d483eb03b2076c1b08889072e05dc006876f0b1608744d88242801b00140ee80a9000e089c07e8028800f0e1c0224005800a0ce41258005801a) (q (ReplayFast.packedGroup 1 0x197c002400180c6092c00080410ffd00061258803000a001c3f180030002045c15c8015005e048c27d8659008e152c332820906a6048419783370856) (ReplayFast.packedGroup 0 0x14980010306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h30 h43 h56 h58 h60 h63 h64 h90 h92 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4163 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1205 u56 56),Z2351,Z3512⟩,⟨(R u71 Z364 71),Z1540,Z2553,Z3775⟩,⟨(R u71 Z733 71),(R Z1813 u107 107),Z2770,Z3936⟩,⟨(R Z964 u91 91),(R u57 (R u43 Z2076 43) 57),(R (R Z3099 u122 122) u128 128),Z4072⟩⟩,⟨⟨(R u65 Z66 65),(R u57 (R u27 Z1251 27) 57),Z2375,Z3579⟩,⟨(R u90 Z472 90),(R u63 (R u27 Z1566 27) 63),(R Z2616 u59 59),Z3830⟩,⟨(R u12 Z776 12),Z1868,Z2797,Z3978⟩,⟨Z1032,Z2161,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4095 u56 56)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2412,Z3656⟩,⟨Z609,(R u92 Z1644 92),Z2663,Z3879⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R Z2858 u127 127),Z4001⟩,⟨Z1108,(R u43 (R u12 Z2232 12) 43),Z3321,Z4115⟩⟩,⟨⟨(R Z296 u69 69),Z1497,(R Z2485 u128 128),Z3713⟩,⟨Z680,Z1732,Z2692,Z3910⟩,⟨(R u90 Z901 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57),Z4053⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),Z3390,(R Z4136 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1217,Z2361,Z3521⟩,⟨(R u71 Z368 71),(R u90 Z1544 90),(R Z2565 u58 58),Z3782⟩,⟨(R u71 Z745 71),Z1825,Z2781,Z3965⟩,⟨Z974,(R u121 Z2109 121),(R u57 Z3111 57),(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u90 Z1270 90) 121),Z2379,Z3594⟩,⟨(R u90 Z485 90),Z1582,Z2638,Z3840⟩,⟨Z787,(R u101 Z1889 101),Z2802,Z3985⟩,⟨Z1051,(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128),Z4099⟩⟩,⟨⟨Z180,(R u92 (R u90 Z1431 90) 92),(R Z2456 u64 64),Z3663⟩,⟨Z631,(R u37 (R u1 Z1672 1) 37),Z2676,Z3883⟩,⟨Z864,(R u101 Z1937 101),Z2901,Z4005⟩,⟨Z1123,(R u12 Z2241 12),Z3328,Z4121⟩⟩,⟨⟨(R u71 Z321 71),Z1528,(R u57 Z2490 57),Z3719⟩,⟨Z691,Z1751,(R u37 Z2712 37),Z3920⟩,⟨(R u90 Z908 90),(R Z2034 u56 56),(R u121 Z2937 121),Z4058⟩,⟨(R u71 Z1172 71),Z2325,Z3436,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1223,Z2367,Z3531⟩,⟨(R u65 Z418 65),(R u27 Z1554 27),(R Z2588 u122 122),Z3787⟩,⟨(R u12 Z759 12),Z1843,Z2788,Z3969⟩,⟨Z989,(R Z2141 u58 58),(R u121 Z3136 121),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 (R u90 Z1315 90) 92),(R u43 Z2383 43),Z3616⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R Z1627 u28 28) u30 30),Z2643,Z3866⟩,⟨Z804,(R u101 Z1895 101),Z2806,Z3989⟩,⟨Z1067,(R (R u43 (R Z2194 u11 11) 43) u59 59),(R (R Z3210 u122 122) u128 128),Z4105⟩⟩,⟨⟨Z261,Z1447,Z2466,Z3670⟩,⟨Z638,(R u101 (R u65 Z1698 65) 101),Z2680,Z3898⟩,⟨Z877,(R u101 Z1941 101),(R Z2909 u128 128),Z4010⟩,⟨Z1128,Z2266,Z3338,(R Z4125 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R u90 Z1532 90),(R u121 Z2519 121),Z3746⟩,⟨Z702,Z1755,(R u101 Z2734 101),Z3928⟩,⟨Z917,Z2054,(R u121 Z2941 121),(R Z4062 u60 60)⟩,⟨Z1182,Z2335,Z3449,Z4153⟩⟩⟩,⟨⟨⟨Z61,Z1233,Z2371,Z3574⟩,⟨(R u12 Z444 12),(R u63 (R u27 Z1560 27) 63),(R Z2593 u122 122),Z3795⟩,⟨(R u12 Z770 12),Z1849,Z2793,Z3974⟩,⟨(R Z996 u28 28),Z2148,(R u121 Z3150 121),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 (R u90 Z1328 90) 92),(R u63 Z2392 63),Z3632⟩,⟨(R (R u12 Z572 12) u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2647,Z3875⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56),Z3994⟩,⟨Z1076,(R u43 Z2225 43),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4110 u56 56)⟩⟩,⟨⟨Z288,Z1487,Z2479,Z3707⟩,⟨Z652,Z1724,Z2686,Z3902⟩,⟨(R u90 Z892 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),(R Z4014 u60 60)⟩,⟨(R u7 Z1148 7),Z2276,Z3382,Z4129⟩⟩,⟨⟨(R u7 Z341 7),Z1536,(R u121 Z2532 121),Z3760⟩,⟨(R u7 Z707 7),Z1763,Z2748,(R Z3932 u56 56)⟩,⟨(R u27 Z932 27),Z2064,(R (R u121 Z2945 121) u122 122),Z4067⟩,⟨Z1193,Z2345,Z3501,(R Z4158 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1209,Z2356,Z3514⟩,⟨(R u71 Z365 71),Z1541,Z2560,Z3776⟩,⟨(R u71 Z736 71),Z1814,Z2771,Z3960⟩,⟨(R Z968 u91 91),(R u57 (R u43 Z2080 43) 57),Z3105,Z4073⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1253 57),Z2376,Z3589⟩,⟨Z473,(R u63 (R u27 Z1571 27) 63),(R Z2618 u59 59),Z3833⟩,⟨(R u12 Z777 12),Z1869,Z2798,Z3980⟩,⟨(R Z1046 u5 5),(R Z2164 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4096 u56 56)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2434 u107 107) u127 127),Z3658⟩,⟨(R Z621 u5 5),(R u92 Z1649 92),(R (R Z2668 u56 56) u60 60),Z3880⟩,⟨(R u65 Z851 65),(R u101 Z1933 101),Z2888,Z4002⟩,⟨Z1109,Z2234,Z3322,Z4118⟩⟩,⟨⟨(R Z298 u69 69),Z1498,(R Z2486 u128 128),Z3715⟩,⟨Z682,Z1734,Z2697,Z3914⟩,⟨(R u90 Z904 90),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4054⟩,⟨(R u71 Z1167 71),(R u101 Z2310 101),Z3432,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1220,Z2362,Z3524⟩,⟨Z386,(R u90 Z1545 90),(R Z2566 u58 58),Z3783⟩,⟨(R u71 Z746 71),Z1831,Z2783,Z3966⟩,⟨Z976,Z2117,(R u57 Z3112 57),Z4077⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u90 Z1271 90) 121),Z2380,Z3613⟩,⟨(R u90 Z486 90),(R (R Z1604 u91 91) u127 127),Z2640,Z3841⟩,⟨Z794,(R u101 Z1890 101),Z2803,Z3986⟩,⟨Z1054,(R Z2169 u122 122),(R (R Z3206 u122 122) u128 128),Z4100⟩⟩,⟨⟨(R Z188 u76 76),(R u92 (R u90 Z1433 90) 92),Z2457,Z3665⟩,⟨Z632,(R u37 (R u1 Z1677 1) 37),Z2677,Z3885⟩,⟨Z865,(R u101 Z1938 101),(R Z2906 u128 128),Z4006⟩,⟨Z1124,Z2260,Z3333,Z4122⟩⟩,⟨⟨(R u71 Z322 71),Z1529,(R u57 Z2493 57),Z3721⟩,⟨Z693,Z1752,(R u37 Z2716 37),Z3922⟩,⟨Z909,Z2049,(R u121 Z2938 121),Z4059⟩,⟨(R u71 Z1174 71),Z2329,Z3437,(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1224,Z2368,Z3534⟩,⟨Z436,Z1556,(R Z2589 u122 122),Z3789⟩,⟨(R u12 Z764 12),Z1844,Z2790,Z3970⟩,⟨(R Z992 u28 28),(R Z2143 u58 58),(R u121 Z3137 121),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u90 Z1316 90) 92),(R u63 Z2385 63),Z3618⟩,⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2644,Z3868⟩,⟨(R Z805 u76 76),(R u101 Z1896 101),(R u63 Z2817 63),Z3990⟩,⟨(R Z1070 u69 69),(R (R u43 (R Z2195 u11 11) 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4107⟩⟩,⟨⟨Z264,(R Z1469 u30 30),Z2472,Z3689⟩,⟨Z641,(R u101 (R u65 Z1703 65) 101),Z2681,Z3899⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),(R Z2910 u128 128),Z4011⟩,⟨(R u7 Z1135 7),(R (R Z2271 u76 76) u107 107),Z3339,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u90 Z1533 90),(R u121 Z2523 121),Z3756⟩,⟨Z703,Z1758,(R u101 Z2736 101),Z3929⟩,⟨(R u27 Z919 27),Z2056,(R u121 Z2942 121),Z4063⟩,⟨Z1183,Z2339,Z3452,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,Z2372,Z3575⟩,⟨(R u12 Z451 12),(R u63 Z1562 63),Z2594,Z3820⟩,⟨(R u12 Z771 12),Z1864,Z2794,Z3975⟩,⟨Z1023,Z2152,(R Z3155 u127 127),Z4092⟩⟩,⟨⟨Z141,(R u90 Z1331 90),(R u63 (R u43 Z2394 43) 63),Z3645⟩,⟨Z599,(R u92 Z1637 92),Z2650,Z3876⟩,⟨Z833,(R u37 Z1906 37),Z2833,(R Z3995 u56 56)⟩,⟨Z1080,(R u43 (R u12 Z2227 12) 43),(R u63 (R Z3237 u59 59) 63),(R Z4111 u60 60)⟩⟩,⟨⟨Z290,Z1494,(R Z2482 u128 128),Z3708⟩,⟨Z653,Z1726,Z2687,Z3907⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z4050⟩,⟨(R u71 Z1158 71),(R u37 Z2287 37),Z3384,Z4133⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1537 90),Z2541,Z3762⟩,⟨(R u7 Z713 7),Z1765,Z2753,(R Z3933 u60 60)⟩,⟨(R u27 Z935 27),(R u57 (R u43 Z2067 43) 57),(R u121 Z3027 121),Z4068⟩,⟨Z1194,Z2346,Z3508,(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,Z2358,Z3515⟩,⟨(R u71 Z366 71),Z1542,(R Z2562 u58 58),Z3778⟩,⟨(R u71 Z739 71),(R Z1817 u107 107),Z2773,Z3961⟩,⟨Z970,(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63),Z4074⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1254 57),Z2377,Z3591⟩,⟨(R u90 Z476 90),(R u63 (R u27 Z1572 27) 63),Z2629,Z3835⟩,⟨Z778,Z1870,Z2799,Z3983⟩,⟨(R Z1047 u5 5),(R Z2166 u122 122),(R (R Z3183 u30 30) u58 58),(R Z4097 u60 60)⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2435,Z3660⟩,⟨Z628,(R Z1656 u128 128),Z2674,Z3881⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),Z2889,Z4003⟩,⟨Z1112,(R u12 Z2236 12),Z3324,Z4119⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1499,(R Z2487 u128 128),Z3716⟩,⟨Z685,Z1749,(R u37 Z2703 37),Z3915⟩,⟨(R u90 Z905 90),Z2022,(R u121 Z2935 121),Z4055⟩,⟨(R u71 Z1169 71),(R u101 Z2311 101),Z3433,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1221,Z2365,Z3525⟩,⟨Z387,Z1546,(R Z2567 u58 58),Z3784⟩,⟨(R u71 Z751 71),Z1839,Z2784,Z3967⟩,⟨Z977,(R Z2138 u58 58),(R u63 (R u57 Z3116 57) 63),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1279 121),Z2381,Z3614⟩,⟨(R Z488 u76 76),(R (R Z1605 u91 91) u127 127),Z2641,Z3854⟩,⟨Z798,(R u101 Z1891 101),Z2804,Z3987⟩,⟨Z1058,(R (R u43 Z2191 43) u59 59),(R (R Z3207 u122 122) u128 128),Z4103⟩⟩,⟨⟨(R Z191 u76 76),(R u92 (R u90 Z1435 90) 92),(R Z2458 u64 64),Z3666⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),Z2678,Z3886⟩,⟨Z868,(R u101 Z1939 101),(R Z2907 u128 128),Z4007⟩,⟨Z1126,Z2261,Z3335,Z4123⟩⟩,⟨⟨(R u71 Z330 71),Z1530,(R u57 Z2497 57),Z3722⟩,⟨Z699,Z1753,(R u101 Z2729 101),Z3925⟩,⟨(R u90 Z910 90),Z2051,(R u121 Z2939 121),Z4060⟩,⟨(R u71 Z1175 71),Z2330,Z3439,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z1226,Z2369,Z3550⟩,⟨Z440,(R u63 Z1557 63),(R Z2591 u122 122),Z3791⟩,⟨Z768,Z1845,Z2791,Z3971⟩,⟨(R Z994 u28 28),Z2144,(R u121 Z3138 121),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R u90 Z1325 90) 92),(R u63 (R u43 Z2388 43) 63),Z3619⟩,⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2645,Z3873⟩,⟨(R Z806 u76 76),(R u101 Z1898 101),(R u63 Z2821 63),Z3992⟩,⟨(R Z1072 u69 69),Z2223,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4108⟩⟩,⟨⟨Z267,(R Z1470 u30 30),Z2474,Z3690⟩,⟨Z644,(R u101 (R u65 Z1704 65) 101),Z2684,Z3900⟩,⟨Z883,(R u37 (R u7 Z1971 7) 37),(R Z2911 u128 128),Z4012⟩,⟨(R u7 Z1139 7),(R (R Z2272 u76 76) u107 107),Z3341,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z339 7),Z1534,(R u121 Z2525 121),Z3758⟩,⟨Z704,Z1760,(R u101 Z2740 101),Z3930⟩,⟨(R u27 Z922 27),Z2057,(R u121 Z2943 121),Z4065⟩,⟨Z1184,Z2341,Z3469,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1248 27) 57),Z2373,Z3577⟩,⟨(R u12 Z453 12),(R u27 Z1564 27),Z2613,Z3821⟩,⟨Z774,Z1865,Z2795,(R Z3976 u56 56)⟩,⟨Z1025,Z2156,Z3158,Z4093⟩⟩,⟨⟨(R u12 Z155 12),(R (R u90 Z1339 90) u122 122),(R u43 Z2395 43),Z3652⟩,⟨Z602,(R u92 Z1638 92),Z2651,Z3877⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z2839,(R Z3996 u60 60)⟩,⟨(R Z1098 u30 30),(R u43 Z2228 43),Z3318,Z4112⟩⟩,⟨⟨Z293,Z1495,Z2483,Z3710⟩,⟨Z665,Z1728,Z2690,Z3908⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z4051⟩,⟨(R u71 Z1161 71),(R u37 Z2291 37),Z3385,Z4134⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1538 90),Z2542,Z3763⟩,⟨(R u7 Z714 7),(R u43 Z1773 43),Z2758,(R Z3934 u60 60)⟩,⟨Z940,(R u57 Z2070 57),(R (R (R Z3050 u91 91) u107 107) u127 127),Z4069⟩,⟨Z1196,Z2348,Z3509,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1212,Z2359,Z3519⟩,⟨(R u71 Z367 71),(R u90 Z1543 90),(R Z2563 u58 58),Z3780⟩,⟨(R u71 Z740 71),Z1818,Z2780,Z3964⟩,⟨Z971,(R u121 Z2100 121),(R u57 Z3110 57),(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u90 Z1268 90) 121),Z2378,Z3593⟩,⟨(R u90 Z483 90),Z1581,Z2633,Z3837⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z2801,Z3984⟩,⟨Z1050,(R Z2167 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨Z164,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2437,Z3661⟩,⟨Z629,(R u37 (R u1 Z1666 1) 37),Z2675,Z3882⟩,⟨Z859,(R u101 Z1936 101),Z2897,Z4004⟩,⟨Z1121,(R u12 Z2238 12),Z3327,Z4120⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1527 90),Z2488,Z3718⟩,⟨Z687,Z1750,(R u37 Z2710 37),Z3916⟩,⟨(R u90 Z907 90),Z2029,(R u121 Z2936 121),Z4056⟩,⟨(R u71 Z1171 71),(R u101 Z2322 101),Z3434,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2366,Z3527⟩,⟨(R u1 Z392 1),Z1553,Z2586,Z3786⟩,⟨Z758,Z1842,Z2786,Z3968⟩,⟨Z980,(R Z2140 u58 58),(R u63 (R u57 Z3118 57) 63),Z4080⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1280 121),Z2382,Z3615⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z1606,Z2642,Z3861⟩,⟨Z800,(R u101 Z1892 101),Z2805,Z3988⟩,⟨Z1064,(R (R u43 (R Z2193 u11 11) 43) u59 59),(R Z3209 u122 122),Z4104⟩⟩,⟨⟨Z247,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R Z2461 u64 64),Z3668⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),Z2679,Z3897⟩,⟨Z876,(R u101 Z1940 101),Z2908,Z4008⟩,⟨Z1127,Z2263,Z3337,(R Z4124 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1531 90),(R u121 Z2516 121),Z3724⟩,⟨Z701,Z1754,(R u101 Z2732 101),Z3926⟩,⟨Z913,Z2053,(R u121 Z2940 121),(R Z4061 u56 56)⟩,⟨Z1177,Z2332,Z3445,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,Z2370,Z3572⟩,⟨(R u12 Z441 12),(R u27 Z1559 27),(R Z2592 u122 122),Z3792⟩,⟨(R u12 Z769 12),Z1846,Z2792,Z3973⟩,⟨(R Z995 u28 28),Z2145,(R u121 Z3149 121),Z4090⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 (R u90 Z1326 90) 92),(R u43 Z2389 43),Z3620⟩,⟨(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R Z1631 u28 28) u64 64),Z2646,Z3874⟩,⟨(R Z809 u76 76),(R u101 Z1901 101),(R u63 Z2824 63),Z3993⟩,⟨(R Z1075 u69 69),(R u43 Z2224 43),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4109⟩⟩,⟨⟨Z287,(R Z1471 u30 30),Z2476,Z3696⟩,⟨(R Z647 u69 69),Z1712,Z2685,Z3901⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),(R Z4013 u56 56)⟩,⟨(R u7 Z1145 7),(R (R Z2273 u76 76) u107 107),Z3359,Z4128⟩⟩,⟨⟨(R u7 Z340 7),Z1535,(R u121 Z2529 121),Z3759⟩,⟨Z705,Z1761,(R u101 Z2742 101),(R Z3931 u56 56)⟩,⟨(R u27 Z926 27),Z2059,(R u121 Z2944 121),Z4066⟩,⟨Z1187,Z2342,Z3483,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1250 27) 57),Z2374,Z3578⟩,⟨(R u12 Z455 12),(R u27 Z1565 27),(R Z2615 u59 59),Z3825⟩,⟨(R u12 Z775 12),Z1867,Z2796,(R Z3977 u60 60)⟩,⟨Z1028,Z2158,(R (R Z3179 u58 58) u64 64),Z4094⟩⟩,⟨⟨(R u12 Z156 12),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 (R u43 Z2401 43) 63),Z3653⟩,⟨Z605,(R u92 Z1643 92),Z2657,Z3878⟩,⟨(R u65 Z843 65),(R u37 Z1912 37),(R Z2856 u127 127),Z3997⟩,⟨(R Z1102 u30 30),(R u43 (R u12 Z2230 12) 43),Z3319,Z4114⟩⟩,⟨⟨(R Z295 u69 69),Z1496,(R Z2484 u128 128),Z3712⟩,⟨(R Z678 u30 30),Z1729,Z2691,Z3909⟩,⟨(R u90 Z899 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57),Z4052⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3388,Z4135⟩⟩,⟨⟨(R u71 Z362 71),(R u90 Z1539 90),Z2547,Z3764⟩,⟨(R u7 Z720 7),Z1788,Z2762,Z3935⟩,⟨Z947,(R u57 Z2074 57),(R u92 Z3088 92),Z4070⟩,⟨Z1199,Z2349,Z3510,(R (R Z4162 u56 56) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
