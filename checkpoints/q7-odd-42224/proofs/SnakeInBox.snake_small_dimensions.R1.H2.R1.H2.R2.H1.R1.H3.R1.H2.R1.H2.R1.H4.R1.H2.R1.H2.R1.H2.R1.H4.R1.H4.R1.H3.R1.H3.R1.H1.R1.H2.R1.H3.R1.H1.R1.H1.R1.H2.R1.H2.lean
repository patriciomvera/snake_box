import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 5973401625) (lf 2023669)) (node (node (lf 2214731785) (lf 1695830) (lf 2214731785) (lf 2214731785)) (lf 4362592303) (lf 140202833862815) (lf 572024230805094494)) (node (lf 86871888846994) (lf 56630687899719) (lf 9076870068535266164902) (lf 3178789)) (node (lf 56628540137507) (lf 1712335) (lf 139104127639725) (lf 10201653272))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (lf 132503030833321) (lf 6376104027) (lf 16980549861)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 106115691372703) (lf 8302034753247350751392) (lf 141304359002353)) (node (lf 10671579287) (lf 114912455614661) (lf 7047258153) (lf 3309873)) (node (lf 1384489) (lf 132505178579145) (lf 62129856929895) (lf 16912539772))) (node (node (node (lf 110511187435657) (lf 116561118134336) (lf 110511187435657) (lf 110511187435657)) (lf 64874877337622) (lf 68725987057741) (lf 16577781943)) (node (node (lf 47832447049751) (lf 131956697071716) (lf 47832447049751) (lf 47832447049751)) (lf 17248559295) (lf 15772475619) (lf 3195139)) (node (lf 88521357631641) (lf 876635) (lf 1049465172316979368) (lf 3342667)) (node (lf 1400875) (lf 6107586579) (lf 140203773485231) (lf 131951596797976))) (node (node (node (lf 385041) (lf 16107724912) (lf 385041) (lf 385041)) (lf 105565532897432) (lf 139103053717709) (lf 1144052860663447770)) (node (lf 396334361072549896) (lf 1459212463857270853) (lf 1099005867797004484) (lf 3293455)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 9224444023324234498218) (lf 3342687)) (node (lf 4228243499) (lf 1098999269653364932) (lf 132507192074417) (lf 16107405424)))) (node (node (node (node (lf 1335429) (lf 1597612) (lf 1335429) (lf 1335429)) (lf 62125695639569) (lf 5973385241) (lf 2007219)) (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 35738356211743) (lf 1843297) (lf 572022031244836926)) (node (lf 2214846491) (lf 927851487757353094) (lf 7047274597) (lf 3326245)) (node (lf 10847144912193109418018) (lf 1712209) (lf 139104396091597) (lf 12214919222))) (node (node (node (lf 22541666230281) (lf 116560447045686) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607913) (lf 14967087323) (lf 1040503)) (node (node (lf 1812127763) (lf 15033172054) (lf 1812127763) (lf 1812127763)) (lf 140200551833775) (lf 9445746396616225063072) (lf 141304358904001)) (node (lf 14966841503) (lf 128107132035269) (lf 7047028777) (lf 3195205)) (node (lf 468400752277372936) (lf 132506252353737) (lf 69826572574767) (lf 11543969816))) (node (node (node (lf 7379454313395251101828) (lf 126456722931776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 135801968320663) (lf 123709890978005) (lf 8389615707)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 12953460897) (lf 1876069) (lf 3285391)) (node (lf 123705863954585) (lf 1794253) (lf 7449976939) (lf 3227987)) (node (lf 129204227498147) (lf 14698569875) (lf 9372022478413690945710) (lf 1409180))) (node (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 8187789338) (lf 9298167940976811278492) (lf 8389607532)) (node (lf 828750302635278472) (lf 125907840344261) (lf 61029808365607) (lf 3326229)) (node (lf 811043) (lf 15906513101) (lf 68726792478821) (lf 3178861)) (node (lf 7449600047) (lf 52232641372183) (lf 9445818464107210014928) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 14228488276) (lf 1335443) (lf 1335443)) (lf 11216124835161333678096) (lf 5973286937) (lf 2023603)) (node (node (lf 14026940557) (lf 16107823216) (lf 14026940557) (lf 14026940557)) (lf 4228309039) (lf 436900847076180048) (lf 140204578824415)) (node (lf 2080595991) (lf 44535120453641) (lf 62129454243913) (lf 3326247)) (node (lf 100617059377319) (lf 53331750395921) (lf 139104127590573) (lf 1105999))) (node (node (node (lf 1188989885655154697) (lf 126456051843126) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 8855301943827497287824) (lf 14967070875) (lf 8523800679)) (node (node (lf 696339) (lf 16912449622) (lf 696339) (lf 696339)) (lf 1581121) (lf 6778806307) (lf 141304224555201)) (node (lf 53328528793625) (lf 7969930299079227113608) (lf 132506789404873) (lf 3227975)) (node (lf 128105521160359) (lf 8265082710607389065360) (lf 110621361578709332567638062) (lf 109961363914776))) (node (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 9076626847213796245654) (lf 121510733455517) (lf 1040507)) (node (node (lf 711652314142883974) (lf 139654889193596) (lf 711652314142883974) (lf 711652314142883974)) (lf 1630403) (lf 486445941139456068) (lf 3178761)) (node (lf 123705863938201) (lf 1794243) (lf 7449960491) (lf 3244381)) (node (lf 130304007577741) (lf 414379549934633028) (lf 62129722499121) (lf 13423050824))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 16980123805) (lf 53332690001951) (lf 17249050875)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 4353900032388126785574) (lf 3326231)) (node (lf 335907) (lf 15906611405) (lf 68726792429645) (lf 3211631)) (node (lf 11745452199) (lf 4353854988144777674774) (lf 9445818464106941382832) (lf 11274936360)))) (node (node (node (node (lf 13221568645) (lf 15436447846) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 123709622395033) (lf 1859795)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 8523341855) (lf 123710025179345) (lf 9445881521099733975230)) (node (lf 6375596055) (lf 3837283095438648967176) (lf 57731273269289) (lf 3309867)) (node (lf 127005875298467) (lf 62128917192721) (lf 8855504637150434525356) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 1499191) (lf 68725987057755) (lf 7986798647)) (node (node (lf 30238247673875) (lf 131956428636256) (lf 30238247673875) (lf 30238247673875)) (lf 35738289045536) (lf 13060772241828668530722) (lf 1157564759124213952)) (node (lf 53330676293657) (lf 647245) (lf 132506789388457) (lf 3195211)) (node (lf 1044931881915957384) (lf 5839167571) (lf 140203907735783) (lf 10201251864))) (node (node (node (lf 918820095555379332) (lf 1597526) (lf 918820095555379332) (lf 918820095555379332)) (lf 106115288719513) (lf 123709890928797) (lf 16980599019)) (node (lf 1677910025) (lf 46734412161093) (lf 130307766132933) (lf 3162383)) (node (lf 106113677861009) (lf 1679437) (lf 16040943843) (lf 3211615)) (node (lf 3288719399) (lf 9003002018649834406084) (lf 508966138500743216) (lf 1278038))) (node (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 16913006748) (lf 105784551419033653416149022) (lf 9445872513900345131228)) (node (lf 87421711769747) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 3326235)) (node (lf 1368103) (lf 663631) (lf 139104396091627) (lf 3342703)) (node (lf 16040452263) (lf 53332287348809) (lf 1007715) (lf 123156577386536))))) (node (node (node (node (node (lf 17314365458) (lf 139649252048936) (lf 17314365458) (lf 17314365458)) (lf 62126769446959) (lf 53332287332425) (lf 2056437)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 4362592287) (lf 140202699612319) (lf 572024230805094462)) (node (lf 119857371898002) (lf 1468220762757857351) (lf 9076870067985174806694) (lf 3195173)) (node (lf 56628540203047) (lf 1695943) (lf 139104396091621) (lf 1278087))) (node (node (node (lf 1368199) (lf 109963377180726) (lf 1368199) (lf 1368199)) (lf 132504104607917) (lf 6241869907) (lf 16980549845)) (node (node (lf 188435) (lf 131955623329876) (lf 188435) (lf 188435)) (lf 140200686117047) (lf 9445746397716005191840) (lf 141304359002337)) (node (lf 12819095707) (lf 119310502125765) (lf 7584161865) (lf 3326257)) (node (lf 3288670247) (lf 132506252353741) (lf 69826572574827) (lf 17046757502))) (node (node (node (lf 110512261177481) (lf 12885606464) (lf 110512261177481) (lf 110512261177481)) (lf 105015777091735) (lf 68725718556749) (lf 2056315)) (node (node (lf 10256632915856673923090) (lf 138553766936676) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 141300197744817) (lf 15504007331) (lf 3227907)) (node (lf 106113677910173) (lf 1486246157188972620) (lf 1080992019110232232) (lf 3244369)) (node (lf 1342130966160039970) (lf 12470404365078758055954) (lf 140203773452463) (lf 138548666662936))) (node (node (node (lf 647185) (lf 16913031292) (lf 647185) (lf 647185)) (lf 105565532782744) (lf 121510330736797) (lf 2072701)) (node (lf 88520954929289) (lf 1459221259950293061) (lf 1099008066820260036) (lf 3326223)) (node (lf 1335331) (lf 7315497029) (lf 1941613) (lf 3228003)) (node (lf 7449468971) (lf 1098999269854716100) (lf 141303419363505) (lf 16912711804)))) (node (node (node (node (lf 1597573) (lf 13423181896) (lf 1597573) (lf 1597573)) (lf 62126769446929) (lf 6510288969) (lf 2056439)) (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 69823350956087) (lf 53332690051105) (lf 141304358985967)) (node (lf 2214846487) (lf 1035941177349128326) (lf 57731273498697) (lf 3211559)) (node (lf 96218610196643) (lf 53331750395977) (lf 139104396091565) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 12214517814) (lf 40134926016521) (lf 40134926016521)) (lf 132503030800529) (lf 16846135515) (lf 974951)) (node (node (lf 10403111059) (lf 15301640278) (lf 10403111059) (lf 10403111059)) (lf 140200551833759) (lf 1859683) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 128107668906181) (lf 132506789404901) (lf 3227973)) (node (lf 97318121824393) (lf 123709085524113) (lf 69826438324327) (lf 100065759117336))) (node (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 7010591510958326464662) (lf 139103322218715) (lf 1024123)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 17248559281) (lf 7315693667) (lf 3293443)) (node (lf 123708011454623) (lf 1925325) (lf 7315742819) (lf 3277139)) (node (lf 129204361715875) (lf 1744981) (lf 1974385) (lf 12215091254))) (node (node (node (lf 1216014783430770704) (lf 116561655005256) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8187625498) (lf 1826911) (lf 8389607516)) (node (lf 972865490711134344) (lf 125908377215173) (lf 61029808136231) (lf 3211543)) (node (lf 11476983971) (lf 14832738501) (lf 68727060930661) (lf 3195245)) (node (lf 11879702699) (lf 4353854988144777773126) (lf 9445818464107210014896) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 1409110) (lf 1597587) (lf 1597587)) (lf 97318524526761) (lf 123709622493385) (lf 2056419)) (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 4228309023) (lf 436900847076180000) (lf 140203773386943)) (node (lf 4228112411) (lf 44535120437257) (lf 62129454243881) (lf 3162411)) (node (lf 127005338443943) (lf 62128917192777) (lf 130307497500845) (lf 1695879))) (node (node (node (lf 1188989886728896521) (lf 131953610063926) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12282388643) (lf 9224371956933029675162) (lf 8523800663)) (node (node (lf 696345) (lf 17046683734) (lf 696345) (lf 696345)) (lf 35738356162593) (lf 7181492323) (lf 141303419248833)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 132506789404841) (lf 3260743)) (node (lf 128104447402121) (lf 8855378520966094717072) (lf 110621361574202983892762670) (lf 10201194520))) (node (node (node (lf 112711552868493) (lf 1597519) (lf 112711552868493) (lf 112711552868493)) (lf 9076653869361651826838) (lf 139103053766813) (lf 1007723)) (node (lf 819742003734659206) (lf 1728707) (lf 130307766132963) (lf 3211529)) (node (lf 106113677893777) (lf 1925315) (lf 7181459499) (lf 3277149)) (node (lf 1062946280693907596) (lf 119311307530437) (lf 508967238281003088) (lf 1278031))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 16979959965) (lf 69825498701855) (lf 16980599021)) (node (lf 972878685320454280) (lf 117111747289221) (lf 4353927054535982366758) (lf 3195163)) (node (lf 827427) (lf 14832738445) (lf 13429734148749317144652) (lf 3244399)) (node (lf 12819226795) (lf 1777753) (lf 9445818463007429755056) (lf 13892911144)))) (node (node (node (node (lf 13221601413) (lf 16107536496) (lf 13221601413) (lf 13221601413)) (lf 132504104607919) (lf 123159866671304) (lf 1859763)) (node (node (lf 14027071633) (lf 14227783764) (lf 14027071633) (lf 14027071633)) (lf 69823216672815) (lf 123710025179297) (lf 9445881521099197104318)) (node (lf 6375858207) (lf 3837319124235667931144) (lf 7584161893) (lf 3326251)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 9298240007368015970476) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (lf 34638307581975) (lf 68725718605909) (lf 7986667575)) (node (node (lf 30238650343447) (lf 138553498501216) (lf 30238650343447) (lf 30238650343447)) (lf 4362469408) (lf 15504023779) (lf 1157563658807279808)) (node (lf 53330676293649) (lf 745549) (lf 128108474212521) (lf 3244363)) (node (lf 1044936279962468488) (lf 6107603027) (lf 132507192058031) (lf 123155503644696))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 101717107875993) (lf 139103322218701) (lf 16980599003)) (node (lf 5972893719) (lf 55530505183301) (lf 9003074085041039229124) (lf 3211535)) (node (lf 123705863905425) (lf 5436448837) (lf 16846282987) (lf 3244383)) (node (lf 4228259887) (lf 990910679573217476) (lf 132507192107185) (lf 15033663584))) (node (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 16912842908) (lf 105785658228184424664121374) (lf 2089087)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 3178785)) (node (lf 56628003282983) (lf 647239) (lf 132507057873069) (lf 3252619)) (node (lf 16040583343) (lf 6510288983) (lf 1007699) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 12215222326) (lf 1106053) (lf 1106053)) (lf 35737416572945) (lf 6510288981) (lf 2007267)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 8523358271) (lf 1008928926708908190) (lf 572024230804963390)) (node (lf 990879889489084556) (lf 1468229558850879559) (lf 1908841) (lf 3227941)) (node (lf 10846928735012546469922) (lf 1827023) (lf 132507057823949) (lf 11275395112))) (node (node (node (lf 1630343) (lf 12214460470) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 8255152219) (lf 16443547861)) (node (node (lf 221203) (lf 138552693194836) (lf 221203) (lf 221203)) (lf 140200686117039) (lf 9445746397716005126304) (lf 141304359002305)) (node (lf 14966579355) (lf 110514274869385) (lf 7584161833) (lf 3350935)) (node (lf 2751782921) (lf 123709085556881) (lf 69826572574823) (lf 10470227992))) (node (node (node (lf 110512261243017) (lf 123158187999296) (lf 110512261243017) (lf 110512261243017)) (lf 100617327796375) (lf 12839366271999406669900) (lf 8523849851)) (node (node (lf 10256777031044749778962) (lf 139653278580836) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12953526433) (lf 15772442787) (lf 3252619)) (node (lf 123705863954589) (lf 1695949) (lf 1080992018976014504) (lf 3342673)) (node (lf 96218878664867) (lf 14698586323) (lf 8855513644349823500462) (lf 139648178307096))) (node (node (node (lf 385055) (lf 17047249022) (lf 385055) (lf 385055)) (lf 4161093658) (lf 139103053717661) (lf 68727732019293)) (node (lf 119307817394327) (lf 1459221260487196741) (lf 1099008067021611204) (lf 3178773)) (node (lf 319523) (lf 7315628109) (lf 62129722712165) (lf 3309923)) (node (lf 4228243495) (lf 52232641470535) (lf 141303419347177) (lf 17046929534)))) (node (node (node (node (lf 1204359) (lf 1409103) (lf 1204359) (lf 1204359)) (lf 11215908654132681310224) (lf 53332287234073) (lf 2023651)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 69823350956079) (lf 53332689952801) (lf 141304358985919)) (node (lf 4228128799) (lf 1646665) (lf 57731273498665) (lf 3227943)) (node (lf 100616656707747) (lf 62127843418185) (lf 132507057627309) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607889) (lf 14967070931) (lf 974935)) (node (node (lf 945853788618670227) (lf 15435874390) (lf 945853788618670227) (lf 945853788618670227)) (lf 864796144030826654) (lf 6913040483) (lf 141304224686305)) (node (lf 1318945) (lf 128107668971721) (lf 128108608659657) (lf 3342661)) (node (lf 128104984289447) (lf 132505178546321) (lf 69826438291503) (lf 105563317338136))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 9076653869361651925158) (lf 123709890977949) (lf 8523833451)) (node (node (lf 100615985504407) (lf 138554572243056) (lf 100615985504407) (lf 100615985504407)) (lf 9445602264933327044768) (lf 7315726437) (lf 3326211)) (node (lf 88521223381137) (lf 1794255) (lf 7315742763) (lf 3342675)) (node (lf 128654538801323) (lf 6241820755) (lf 62129856946257) (lf 12886179904))) (node (node (node (lf 1187975) (lf 13422477384) (lf 1187975) (lf 1187975)) (lf 12953428125) (lf 53332690034775) (lf 68727664902236)) (node (lf 972878685320454294) (lf 117111478853765) (lf 4353927054535982596166) (lf 3227927)) (node (lf 15235113123) (lf 15906480325) (lf 62129722662989) (lf 3244397)) (node (lf 12819243183) (lf 4353854988144777773078) (lf 8892402629997261095088) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 15033794656) (lf 1597603) (lf 1597603)) (lf 132503030849709) (lf 123709622493337) (lf 2056403)) (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 8523341879) (lf 436900846807679008) (lf 9445881521099734106334)) (node (lf 6375596059) (lf 3837319128084159971396) (lf 7047274569) (lf 3195179)) (node (lf 127005875314855) (lf 53331750363153) (lf 139104127393965) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 138550679928886) (lf 84122371432581) (lf 84122371432581)) (lf 12282388627) (lf 1810525) (lf 8523800631)) (node (node (lf 151738241974290) (lf 125359358771296) (lf 151738241974290) (lf 151738241974290)) (lf 4362584112) (lf 6913024035) (lf 1157564759124345056)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 128108608430249) (lf 3342663)) (node (lf 828759099802173576) (lf 8855446076609906966672) (lf 132507192090855) (lf 13892780056))) (node (node (node (lf 95118293049477) (lf 1695939) (lf 95118293049477) (lf 95118293049477)) (lf 9076653868811560468630) (lf 123709890928845) (lf 1007707)) (node (lf 1253401) (lf 1859779) (lf 130307497681093) (lf 3227913)) (node (lf 123705863938193) (lf 1925339) (lf 16040960235) (lf 3293533)) (node (lf 1433647) (lf 121510330785989) (lf 508967238281003056) (lf 1695900))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 12886311068) (lf 69825364451415) (lf 17249050861)) (node (lf 1269787) (lf 125907840311429) (lf 4353927053985891008550) (lf 3244315)) (node (lf 827433) (lf 15906480269) (lf 13429788191944845590604) (lf 3285391)) (node (lf 16040452267) (lf 48934106603593) (lf 1007735) (lf 116559507521576)))) (node (node (node (node (lf 107761535877253) (lf 16912842876) (lf 107761535877253) (lf 107761535877253)) (lf 106114751766697) (lf 123159866572952) (lf 1728691)) (node (node (lf 14027202705) (lf 123159530176596) (lf 14027202705) (lf 14027202705)) (lf 69823216672799) (lf 141302345441489) (lf 9445881518900173848766)) (node (lf 10805829783) (lf 3837319128084159971336) (lf 62129454227529) (lf 3178801)) (node (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 9298226494919463764140) (lf 15436144742))) (node (node (node (lf 110512261111941) (lf 12885549120) (lf 110512261111941) (lf 110512261111941)) (lf 64875347238950) (lf 53332555767885) (lf 17114783975)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (lf 12953575601) (lf 15772459235) (lf 3162371)) (node (lf 10625612834976808763408) (lf 745551) (lf 132506789159081) (lf 3260747)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 140203907735727) (lf 125354526933016))) (node (node (node (lf 918828892453732493) (lf 15302418532) (lf 918828892453732493) (lf 918828892453732493)) (lf 106115288604825) (lf 123709890863261) (lf 17114816747)) (node (lf 18143619768329) (lf 55531042054213) (lf 1099008067021611234) (lf 3244303)) (node (lf 123708011454617) (lf 6241787981) (lf 16040943787) (lf 3277151)) (node (lf 7449485359) (lf 1098999269854716114) (lf 141303419363561) (lf 15302099044))) (node (node (node (lf 927837191354318982) (lf 14228774996) (lf 927837191354318982) (lf 927837191354318982)) (lf 1564735) (lf 105785658223678075989245982) (lf 69827243663423)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3211553)) (node (lf 56628540153895) (lf 778319) (lf 139104127639781) (lf 3187075)) (node (lf 1450033) (lf 5973401673) (lf 811091) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 12886310976) (lf 1204357) (lf 1204357)) (lf 62126769446953) (lf 5973385289) (lf 2007251)) (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 35738356211759) (lf 1144036915530023070) (lf 572024230268092478)) (node (lf 1302559) (lf 1468229559387799623) (lf 62129454243941) (lf 3309861)) (node (lf 10847144907794660253730) (lf 1958095) (lf 132507057823917) (lf 1409159))) (node (node (node (lf 1122313) (lf 13893025846) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 6241869851) (lf 2023543)) (node (node (lf 679955) (lf 139652204838996) (lf 679955) (lf 679955)) (lf 140200686117023) (lf 9445746397715736690848) (lf 141304358904033)) (node (lf 12819095703) (lf 119311039013061) (lf 62129453998121) (lf 3178821)) (node (lf 3288670217) (lf 132505178579089) (lf 62129856897071) (lf 92369177608216))) (node (node (node (lf 7379382255801213173892) (lf 125357211287616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 105015642742935) (lf 12839492372788973043788) (lf 8389615723)) (node (node (lf 10256777044239291965458) (lf 131956831289446) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 17248559289) (lf 8634112179769926238370) (lf 3260675)) (node (lf 106113677910169) (lf 1679555) (lf 1925227) (lf 3195219)) (node (lf 129204361732267) (lf 14295916691) (lf 9372026984762365821102) (lf 11275567144))) (node (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 8187789354) (lf 139103053652125) (lf 68727664902236)) (node (lf 119307280507017) (lf 117111747322053) (lf 1892455) (lf 3227925)) (node (lf 352291) (lf 14027432133) (lf 68727060930667) (lf 3342691)) (node (lf 7449468967) (lf 52232641470487) (lf 141303419314385) (lf 11544100904)))) (node (node (node (node (lf 1335431) (lf 1695916) (lf 1335431) (lf 1335431)) (lf 11216124826914795094032) (lf 6510288921) (lf 2023635)) (node (node (lf 11879456909) (lf 16107044943) (lf 11879456909) (lf 11879456909)) (lf 69823350956063) (lf 53332555735073) (lf 141304358756543)) (node (lf 6375612447) (lf 40136939708425) (lf 7584161895) (lf 3309863)) (node (lf 127004935774371) (lf 62128917192781) (lf 139104127590605) (lf 13422878792))) (node (node (node (lf 1188972293469110281) (lf 125356540198966) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 8855301943827497320592) (lf 16846151899) (lf 974903)) (node (node (lf 204819) (lf 16107044950) (lf 204819) (lf 204819)) (lf 1144019871287591070) (lf 7181475939) (lf 141304224686273)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 128108608659625) (lf 3211591)) (node (lf 101716168335497) (lf 132506252353681) (lf 110620845065368920025317422) (lf 13087473688))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 9076653869361651925142) (lf 139103053766869) (lf 8523833435)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 1614019) (lf 7315693637) (lf 3350935)) (node (lf 106113677893785) (lf 1925327) (lf 7449960547) (lf 3195229)) (node (lf 128654538793122) (lf 6241820741) (lf 62129856946225) (lf 1597596))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 16980123821) (lf 69825498701911) (lf 8389492828)) (node (lf 972878684850667656) (lf 125907571875973) (lf 4353927054535982596134) (lf 3277079)) (node (lf 1017911383730471075) (lf 13758931085) (lf 68727060930637) (lf 3309933)) (node (lf 16040468655) (lf 4353827965996922093590) (lf 9445818464107209818288) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 15302230116) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783081) (lf 119311307448473) (lf 2056371)) (node (node (lf 14026940553) (lf 17046683727) (lf 14026940553) (lf 14026940553)) (lf 8523341871) (lf 436899747296051232) (lf 9445881521099734106302)) (node (lf 4228112407) (lf 3246987285079943315464) (lf 7047274537) (lf 3244331)) (node (lf 100617059360931) (lf 62127843385361) (lf 9298240007368016167116) (lf 1106006))) (node (node (node (lf 92918464454789) (lf 139650191573046) (lf 92918464454789) (lf 92918464454789)) (lf 100067571941522) (lf 53332555817045) (lf 7986798679)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 4362584096) (lf 7181459491) (lf 1157564759124345024)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 132506789388489) (lf 3162443)) (node (lf 1044936280432255142) (lf 1728595) (lf 140203907735787) (lf 116558433779736))) (node (node (node (lf 112711552966797) (lf 14228676692) (lf 112711552966797) (lf 112711552966797)) (lf 106115288719529) (lf 139103322218709) (lf 17114833147)) (node (lf 2214797335) (lf 1613893) (lf 134706081112293) (lf 3326217)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 15906726059) (lf 3342685)) (node (lf 3288719403) (lf 121510599237829) (lf 508967238012370992) (lf 14228357204))) (node (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 16913006764) (lf 69825364418591) (lf 17249050845)) (node (lf 1270064574955216914) (lf 125908377182341) (lf 131407277777063) (lf 3277083)) (node (lf 160535408869410) (lf 1695823) (lf 132507057873125) (lf 3309935)) (node (lf 12819226791) (lf 5973401685) (lf 974947) (lf 11274993704)))) (node (node (node (node (lf 1122439) (lf 17047060606) (lf 1122439) (lf 1122439)) (lf 97318390276241) (lf 1794139) (lf 9224480056518695862450)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115691372719) (lf 9445746397716005191888) (lf 9408965512754617893054)) (node (lf 12819112095) (lf 3837319128084159954952) (lf 7047258185) (lf 3244337)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 1957999) (lf 16107233392))) (node (node (node (lf 92919001391241) (lf 13893107776) (lf 92919001391241) (lf 92919001391241)) (lf 64875347238934) (lf 68725987057749) (lf 17114783927)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 12953575585) (lf 15369789603) (lf 3187075)) (node (lf 10625756950164884619280) (lf 876623) (lf 1080992019110461640) (lf 3293515)) (node (lf 1044936280432255112) (lf 5839151123) (lf 140203773485287) (lf 126454038577176))) (node (node (node (lf 253969) (lf 15436636262) (lf 253969) (lf 253969)) (lf 105565532897448) (lf 139103322218653) (lf 17114816731)) (node (lf 2214797321) (lf 55531042086981) (lf 1062977070778040516) (lf 3260687)) (node (lf 123708011454609) (lf 7315529805) (lf 15772442795) (lf 3318163)) (node (lf 3154468903) (lf 1098997070630109380) (lf 132507192074449) (lf 15436316774))) (node (node (node (lf 1187857) (lf 704591) (lf 1187857) (lf 1187857)) (lf 4362592311) (lf 140202833862875) (lf 69826438225983)) (node (lf 120407194820755) (lf 1630279) (lf 9076843046387410583718) (lf 3244321)) (node (lf 30239724199971) (lf 909391) (lf 130307900350637) (lf 3219847)) (node (lf 35737416622121) (lf 48934106505241) (lf 67078128943186) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ee16e83148133026449d4a61887e19aa52fc4bf02dd2976314874114091af600181770d7a1df43804a5b94a6251c41e8741888610ec05883cd0e81294e31688428e83192c2ff866902d2152c47842938c9618bc4a383cd052617fa361c225042a01f2149c0b102d2000c361877b0dea1b3439287410c9610ec2218a5306860a4c2a98a5981ee09aa1e4c00309721b343928766819303241e480ac94af07240b74a55887e251a529c64b047e099c134816701520444362c0f700061b1437a4739868616bc39c877f0ee1294620c83a90941293e1fb84090f7110ae21584290d31293601080230f4618fc12a4a4b94321a640c886170499292602280f2948f05d44604a45933e03aa521c6a90b7217aa51fca3f00d52906035813d147f1b643be86fa947b161c2724a3b8b7e1a5a51cc3850702129a381c77f0e0528de05b80ec946b1afc39346df8eea1b7a519c23b07dd28c61f484f08e6f16e439b89ea945f101420487ba945b05d440b4a2b880a0fdc4544a298c5a18bc4154a1f8b1a17ba50dca1b143d0bf616782fc944f14c42dc85f0944b0ee41fb83d0944710d44a34a218bf6199a26fc4bb09bd255e127824d019a255a50fc5f10be60dc42aa8356853f0a8414f807c943b0b5c19749878b7218f429584bb09f627ac01182d10706261a2f0c5e10a5214543fe4a1b859e0b4419745e18bc21fba49ac2271269286631f869b0d320e1c30b855b049a06542e24a17848e06d250ac2a9055601f234ec03f013d1a6e34e860b0d35284e1c383810be128463358a0f8bf60f42272c4e50c0a137a506c3b907dd282e1c985d8941314dc26d4a07807a06ea502c6450cd5280e25d89ea94031834300863f09ba20ba4ffc4bb097a17224fec3bd08da0faa4fdc6450d0927e63be86bd00051cae3bd872a93ef15ac4f649f5808a06f24f9c2d707a127c630086050a5a13e24f7c0b707dd1b563bd86d493db10fc33749eb8c7a16e427c49378c7a130c30f437384ae24da02cc37300b127a620e83da93cf1d041a149e588ca0f724f1c24f035e09524f0c44f0865277e22c841307b527761ca831c9273094412781f71271276e42783e384da207a1edc3db0c0e0f8a4ecc60b0499275e25984b511e1275605d80b911e926de16e89b693a70e4c18f49d1817a18ec11f471d860213c2106c20d0e3a01aa206c40d13791b6e36d806a939f0c044e6c4ad09d904960928102939705f413f89c98c5e08f24e3c27f047927160f581cc9387065412649c186de138a4dfc52b09b926f61c9849693771cec1a149b987720f424dbc4ad09a1267e055899e936b184c301853b09b926c64d88657135526ce29784dc9363195c3f249af84de207a4d6c7e5135709cc40f49a981c606d24d3c53d0be526960c6824c93470bc4271473d8ea61b261a186c90e7926860f8816b039d267e0908102933b0bbc270499b931206ec26e84e106da006417c4909829224224ccc52707260c724cbc52f036d263e227898e932b0564113825d0599264e2b586688dcb000c05a86bd0efa1b924c8c2f107b1263e1e283e0931b12ec175852d09c1262e3e885230fc1262631282f709c1261e2dc863d061213e24c2c5b5098213e24c1c0cd00f9260609682b692ff0a2c15a4219843201f24bec577097a136a4a4c5b9032a13ea39bc6130d2d08b632b8948843708b410d807c8d7f1afc39b834292f71dfc3604979861614d418449778c8a19a22a7c5490a9e13424bac3b907d91a2618d808506291a1e34485f50d0d25ce328826692e316f410c85f092df053c0a8884492db18d414a823e92bf10644af496b886a0f824b4c2eb09b5259e39c834292cb18fc127496384e6201a4b0c295109d257e0a880ea92bb11bc342495b8c320f724acc3a9083212a2153c2a5054e01f24abc19100f9255611081be92a7164426e49518c5a1fda4a7c36d06d619e24a6c1950375252e32b8678929316e434b47338dde1dd439949478c9619aa4a2c62505d613824a1c18d03692506151863f0d2d24de0c88937053e24fe3088252927b0634119824a927707b449cc11f00f924de14f824a926b085c03e4933878a0f72498c61907bd1bce3bf86f2925f24bc10e8221109524be4038229103524b629d81b89257105c07747158efe1c5242bc857002d24a631282eb09b6249e30c83d8924b1e5443e807c92470f1c05649218d46211248fc7ef10e214e443a491d8b4e168448dc06b06861b6c3bf873892330934128812701a1245e30c83d309c124561e3861e922712ec29784fa922305f4277490f880221b2486c5630cd1242e1e383dc9213056c03e45e18a2e21ca2edc5e10bb61372483c639048124162b184350cdd1b8e04b81b88d9f01ac36786e2920705ac0cf49018442202a47fc14b02be01f2470c63911c123f62c384dc91f708ac01f81bc91f304e415b48f78a7208ac0df80970be523d6001806b0d821dfc36d48f380061b1636286c291e3000c1a186c30ef61cea477c4570cf123b61d7822b0be123ae325866891d301ac107871d8db21df438e48e782aa051403e48e58a12148443981950fdd238e299819503790d4e1a9801691c305f411e48df8306169c27748dd81820a2411f48d991b2236e1fd840b10d9236645483fd10dd235e44d83fb1139235617583d891a7234c45f850f1181234e28d8509118d) (q (ReplayFast.packedGroup 6 0x1904261819909f52cd60f4891a966710fc5024b3190822cbe5628ac7164e1b6c0578b2a965b1b6c595c1710d812ca614289fa8edf15cc1a1876e87770eec1e84b27840a2c9609a82ba9647230445a86a711892c860b485fe963f1044435473d8e7a11124b2c2a312c92c76016831c9637110c58cc56f0ccd2c5e1bc837d09212c561bc837f0ba52c4e25d852d09b92c46406891a961f221c48d4b0d84fa0ada585c285056d2c2610582ba960f04d43654b05897e138a581c05500392bd657a8b018f862bfe05988a495fb05940d44afb831206a257cc7710b652bde44a80150016004c3ca4af595ca2bce4088af184e61f5a428c87d10a12bbe31085830cf12a4e5498aed8b161654574c891002a002c009801695af2ba42c58ad695d718b44ba4ae99036160c40b4ae782720aea14ec207100d0a6e14e829b0db52b960598ae095c71eb413787a895c31ea413987a495bf0a1456ec20705692b6e35286b111792486490884e95b30de41bf85d695af16444604ad582722b42569c2d305aa187a568c37906fa1252567c38f087a1242566c0a9018e1bac37980f6959704e4564c20705752b1e0978283056d2b160ff828105692b0e561884f0d42212a561c6a50d5e233a560c97b018d2afe27481a8957b0434087868495770dfc1be8680955f19442398aae9573194414b85a90d052ace3f98ab2956f15b44dd4ab5850a1a12559c00b002a004c3b34a9f850a2a7a558c5a50c621a02557c2990d0928261748a08955b0ba429684da90a3002c4284aab84fa167c34b4aa982060412548c83f15212a060058a80954f0a3414786ca954b1944142895c954715542e24aa18ca2257254fc65114cd2a7621b843d13cd2a6e14282b495330bfc18a495d8c662572533c63114cd2a5e365873106092a5625684f09527203c40d8589150f002c5434a91802a004c0058786951f01ac3bb85ae951b0e3c48d4a8b8aa22a26001871903852a1e00980150ec92a162b185d8950700b44cc4a81802a004c3bd4851802a214253fc4ab0bfd29f6235869894f7138426e836d05f129e631a823c824318f42df84f88157048405580d294ef180c30a83dc94df0ebc35384a894db080c2b3891a94b70ebc35385f2835f05e412080b701d606bc07644798c8a27ec15b82b50cd6043c2108479010e1b3c3b04a1b8b7e13042b0495b8c0a256a4b3c967110927863c084010efd25e645e83fb1165259e1fd8880921f1f1420888789207240c48787b092070ff420887b891ab1894432c4bd0c3d218e31288d490c30dc41b683e090bf00dc04f485d895e17fa42dc62509c521663fd856b0ffd215e301861507bd2156304861d07c1214e3e3850182ea1f7227ec4fd0c1a1402428c0130f05202616783e08fdb27e44798701137615c40bb47cf881626f200bc79f002d1ebe3cc88088f2b1e843f647818f021eba3c3c78b0f9d1e0e3ca88568eff1e5c3bf477d8f3a1df23bdc7830ef51dd63cd87748ed71e8c3b547678f0a1d9a3b2c7870ec91d8e3c787629073196c4f04793870625e21abc79306ad1c963c8872485a30094168478d8046240a185c38306150c261c183088ebf1e4c3af430786f60c1a182c37b06090c0e1bd830286af1e341ab4015802a0d5a005c00b06ad004e0098356802f218400b480990b6005a3f6c863002d1ebe3d780168f9f20e400b477f90b2005a3bec85f002d1dee3e780168eeb217400b476b90ca005a3b3c7ed002d1d9640480168ec7214400b475f90aa005a392c853002d0d461a8801685a30b4400b42d385a6005a1a3c347002d0b3e167801685ab0b5400b46cd8e4a1b32391c7250e451c6e392871a8e231c9438847098e4a1c2237cc7250df11bc639286f08dd31c9437446d78e4a1b5a1a1c75f068501ae3af806a80071d7c00147558ebe1d52363c7750d8d1d263bd874887871dec1e1470d8ef61c32382c77b0e091bb63bd86ec8dcf1dec37347318ef61cc236ec77f0db91d3e3bf89668d831dfc360474d8efe1daa3a5c77f0e9d1ca63bf87288db31df436c47138efa1c4a25cc76509711d263b184b88e8f1d9c25c43c38e920f0a39fc74d07851b863a583c28dbb1d1c1e143438e7e0d0a035c6e100d51b6636c806a8d971b7403540038d96000a363c6c700051b36366800292af096c4ab4a139426286a4cdc00b1335237631d88dc8e730dfc39c48df8c72237a26fc52f09bd28ae0ae8a6e93c30f144f0497985a225e24aac53912a9239628f88e48b630dfc2d8439d86f20e722d7c37f0b5d16ce1bf85b288fb0df423e447986fa11e223dc37d08f50e6e1bc839a93ff0e1c4ff498d8c4a26324c7c623131d0be616782f88093007c0244047803e011a1d9c38107650ec61c083b0876b0e041da40d180420342069c02101a5240e0f889028b8b0e1c2e2419d804606720cfc023033d235e51588d685f70b3c17d45c7870e171a263c2d5098d121e1c28486890b0e14242430b85a20c2a184c2d1061117261c385c88527296c536829294eb0eac03e4a7385461aa41664a718b4a297625684ee85271f4c4a3829314ba10fc3e587e50fb60a8c35582cd016609643d246df8dbe01aa4bdc00312f61baa537c6b312b129b61368a5a94d702f412046c18d82000a534c0370369299e2d2868294cb148429288c08e770d0c25c873b0ef61d8a531c43f0ccd) (ReplayFast.packedGroup 6 0x31a621c84ad0c560ddc5f586690bfe05cc05387ec98cf0e0c1c386130c16140a632c83f18c70d341a783450faa09b44074c618c5a220262fc56312ed3176448880f069a2b6c6098c5b8ac623aa62bc62b0c5e315a62cc0a30481315e4468195104d02e605c824098ab0a2c4e84c5382ea22fa2fbc5f704793146058897b92f62e3a627c27d0569291e52387fe9347164c4d14c4d8afe164c00a4c4b8bea19a24eec02b13b918ee28c817d060218ec1fe88e109e213cc2fe867f07d529e614a8a7896970bdc42a43698be20da42f549e98c4a0f844f485371695312634281e90d01311e0358776988b184c34c4c438aee1372620c1750fd930fe2b88c3d888219ba61dc439123507ce093824d02de07cc1574c3982e223ca51fca3f027d30de32e8696986b18e40be8240986716f42f54c138b1a15ec57b4b4b8c322d2a603c96918030bac20b893097b726c4311844f0cf12e9e12e803f01d12e7e1c1838709f92e6e1058b9a871f2b641c74b9595a22f6a5bfc63318252b3e1bf8b9487330de41cc4a7586fa2e9a201c403159d28e651c8a74969f18dc5bf4a078c9e2e7a49ccc091271266e503899a939f189460045138402144a283c507139d1cde31e873694d319245a749b7843e29a2285c50b136d00f629d803c97f714ec5fd4bf78d522fda5e8c63f180d26fe25d89be955b12ec5564a098b0a2822575c3f715d52bb62c18bd095b71604576492195b6248250dc65d143504862608120950f203c5434793804a1e4a185c025061530c615a82bb050204ec3654c279132002c6134c2f97ba034a049c093009130b617583de98570e4c28883149853158c3374c2791320054009876a984b0d9c1d94c238a220c045bfcb7f07dd3086306860109b9307e0ca864116e5281e29d8a0696e714bc5b9491998122462184c0250611025604a80470375307628885a51381306e261818f09f52a562858a948e3b142c256871c98332fac5d64c17872a0c7a60ac2db11e1304e237895d0bf60faa093c251024e0932608c6450d01303e4b187cc981b1f6413688129803262417b8c01097a118c228800a98170f7c1ee836b05f53026010802304a108be0db8095045d301e0c882a90499301631b85f909e1300e10f8037037d269611989a4980326245ffc61907c12cfe59f83ee807b00f4177833297fb18c414685ad0d052fee01e81be97f308cc11a878697ef0a94239c5bd0d2d0a6e31a829b0db611cc3424a718c6229c25fac045037d2fce02181be97e304ec159826702ce075c47a4bef882e0f6a5f6c47f0cbe1a62540c2330332094249fc23305a102560db809503751f563ea8a80849724fc12549c1860218cc23784ed0bf21a021bac37513812fae32385690cd112c625784b084a709741138217053e01f406682529257032c4954be58c7a2f924c1c64113052fa62db894097cf15ac4bb4be58b860a9434b494d84b625325f1c53d02f206e25f0c25b019a03c25efc25b11c52f76079811d01dd2f6e0ed84970926022c08d86ca97b31c3436548ef8c4623ba5ebc1dd03b213ba116c6a10c7a08b25eac17311e52f4e0ba820e97a314ac25d81538c42136a0a1c15302852f3e2da84c109f52f362fd83ec8287050c03e4bcb810602142ec4bc98956216a501c52b14052f1e5d2866892d318944b44bc58b7218f434a81290d2d2f0e20c84130e812f0659f83ea81f703ec2194bbf86020faa510ca2107a12ef611085ea94db082c2b78a6c97770c041f84bb98eb211ea5dbc43908821d3a5d1cba30cd52ed61b382f8847708ec0704bb3851629e25d8c60f07bd2ebe21c86490cd52eb6335866906ca10e44dd4bab856a0aec5b582870276246a5d4c20502760aea5d3c47108da246a5aac46b16a92e962fc84d0974710d41ee4ba18db602bc360409b81360cc25cfc4750c6616943404b9d851a0a3c48d45138a262e425ccc56717312e6e1018a6d12362e663238668972f0bac2724b958b52168c48d4b9382f213ca5c8c5a70bad2e3e05180c2971b1444180831c94e3141c53849cf8c6616944e74b8b8bf2199a5c4c2330c82066412a4b87872612525c2ca670bf213b25c1c30109e52e063268b80956f0ee41f545658aca2ada5c0c64f12352dfe2fe84ec96fb130430f4b7b889e0f72546c2ed07bd0e661cc8a8c96f30c042764b778d9a1cb25bac3930a4e175a5aacb550d292dce25d84fe96e318741ee4b6f93622bba5b6c64b10692dae1448b6982660ada5b3c12d01e507de0fb81f90d2d2d96360872f06052d8e31a8b62843308ac10c4b63851608fa5b0c73113752d7e20a861d0c1211641ee4a75894612a42408a749307096414f824d049e066c4c14a1f877a0efc47843a7846608d41674225844a0e9c50f4b5d8c4a0bac27089318c0a24c25adc5c10d2d2d660be81a896af0a2c31a868496ab167c2764b538c6611bc3404b5184ce09a42a680f70df2279a5a7c43b0cd5247640a826d0fb50e3e2ec85d507320e3c48e4b4d852a2a825a5c60709b52d26314862d11652cc6441891a8e832bd459887b70f66251c3a08b478c5a1ee2598cb3101662d16408826d0fad2cc6059887b16612d0e08581190925042614182b7021209a25a0c1dd0e712cfe2fe84f0967b16dc32e8694896326ec25888f2847708ec0d44b3b83fe0a3415a47158e2a1b6a59cc531166f))) (q (q (ReplayFast.packedGroup 6 0x23bc151857d17da321e0058013002a1dfa4d7c629135e23425a2c013001600543d7472981661ca2229c453150d1ca65298b4519063254394865d0cbe329432b86150c06321c653c6150c0632464b58946990f32943f983e08e531ca4316889a9507264c45a47299906321c64a8a5315061f6c317862b0fbe1f2c65187290fc12a0e31688a9190e32543158a531506324464b4ca585ee0bc41ab8ca1802600541674c9784da2062648c62d0c5632046474a838c5a18ac4568c870e5332042078525099218b431580d50bea21b420e802d07262a0c18f830705ae1cbc1ed87291921321e64b8ca1190d328e35485b91281328652982710a01326e009801500161df264bcc9514a6325c3f18c9b14a5327e31284610b1e252a64dc6a50c4a18bc3158c9b08c2113c3ef87d50f9632762df89409937252c2c887c899330bac57688ae992f18b413888b0992b294c31483e387c61f92648c2e5086a0d8c3334c8d897e187a63bc2f10b261392529c62d14a61fda56cc7d904e6204a529ca53016631dc5a48ad9191a3242649c175113d3246316862b191e31b2646c62d191a31b2647c309115a280c4574c8d913622bc2098c8c95b318bc31582070a4a2b6456e82bb164e043406f8171035207945ec4c8d85d60ea429b832f131a0c2a48cc1991231322e2dc85310bd131de3168c77191302cc44d4c7792a231dc6414c8782ea230a641c62d18d931de31688a90c5a2d24421862d0c5622b409c8c8318ed321600a8762990718b431588ad099214b425d896919020aec103887c990317d429684bb18ff24344b44c7d8fb631ee139881498ef18b463b4c798a52149443a4c7782720c245018ac9115d31d63508aee98db05d44554a398b7a01f2446c88d1471319e01080230495319644e845f0fad318e45e845f0fc9315e08b80e0989b08d43c14c4b8976138261ec0b7178705e45cfc27d04952c962dc84fa95af2bcc4524a158bea2e8a4e7ca2d0fcd0f5630c83d509c526d624b842108f924d62b18c4a91fb12ec47e407380e624d24c1c0731899094e039825292af01cc4e7414380e6050a49cc073130508660398218801701cc005401380e6004a00ac07300290a7e039829e813301cc04c491580e62852153c073054d242603989568d8701cc36148ff80e624e210dc0730435239e0398908913301cc47f407d80e601f2446c07311cd22261d38914910b025c04e81bc910310bc30f487d95ae20742c388cc90d317d44c9483f85d60f6a413c49306ba12523f9c8a50fc6118c2288af68f6b119422784610fa91d7e00481ce868b0c04615407380e60d12381c20b1649198604285d6870f04ec5844385815e1b321c1c0d301d90e0610e829280e701cc63243778cd215bc1a7c269056a04243358427173501ce3da864b18ea0d3c44680730fe60e0c1c3852f09762e7c62b84f902f2065431e882711320a2c11e434f8cc222241a7864b0f6a0ac433180730fe6172c1c283870c56143c33485630ade159c084866b0ebe09f413f8281104e18fc34f86130c0626d4271886905ae1c0c15d83770d761a6a1bbc12d086a0ddc1c0838509420fcc41f891b0112020418f483f8842108c5df88808e071ed40398377041629b436d84230e06203e2ff84b502ed1d7e32587b502120ddc13482b5084e29b2330c64b13261ed21a7c7b5153e22621a6c16511e908c62b78c3c80f715bc33740738f6a318c41f820700e6259c413407398ca0d3444283450cc60d3c330807303421ed42e5807b056208c4103861310fa192c6368381070a0e1c33485630ad6222440782b5057619ac26e84e304fa04b421a869b0d7612845e1854318ce06643af81cf18c3006c0e9488598c620fc3da8385070e2b7456f827d18c2226243ecc63068a1ed430186010c96198c2e58381070a0e1c41f820718ee15ac444862510fa298444282b5057619ac13e812d086a1a7c35b84a498ef23ac1a24c7593262222636c7b5068a2e6405083770c9631b44a38669084e15bc54d4c6d868a192c3da826b04d22e640b38c6983c22a225eccbd90311318631f869e98bb17ec5584a9b987226ea44ac3c705a506760b5819c912302dc1f847b5912a0e1c1c08c5d112231a42f68a9b101e22143da81fd04462b9c41f4a9b98ba22441c0838718d22a6a44acc69112a0e1c1c08c5d11222a6e2f486b3107e17b43538a9b11312256407889118d231741c083870bda17a46368895104e07f4111883f12cf09fc15a4895910a035444a81fd06ee08e4325896718c20b2c41f827704420aec3f98133186219ac44086ed1872122c5c780a707d931c6065825098af18ac62b8b9f111931b61c3838118ba224463485e90bda1abc3508c6c98df05ec0d44c6d913220fc54dc1fd153531a66348345912a203c1a6834f068a09cc3ea4c6998ca251c6348c6118da22644bb836511220ddc638887d016210ec4408c6f18e726ec5ea876e98e331b444c8977091231c4594c421165131c61e5836511220ddc4408c6f0e7931a63258891110a251c63887f30a7214cc4448c69111931c64488885128e19a4220843918e631d429b8c7098eb06844488c6106ee1504264876f18de2202639c52b18e305d44444c6f8a0a152c2a48569111214dc295886916f22232636cc5d11220e041c283870d4e17bc34d8c4f83fa313a635c13b0d9d) (ReplayFast.packedGroup 6 0x192454dc0b106c62a6a444cbf11902226c43d87f5114a11bc59d8a0512ee304421c84410a92222439c4c8196661ccc4584a97926a26ac20b8b4707e62fc418684e70472035454b87f70e6711bc5bf8aeb060a1ccc5c74bf1851e2da254bc3f3061a139c59d8b0b026604ec54b8b7f10fe33ea5bfc46f156d2a5e1bd8a9696c311bc4ae8b7f144a1244326864f060a0d6c5b04935926a1f9459bcaa50fb124d659b8be517e2225c4018879114e234432589470cd205d421c84410ac6231449a8625137e233a5f8cbf118db28141428b0b091627ea5f8caa5116125463228a0512ee11bc5a984390882152449a895097cb09cc40f8b49954a204a5a3c87b166b19441428b0b04d22cd415a4b3787e62cdc48c8897100621e44688175168d246659988930ca20a14585891905692cde139881f0fce2cec3288b0b155e2aec59b4b4794c210fc508866f0c8e192416c89350edd2cde09d8cfa950319045404ad984b60654320853309fe186c128812701ce337a4a8cc490e721a0248cc0b117e121a6328828504d1189e2618cce8beb004448c405180a232c2190c2731031014651483210bea2d2431680510c4e1ee44a88869115d254612d81950b7214cc3538cbd11da186c60448698c5a01443dc8321032a189c61d830916e622ac56c886911610c8619089508beb17d45144b2b86361a2401745f58c5a0c843fb8195165622c402887b9169217d43138c3b06122dcc65c88aa965728a45a48657064218b43138b2b166e1a94151825917ca319c67782cd19ea1fda4d7c9b71021266e304861b032a266c4d74b37965618b42fa884310fe22a45a3827d166d30ee022853512992d1e31683210fee065412d8b490c4e33e463389a5019603343bf8cdd136e204a59bc269056a0adc59ac0a517e12aae13687e2864318b46068320942b002c00a8cec92bf09f456e493595922b741c38cbf173204cc59a4889870e246a37ec2730fc10c8619083f3169218b4315805110861ee44448489082a106444d886d0a5205d445586fd191d22263168c6d0c5a210c56c88b1115221fc02887b906422d2431585f5168e226c20b886d191e2b2433481330276159c2b78add0cd630ec65f432196562b641908a14864b197432f8014864318b44588c6d0c5a17d4444889b0fb221fc5a4862b02e2204c1908c8f016223cc6694321945218b41928321089a1174643432194520c9429684bb02a218b431389351626139430382e905de321c23f84a1064213fc0cc8603086603f43bf43258a5a16fc090857f166e1394177832505a2032c4af48898c5a31b43168a291692189c25d8c810612204c444865d0cbe320a444c6250976222464183c51556187c11982350efd320e6528c870b26216a444c62509762b342bf80230332216c17b88890efd285650a8c8293e710d44f94a15942a2d1e316884311522d1c67088b0968f2d243168b47115e32663508cd6968f18b443f8cfc942b18b450a88429557189467b4a15969218b4315889b142a323c64c8c8111612856313862d169222a431285cb040e2b6445886bb190221b450a8add0c2a2aac5ba4ad98c5a2b62595c051168d1bf65648add1656043439786fd060e04fc044802b063933f62fa8109158a0e1c67dcb2b0db533e612d8195049533de17b83de99eb06541294a3b8cba28ea679c19504a606f2678c2f710b533be0ac814700f92ef62998bbc92a718844a94cd38cd610ec6694ced80261e02675c28719d3080c15a4ce7829a01f2672c0a50dc9338e0058013002a1dd2670c5f514c1337e10c88e299bb065412d8c0900fa186c66dc5c3197933662f4809d0bd5335e501858315da0c241908c8a99ab16442714cd38bea2e6458d89ba99a3197c6524ccf833213fa604cc09122a2422666c18d0375332e025801c91ab23546524cc984fa167c663c46b0d352cae0588b2a987707a461d4035806a03ca662cc09122a0934127819b019a01f2660c04119812fc60998bf09987010403e4cc1829a03ca65fc20716e9266e297899a968315245a04b1f88122c7a65ec5030f2613ea65dc523062932e64c988af196f14cc2dc84fc959b16fc260850280a318b40288c88822304445664cb5992e1f7a659c57d09c532c6315862d115932be0ca81b680a318b4315805111592a0e32e88d4927f2a0c45c4051927e18b45a480510bea189c51481950fb232bc4558993115e14cc2dc8bcf09fa13ec18486050c3232c42288463190d32c61ee832307c132be3138c8106122dca656c52f097626244d7861e995709f447c4ca99192327640c82730fbd31f663e88ba992b201413987ca97db1f84139881a94a70d8418a49af832a126c5b947b587961ed43f9493f8c5a2b6445848ef85ae263a44cc19100f91ca665284e0893708d449f405192a2014464143a58cba3272028c8ef144618b45a480510cbe197430a8603191232941f0405191de288c5298729169202cc02882a314510146316862b0d5618a43138bed0d321a5c51488ad192a226c24085c305e218941d2849b07c201443ec43a587b20e9430e8a4d1131014630e83c7149a01f40288aa8874b115425483d9074a1874526807c91df1ca45298c83135e02cc4774c958d5618b43158627145222b4151894117da16fc64348ef8c5a23bc32b88b091df18b445886ab0c5a189c44d8a29193e)) (q (ReplayFast.packedGroup 6 0x19fc5b382b69303337c4c04ced886e31ea667c845008a32e612d8cb89543096c5e1897510de02dc02280ee886f16ac12d8ced199e10dc42687cd109219143c585ab04b604f4421846f07f62a845e180cd1076320467b4cb9997203ca47fc25b01de03b4647803911fe182430e83a707bd33b62d5825b154a10dc2d5813d1092210c67687cc99ef2ac44254ced84b611bc1fd8bc319da20ea550c25b08de0fec5e1883b008a03c40a68141113209f45504ced808a33b405b8aeb07da21041db89e58c462792676c25b01dd2536297894c8e67130c3994c81808a14f410c81be983b011419ac2eb0a760cd25e1c51506022f0a552caa510fe2cd25e1c8911785016e046805a980f1f7c3f08c1d0fa116ae2d58c81108916ae667878b0b5621243f5813d01aa301c1e58651181e21344a3843502e205d44ad83db0dca211c17b80a1014a0e9c3c3826b033207040b74c2d822e0fb2603cccf0f9a21044038273153516ae2d588450ff222a406a8883050a19445fe868508ee27022d5cccf0fd6210c2378651107a303c4268947182225dc5588441087216ac586c1750edd28d61758537065d26064c080f092a314dc6034935811612521c7c62518590abe3b885b0827b24d442788bd027a254445988cb07e60abc453841710f20d6c1f988cb114e105c43c830113fa145412d80b7019a039c1f883ef169e11c42fe84f102f2232c43c83010a2a1e8c44b81b5037607f410c88cf0a7e0e3c61585a109920d8c51a82e486b70c044fe85150fca0c0444b80d5161a009c18d831d06b63394673c3bf01460fba672c9d719c31b94661c16509e10abe49a89510796106c3f28045109e1e8c12d8b0d019a0abc124881f177706d4109821f00f90abe4278045161a0334065825b17761dac4d2881f031a096c0da8213055d2eee06680450f46096c5dd881f180601f40c881ba97770cac581881e961b096c64780e9025a05045868898926b2eec422813d116e254412d8cc3016e033407388a919c2105c44e8aeb08ee211444180d50ca20a145858bfd1269338645483f30f3221bc28a830107de2d3c2fe85a509e222e40bc82190369330e12d8ce1008a330a670ccd30835337e13e867f1726092a66ec6c10e160612669c3cb01aa1944142826904ce059c6724bbb999e2eec23788429777333c09e884907e6334c05b884319ba210420b8bbb10753376575884299a7333c66987cc97870fac2fd85fd0d0a2f0c2784cd3999e04f4424895104b60fcc6698841082e210c41d851506022a8413e824b02f22f02669cccf12a2096c1e5884308360114550827d049606443c58cd299af00e4669cc8f01d2050403e4ccf956a0df459a4cc381d232e60968b0a99630c0418d480985a62022647c03f029a03a2633c14119cd226663388990495320e328868498db26040744ab58ca22ad259bc94711a12a6e599884c92c7122c15b4951827a0fcc06a896312a2213c3f58845109221345998841082e210c647883a92a3254464149c1856a0adc1028a3e92a3258c09e83f3047203544a888030ffa1fc44008bf10c8a2ccc3fa84170fee1fbc2378b53060216ac1f88bad0dda2e3a4a8c96307e604f411c80d51536254444b88cb1166229c28b8889082e21e418083eb07de27742388b8f0dde1b7c0ff817b056a07a42794951827a258c54d83f30472035459b84170bc225441bf888b10fe2704433495181aa08e41f9813d15362cdc20b8c6d10e622b44a888c898db035463688b110ee323e2378889177d2cde45088a5113621ec3228a0508de22245f88b53088210e41f685ab0e9e1bac5c74a9b9232225c46888b314c210fc3238649144a2a6c3374963966e1f344b18b37966e320a5f2c081147d2f363288b0b158a042451f8285010e0ad259bcb3717ca1f9259bcbcd166d312618087d0979b09cc5a44aaf803e330a54bc5830a6e1372520c59116091cce0fd8cbc8e2b11bc5754395816e2baa09ec395108a213c09e825b086f210c3288436872b0e5445e8799110604f406a8c3b06122b6445c8651050a2c2c55c8a96872b04f438a83950fc91c5609e81950c820fcc06a8c3b072a225c3d1841b061222cc1e58b7315b22314467838702e61b9440f83bf014602941f6827308e2234432584af8bfe09a413584af05021c540e143959876065432080d508360c241e58b73154a0e5221bc46f032a19044ae868104fa167c126861b19790e564558651050a09a40b98ce4827b1ccc422884f0fd60fcc41e86410472035421b8841082e0c24421883b08de04f42498827092a0e5444483ed155e2e3c37586ef0e961b7c62486450c9e111a444c3bf02e21b9209ec52908de20f4444813d02162f3455e413d827a2902444c08700560e54647831f0b3e05d416b8c1116ea211c43e8888827b0184624813d0bf61bfc1f680a3187110de3998845109e0fcc41e84e704720354658884308de2dfc57583050e5e1cd43788b8f0216045c21b864d12b932c61e5830d0835323e043802b035205d40bc88470976140a399c733190722f4640c7f91676220c06a8651050a2c2c54bc109126b0ad40438a3e911312ec42d44378926209c21b874e8e6724d420b830d09ce0fcc11c80d511121f943eb8bf10e661f62444c3f3126a105c18684e70472035454b8889112e200c46888a7087e2984508866f0c8e) (ReplayFast.packedGroup 6 0x17d632085f4934718944d14a9d8c5a2a722d7c6370b5d302612b8cf2980f188c1ee479986f21e6221bc631086d100e318840297e719046564bc18c6e308a2d5c00519ad143628685aa9777003c5dd4bb784b630225d9c64119e917d611985f4974f19046624b63806e332a54bc0510481033e11a80ce87eb18dc1fa4a8d882e2a324cdc621152d1c7631b871c922f189448b46078c22266a1eac60707a923f629588fc96af14bc6254b1b82b22e9a4d1c4bf13452b36028823e82ff12240bf435b8c420d6a51dc63d14752a3e31e8acc8c4f1904313487d899221f246bc58b182507c61b788d6833b07c40ce49538976254a4e0c03f03691a1e29281a8873717542eb835f073511de0598477119a270414288930d0e20d45b18b57056d1a1e44982850d0e23243e18a2f09120ad415b8c3b0416080c43b8407116228fc087810b12e91a1e51784890b4a1a1c15a82b7021e082c1018a3e88f312d42ff44779636223c4e081a1050a19143418a2f091211dc15a81dd08f111de32289fb0d060ad415b8477151d2c6e1428b1a96ff02dc5064b1b8c8a1a0c5bf866893832ecc05982851636223c3ff8645145e12244e04b1b850a2b743f88645140a2c6c21d82b5056e2af45cd4bb390022b7c46649c193821a124e6c443139929ee26e8a7b0b2615fc0054a81825e2a025c7c58f150d2e16009800b19092e060878a3e960f04bc5834afb95fa2bea5bfc5cf05692dee02a810496c300b40d44b57821607624e0cb3b056e043c4e04b478a7a08645a18191036d033e06780f901592d0e29e821917e601f2596c03f01e52a7628182ff07dd0fd61dc83f5177d2a6e5e18515060219fc27949c38c82270a547c08703ba23a2540c1350db5297600d82f8945f19ec15883cb0c9928762c385f2939b15c4333497f82722c2a4bcca1d07a1258e0f284ee92bb165454849358b3e17b2326c64d027a246642088bd81661eb23a2c6d70e890f0e1e185fe912b05e401381b88c9f12f426e464d827a19343dd80b3113919365a380b3027a0e463d98b3482ff103c51787b6827b05fc427813d106e22f444b8b6b04fe076611f80a303b10d362a5866883b30ad415b823d010e07641a6417f82fe0e44422813d105a22ec322828b11060354341897f087b0adc04381dd157a28fa201c5a517090e460bf87db02fe31ea1adc4bd19650ae631183c516f505fe15c813d1042210c0bf83cb01aa0a5411e823f02ca02fc3724335980e1f6215cc2b902fe0f2c06a8bb316c6028c44a42b9827a25720bfc13d02fe0ae44148841126a229215cc17f12322a6a0bfc17f168e21020bfc17f181d0a6e28489cc82ff193c06a817f087a0a2c15b81330276122c5ab8bb30e721a1c0f38b8082ff05fc145823d0516101439c846f07220d6c46e8b7f0d0e04ec18081e708060cd20bfc28b080a1ce45d98b6301622d0c062829b0dde05fc36f813b0572022c24b435b851611bc1ad8b7f0d0e13ac11e429b8d9a1b1c36086ef018a019402f8b430536193454e473986fe0df4343464f827a32522d7c3f90a320c045e04399878a151c652439187f611bc1458b570bf61934327823d11ba0fac343849503ce13ac1cc85af0e721de41c886ce92bb209459a49358c8a0a2c502896316ad16a617784e4886f169421b44038d0e1a142d48403170116ae0be8a5c807700ec2d548ff826631aa46bc01b05f51e8e1b2842109611e660448a3e8e67021c49a435b96fe25741bd83050c9a193c5b0872f087a1d3a19acb570d0e19341bf8a8e83e7169465f413d866a1f9419a884f027a1ccc3cc825b0f460d6c320819511fe032c066881f11ae00e43b58233098607ca46bc25b0f4603cc0a6898100f90d6e45e825b07961e8c46588b312f20d6c43c8045198203cc5ee807d025a064415d81fd03690d6e06a851506020d6c05b83ef0bfa0efc670489582ca1b92444cbb70db51e6619a88030f321f9419a87331112263459b4889827a0cd43998309166e1e8c312881f04e6235c4688947086a0f6c1ee82f711291e6619a8803119625e44598a81004e222443c803b066a207c399813d166e1e8c31282eb0f31222619a88bd0a2e0c0418e838b066a22f44fe88970a2e1ccc1e580d511120fbc0518ce495030cd43f28a81066a207c399813d165a2cde0ba88c4965b1e8c31282eb0b561e665f783df086a0f1c3cc82d295030cd445e88cb0a2e21e420588b3060227743f28335047222f444b873307961e8c09e80d511120fac1f78471016e2e3c07586ef0282053436f81d500f91cce19a8733114d290627585d69303064410981b4927f2b1459648d78976190411981990c4e05bc281852b038a07242e34733866a1f9440f88bd0e6609cc59b4799928e23443108a408e67207c21f827311a116ae1778b02886f13bc2fc8ab0866b16ac09e8437066a1ccc65c88448e670654320879904b600e401f88d7019603343d7807d0e66269246bc6411502094411a87ae866b10dc2d5813d18ba22ec322898111ae1e6412d830b11b201145ee8335127d2a864c988b8930321144c08cd3113924fe640893e9303191445b884517fa220c2d5825b027a22a45508981199e21ba4c0c4770472035428a83011302283401380b7171e0c7466f86ef056e022436f4c5d886e33b43ed4b6798ba0fb24c0cbc3060214544c080b7169e)))) (q (q (ReplayFast.packedGroup 6 0x28ac3a0473f87960f96059843c822b184c3018c5300a2190c334856309c60b5c26e81710cd60d9421a84c90342182c30a8617111634e445082eb07ba3344439854307e6232c2e5811503c60f942ff854b0e921db42b943e582e20d9402880a7084630e4366876f0d961cfc2a4868907ca1a0269cc66b06ca01444b783cd18d133de175846517dd334e2bb8585001533264c18b0486ef192c1bb4b7d868215ca528c64517aa30624f8c58704f514762b5851d09a123d6315851506023322193c3dd07c20c9c67b45f788c60b9c5f745af8a5218b40be83010b5e343c2798471096a17dc12081e9017e23d22f1c63d16f90e662f1884513e2201c2f1884502ea0e6439dcb6710810e6642383cb108a0144426883d0c96251c0b88669086a110421c8a5105d620ec42183990dca029c67385ff0602152c39d439985d6189406a80af083a23c41cc8ba298d3152c2ff49f187f6210a2f1c5e3016605c442089f1109631a440349df85d6277a634c175108e161c31285e3109a288c0d08a51137e0b5c175884910761784208802d06362d7e180884293e3178c24489f094a318941f08619078a34cc42d49f1909a20f44c3c9470c962e6405786690ade1cf4213826b18d209a22f1c84d144612240ba8847034220f43d68171100e192c2f185cb0cd2158c2b785670cd625bc42086e50e7a10545af862507b6256c05080a5083e30ec53b82eb05e213743c3826b1522150c0e08a5709ee15824b7c0b119a5178e51187ad091225bc403864b108e014441e884b0bc621244f88537147a0bac4c3884093e3212441d864b00a220f4334866b06ca261c37280a70bfe152c421876f07fa0c0463d49878cd632e44acc3cd0bfd178e40388471096161c325883d137e189442085e3130e213c502843b088619a43b783cd0a9627722f1c62510822564528846b0526178c4f8884305fe332e1fb8cca9a6f011429a81ba995f02cc650c64b00a2251c5f5866906ca1cf42658b97884617fa5b3ca55109926ce25d89b28b5314f45cb8846886314ec2d44125886204924eec0510ca217fa4b9c533195d23d64ee88f4898f17fc1df83bd143e305426340c5848208f408b80c48aa3078c4b982690d0615440b380a515112a2e0f1829512da29e44b986830146059454543578c3a0d5a5adc2ed05ce32824f7c65d16b525764ae88068c6718cc5b342518c3a0edc4f78250805700ac69ac209035134ce2c9857f152134c632585fe92bb16044ae4b618a6e2e5a28cc51916c1332605e89d1169e33241f84d2f8c9a213a5a0c2850b9f191431489fb0d060ad44bb85cf16810e461c887ba992b04345f242998cd219ac1b28c950edd045614c8269022a1a12696c5d50bb2169c3cc4d2b8cde321622089ba8b4316846424d2997fe216a693c0510c96295433481730dca0a5e2658d0c83c70a5c13381e30d0534962998b258c7a2c92691c18d1775287629c8a1c9a4318fc34b8617112209524a4c63f0a66252268fc139081e124c08d8ad1092e19bc335835f0c8e246a68ec53313d530be61780ee99b7064c66d4cd187c22a0c668861e9a37251c40e4d19823a034268bc075019e0b3a5bec65d16f9345632f8432869f192c1a74d138c96099c08482b503ae23a2688c15b19de04f2687c62d060214542784c57821a315a623c37f188e16c2686c0a70bfd342e40288131a1309fc4e84d0788f60fb2674c28119d1193e2bf864e81b7022c06d80c70e66125c37684210eb611f2446c53d0752104c22c888c9a0b14f41758a3c91ef161c29c895511ee139417b80469a0702dc23583f089b7329426d4cb7832a32da680c61b097a0d5a5a2c46308a22d1263ac9bb0c922eb256dc65718e92a4e0b286bc911b25c444640fb890603ea10cc21904420034002800f0ec915e656d8a930af2206a01bc037003910be217848694df29bc51c48858b7214cc10c88850be1269e1d689a699ff18fc03e89150b861a5a51cc63f122a28e208fc11f055933f6021833299f7120c34c4cf7865617ca67ac46b07e933ce3658c8311d132e653485f9095a12cc3358cb90cd133b608c847a99bf143c277458984fe20b2233c58908ce252a2aec55d03ea17121abc35719bd3396180887699c309fc41a4cdf80262b4a45dc7e308ba22ea66bc04d03a52ade1be8ab699a729a44784ccf90fe246a55bc37b156e21fa51cc6a70d321a5c2408a38999718b455b407b888601ea662cbeb102d297655d864511250dbe1b78a5c995b0ba4656482789a20d941e843bb88760eea39cc53d0be110f63148285104e122439c82b50ca210f43414a2f801a00143c048278c5219ec158813d145e1eda1cec495104e0e7265cc4430edd32ce1e38016995b16142724b4192ee28141b2842116810236046810489b7161426d4c958a92321625984ec8c9b01443264c83815e30e2640c17914e131ee2108c6b877a0faa621c4bd188531760f882fb06da074a625c53b16b930ee17b83da98270f1465283da9817011401c8c0a95eb0d945a8455f8e221de2263c57109a111de23b8663182603541e58af482db157c0b684c695a7002c00a8ad288ef172c3148476982718a45178489050a304a611c7990bb1254e297895298270ad4101873919062e0615b82b5010e2e023d1c37d0f4530263208c0897e718945f9450d8c7214325dbc63f176d) (q (ReplayFast.packedGroup 6 0x261408a492598360452489ca9d022923f64e1811491ef307c08a48e392a6045219ac4e70669234e56c81149197253408a48c9976604522fac5f50229231e5d38114917f244c08a46078c0e045245bcbbd0229228647e8114911733e408a4873947604521d2c3a5022920c664581148ffb2a3c08a47df97e604523d0cc9902291e7e65181148f3b2d5c08a46278c4e04523cdcc0902291e5e65e81148f232dcc08a47378e6e04523c7cb8902291e365e781148f1726fc08a422d845a04523c4caed02291e165e281148efb280c08a46419272045231ecaad0229178658981148b93290c08a45c5967204522e1ca1b0229048609081148b7f139c2f044df89be04522ddca27022916e649b81148b6b27ac08a4577931a04522afc9970229066e0cd81148327064c08a418f831e04520ccc1990229156e2dd811489ef13dc08a45438b8604522a0c5bf022914fe2da81148987130c08a4195832a045229ac63d022914ce29981148a5f14bc08a45318a6a0452296c4e70a8114ae32081148a0714b408a44ff8a62045227ec4e70f1913ee27385c4833f139c0cf44f98a060452260c4fd022912ee27d8114872f13fc08a432189f20452185c4e711a507662dc81148217130408a40778976045203ac4e7061501b627385c8804b139c29f402191c6045200fc52b0229003e2738542801b0e5c2eb4005801e00140068021003e18bc3c8827f00470764566810b056d0086010878a803f007c0078005001a1d94139877a803f007c3c5800f000a0034010c3210ef5007e3d080210c961e5c0078a2f001a00144f0866b0cd22b1c036807700ea02cc49287890046007c3c8855b015e1e1401287af166a23e4573843904fa07f45368a4d03721e7c304861d0a7a10745d14025800a0034007877b06ca18b4036807700ea24943c480250f221224657879b183e277c08a878f0602145463d873d13ae1524276455b8f222cba010c7a100461e24010864b003e003c002800d0ab61ebc334866b06ca10e42af878504b606d4627824a8abf0424028879117521e8c562891b014e31a22adc06d00ee01d43d0855b124a105400f800f000a008400680eb02a21dea2adc789003e1e440078005004200343bd815102aa03a412d8784864309b43b24115822a15da0aac64b02a904562ad8321116e222c64e88c90c961df43fe8115082a22840aac66902e234e208acc9d1192251c21a855f118e3274464887310621df43fe81150ab6035419088b711161e743ef8bcd02aa232a2afcc9d119221cc3be87fd0c96156c06a832111161efc103852506ee19a414082830ace0aec3cc8be50bae2bec2af85b28efb156c64e88c90c960c8445b805111161df420a88a10cd219ac1e68b211a711df664e88c910e620c45a088cb0fbe0c8445b855b02a2096c3be80f2911b192c33481731a7121262ea85d9021a07a43cc4819842a30ca3dfc2850aa3194402885508ab732a440c88c7196a21243df826104c629bc450888d117e192c2ad488d94de0c844458ca0903329bc44688a08f7f20643fe87bf111632d459788488ab70c8445b879d0ab614e45a088cb147208ac4868a5a903332744648d491032231c446c7bf0c960f2c1908051111619a43358b990ade1cf421185ff02d2261a40cccb5109232744648d49064222dc5a088cb10320f2c445879d0d4e1f7c4468ca111ee22fa6a5c2851a8935264508a6f81661efa0aaca3902aa29ba6a3c63f0cae0a8c3528698951719445454d458ca215426a1c3d701e5350656e80b105061e8a3bec03f0efa08d45db4d3f97aa1b2a190c3210fbd325e02889470c96110421c8b990bfe0d0c0b484b88643325c1904af98cce2e644bb866f08821d3c57c4321993a232419088c7111621241c38b991a7e222614182811112251a69fc321118e212464e88c911160dda4dec203056626f45c384390236246a072ccef01ca0dca60ec41718391df631f825b0f3a00e401f877d122a269269ec04504ba06fa69dc1e90bad24fe01c81be915b06340db4321864215da1e1c05107851e8e5d4893e86430c8424482b10cf6014409e897f0f7d0c8669d85cb00a2222c46588ad1a7a1efc09c80af056e0aec0ed87df158e0c84464864b128e19a4220843919e61ccc04180e101b60f9c2ff854b0f461dba69ec7df01aa01444458d3d05760ad4099813b050230c403586e71a8202d41908001014e232432586691a4e17fc2a584b89a7b1f7c69f81331a7a22846a0ca550642232269fc8ad1a7620c431f888b056e09f40ed82831a7a22840588a551192195c350869908d6124c39984350d962bbc5ea88be9a7b1f7c06a85cb00a2222c1e583211192192c33586691a4e110421c876f0a9615342ff826b014e03dc05a86e70de922b61fd88ac9a77327443988c899371a844a54c7f8a6e25a2333c6490872199a629c3a9082628d2622c60d18892bd612d8233031a27045db4a2b84b6032c11a8c8f176d21ce44580a98c9609fc317823f04d20424334866b0152109c57a4741821207622adc55b05e2329a2adc55b11962d042bbccb51091156e32f865d1935045632186130342314c08a85050bc2156c63f88a08ab7068408a85e10c26314c3018525118e2824282864314c21f7c45b83a90e82326c32e85770ab6232c2f4873f0d6621223a0c3cb089a197c465873f1092) (ReplayFast.packedGroup 6 0x16a60cf8091050623e20d6c19f012204e42078ad111f22e641c388888123014409e81ad0cc61ae44278d2f107a067c3d688070cc60e643f580af140a25dc21c83650ac61934425892f18e6151c5f588470b5214e450e8c7701220ec2326c9770ac628141b284390796191433183990fd620f44c98b99108e26ec31289b30b4a2d4c4eb83c2835b198c35c8051027a1f343f2864d12ee067c3d28a0508721f4c5738bf114da1f8421a856303fa23e414680af14a21f243ee8cf300fe2ea44f487c705d60bc41d88a1c833f06b445a819f02ea1fe21d0c3a110611d260e085c2835b1f6c40a86250e9222e44508c7d123a21143dd88a9033e1fe431587db0796192c0ba8109158a05c445a8ad9026a020437281ad077e29fa0d6c8150e9222e42c387db1766216c16b81ac8f7722a43a4819f0ff222e43ed88151106211415d82b711b21eec0d381a302ea22d42c3895110de06b468782d7179123660ff8205080233cc0d38c568423021c38f8b07042122760708ac100ca017c62b82b704211ebe3008bb08e931ebc63e819f0b96220c3fc8add05021f6c3258993116a189402883cb173219ac33481710ac615bc39e8427084609ac2ff81c309561c5c42d84dd0e9220b6175800e8fb7227463e819f0ff2220c0aa47af923a21123a0c21f042601f22c4ca03032226a41b9419f833e1f6a048c091012e074c4d081b886ef197c597419f902a067c136884483ef161c29c8a3d0442076445085ed0c4a2ed20d6c86f0a2a22a446c8cb080470144011419f98fa192c5a287bb110606b40cf825b105a16243a041ad8c5a22a20cfcc7d0cc60ac45ef86bb18fa192c334856317be2a8445a805111720ddc40a821f042601f40fe8b450f760ac409e81f712ce0ad4416827d019a092c0d6819e86ef31f45a287bb0c962f7c55088b5117219ac33483650ac6220c5f2852f06ee06d401f87af0b120d3a1bbc62b117231f41588b450f7604f43258aa1116a2e6433584350cd20d942b18815110605e45f981910f5e01fc037837702120a0459887db083e28ec0278a2b15511ebe158862b027a2bd431f88b9102a07dc5db89150c36185c11a869709c61ebc2ae8c6097e720b42c4823c83ef31f4441860903ed2f9663e82b1110606dc0df803f033e1824028813d03ef0ddc5db8588833f30844d984dd0c56184c30d84bf027a2edc0fb819e97bf31f43258b450f7619a42b182b1102a220c11087db00a22f3c44688b512aa14e401c803f147a06dc5f2813d17be0be25f2c34b00ae2f325efc5390442189463b89b309ba0ec430d84bf0bda2edc0fc819e911b22346504bcf8a7a2fd25e6c9a103a52f1611a8c7095432a8463e4b45968a22d463e8883195d2d163ed80b3113a03545a288b918fa1c0c441864b06ee2b1c4a38bc505022e84213816704d52f1663e8b990e06220c1bb8ac711d60a042b78b30968b189440a8539188634142c384dd168a186420e83dc977b01dc63f4bb38a6e25124c6c4c3031e26325d3c537122d267629d899c973f05645964b9389a212ac25681148f3728ec07445318a6201143cd4b898a220c046024b7383d216c25aec07518390b5625f82d496b70f3433649f584ba27d25abc01f00ee261a48bc62505d62d7448b83e0968f14d40ec86969687160c3c54b3983b21a5259ac53309812cbe1538cfb00f92ca61d3861e964b06542af4b21807e03c233bc67705992c4e14f890895db105c6254ad991062e8451f42ad83b214cc0f6c6970d2a17ac66c812903da24541564ad3853e0b32539c25914e50b0e12e82c300e62ab6066824a93bf169428783011726277a551c25b11f92a7612d8195132d2a3e2d58a6f819a01f252dc0b10961089e113869c81cb14ac12a4005800a0392526c0051a21290e0028b5a947700146334885800a22124a9c00512a528e60028ad2945f00145a14a27800a2d1a469c00511a520260028808919300144644a03800a33ba3cdc0050f3501ce002807284a700141294143800a050a1d3c005074d19060028640859f001416742d5800a0b521a8c00506a10d4e002835285a700141694347800a0d1a14fc005053d02660028098922b001448a42a7800a0a9a484c00512111b0e00286c28437001410d48e7800a239a03ec00500f927ae50189eb0f29280e4a3800501661e0c167843514060fcc1ed4a03800a014421a80b30f060b3c501876b10120f6c30086030c4a1dd43b28a270c9210e433489930f5e158c00b84130d4e1dfc3b18c7b060207643c286950d8612642f74a27800a02bc0598783086a2024312877517aa2fac3928c85000a02cc3c18435101218943ba8beb059e0f6c39287af08261d8c28f873d05b615c45e34a1b97d602bc335866f0c9205cc6204a03940627ae05987830c4627aa501c62901661e0c3928795140618943ba897717d615c450280af14a22ca439e4a038f2a00140598783140a10d440449eb8cc602cc3c189e1800a0d4c3da8808875b14f41d68cfc93bf0c0428a85a5178202dc5cf8402872f14cc2958195072d270e6638d2089cf16f4152869a82db139c0b6455d89ce157208acd1d022926fe66d8114936726cc08a45e38bc604524cbcd37022925ce4b981149293252408a498d9a4a04524c3cb25022926162738aa2910b221408a495399fe04524a6ccb7022924e65ef8114926f))) (q (q (ReplayFast.packedGroup 6 0x284c29f809910fe1a6c316886e91b318b466748b982a6219a40cc3a308aa127a0d2c8b50e420df41bd837907e61054209887f0f66219c184862d1032221c28f81a507e2297418e80bd112e00b4412894d0fe1069628f81a49033206431687210efa21ba45ac88f11530cfc19e833900d2019c0318153027a219c4548b150a3615dc58748a982a6219c09e872111260cfc19e833900d2019c03185630ad62c3c442c50300ee25a2441c56b0a36174a437ca5d112d2036390889306fa0dfc322880c903314540d2c63706fa0dec0d24815875217ca406c6290d011fe61be837b19951f6e20c815d095118d631a8a8a8f7718c454d47a18c622f0a3c4c63113bd1dde1ff88f483c719440f1438185620e023aec64b13251b7631b86dc8e6f01bc44244db8692136a2c4c25d0b111c1e12e89728d7718dc5df402b8a4e00aa113c25d173d05660ac822688cf1a8423344e78d52139a35cc07114991ad629c8a3c8d67115c63240918d5e0242244c4890d691ac624486b88837122420d416189120582234c48908d11076244841c894f122435d43b189120ec21dac489076912162448484833f129c0cf44a18942067a252c4a5033d128e251819e893f127c0cf44a98952067a0adc15b033d057e0af819e828b05140cf41498292067a0a5c14b033d1136226819e8897112c0cf44498892067a0aec15d033d106620c819e893312640cf43af875e067a24ec49d033d0eae1d5819e87530ea40cf44818902067a23fc47f033d0e8e1d1819e88ab11540cf445d88ba067a22dc45b033d0e7e1cf819e8d4f1a9c0cf445988b2067a0a8c151033d117e22f819e8d5b1acc0cf4415882a067a22bc457033d1aae356819e8d471a8c0cf464d8d56067a0abc157033d13d6358819e8827104c0cf40918d421ab404841f7802a004c005872482a7054c29184f50fe204f41bd8379162a158c0fb887b0ba2221c267864d0629174631289b283ef0dec1bc8407062a0b5c16e84df110d054e0a9819f09ea1fc4186813d111e14cc0fb889703b21a9c47683090b6a130430981930f0a01f21f5c3090e6d07de326870682a701443aa840b06f60de40a982d703ee32ec44741f782a6225c27a87f1061a04f41f5851f110e1e84449875d10f60bdc0fb880c87d7054c16b840b06f60de418a415389ea1fc409e815310f60fac44386250f390fae1bf83790a3e0fac44785d30ad61742390c80d04e61f4a1f5c40b06fa04f427a87f10a66225c0a9887b061a0dec028887f06120fac2da83b70c0a1c820a9c40b06f60de40a988870a3e24ea0a9c4f50fe204f4297875d02a6224a3aec40b0eb9054e03b837f06f21e240a9888f0ac6148c2e944f586f60de402885290c9a0c5427a8ab710f51d7621f8b168eab194455d44f580a20ce41be837b079621fc1f583bf02ea05c427a472186fa0de44b584908e0f0df41bd8051157617ec1f5887e8c9b0ff443f44f596ee0b920d2c3eb0bfa11f209ec37d00a204f42fe872109ea21ec0d2819f080a2c5c21f85d18fa6224c139880c89eb04f4256888709560dfc1bc862505d613d4447850f0ba6158c27144f58ba231fa0d2c13d095612b444384f5112e06944478707101a161c3268c7f0f6602cc43d4707827a17f41be80510e410696244813d095a221c25a85f906fe0de4287875d107a06942e9833f067a0ce40bb87010e0e1c144fc87550eda02c4222866b0ae91d76406826d0fa513d609e85f900a22aea09ec051027a221c284847c827b014409e888f0a1e11f209ec75d0fe214e41bf837b00a211f427a851502f2219c3bb867b14ba1eec3fc881502791eee3d987bb0fb602423bbc05110321fe43d9877710f6102455b4819833e20643d9840f108a20f444b86a9033e2c5c21a8b6f112610fc43d88eb05d6158c4f44845881e2b5240cc819106308844064819808a24b240ac22913e91fe629c8419008a0ea403a83368fb702cc3bb887a8f7709c43e9477780ea314a3aec0510a2e11f22e8c5871019069628b805108fa12ac2e8888f0a2e0dec1bc880d0b0e06943d980b310f631fc4338411163906962e8888f101a161c28b837b00a20dfc27985f906fa1a0444b85fd034a067c326872190ce21fc36ec3fd177d193635385870752106429b85f310321b0c4738481094d069625581a510ce14dc4b4887b080a2c5c21a843f15b6224a0d2c37b06f2102c0d2831c8ba3145c1bf8379040e175a23ec37b06fe13b2107c40f02722b4415d820f0cde19ac24b8a1b0c920d7c2e8876e841f04e4207805115a202bc15d88f903b6110421c80330d920d0c47889d70eba1c843bb8165041e16c402f80830e6613d407083e908f900ce20783870872110409c8ad1057623e463a89bd17361b540198c568b5331cc4754391918605d4400438b97d634aa06dc38b0882125a048c0db012206b6607884c81b706b43f2819f12fe036a0d6c091035a067c06d8139161623420d6c9ab04e62d240cf40db80a204f40d6409180a204f404880db035b0e443e240db833e103c048813900a22b4405782bb11f2076c05981ad01b61914502828b051e25dc5288439088233cc3b787330106152c23780e1018e1bac36e85fe81b716a40d6819f012204e4028840f15a202bc15d88f903b633cc39980830116038424b84390882192c13f88eb18e6036c2a583e70bfd) (ReplayFast.packedGroup 6 0x144325894711d6264c0848365069e0a0423c820704160afc19e84230e02203a23cc8a30a1e0144475894706ca0d3c13f8829050209f421a864b02122e6454f88a7057627545738135085e19c4211847893ab04b43eb8811114601443db89d50fea05c437280a7014a17fc13581c30e3201ac044808113af2afc2eb49d58c7e096c5158a4b134a04945bd878283f313742f581f913fd26f623f88908b3b17240ec83690be216741d782a710e525c629e8970937714f41148a1293530ff423787a0930f26c434b496f83b207b4309896b86120c821d0c1d909fe0e840f6865f0cba21424b4c28316d1253615584810d3124ee0ec88b6925b09f415388e1075e07642f7491b8c5227ea44ec6c30bdd052e0a5815f00f916ee20f82b10b760a1448d8ad68b77107c45188a70cbe249c44e88ed08fe2044451889f0b0e2b1c0578ad70c9619ac4758365022616ec3fa827d04fe14e4500869891db204409c80af15ae2b1c15b88eb0f4609fc47649278cbe22445a38cab08fd2276408805101aa1424256892702fe04e415d80af02ea05cc5eb8bd5158e0adc390871f04fe020c3998cdd01c228c444e49278fae09cc3f888a4923b04f4577491b8c8a21044bb866b06ca191431482b7056a021c3418abd0a9207742c748ff87520cda47ac58d0af621423e9c967056e021c3e942258d3618fc48a8695167a089432f8850902b14f440a48ed905219ec3fa822100a2172c476864b11e21edc0bf813911f219ac15d8281050610e422080af0e42220c399808301c215342a5826b0bfe04461f3811091e318fc57a825b037e00e401f8783122a08d448448ed8fea14e4299889f0ad2083c693411382e21b7c2a6826b04ce044c05286c48087010c0dc48e98d86204214bc051052e2f52473c05111b10566295815891b30d0c3b784b91a1922fe028843d050a22fa45cc365117122fe32282b5056e021c0ee8abd10f522e62a4847c916b075403e48a985d611645f747298c4a310c3944897878a1124431489388aa112461348918a6a2ce2432c65d10c9223e22082e185c2223639582f49113242c61745a98b3e0c82031c0630b510e2e031838a910f018c63a488380c631ca108c0630421055603181548047018c011488180c6223243fc06314b521ee0318cf290df018c6a0486780c62be2422c063192d02a603180a8907b018c69c483180c634fa412c06311111e8e03187a28b5f018c2d7481980c62f623fcc06312dd15960318564898f018c263429980c60a623f8c063195d1fb60318c948fa7018c689434f80c60d3a3d9c06319711dbe03188f08eab018c5ce474f80c62a0239ec063160d1c960318b808e43018c47446df80c62c32258c06309611b6e03188fe895f018c25746d980c628fa106c06304191b3e0318c308d97018c60c46c980c6305235fc063173519ce0318bac8ce3018c5d0465b80c62eaa32cc063143d16ee0318b508b6b018c553458f80c6246a23ec0630edd10be031873c8687018c1a1442d80c61afa1ecc0630d910dfe031874e86fb018c4f3437b80c61b3a1b5c0630dbd0cfe03186da80d7018c035433d80c61b6217ac06313750b2603186ca858b018c3f642bf80c629b2150c06313ad07de03189d483830e8c25441a5861223da0acc195117d054e29187ee827b196c32c86130c42054c009801500160b3c09e84e282a7184c310858f09c60bd41b38375034a054c4d881c104e2190c30a86170c260ce40ac833d0c16185c58941c183ee1884309858f09c60bd417484dd034a054c4d886570cb219c4138833906ce18a4321860b0c2a185c30982a10d720afc16282c9140607043e58641049a003c0fc85ee85430dac1b386430c2a185c30982a1067b07043e542a18c2e184c12c82a1019a032c21782cf094a106c079833d009205bc03881cc867b0664123800f04360b32150c2590c16185c12780ed054210bc20d84a4838325b414a8a79016e09a4133817901ea07040b780ad068d0ce63eb832381661e920fbc26f034b303c3df89b082a7196c32c86130c42329433984e2827b1644543410b87560cc2034c42d1101019e05987a880c70cfc031806906720cf4033810b10f61fe4667410b80a222e423e82ed034a21fc1fd81530c360df41bd813d0986042c3928a430fa603f4448892282a716ec443815303ee223a0a9c33f00c601a40338339067a06941ec87550b76221c0a981750fe1054e09e815310ce13fc0d2872111260df41bf8c1115a2225c09685b5130e25241918179104a090443f80bd035e1eca406c2ed0c1e0f1c1e282d3148614fc4924755917211f60d2833f067a0ce4034806700c60f643aa87b3101a11f23aac5bb110e07dc447813d034a103c3aa889706fa0dec43f83f1034a211441e8721112602f44128ca70f3d203621a8bee8b77054c433813d0aed11f658b81a487b30fec667437986121df20d2c1a5101a225c35388b483ef1c84449837f06f2220a0d2c721034a221c23e8153027a22a4433888f075205d43f888310b7621ba0d2c8b5034a22e4312841305d614dc4be83d903ee11544938a0887b310a421683d888fb0cfc19e833900d2019c03188d8834b22e423e8625116a069440c83a905d614dc24f897d089207da23ec88711ce1424256862b08f9239e39088b5034a206445c84ff0752127c0cf844903ee)) (q (ReplayFast.packedGroup 6 0x1dfa1e8c25b007e0a7c2c482cd046a08cc01c834706a20d4c1d386090c36005c1e8876b0d4a1e54325899319c61dec271826d0b350f4611a8045046600e43b183b304b61dfc288805106020ff411243b384b614c4295819511921c1c0da855f0b1200e401f8641053e186c304861d046a08cc445877506a61d8c1a88347016e03340738c87076601f460583fd137e1e0c463848705ba0ee41e8871515451ffe12d81b50b1200fc56946fd87b60d9c61282fb00de025c31280f301d6242c12c80d28beb194414283a080c7206c03186fd1199018e32585f500c623043e0c6690ad20a5c33940638c961f043ff8063114620cc43a853b05d62434272483380c6228c31284c90f821ffc2fa80510cd610e422086690ac626cc457892708f91f0632585f50cd219ac1b28439022517d603188a30fc2116455486250bea21d420982eb112e30ec4198cc9103517d62fa89290a2e0684554806311461f8452387c1061a1044016800f1036189422c864f18ee2ba41e283e105ae32c44574929955217d403188a30fc2116452387c10ffe24a456086690c92191c337842f06ba0d8448b887508222adc18a49178a76245a560c4590a2a21d455fc41310c618641174929955217d403188a30fc211642b18abf0a0a145443a841312512afe2b1806311462aa431284c90bea1f8422c8a470f8201440578a8b0d7a11640b184b502ca20cc278841310ea2ade18088ae9517189417b8d28906732cc1ee45f591d60ac45238a8b04c6018c45187e108b2158c4ef88330a562aa403b8ab7157e17d46788016957f18941e3823519a12ade5a088ce9553291c55487c09517018c52387c115162aa63f888c09517228c62d85d0948f018c4518a4715162aa44ef883310362adc3f04abb86c60d7c18a4ab78c4a105422c8c3b12160f6c4ad8933002e32941d38a570c9e003c0cc4aa99446018c4518a8b0c4a291c43a84150562014461d890b07ba202445783fd04a202a4419414982b6052403e42518c1e096c0f7818d06020942545c8811181291e03188a3082a1f8422c8151107e291c51f825b15152a9e0228c1d00ea232a169c3c705a52a8e21a84a0896f101421f880e80c722bc5f688cd0c9601441fb83b9101e2a8c0588443087617fc25b80629547192c550c83d11d52a6e05983cb087a26c2545c9df10652a060ad807c94db11fc2bc4a5d875601f252dc5790e6d047e34a8699122a07ec08f4a51882629361d484a892db02f44b64a49882a115c4854a3f8832292250dca1b0fc528c614585ce943f0ea42f44a1b84de1f22509c3bf017e0fb21ccc3990f9928262a48668842f085c5014a01908e1f74136881693ff01dc26e49fb808a105c07949f58d5a057416649e98516008a4eac20516b126be21686d092df0e8c17c49678b0e22da014c0291a69254e1d48151083212a24a2c27d11c108be29d894483df14ac0ca81590a5e2c94303812703de08643a0822e924f191c334854b8a9615242b948f58b3e15ca478c30111db339c37245cd88b21f92285c301095a0b741fa8a0d0e3a13b42858689062a04640f3854f0b9a311a474c1e7188d0abe1bf82ae819f032c64780cf00f9231e23c8b128f37172c3cd88d114d202c44078443079a172c02888bf8c9623ac6348062901f02c4534866b142219bc323836311051e6e0488c6316dd1cde31184570cf11c4e5b58ba9059207fc14382b488f308cc11a876a880710e42c742258b4a2d3c2018c3d09e506f60de822511461efc45384790fea081c15d8ac5056a0a0c0b88713026a19c2389c4790fea014411288a30a4a05d40b88207056a0a0c4b38ac505761c4c0408ad70dca2bec3258b99014e1c443a385fe8e270b2461c80a715ae211436c44798a6a11e43db871304fa09fc414819504b62a8c44589a50c2e08d40668783135e254a389c2b503fa008c414819504b62bd40da803f007231345db44798e2620a413f84788e27068411288a3158e02bc23c827d050221cc2dd889f0a5e23dc56b8b9911d6251c2b1856f00661394217841f10a20ba418445bb97aa1cf458482c888f30e843258ad68743099c15a82b7015e075c0b388f30e790896112879b13be20a423c87b7124e20441d088f512761fd223cc7130fea20441d0c2b10742161c64943a18a6a0e844b7801f192508962dd88a703b2277c4148811044a11fc39b84790cba0e8c428447991ea11e4112473783b21e144a983af11d2204447a85ee8e2725240ca825b0c361cdc46345bb95e6229432585cb00a20a1445f86828ae714545bc4479890222720dec4790b9606f4562817502e22b5c325894711d60d940898341084e15cc13587690e26070a0dec47900a21fd40de889f095a05cc40885bb101e352c453480f8fea06f444f88110cf6203c4408beb041d16ee3eb80510dca029c2ff864b04e622920dec9d50b7606f44088587102a23b43cdcaa5114d06f62dd87d713aa14e43db804511e2229c14281bd004620a20dec25b199a24fc0de87830322032c3cd48f18f6e14e44f4827f11e220a24f4c7b7008a14e40dc88f102f2272441445bb93aa14e443585150b761edc3df88a711e2279e41489df84fe008a2ddc86b0a72172c58f88110b76161c35a8a1d0bd60b5c1c48367063e214406f85b71616229a4eac221102111e623c8ad6901f2bc445244799146) (ReplayFast.packedGroup 6 0x18ac59f8b4f03ce05b60b28cdc811f0134056862b01aa06840508235011e2edc45983fd0132059435e850b0dc90266687871d096a1af2047c62b007e032c12d808f0d7203a2047c03f00d3032c11a825b0c7e0264127404d809a001441d80cb046a096c034808f10f218fc091cbb7049e00fc04cc27d18d9023e11a80cb124603d40028869107501a6002883b01aa01a421e887880d328ac3e8404d824621e4026876304662bd45db821f10150136405812310f2023c12d898100d2013443580050132048c43c808f04b606cc05b80cd10da2bac03e874108d626dc601824702da335c26c8591160609e20b6c55d039d0266034812310f2023c12d8025037606fc0c8880b0e8203340d9404d824621e4026808f807200fc3b1805d84662eda026c12310f201a412d805d032206343b1804d176e09140d5404d811e0bdc00e804d1015023e0128c031015017609188790c7e01a412d81b503760094312805d0ec608cc4d28a5f176e026410f89c50aae2a0c58283d301e50176034825b0376009431281b5024621e417b801d011e2edc30d885509c60dd421a81d1128e017423288768247001441d8069153e21d2034c06902461d8a0a3c23315ea08ac5db4123800a20ec315880b04422bd40a34069800a20ec2e581a10246247c29c862b00d2051e6a5887880d3001441d825b0072202c11081b5032218ac056814710da05e425684ef0b3e18fc33d80d503420734435806901de03a420a812d1a4e0adc43b827d0122261a034c86d0b3e202c31f84ad016e0334122824700fa013400e82d705e613442a781730ac6074c0b681cf08d60fb41df8069077a0b14005848510ee1974353873680d3107c0348623058a21da0e7c63f0d3e19744d041cd832218fc33d81b3016e091c4ba846b0d3e1a6c32189b10d4e298443b41b384b606ae2d587d0828f00e412d886d07e60fec5ee8a8101e5048e12d8901127e22b43b140ad84b6141428785150a1221d443880ad12aa202a056c03f007201643b18235176e21e4002883b028e032c11a803f04b6248c05689e31132183407f8728815b00fc12d80ad024606dc0c8807c828f0f9443540ad819608d412d82190356049c091860f0159016612d8233031a297c45681eb0432088409386011886073200bcb3f11d22d3a002c25b002e01640748147002e001412d803f03562b4a02cc1470322001402c4147800a096c3ff8073057a2ab202cc0cd048e265403e4017842e1622002c005002e064402c40cf87fa0c0428a862b167d0166501825b044e29bc0764017828e096c16181b5007200fc14f89090496183406580cd00fa005c3bf816f038a204a00bc3b3028e096c16181b5008a00e401f8bb7053e2424306824b01961804066807d000a009c00b80590c1e033c3b1816f038a202a067c6450cc60ecc12d83fd135219ac3568435019e1e241ee88a280b31dac0b781c5103d005e1588017116621e446883fd09ea2b0c1c98b8c802f02dc00b88b104e21abc19a84f4802f005c43b86af09ea21d41fd846f0c65005e1fe801713521ab42434017935213d2002c3b3000a051c12d82cb00b2011420b84191a7a0cb45e7853b036a14140bc818d03662edc4b286a50d3a032c0e7826d0096205c3c1801713ee1e520e7c7d70fc61f844fb87dc8367122413887e5036622bc53888aa836711bc21b87e080b3051c12d82c105960ecc31583f300b20f2c20d864d13ea13d4067887510f221b42878225189209b440540cf84b60ecc3158487036630341d9862b04b60c043c48a0d0fc202dc1b9824f127a16ac30780cf002d06ce53488b3119e0fd4180807b17320dfc506875919d9016612d82c105960ecc00281b300b2032c06680e7036a06fc0bc8191031a0f44012807d14e6179c34e8253009601343ec880b0e3a26a446240598366051c12d82c105960ecc2148059083627d427a851080b31054160825b049605e40a3824f0c1e18044b2893d06e60b2c1d9800507e603a458d80270072094c02c86770d5e0f8418582d7039e21d44388a7110f1073e18f831b07262ada02cc25b019e09ec02c83e105f631741a581ce80b3096c067807d049201641a58bcc88530b040a3825b049e183c3008965127a0dcc0d982cb076619d428889f50bca106c0df8039007e01f443082fb07c20924129c77f0ec626a43b5424984b6033c05680ff08d106ce16082cb028e0ecc12d81b3036e22b40df893f032200fc073807d12121834300860f1842138433a8d1713e214420d9c25b05820014124824b036603a2124c4d30a72096c16082cb000a0fcc1d980cb019a039c0da894302f20644124842910d6228c20d889b0c9a2e2412988a68853105431284d71a86138c21486770c2612f424484fb0d3d10a6214848489af1894545880889a714e40a3825b05820b2c1d985630cea135c2698511019a039c0da8179032209244c28531082a12242af86150c86197432f88610cd22bda2afc61f0d3e0f142424531914a21ac451889b171219a2288c3f312ca092c2448179082a229c452886b1146226c32282538f76299a0a3c25b04a6051c0da8589048a03a2243c8cd11a221dc3c488b087a327d420c8024828f094c12d8073028e033407442538c220f440d5825287a308d41198039007e0a7c02287630766184412d858907a229cc4fa88c71352))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c18c41f38f52201c0338add053a14940f781a903ca05e457e8ac9021a079c40b82390162204431287c903e6207c31f824910321b64205899909d632fa124c30d0276022422c84150bae256c2cf8813061213e41fe8b8c83e70c340bc81f30276022422c84150bae0f744ad859f0b4a0c2430784f883e720640f986d883df201c028806715ba2b24086829d0a4a079c04081ef08ee2cec2da833d00d61b5437386fb01be04fc05a80310002029c65f8a0b0a92169433e84b90bfd07be403806703ce0a740f78ac901022b740868525158a0b241bd80df0daa1de401887ed197e282c1c9840b0a920c542d9822b8602204a0f7cac901022b74086852503de0b2419e872b0daa1bec06f813f006221bc205830f14162aec17241ef83d217542eb817106c60c4c17187270e5a27e436b80af0061079e0ba8066837716c40f481dd056905b622c87c8824b13b427881e70309043e057816c811b207c0488583193e2f6c54340678fce201c028808d10220f9403380b3103e096c00883f703760494405851f01622f5428587c90dfe06540a3809f036a01fc0a68c8f03fa03cc05b82bb08362bac087813e824b019c00883f707720144022812502e62a7405884ad0d9a17fc32a865306fa0b7c41341bb811a20443f38067100e0f9440f825b102e07bc022853b1196333403a87c9145606ec3b28191007a02720f7c817011a20443f380670022202c18488f70162093a046c7e700a209243d48011011a20740f78817154e202c18483fd04a623da0f7c64b0f822202092c51b0a12206c0a3822b127102363f382490f52004404683fb03de0494284851f153a202a0f7c7e70022096c0288817154e07bc40582538602339c127ca930131049640387a9011a2a9440f8623049e202c022841700d2049430e8233151a1d92127c8070f520044046817300a225a4552881f07f6096c1e5830d0612093c37280a7014a028c67383ed060211b44698195028e206c04f807f072606d425781fd0ca6176415a856d05022c42127c1250c3a27943e4412584b62edc5e8803f01e628ec3e4408d8f52023440f81cf100d02363118a49082a115c12d86a304ea27940f581510c3a0494079808d176d092613b88070492093c0578ac702e600dc13e82850502207c2dd863f0cae1a8c39b8a6d0d3100de56380af0742195415b82b5026a19c43628036849f09dc1248457100e205c127881700a202bc56386bd02ce0e8415b82b51a8a099432a881f01ee1bcc09a8adb067e080c40d424f827a09f4142881f0c7e1a8c39b869908fe084a124c2770cc60f2c40387e7081e04e455282bb103e02bc31f86570f922b1c15b846504fa0a04124820b0b760cfc40b874b122e202c291840d07262e1c23584210d3e111c2cf83650ba5092632b881b0e42024453e8732848f12fc11742278d4e2d1a112c2710f91085e1fb8812842715f45c741eb82a2105422c84a283c70d8433641d78c9a052c16641d18ad2057e2b88882823b095c12582cd1a32057c08e8007036a289c02340538a7a014a04dc41705da026c01a41cd84422f3a0d9c30909f106ae17f8b7e813f00fc01c804500a2004412d867b176e24540a386090c3a0e9c12580ad009a02dc07383fd06020f7c506809e828f0654295825b176e245430d824b137e29ba04fc0510022096c11c81a1114e245412580b719ce06aa02ec37f1771014e022841911fd012e2fc8268806f075c132402194aa1f8a008c011046606340e68812802300dc00881d10c7e096c4098021046a2f145db803f043e012c00382fb12560bf2025c34b06da014c5e64021902600dc0e8825b00ba0b3c01081b5136e1d0448a8aac8043204c0e8805d004200dc12d8981002206543ec8a3b013a03cc601832b0049008601b801b05ae004445581d104b608840108bcf036a02b4256862b02f213bc268859f0ac61f6411081d304b606d40df89810c7e28ec04e85ab013e091c4d085e7186d00de02581b3115e14cc29e881303a2051c0e8867b000a210c12d808f00ba1dfc3ec898100aa00dc04e41b39026074431f825b036606545e281cd0c3608cc4df877f136e245403e80cd111507360e8825b0c7e2f1402e8bb7024e26dc691877e836706cc00885cb00960094022825b08322f740e641b38b96012c0088025115606cc20b889b13ee078c3ec41b38b96012c0088025008a1e4c455825b06621f640d9889b13ee078e13988b0836717dc66083b48097074412d804b176e00fc409821f037d012e12d823504661dfc0f1823504661dfc12d8813127e084c04e87d88023074412d8011008a14ec4658ccd00ea012c45781b3075a2edc30d8609046a26743bf41b383a2096c17783a7176e2f440378a2e8097074412d8045119601d429d850f037e07f402582ef074e07ac5db404b866613941c48a848023074431f825b00960044119818d00ba049c5dd881280970c2447b81d10cf60014421804b011e1dfa025c04b0072096c3ec81b3013b096c547404b8072096c038809d0fb228ec64780f30fb2012c0388a3b0072074412d841b03d606fc42f8539093a126450b8a1883d7087c409409d85ee2d8c3ec403d97f6027401e41e39806204a0e8c005108622cc06a81cf850a19443148aa50d0a078c392405d807200fc02e877e839b096c079815b00fa06ce4c088128357) (q (ReplayFast.packedGroup 6 0xaf6033863510090a7e44682e2845702cc0588067100a18bc11587e7053a19ac4078a110cde29a42fc864700f60b5c2b1856b0ede0bd440b81650e561bb427282e3018a343c297429d853a0f340588067100a10ec221862f117d0a7621d8443079a02c403388050c5e2e643b781691a6108ae11583cd088610ec0ba80b1053a30e40d1429d80ce201431785ff054205c41a688d88457203c335864702e201ec3fc41a38c8e050e32482f4823b201c03380a91009034605e8a9681831bac10481a3067e03140608240811b18bc28b89108083106402080f280cf019c04680b30f921ea41388005103a05543f3408d811a034413e8551103d0346068814310390346068881b011a207c0338051056208ac14e8005125e095c4b9829f101614544098301057a26a454a86ad02f2047214fc067056224bc40d825712e600143d4856300a214f4161829f10250b0e3568814853f10042b1864516a611bc2cf85490b5a17b41c48491092a0d9421c8137157a2c4214ec22b011a207c0688811053a273a0abc6ad02ae1164528429d9036158c3f3829f16c2132440d8563053a014440582bd10250b061b1835f063d0af61fe83010a962aec23e847518d50a7e312878a853b14a4290851710162ef440b422b811a25dc40f40d1811a207c0a1881d01a22f9c40b40d1811a207c0a1881d0c8a204411580d10a561694558881316a611d440e894711d62e6412cc365085d08ae312881d0c3a08d4119876505ee3242068c29d0c4a014440f822b0b9603442d2825902f2317c279881306020a7a12cc5a500ce093412a825911d6158c3d480b70c4a204c2008bc1053f202c175821681a31894264881f00ce01dc30f83b7078e204c15e82590f52100414f8255016e034448980790b8e151c4ee8169070a1d1a14fc3c700ee0a7a15ec62500ee187c1e3824d053f06643b282f718be216a14ec0670a4a143c3f3852b032a095c303824c84f708cc646422b80ce185c305822b027a205c4e7825711fa3204126422b8c86185430186130b96014440e822b0fce2ae43ae8ca7128e23ac5d18b99102e0bac0b885630ade137400788e70872109c20a826b0f5209260578a888457182c30b822a811b2044046824900ce206c31f82a304f60896112881c84f7019c12b89a50cc6192c11582350eca264c3358817086a2d2a115c81d0c96019c12b80050f52068402888fd049a143c33481790ad602bc40b89470d7a10d40b4891709e208ac405424984920234408881b0fce18fc033827b06aa197414e881d0c961d7433488170ac612f4312827505d60bdc1d384dd11aa003c1db83a5108a193214ec65d00ce0a8c31186a5128221cc2ac8555139e0d6c41684dc84f7206c31f867b00ce2a1c1e2865f04f6188c352844f17b616641f084d505ee2ca213dc3c5083e18fc028881d0c9605d433488170ade159c312827505ea2e8c17b8c3907ae0e9c0538a7f19a10926408808d04920d2c1a4806704f61f9c14e881d0d4a327c516429d939e329413a427b902202341ac881b00ce068400287a90f9209c4231881d0c9619ac47580af1732264c21c82c505ea205c48b816502d20f0c4058d0f034909261a583491036019c3268249102e327c6528279903a09d632586250cd2158c10b424982861d7440e4143844a019a046c811028602320f3c6a909ce052c25241898d521a44240821b0bdd023603381ef150e079c046881d0312205c6528585042f251c21a8d288313019c0c4879f0c2625240ba87e683df1aa432e8be8831312b4046881d0b960d640c441e7811a019c35482a30c0618944a088170b6e2a1c1ac86a9168e12b440e85cb0313192c02886690ad217fc05389470846220a0a1c81100ce1aa431f82a300a2197c34c8b4717ee250424183770b3e204c10d81890286189440b84ad0ae6202c4d389ce8287062431f806705461aa432f869908fe023440e848304362fdc21583c50c961f245d18143064e29cc20e4189811a316c40e408d80ce1aa42e582a30cf6014432b8d47045a25042cf85b7011a205c25681890906204c0ba85730fce202c12b8a268313188c2bc8a8708c219e2033c189103607bc10b80671022201c048881d087e0f94353881e80cf085c21a81ef1022062440d81e7102e019c48e8248842f07bc40881891036079c40b8067100e09d44058537042e207443e813d0c42024448e873f103e18fc0f685b70f92119c2294217831207bc4088217101d09d6203880f0162207443e873f103e1f240f9821192d21e8a0f7c1ef0312079c03388170422251c32586690c4a1ea440983cb1036158c1b28951101605c4089878b0dca0f0421086dc8423084440d41ef8312019c0f78806842320740488211123907be0f7828305022c9c64182c88423119413a41ef856e0ad464181ff042106264038067053a14945648add021a07bc0d48afd03ca0624129cb270ce106260338807053a14940f78add03520794564810d03ce205c3d481891016094c1648c390f9202c4408862505d633dc20b883f07be207421a8c2907a9094e5648525027602242ec87c90ac622a440883e5103e07cc124c155103907ce31086a308be252a0c4c067100e0a7429281ef15ba06a40f28afd159204342e581e7102e068411c830d03e61b04385833f031204ec0448d2d001e175c2b184eb09ca) (ReplayFast.packedGroup 6 0x2bc3e48bd502ae192c3394009857a207c195880710160c6408a881d053a045440e8a23057a207c0b6880b0656201c033880500121ea415c864d023a21cc13e89d110250ae64058115103a00243d480af0c96045440e8b9902da19a44c986730ac6205c61c862513661f9a0b6c115103a202c18c82bd103e019c402832b100e0ae4173864d02da00243d482c705ae10741ed416d865605b440342e78656201c173816d82da016c3e4416d87960ae408a881d00ce20144058319086a19bc2b5856f173219ac32482f50e560b943d482c702d90b9e033880510160af440f800905f90b1e3178515015e09c44e980d9005a2a4c12042b990160c6408a881d057a207c1958807053b206c354830f086a045468d42958c4a34a213cc64512ee15a42b88a05052e132c5cb82f484ef19642ff42718ad6146c5e3423782921282116c413112d084e0188686841b0ea40cf4103800e040a0b5c16b04e2346a0b5c05b102209c414e881c80b7084c02d825d0fce05ac21a820c82d7016c12e87e7042605ac106c00907b6202c1758a2c8157150434f405b829e084c07680f300ce02ac106800907b6041440582ed05ce016a109c41710160024106c43502d7119468d41218ba60774106411d822a207400487a9023a205c090881b198a264c05785f90c9205cc364851c8243019c4028115103a00243d4862f023a205c28f85cb024215c42b480af17aa132c44181a302b717fc211866a8243207440b81210cd219bc1b08ba4824320741e58cc50cd219bc324842e823b047413c811580ce20143e4827102290476652811d103e019c40280090f520a54409806713a2201208ec62500ce00243d48933023a048429a830b0c9a342c403412180121ea4409865f08fe019c40289d11a1209f4403864d0d310476004830d0839036e3048b708013036c40d8009103a04743ae8816823b002440e80db10360c642918b99102603541e584c90c4a084c16b811d194a24cc20a8393062a0c0432586730dce21141df80b4823b084c31280db1036002440e830d0612204c18c8067100a08b411b811d07ba10545a6881f0242170c3fe852f0339047617b862500ce20141848813078e0f4c3b289b3023a2d3440f85c302d61ff208ec067023a2224024806f02b60e0a08ec11d058e057437e84a8846f0c64409830d0612036c40d8009103a084c11684bd05ae18940338523060230ac18d8415004e222426e800f04ba09da116c2d700ce201431785231732158c26c89770cde19a440f85f90bf6192409088df06021aec18a868907de04641ae858e84271894004881d01b6206c18c85231732204c1ed83e1082a18641db839309c6158c3378a0b0ba611040ee88670d762e345e58a748013188c0048817045a263c1f082130c32216a116c009102e04f4311881300ce201411b881f169a105415c8213045a19e211bc3270012205c3118067100a0f141098236864f002440b82d70c46036c40d8523061a0c24409831900ce20141ee841507260c541808535003208de4a586a5022b277c40340198ac6136426a85a90ba5002631180db1036148c186830900ce132408a881f0cae0cac40386a51296158c19382d7129e134417d8599095a001c0048019046e0f4c2f143278c46148c1ed898f07c210543078393064d0cae03389df10090c9e32b85630cea174c2cf869505971a5c0948484822b132406d881b061a0c244098067100a2d342838115045b13d4403828b00ce008c4024115882a29dc1ed87370033301c30786190572188c033894f150e0bec2aa801909f20c8444481b10a89036e06d85cb061a0c244098067100a0c9c04888170a3e05d43f38115103e2d3420a8a770572296a08ac6230b96252c2b18579131e0b5c5c940db902603541e58067100a18bc40e8115102e05cc165881f01b605e43e486e5014608b2187c30f0f910b2e0b9851f0c8a25dc5f584cb098d07ae23586dc822b20740338805061a0c2440980d506320f2c31787c903d6207c3be8301059604520f5c067100a18941e58b4d13d210544038c3b12161ab43b2816303d50c9e048891c86330ff4409422d8992273c186822d03b20c9a116c17302ea0144409830107fa0fbc1df83190229036e0338805139209f411680db103908b6198822c81b713244e7817300ce2014199840b01b60caa199c067100a0c344e4827d065a0cc638e8812865b1a9c29983ea86570c3403388050c5e31641bc8817145a33140b987c117aa1924162838a8633102c11583190dc90c3e0338805022a08ac408830f0a6a0cac0bc89c904fa2d1c30986170c0618543218cd10f82205a195c1d916ae273c193c53306121302187c80b022a08ac1878812863302bc35e83138c961f0206dc5150c5e316454b86e511e6035c06d81a3110e19a4259854909dd0c3e03388050c5e1ddc18082cb8b5e339c372816501310456115881108b21a9c08a815710160c3c0b281690595055e353845900ce055c4a988071a161ea2187c067100a18bc409877711e10c2e0338805082a0bf640987770f51045635388110a6a0bf413e8b470c26185c301861514ee33444e7811508260c2217ec6a70b96019c402866313922b340bc816501462d5c37289cf01aa342c4978533036e167413042cb9a1e204a0f5c81100ce201431780d503d61b942358a131025))) (q (q (ReplayFast.packedGroup 6 0x2210fc21f001108861108008855f18944ff429183f613ea0c5c18b0fc109be2628a56809f013c00441f380c6212a02ec725023601720e5c3810011062e0318409109505be262818b039605ba0c1c405081614242568beb030619bc2688667111d060e02884050816103c5f5817307f615ac2b886e504f2221c62c8731052e060c1818649055e0a6a042c82100221faa010c08504de0a740f98409004107ce0f9862f02fa0802137c9cb0413303c1cc40858052167c4e5817d14f22384104808504db00241368a1a810b09f404287cd109a09bc22f86570d361a5c23f860112ba19e2137c9210c9a2132104c62f02fa05540f9820181aa05c41f541f38c5e05f412089cb03e602f405f884283e71eb405fc00904da02ee3d280bd0fb1021613f8960805307cc05d851702fa00a40d48207017e0822014c0bb010a00a406a817d0a2e18bc0d384f30402175c18882130e8a0e6a104c009116209bc42142018412198205fc20111c2241c08b8209059202fc61c428b8d86002205dc1f3017508ee1d485370be507ce01480d50805078e2bf859315d1030651187cd12a620ea05dc075010a00a40be85170c5e02ec45888cd170621dc20c83a90a1a230c51a8537114a0cdc0f18027109a06a4060829083c71ab41fb83b9170621dc20c83a9069a14dc21a89788183021435388e10516234205dc0bb00c6030400440bb82fa29e405d88b3010a05f428b862f170621e42868437118902ee05d8371010a14340f181f3010a05f428b862f086e312427941e3810a00a40be85170c5e13cc18088710d56078c4a987dc83c7117c3ee40bb810a0dc428688ab03e61f62046ccc9001102160be8517120e02141fd862f0052035420584f306061cd437881e2810b021404684b502fa02ea0f1c0a3018902ee317871318b223ca05cc9b50929021605c808d096612d42fc84ab02fa145c470850d0c5e00a406a8c5918721b0437580c50b5e19cc3178c590012021405d80c1919a09bc42540bb81762aac42640bb84de266c41d40858c5e02140ed80c08173143401480d50172100c46140b991c2143414e827f108d02165ba81a90baa175c042835f042615d43a686d280530f5c0ab80bb081e10ac0be85170c5e02e4483808d09e6238425584b508520c0c01681e3005221f411d8c1705ae138c31088b083c705f428b890707ae18bc0ab80bb081e13cc05c808d096a23842fc842b0992078a05dc3d7017610ac264817d0a2e18bc05c8907011a13cc47085f9096a078c2088b6483c705f42068b650a2e08ec016808b063e1b3439680b305ca0d8c0f140bb871e00a628b83d702fa00a405d851904020af205dc51702fa00a431780b9011a13cc48384b5081a0c0c05d820105710e3e215838f07ae2bfc1eb842b0c42112c22786ab123a02cc359444f88560684007808d095621f426e444b885622bc21bc13d0c421aac2c1891d0a6e0ea42f4845b089617cc2ed860d1a010e3e4588457027a0e3c457442b87ae05f4483850d017a22aa214c6c10e5d103628c8b648477036406b823b03b607da1ebc3d708061f0a204c26d0011100e2018c350146023425a87b30dc9100e61a80a3011a2e642fc84b50dca19ac22187f887d7316437243d793962b8a18ec0a90f590c1e2e985d70aca1cc436a8307063a020c01741cf839e1eb21eac38712d20f4e367820305910f462c08008878309fc3e941138882044a1dfc301053506c618082a3061a132425688f506d2270c29681b10322075a1dec58d00110ed657087c285bf0b7c50789cc87671b040f6428d8c8a2ff414685ce874b1654004438f8d562bba1c5c421085d0e0e5cc858e86ef238c004424785a6091c184437592ee0aec2b78567027604cc59d840314090a460fe837484cb0a444e481df04c90c9e2b5851b07260c9c0ee85d286eb17cc1b9c58700110a7e534866b0cde28443238363053d0a6e315829a85fb0ea417e43718b1600221b6c89d00110d6e29d8d3c869b0ea43ed427384e6002219ec38f107e18741e383c506e228e219ac7d10a4e1f82199c0150016004c168433199121ee20dfc3b1012e06fa195c32b08b622ea195caf708be1f52166c25d05990c9e2918a0a859b057432682cc863311c4616430f86020ff431785f90bf628cc687430b87521a9c24f42fd8292067a176c44116310b9e51e8008859718dc1808b5507e90b1e235838909490af60be86391222241c25a81f68447088c00442b98e620b22156c29d0fc6192c4c987dc853b09bc004421d843a0022115c3cb07ca142a112c0110fed086e24b8421092907b6099813b067d07a60f48962836707940c2416d8b6e0b2c59e416b8f0a14d40ec85eb043607b2039c7850a6a076429982ad00e617aa08ec3a912dd04562c88008812703b404980ee81a7130c0cc852b0b8a06ca004c115103a002440887c9045610243d4832b02d6201a033c3c701a5016e0a584a30952120452e40098656201c112800900ce201408e881b00b619bc2b1856b102e1894175857709c61394498853b02d9016e08e881b173200241958807086a0a7440b899304e205cc32487c906c21dbc02d80af0f510a7603388050aee20fc48b816d882e204c3f387a902af02f461a411d801204741758537174e2414272411d8b96002415e881f0656201c40b8cc5139e24bc29e8d3d0f52) (ReplayFast.packedGroup 6 0xf9425b87e50d4e316c22f41cb8a66065447d814682bb00bc3f080dd0f8e14cc03487e30452072c3f281d90d5217241b485f10ac6057432582a714c60eba0e5c1cb0c6a1f2a0e5c0dd0f8e1f84114802f0a66065412b81b682bb2d1c439865f0fa9042e35381d9168e21cc34d865f0faa12041de83a306d903763f0802f0a0201dc00f837309ba180c19187e106e600bc00f80690fc60f2c06e87cd07ca12dc3f286a702d5037603487e306e600bc158822301ba1f94599815d052501ce048837100e501a601780690fba188414e87cd016604541bb87c7016205c45a185e100061f8419a870f10de2b241038add13be2b143f68afa80d30a7401783cb0f9a02cc1f287a50fca05d405887c702e62f5400186f50e1e01943e5819504b601a40a3406580a209fc11e818700ca09940ef80f70caa099a04fc19504b62edc034c09f043e06d202fc65310b901061108814805f072c3e689df03961f341e583e50fca1f2c31f83e30fc62a6c05987a501620104017830d02161f1c00880690d8e1b0437781d500be01fc1c380c3122a1f8457586a114f901a6022816302e601a43ee877b022a10c20eac1cb0f9a02cc3d287cb01620104202802f061a042c3e3801100ea0ee4022825b0c561bac0ff812d026607b406181d515d6122c2468a2505ae03a4066807d075a1f842878203172107fe15d82b703b60c6419f410b880a02cc28b8ba902e223cc4fc86c10e861b44018810b03fe07b419f82b702360e720ffc1ff18dd042e1038ac90d0e05ec0f6402f83961f3402080b10f960f8c3f187d1021602443f08387072600bc0b88ac90a260eca017c7d10726145420280b30f4a18ac3e3801118920d145c689fd0b420b644d7802e821701043e580b30f4a042c16580110f8d0b2e0e587cd042302c4108410b8fa21454020840503961f341e583e50fca1f2c31f83e30fc62a6c059862b0772312436e82cb141a11c4258404183961f341e583e50fca1f2c31f83e30fc62a6c059862b0d4601043e3851702161f4420387d907723124260410b83961f341f187e315360f2c1f287e50d46131405987a508321f6403a83f7077211cc195807d155e0eac08589f309510cae3f186a30c7e0aa44f7869908fe0cac3ea839f095111ce31f812d02922b2415484730fc1131631f894c8083072c3e683cb07ca1f2c05987a504b6131420c804508ca05245f0804100f913160e587cd01661e943e5801107720fdc1f187e30fca1a8c31f8a9b0c561f4462480ad09831b741658a0d023212c625a8c5087c723ac4a38665067310ec221862b01620a844ac433788fe1f520e5c29d0fc60f2c325833914c2057432588eb039620f40b887c6858705a425886bc83f319ac33786470dbd037600f85c8802f07e400b87e50272276a00bc017066e231200bc7e513b60f8c41b80d50166229c262890f10f2189416181f9025a1f9400b8803005a03741f08619078a0f1c046876b19a633c206ec4c510f214a416b831b05fe0bdc262887911660c0400f80770a560c8431389370ab61dac1698d17194a01f40278498802f0f8c41b853903f202cc45384c50c4a0b0c4d688d10b96005c5ff84e0802f0b5c06a890f00a204bc09a887911660c2447b85150602249c18d80dd002d0f8e4d688d107c602a442742c3935a288c46841f98fca276c16189ad11a2130405988a710060ac415d849f0d6207f446286250a721044214843706e60bc40fc86e30761130616185cb097e26b446842c385860e1605988a685870cdc4628625058621e41f1884f057622cc15b81db015e0dcc2e58d09158e21ec3c58205021e026219bc7e513561fc4468432f87c6213a161c4c5118a0b0c29e84d485870b0c19788d101220dc45ed432f898a1fc446242c39166104c16184c70c020cbc52184d2865f1314462878d02f2034441b819509a90b0e45984c5118a104c1d484c100a2172c03a8509095a0cdc19780271486151c0ba8173015e0384401838511e61b0415c8221017a1de438f870b058606cc043884e898f13144628413098e05d4401880d0b9a0f7226ac1751005131e26383bd0572309a269c5cd07b5131e20983a9098e14fc2f485ed0d5a07f415d884e898f224c1ed44c588260ea4312853705d628d4116897d184e01d42c2863c8983100445944bf975e044e3258947022623aa24fc0af093d12e614482870e41127e5ea849d8d9630fc0d1449981fa041224ac0111055047e03e8481023e067a244c7b1016621aa243c54d04d5121602885ff0aa609aa241c0a70dc1021e0288509095a0ad415b8bd7010e2f4a0d9cb73036613ba234c01508d10c3e3e887d90f9612b42848051061e131a0e4c4c503921582237c539188511b641480b30f5511a6009800b08cf27ac3c041e3871e1372004c1e3001111964c08008839b0734004446192ce002222fc93b0011116e3a0800888af22dc004445399aa0022227cd330011112e691800884df09bc0044437943a0022215c64f001110a635a800888233414004440d94f6002201dc03b0011100e63b800887af2284004439b91ae00221c7c98300110e064db800886bf268c004434d98060022149c29300110c464aa8008838f071c00441c5838a002210ac215001107260e4800885cb15fc004405580aa00220e9c1d30011015e02b8008857b164c00442b98af6)) (q (ReplayFast.packedGroup 6 0x18bc05f87c700b609f415282a7029608fc05b80bb082a0974590405b808202fc3e3822902161f2c317802f0fae0b343d2812508d611fc3ec80bb08020fc402d8c490659016e3548413075225c44dd805a824b010435480730fba00bc3eb84e70d36052c2cf81d905361f646248413041902fe0208223008200bc3eb80bf0c06185432f865d0faa0e8c22a81e710c2062205fc10b0f9618bc020802f024a089c0be8201017e0902092c10b0f960104354827d125a23841de82b902b9042e02081ef02b611fc3ea83a30c7e042c5fb83bd0311042e0ad87d90c5a00bc3eb804103de11fc3ea8455024a0a8c35480730fba052c0e08a5107e61f440d8810a82b7049402082a300e6139c0eb825710a504961118040813f0b5c54c801880e701cc048c7e3053a0102039c09f012201cc01787d7024a0bac3e885150fb2312449383fd0202251a092c02f04ea1f5a04fc09100e600bc3eb86250992192c47589470ac60d942bb878b13661f443f087c70fb20ff45cc8171085e196421085ff07da028c1e440918c5a1f62039c64b121a024403987d1099200bc3eb87c70ba21454325802f11d6251c5d78365013e0a8435e85ff02ca026427784830a920f6204fc8eb0c9600040528177090e1c14339409180e61f44264864b11d62ebc0b8811305da159c1c983430ede236438c80a50a26070c1354073805e1f5c31282eb192200bc3eb86250c320f141e3808d0ef633c415e82e50fa901060ea87dd00e612b4284862b0f9a02445f58041093a2ebc61f870d06fa0dfc3918771013e2814337856b02ea05cc04381e903661b6c32d8183092e022c25c409f83aa1f7461f8baf093a027c3328296813f07543ee8beb00e612b4284802f09a219a45ea82e10bf6028c18682670fb101060ea87dd01222fac03984ad0a1200bc04f804109a219bc1b0842e8083024404f81d50fba1f345f58073095a1424315802f0ac615ac2b887e1085e0df41bf8a0503f21c4439187710fca1f1c04386a702e606cc0208239061d027e0ea87dd00e612b4315809b8c92056a048c7cd03aa1f7403984ad0a1200bc3eb87e301221efc3f28657013e158c1d283d109a223bc3ea40918f9a02443f081b70f9600bc3eb87e30c4607543ee8073095a1424315817507aa1f1c0b9870d11e6049405080af05fe1e9412d80111892105c02289fb17ba0584225809b13c102460db87cb005e1f5c3f186230f9a0dc404887bf0fca2f6c4d88c9b013e18fc0b687b483ef25dc32286831236108445c41d58f9a07543e3802f0fae189403981f70f961efc0b887e50c7e094c3d286e50146029c3ec826705d6300420b885710b60b9419e42678c561f4462483fd07dd099616486d5014e028c28b862b1592081c36c83fb19ce0fb4180848d1482084a129c171158a2b1c12941f78c5605f40118c35050e05c41f58b2703ed08760b2876e83ff0e1c2c741d5836e1f2c03987cd005e1f5c3df87e503fe0bac0ea41ff805e1f5c31281ff0c3212f41f082750f6907fe01787d70c4a114c133885a83ab068401787d705e20bdc1d381d5078a0b4c3ea818d04dd075601787d705ee0e9c3e8863f0c4a13244328ca50cbe09ec30f877b0956028435e81651a1e1f620c3c177016b000405a410198f610bc1ae8a52813f1a8c39b4073805e1f5c04f80730fba18942bb83d7131501ce0c387e5013e0404264851b10a61f84132865700e5061e3df87cc8203141401787d70ac6133415787dc813f1f3401787d7043a1f1c04f86050c4618943f187dd030e05cc3e581ff0fc225245a087e4813f08743e387cd00a2027c30d81010fc6061c16587cb0fba05cc13c81ff0fca25243f04101813e187430b821d0f8e07543e683770fba06dc3e58195046a1dec3df87e500e61f8408083d517aa02bc3d2825b0702051a080c02f0fae1acc35183e10cf2131417983d102021f5423f8838813f027c3e581b793be1f320c3c7cd043a1f1c0288a310596008c3f287dd04fa0a1c0b981ff0fc2042c0c3849c813f08743e387cd032a027c3f0853304420f5c0db87dd04b61e942fa87e51292184c03987e305b3127c3f8409f843a1f1c3e682cb0fba05cc3e381ff0fc61efc3f2809f15c202bc5638ce90b75061e3868bd5030e31620ffc051005e15ac4c98beb04e219bc2fd864906c21dbc217837f05c202bc193838703da102c433839303fe0c1a165c02f0fae17441bb82678ac6099647587e2843b1f340d08853005e1f5c31283d70fc2081c2bb87d1043a00b434380af15ba2b2461c81e50e7908763e681a110a600bc3eb85770fa201dc0ea81a110a605c401787d70dca02843bd8cf10ac60dcc3f0820715ba2b24505884883ab1f340ea87c7005e1f5c0ba87dd0c4a08741eb87e0843b00bc3eb81750fba0d7c3128adf13be1f943e58325033208cc2dc826f078a1f520eac1630f9a00bc3eb81d50fc21efc3f282650aee1f744ef87cb153a0872132c535031e058c184879113be1f743e58233013e08763d280af158e00dc0efc2810b75075626187cd131a1f940ea87cb072e0c2454e85f50f4907564c689e90fc9057619b889081bb08741ad4069816229a403d8b9918720bd2017c0690fc600bc0588a6900f62e6417a8c3900d21f8c017807b14d202c4028864b128e0b0c4ac402f80d21f8c01783cb0fc203743e3815d0f9a) (ReplayFast.packedGroup 6 0x2740288056813b148c5648add021a081c0168b270d0e2bf40f280a91031015e43582b1019e001400e837903e600643fa8ac91732226c1fe81710dca23ac4a380a7014615bc06c83ec803321ac15880cf000a007401f837903e6148c184852f00ee14d41bb879d1366103445285630032107c5cc866f071a10ba01fc86b0816033c0028535003a0ac401f87f500ae07cc1c985230f3a027c4d9405787ae007201fc01d00ee00fc00f837309b900fe158886b00ae07cc01f802b019e001429a895f0d2d015e06780050562167c0ec8cbf03e500fe02484a68057007406780050562180c09e865d0cbe056c428802b094e007c2c289fe8057033c002801d0cba197c4288603005621ac15e863c80570ac4067800502b61a9c0f9868b0d1a007409e88a50cba197c4288617015220a40ac87f5040e0d6415d834f005e04b4086828100ae117412981050db2267c072802a803b007464987f4803b227c0ef87b7007e007415881f3019e001409189e7044212b412d8011004a1e0c01c81b5039a05e4687886a803b077c3db803f0246033c00285cb13be20a4012801d005d009631f825b0466063457a812708b5007612d878300720154232801d013a28ec10f834d10be0ca4012412393ce033c002825b0c7e08d40658122807f077c3db80cf000a00fc4f3406f844214cc49f403f8a6a096c0ca8147178a01bc01f838108961e0a0efc89f019e00140fb88a503be1a840de41df856207cc45280cf000a0ac40ad86a302720adc0578ac703bd07de16c889e826b191431481f70cd5037e1468b2719061cf42da82b681b3122c1c540cf8bea10f204dc6a70009011e05782b103e6014405980d50362011c0968135025e037c06b83d701b223cc13a816302d20bdc23388eb0446026c479816305ee0b4c0b28a9702d200bc22c88830a8e191c652866b0786126422280cf009e1d4c411836b1a2e22d2111c365128d0366097805101aa240c16c80b30eb61cf414680d90cd219bc2fd8649034611ec1b0835d07da21b408bc515063d03663b6875b0ea2036423d811703461114335411786ca19ac2fd83ed10da145416040d986762df2023c0d5056207cc0d8890305760adc0ed804701c2020c563887a808f0adc06a82b103e606c448182bb03b607f4184802f022e036443d807f164e022c1b9827505ae0bdc0238223044e14e418881b909ba09840c8818d0c32345c03e42278fee1fbc180831684471df43df800483631894116841305d60ea429b8a3512fa0ccc26d8619036108765f5866b0cd215c42658b97085d07e60fc82810682192c028866b084e108c2ff826b02d2092210bc71b0e8d00060fc864b0002080605786bc80030a04141800102ce0804135420d84b223aa100c0f70dee1c0c1b541f98c960e820f7c61713b107a61e2841508920f72072c17901c906760ce856083cf198c04841d783aa28145d788b912ed07563228b52838f14a40e2c04910ed06de228802e8367035448141b18c4a11544c8419b833612ea0cbcb99015e19ac33785f90c9215bc10e84f0831312d4661408d8c4a218c0468619078e33c43bf4183838e15820b6c84707ca227a0b0c851080e2e120aec0b30fe9002e00a800b002611a455982d100a5056e0de88408287288c426409187321faa046c2eb045a0232047c9bd0009005e01c82d0800b26b4468802f13b602a400289ad11a2005c52a88a6802f00bc00289ad11a201cc42788370122200c00b87c50022050c184887907f6056c46288f7011e05740c5834505ae09d20aec091100620dc29c805912ae1daa0adc005135a0c4c46841438122200c41b80170f8a26b44688005154e349c462401780e6213c4d688d1000a024400b813911f2062c38182bb175e076c68f8b990065042e47b852f00ee1f7c4c48246800b012446880050f8a005c0c5815b10f202bc5cc810b118a09c44c98bd505b6050a085c0050f8a0e140ad8091100620dc0d280050f8a005c0c588d102b6243c5cc88790a460f2c028810b1165056e01780911006234400287c50fe2231405988a708b22afa0a8c3dd01db11640174005906e0244401825b000a28fc05fc151005d0016048880311a220dc002884f11022314325801100a221e418483fd11ee19ac21a83390cd2229c2b184150c4a0f74047825109ad02ee0a480f301da00fc5374091865e024412987c481230cbc41b8175118a00bc13988d10122055447588a70ac6189417b8216812311e406a802f02e202443b580a10dca055405d40918122149456e827d017e0354092807d019a1e3c459805102e2081c15d8add021a00bc0a58ba9010202241398d2d0d0e175c468856f0ace13a4325827682972b1456e810d0db209943d14125832e071452f40bf840e0354017807f158a09cc15d8add11a204345cc88250db102ee13988d081232cdc01788cf135623441b98091017621e405f84bf114e1894017887906e626ac4688051082a11641ee88b318260ff43c585470217251c1808100817f233c25b84070f3502ee4678373135623444a88155114d024646785290a2e21e45de88a7096e1e6c1fb88b280e71024017406787f20d12024c273005d0106024806f00cd00be01787e1008201cc156402f8082286c03987dd005e1f9402dc62904f100be01780730fba0c4c048402f808200bc3eb810b0f96)))) (q (q (q (ReplayFast.packedGroup 6 0x14e402c4037844210da004c373001100ce00c8840805b00041ea86e70e0a061a000c037005a04e415d8001006600f40318049056e076c05980190c4a25a412988010e420f5c20884290116020c43b82d7022d00b60008033007a018c02480af0166006431284c9036221dc45883d7049e00f403180b3003200040d88049006621dc01681c7005e116401b887d11620c0418d82d7052900f601e8253007d00f601e803700a21c0c01982b5056e0124101812f06f61d842fa83a101ae17ec32a8d07116100fe00080330092200401e80b30032015c0178459025e1c0c142827f0502001401f883480af00cc02488010506000402482bb040600f4381803301660064585827f005e001441a8459007f245c31f8877015e014433888b1061205945358099106a06543c8403d806e23e413e8ae7040604e456587030b9600cc00080b300320ac4017805704e6129c400803d086a245c43b852307262e1c10d846b02361a6c19f859f0e96174c1b28446807b124c3e7846b10ee31141174033807a23e45d78ae703b600fc3818b99159600cc68f403f807a00bc05980190002189406a806306e600fc28284e518860bac6528451083a24ca01fc063007a02bc0598019000218941eb803f0bf212d425988f30ce500fe01e8051006e02bc09c8baf01660064000862500c60f5c57388f9099200fc102808b0e661af424b816509de22e433f86690c8e083a01fc03d00a200dc05980190002189403183d715ce23e40ed84c910f600fc1448c57034e043c10784ef0c8e2822023c20d128d00f600080b3003218940238b9903f223ac2b7842f128d00ee23f8004806f0004059801901aa0fcc2078401007a06ca000c0b3009200dc4618001015e192c5638253128e23ac35e836502ce09ac213844501ee1be43ab400180a2012401b88c3081e02bc09c82bb11f2076c5d7864b12d2094c13f80010d7a21ec0b3816901061ccc13585ff0222038201bc065009200bc0598019006e00ec1e284510cbe03ec20782d902720aec15b81db04fa02bc4b4827f02e616ec41a867100c618fc03f873300fa11ac2de869e8077103c028804905b204e415d82b703b609f4057867b016603544b4827f02e616ec5ea88350ce21d443ad8773172a18fc04580830e6602e410d80e108d60fa41f3844700be0d640dd84690536197405540378166006406a8065009200ec017845905b20ac40578ac704a60e440b986c1006e1bac385827d04fe0a040c288350e9e19c42dd863f057601fc041806301c21a9c063806b08260ea453b8971023d01ae43b8099065901962fa800480af25fc002403f81be0a3409a828f0e4100f6116803f00ad00ee0d9840107e600ec01e805781da023201ec401007a22aa01dc401007600f616c88b080770fcc0d9803b007a00fe15e82e508d100f620088aa80770d241aa8449045a11fc1858596806b2b9400c402b8092000e01e85cb0056006405987c3007601440178405042200d44b480b11002000c002403d8056006415881f3007a21bc400403d803200ac01d82b103e602cc3e1805107aa25a405886ed11e605944e3883501862bac008403b805611ac0178273007a172c00c83e5000a01440588969005e02cc15887c3094e1e8c1ea880111e62f540b181651186271c41a863f1456096c3ca8a4b007600e4154841b147603ca01ec01907ca00140288405016225a401780b3056207cc02487c30f462004001c2210006230c35e853902c605944e388351456096c49f879480072004059817317aa000c37a871f0e1e00f441a827f010e019201ec7c300a208e412d801118a2072c0e683b919ca0fba01ac629156900ae00c8405087e19ac5d789ed1422191c1b1802b06fe133c14f843f096e148c3e78393056634ec0f6402b975e27b415b82b502660afc25b40198032279a012c23117322ebc5b581fe803b13f40e9401980321fd401582b102b6012445284a70b9612fa00cc02b004a05fc3db802f003a00ac09c82b102b6068400c862b019e001401e82bb096a25a415b828102ce00d4435853b04e62294253864b041e251c2e58cad0bfe09ac2a384350e4221441db80f50e6611ac68a403d803a132410040358342145401a85cb0a720b9c39082d70106305a01ac273094d0096015801d04b6009430d8609046a08cc3c18039133a106c0778bdd048a116c0da402584b6033c0028bb7006a00943c180cb191e00ba01ac01d003200ac0678005176e096c5e88075007a106c0178a3b006900ae00c801d0992033c00282b102b61a9c35181f3114a192c287862b0cd2159c2b7834f0212251c140842f03f2108c21385ff04d612d40e187170e321c14035817704162b243cc87ed13ad006600e80cf000a006431088a5007e140c0158b9900ae192c4a3809d11d5015e00c801d0c4200ac2e582b1094e06f2015c2b103e6033c002802b003a00fc281837302d61a9c00c862100ae229204ec5630ade139421782e9083e109c428874904d500fe00e80cf000a0ac401f837903e5015e5d7807713be044c41489490fe900fe00e801900a2188445284c90562172c5cc815b0c96251c47584a70ade0d3c140842f0846109c2ff826b02d2085c0e14019803200742f08563022a23ac4524019819e001401f8019114a1a8c0de401990d60ac40678005003a0de40f980190fea) (ReplayFast.packedGroup 6 0x1d74407843b088602c45f581730edd002e01981050016004405f80e510ee027c28f807f0315039605f825b147d027e00883f70162146c31683b9061221dc16e80ab144a10d45ea809f01af159426580c1884a17fa04fc19504b602b426884ab09f2167c07785d50ba6017c0fe8389036a129407380d71115002e0d0811b0316002c184809f0a1223940e3409f8022046c0c583f701ca158c060809f0099041609489df1069002e05f8419001501fe1fb81050156115c03f839a82531d740588beb14d2057c072411b8ad60392089c9c100f903ce05680f2809f0ea406c804f029d023e04781ac81e706440ce408f811e0f2c00c80510c96087203cc019082a03cc0b5807903150216316862f0109038e0ca81c6811f0064047809b0eba062a060c0d908ad023e00c808f006622f442580c103760b7405883bb03a20b741dd80e308862882087c0e1021d01e616b8270809f01e4027411188322932041c0970fd6020c00087a681d30c24074410f821e045a041c083012e040e0248800810700640418033082a05ac16b80f304e207ca079c41502d603b405f809b14a2070425181f105f6045401d8103005d020e0fb80bf0032025c041841900162164072400b81360ea40cf84a9022a00ec0a681d90016037c1b640e582e619bc33484430c8e1fe2041c09700321fbc16e840701060eec071856905ea02c45ea40e385ba147c43f84d0812f05d400c408f8eba006203fc0bb011d016610a828b009f045402c40478232314200cca01003201244618047009e075c455404f8092230c32280010f7a27a4417804f0ff600440ea85a50b4619ac5d785cf08820e1c3aa404f8092230c1038374808f011c50080010f7a025c09c814100fa0064027807f021e012446184bf0ff622640718464812f22ac50080190056013c03f88c1008e0124461864b00021ef425f866b175e1fec220822113f625cc475887100d611f2027ca01003200ac1e580491186192c3358baf005a11040848387158a0e0a023ca0100021ef400c80491186011c03f825b097e1fea023c0491186192c50080010f7a0064023825b0ff6081c56e86690576159c09d8824808f01fc500401994021efc50080010f7a0064076841501b60f2c02488c30c9602fc02780511646026c04b807f015a03943fd8a65040e2b7433482bb05060a043f685670f321a1c57e8947008e175c213842304d617fc0e184e9042d039612d8b2d1211025e00087bd017e0394250807f01f6043c03e809701d6090c079407f809204d200cc0491186192c50082b1009e00640b689df164620bc0348204809f280400087bd017e0554076841502d6128c2548a7706ce013c104882f0f7e00043de8115007622ac67180ad0236037c0898111118201f402f807f0ff6052c564404f940200043de80bf02aa03b420a84a30952082441787bf025202fc01d810f00fa013c04b8a45005d082602488c3015228020aac0491186280400c864b13be20bc0aa820580021ef402488c300a21fec00881ff877217fc33580b10876110c16141ef8002008c15d82870512308a0d5c59f005203620cec10f0499064e316862f002220d2002c00500021f0a002c62b08161efc400827d03261c7418081790536167c67080ad04b607bc1258d030009064e400801119c104d646180a9105d03c6000884281d3031c08980b9033a13e206ec80110ee230c07488b10c5a07fc5768045114a0fdc104841901ba213423b80c7017e06aa074c8c3100221dc0bc8195106a22c410280e9032a20d40c9817915da011454b80b701e2052410640f18056213409a825d01e103a60ca8835032605e41078aed008a1064015884d04ba280c54b80b701d1083e0ca883502f2081606887c28403080429188770a36230c292880115da229428788b107ee011446588350c5e081420c80dd109a11dc06380bf041a06ae07581ab0f21083631781ae83ff07fc43b420995da00ac426825d132d081629188770a4a200428d88c304022bb401580dd10990806287852310ee146c46181ff8f8615dc57f41f984da21320fbc2090fd507b6059801883b3051c0ec41df817602e45c241d9920a0e6a0e5cb1f080e1ec2064c09b019103fe2348a90819302b40914013802603fc06441c781b22cd20a2c5f3094a051414541bd89fe287a0a8c41502a106ee1fb8842834f072427b826e831b0c041ff831a830f158c26e417f836e24ca033c067108505ae07683da82d304e403e404380fa116c021415b82460a4408f415999ea210a0a7c2190e7104162cf83bf01b100be082802e828b0514017414d88ba00ba0a3c44d005d05060a0802e809f013c017405580aa00ba09cc14d005d04d60a7802e825f118c01740f981f200ba07ec0fd005d04b633d86b0824f19ec35b406d8cf601b2002c69f0009048e34a8004823f1a64002411b8d2e001208bc69b0009045624080048227150400241118b820012087c2a9000903ee155800481df150c00240e58d1e0012070c5bd0009037e2db800481b3076400240d78d260012063c535000902ee32f80048173197400240ad8c7e0012055c6370455027e31b850a813b0ff43d0408d92d21b3a045c6250679021e32984848107110c16f406b8c5a152a032c6370ae5018e3158cde80bf096c05d405988320bf202bc6450d0500fe05685be807b)) (q (ReplayFast.packedGroup 6 0x1fa2053c01f0119024e06c809b014606f2037c0cf03ed010600c8041006201cc037408d818e01dc06c896a80df01bc03fc83513be2132037c005011a07cc01981a100a201bc04980b100f629a4161807f16da02964ac8946812702a4411406f834201ba046c0d9013607ea03fcceb001b2e64291802306fe0a243b886bf0b1e16cc006405b99d602c403d8a691732017417a87f90e621bb40b2830519960312027c0330166073a020c1a100a20064186803100e6010402781f300b6001401981a100fe2db40ff882a80ff001401981a1015201be421864b03fd0106002846d1602001401980b3063900c60028073019e18d4410402581f204aa00cc073004a001400c402580e60014015873a803300ac10b81f6802b05d404183dd185e01040494005809201fc0028019082a020c0b5815101c60e9c00a400580fe01bc00c8073004a07dc05d823901aa07cc00288010402081c15d813b158a023436d86d50e1a30e43bc8afb014a029c01880870b6632fa05dc0c700ee036400f80a304060c8203fc07f106a277c0fc407f804a00640418077000a105403f81b503d204a407680e880ff006403b81c7028205ca002c07300fe07cc0028091070e2e641188825069d00160418077038e0014475406f803208640d2402580e600943df884c804b0064037808300ee00944bb8563041e034c00a8150804b01cc037807f03e606d40d2809112ee15bc2b38387175e1d542e74019804a00645708001053a04f408581f68033069c3e18c5b031e0094295808300ee083c06980150c3e02e405d801902d20f82079c0bb01e500561e282d302be06641378014831f069c0c74203840a0c220d3c001004a06d403981a503ed063e03981ce81a70e9c0694025809200940c3c7c3013f00040fc40258cc6009204ac09f031500960c3806f004a01cc1308095063a00040fb409581da06d403b8083038e050410480950252063c05d83c500760b3c07e8432804b00940c3c01100e62082012c0730106080c0f98025030e0242012cceb0049061e0da8077038e04a4091c083083a05fa07fc08302960f7c42b813506ad03a603b83db02d2048c074406f80e601bc41a89e9109901be037818700ee03fc0718173882a01dc041815101da07a430e861505a605cc094820b034d061e0398645030e20843358baf0b9e1104147882b03ae07541c38ace830f01cc5a689e9108501be03981cf000201ba0a9c153031504a60418129032205a20a9cc7902a503fe62f814a81e705a407f80f3029500160c3800481bb0b54002405b80b603720ebc05b03ad06c60d88004805b016c016421b88de0012085c10b000908665768004824b0494002421786ee001210ac4df0009084611d8004841f33c4002420d88060012004c0090009082e1c7800483c7078c002408b81160012104c79d000906960d28004807b00f40024205910a0012101c3d7000904f609e800483f7118400241f580b622e20f8c05b0d79077648b800483b3267400241d196ba00120e6c97d0009071e2978004838723dc002407780ee00120e0c503000906d62bb8004833f20fc002401f803e00120cec44f0009064e02d8298806f00dc0024191885600120bcc429000905de208800482eb30ec0024173982600120b6c951000905a6652800482bf0d7c002415580b611f20a7c2e70009052e42d80048283262400241398622001209ac2e5000904a627080048247136400241218a6e001208fc2ef0009046e02d81768227016c2ba410580b60b8a079c2bd0009039e178800481c70bdc00240d789ba0012069c4e3000903062728004815712f400240a386e6001204fc5390009025e1758004811f14ec00240838c4a001203fc0050c4a0f5a02dc4c90009006609781b714290016002807f00b60062037c06f104101fe00287bf00e606b203cc1f500d901be4b68842802f04c409b848f012d00160398004802300043d5400b80fe208a002c049011e000404780830342002c00c80790f86030404f818b002e20d412d801100de00140e68876800b12b40028065056e0ad40ee813b02661c82037c25b015a0364069819500de2f143ca4017831608841e587c30326068400b802302e60014372887718b201145f1401787961f0c0c9853302e6005a04fc7c30b96129c4ef883500220fec12d809f014621dc20b804513f62f74232816881470c04055409f80220fec1c3825b015a064c0ca896902e6027c05380a5014612bc1f6864308d6048c08f81fb01f6116c08940c1811e000c00540ab80a20e1c673809e80f301e400540178dca031c06c8925014231640bc81c7002e06e204fc96917aa0f4a047c00b011e006204bc1210bb1023e189884c810701240058097100201e6189801880bf000c048400b80e6012404780010032002c44087c28017020c04f800b00f220d412d841501da017c06d80f2813f277c047407980f2002e024800a809f026c027407f86120134071400b811e020c00c80330166002c04d818b00fe1d741da407f80fe004408d809f01ca21da04fc3f7016218b428d83b9015a0b7405589b9032a2f5406b83f70a360b7405580b109a212ac2fc87970212167c2ea820b040620c203fca290eba22c441a83f70772146c0588ceb11ba2f54164820b03de133c2b284cb018226e2005c0330166002c1da833107ee) (ReplayFast.packedGroup 6 0x36041814f043605a2005c00b001a000402480830796025c20b801102fe1fcc097801e801b003400583cb009221dc458800500060c04315840b02e223b2008c001082e067a006c00d004e005a006c073000207cc006800b010600440248877100200a4458401780e606b4005c00b0cc6005c018800500062b240998387175e08c45cc8207110e163c36a85a702f632fc109403180e60e6200bc017001500b60008005009a208a013c3cb0059005e1e58003173208c45d7837d0dd21c2405a811a801712fc00580118002062c00688da8017005c0088003000a0f2c3158027001614541808ce703121b92014c005060214540518095044205e416b80d7062a12ac1c4893500c9002e000818b001a1fbc1e0800a804f000411289df1055005e00080730fd602140008073000a074441d8515000201cc0028095010606441068a91083e074441d864b16be064a008c0730316198c09680110002062c01489e903ae08943f4401180e600a43f5400381aa00060398005002e00040f683b5006618ac001850f173201ec00c801106020cc2008c0050c560ed42878b9900f6006453482f50e6200441fb8302803300140c487f8802300141da807b14d22e6417a872b016218ac150810514220f34698400380e6005c0008035000607b41da8033002207cc00c8041101e110c01387a702e21fe43238aa0804f026c05181790442025401b836f0bd604740e980df01c21d7a00cc0110136028c1d4803b024217a40a3814d01be2852000c3cb0092061c0138019120600043d887b9000a0c0431588eb128e01ac1b28c7b085d009e00b83cb004e00041c38b9900621e9c4128adc8063005c0d0802c804f01cc0f98001004e12fc3d34027810605e40bb821b024605a2000c001002f01cc02587eb002e009c3d68049109a02a403980050a1e18ac1e580190061012e03980270f5a005c03b800500e6143c31583cb01da0774018c1b31076210c18085a102020014039850f0c5601240cb884c802f01cc48c807303ee00140398027009e20ec1c98049109a172c25381a10f5a103c287862b002200c4056806100b611ac5c38491002e04c409b84390882159c1be858f015e1be42d380f70bae076c0258bd680c304d400280730156052c16b806680b70014039801102b6184c079403180e606843d6802700622082027c073012e077404780c1036e0672021c0df0172032201dc09b014604841d48211028a0454145402780e61eb403b80730092024403980831096028c008809502f205dc0c880d701c605a4309861901ba06dc09180fd007610ca008c073009e01cc02481cf002201cc0008090802301cc0e78049013e00440f981a1004e00640d9805b000201cc00286310b4a143c3228a670796018411c80f1140e0c0403285a109e6040425a8b8b03ca010c0c2406180e6001441080f1017a2f02013c00500e6073c024809f002207cc2d281d501e1004603981cf00ee01cc0e7802700e600440e7806100da098c0398005036218c402d85150c8a03c4180809d08ea00142e5819280db01cc0e7806100e600142e580950362016c28a8083014605e411082d701ae12ac078818d112a343a030c0730cc6073c0968029000201cc0f34029800a172c04a8083014600dc0bc822102ee039c10d85eb076201c4036401180e6013c03981cf0022009e024809e802301cc0e7802701e200a462a8010805301cc002882102ae1faa013c00500e6073c01481b100b6145413080f1000a05e409c82d7004e0632014c0730cc609840e7812d00520004010c073104200843f5405b80e6000441d40298b9602540bb803702f208841b381be801300140be80290b3e045c01d81150012018443a805b115d01861b683af074601f4030805b190e02ac05c818280c3077c5c280ab0305016e002862b047a343c13e85fd03d6045a021c70b0ade0dfa020c1b303961eda00bc0050726143c5c38017092100c6002864b016623ac1188b99175e02bc33982c50586060406883c280430084002401f8f5e02ac07f4019812e104c0b5400d8242020c04b841702da073442b87af011500160248041001a007c018800500e600cc06a823900be00640f981f7008608044008207057605c456e80b1021a30e436086ff0e1604fc030808115f5010e5cc8a6900f601a4058842d07b21c0437b811b02ce192c0848a588083003400f803100e600140374031953a069200fc00500e600cc5808031001a010402d801903e6010c002803303962c04244801903e6148c0d081c305fe01fc03d8b9914d20bd436a8b2b079e0b5c00f866e80ff001403bc0b300650106002807300662c04018800d00b600640f98041008701a40ae87a6808300140e0804100a200cc2958077032a070c17f8331149e283405b807f04aa03ec021407f8c12076424d405b80e60014019802b11790106295807701de066a018c00500e6013a011c11f01810036024800c803f158c10a4019803e024c046400d803201040188073000a00cc02d80a702a607cc0068835109a21dc40080b3040e008c20382bb03de05c4143828901621fb43cc89f90bae0b043b485490225003600280a703e600cc034800500661fac3f487ef19d601ec534800c80b701fc002809303e600cc034805a815301a4019405b800a024c0f9830d006601440ae87eb00b6))) (q (q (ReplayFast.packedGroup 5 0x5400e801b02c61efc011802d006207144588407004d008e000809b01460164108401b80e60014006800303e6004400b82390c5600a400d802d00620714458840707720c040b880230db900ce08c897a8063003400280b10f66007e0178407003d00be002800d0c5621b41dc8d30805b00040068005007e18ac08187ef0fee101c180880f0876192c0c9402980221e54039800b001a02c40f980170ece0b3c1a9834706a2053c0908161003f203c0b8844311e6068c550401d800201cc0028003001a07cc0088017002a08e43158143035a1fac00e878717f2058c0928149003e026c0dd81111076210c013c3f50602008e0238a0c803f0034002800100e607cc3158a050c8a25dc21d8443052607d40aa828b00ae1a042a680cd04fa11ac09580f504d50076000800d017e01540178171016203d4325826904d60784544854d16b6021a00bc001012a08840bc825b007a24fc167401180920026002800d0c56004400a8017003a002441a87b30c960292004c07303e6026c05181ab003e002200ec015003a040c1e087e8803b01cc0f9809b01461fac410801d0356007e1d481210bd1005e0058015019e01cc002800104be1fac4108017186a02fc51b400980e600140f9809b00110076039800503e6026c3f5882100132514004401b814604840114017800201cc00284190fd6208441d863b10850056005807300bd0046002800100e6002c0f980a3012a08840bc8011002a047401b85ed0136005c03a8052802f002c002836f05f2074c1a58078802b00040028039003600740dc4011801a01cc005802b001f12dc426400d801601cc019400b801603b400680110b9606840074011801603b40398001001607cc0d8800d0342020c0f48415121605d453b83db01b6256c40481690022000415c800b082a020c09281e3039205242ee85df09510046039825f00290036024800d0b9600444008a23001f0004002800b010607a420a800e80230014006850f0022005c00580ec802f001400081d1005a002c04181e9082a242c0ba83db07ba036c404849505ae05a41db83fd06020c5436e816f071211ac11b4011801603b400280010016020c0f4862b082a242c0ba83db01b620240b4816f029206bc137400d80e6001400581f30362003440085bf0fde00443f487f700e607cc00580ed003d0046039800b03e606c411c825f002d00360398001001607cc04181e9012a0032007c01102ea0f744ad800f03c60b4a00fc001000a0c04005808303d218ac20a83db07ba05a41db86dd08d6010c322847503250056000800b082a020c4858014802f000400584150106054407683c70029) (ReplayFast.packedGroup 4 0x2c0068001000a002400781a1016200ac00889df106a07c4072816501320132008c00b000a000c000800d0012001c287862b005602fc058847700f629a45cc87f9054200640b2830100c600bc2d38419008a01741ca80ea801f0014000800d0006001c31580b1092a22c403d8a6917320bd437688f302ca0312004c04900e6003400487eb000e01a44264009809201cc003884d0012003c002800d00e600045cc807b14d202fc1bf82930eb2116c083847b10860fd4575883b016e106402280ea801f01cc0048007109a050c2e581270002003400286450b4a143c05f829303fa2ac416385d6801300340398b66800f0124039800b000a003400180090472003c01580110142001c0f9862b0f7e026c0118013002a20040e288b1080e0ee418086dd02e200cc506401580e6001400681f30046001c04d801301421ecc00f802c8027002c0bc811d006d003e0398011028621340078015002e00140068073000208d406581f30036026c011883b02b202fc021810f0026129200dc00500e6000400681f30c5619144bb8a0514d202fc0fa829300ae1a04145827d08d6009200bc021001f01cc426800f00e6005c0f94013875e0e8c009807c802f00340008221017e0a4a007c00d00e6003a008c04900e60014006800303e6004400b82390c56)) (q (ReplayFast.packedGroup 2 0x6a000c00700a2003400b8001003a200400f8021003234c2006c00700460034458402380021fda005c00b00550036034800c800b2754002402194d2003200fc07b00190076058800c8037283400640198542001200bc3b9001900561fb800c8007000c09f40138006030a008c4eb0009003e28780048003) (ReplayFast.packedGroup 1 0x24800d00020024003800f00a2005400e800b040e2b745648171021a30e436086ff0dd6000c0448081000a175c0d480130022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h3 h14 h22 h26 h28 h29 h33 h58 h60 h64 h94 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1189,(R u60 Z2233 60),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z339 7),(R Z4117 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u29 Z1555 29),Z2418,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z646 u69 69) u93 93),Z1773,Z2645,Z3488⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2788,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4035,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1221,(R u37 Z2278 37),(R u121 Z2977 121)⟩,⟨⟨Z387,Z4135,Z387,Z387⟩,Z1585,Z2483,Z3292⟩,⟨(R u71 Z742 71),Z1845,(R u60 Z2662 60),Z3550⟩,⟨Z970,Z2049,Z2807,Z3936⟩⟩,⟨⟨⟨Z185,Z4070,Z185,Z185⟩,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2343,(R u121 Z3040 121)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R u94 Z1636 94),(R u121 Z2525 121),Z3319⟩,⟨Z785,(R u37 Z1885 37),(R Z2697 u124 124),Z3670⟩,⟨Z1023,(R u57 Z2083 57),Z2847,Z3956⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4096,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1443 u90 90) u124 124),Z2372,(R Z3155 u93 93)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1734 u2 2) u33 33),(R Z2591 u82 82),Z3388⟩,⟨Z808,(R u37 Z1910 37),Z2748,Z3757⟩,⟨(R u7 Z1143 7),(R Z2168 u74 74),Z2892,(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4004 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1201,(R u60 Z2239 60),(R u121 Z2934 121)⟩,⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1559,Z2435,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z707 7),(R Z1813 u107 107),(R u60 Z2649 60),Z3496⟩,⟨(R Z943 u3 3),Z2011,Z2793,Z3906⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,Z1226,(R u101 Z2304 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u1 Z398 1),(R Z4140 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1597,Z2487,Z3299⟩,⟨(R u71 Z751 71),Z1856,(R u60 Z2667 60),Z3633⟩,⟨(R (R Z995 u28 28) u148 148),Z2054,Z2815,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z190,Z4074,Z190,Z190⟩,Z1387,Z2356,(R u57 Z3111 57)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R u94 Z1646 94),Z2541,Z3324⟩,⟨Z791,(R u101 Z1891 101),(R u37 Z2703 37),Z3701⟩,⟨Z1056,(R u121 Z2109 121),Z2858,(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2379,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z593 u74 74),Z1750,Z2607,Z3420⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 Z1934 101),Z2758,Z3810⟩,⟨(R u7 Z1149 7),Z2188,Z2906,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4008 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1206 u22 22),(R u60 Z2243 60),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z364 71),Z4125,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u29 Z1564 29),(R (R Z2456 u64 64) u176 176),Z3251⟩,⟨(R u7 Z716 7),Z1825,Z2653,Z3506⟩,⟨Z948,Z2026,Z2797,Z3919⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4045,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1233,(R u101 Z2317 101),(R u57 Z3010 57)⟩,⟨⟨(R u26 (R u10 Z450 10) 26),(R Z4145 u107 107),(R u26 (R u10 Z450 10) 26),(R u26 (R u10 Z450 10) 26)⟩,Z1606,(R u57 Z2497 57),Z3306⟩,⟨Z765,Z1866,Z2679,Z3645⟩,⟨Z1005,Z2059,Z2830,Z3948⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,Z1391,Z2362,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R Z541 u107 107),Z4167,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3351⟩,⟨Z797,(R u101 Z1898 101),(R u37 Z2716 37),Z3745⟩,⟨Z1118,(R (R Z2138 u58 58) u170 170),Z2875,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1542 94),Z2389,(R u94 Z3188 94)⟩,⟨Z597,Z1755,(R Z2618 u179 179),Z3430⟩,⟨(R u26 (R u18 Z866 18) 26),(R u101 Z1939 101),Z2770,Z3820⟩,⟨(R u71 Z1167 71),(R Z2195 u171 171),Z2910,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4012 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2267,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u29 Z1569 29),Z2466,Z3260⟩,⟨(R u7 Z723 7),(R Z1841 u164 164),Z2657,Z3524⟩,⟨Z958,Z2031,Z2802,Z3926⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,Z1341,Z2332,(R u57 Z3014 57)⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2511 u33 33),(R Z3313 u124 124)⟩,⟨Z777,(R u37 Z1873 37),Z2686,Z3663⟩,⟨(R Z1019 u82 82),(R u57 Z2067 57),Z2837,(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4088 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1426,Z2368,(R u121 Z3136 121)⟩,⟨(R u10 Z548 10),Z1723,Z2579,Z3382⟩,⟨Z801,Z1905,(R u101 Z2738 101),Z3752⟩,⟨(R u7 Z1135 7),Z2164,(R (R Z2885 u64 64) u184 184),(R (R Z3972 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 (R (R Z1549 u90 90) u93 93) 94),Z2404,Z3205⟩,⟨Z626,Z1760,Z2641,Z3449⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),Z2781,Z3825⟩,⟨(R u71 Z1174 71),Z2228,(R u57 Z2923 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3998,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1191,Z2234,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u29 Z1556 29),Z2424,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1787 u3 3) u33 33),Z2646,Z3489⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2790,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1223,(R u37 Z2281 37),(R u121 Z2978 121)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4136,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1586,Z2484,Z3293⟩,⟨(R u71 Z745 71),Z1846,(R u60 Z2664 60),Z3551⟩,⟨(R u18 Z971 18),Z2051,Z2808,Z3938⟩⟩,⟨⟨⟨Z186,(R Z4071 u107 107),Z186,Z186⟩,Z1373,Z2346,Z3105⟩,⟨⟨(R Z514 u3 3),Z4156,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1641,(R u121 Z2529 121),Z3321⟩,⟨Z787,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2698 u124 124),Z3691⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2086 u33 33),Z2850,Z3958⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4100,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1446 u90 90) u124 124),Z2373,Z3158⟩,⟨Z577,(R (R Z1735 u2 2) u33 33),(R Z2592 u82 82),Z3390⟩,⟨Z811,(R u37 Z1911 37),Z2753,Z3769⟩,⟨(R u7 Z1145 7),(R Z2169 u74 74),Z2894,(R Z3978 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4005 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1202,(R u60 Z2240 60),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1560,Z2439,Z3239⟩,⟨(R u7 Z710 7),(R Z1817 u107 107),Z2650,Z3500⟩,⟨Z944,Z2022,Z2794,Z3910⟩⟩,⟨⟨⟨Z160,(R Z4042 u107 107),Z160,Z160⟩,Z1227,(R u101 Z2310 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z424 65),(R Z4141 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1598,Z2488,Z3300⟩,⟨Z754,Z1858,Z2674,Z3635⟩,⟨Z1002,Z2055,Z2817,Z3943⟩⟩,⟨⟨⟨Z284,Z4075,Z284,Z284⟩,Z1388,Z2358,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,(R u94 Z1647 94),(R u18 Z2548 18),Z3325⟩,⟨Z794,(R u101 Z1892 101),(R u37 Z2706 37),Z3703⟩,⟨Z1062,Z2117,Z2859,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4105,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2382,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z594 u74 74),Z1752,Z2613,Z3424⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z2764,Z3811⟩,⟨(R u71 Z1158 71),(R Z2191 u171 171),Z2907,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4009 u22 22) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1209,Z2260,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u29 Z1565 29),(R (R Z2458 u64 64) u176 176),Z3257⟩,⟨(R u7 Z719 7),Z1831,Z2654,Z3517⟩,⟨Z950,Z2028,Z2798,Z3920⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4046,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u121 Z1276 121),Z2325,(R u57 Z3011 57)⟩,⟨⟨(R u26 (R u10 Z456 10) 26),(R Z4146 u107 107),(R u26 (R u10 Z456 10) 26),(R u26 (R u10 Z456 10) 26)⟩,Z1614,(R u57 Z2499 57),Z3310⟩,⟨Z768,Z1867,Z2680,Z3647⟩,⟨Z1006,Z2060,Z2832,Z3949⟩⟩,⟨⟨⟨Z289,Z4083,Z289,Z289⟩,Z1392,Z2365,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R Z545 u107 107),(R u101 (R u65 Z1703 65) 101),Z2568,Z3352⟩,⟨Z798,(R u101 Z1899 101),(R u37 Z2719 37),Z3746⟩,⟨(R Z1125 u82 82),Z2145,(R (R Z2880 u64 64) u184 184),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1546 94),Z2392,(R u94 Z3193 94)⟩,⟨(R Z598 u74 74),Z1756,(R Z2619 u179 179),Z3443⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1940 101),(R Z2776 u22 22),Z3821⟩,⟨(R u71 Z1169 71),Z2223,Z2911,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4013 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1217,(R (R Z2270 u107 107) u124 124),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z369 71),(R Z4132 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1571,Z2468,Z3261⟩,⟨(R u7 Z725 7),(R Z1842 u164 164),(R u60 Z2658 60),Z3525⟩,⟨Z961,Z2033,Z2803,Z3928⟩⟩,⟨⟨⟨Z182,Z4067,Z182,Z182⟩,Z1358,Z2335,(R u57 Z3015 57)⟩,⟨⟨Z499,Z4151,Z499,Z499⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),(R Z3316 u124 124)⟩,⟨Z778,(R u37 Z1875 37),Z2689,Z3665⟩,⟨(R Z1020 u82 82),(R u57 Z2070 57),Z2839,Z3953⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1428,Z2369,(R u121 Z3137 121)⟩,⟨(R u10 Z550 10),Z1724,Z2588,Z3384⟩,⟨Z802,(R u37 Z1906 37),(R u101 Z2740 101),Z3753⟩,⟨(R u7 Z1137 7),(R Z2165 u74 74),Z2889,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R (R Z1551 u90 90) u93 93) 94),Z2406,Z3211⟩,⟨Z629,Z1761,Z2642,Z3469⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z2783,Z3854⟩,⟨(R u71 Z1175 71),(R u60 Z2229 60),(R u57 Z2924 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1199,(R u60 Z2235 60),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u29 Z1557 29),(R Z2430 u107 107),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z700 u74 74),(R (R Z1788 u3 3) u33 33),Z2647,Z3491⟩,⟨(R Z938 u3 3),(R u101 (R u71 Z1999 71) 101),Z2791,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,(R u37 Z2284 37),(R u121 Z2980 121)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4138,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1588,Z2485,Z3294⟩,⟨(R u71 Z746 71),Z1848,(R u60 Z2665 60),Z3613⟩,⟨(R u18 Z973 18),Z2052,Z2811,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,Z1381,(R Z2351 u14 14),(R u57 Z3106 57)⟩,⟨⟨(R Z515 u3 3),Z4157,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u94 Z1644 94),(R u121 Z2532 121),Z3322⟩,⟨Z788,(R u101 Z1889 101),(R Z2699 u124 124),Z3696⟩,⟨Z1050,(R u121 Z2096 121),Z2855,Z3959⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2374,Z3166⟩,⟨Z579,(R (R Z1737 u2 2) u33 33),(R Z2593 u82 82),Z3412⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1913 37),Z2754,Z3773⟩,⟨(R u7 Z1146 7),Z2181,Z2896,(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1203 u22 22),Z2241,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1562,Z2444,Z3241⟩,⟨(R u7 Z713 7),Z1818,Z2651,Z3501⟩,⟨Z945,Z2023,Z2795,Z3914⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,Z1228,(R u101 Z2313 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z436 u74 74),(R Z4142 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1600 u93 93),(R u57 Z2490 57),Z3304⟩,⟨Z758,Z1861,Z2676,Z3641⟩,⟨Z1003,Z2056,Z2824,Z3945⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,Z1389,Z2359,(R u57 Z3116 57)⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,Z1657,(R u18 Z2554 18),Z3327⟩,⟨Z795,(R u101 Z1895 101),(R u37 Z2710 37),Z3706⟩,⟨(R (R Z1073 u69 69) u93 93),(R u10 Z2124 10),Z2862,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4106 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1540 94),Z2383,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z595 u74 74),Z1753,(R Z2615 u179 179),Z3425⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),Z2765,Z3813⟩,⟨(R u71 Z1163 71),(R Z2193 u171 171),Z2908,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4010 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1212,Z2262,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u29 Z1566 29),(R (R Z2460 u64 64) u176 176),Z3258⟩,⟨(R u7 Z720 7),(R Z1839 u164 164),(R u60 Z2655 60),Z3519⟩,⟨Z952,Z2029,Z2799,Z3922⟩⟩,⟨⟨⟨Z178,Z4048,Z178,Z178⟩,(R u121 Z1277 121),Z2329,(R u57 Z3012 57)⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u14 14),Z4147,(R (R u10 (R Z462 u2 2) 10) u14 14),(R (R u10 (R Z462 u2 2) 10) u14 14)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),(R Z3311 u124 124)⟩,⟨Z775,Z1868,Z2683,Z3651⟩,⟨(R Z1017 u82 82),Z2061,Z2833,Z3950⟩⟩,⟨⟨⟨Z290,Z4084,Z290,Z290⟩,Z1393,Z2366,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z546,(R u101 (R u65 Z1704 65) 101),Z2573,Z3353⟩,⟨Z799,(R u101 Z1901 101),(R u101 Z2729 101),Z3747⟩,⟨Z1129,Z2148,(R (R Z2881 u64 64) u184 184),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 (R (R Z1547 u90 90) u93 93) 94),Z2394,(R u94 Z3199 94)⟩,⟨Z599,Z1757,(R Z2620 u179 179),Z3445⟩,⟨(R u26 (R u18 Z879 18) 26),(R u101 Z1941 101),(R Z2778 u22 22),Z3823⟩,⟨(R u71 Z1171 71),Z2225,(R u57 Z2919 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4015 u22 22),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1219,(R (R Z2274 u107 107) u124 124),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z370 71),Z4133,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1572,Z2478,Z3262⟩,⟨(R u71 Z736 71),(R Z1843 u164 164),Z2659,Z3545⟩,⟨Z964,Z2034,Z2804,Z3930⟩⟩,⟨⟨⟨Z183,Z4068,Z183,Z183⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2340,(R u121 Z3036 121)⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,(R u94 Z1634 94),(R u121 Z2519 121),Z3317⟩,⟨(R Z779 u14 14),(R u37 Z1879 37),Z2692,Z3666⟩,⟨Z1021,(R u57 Z2076 57),Z2841,Z3954⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4092,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1437,Z2370,(R u121 Z3142 121)⟩,⟨Z551,Z1726,(R Z2589 u82 82),Z3385⟩,⟨Z803,(R u37 Z1907 37),(R u101 Z2742 101),Z3754⟩,⟨(R u7 Z1139 7),(R Z2166 u74 74),Z2890,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4115,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1553,Z2408,Z3226⟩,⟨Z632,Z1763,Z2643,Z3470⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),Z2784,Z3866⟩,⟨Z1182,(R u60 Z2231 60),(R u57 Z2926 57),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1200,(R u60 Z2237 60),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1558,(R Z2434 u107 107),(R (R Z3235 u64 64) u191 191)⟩,⟨Z705,(R (R Z1791 u3 3) u33 33),Z2648,Z3495⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z2000 71) 101),Z2792,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1225,(R u37 Z2285 37),Z2999⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4139,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,Z1589,Z2486,Z3298⟩,⟨(R u71 Z748 71),Z1855,Z2666,Z3632⟩,⟨(R u18 Z982 18),Z2053,Z2813,Z3940⟩⟩,⟨⟨⟨Z189,Z4073,Z189,Z189⟩,Z1384,(R Z2354 u14 14),(R u57 Z3110 57)⟩,⟨⟨(R Z519 u3 3),Z4158,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u94 Z1645 94),Z2537,Z3323⟩,⟨Z790,(R u101 Z1890 101),Z2700,Z3699⟩,⟨Z1053,(R u121 Z2100 121),Z2856,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2375,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z581,Z1749,Z2594,Z3415⟩,⟨(R u18 (R u1 Z817 1) 18),(R u101 Z1932 101),Z2755,Z3774⟩,⟨(R u7 Z1148 7),Z2183,Z2902,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4007 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1205 u22 22),(R u60 Z2242 60),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1563,Z2450,Z3247⟩,⟨(R u7 Z714 7),Z1822,(R u60 Z2652 60),Z3505⟩,⟨Z947,Z2025,Z2796,Z3916⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4044,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1232,(R u101 Z2316 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 (R u10 Z443 10) 26),(R Z4143 u107 107),(R u26 (R u10 Z443 10) 26),(R u26 (R u10 Z443 10) 26)⟩,(R Z1603 u93 93),(R u57 Z2493 57),Z3305⟩,⟨Z764,Z1865,Z2677,Z3644⟩,⟨Z1004,Z2057,Z2829,Z3947⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,Z1390,Z2361,(R u57 Z3117 57)⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,(R u101 (R u65 Z1692 65) 101),(R u18 Z2560 18),Z3328⟩,⟨Z796,(R u101 Z1896 101),(R u37 Z2712 37),Z3743⟩,⟨(R (R Z1075 u69 69) u93 93),(R u10 Z2135 10),Z2863,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1541 94),Z2388,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1754,(R Z2616 u179 179),Z3427⟩,⟨(R Z859 u82 82),(R u101 Z1938 101),Z2767,Z3816⟩,⟨(R u71 Z1165 71),(R Z2194 u171 171),Z2909,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4011 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1213,Z2264,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z367 71),Z4130,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u29 Z1568 29),(R (R Z2461 u64 64) u176 176),Z3259⟩,⟨(R u7 Z722 7),(R Z1840 u164 164),(R u60 Z2656 60),Z3521⟩,⟨Z954,Z2030,Z2800,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z179,Z4049,Z179,Z179⟩,(R (R Z1282 u90 90) u93 93),Z2330,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2506 57),(R Z3312 u124 124)⟩,⟨Z776,Z1869,Z2685,Z3661⟩,⟨(R Z1018 u82 82),Z2064,Z2834,Z3951⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,Z1425,Z2367,(R u121 Z3132 121)⟩,⟨(R u10 Z547 10),Z1712,Z2578,Z3359⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101),Z3749⟩,⟨(R u7 Z1132 7),Z2154,(R (R Z2884 u64 64) u184 184),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 (R (R Z1548 u90 90) u93 93) 94),Z2401,(R u94 Z3200 94)⟩,⟨(R (R Z621 u5 5) u14 14),Z1758,Z2627,Z3446⟩,⟨(R (R u18 (R Z887 u2 2) 18) u22 22),Z1958,Z2780,Z3824⟩,⟨(R u71 Z1172 71),(R u60 Z2226 60),(R u57 Z2920 57),(R Z3991 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4016 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1220,Z2276,(R u121 Z2945 121)⟩,⟨⟨Z386,Z4134,Z386,Z386⟩,Z1584,Z2482,Z3263⟩,⟨(R u71 Z739 71),(R Z1844 u164 164),(R u60 Z2661 60),Z3547⟩,⟨Z969,Z2048,Z2806,Z3932⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2341,(R u121 Z3038 121)⟩,⟨⟨Z509,Z4153,Z509,Z509⟩,(R u94 Z1635 94),(R u121 Z2523 121),Z3318⟩,⟨(R Z780 u14 14),(R u37 Z1880 37),(R Z2694 u124 124),Z3668⟩,⟨(R Z1022 u82 82),(R u57 Z2080 57),Z2843,Z3955⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4094,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1442 u90 90) u124 124),Z2371,(R u121 Z3143 121)⟩,⟨(R u10 Z557 10),Z1729,(R Z2590 u82 82),Z3386⟩,⟨Z804,(R u37 Z1908 37),(R u101 Z2745 101),Z3756⟩,⟨(R u7 Z1141 7),(R Z2167 u74 74),Z2891,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z334,(R Z4116 u107 107),Z334,Z334⟩,(R u29 Z1554 29),Z2411,Z3231⟩,⟨Z638,Z1765,Z2644,Z3471⟩,⟨Z928,(R u37 (R u7 Z1974 7) 37),Z2786,Z3868⟩,⟨Z1187,Z2232,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
