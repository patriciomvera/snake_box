import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 1613893) (lf 140203773485231)) (node (node (lf 647199) (lf 13892943916) (lf 647199) (lf 647199)) (lf 130304007577771) (lf 123159329751244) (lf 8389402689)) (node (node (lf 84022336846697872777953286) (lf 15033172047) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 837769598262853778) (lf 68725718605853) (lf 3391789)) (node (lf 2080595991) (lf 95509714830349899919622172) (lf 1603340847750594628) (lf 3440993))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 98531217821735768159698950) (lf 1007699)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 46734814781461) (lf 3522821)) (node (node (lf 31338296188937) (lf 123159664394326) (lf 31338296188937) (lf 31338296188937)) (lf 93696104703966975552176150) (lf 123709890928797) (lf 3391803)) (node (lf 53328528793625) (lf 35738356244511) (lf 16040911015) (lf 3391851))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 1925315) (lf 13798732086115580952630)) (node (node (lf 1677893651) (lf 139650460008506) (lf 1677893651) (lf 1677893651)) (lf 3288719401) (lf 14967038163) (lf 3211543)) (node (lf 10404368998033204142098) (lf 4362543145) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 106113677893777) (lf 140200686117023) (lf 7315742821) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 13087604776) (lf 92919001325701) (lf 92919001325701)) (lf 32438613270563) (lf 8707854109071898083468) (lf 139104060407996)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 864788446912512144) (lf 6241869851) (lf 3440927)) (node (lf 85837127663781805736230924) (lf 855786745484361882) (lf 15101304993) (lf 3473749)) (node (lf 11476983971) (lf 106115691421857) (lf 139104127639725) (lf 12214255623)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (lf 6778298373) (lf 5704818693) (lf 909421)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 130304812916909) (lf 6107603027) (lf 3195139)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674337452068) (lf 53332555702301) (lf 3375413)) (node (lf 86441664369572614550798358) (lf 103916399599773) (lf 1603340847750348836) (lf 3375461))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 5436383241) (lf 679987)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 1531270608053633044) (lf 3178765)) (node (node (lf 10330428900450345582600) (lf 139652339056726) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855784546461073558) (lf 139103053717709) (lf 3244351)) (node (lf 35736342700049) (lf 34638576148511) (lf 1892521) (lf 3375473))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 10920724719606218145828) (lf 5436448837) (lf 8523833403)) (node (node (lf 15944596496389) (lf 13893107776) (lf 15944596496389) (lf 15944596496389)) (lf 4362477613) (lf 15101255893) (lf 3408153)) (node (lf 102814874558611) (lf 1531963) (lf 140202833862815) (lf 3490121)) (node (lf 123708011454617) (lf 140200551866543) (lf 59930565189677) (lf 3441021))) (node (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 909391) (lf 17114710206)) (node (node (lf 954846693886673028) (lf 15301640259) (lf 954846693886673028) (lf 954846693886673028)) (lf 483379) (lf 14967087323) (lf 3391779)) (node (lf 86322065875085) (lf 4094124077) (lf 7181475939) (lf 3408215)) (node (lf 1351717) (lf 869299194305052832) (lf 139104127393965) (lf 12885426183)))) (node (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 97926681115943859833552900) (lf 893009)) (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 14430150867) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 17046683727) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674337337364) (lf 105180088500219139439820828) (lf 3506485)) (node (lf 10671579287) (lf 139101174472877) (lf 1892455) (lf 3506533))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 180325276221448) (lf 1728691)) (node (node (lf 1812127763) (lf 12482895930) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 14832803989) (lf 3244303)) (node (node (lf 10268893321) (lf 139653010145376) (lf 10268893321) (lf 10268893321)) (lf 104465886920854) (lf 9298167940976811344076) (lf 3408193)) (node (lf 87046201075363972919820304) (lf 106115691405495) (lf 7181459499) (lf 3539313))) (node (node (node (lf 2751537157) (lf 126454307012636) (lf 2751537157) (lf 2751537157)) (lf 92919941079177) (lf 7315628109) (lf 8389615709)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783085) (lf 15101255833) (lf 3522841)) (node (lf 981871590655615122) (lf 94905178115550791936065562) (lf 8265145767599913156766) (lf 3244363)) (node (lf 8265006124671490523280) (lf 7084410014100092207262) (lf 8389501005) (lf 10200743943))) (node (node (node (lf 9887797121270329483268) (lf 138549740404776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 1958095) (lf 1040509)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 14967070875) (lf 3309863)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 15772459235) (lf 3539287)) (node (lf 3020202019) (lf 565315) (lf 1135037413527748780) (lf 1597575)))) (node (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (lf 1026915284316102788) (lf 1026937276964839618) (lf 974947)) (node (node (lf 1140957193) (lf 12214460470) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 8043744303020015894674) (lf 3449251)) (node (node (lf 31337759301653) (lf 125358553464916) (lf 31337759301653) (lf 31337759301653)) (lf 34638307581975) (lf 139103053766869) (lf 3473719)) (node (lf 14966579351) (lf 1135011022429847708) (lf 13208400238163494748198) (lf 3424615))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 1925325) (lf 8523800631)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 12618104422856248672326) (lf 3358995)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 3825655833) (lf 69825498701911) (lf 3227973)) (node (lf 123708011454623) (lf 106115691372719) (lf 16040943843) (lf 3506547))) (node (node (node (lf 2751668233) (lf 100066832859176) (lf 2751668233) (lf 2751668233)) (lf 11879653541) (lf 15906513101) (lf 16980476124)) (node (node (lf 5704425477) (lf 647235) (lf 5704425477) (lf 5704425477)) (lf 106114751766673) (lf 1843353) (lf 3375389)) (node (lf 51129237069845) (lf 855787295844221098) (lf 6510321697) (lf 3440973)) (node (lf 87650737709102135901454371) (lf 4362592305) (lf 68726792429613) (lf 11274616839))) (node (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651596) (lf 794705) (lf 1040449)) (node (node (lf 47830836387863) (lf 14227767375) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 53332555817045) (lf 3457321)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 8634112179769926238370) (lf 3318163)) (node (lf 24741763391493) (lf 1614019) (lf 7449960495) (lf 14227767303))))) (node (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (lf 3020201989) (lf 5704884293) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915460059301) (lf 114912791199888) (lf 794689)) (node (node (lf 84023517546408279781031942) (lf 15034081376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3825623061) (lf 53332555767885) (lf 3440941)) (node (lf 4228112407) (lf 106115557187757) (lf 1603340847750594596) (lf 3490145))) (node (node (node (lf 78582687194285503361908741) (lf 13087473688) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 963883583311200390) (lf 1007667)) (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 51132995510293) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 125358687682646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 93696104730988573316399126) (lf 139103322218701) (lf 3440955)) (node (lf 18143888220177) (lf 35738356211759) (lf 1071983720075411622) (lf 3441003))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 31338833174537) (lf 1925339) (lf 8389615723)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 14430134423) (lf 3277079)) (node (lf 10404369013426501148690) (lf 4362543129) (lf 105785658223678075989245982) (lf 3375433)) (node (lf 123705863938193) (lf 105015911309487) (lf 8389501035) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 11274936360) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 663631) (lf 2089087)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (lf 864788446778294416) (lf 8255168603) (lf 3178785)) (node (lf 88521223397525) (lf 1548349) (lf 1013431976714698912) (lf 3490133)) (node (lf 12013854883) (lf 869299194305052832) (lf 139104127590605) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 95119098552483) (lf 6778560517) (lf 7449976913)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 5704933395) (lf 3227907)) (node (node (lf 118209782145171) (lf 15436734566) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674337452052) (lf 68725718556749) (lf 3391797)) (node (lf 10805829783) (lf 139100906021037) (lf 15906676963) (lf 3391845))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 180325276237892) (lf 13651140118577370775602)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 12544200348022960848916) (lf 3244301)) (node (node (lf 10268893333) (lf 125359358771296) (lf 10268893333) (lf 10268893333)) (lf 104465887019174) (lf 121510330736797) (lf 3277119)) (node (lf 53328528744465) (lf 69823216705591) (lf 1876137) (lf 3408241))) (node (node (node (lf 1140924421) (lf 117658213859356) (lf 1140924421) (lf 1140924421)) (lf 10920724715757726105608) (lf 6241787981) (lf 8255266875)) (node (node (lf 1946361877) (lf 116561118134336) (lf 1946361877) (lf 1946361877)) (lf 4362477609) (lf 1761493) (lf 3424537)) (node (lf 120409073885339) (lf 34638576050203) (lf 140202699612375) (lf 3539273)) (node (lf 123708011454609) (lf 140200551866527) (lf 8389501029) (lf 3473789))) (node (node (node (lf 24740957888517) (lf 123156577386536) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 1712335) (lf 17114579134)) (node (node (lf 954848892909928580) (lf 15302418532) (lf 954848892909928580) (lf 954848892909928580)) (lf 417827) (lf 14832853203) (lf 3457315)) (node (lf 121506572230805) (lf 4094124061) (lf 6778806307) (lf 3424599)) (node (lf 24741763391523) (lf 106115624206496) (lf 1135037413930598604) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (lf 125905424130181) (lf 117111747289221) (lf 892977)) (node (node (lf 1695919) (lf 105565330604086) (lf 1695919) (lf 1695919)) (lf 8707709976289488486540) (lf 14698586323) (lf 3293443)) (node (node (lf 1253401) (lf 17047347326) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 105181121531399715726917660) (lf 3522869)) (node (lf 12819095707) (lf 139101174472861) (lf 61029808136231) (lf 3539301))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 12175328519692063703106) (lf 15168323762)) (node (node (lf 82814444134824463330082835) (lf 13893058618) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 990909030104334484) (lf 3260687)) (node (node (lf 10805780629) (lf 126459138850916) (lf 10805780629) (lf 10805780629)) (lf 855784546461073558) (lf 8265136760400524181660) (lf 3440961)) (node (lf 88521357631641) (lf 106115691405487) (lf 109412288176133265261609002) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 11342766245) (lf 100344827939109294114897932) (lf 8389615677)) (node (node (lf 5704458261) (lf 126456722931776) (lf 5704458261) (lf 5704458261)) (lf 106114751783081) (lf 1761433) (lf 3195163)) (node (lf 981886983952621714) (lf 105015911276715) (lf 1843297) (lf 3260747)) (node (lf 2617548835) (lf 9371810785588483047582) (lf 8389500973) (lf 10201653272))) (node (node (node (lf 95117487743109) (lf 139649252048936) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 1712209) (lf 8523849825)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 14698569883) (lf 3375401)) (node (lf 8117414157133615939732) (lf 4362575917) (lf 15772475619) (lf 3359067)) (node (lf 55528357404707) (lf 581699) (lf 1957999) (lf 647175)))) (node (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1026932878448541828) (lf 974931)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 1744981) (lf 3482023)) (node (node (lf 31338296188951) (lf 126458065109076) (lf 31338296188951) (lf 31338296188951)) (lf 65424633159703) (lf 121510733455517) (lf 3506487)) (node (lf 14966841503) (lf 1564735) (lf 13208400242012120989734) (lf 3457383))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 1794255) (lf 7986798679)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 12618104422856248672278) (lf 3490067)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558569) (lf 53332690001951) (lf 3342661)) (node (lf 88521223381137) (lf 106115691372703) (lf 16040943787) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 102265856147496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 792726454291169416) (lf 15906611405) (lf 16980476092)) (node (node (lf 83418980732527781374738436) (lf 1597519) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751733905) (lf 123159665344664) (lf 3440925)) (node (lf 85835946946058649289785356) (lf 855787295844221082) (lf 12986944728738600452128) (lf 3375445)) (node (lf 11208532131) (lf 4362592289) (lf 59930162339885) (lf 11275395112))) (node (node (node (lf 918820095555379332) (lf 11543273516) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 6510223377) (lf 8523620417)) (node (node (lf 47832447000599) (lf 14228774996) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 53332555816989) (lf 3506473)) (node (lf 2214846487) (lf 4094009373) (lf 1876069) (lf 3342687)) (node (lf 55528357437477) (lf 1630403) (lf 8523735143) (lf 14228185172))))) (node (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 6778363941) (lf 6778626117) (lf 1076488969238724782)) (node (node (lf 1187975) (lf 117659287601196) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 1728595) (lf 3162371)) (node (node (lf 100615582834835) (lf 15301640271) (lf 100615582834835) (lf 100615582834835)) (lf 4094107669) (lf 68725987057749) (lf 3457325)) (node (lf 6375596055) (lf 106115557187741) (lf 1603336999258325028) (lf 3514795))) (node (node (node (lf 10000343173) (lf 10201194520) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1035941177349128326) (lf 811091)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 1531274456545771588) (lf 3383707)) (node (node (lf 10330428896601853558792) (lf 126458199326806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015642841255) (lf 123709890863261) (lf 3244349)) (node (lf 35736342732825) (lf 35738356211743) (lf 1892581) (lf 3457387))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 31338833158153) (lf 1053962173398220994) (lf 8389615707)) (node (node (lf 1946329107) (lf 13087801408) (lf 1946329107) (lf 1946329107)) (lf 26941055115281) (lf 14967038103) (lf 3326231)) (node (lf 102815008792731) (lf 3825541145) (lf 140202833862875) (lf 3408201)) (node (lf 123708011454621) (lf 105015911309471) (lf 7315742765) (lf 3391869))) (node (node (node (lf 756688309476966532) (lf 13892911144) (lf 756688309476966532) (lf 756688309476966532)) (lf 58827831894059) (lf 647239) (lf 8523604031)) (node (node (lf 702645114753925252) (lf 15033172035) (lf 702645114753925252) (lf 702645114753925252)) (lf 1466419) (lf 6376087579) (lf 3277089)) (node (lf 88521223397517) (lf 4362575931) (lf 1859683) (lf 3539285)) (node (lf 15235080355) (lf 106115624304816) (lf 139104127590573) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 125905424130211) (lf 55531042086981) (lf 909393)) (node (node (lf 1433735) (lf 138550008840236) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 6107619411) (lf 3252619)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387139474911428628) (lf 51132995575837) (lf 3424565)) (node (lf 12819112095) (lf 139100906021021) (lf 15906676901) (lf 3424613))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 180324605132808) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1531274456545656852) (lf 3162383)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 104465887019158) (lf 139103053717661) (lf 3350935)) (node (lf 53330676293657) (lf 96114251527134608856825886) (lf 15436906664) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 123155772080156) (lf 22541666164741) (lf 22541666164741)) (lf 10920724719606218145800) (lf 6241755205) (lf 8255135803)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 14430150809) (lf 3473689)) (node (lf 102815008776339) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3162443)) (node (lf 8264866511433774596240) (lf 140200551833775) (lf 7315693645) (lf 3539325))) (node (node (node (lf 42334217805837) (lf 125355600674856) (lf 42334217805837) (lf 42334217805837)) (lf 129205167038635) (lf 1695943) (lf 140203706269886)) (node (node (lf 954848893111279748) (lf 15435874371) (lf 954848893111279748) (lf 954848893111279748)) (lf 417811) (lf 14832853147) (lf 3211559)) (node (lf 121508719730829) (lf 8389107771) (lf 7181492323) (lf 3473751)) (node (lf 2751766563) (lf 106115489988768) (lf 1135037413930598572) (lf 1597447)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 125907840311429) (lf 663601)) (node (node (lf 927837191354318982) (lf 12214362166) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 14698602707) (lf 3326211)) (node (node (lf 18143619768341) (lf 117661971955796) (lf 18143619768341) (lf 18143619768341)) (lf 31339772796951) (lf 139103322218715) (lf 3359031)) (node (lf 14966579355) (lf 139100905906333) (lf 13208400242012121219142) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 139648178307096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 1695949) (lf 8523800679)) (node (node (lf 10403094675) (lf 116560715481146) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 1761367) (lf 3293455)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362543159) (lf 1826911) (lf 3506497)) (node (lf 106113677910173) (lf 106115691405471) (lf 16040960235) (lf 3391859))) (node (node (node (lf 1677860873) (lf 139648446742556) (lf 1677860873) (lf 1677860873)) (lf 97318121824393) (lf 14027432133) (lf 14020088513050138345532)) (node (node (lf 1946329093) (lf 138551351017536) (lf 1946329093) (lf 1946329093)) (lf 106114751766697) (lf 1843413) (lf 3244315)) (node (lf 1286173) (lf 105015911211163) (lf 53332690051153) (lf 3293515)) (node (lf 2885984291) (lf 1581121) (lf 7315497005) (lf 10469212167))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 6510223437) (lf 8523849793)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 999920078253867162) (lf 3408169)) (node (lf 8117414157133615939724) (lf 4362575901) (lf 15504007331) (lf 3277149)) (node (lf 6778298403) (lf 680003) (lf 7449960551) (lf 1105999)))) (node (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (lf 30239321546787) (lf 1026937276495052932) (lf 974899)) (node (node (lf 3288604689) (lf 116560447045686) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 51132995625029) (lf 3490053)) (node (node (lf 31337759301641) (lf 138552693194836) (lf 31337759301641) (lf 31337759301641)) (lf 93696104730989123407855654) (lf 139103053766813) (lf 3522871)) (node (lf 1318945) (lf 35738356244535) (lf 15504007335) (lf 3506535))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 1925327) (lf 7986798647)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 12618104419007622332438) (lf 3522835)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558553) (lf 69825364451415) (lf 3211591)) (node (lf 106113677893785) (lf 140200686117047) (lf 1071986469458690218) (lf 3277175))) (node (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 1400875) (lf 14832738445) (lf 16980345020)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544936) (lf 1794139) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 15101321437) (lf 3391829)) (node (lf 11476967587) (lf 96716463925156082222497824) (lf 139104127639781) (lf 11543085063))) (node (node (node (lf 139271) (lf 13087637548) (lf 139271) (lf 139271)) (lf 97318390292645) (lf 663569) (lf 1024097)) (node (node (lf 47832446984211) (lf 14362001487) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 68725718605909) (lf 3522857)) (node (lf 4228128799) (lf 8389107757) (lf 59930162520101) (lf 3375457)) (node (lf 2751766533) (lf 1728707) (lf 7449927727) (lf 14362001415))))) (node (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (lf 55528357404677) (lf 6778691653) (lf 1144045712696787118)) (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 130304007577765) (lf 5839167571) (lf 3187075)) (node (node (lf 100615985504407) (lf 15302516836) (lf 100615985504407) (lf 100615985504407)) (lf 3825508373) (lf 53332555767837) (lf 3522861)) (node (lf 6375858207) (lf 139101174472891) (lf 13134568224772871192612) (lf 3539297))) (node (node (node (lf 11074084997) (lf 13892780056) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 4765294601) (lf 811059)) (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 1531274456545771540) (lf 3211529)) (node (node (lf 10330428900450345598984) (lf 138552827412566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015642742935) (lf 139103322218653) (lf 3211583)) (node (lf 53328528777241) (lf 34638576148527) (lf 15504023721) (lf 3285391))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 31339370061833) (lf 1679437) (lf 8389615675)) (node (node (lf 5704425491) (lf 12885549120) (lf 5704425491) (lf 5704425491)) (lf 3288703017) (lf 999917328870719638) (lf 3375385)) (node (lf 120407194837147) (lf 35737953443865) (lf 140202833862871) (lf 3457353)) (node (lf 106113677861009) (lf 140200551866551) (lf 68726792478821) (lf 3416479))) (node (node (node (lf 1155085) (lf 116559507521576) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 778319) (lf 17114710238)) (node (node (lf 954848893111279762) (lf 15033983072) (lf 954848893111279762) (lf 954848893111279762)) (lf 450611) (lf 104576584825608357357961242) (lf 3359011)) (node (lf 121506840682651) (lf 35738222026781) (lf 6913040483) (lf 3359063)) (node (lf 8338730055520019054755) (lf 106115624304800) (lf 130307497500845) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 55531042021381) (lf 909361)) (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 5839151123) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 16913129596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141673934684180) (lf 68725718556701) (lf 3473717)) (node (lf 14966595743) (lf 106115557073053) (lf 1062975421309026468) (lf 3457381))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 180325276237832) (lf 1859763)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14832804051) (lf 3211535)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 100617260679318) (lf 139103053652125) (lf 3375425)) (node (lf 87045020344130017658339344) (lf 96114251522628260181950494) (lf 1925227) (lf 3482023))) (node (node (node (lf 1677795333) (lf 125354795368476) (lf 1677795333) (lf 1677795333)) (lf 10920724719606218129416) (lf 5167947789) (lf 2072701)) (node (node (lf 1677893637) (lf 123158187999296) (lf 1677893637) (lf 1677893637)) (lf 97318524526761) (lf 1843415) (lf 3490073)) (node (lf 120409073868947) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3195211)) (node (lf 8265006124671624773784) (lf 140200551833759) (lf 7315693613) (lf 3383707))) (node (node (node (lf 9887797112474236461060) (lf 126455112319016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 1827023) (lf 140203706269886)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 14967070931) (lf 3227943)) (node (lf 6936696433977169445004) (lf 33539064438813) (lf 6913024035) (lf 3490135)) (node (lf 55528088969251) (lf 1597507) (lf 1067481769849749676) (lf 1105987)))) (node (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (lf 1026915284316102818) (lf 125908377182341) (lf 1657385143260282928)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 14430134419) (lf 3350935)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 31339772698647) (lf 123709890977949) (lf 3408183)) (node (lf 12819095703) (lf 864795044787617948) (lf 13208400242012121219110) (lf 3408231))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 1794253) (lf 8523800663)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 65427317907479) (lf 3326223)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 53332690034775) (lf 3547567)) (node (lf 106113677910169) (lf 140200686117051) (lf 15906726059) (lf 3473779))) (node (node (node (lf 2751602697) (lf 94569274638376) (lf 2751602697) (lf 2751602697)) (lf 11879653543) (lf 14832771277) (lf 139104127525053)) (node (node (lf 5704491029) (lf 139650862661696) (lf 5704491029) (lf 5704491029)) (lf 97318390276241) (lf 1745049) (lf 3277083)) (node (lf 51129505521691) (lf 102816351084699) (lf 53332690051105) (lf 3342667)) (node (lf 2886000675) (lf 4362592317) (lf 68726792429645) (lf 10470088732))) (node (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307651620) (lf 663629) (lf 1040481)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 1810525) (lf 3424553)) (node (lf 8117414155484147122316) (lf 8389140541) (lf 15772442787) (lf 3211615)) (node (lf 3020234789) (lf 811075) (lf 8523735147) (lf 1695879)))) (node (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 6912925767) (lf 1007715)) (node (node (lf 5436088337) (lf 117659958689846) (lf 5436088337) (lf 5436088337)) (lf 4228259887) (lf 51132995624981) (lf 3514795)) (node (node (lf 31337759285257) (lf 139652204838996) (lf 31337759285257) (lf 31337759285257)) (lf 93696104730989123407855638) (lf 139103322218709) (lf 3359035)) (node (lf 35736342749209) (lf 35738356244527) (lf 16040911047) (lf 3539303))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 1384489) (lf 1794243) (lf 7986667575)) (node (node (lf 15944596496403) (lf 138550948364346) (lf 15944596496403) (lf 15944596496403)) (lf 26941189365801) (lf 12618104422856248573974) (lf 3178773)) (node (lf 50031738740763) (lf 31339772715033) (lf 69825364418591) (lf 3260743)) (node (lf 123705863938201) (lf 140200686117039) (lf 1941613) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 11274838056) (lf 92918464454789) (lf 92918464454789)) (lf 32438747504683) (lf 15906480269) (lf 139104060407996)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 6376104027) (lf 3522845)) (node (lf 85837127663780156267462668) (lf 846779546229620890) (lf 15101321377) (lf 3424597)) (node (lf 15235063971) (lf 106115691421873) (lf 130307900350637) (lf 11543830572))) (node (node (node (lf 647185) (lf 11543371820) (lf 647185) (lf 647185)) (lf 97318390292621) (lf 123709085556881) (lf 1024065)) (node (node (lf 47832447049751) (lf 14362992726) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 51133398294557) (lf 3309867)) (node (lf 6375612447) (lf 8389107741) (lf 59930162274341) (lf 3408225)) (node (lf 6778331173) (lf 1859779) (lf 140203773485287) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e22d8530958b0b9c5064ac39172230429c88b695830e0c1db83e8957f274404a82d107d12af61868abb8df20922250c6250942161255cc487094d2736196832b020e273255bc0ef09752ad6077833095670eec1dc809495631b4434c8308955f08140fb886c955b0b9c4bf4aab81ae2052554c2db13592a9e1e683cf01292a9616d80949547121c25e4aa1888614c254fc61d0c3629fa54ec7e701290c0e3148303095109c62dd82709537082c135828c95330ba41b6830e952f123429b84b8952b01d40dd81788e731eec39c4a9381f60492548c67d119d2a3e07784bc951b03cc0924a8b8aea18ca544c41f150f10ac25c87670e8527fe1fe865d0cb613ac4ff4a85925218fc4544a8385aa0f92540c7cb0e2a049a53fc30b14fb260c2534a7b86ee235a53cc0cb14e11d5e3ab843294ef034c5384a7583fe093a539c567140e28ec2c14a71825229be385830a94db0ba41b2830a94d70b9c1904a6988f610ba316c62d0b451b4631186270caa1b442c14a67890e101c2548a65936a1602531c40914c216642ca82270bea253a530c56d0ade253a397c505094d0cf619e839d05de0f7439787ca94bf18842534a5d85ce2802345c0830d621ab43dd87c10d161b8c00080bf0361296e07b80f312cd29660ff8a5785ce0c32139c36d04e5295610d832e94a70d0c1884a39880e28e2528c30d149f18a425349af94061be64d786f893d319544f484a68f7f16ac3df47cb81f618fc18f47bf8b9624da3cac41f0b311e3e16c82d101291b463e5878e8d971efc36546a38d461b42352c88f0722288a34dc30f0e121c3c352869b0f2a1e3c2ca86090b051abe3578082949b1c2c0944a4b883e159c2ca4a4992c20c3a523c19502a5291634d86f8948706741cd83e68def1efc37b4a41819a28823a8c751086528fe165834700b2093c51ec129130f1be43d786cc8ebb261c3ae4a3b8f161bd251cc5670b0128de38782050d361e3c51a45578aae048a51ac4070b1128ce06b8a2c9463101c517c5850c4a12a2516c507144928ae29a855a9453173c5054a27880e26a2512c4070959288e34188d69443069c50e4a1f8d0624c250ec0590251286e03c81789433034c2544a178722223a22fc393037a198422f8178825b04b412d4a1584620caa0fcc1f9049d1d4e3ba869188661a443a9496b84420e9c18e46cf8f0a1b3a4a9c57112a61962386c96b0d951a66386870f0d321a6c3e4878f0caa187c2c14a1386d20ba44bf4a1188f210ba507c109065d283631e82250639282e2c085890ace08140ff888b0b52215a504c03b007a0c82503c22504912816112824a892714642494a0381a60c423b3c7cf0ecd086617b83b106b5085e10b8007043128061be830893ff116c2db844493fb071c16d83ea8e57020c1d786bf8d661e9c3954685831e02a404a40db8002036c34287c10d7d124e24984b28e9b02a415780948d0f1a1c3a6843293f70ba41b2830893f3159c2c149f78f861a220e8c5b50c0e0aec15a8358839f073c04381d093eb09040e9822a93e7034c1858629095127c6324834c93df16144f6c961061127ae0de81bf119d27a63e4875f8f7e1d7a4f1c2d513c5279e31c83ab063d0f161e18095028a0f141ad43c384d20f0a3a7c5bf04f51b763a7843287870f0c1ac469f8d3e1b721e5c3c9079602524f2c5470cd5278e105825a93c309ac1af43b587660ed24e1c35b06be06344e149df859e02524eec38d0cb9276e1e3832c93b314b44ebc3930cb927561dd83e292b3214c4ac883893a70f9c4e8c3bf078202524cbc9970f29273e1d8832c939b08cc04a49cb930612a24e4c4871055271e1b98377111927164c1830e93870acc04a49c18b7e26fe27b86588e7f1e9c39f49bd92e216623e5c7af0f9526ee11882f9065d26e61de8668936f25842c243b5876a02524dac78f0f5e1d824d9c23313630ee4198432984620be419449af8d361c3a36fc6a30dbd1c163d78704935b0b4c04a478b8f8e1e2a4d5c3b706b526a624384a8934f0dfc28786548da71f0c36947018f8e1c024d2c70d0f7e1c0a4c7c98f0eb9268e2f2865a93430b5412d48df91be00524cfc7fb11f602523c6c7bf0f1922be45787e700292676190899b92da1bca4ccc19502a1265e3e787a8932b048c38ac7150f9e1b1a4c9c08308661abc3e1874e92b3196c32e85e112b12646296865c8f071e143c1498f8f8e1dfa3ccc7bf0f311c76351871c8ed71efc3b5498d8b7e196a4c5c2250b2d1c4e351871293130494385c70b130f1f1c3644985877a19aa4c1c7630e211ece3d9862a930301d414b46b78e821a5e04186970d6d25fe0fb830892fb0df44bdc205061108f60f0823c92f306e40e5809492ef07fc184497585d21954185897392961f223b1c69f0ec509ce174830a83bb0a5c14981dd04e51f163e387c492e31e244b7c7cf0f291cbe397896d8f9e1c524b5c7bf0e6525a60b0815d00d604ec09c89678002020c34487c30d5d2596000868d8d1a1a2a4b1c58312c31c3c4afc7af0f1d257624a84c692b70b9c18549598a3214a42224957877a0f1c1cb49558f8e1d724a9c5150a4611124a8c08701120f424a7c00108661a2c3dd8750929b147c32c494b8d321c324a4c715063d251e3e3870a928b0e241aa8292928722ec45a8941880e1292220c441002924fe11485fd0b2d) (q (ReplayFast.packedGroup 6 0x2d0e2e085690b052d0624484f9094d1eee00487ba96132c2437a4b3f8b0a1e4c3c887130ec60c343148a18967b04ec1a846ad83ee0d14501870f0e0a1c44581827b04ee01b403580f08d0f09ec13b806f04c61a1c354469787da0f9c1dd878e81e3034c174826104be098c3a8875712ca1a5c245813b01e21ab257fc8c915fd2cee3858a1c95df00245774ac983ee2b2259cc03b0072049259bc6f9049d2cd60fb8b04956b086c55a4a3d868a28f453a4b2b819a141c5958a40966710b42c28b318f161d12597c76112be1612596c7930b092cae364895514492ca64af8582964f17ec20f863b090e1d2c3b8879f085e10b425c84bd0b2a11dc204853d01ea2982592c1fb0b052c8e2da8498964306b40d2884c963f226c009800900221e8a58ec4bb16371d9c3634b19819a141c2534b17818e2c5606c894e96270abc24c4b118ace2c3e2038584961b14d423985628aaf03ec24387090e221d9c36787630aad2c2e2b385988f6b034c19f830d0e1e291402c8a0501a60cfc18687110e1e1b3c3a38a45067e2c1c02c8a1d049628440d082210d6d155e3da8557094d2c264a38a1295e300245784b0780a606ac0944b0580b2093a316c62d098d0766130856f03b12c0e162806904f52bce0048af29603122c2534aff8026004400487a095fb1bf43a54afb8722197257cc0d306152bde2e78a3495eb1ba4366400180021bfc1334af38022004c3aa4af1802600444574aef802600443bc4aed80b228423ddc0130f75298e1108a6295d71f2c3da839b15d314d43354ad384be259a531c21d14b527de20484ac92b31c6c3a484bc857f296c11082bf049923de10e81eb04951ade23286b7084123ce04382de91df07ec12748eb8c720c72473c191016e0442471c38900ea0a3246fc8e5120220044b3477b8d2e1dea39bc5ff0ae616f21f7c3ef0e6e259a46dc3b107060f8c3c7810713e917ae20b80330bd60a5a462c2ff15a6004244bc2e70f820c2c43ec9470e2d218617b83c706c1210e17f82fd087d208e17582ed12c91fee17b83c706b11fde02f80ac8fe30e0c16882d90fad1fb62e5886c8faf0ed404a814506b9053e276814f0f9f0bf41af44cd826a133408847c78c6212ca3e1c83703fe213a3e0c2e7063d1ef6173831c829f10fc0a782ff06bd053e0a7843e8f7700443d747b98c7a298a1e2c38907891ede42389588f6b18fc4fb4015900600523d3c80f0f4d1e963e987a48f471f8c3d147a18fd61e823d7c7fb11bd1e6e3ff879a8f0b202c3c247798fae1de23b9c8070ee51dbe409876e8eb31f6c3ac47558fbe1d52222c7f708891cde3fa87368e5b00dc39643fb808e0fea1f7c7ef07dd08f6022823c884711b4211442588da1092210c46507e61082222c7f10889004e00984448013002422240118022111200ac8e700291e9e47980148f4b208c00a47a3912e00523d0c8c500291e6e47180148f0b23bc00a4779908600523b9c8eb00291dbe47b80148eb3218400a475590fa005239bc8db00291cb63f68014887f10fc00a43fb87f600521f7c3ef00290ff61fe801487ff0ffc00a46958e5a1a52362c72d0d8910ce3bc843281071de404140018ef20002347c7a70d1d1bbe3dd86ee8dbb1f0c36e46898f861a22350c7c10d4102ce39b80b280471cdc01146fd8e6e1bf2383c7370e0d1b863e386e08d771f1c35d46b58f8e1ad2390c7c70e411ab63c286ac8d271e1434947498f0a1dba3a3c7850e911af63d786bc8d731ebc35c46eb8f5e1e6a374c7af0e8d139e3e784e683b31f3c0ec46b18f9e1ac2320c7bd0c8118ae3db862a8dcf1ee431546e18f6a18aa2d9c7a30b651af63d285b28d771e842d944e78ee6139a229c75908a510ce3aa843283b31b9c0ec46b98dd6076235ac6e903b10626370818881671af405946b18d7202ca356c6bb0165020e35a80828d431ab4041469d8d62020a011c6a100451a4e34e802280031a4c000468f8d1e000234ac6950001298e2018a6292d30dbc4b446bf85961afa544c63b1511296e01d8a5a878b0bdc1e2495990862562530c3f714c1074623881d092a70ffc4a9445f8a5e117a4fac2f7065924fe31e893e93cf00e44fa43c385ee0f0a3a6c2ef13cd08be01e822e845700f4115410180760402116c03d0459150e23385428a83119c2a0441187e2104202dc03900b5108601f8420820700ec081468588e21d32302c46f0d09120e2358482890311ac240410f8086043a088c04302210436021810c847b0ac411e423b808a08ea24cc4710c0910661fe849887f30fe420c441b87f2106a20ec3f90839181e23886068af30ffc2bc455188de1542211c3fb084510961fd842480cb01040324271856a09c2573c5fb15cb159c2cb4ae3877a0faa4fbc48701f612ea359c6b301051b0600089f70d811a26344800095c3017c12d49e380c6278a38fc7cf0e3d2b7e313858295bb042c19647b38f9e1eca36ac26b06b11a360a080010d1a1b521aac35505192b6e274866a949f293c185445d88b611741494ad98016010c001804101d604d254ec8b315392b5e17b838915a52b5617b8ad384da0d62568c81703fe20ba567c5b50cd12b361bf836d107914fe29f853d1325128625084a48dc7020c35687c10dc52b2e2ff866892930e6c3e789488d7f0b0416683ad875a1afc04146b38f4e1aca564c1ff1111) (ReplayFast.packedGroup 6 0x26b41f24bf583822fce16d83ec97732fcc44884cb116a034c5fa883d07262fdc5dc88ba97ef197428e8bcd0cb52fd608b88b9034e288428386cb0f0211e42ad86770a6a26144604bf397c2034c26588b497c3045c45c8be1117a0b9c45688b117e60c341858a5903ee0d8c45d89a310ed2fce17382250c7a01645b587090e221c3c4b686cf148a28345838a05049a07b40fe829f14b52f8645688b10b4a22ec52c81ff08f20164388870f0d9e1d1c5228125160e10c4125840b14c52f4e4eb883c96d70c8438a8124966f141c4f9c487094e12e41a3c9550ed1045e4f988bb099e22dc26a88b509b22074203811713e622ec1a38b370b9e21da59bc8b315f60e44291851517c2196a4f9c4d5116a0d1c5e9839110ee16ac42d82c713e60e4443b81f700b20d1459b8b6a931f1d243884117822e22f42d4898f10b52fc63878a4517df0b1c5824be9880e263a4a9c0d3112d0d1e4a985bf099e22dc26a88b5068e2f4c45d8be917db045c45e4beb936a12925f4cbd317d10d1e26a88b5068e22f42d28be98b5222ec42d84d9080e263c40e434792a6135445a84cf116e16fc4558117117617942d5887710b627cc1648363068e07dc5018be78df22c1208bc41f0c76121c2b3840714ce16043c487910ece1d1c25e842d022e27ca5f2c96114692f862f08af092a7254c4a688b492a7254c5f088aa931f034c4c74be189b2207432c84cf116e22ec27b8527128620f43b280cd0d462f8430588bc8ebb1d740914be38f661c224a1c4870936250a5f0c5a910b613645d1881c92a7253445a89530b56216a5efcbdf072d254e4a989f389b220724a9c8ab17a60d8c459895313e620f45efc5270cb127ce1a380cd034a2e8c51f86c903d2251c4aa858f080227ca5eec4bb1636048a5edc4910c652f6658d84bc979722cc28c8bca97af069c0914bd58e921e725e9c65d0cb614545e64bd18a3e19724c3c059049e261c0934bcf868e0b2c5824ba7974e199a5e6c8b30bba178c5784bcb8a522bc21b0c36106b20e140a84bc986da22aa5e3c96d06392f1615b8bc3857219a25e0c407144a26d42c449cb819e272c09486c9128e255418680211431272e00c801b13952ef63c387a70dab0bf436a478785fe05241ad45f9819a1e1c2fc8871177716a42d58939126a182c5df4b47819a06941a1837502462c34364460b880e159c31d841f14ce26a43ad876112de1ba42ca860b08552c364a3895513e517e63c38bbb126a169449c85f90d9e1d1c3b1874900b203341a28a1d033a2efc39ac63b090e107c55c842f097213dc58645f9977624d402c85a512721e1c06687350e220d145de88d50bf22874092819d01de133c49380fb114e2d1c45f89cf85ee273a2fcc90d11e220342fc8bbf899e249a2fcc6c912aa1b1c3b386a3019a18ec243841f157226a45b08aa309fe102407a8a610bf12ef61a280cd121a23c440681a505962e8c1ba86c90d460c2c1ee89550cf2187431386290736129c49e89e509fe17e44934bbb819a2ee6203898f868a07fc4c786270c4a272e4e5830c967f16442d6498f83fe2cfa3c3c92f0f0e229c5dc88710b5624d419c898e9773033419f898f126a169449c863d044a016451086c70d921b344b78955148a093430785970c4a2c624c7c507019a2ee45124787925e141c0d380cd131e21c41a2878708f22eea4c7c5ab126a11e4512898f17751e1e3c386a314392eee2ad85350d0619dc46a898512792ee63b286a3034e04a4091876112be1d6c4b7890d11e228842038055009e21c42d489390ace18f42c0893f0b0a182452d81d30b2d2ede1128a0d0b362ed63758718971b02e408845c98b922e325d9c48d091e253a5d8c0f901ea259a5d7c1fb058e173c5394bad8c0219a25d5c1ff0b052ea624380d30dba1d5c3bb8ba90ee22a8c25c80f90a812ea602c86fd0d462c145be812503fa03d434a45f9883e01643a587710f3e10b42178aa30b321654204840308fa03d407c821f0bf12e9e2f98594974b160431284a497470d1c06681a51439256631e8487083e03ec4ac83209743221c1c7884c973f24b45cec4cf12492e6e267888697331ba43b04b9785b20fb25cac3bd07cd2e4e55983e697230ea41d3869c93030b644c04b8f891612a25c6c569164905ee0bd812492d70bbc4b54b7b85de03dc5bd4b8b8c4a16625c4c7510ad625925c3c1ed0d111d4e0d080f7024d14463a98510970b0ef41964b8386320d3a5b4ca090fc12d6e2b58b6883f32ce45ad8992809b01340fc4b8183d608741244b7f863a298c18f4b7d849e074c1264b7b87520c7a5bcc5cd0b8215fc3ab86950916030c2544b77921e004c00480110f4d1eee47d87ba858b0b141274b7580a6068c0944b738436165a5b8c2e915f12dbe1cd866896db0b1c165887896d70d8c1c88a0303ee21da5b4c1ef0b052d9e5b086908bf31a244b286af0bf21d425b2cb5305de22521ffc3fd07fe18ca5b1c04d0042093a5b0c4a7089a12a2348c6910eea144a5afc6890dd92d76244813d09fe2d542734b5b87ea0fc42544b598bca197a5abc19f030a048a5aac48909be129a371c0d314d906c637181b096a70fd41fb87b2969f21945a74b518b9a1d425a7c009002600443ac4b4d87221a5a5a5c1ff14612d260cc810e968f0ba41a2880f121e2be450983630d2e22325a2c6ef045d))) (q (q (ReplayFast.packedGroup 6 0xc32605c4a90c4a16025c4c5691711300e16d82d315660254600c10706612fb630183bf0cd1056e377869c8287056c0b084e102850a86150829d0b2d2eae062830a963b0c243138584950307d44b249ad83fe16224c4c1c1036a025245bc3bd07ce0f9439a8684916313a456d89ad0ccd216e00d84108fcb2e2c25c40ed883e2cc204fc0ed117e303c04f885b0b56300c45d84cf116e2fb43f248ad833a0faa3f3c2db05a627441f386050cd51f9626a88b48d1703ec17380d313122be2321caf518090eb60d0853b163a049a04fcc150c86224407688bf067e30dc45e8c35182218fc07d85a5117601642e58c410ee21e4c04f81ff0b06189425d817f030e2a0204fc0ed117e19c460a8059182230d43218891067e1f94458809f0d8e1b344b68a45187d027e61b88bd0b4a22ec07688bf0b9631043c98b5b0f621dc433888c10fce302c60a8c1100b2190c44880fb0c7e30d419f87e5115a22c409281271756189425d8535013e1c6452283ad059a0b0434543ad982a01643218891067e300204fc0fb0c7e0cfc3e5832107361afc110866d075a17cc04f8616988303b445f8671182a304402c8643112230d419f87e511621c7437e8c3b187f1f2c35f8c00987b1ddc2a04c3b81f61a8c38e812702fa1f2a61cc98914b11a2e34580c90361259e110821d12cd30de3218891182a0cfc1128c33182322dc0768c11117d30d632182e7112130ce31e80fb083e30c425e86290c4a0c845dacbb50b3130c631e87710eda1c7437583210c4e1662617c629097930b631e80fb083e2a8a615c0bf12c930a63b38aa296631604598842a980703b445f85ab1805309e4aa84a4984b172c2c44c15982a2072611c40908062982610c407150d305626c8c14983f14ec29b8992983b1bac3b04c1b92de306629a8ba6982f0d0c06581a5149a294a609c6af0d3a1a2441180c1061530362e581ff14ea1bd44a3878b17f72b7c1844ba98b962ee23f3c0ed0cfe22fa321c643116a135460a4735831e19aa322c1c1036a2acc5fd464381da22fc60880ed117e22cc3f38c150c860d8c1bb8acd06fa22ac0e28c128c87305426c881d181a22ec2d5885b00b2034c45b848701da22fc2d288bd0c8a190c23b873516c1191606984870c8a13f44f48ab90c221cd63b086e91809190e07688bf181a22ec2d5885b116e305426c881d01a6016445888ad0cfe22ac2d288bd0c86107c31d85530dba1ddc39a8ab913e61d6c33885410ece03e4551473581da22fc60688bb0b56216c45b8c1509b220740698059116222b43f2867f1156169445e8643083e18ec1a285530a1e20f40e2867111822ea415e8ae28c87107c31d84870b86190c2fa856d13d2165428787970f3a20f44aa87470e92071439a4c1581da303c45f4c138d2e21da606c0ed117e3034608c4cf181f19f445c4c0d81da22fc2e588b70cfa22e426c881d17d22fb442d4b738be62dca5f6c5a917d9302e076867d117d30260ff824897332e642184c07935e2f3a080c0af0201301620f842e949718dc2fd8a4a9807172c45d4c0194ea093445d82250b4a22f25ffcbd5097d2ff65ca83bd036a2fee3c783e4932b26543e046a983ee093a350c6a10d5201ba52ac2e514a92fe624384b897ef10ac2ca896f0e852d462e08b5097c312e45e9c6250b292f3631285869797032c5104bb983fe27e258bc4f90a062c5a597ca6f02452b0e17380d30aae2be208bc5350ccd03b608b88b901da1a0c4554ab585ce25da49fc5190cb90c560c2899281db03b449f83150cb6045c45c86771182197428c8bcb0b6a199c33483c10aa1265e4cb8594862b0c54076811709b5250e27b865c927f0c5440e811711720e4c41e81a701960e4443b8943127e22f24a1c5a50b5222ec42d82c700b228f249fc117127e22e433b88c0927f03b445b863b062a20741c9883d01960e4443b8363127e216c2d588bb040a173c2b3841f0b061e243c9896f0e26165418885f3067226e4448493f862a207408b88b9072620f40d380cb072221dc1b1834503ee0b1c5f0831111221c4438783bd0d9e29140918ab504910c5607688b7022e22e426b88b5090e24fc42d89431176169445e863b083e2cbc1b18393072220f443b81f701ae141c25389f30eb61d9429a8ac30ece1c4c335895715460c44187831511212cbe08b88b9128622ec2d2865b179a177432e867709d22304333866b135b0efc24c4943927e216c26b88b512861d844af81ff146a16fc2e78877131b0e4432d494389ae22d42bd80ed116e045c45c894309ee141c5e9493f81da22dc26b88b5090e045c45c85ab0b5222ec45e8567080e11e431d841f08562a243a18535158625bc5d340ed81da134c40e40ed927e132c45a898d01da0ce4448498d868a216a49fc117117222cc3f388ad11622ee442d85ab0b5222ec45e84cb116a03b4448898d127e20f45fa86771182274c4e889ac927f18f42038567019a069c2838a250eb61d943b0896f0d46257c49f81290246160402a804f14b618241138596931b0e4c1c8883d10ee0b9c0698507040a0c344c18a2481db16ac45d84070b5222f42b381171172034c0768393072220f443b8507040a2cbc51240ed81a616ac45d84070b5222f42b38117117222cc3f38b93107a141c512876112be26342c040e781ce00140764b9397ea2e4c55989ad836a) (ReplayFast.packedGroup 6 0x17c2d4830504a612bc2e58c9b09aa133c6408c6b0d6a0ce445246b5947218ec305841f0f12046461441f385de159c31e822704c207cc2cc86b50f2d1b9e3a486e68b6717d413185b289630fb41f283bf131112be2d584ae839f121c28780cd13d1017e18285ab00be073c12984af8672228a0e7c5ab00be322c182405f860a265c637805f18c1048620384791732289202fc5a9060a017c6468c6d0ace133c2658c9118fa11e420381cf0862047c09084af0b7e28e43c987910e261d8c51684a9144a18a427b865d0d060d8c41f830f040a0e5443c44af880e11e432c865b09ee28943b0875f12be1e042c0855b0b9e14d4341866b0cce21e41e68499072a0a2621c8c88839f101c3a289550f1616042df865909ee034c512405f8b520c1425a8c8d0ace18ec20f805f0a6a32a41448c9109b602f423c84b10cba19641b185bf039e12fc25c803b195a0fd43a18745166225bc3c58405081616542cc89f908d217d40e98bb2839f324423c841f0c76159c25a83130ee21db438986e90dd6301421585950b320fc420285f308d217d42fe821b0cd232741e38551013e1374174830f0dba1bb44f3405f860a16a4646841f0c76159c6338c650cd6199c1e68aa70be612642ca84390b7216d43cb879d0cb2196c4aa87470e9212bc31982f905f6110402f8cad154631f426a852d0902255c0e782d700e602b2656c11d02323014305847918fa135464844af89ee121425784bd18fa04642534289860a12d42d48c8d083e18ec2b385ab0a6a32a464884790512086c2cc879d0e8e1d24602811d097d0a2664e8288995314d420f863b09aa157463e8659090e16fc25c8ca5976a28e2144c4db0512154264ec3cf19390a2621b84430a32124c32e8659083617bc14482110052096a64fc4190c6531be4cb8c6f06092ed63a48790932f0c141298997076e027c64f8c76864718f45da8322993f16a46328ca9194a327a654c36307260e4419c8ca8995712fc08bc5f3022d32a6452883b10ea0ba40658ca78b9e081452489f898bf0334305499784a60c144cb82d307ca0fac65383930cd6157c62f4ca798ee0c12631c5f91239265e2d48ca518ca19ac33485350be6126421c84430b6a265c49c88a70ace2ffc49384cb0a9e247404a85f905b6214c4c483ea97ff18f420f80fb17fe16524cbcc650b52327c32c8393072215742998c7f09961544635808718c60af419c88a510ea11e42b3863b083e173c4cb8616994b0ce43f14253877a094c650c043154b01141984253877a3294335846f154a094c4c48ca107d532961de808f1366325c17d866b098a043a552c4cf154a023c4d98c9719470bec0874aa5877a19ac237855f0a922a945714253877a317c335846f04a5317e044808f05a6317a129c3bd0cd6094c650c2db04ae025464ec1990661094e1de83eb0e6a025405083bd07d61cd41f2866b0b5226e424c8439088616d42dd855109961314299832d0662196417b825305220e6264dc67d18fd2e9632a87c90ebe1e345d24ba786fa08141874307880e1d7c3c683071815299e33f8832860f0c1c51a43058b5620bc41387d30b5220c464d8363060a299c41686830cfa207c64f883294cf159c26a84cf105220ac5338ba70b9620ca64dcc9b193a20ca5d3c41f0c76121c203856714ce12a42df875b0cb225bc2ae8ba6993f16a43f3865b0cba0fb41f2845b0ac2328a64ec5a9106216ac41788270fa632744168683103e327c65087e70cb619741f683e508b6328e0c683b713a20ef45fa8ca311620c02651c45b088616d4299866709961542650c82d08f2159c1c98391070e205440c809f040a0ba44fc87890f2625bc389830f017a310c265882b0c76107c5988595080217cc249819b8cd2199c0cd8550993f16fc2e7865b0722206264ec56709aa133c414882b080e18ec20f860d0c1218445fb460d880e159c3068a38993716ac41785a91062159c2e5867d105a135426788291056101c51c863b083e18363c48b3112de18342ca4c7398e6206a633c00b000600346334c99808601141974c9784660f341954c958c76187c310859917aa12f250ac2f91429324e5c584bc99230d0c4674c8f8cfa229a0c8c36d06d2223205bc0b7032132361a188d299170d0c4684c89888614ca643c8cd05922212642c8cb0592220a641c2f905f61e82640c339113931fe19c88a098fb0d0c4654c7b87620f9263cc2ef013d31de19c88a6956f14d455b4c758b9627e2639c335103d31c61b1839315560c3a573c63515cd31be1a188d498db0d0c4664c6b8672227a634c34311ad31861a18c6098cf0d0c3d04c6588e211bc3334c63812a274439a83ea98c3316c4494c5f839a0faa62ec5050949316e19c881e832306440874c59819e013c0944c578a8a19aa62acc5510ba0d0c40b4c5586820d1440f4c5398a2217419a885898a30d0419b8892989f143c55c4c4d922e312e4358be9125531264988671125d2a4654888d4988f1a0c622c67711ad310e06b80cb105131064aa878b145d30fe49b8a33123d30de4a387c50612188c32a4aef908e2bba15bc2b3056e079a4aec36f069d0fee21f879b07f6010c4ae410d888a004400983fd07f61e6c2a384c709a20432180c013060130d643a81f710b130561128c3286030044004844506020ffa608c3bd07c9303e0ff82ed0182)) (q (ReplayFast.packedGroup 6 0x20ca0dfc00d000e278414a8ceb04d60e2415b81e7051a07a454d887105fa2354165834108c2003400389e1052a33ac1358389056e079c14681df03b62a6c438820f126a019448e82fd037e1fec0e88574837f0e2417e826b06be0b840b3816306b2003400389e1052a33ac15b81e7051a07a454d820f00ca24742df8389050e034c4198a95037e0f2c623892e85c30e24135800d000e278414a8ceb056e079c54d8871051a23541a081df03b607a403285bf041e0b8422e80130a6216d430387fb0b1a199c2d185470845181e62d88d48aeb168c2118be9141e20ca170c389056e003400389e1052a33ac032800f02f203a426c8bbc850f21c449a88a717ca29620f3c007071200344f0826b056e083c14a8ceb0b7e0bf43f8828703ce21c4471814506bd079e46a82bd126a0e240f342378c4e186418e41e784d60bf40ff834105c208dc124821b03ce15d4230423783fe1bcc37a896d0f162ee42c189390aca18640f3821b046e1ef445342e187361b5214ac389001a09ac15b82fd052a0a4c0f4820b057a1fc44cd887111aa0d0417084619272316c3fd8359114e0e6c360441d93062962170c389056e09ac14a820b001a0a4c3f8841d01560b8415686d4883b266c1c482b704d6003400389e1041e019420e82930fe22354303846100261cdc62d460787121b544cd8389056e09ac14a820b10e2003400389e1041e24d4032891d17d220cc14987f111aa077c0ed82fd055a0b84043860719d21cdc009852515a9181e3fd8a0f0846168c30384d91541266e1c4865a8d83281c4cd8ac48203036406386c102010ade1c482b70da9238e0068a9b05ae277a38ec33710351ad633989268bcf2344449871d1751163646a82cb0b1916f633e887087a719c4439406589aa0192107c20f07a60a52032c4d700c9163643888a7126a29cc49c40658712019436a4491859621aa032c00d00ca09ac3f88ced15221a0c35a43d38bbe179a0e1c2e70f95019615b8ced05fa09ac006800713c20e24471806505260a342c681db03be16b4248801307a6116404480ad1312255c0e143d3879618cc0e883d2892316d431983d38b46124421142b784d6003400389e107120bf403c807500260ed41e585770f9e064c1e283d3056e0aec14585bc91c709ac006800713c20e2417e820b1536238c03c80130aee1f3c15b8193012933be02c8c0c99db003400389e1071214b432f8ceb8bd2178400945e78bce004a674c2ad19d11c76173871d141933a63f883d299cf258418846b58d6a24ba672c4d30845338e32d845b0cb9338602b8a6891d70eac4754cdf8cba19642f28396954310e45504cdd8a3214a458f482381aa208a66dc70b062127861c4814b1086278255fc38f02ea01d455f4cd981a6129a66bc3b706b133561d9835c99a7149c32e4cd1884a131a667c203104509be13787ce999b0ba45d34ccb8356014c0934a5192aa29424b9c647153225cc32a4cc997d22162663c269051933162db835887f30fe401a46c38d661b0c0814cc383fa07b44b241c38382070c5dec8d515ab1a0c4974415882a11fe5f48934882b1a0c497838915aa0bdc23f8389121e0d6c5de814b082a002223fc38915aa0bdc407890f078a0d6c5de80750296002429285e708fe118262dc679127930a61cd866a8e3b1c743c94b8b829605da561c50701ae121c53f4ab5829613d2209c5190cb100b6209802c88f7015423d49538672254a371c339158517c619b8ab48bdb0d0c37142e38bda10e42f842dd85ba022417146ad86f61ab25bfc33f16fd1ed617387b48bd718fc5c5402d805a17aa60fc3f1185122c622188b0980f0d0c6034645871e19124cac33913292ede2338c1e92cf00f44b34bb180762ec25aec63d176d14fe233853e8e5b19345ae43ef8e5a0fba5e9c63b17a5305e1ba8c1697fb0e3c5fe4bbd87122ef25d9c3f517651f5e1c287d6981f0d14607468b86721a2a52cc33714b1076617981d8982b0cfc60a4ae185ae2b82257c113095d2f261bb8bc893030e3c4c046b7807e1ada579c33518b522064408af295e322cc5784425808e1092660c38902f205cc03b81490edd32a64898009195132fe0f0823a997b0b2c1244cbb8df20c2265cca0515fa10ba3dcc7090e2225bc3a387b91861309e2b38487083e101c2cc8c1d983a12a253eca7d061d2bd6613874488f711ec0d5842f15ea049a65bc26d06bd32d62f0865a996703ec5eb4c3188f210aa5c5c32118621c6425e86eb17152e1e185830901aa2e1a658c40b04121612657c5e50cb132b60288a049953244c00980110edd327626a849112410a0e03980050066009c141827d050a0d6c056846102ce054264dc41f17a71d9c4b78bd30979324620384a899170ec417b832a95c3084457041dd80f20772644c5dd0cb531f61d88c7c8847011c2114b999732129263ec38705ee086405b832c98ef0e4c297866098e708142e789f897270e4c5c94a8387222a0a637c3e507ce0b4c4c44c6d86720d1442c4c6790da0cdc4514c65819a28b2630c9b51469125e24b810b098d1e562b3879498531014205894e895f3184639430598ee20ca129c9551459017e18285ab04a6322c129805f095e279e2678956895f017c12984af09aa255a4cbc3c70cd1255e33e86b58cfe233a257c30504a6017c63e8c6d0b9616a435a8c8c84a7) (ReplayFast.packedGroup 6 0x2a9a4e8c09113a1273604889cc93ff02444ff4979812225e24e1c0911385274e04889d2878b02441e243b581220ed204ac0910129341630c861d0cb6268c2df893703fe258e4b183089a0721d431f8884887b10f42104d0192720ddc4694cff918a0ddc67a4cfd912618f44694cfb907618f44284cf98d06213267bcb7706ea33d6449863f119933ce341801499e30dcc1ba888f10aa1974671865b0a3a17846544ced911e33a61be893c82a705bc0bc84ed02a5335e16086b6997707fc2e58582957f2164451889d12b3034c4ac445d80f20a3422e87a3805e05e22a6c3630daa32ec33587a309e2152c56d854d06ba0d6c13482ff118a0dfc5bb8abf00061f8c31f879a957f02444c48abe96ef20ec31f884a918b229c31f89268f47024433483630daa23145bb837f19ae1e8c00187e3088a18f42ff878499af20ec577863d0bfe21423d1c091118a19ac36a87a3001201dc1368acf0fe20a4a3d1c0910f4618f431f87850f362fb42a789890f1e2b025bbc8a716ee18f42ff8938997702441b186d51226186c439893d102622a41bf863d0c7e215449d89290f0e1dbc03b8cbb1952052c1ae8269131205d40b7851b0a2e02f448f89310e5e1d943898a590b4a24da65dc09112261b543c3876f00ee204c13687f1051a085449b895901a6132c48f4c5b938e23541be88789793027c5e4836511a910561bb8871082a247253dca7b1279314632e8ce30cb6334c28a8aef0bc220e25f2c36311ae338c32e865b17ca2bfc2f085b710f21fec623c369013d2f9656d851d078e2bc641f8a9b86d6027a532c5bf14c9244e31a89130c6e2a6a489c9130c6e2bc426785a910d12bc62d48af091f7187406988fb0c3633625dec61b0c32219c438886d0fda2ee6049840714c92bc6489867710d52b162d485a510d911ae2358a20922718dc489867709962ad626a8920955b0d8c32e4aa1858e15d2489c6370c6a244c54dc677173d244e31b8913122a19dc4efc4cf122d25c60ff83450c3a1c4c37e830d061229d40658363057a21241f683e5038206d41dc899e9227169433b891292b3186430e81ff0b96258c186491397d218dc47f84cf1255243e338893492172fa44684907892a2ad2481c98315f123fe48a8be9124523ee4c1830c91932fa4499489b8c32173c59248478df22f3a413c4f70c36187426a84cf0a4e245442580d306ea29fa385cbbf125d181e48d885101a60dd454f45758c3a32ec127446f924a132c48d446d92461794442446b8e160c3221ac52d0a3214a45774093880e2862048c575012219e446440918122024c47f40918aea11b421a890f012216a4485857508d611bc413889b120e19dc4818607108e317c26a88fa91d71e2c639489b8b560242049c0930ae921961c3865a8d7b0e1c64583b104ae0f92337c41f186117de2fb86bc887b1a543a04435812210d433e8903099e23fc33784d50b5623ec48385cb149625c451c4435887a19fc464836d086919be3378090887b024421e866f8b52242a21ec67f119219c4489843d13be0e6c44d863d0cfa240c26784d909aa23fc41388fb08e303ec4a9443d88de11c43364435886a244a048c09110c910ee20f84b8886b10f421d843515e211bc23883b70cdd208e0de83e28bcf208c188415b82b608ba048c57501220d142f340918aea02442f3c82708db13642f340918aea024444d86771206133c26a88ff11f630545f4890b0b4a241a048c575012223fc049c4cf0bcd0246089846d073615d411f8093012212d44ac82f905f6043c4758330941f06741f34959847e044c25a809301220cb4195810f001e23ae11d85a5120e2fa447d84d50bcd22ce63e809e88db15d454d88c90ce219dc487890309b211b417482e7013e226c2678c7c88db10d421d843d153623242ba8671121e11bc23586771206181c57784d9104e032c236889b099e135463e88ff11f622cc243836b00b229fc53884f711d511b621a843b087a2a6c46485750ce2243c237846b0cee240c3038aef09b2209c065863908da1c5c4a38a59120e16944858a0f099e089447d895911fd11b623687cb11fd2a6e33c857494f3069c53c4a0f8996283c47f4a91820a0cba545c1f7062123ae0ce85628c5b0bbc475446d88da11bc2388a0d063a0c7c485821b01de18b2539ccc3049d277e237847113bd283e26b8c15104d279e0ff8337049526f62b3841f137a28e24f0c3371589277e1de866c9337074c60f48e3858607dc13b47cf866e2ab2178c2f101e60c8239bc96113f51b060ff89ed1771181e0e285270ac5179e33b89028b1b0e344c8457588e211bc333891287a71a0c49642e198e608144f642b78d062282143c6830cba149c498426b870a2fd41da8c6e841f0b9c19a8308837f060c09140659232034c417400787120adc13587cf028a238c0df82fd05c2001c42e8cd707a5001e1708389001a001c4f086d5073606fc13582b7041e0a1c03288d303b61fec62885e688c319c449d43cb83fe24ca170c67f037d0a5637e824c80cb0194143c26b001a1fc4143838907d90a1e1c4826b05fa335c0df81c503bd079e385812283bf193c33e8c4880cb01940df800d000e278417e89e7001e106454541db8cfe19c446b41bf80ca0e24006800713c209ac15b820f052a33ac48e893503ce2a6c43881bf03a206f41f641d197d2)))) (q (q (q (ReplayFast.packedGroup 6 0x26e456d85b5169d242e489861b10e616ac4854641922611b40ef873f08fe0d8c32d85bf0cba338c2a9861b0c321904397890b116214cc4b88d3f177234ca4b8c9b9172616d4222490b927624dc48f88fb947226d4049472f8b5a190632e84f719c6196c2d589a30bba1cbc45887bb169e1904440473f97ca33f2397c91310e6247c447864183ee23ea23fc36308da044c26589911a6234ac1b5809f18fa345a0efc46d0c3618742d485a50e5e077c3208bbd068a01644b880d314fe141423f4641922616a42d281df195e154c08984db0c8231b462a83bd137219ac2d084c50661190632785530226077c26d84b50b521694397859108da186c6b087110e8e1d8c3208ac50126219a320c91315da108439f864106260c6c48541df8e5e16942d4846d0996283c0ef83450b79077e23685a90b4a1cbc2658a0f0226077c67f8d2f0b79283e4898113141e0d146368c5516ee21ca507c113141e33fc697886910ba18fc5bb885899ff23446948b77877a26e433585a115430cc419581991945283e48988d710e624dc682805903fe2a84447472f8b4a16a4236891316ee32bc67f8bbd068a0d8c30d805912e2034c5f4847f0e5e23441b68765013e1a8c1db8a0f143925c648c891d0b9625c267fcb7706c6196c2df8d03068a33fa681c5a90c3618645628bb910cd33fe1b189130cba13dc32d85bf19c616a42d28b77195e11b430d805912e2034c5f48cd911f623443b28d0d0d46178450e8a21033a213c1f38b950a3a0edc18049718c32187446588f911ba24640ff85830f261c4c35186fd12e20c34607824f0496227406782cd0ea6259a657c8731aae24da5bbc5a50b5211b448981130936132c2ba8b77068a31b443989f510e12dde23685a90b4a154c265857509360d8c08981df18220db41bf837d013e27d467f8d0316ee0edc1f3854d0cd606d421b855093eb0db404f836313ea0bdc4dc8c99116d304640788d5118a181e45b89b883bf154c0ef457586c6244c089865b19c619744c885bf0a3215d43038a9b068a1eda54dc837169e0dec2f088568f6f186430e805903fe160c3c987130dfa0c3412780cb057a20fc6088b768c0f2344694884f18fa2a6a2bac85519520dec2f0888e8923186c30e8917120615d2236c68308da124433f8d110e151246341860708da16a42d2849109aa19fc1a18d3510e111b630386830686186c3db8b9b08da16ac6b087110ec615d42678d430126347a236c6830f6e2e6c30383430c3611b46b087110ec615d42678d431a72348a2bac917012624aa236c6830f6e2e6c3278607068632bc267846d1a4601642ba4caf8686186c30e891710d6034c53f805909ee15d46574b9b899613546904827926224ec2678d508f6f193c30386830686186c2d485a5092213546b087110ec61edc0498d3510d91ede1a18d3510cd12461a1886b0922349449546078d060f5448983770c0e24f438584b51a36354c67f46078d060d8c1bb837306ea0d9404f87b70686186c32d8ce30cba16fc27b8d6519b223ec3b0895f173634242d48d67104e149c31d86069acf24ac51c892c973716944d18b9b1a31342668687c3000e1784669851d001234226b2c9170a4e21226b1c9310a4e21523dbc4d50f6e26444974d618c3a2be418583091232032c1028d5f909235764418d5b872a196c671865d0bc214743dd4d59923a11fc4384d5797d2247a6aac51d0bc22d3a6a9c365013e0bdc1e3832b0b4219a25edcd51127527d6327836306ee0df45e488cb10f20bdc1e387fb078627d41ad832b197e02dc2ce8bda9aa318ec4944d4f812634ca6a6c683122d352e46289d716ed352633e891c9217242c4654d478e2235163b180928aeb07dc16185749a87246c31d8914968b2d143554d2d9a5e246218dc61b0c3a016469680d315f22fa4388870f14fe24d445186cf148a13dc092865d06360e44686824a9a5b186444e891d123217c40ff870f0aea257c16385831a5a220a6a0c9390c7a229a69fc89d0c7a246a69ec67f10e134ee341886a9a732fa468f4caf995e221a69bc91d110621244dfc395134511b62bd861b0c3a346469b863b122a249c069846d137d34de30d861d123624e406985e5137f26fc53f4d3580b234d416585749a6b044c30d861d03fe343449a8065123229c453f81a509ee213c1ca865c9a6724cc31e88a29a3b14a457f4d179a2e3472698c8cd0c76234a697c0591653186430e81ff061215d43878613165134b62df898c929b16fc4a64d2b909618ec4284d29914618fc4914d278022111400483fe9a4b07fc02c85749a4721bc31d88689a4324b431d89209a3f248c31d89329a2f18f468b4d1d914a18fc4924d1b9a22249a68cc8850c76222a00ec01d02c1345e31d889e9a2b132c26a8d13924218fc4504d118c7624e2687c395132134365578ac910ad342e17f80149a13004400a41df9226077c49e4d0587223412135c26b1279341e5f4893684d71a044984091812209aa003c091000d2aa60488aa899d7024467544b1812212c2601c091180531be0488c6e972702445c9410d81220432180c0910601191604886448fcf02443f34bfd81222ff24c4c09113111a5e0488696969b02445a6400981220022008c09100211e3e048878e8fe302443f847d781221f5a009c0910025236e04888da956702445594aa78122) (ReplayFast.packedGroup 6 0x326455389cc8c7318e42678639016219ec26c8b288cf718e4058867b09b2207a33dc63909b219ec26c80b118aa16944178ad10162186430e8abf06121c3c4af8a950b062534414463981622bc45dc8b0f0c722ee669886831a412e6e1cd85f30a6a19b2594c82b0c7620c2587c4d3103d18e6269863895e309ac2d28af110ba233c4688479141e07fc46188c70162207c331861b0c3a2f9426b88cb080e2a544f787930f221c4c38387470ec60c3c2188a33094a03641238057107e13dc27c85030cb219742df8395071a21e4343809e95e31694135863909ae354c341886b1256245c1a081ff080e27be30c861d13dd18e60588638950b1a04419467b8162299a31cc683105909ae13586390162134c33d49418c36250231cca850c7218dc44f467b906a18e440d426b84d602c433d881f11ae18dc562c4d3119919ee33d84d9016216a454d467b958a134c33d44258b52109233dc0b1105a19ec41a4ac58b5218d254ac619161d09ae13580b1099e13641e2c8350c6e20aa135c3c5158a134c1358a948ceb134c31a426b89a609ac31b8675124d0f1656284d3078a2a5646b863711990f161e28ac509a618d42d284d70c3218745788873126e247c1a08a9495e318dc33d8920878b2b1426986350b4a135c1b183c50c6e33c446b4ac5816220d440f867b10592afe1b1837506e60d9440a8819103a001c17b865d19c6196c28e85e11a4d2a7e30c861d123a24d454ac1ff080e27ba1e2c3630c36186430e891510d22334491834106ea0dcc1b281ff1096221404f82f719320f1420385850f261e443898763061a129405e84f7152918d65ed86350c6e249254dc8350c6a20c22b9c5ff0ae6168a53ccaf106ea0d9441e49f591960ddc48e49db8a3a14bc58f497192c2161a4acc5290e5d244e0a5872e92171134215489b878e0bdc1994827846602523fdc5290f7f1464654454d8a4615323dbc0090022004c3cd4777858e1ab2397c0110012004c00a45598022004c00487848a9b178c32c45438c3232ea248c2f713b511fe17b863288db0e545ac431b97d222220efc67f125d060648a863f113902c6489811308da02c40c088271736077c26788cf125a18f445088b706c62a942d5805f0921077e0c089130226077c1a2847e83bf244c0588181104e34842368d311a2e15341b18b9b1a86034c1de861b0c3a2be438886cf0ec6024c68f85ab1a46016409280ef14f1060605885a90b4a06040ef84cf099631320c0c913016216a42d2818102260d146368c55158a21ac2a684d5177a340c1c885cf10ad077e48980b10b5216940c0846d0226077c18d84db177a23fc31f85430ab215341b18d2d17d233fa2bac93517d224722accabf118915361de8b950abe19aa2a1c8d511962564468431b922602c42d485a50302044c24d8d1509aa21ac495892f00b227d459441df922602c42d485a5030211b4089861b0c9e33fc0ef85431ac21c443878763148a257c04988671196226c02c831b14ea220c1de82bd07220f922a1cd1509aa2ddc46741df822611b42d28913016216a40c08cff06c6196c671865d0b7e077c26d8cd30a2a1edc54d41df8b4a16a42368574830324c426a8cae816311b4489811303be06041a2847f0162017c42e8aa518d902c6089891303be06041a2847f099602c449e88730f7e242a23fcbdb00be348a0c0c0b108fe077c236861b0c3a150c265854d0ab2060455285ab1a92034c54f8af90a0a1c446a28934830335040c08d3e8ab323540c088ca8a9b244c49e8181123d150e0ef80b109cb19f468d418181a6141454f40b188fe077c2a981130c3615642a685ab00be1cbc05884cb1ac21c443b18181072612dc6a78d3e896f0ef44dc866b098a152c4d98499087216d429986588303186c32e88b709ee336469f40b18aa6044c30c861d09b6347c23c80b1072234642e7820512c502c648986190c3a196c32e89910b7e13dc69580cb034e1fec1858039009e1c4438786cf0d3e1e0c4af812302ba156c2c085830162060425b84e507e207d434487770a851cbe2ac81130a9a017c2d5847f03be11b430d8d3111a2132c4658d471ac115362ac81df0a9a1cbc1a28c6d154a348a397c54d0ab211fc0ef8553022625c439784db07262a9469f8cfb01a6141c54f4aa5877a19ac2628a79865a0cc417c8a17978a08ea4b8c54d08fe077c2658d2300b21fec4ec8d2a8ff7187453c4645872634aa2a6c47f03be11b4089861d18aa217469884cb1196034c2a64559922611fc0ef846d11ae24ec31d89290996156411f85ab121624dc2df85cf142e196a2acc913123e034c30e8873068a153602c8a9f0ab229da23fc1df0aa611b4489836308fe19144b88aa50ff6153445b8c6c954b154c4b88363141e22dc6a0836d06fe0df404f8cfb076e1e1c04883e50006003416a8754941f19f446a454d922611b432283630ff622dc1b1846d122619143fd8d4106da027c1db83e707ca02a433482af05be126421c854c916f0ef44dc866b116e131455247fb86c633f45e482f7078e1fec1958669056a32fa4b8c3631a62346c1b6837f013e34ac1db866b0cd20f941f382af036a1cfe24c84430aa119161b1881311ae24f449d8ced06fe18f442a88a90c83191434b447f86c6077c23689130226196c671865d0b7e11fc39f8641068a242c02f8c6d077a)) (q (ReplayFast.packedGroup 6 0xcee19d8c10937f000c4df4a95801a2a524f7c45b13dd11c631f8470984f18ec613497386da25ca4a9c0b112a52f6e1ca8bda996f18ec65b47958c761e525f2c38917c91f0605887c08f7b02c43de49598a3e2562684c06304b5341627b84aa9a0704dc1ad4cff834a03340914cfd87aa2f22350c6210d4133ee4ad8cf79306289a67acceb10951d760d280cd0eba289a547c487144e1d6c52ac41f0ece2a3c52a4cf185ce2be2377c6ef045522062f1888098a30d8c1ba837318a133ae29389dc99cb305449c405d80ba02b211bc2370b3131062038bcf18821bd2667c3f107ee1602103c149040e05ca596c0590499081e28b852517c9008e0358207009e008c5964cbf8c1624d252ac96f0ace2c2c52a87b29977257c57b4cb7890e10ea5eac41f15462f542cd4ca1880e24aa361c03b0d8531362978c4c96cf2a8c58d81248d432d9c52f4017802e1a8264cc3f707e2161c47449078a3a241a638c5e915fd31764ee883e98a71b245104c4d8bc6197a0a0c48909160502289cb6109c2144a60ecaf9199e280a5edc52f14a317a432f4a19928e2942228c2ed17b50fd61fa83f111ba2864410444d889a11442c44c11844a32f2604c05712cd074e0e9822c97b7031c5ed4b8f818e2e3a5f5c37312fd1f9620f87e495eb101c57a842a9603031c5804be585fe052465b801097b7122c53f4bbd844a2b924acc51912b12ee606b895a9757196c32e85bf09ee2fac4d64b778bca231259bc40711112ca66708bb6962f0bec00a49638c46187c4b14af18a32347254fc183097513ce27984188c8b051432245438a860bb45d54a9b886a21220f0c2f703c102be24780af09792a56105825b059e0b5c04a4a85890e101c60e8a4a949f16ac525892a9463035c59b4a1781c2037400a49bf80c203844a68135036602524a6c063037604d24a0c1b31771209e65088270661238e2b3840717d6161245bc4d710911cfe4a38955149d19d626b89148ce70bdc1ac832b05630ac465f4645836605ba30dc52f195107860f0861a8c3b0dcc47141e1866607841ac419386ea20e20a9c153032605ba30dc33306b20ac411d46198a0e035c55c45439986150a2f3c03b007e2a8c3fe45438bce0c22250c4070f1625540ff84a086ef0ddc43844a18b0a128451885690ad62c5a250c4070f1625542508a2489cb1394511893089cb19dc33c88ce896f0374070879a887f0dd418843f9840a221a1e2c529047109ae1c889a2848f0ef46508606847300240098bbc82b700f40ad4181821208e44d8417190aa26fc44741318baa01b413d412b838e06dc097809504720cc2084c1c7036e0252058c26b02e2136413581710256134c69084e5025605c42698d21016204c426b8d431a2e186408482f90302091c68f840712821d844af85810b0a16fc102865b07223462123c3bd0cd619a426985ab048e04bc50b8330848f0ef45ca83eb07220abc24c82df0886021c2a8418189ee141c322865c82130ef419689b9065619ac084810705721cfa0b8c0b102562ca426780b102562ca45ed84cb026220b445b8aa50cfa20cc1c984b6826319d454d412b8ce6134c1e2867309ae169430d81310b521364123812b1a52060454284070a861e443b184a50a0a344a095c4d9077a2fb44dc866b0b42322c1988043025604bc083860707d602542a8878f014613a427881710731091e33984d90b5204c41e284d70b4a0f5430d861d123a23c44868935182224bc438836308f2101c0ff8a95153e1e4c3c887130e0e1d1c3b1830f0862129451980d900ae091c27c850310a60e141c7809f111a173c34341318ce60f1426b85a50c36193c2d484d9026234a45428181080e07fc54a87910ec612a425280d709ee352a098cbed077a26e433585a106620cac0218105025604c4097810705f22d341f580950aa2085c051843707f210fa339c5a5016220bc33984cb105216a45688a95080e1e4c3c887130ec6253441984cb1052186c2678c5d10592536058861b0c3a31c44a6467381620f145bb8af08c6f19f441943c581620f142698835099e19dc41643c58162169430c83c509ae30245f284d90c6e16a43398937123e21cc203850503fe16144da8940981302c41e284d70b4a16a426c86370cee186449b891f10e6101c0ff85850f221d8c61f894110aa13dc4eb4637926218dc4904be5927a18dc49346398a96199a135c639016209ac68b84d317b7206c31e883084d716a41354bbd80221e925dcc1bb01292bc640d863f10552afe2ee8880947719fc49a49cd801200440098772918b0e2c32d410d80120432135c26b0c72273426988c493df20dc6aa885693b7221c2f0872e918b27346298cf51a2e2a1451d8ce509ae15cc0c085a51a5207fc203867f13de23141b18cf719c619744ed851d0c7e1eda51dccf5139a314c10d8a851a2e135c0c085a51a520b2c0ff8c0914762a52542c8590c7e21a24e6cc530162207c40d863d0c7e20c441584cf099620b44148a850162186c2d28ad1105e2a54203879113de1d8c1b1894d9286129231cc26b0c72273426989cd099616ac058861d103e017c4178829099e101c416868110662afc4a689ef061608146218819102a0e5432e8ce30cb614742f08ceb002200243d249cd816216a459484d90b522ee24a6c61b0c321c44387876312be12944e085808cf7) (ReplayFast.packedGroup 6 0x33c40c3c2e70e1229c44b68055009e34a208ac19d090e18ec20f8cb7097a10bc29a811508e62ae427b856282870f1c195410d87ae19e408683d518d209e40aa84a90cf219fc086893d07aa0e7c1ed814306920e5c2f28d21126d050e1ed8679021a12a413c81a51a7e22a406684870162061c1cf85bf0cfe24f4460838b05ee223c1ec81430d8621ca0a1c4a9034a34fc33c810d11ea244440885e70c020a9427f845102851b0e33c84a9021a0e6c2d5832d126e03bc3ae43db821a19e413c80cd0952121c33f893d0736197427b8cd914fe1d9417282e90dbe230468186c2873f09e406681a50cf212a4243867f021a24f41cd865909ee34fc39f8a7f11521b241728cff01de0cb213cc679021a0f54634810d0cf2215439385bf0952121c33f893d11ea24441cd80b101a6061c394838d072a2304447839f0bda0ba4388870f0d9e1d8c3828b6107b60f6453889cb0246005c13c82611a451ca632e8ce309ee147453f8ca905ca0ba466288c08e4f12a424386790cfe043449e865b0cb20e3427b88c101a61b4e1748a7e8d870694066815c8c3b24a426789308c03034c33c810d11ea244440881f70d5a179c5018c17054a1c4402986cf0c3912a633c810d1252133c50f410d8d060f6c08641ad8cd619a417b84910b7602dc0cc838b10c2043c0078270821b04341cd866b0a6a121c1a180d301622f7407781ad0922027c1b284a8835b04341a180d3090e02c41cd8b3b0cd614d45ee80fb1142315c62881ad163e153448388a310ea081467b8a02875f1d8c51341ad8a6a19a456585b51a8622920a1c0d3075e1cac394872700d2307436987110d3e050a086c3db035a027c1d0839f021a0e6c59d8683013e17b4387895f0e221b3c1b283130cd219ac1a183d50d86248462b85490ffe23f406981230c021edc3a78885120f148c2f486588e9f09d46a087b70b6a2f7c32d46c38cd22794335854b120e200c480854f013e17b438787050e221a7c36783650626034c1a1812302521804397874f1a5e0e542f4884d0cb213dc228816101321b0a3a7c901013e0d941ea82750b2e0b243a783968c0316d43008659012a13dc04b84510d851d3e0aa84470a5e005c3a78658920f338c32d85b50e5d06b6341839b1676126c08681ad05ee16ec1c58d2f07362cec17b85bb06c60d0c2cb8a030e221b3c1c6884d19fe03bc2484597840a07dc49583a38b5621aa0d6c2f70cd227940df866913ca19ac2a48c570226351c004854d11fd04361eb839b021a027c1ce889f13ca1a0c6a5410d96760e6c0d6810d113e279415b41ad834a06b41d18b211242241c1c68ce30cb62b3c39743a393ca33d2086c34319e22cec1cd810d07450e96341892087470d0c1d183a50d060e6c67887110d9e034c33485f30b2e28742d4886a8b2f034c1738a71125a01542cb410d8e1e257c334866b13ca315c2a48cbf071622146a0810d0b6a157432c4d418a9a248c693c20515ed32fe671865b159e043259dc3d707b6349c1a182e515f2350459d80d30cfe32fc4384d2787ae19fc06983431a820f6c65f88711a4e2cee0698b3a9a4f19fc1cd8d511a820f6c335849b01a6229c2438cbf10e20d0c058853517ba03bc25a8d27126a16940f24cbf8b5216ac65f89389a8319fc1cd8d409aa30d0c1cd867f15d635063418d4095d733c4384876712da0b9c5754d4f893219a26a5c8b9073a22826a1c65909ee350a0f2c66b03ca0cca6a3c5a9011212622ddc6690cba2b6c277cce30cb616d400442b58b760ad424c4009888a00220f2cbc50476003c0f2863309de106264fc1e5001e327a008c489094d002600880089a8b07ec12441eb83d6087c0ec407380e60a426a0c92713ca24ba483c54b120d325e283815c97f3218458dc19509e2154230ec17d0e55179e1a181f70c3a269450144a98bda0ba4384871114e21d9c3b18bf9084e12a22dcc4671a6911fe25a85e716362ce20c3c1871a8106fe2dd85b910c2004c23f40898112325c651882682fb05f40df4347944e0d1c65b4d43883e27ca2cbccf10e221b3c384896f05ce034c0588123063203cc2cb86250ade272c46f4d4182fa060c5ee4d3f81a633c469cc0fb03cd23fe47f88689a6b11945fc88fc933313c44cc4d33911e017c42b4d2f910e27944424bcd979a12aa179c2f304c227c25f1c2e917c609ca696c0070f0910fe06b843e9a57002c00187a49a530c7418f8229044e296a2c3c6270b0d349e0ff8a529a4b0bac3444d2380aa2ec2690c4871a8e17b268fc92b17d2245a68ec5dd0f75346e0ff89fa9a2b212c41d8c1510a1344e0658a4d949a0c42688c921114230544964cc18ada16525eac0fb12da1d9c5ea4c4187aa12ba617c0e302f1302606f80e300292f5661787ca89bf137c24684b889e7086c3ca43ff80a23022141c5f110fa2782100c4d909c907be295851b17c900fe01f803d0b3102ee06684071746310436481ef040225543c584a9181612245bc4013817613ca004c00900260ffa064c38d071620e201cc4370505008e0648022802f00e400b4a31816228c24dec63b137916ce2e285b2977b18f45de4283810e0a0a011c40b00451f9631d87e4875b03e41d64b898c762f5200bc099002d0fde1fb8b88993718ec64d4c11800e33022d9c64b0b6526560588994912f02c444b42078712081a5f5c34117d5))) (q (q (ReplayFast.packedGroup 6 0x16c42f381770b76135415b45ed98e6081467345bb8b7617b40d284e08bdb1a0c55a45e78b76069405d8883113a24541bc84e08b7702ec26585b98d06277a2d8c27901761a0c27a45a781960b9c5378cb28a2703ec59744f59092135442644e181f60b9c0658b2e8953245c2658920892b056432a439d8cd20ddc3354279817609e40ef839d0907219c1f9c4d51a750e761fa809f017616ac1ce85a90176105426a868312560fcc49644159232246c1f9c2050e6e31ca1f8c3f307e230c21ebc52b0a361cba13cc0bb04f20e7644184d5067b1a0c443427981760dcc13c8683113a1354450427983be0cf42c6809f04f20e7434184cb156a070c38b8947041e135449542798d0616ac13c433d83be1a0c05d815507aa359448b865913ba0f5c04f8915073a32140e1833d0e2e06744a3820f123215342f3854518ae158c4a88482841f081410741df83be154c3408ad487b708144fc41df83be135405d83d38cfe24721bbc5350be62ffa143c86704f3135443541939a72256a094c209150102ee33c812901760dd442a83d514f60d8c143417786e6064a0b8c177014205ca094c12901760dd46288cf9017631441b983630cb61974671851d0d06276a0a3c0fb132904a605d8cfd138e0dd433f885302520ddc05d849b0aea1a0c49784cf124e051c1e38414828f229c2d28ce482532b540698bba817719e41ea80bb18d202ec33c8a1f017619e409486790176133c49480d30b5224ec30581418b5624da094c67f127a19e405d8873093632bc603814103ee05c208acb7d049a088c5d840bb868602ea086c4f70da502ee05d8115021a16a43418278821b1a0c05d8115125a09e405d8129022a069408685ab028e24aa152c73f18a504a605d810d02521a0c1524129825202ec08a84b50d06164406681a5021a228467882e712a61c24388894b14e203dc4b687470e6601543de83dd053a185435b842b0b4a3282152c3db114104a605d83d30176045406681a5021a1a0c0944279828221aa0c3c2a5124904a605888e5120209e445040bb822a044c05d81290b52061c25a84e1035a027c2d28494830f04a42d4849b0b4a133c47f4129817604540898187096a04a427a84a90252138408a44f58252061c24384b501760454066815507aa044c27081ad013e1b4c27b8cde89c3050469e4129830e12d405d8553022a044c2d5867f0bf206b404f80cd034a043433c80b10bda348423f87090e22252c49989050ece1b3c3998cb707ba2d5c09444a9835a027c24ac49517461b244a385ec892b3484436418d819a313a0c3c187022a133c0a08868830f02ec08a81a5021a16ac2678923124a051e2038b0d168e1cc407783dd0922184c04f8a3912c217b20a0c1a5021a050205dc115028e133c0c385a90b4a063445188950fc2226405d8858830f164406681a5021a227c5dc82e712a61c24388894b14e203dc4b687470e66015402c87bd07ba21a414e86150b4e1adc21584071245051e0a38115019a069408684cf030e12542d6818d10b2016451f8a71186a2ddc1ec4495819a04340d28187054a063430585ab114505061658140831b043423841879a2e033444f88fd11c224940c38bb8828f045433f85f882830f743868ba2822b0d0c0c68cf9031a051c08a864f07ea027c341814108e7221c1ca8bdb0cb6197428e89da828304342f6894b0e661a0c400890111ca1c443b187090e3e034c164814087eb0e341d7c3c705ee16ea0c6c14701a60454089818d075e13dc267884b035a121c369883c875f034c1ea81130cba1964267884b035a20f41cb85ed0bca1c441d7884e835b0f1c0d6418d8aa6034c05881150c9e043424d811319a633ac1ca809f0bda0ba438487110e3e1d9c3b184cf031a121c55c8b6107ea11ca0c6c5ed12961ccc38887630e121c7c2a980d3022a193c08683d50ffa23f44708885190e05061ee819f03520ba40c6834d069e097c35986d70eea05042898a7e88e716e40c687b3069a0d3c2d884e10d210636325864d0d41051e08a810d028e20ec238884b0d06133c4264147828e147429784f7031a034c08684510e7e1c5c36486831672239448088a10e5e0b9c67887bd0b5e29fc38884890ec612b42038403081224ac4a785a5044e24b20a3c18d021a0f544ee83d915f21c3c4af86831142051c1edc4711241051e32c85bf0cba0e544ee83d10bc617743978639092a152c27a866b028e0f6a1e8c887095224aa0c6c10d07aa334c2938ceb072a19641ec85bf07ae2be4388870f0ec6257c239854d0bce151462b866712a20aec24183d1031a158a239c0d308e6221425489228bcf15342ee83008953081451a447388e226a420388a287af27942a383d7031a199c1edc2bb07a10f6617382e911210f5e4f285470ac6254422c8482853318fc5ea41158cfe214c56a83d701a62eec438849b0aea169408680d3177621c4165805907b20f740d4819f180e07dc44681fd03da23c4486880d1272133c49382990e121c443b387470ec6045214cc5ed1826027c14c83c715ae353a1ecc0d30e621ccc4a386cb0dee17b4092824d013e03bc10d889a87af04344538471177d079617b81e4873f191c5f141e58cd62adc0f24129883e121c06987090e221d9c4b786cf0ec632dc5518c5902522d845aa80f500aa29842a082a10ef50a9623888a484f3) (ReplayFast.packedGroup 6 0x19dc49d443d82d2154c458819b0b6a15620d0c1690d0619f433b88d3127224ec45881a106c6196c67185590f0216d4445866906d20edc45e41a18cee19f449c81690cbe24ec34188d309ee23b44048a2112361cfc36486f50e8a1cf44378a250e221d8c55c8b0700b2287421e8a110342335c5824a259236044c6788b71114a22f455281ac8e7b05a427b867d1272197c510891b0e7e1d1422881130aa623b440485ab09b624cc25a840708f22894090804f08561d9421087130e7a349457c4a218d06234c33b8169127622c433e89390cbe14a42ac87811116288418881f7040a21bc2d58932944319dc33e89390d06234c0b4893b0a5a21440d3865f09ee1c443c184790ab614d4265866b124a0ef40c988a4938f234c68083730bc2222a456c3b105ee0d6221ec1fd0e8e1d8c580843c8cbf032c069865e8f030e4465a465f923614b4428416982d22792237c0071016271a1e5c751129e330c5be86f9139505a632f8a1f10622ab43c0891b08de132c0b4886f0eea234c4ec88510196069c33b8659106224ec0c988a513720ef45918089811e02220b4c9df0f02246c32f883100b22ab450f89d910a20a9c1e581f702d11e0632f883101a6287c55680bb11a627dc45e8b710e221d8c5a0870f12be1d1c36784790f0221bc51088ac8f03034c48488ed101216ac4998407145e302c218801903ea2de232fc65f09ae246a32fc67d1272277c4a989d710a218643b0895f13ee22f41748aad15861e04452833710de16ac499865d080e197c1c88a0a8f031e04456c9d710a11e0623c85070c321d7c3c0867712760ef432c866b137214d459182af115a156a32fc5bf0b9e197c1c8888a86ab042409789b282d3222c074c39116b1039e0738163016a05140b480e90f1e00bc1aa83e882c7058c2704a6f87da0f9c16c83b4948f0db41be837f117a222c42880dd01c234b221ec1ed087a2bb250fc8310cee0d1449d805f10dd27de1c3865c93cb19f449c49df8d06234a4edc007071e202c0f7852b0a361e142ac80770b61272e174836d0611208e1c283b11045271e03a8077076a1e1c3c2416593121384134816505250c863a982e70162332c0928321019e03044b349b785d20d424d2c0591a251a063408710809b0b1c02649958a4614544c7cc890ab125e62ee855892a7134c492436786ce2bda4a8cc6118c9241e1dc897891ef0fb41f383bb1551224617c82311a1219ea103c10505f6253433d40df92720d8c1be837f06da34044458851117a071429080070fca1e1406f82068fcb01dc61747b7871213840ba47758cf2069449d42bf91ee0afa378c05f03491ace2e585808bef16842d643af8b9e08fc62a881f03ee17dc59287930e26284c45583af05ce19dc50788d711261acc1bd83f5107d0ebe11f8c550b9e17dc592879303ee207c38983af141d17de50782c7047e315440f81f717ce189c11f8c55103e07dc1d7c30d0e4e0ebc32e42a7834e344a0e9c64904c617da0bec4f1148d048e07d80d305ce02c43ad876512da1d9c38986a303860c84551830d024a048c0be82a70136020c20f86f103a51dae05882e90c921eca3aec1f7058e0c3c4d2827a8e9f33844c986af08ea1a24028842e8e6f0fb41f281c707691cce324834f13e204e409d8ad28e631c6438d86eb0e921f92395c3d906111ca61638abc8d6f1adc43c444f8bb609ec227858883a709040e9472786c60c2418882e9019622ac1c6883e8e1b17f4111859a8def015c36bc2cd049909260fb82488bd7107c2f5456b890e172c0588407146a1e243c98791174a1ecc38987630a1613f42b4856b061e2e3c58a41ab80aa06ac09346cb819632ca0c4c53b027212fc3b581888d87017c62a46b78bc231c2068c0d113ed1ace184831105d2032c1d78c5d11550a6607d876705322f4c5cd84be8d43263c6164691936e0c3a340c7631465183e3078bbc8c2b0b3416089928c030d6415a86688bcf305448a43c5878a197228cc1f705ce0cdc1128abb14010f1628c83c48b7717d466045b985d208141b483088b6309b43f8829289c30e244c4826919a9120e43c8b6d166910560668cb287bb19e448f80bb10690ebe06980cb119614b441f43a5886e110c2f74367936a289a19ec2c71a89085e1188a9483bf085c017802b071e05ba0d2c0bb0906077c0bb83d5034a343c19e85ab0b5213542658367013e29e41d28683164202c4426892b125a032c1ee436787160eba19ec17703be069468783d509960d9c53c84d506790d9e687838b118a2f44671865d0bc22c8428c8cdd086a1edc1ba84e0834b02ec6ad85b1013e353405d81131092310c0588367034a133c48a8193113a16ac2d4891912360f7653684150ace107c384894b073625bc39985950c1e0f722d8c0bb07162314671865d0bc21eec28a8d4c80e3113c03844f38ee21e7c5f0441585d229b459783f38e1203bc4b784f306610de633f8852867b1a0c42680cb164222840c98920856f146c5c5402d871201dc01a802d04da0a3213cc2fb15b9079e0f3895a80e708440394177856e0fcc15b82790b5216ac26a8177067a33e4341892d1256032c2cb8ce718e50ade05d82b710ce16a42d88883022616ac1bc81ad082a027a2d8c0bb0b710de605d891d04f2219c2d4891b1092220c1bc85ab1232032c10283110e1e257c63a42b784f2)) (q (ReplayFast.packedGroup 6 0x1e8426c8cf282d305a40ee87d309a6136421b808b0aa20034001800b002a135c335867d101e338c63b83e115b10c7e26c8439086e02342d2819b8932134c0cd41dd801a000c00581dd100e0c7c265852a863f0774403800d0006002c29587ff03ba201c0b4843702ae02340458085001a000c00584d5002a154418f82ef153a0edc335431f82ae03ec31f8059067e181c1fd86c712da30a418f43fb88720034001800b024e04940ce81a7017a1de41fd838f1435181e0ab80fb0c7e016419f823f011a02143ef82df03f60b1c4c3824f033a1bcc4a483ea83bb055c0ee87ff0b5b30542d2880a83bb055c19f81690872023400680030016133c26580150f5e169400c84990a9a22bc17781dd16de28322acc67d101d07760ab8225067e10e4046800d0006002c38c871b148a1b3c5968a41057a0b1c3bc8755071e07722a6c3b70cd113be19f8c3882d313bc405800d0b4a201c28d8d2b0006002c0b484d50a572fa43d74169801a204c001800b02d113be409800d0006002c29584ef0fa514ae4098157001a000c0058c150ffe133c0b4451b90260034001800b09df13640b4446f87360f92230c36b17710fee28d852b08890cce3ff8047001a000c021800b0ede0fec26386670c6213ba190c059140909c60ab87ef0fea0164190417d817a035c09a81bd0ef1045e543811717ed055e00680030016055c138801482af0034005800306661ebc0be81570fc6118432484d9099e34ac05887ff01a615343ed834508dd15362d485ab00322a3c403446f801a002c00187af0fea00dc5f48059100e169400c8b270e262dc4509836313461d52230c00d0006002c3b783330f5e1f8c022800d0086136469580bb0fd60ef41984333866610f626a880286670034001800b04e309c4144c6830f4109c63f1804500860cc41de81e58cee204a0bec7e3101e05f43f5804500860cc41de86711025061e5f4880682fb19fc40741698cee00520abc7e3011a022c0428045001a000c021800b153a0bdc44d881306660ec433c87a0816b02d40be40f1840a0d9a073c3870e6e0f9c16d83b480b719a4335805b04e20d641ae82ff1331016e00782fd13320d6a00cc019125a136402d40df86fe143c39f405b80b620c4078893901be21bc3ba88d301ce055c42881871236143c0b487650ebe1c4c3e48af90c4619542d585cb1265055e06f886f1062016c3ba88d3003224b44058091117a055c078893901be21bc418805b0eea234c0738b710e221c3c3b1895f0b5624cc203809303431894359416981a600644968ab91739039e405837f06da214404888bc81bf03c449c8831003224b4405816906c6037c1bf836d06fa340448d8851117a222c0e2846f01ce149428b85590b62177c46440e782f2039c3db416982d220c402c843d0512068411f80f112720794287885108c2006449681c500b620c44058b9517fa2b8c1c2888b057a22f40fb8be71425079600c892d099e2494243849b01e224e402d80b10e7e1b4c3388769117a24ec1d881e4887b20c400c892d114a133c34589248513234c078867f1271068641880d302d1061e00c84d5125903c64188019125a03c446980bb02ad03c600c892d01e2055a0b4c019125a055e26a891a81e30064496805b1062242440480f11276055c45284cf124a121c0918aeb034233620abc0f1127600644968169077a26142d68c570aba15344bc865881e320c40698019125a016c48488ed101620240c3886f17d20164499843d051222942678c7d124a22f424382e90c921b4c5b88a7109ee1c24388819d13ae1c7c3b18b4d10a226a45b0888b09fe068c0ab840901e226da144c019125a20c40c3886f00b20a245ce443d803224b41b1899515590a2641880d300b6242440481230d162ae40d0c4f71559061e41880d3003224b402d89091012133c5cf8169114a048c55c84f713ee2ab445e83ab030d05a600c8b9f125a133c41880d300b6202c5c985ab18fa214449988bd144e0ba41b5890280b720c400c892d1016323419c8345114a21bc26a85ab00be246c499893b01a6101c3388939173e289c3b0895f05122d344838a828033006450f89e509ae246c00c81a1114a0cdc437833511a605a44a98677127622c42d5805b12661d84203895f05120e443c08ce30ab10a26514888a834305a42a9880b09ae134c33e89390cee24ec4ef89b90c0e0ef445883930cd60a242a8808f0931016e243801902d213dc2528619080e2144499851d0a5e16ac2ac886f0bba0d0432d839311a500664ef8019034220c40b489e510ca254c22d84b5087900664f288bd05d2006432281a1106205a434188d312a6135c48d8ac30b5a21441c9851d0a5e263a00cc73d123616ac499867d127208fc32281a1106205a427b88ed101620244a9848708a211e420384a517321d943b0871312be2c7432f8677003207d4445893b0d121a9c02d80970d06234c4e88a828e7b068426b88308cbf25ec10285cf15bd19160d088310cbe340449c8a4702d20dfc4288363037a0db445e837d111611bc0b784ed0aa6191400381490f0a1cf4563880b11b61e3c22d855904da0a3401384cc8e7b202c3c7846f02d2154c4ed8293052e14c4134802708ae02b404a465f834220c40b483630cb6338c32f89c711a615641ba851d10a1197e4a984b506c6196c671843d887a) (ReplayFast.packedGroup 6 0x110214cc00307f9053e001814e8513000c3f8418980061f5a0bec003156505a60018aa682af000c4e8413380061a1208bc0030c09038e00189c2812b000c4e9403380060ed2016c003012900a600180e3082e00cc01482e30f1e00b2072c9990cd502361b7873281170dec545408580b20afc092403980060e2422b845b00ee05140b3878f08ba0a5c4a2826906ae00e404a404781962f5a022c0cb00830dfc4ad40378a1e035c1bf800b061e1c444a587630f92003652f86548017188c31489e88007003400580030c8a005433b800d0016000c01b823f008a1e9421e87a10c8a005423c80410b561dcc2b381570c7a1dbc02f804709961e6c07d8c33083e19f41ce847b0452089c14c87a707360edc363874313b2027c6028779009e069c6598189017e0fba023c00d0016000c01b823f008a1e9421e87a10b561dcc02385bf0b96173c3d3898d0ea9011e006800300161dbc02380370c8a011426d84b5010a0234045899f047e1e9421e87a1002a11e42d58773008228e433e87910f1a1e9c3b187830f5a319430b8779057a0e4c1f6865d0666067427b8a2a808f0034001800b006e16ac3b98085011a022c4cf84070c8a011426d805f047e1e9421e87a1002a11e4020856702ae18f40b485f30c721534222809f05de19a41cd804714722cc43c48593178d011e006800b000600dc11f80450f4a10f43d085ab0ee6172c2e787a70f021d52022c00d0006002c3228015006e11e402085ab0ee6159c0ab863d011a022c04284d309ae1e6c4cf8677083e101c24381170edd010e33b876e80830f8401bc003001a002c3228015006e19f43d34037801a002c0018645002a19dc006800b000601043d0803709961e6c3ac816902ae011c022876f09ae27643d283fb182a106c2b9844501ca124a01bc037001a002c00187a100830034001800b0c8a33ca01bc00d0006002c3228015010a0234045899f05121e943ac81570082010c18e817d0ee618c4269879b066e0b9c01b8135037a1de4561837f06d60dec3d3809f16ee1d5201bc15705ce089419b85eb01fa03fc20f800d0006002c32280150fde1fd401b80bd02660fb41f382bd07362af43de8b5d03da1c6439885fd0bea1ba429b874e82fb0034001800b010a0234045899f09a61e6c0ab8041001a000c021800b02fa1074513431d8a0a0034005800305121e943ac8157066e0c72282c2e702ad0c761b18085011a022c4cf800d0006002c3228015063a06f43bc8ac309a61e6a18ec085011a022c4cf800d0016000c020804309a61e6c2438135017a0d8c322801514fe2b6428283930f4d0a26042808d0116267c001800d00161d64322801502ae00dc19f80bb0f420a2433981870c7a089402c82e70f6a07dc3aa831d06c60e3c53b81a70ef10c76069815705ce0164006800b000602ec3d0833f063a0af412686f30df625b436787bd1486287218ec33f07da0f940ce839b143a1c5418e4673801a002c0018085011a022c339899e851300340058003010a02340458289133d1916046808b010a0034001800b099e135426c879b133e1e9432282898eb20a24339cbe90ee51916006800b000613643d28085011a022c26a899f099e1e6c24381570fea00dc19c8123012616ac3b94635858e1462318c187100d16462c88b12856b164415a46018b221802303c5911645180e2c88cd08bff164468845ad8b2234522d4c5910ce507862c881e08b4b164469845a38b22359a2d0c5911a3106062c886348033060400c459f959600622cec591154915ce2b98018825704ac00c42b18b220ac22bccbed003115662c888b08a57168400c451b8c06006224cc5ff003108d611a8018886f167c00c43e18b52006211ec591047908ee2c8823a863f164424c42718b4600620f2c59d0031066e2c88578830f169400c416982d2055c3fa8037001a000c00584d909aa133c69587af0ffe061c1f087da830f00340b484d91a56002c00184d50f5e133c3ff8289030d05a60cd800d0006002c00a8169087210dc046808b010a0c7c4cf84cb0ffe154428d85e904e207943ed42718fbe0fec403815701f60cfc02c82c711de1bcc37d896d0d9e09c228dc00d0006002c2ac801487f7055c2d28019182a16ac3ed431f833602ec3f5800d0006002c00a816908b616fc0ab831f100e19f440785e913ee1f7c4578339146e16e218fc00d0006002c00a81690bc61562144c5ad02ad066e0068003001600543e9819b0fb6135c3d7852b09a61ffc1448807063e146a144c169001a000c005867d101e17a43ef81fb06ce2bdc05e879108be1d8c51987788337146c21c8437011a16a40cd4169801a000c00583fb002a05a4144452b801a002c0018288887b0034001800b0cf21dbc0ab8313188206920b4c3fb086e022c21e855102d21f6c00680030016005421c808d03cb07942d484990ccd10f60b487db0b5210f426987d2887b05a43ed85ab100e0034005800309961ebc2038045008200642b3843d147216142e781e913421d5221ec00d0006002c0b487db0b56201c26587af07f600543c8876318ca1de463b855887f7133c0b487db0ffe13540ab87f5006e0034001800b0f5e136469583e18672034c0918a270b56201a0eec0d30c1505a6006800b000605a43d0808d011602140ee80bb133e1a0c21e41dd8fa605a400680030016))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c495820512fa1c3c522895f13f22fbc30243a3905a0ce404282e7074628043878a450b5617b65f7886a8a330214443837d0bda21ac3e782c70e1e257c30680850a32061a306c4d702ee245a2f6c0850cfe221c2d5892b040a02142e988cf05ce0df405883e10ace31d43c9878d12be1c4c3e484d7174e245c06b884d012222e4323862b093e19522d1c5ab125509fe14482e304fe051423d458d8d320c3a2a0c4d31572248229fc0850caa19fc28789eb109911ce11f86f087f307ec57b43f585e60232116c62d0e9a08b40798b5e87a30ba41b58308868f00cc1ad433b870e10f218ac17d07d50bf63078a068593177432c4249858e0922107c2fd1a1505de49588870b9e0f42042c177122e24bc05880850cf202ec498882d041e221c239884d01ae0b241ba886b06820c5449585e516ee196404f84f70da6134c2438920862b0d0406b81ff087e1c44387876312be101c2c485850b7e18946828658859316ac26983e1125624842b3841f144e0d1c60d875a841f05dc48b8085017620b4058892f059224ac107886b09a60f84490841f0b9e1832107c20506e619e44988341062a083c19d88a0862b081465d870e8593245c0c380b10cf224c405d882d0b5621ac164865909ee0b0c1a081f706e6134c4908451090e03a420f88a106761c24388870f062a1d9c4b78763148a12e425e870d002232f4127818501b2087c02b88de85930b242f185dd0e5e137405d882d016219e449881f7068203a445084d31242121c18a833b887e27ec42683f5013d0c5620f880112021c24387876712de291425c84bd0e1a093c0c2854100ae1dea074c1f706e61f3c37c833a810b05dc48b892f119e021449883f909a62484243858d110e03a449585ab030e21ac18a865b0cba338c2ee85590e5d0c562698921030e107c1d18917090e02c440088e512020d8c1c38393013e213417480d70a7e0c3c27b850d09fe1c2438786590ece25bc38285bf097212f42dd870d16060c52074c887080e081407484f713ee197432c809f06c60e4c2df82e9109a282c06b8a488b1b0e4413587810cba338c495872f080e15642f643f9925e05dc0428931119e245c41686230b1a0fe42d1888704d6312a1fcc5ab07f1168e069886b03ee2fc452b458d919e228412383910726221c426858d07f102164678917010a1a1441683f981a624ac467840718960f842b383f909ee12b43b0895f0b4616142df8205131a221a1fcc567080e27dc04f82e90cba0d8c1c883f90d211a1649584d312421a144fb809f05d219741b183910726221c426820501ae27145134685925613dc07488870722138404f84d31242121c20384a50eb61dac2b385ed87c22eac435445f86d60c3a074c4d31242121c1028407094a32ec3b04085919e245c07484f708be027c432838716ee338c2ee88870e5e1474276884d0432035c1bd88a105ce021441684d3124214fe48b8487074629f2042c8a106f6035c472890118fe2ee4388870f0d9e1d8c52285ab10d603445ba808488bf245c07488cf0a7e117c41685ed07220e4c443858d109917b6074868509ba147432d89a3109a16fc2f688868d0b196c67185dd0e5d14fe1b183691346221a22fc91708be134c490818705d213dc40089010a7e0c3c1d1826b110d117e05e80d7109a0e4c22f851d19121cba29fc4870c920ba405887090e221d9c3d98763196e1294580853d18450e8e0fb83a281d3233c40088e5120227dc04f82e90cba19640748363072616fc2ee85e3110e213439780d709ba061c2d5886b03ee0b1c3ae830f0d5a01b403487090e1e20b43b3870504ee134c12f8263124214fc65b4631862e166a2f6c80111ca24042d5877710d505de49781770cf2233c318895915f617b22d8c5b10b7119ce1a284d71059191619b8bae8c6319e446787810bdb221c4ec884d06f6126c26b882d019617b431c83e110d601643188641830e24aa318c20506221c3c52286308c730d14302c3e110d517b6065837b0b1a24ac2f6834510d612a452788eb0f2d16c6387895f18e5163606585ab10d60d0e1a2858c82ef24bc49884d7105a0d0c04f862302ee181446785b1034918161c8878112b219722d8cd0f109a0dac0658b2100b20ba45384177926224bc26b86230686027c41688870c0a233c0bb81f705860ba42d88b048c0b1814311c82d068a017c4354605905a0da41748605125625ec3878a4512be188c43580590c630b1c53a462398e60f82302c82d13b2213406585ab10d616360fb82c717ce022a1a1c9310b1a18141a183b7070e016a1a1c9310c0a221c2c6884d09ae20b446786c3068605da302c38b118a19742f0895886870d0c06581f7108e022a2d8c6f5128e2faa1fbcb8f01b20fda2c9c0f5024915ce20f863b194a2a8a29bc05514d114163b3896f1925062e1d88c7b01530f9c155818b015200b2270c4b1087a06dc1714003800623da073c00301cd0d56001835482c7000c0b144b1800629ba249c0030c810596001816488f7000c3db4457800616c2222c00309c111060018940887b000c39b41098006042200cc003003104ae001812a8123000c048441d80062aa220dc0030961105e0018c0287fb000c63743fb80062e4a1f7c0030fcd0ed60018bfc873b000c4c4435780061a5a199c00316990c76001884285c7000c3c742bf8006) (q (ReplayFast.packedGroup 6 0x452018c65312c500a604285cb12ae193c624800509ae20b403087cd0f921c4c3c689cb18ea160c45c8627076e0c34335859f019600a41eb884c80531f1c2658b1b1355005601a886b010a172c058800509ae20b433f806112022394400836d1396195438487110e1e13dc3b386cf148a257c25989ad16b6121464e805908162c1416082cd1762049c25d812502fe032c0d8401182ee09fc002800718120214327878701c601dc3f282b7036a0e740b2802904d21f1c1b04005810a255c0bb8011117202744988383076e1b540028015041e26ac0a682e307c9001601880111172027449883b702ee0e0c002803901ca0d7201cc085006221341bf8039002222e40bb8269122e143c04e8931076e0184560819d021220b439a81cd014202540f48215140624ac2e58698812b00c4426891701ae02141bf803902ee004445c850f0706018401a886b052e16fc02c800b14e100e600888b902ee09a404e8931076e00e408b866a8073004445c8177070612c2018c01111720274498817707060edc36a8917006a1e1c00a8077007202540a9826902e226040168145135605bc3178a170062163c625882c82e3004445c8177013a24c41c183b70daa1e1c00a80770072054c04a82811581054e1c18289051902561c181b5073a0b8c6634039802222e404e893102ee0e0c1db86d50f0e00541ea803510d6085401c809513d6347c416403982ee0854017817100ee0e0c01a816502f2077c01c815282e309f4144409d8ce2021204ac177002222e400380850c9e0a14145835d0292052c00a8ac70f4500460b88917010a0db40308095105a2dc4384896d0162255c0bb81b3109a0ed44508b7b006a21ac4b587110d9e034c33f864712022394400801109fa28740d8809d16e21c244b680b116f61c3c52287110d9e1c7c06982e9160a07f402c812516fa0934079868d1705004648b808506da018404a882d16e2252c3e487110ec6034c323803510d624044728801002219520d9c917010a0db40308095105a2dc44a587c90e221d8c0698647006a21ac48088e51002143c4d380118ba2170c309805901a2004422883ca812b021433f891700c2025428780d704e61c443b18540812b21340bb8275119e27ac04a8ba1172d0256426817704ea233c4f58ba10129054e0bb816f08ae244a030c03510d60184339891682571b442c64061806a21ac19b88a10682233c1a2882d00c2071c0be812b006a21ac19b88a1068a20b41a0806113d6213406b80850a1e233c32784d31242121c2538c490eb61d9c248406180c200d4435833711420d0446780850c9e2b8c6244061806a21ac19b88a10682233c1a2882d02ee0b8c168810707760cc419681e3047605c42958668806b12a41b8884d03de05dc13a82cf006a228419a88cf13d62e841f64035859e0dc442681770366081c0a98a15002a285c108806100ee00d412d8233088200b43fb84550901054e1b8884d02ee054c27281b3040e0f340b48063042e00544df832715c1054e1b8884d02ee06cc10382cf04ea2e840de882307c6054c0be80150462278a103c10501ba2534103802d104e0ee427241b3859e0dc4426817704ea023c0d98107137e082c00a8a17040e13945d089d48417041c105832911220eec27242cf86e221340bb81ef05ae0b5416784ab119e139419a88a102d2041c33d8a15137e2c5a255c2d7059e00b2096c109046604b44d9437187c2168c25480850ace135c48b850f01ae101c1b884ac895307bc042864f00be31221edc5670b762c2c2ca875105521bba1b8c9b50d65068620381a1095507be2d5892b07b622e40f7884d010a0dc449084cb122e106e28780d7080e12b44c1827286e30f6c45c82e9016202142d5892b03de21341b88901100212a448b84d7105a0f840658567083e09cc1cf87090e1e1234247896f12be1e542dd8c7513361aca0b8c17101090f6e04283db119e05dc1c182d50c9e0f941db8c4883df0f6c4678177071e0b54042841b02e319c44984153800a038403b815281c705dc1c48007041e00540a481ef02e2038c0b9453f85ee0f1c300451985f62a42254c4870a310f6e33f80848747143c00642b184760caa138c5f304e1097637c831082870bdc0a1866b05622fe20bbc0850ce224c40bb892b010a221c2e9825d074622841be80b112022004269892112ae135c2cb8187122e121c1ed8037109a06f45ca838511720ba424887710ed21c4c3e286e11532195406380d909fa142c5304491877a2ba465b43db9242021432388b905ee12440a180ef0436061c20f8c9486070bdc0a14177910e09741ed82050af602141be890111ca200426b891702ee101c3c8876309a6248418184870ad6194425243db910e08142bd80850ba609741d188a106fa193c4b18c4912ae135c48b81770f261e3438987c90b7214fc4d388b9172a0e14426425d910e0e8c4508597010a174c416837d07b624ac2d5886b068a0b1c3388b0512621bd4380894704ee284c501825d1172245c4308491099602da1edc0850ba620b41be85ed09520f6c31c865e8953165c04285d3105a0df405887890ce224c43118a031402258c2dc84a905ca18a445c814314aa14ac4cb45ed840a02142e9882d0c9e1c3c522895f18920f6c1f086230bd9146606b850f14fd0e8e1738085110e174c28c882d0672) (ReplayFast.packedGroup 6 0x1174012829704d21164056802c82cb053413f83831822111403f8165029632a42f4867d12790536057893d029a32a433e81cc829b19f40a64015802a196a2abc8d70f021fec32e4553816229aa06dc0530dad02be28e861a804302bc06d401f8042007c188455181c203743b74549813a19622a3c99716e6322a2a2c1c902861eea2a0c1430cb114fe20e83ea8a6705f40e580028a6304ec09e84d48a4f17bc221820a8a4b0f3c0bb866a82ff06e40e5802c822304d40bf83e707620442291c0950bcd14861bd851f834e0ca228bc2e7016226744f3449386620be411d43a1871e124a09fc64712e902660b7866a803707fc1a08963042e0ba4384870f0e3e2914382895f14ea09dc13d89ad089e006c12f801701320e84241813f069d145646589f506e60dd46af4511870612c41f281cb0065062e645818b139d13ce0fb8345058e09021a1c0cb068509065828afd15d906c63418086809f107c23c87470e92301425e84bf009e123c29d896508c5026e05882e906161c244b68b7b0aae1f2c120868b074e026c0d844e59482207a270c3b510290f6e33b8094805300a41ed436180520d821fbc02907ed056e014815a824700a409144db80522d4226cc0290c290236014808c822b00a408a44d58052253a1ffc02907fd005e014801689a300a43dc44cf8052307a264c02912cd12ce0148bb2895700a45d844a980522e420d8c0290361128e0148b7e894300a44c9449180521442241c0290d0d07e601481f8886700a4219448180521b72239c0290ead11a601486ae810700a404144678052298a232c0290ea1118e014869c88ab00a435f44418052298221dc02914b51006014896887eb072c0be43e381a60d145f3830e87af1bd458243cb811e23ca1dac67701010e7e40c80bb10f10e760a1866086e3027432e436186de0fd2091c33902450ca61a289a485fb0d1424141938672064a0f3c33903cd0b3e01484a0858318ec27942b781620e7a145c63b08750a061a28bca84fb0ce43654241867234fa044c3cd0111087e089847283870ce40e142178682346a10ac33919e1083e04e8d648417154c29942078aa614c20f7c55309b5078e2a9848083bf154c2a840058ac600120e5c1cb000906e60dc8004839b145c00241c98a2a00120e3c561000907160e480048367157c00241af899200120bfc4d1000905de2a4800482e31514002416f8a8e00120a6c5250009050e291800481cb148400240e38a4e0012063c55d0009027628f8004812b133c002408789aa001203fc1c5000900e60478087031100a601c88630052061c48281ff00fe20941a2846708ca02c45f488f909aa132c00288fd0d062bb446387430e961d9c38986a30dfa12e425f8bcb160a18a407d8845058e0c2444c887f06c6124a03fc02908ce119423180b1030e241426b84d311f223f42438c2080730f84014c02900fe241405884d70071020626c8004805301fc4828029016220941a2886300be244433b800509aa00e203fc029010220941a2807e810300a404088c7068201fa040c081010a2432040c0290b56218c19b889908ce119426c800509a6135c47e88f90cee28c448882470726211201cc08111f100a601c8029010b13640424039807200a4042c67d000900e6412802908ce119405884cf09aa23f447c80bb01a632dc01c88c713e61dc4431850f0e2621141398091013d00a604288f90052218c05880810b562412040c46908ca118c2b3840717ed01fe2d5886280532364040807f0fe6119c234846508c602c404a88fd1a6a121c3b8876d0ece1c4c37486eb0efa00e4543842f0b3600a44128409043e0904313830d01ae031c25184d90d1e0014372855b0d0606ba04ac46908ca118c058809509a620940698059085e1d0c3a5896f0e261a8c2cd8029143a189c0ce830d044a2be40fb889906c60d5c43f4095918e02ec2698824810b24340308085012a132c47e4095816200e426b8824810b244423384690162218c26b88250996069447e88c70b5624142b3802917fe1e5c44c878b077a31cc541887e80c3135433b80048073119c232846300b210bc3a1876712de12e43128028806b1be4124403186f625ea014c46508d2165200acce30cba17843df401187061382002c0950c82021400284d7105a00d44358059002a228400880bd00c2240447285cb03fe29643878a4512be279c58289ad16b60884166840b14b613ba00ac011017a02144ab864f1892001426b882d00c200d44358177076a132c426803906fe01640c3892b03fe0052008c0850c9e31244ab8061006a21ac0bb809d125607fc0088ba90f121e4c4b787130dfa272c17e88b911420e0c29f4011800a132c04289570c9e312400284d7105a00d44358059013a24ac0ff806102ee004445083b5109a0dfc0658015981a293415e819d15c5004604289570c9e312400284d7105a248401a886b00b2018404e892b03fe172c018867102ee09d4480880101f613bc065884d1742038c4d684010052005445c83b70022167c1eb40e385ce01643c4879312da1c4c37e8c3b0386272c35f8b04813b061c04ac005099600e604289570c9e312400284d7105a00d4435805900c205dc48088e5124217fc20f83b5077a050c4268acd1172032c174827314e21c44387819d03461b3c3a38a4507d6049421682bd16c6))) (q (q (ReplayFast.packedGroup 6 0x2cb414f80ac840f215c1448839032203240c3847900b20a0436686e9180a22142ce81f98cee223a0c8c191030e021c441819107c2215c18d80c88323064444682070192044c04a8087110a220c24381f910ca21dc32d865906c60e4c27b883901a60ba453f83451a66215c2d5820d111107e62df8095110a021c4418487019207e447d888883f30254064811304a221d41038191111a31f443b8885010e220c243841f0b4216ac10b885709ba072402c865d06c60e4c06982e9068a20e43698b6714e22be428680f903461c24388896f0d9e1d8c2dd870d03f109462df8087110602544428191111a032407d8c2d0ae61dc44448713042e07245568214842f17744404191840e032404a8087110a220c10b8187083e094442b8059182a21d431d84870c9e21ec3ee834501a62d9c07780f901ea273c43b819105d20adc1398a7f0ada1c3c28584fd09b211945228a7284a316ac10bc8890b96085c128885684ab048c0494251812a22140438883090e032447d83e0842f2224043888317d20322103c0c902260e7c1034213883e137c25e828b090203e461e40c9819221e434182588193084c441881904aa134c442848704da21d412c821710ae094444480c9166e12943b28713052e0a741b185f0853b197467185270cb50a5e4448393175509462698885030e0944144c3930cba338c32d851d157d094644188390a0e107c112887b0fba0944204840304a61d6c30c427f93ee219422d852684db084c4418819042e215c12a825904da061c4448b3709a6221424380c9094a1d943b0871312be34345d5858506c6189c1848181068220e41c988788193095440c821710ae13dc32e80c90cb109b626988850b4219dc447826d196e14d44c2827e84db107c43d87dd0eda1ba43758c3119c21c342dd8403176e09b413fc68310f109b61238393146220e212cc0811031095640c80810cfa2232129c63f0ece25bc2828a970b3203f42204251883e089431f8487094a1d6c3b0876712de14143748a970b3203f4215842d0ade15b423a805109a908c60778602842f0f842d588890ace135c4418b3709a62214040867d083e121c23c888d15ea07964e08b308053032442b83e1111202c42df836310f620640f28879070e0e4c43b883905d2032c1068d3306161c24388870f0ece25bc367895f147227e4505888303ea10142658087110a107c13e8a970051083606583db110a19dc5428207810e220a0f2c679043e223a064c8890cae16fc1b1887b1592032410687110e1e1b3c522895f042e0e1c43b82e903ca081c40c80cb04622d6c59b80590816220c582824b09960a74166888509560492118c70f12be26b2103c889040e282a10bcac9111216fc11840c9959222242df80c9107221dc1c98879042e1c3c522895f046308c410389ac846321e45e78818841b2b24106809f13ee21e41a0843f0622220c065821389ae2062106cac905d207941e8420789ae2cdc44141e595920d1440c84d30102135c442818111050236035806905de02320e6c17f07d50626388870f0ec6257c60541818c32035c4e2414d890230f20a5c13d027212820a0c6270c3e0d3a096c02f04010446269802f119a041e3418080820b0eec60040eb85d20532031c4050bb62cc2021c2e908bd00be269802f06aa041c20e8105022202045718063042608340214063805e041c1aa83e1083a2b8c0c0808109ae03bc08881e901d6018c0b2841f15462ed458840eb86aa00bc083841d15c6020408881e907c219d44948923080e159c2c287910ec628cc42583fb0d69018e33b8936805f018c26b802f0101018e088825100c605f4198402f9366042409a8111005e26cc08481411376052c075821b025a059633b891e81d70cbc17d80ea82830964571412d817a26ec1f0812d1252309c0a0412d87c2052c0a28507030202f4096841f0a7227ca0a5c6770aa1051633b8854825b19dc494411187c2052c0968145043608c40e68111026a02f40c484d3096e19d442580810b56059449182530f2d06260c48080811b0bcc04641cd828a08cc0e64145825a000c0a2841d07be30020e6c107064e27f4016418982960f8426b85ab0cee247c49b84790cfa01dc49e850702cf0fec42a412d814204b20a5c14b0cf60ef44fe416592522b9c491416389d2077a0a5c1110296096c096832507d5054e4608937111e05361b48ca68297095c20b41118222095420b414981ae0d9a0a2c25b022304b4031831481cb0aec30340ad9986118a052c48f01fa12ea050c2d3021101e60018533037210741f24077890e107c57a407597d220d201cc64f06da0dfc67688c1000e2152019c1fd019e295a013c753099100961c184b105aa1af4541803301420294146825b13fe0d4c11e81e50c65001e1c18007004a10e4221826d17ca22b401c876f00ee115c0a985e1005e009c03a8079015a20d42668207022102b603a8079000e009421c844317ca1dbc136807702a60e0c0138289028a247c07281490312078c056414987660fa20a2c007004a10e42218be50ede09b403b8153042221cc1c184570bbe341a03cc167088901d600380250872110c5f2876f04da01dc0a9838308ae178449e802f182219f403f40258706053413f816502c60094654814b08f601d403b831d068d0096003807902ea05240a2876f005e) (ReplayFast.packedGroup 6 0x1a0c048405f80be02440ae8198835b0ae411d415d812205742658677106a02e605c89b882bb07bc2ce814d8cee20d202fc091029a20d402f85ab07c220bc0ae81998d06207a0aec6bd048e2074174829e829b19dc04840e982fa0f92048c091105e021c41480951056121c203815d103a03a4014814d103e19e441a86c306ca066432c865d0b7e0e5440a8c43031229b20ccc4f701c62aac369415d81d200a41c588c50cba17840ae409181d200a40a6881f0cf220d40488b770bca205440e86590a921b0c62184f7105229b43888763012a272425340e981d2021c41441658ace0662074c0e9012a20aa074c14d103e19e441a86c301d2205407189dd0cb22074078882f0592178c11c81710cd6199c15d831f030d03c669389610b7103a625a849b02aa310c07480f1105d03a613a814d103e19e441a81d5072e06b40c385ab103603a440b414d812a021c415882906aa20bc0ea8393070e0e4440a881d0052310c0a6865909ee2ae43b287130b56010c0fb8816829b0d5441781d5070e20741748087105202c41c9881518860e440148363012a20ac2df85e30bba08e426e85ab102e07dc3ae830f00da01ac384894b0ece1c7c24387d11042061c20f8cb703ba12f40c2814d0cca05921aac355053a0d540438095105620a432e8393040a2054621836686ab021c4148407012a20ac24384f702ba12943c082970ec200a44af83f914720f8440b41d58cba32240ae4199947206643c4415d8392050c11c408386d6020c25086ff09f604f4326815d0db21b6c38f894b136e0c440ea826686a710bc42d842a869307244e6434786f62b0a13ec27d0196336a013cccb004d0d06174836b15850cce0d2881683bb15b42d941cd839a077433543298a762a7a18ec2ef075627c218dc33300510c5621c844319120b241c9820a833318ec20f876712de306465b40b9877a26140cc81df08860c7c5e289b1065602e40874199877a023c0cc82d389262e12154c18f07d50a8620f87470a6e18ec61980fb044e08a402742358c76107c2dd82a1176e08d2093c63b024e1b1c3b38cab17a50a7657d802884e30e0c01441dd82ee10720abc5bf0b9e2314014405b876e2a0c02d40e784e204241df82d307c9022642782e90112214c1f0815710aa077407384d30996017c14f865b0cba338c14e85e10ab22bba073c84f07c2077423c884b03ca212445b805f053e196c32e826d074a2a6c2da80e6853f0d8c1c882e100510a5e2df85cf0cb609fe1c8802883cb107c2b3840703ca01da0eec08701020254424881503ba212a0abc3e105d219240ab827f05170254425427f8ace02c452587970dc2121c27a41578cc60512044c3490c9e055c1cc82d50ce2022441d83e106da159c13f867d010e212410a82898102205213fc36d0c8e172c17480b10e121c3c4a587b312be1f242c086550cfa127427a408990aa00bc57189850cfa05fc0b7808882af19f4338885507de09c41f281cb02ad09c61f383ed07821072136c65d0f0210d20b3c5ab048e0fec42a816700f224dc2b384cb123e30fc32d840714c9059e1238167005e091c41a80790d7a23041ea80cb0b5607bc49b855701d600a212cc383072222fa128c767091a1ecc271828a8497259407f8462846b107c14584bf091a03e4250420d89f21292103c48b091213520b2c36f0c92257417985308123038c2364021841a00a4048886702ca232c1c9823500520b1c0fb80b10ff223740aa89190b9e092c3d487b10f561d9c38986fd0f162c1453a8583040e2d6c41480510c4e109c269830d00422452125c02912320e4c125870f1426027c4fb886519c6038c2f785b50cee153448f424b8b9e0b1c0fb8a4512be09245828a750b0631cc103821b105210a42b284d30c2e108c138409182ca232c1c983fb01220f8444e88b505ce0da41708919046b1974626865b0a3a34720b2c8cb0726059411a886700f232041154235868a08ae040882882cb232c1c9822b10ce0cdc44e824702c908ae465839307fa2fd40ab8164841b276410684d70d863114043421789ae3152106c0291322021c1c9838d11560d8c26b881f041a23442658187119a107c27985ab10b9083617482e1075e0f8442e4207840a1622073c6670cd20f040ef40a18142039a0cac4f1032a077a0fcc40909a902a605483e48323086c572823481ef16542cc82a9045503ce19c8aed0e961c4c01986fd00b2090452b824b059a030426440298052223433e819081931324060846709dd02b61128552805300a443c8683032100a6079887500520e4c123888f0cee0642014c0c90052215c1a280ad1a1a03cc43a88890322044c41c81a716560ca4441836b099622ca014c0f310ea02b444481910192044c11f83e107f61af441c887708f2069c06582e906d608344478d33130a091c185853500521c4432c878309ee156a079c19101e620e41c980f707fa2fd40ab81f881ef03cc41c8393015a215c44480c917d2264444140f3819202b44448191019603cc42b8a590e221b3c14040f382aa02b44448191019203cc44284cb110609fc63288770eca0dac389821481e703240658191034e051c0c9839b06c60f941f781f8815b16ac10382891072215c43a82e70192032c058833f032221ec3ee8187044a01641408b6b0d8e1b3407b80f312da29144f08a0501b6)) (q (ReplayFast.packedGroup 6 0x1e002867d127a1a0c46b83a104fe0224135805b002a310c03a8936800b001c41a814511ae00140d4805b09ae19f448f893d0726196c269865d125202bc24385dd126e101c5d54007800a06a402d814511ae19f449e839300420ff432d80d30cba01d405785dd126d00160408835028a06a402d8087123e034c46b807f000e0e4c6b183e707da0ec40be80a3015605e40ba80b50009001e163834503ee24f46748be7000d06a60a288d7068620d41bd81f7047e06a404084d709a6247c49480d706ce060449b82e9030e23041c383828353021449e41458d060a7a095c37f0a1e035c0954075923e01d446b820107b901d60ff807509a602241b3892882630b1c0fb813081e701fc02d40e5828610d2064c09f03fe0f4205cc4df0922112c485408984fe0c6c08483b905a20f9202dc0b910aa19dc27a8081102a032442980b910aa19e441f80950112016c41b8b3f087e09ac63e82c7013e07dc1b482e907c502e604480b9010e02044248815017606a441f40b98112039442488b7099602e407940e58192214c02d8089167e20dc24d8683107e09ac18a82c703ee03941b18387013e0ba41f1881509a6212c20f8145137220ec19b822500690516269884b00b620dc04485f3063e16441df82b907d619ac097853513620b0441d87130f9d022602d8837030e213c044884917d2205404080f30192214c044884900b620dc0c3884f028a101c5f4881509a6212c2438bab0faa210404082cf0f5611e442a8297070e09fc04f82c701e2185c19b85f3137220ea0a2c187109e0224424805b106e2fa42704089810e05140c3884f09ae016c3e18089010e091c07940c98c9e016c41b81fd109e1f0c06484b7010a20541a2822305120a2c181852b0a990a2e02d883703fa213c3e18085102a0d142e5809f13961c3c33e895f010e16242038848851302c45d485670f121e4c4b787130a8e1172111c1fd109e016c3e18085011320ec02d8837102a0d1442087d500b22fa44248087099616b416480890a2d07f604281fd0cfe20fa0fec815030e12dc33e81a88173205402d8837017216b20d4c05b106e01641a280b1010e0254424884b0b5a034c20f8b67077a03bc158419f92be349a00fc2cb016201640d580bb0352067c2318739003e2f3c5be81fd198612ac060848f17b2049200fc6f50df6251c3a38c05085a112400f841083571c3411182950f3d03ce341883e81930de441f40898112303c0198059043a1a543a080c90d9a1d4c07984c9084203ec0d540c9811200cc607821d0d2a1d0423c80b100b22914374895f14ea28442188b43059a108420284c909660eb2044c47900b21c4438786cf0e8e29143a9843113ce29d420582cd0191016e02d883f0d0602220b2c12908c5022602d883f0cf2215410f828880b70f842d5884f011220f402d81cd02ca173c043884914721e244b78a4b0515073616a842e82cb16ac427805b011220f442a83b7039a0d9404c80870a9a0abc4258849085e173c0b2405b8b56022441e867d10a60e1c33b805b10a912de3388854817f02fc2c94007862209cc0fb8007118112d6069850f06fe12b44c18214874b0e9443844b18d420852049c5d9080e034c10284b1012618a43128971174d12c610285d90eca1d84389895f0b0e2e9a04dc0d30672026a253c0d30ace101c10285d90d2218a447d449d80be20ca249c833101a229c12a8926891b07dc290448b8bb200da23dc05f10350b0e0fb82c31612093a23acc9f047511b6048883288572c443c887470f121d9c203841f090e32dc040842b0aaa238a233c85917d2206a12ac48704a9117e06b820688bb272c04f42d392461b8c41742b186622f0c1de82d2801f003c17d82b088b71a8c14043fd893600841fe44598bc6150222bc65d19c632240e48afe888b0ecc57843a5914e0e94419443f8b5a20521d2cc15124d0a7e043808107b9039632e8ce30cb6082c13a84e915b6061c072866680530a7c014427584ea0e92010c2750041096612c802884db09b40144007800e00a20a9c27502a510d65288028885f14440144015802a00a2012c02500510e861d08028879709d41e54011802200a2214c2751909108e3c0802885fb09d417e407380e600a220bcb7700510ff6687802887df09d462d43df95c200a216ec27505b90f16541802884d709ac014435786ae00a21e1c27516d90b8e171802887770f0c01442d185a200a21d9c5e100510a161428028873f09d42f74395872a00a216ac2d500510b7e13a82de85230a440144293852600a21ccc5e900510a3e1478028872f09d41cc43918bca00a21c5c38b00510846108802885af0b5c01442d985b200a21c7c38f00510e261c48028858b014c1624383876216a2061c0c315190d962bc81cc85770aec18f42078c8e143c25687650ebe1c4c3e48207008502ce17a813b017e123c059877109790d560658339112d0cee4d18028840f081c2be89a6840f1d7c3e4875b03ea0824058864705d2269c3d985c70bae081a134c26900510286050833a851b0a3401441119126044442e40398c9e00e453d42c9902a03ec42541998d8a11ca01ac391029a00d4014414d86c60e444bf802880bf024402f8199048e053214fc3910f020f12123c985077a26e4295832b06620bec2628b4880c711d403141d58dce12e20ccc81f02bb) (ReplayFast.packedGroup 6 0x126c16580050576084c14586070872110c45586590cb60554075805a821716ac468849b012a0f8421280eb06420a24145802d021626ec14c827d09821adc31986590cb6066c02d843902a90a6600284c7092e0ad430380730531042e1908289051600b40858327098613141ef8633057615dc3d04321865a1314165431b8a6a0b2a15dc00505760b2a18ac17d15fd082e089820f18aa0fbc0fb89ae82ab0554105430d82aa0e5a03dc15500f505460aa815080b70e5402d40e381c6016a0dac1b500b505b60b6805a82d705ac02d40e181c2016a0e0c1c100b506ee0dd805a837b06f402d43038a5a016a17ec38d00b50bd61c2805a85df0e4c02d40dd81ba016a16bc52f00b500163338004859719ac00242c98cd20012161c66d000905de0bb80048563126400242af8792001214fc3c100090a561df800485170f340024289879e001213ec54b000909b62a7800484cf146c0024251876e0012123c3bd0009084e1e3800481db0dbc07640bb8c76084a046c36f0119026e05d809a820318ec128403b80760402111c1a50e4d02ae31d80aa81eb0ce413e40b381ea02ca09fc36d027d087e19b8516841f069417e40458672011205bc507016d04c61bd8130841b09fc136420786fe0d52100c4890419076e31e898a80670d1401941d3867e0c8206fc0d701bd06fe2e281d283630a7400d41ab868a076a056c337015901ce16b8072814b18fc052401b8036232a083c6830102041c0aec1a514cd041e0d2810702b905c60b88004834b02ec0d8801a82f314a432c41698a5210d2093c0d5018a135205bc0cd034e058204cc03b007a154c3f0401f8712016a00dc01b030e1a0c04a88dd122a041c4148679000a0f5434186c3034a145400d857b0ff2107c00f80b1059601640d58201113a026404f8127016e03d407c81690cfe0b0c04b8d3708c6032c6618a3e816f1a0c33c83d50036001408388290d860694100889d0a4a237448a85150af61fe420f801f0cd219ac2f98535016e05e40168097037e0b043518c58837f0b2c02c841f003e0b0409386fd022902de3418679000a19ac0b8801b0f7611641e94099878e265c04c82b5037e218418f80b7178a226a100c5231051006e10089190b9e0f542148679000a23741e985150d06041c41486c3034a0d0c02d801b041e277404f42018402041c4144201923219e400283d50226087c361833303fe19fc48e8d5d00b6211c1ba80cb14a507f6058864705d22d4a0b7c16f0009039e07380048043032c069802083b7032c04541c78c4218a41b78161069a01a4130825f087506a623184a112ca098c17a8b3c80030bbc0a08351074e00020cbc62d10fa11820b9c05b071e05ca0bec51d00b505e61e68bac82eb227444f818d103504f60c38829025620ba03bc34d069e099c09e807682a7142c2eb86548297227403f895a828b0c9423a412d819a1cb204ec09d0a8903b61a6895d04be052a072c567080e2cc205ac1c902862bfa005c0d3090e002c53f40af8d5221c2055c41f0a0902a6102848a8147101c18786910e2218943b18c9080ef10cc37f403184fe108c07283490cb90056473835f06ba065c5c6400785aa09fc1f64005800a001c19c8835002a135c48f4015800a001c19c8835066e21cc19a88d7002a24f404085ab09a60f8423c89371252159c14b840701d9005633e8005000e0ce40408834800f001c48f803109ae132c41a89290cfa24f403b836300fe005203bc00501f601dc02d81a70196079a03bc68307f900c60038087123d001e0188835000e020201cc38f00b5001e33e8031106a24f4511800505ce134c49484790072016c1a38341000d00e624383930cba13dc0578c89126e101c03b8bab07c221ca018c00505ce02ec06988d70062016c01c867d127a0e4c32d865d0b7e02bc1d98c89126e101c1028189061900e6018805b0176235c01c893d1ac6275a01cc0d3000a00e410a80a30b5624dc2e584070311028e0028039042a1c3c4af87110ec61c24069887301462d2c49b40a390e625b40028187015a03ec30e40318176235c0698005006224dc2d58873014600e428782150e221c3c4a581870ec629143e48225165a184c00640a3927a0d0c13540318176235c06980310e221c3c4a5895f0f921d8c05d80d3015224f45a580a2815300e42e583a2814721cc46b829714720f82018c00505ce256c0188a5914ae00e41b5887303d224f401288c080ff0dcc1bd80218042016a003c01111810016002893d0cfa001a002c00510e622a403f812d106901fe454800510e60f8408980a900b6032c03f80ab07ba235c13f816680ff028c49b88a9000a21cc1f080070d0603ac03f40ab800e1a9400a40a991520014439800707f6288a051c0050b5621ca03fc8d70d7a2302003c00510e622a447a8811000e230403f893d007216ac04381db126e247c1f0802f080e20d425380d30742081c02d407f91520014439829f11ae00bc41a83fb00b6032c03c827f000e230417485ab02a60f82003c00510e622a400386bd00fd001e49e81db127a001443988a9005e20d42d581cd010e24dc049891e800b22a40038005014624f401c81db0742016c043891f01ae143c05588c119160ec413880a9139d02ae0408095106a24a41a284870da5028e003800500ea01fe14f88d680eb09fc18d81c70cb9)))) (q (q (q (ReplayFast.packedGroup 6 0x7a02ec5f30a6a001200fc01f10ba004c00d84d7103e016402e84cb010e061c4668479083e3014279874b0676116c02d405d8026006c00f821709ae207c42e88d103fe01741b1810b00b6147c043405d8026006c26b801f10ba0dc41d7805c80670c0c32e401f87c216ac46880330626007a019c3e10b5623442b380130036021c26b881f0996233446187e9112612bc01982a107361c6c0e1403385960ddc164401f80e6007c019885c80e7004c00d801f10ba135c40f80b10ace12bc04386770996233420f80730ece25bc3ca8595043617cc00282c90a6a084c1458289097e22ac01680ef023203ac1ef8c83065d01ce03980130036135c40f80870996233423c87090e861e246028c7313f2047c02e815700b6010c45540738026006c00f84d7103e021c26588cd083e11e419c80b10ace230c3f48205041207d402e805b071622ac05986890dda03dc3cb879d12de1d1c3a487a90cde301429b8a970afe133c08e864b0bea1aec027829b0c2d00ce009801b0996233420f85a509ae207c11f856711861fa40198205041207d402e836300b60e2c06588ab05d202cc18586890e121bb44b780f68067004c00d84cb119a107c04385a50ace230c3f4803300ba0d8c02d838b0446032c0d382a711561c2402a82e912de1a4459785950b76101407c85fd01050176009801b0cba111432d403398e601fc0108ce6803f004c00d84d70026006c11f821703fe159c46187e9103e007c26588cd08f2016420f8c05166609043a18405059a1d9c4b78234803f004c043801a802701cc42e81890162230c3f4801f18aa020426988cd03ca255430c8a0f0222234400985710b16196416b8314803f004c08888d100e6217400f8033103e082c085858b0cb500ce040801f002601cc42e81890222234405888c30fd219f446a84d30b16233432d867703ca0d8c4a3819b0f9e224a00fc03311aa007c042881e803f00cc46a801f00e6217402c80d30312004c2b280b10cfa19c404a88cd090e107c60a82b716ce224c45580ef0426078200fc0d3006623540c4811111a2004c2b88565016219f433880950576233429a8487083e27cc15b850f003e22aa019c11111a2004c2b8807310ba105c19d839111560d8c02d865901ae13dc05a873f06821b244668281161d004e08888d100e62174009803308ae02041b1881f18aa034c085805d090e0592085c1f7041e1be4111405d882e0e44455810d0cb100ce009818902222344039885d0162230c3f4810b18aa134c46681e512aa1864019805b067500ce08888d10066224c039810b18aa134c46687e9118602c442e818903ca255430c8701083e19dc24384790936004c16e83c303ee017429a8cb715121db420184090dd21bac6028ce10486166c2f982c904260a2445581df02c60da426e86590b7e120a02ec2cb05760a2c1448439088617746448145005a078c32c8519037605b420c805d190618ca085c03311260624009807310ba02c446187e902160f0c0fb81db160a207c26988cd0cee066c0f2c7690e8a32dc33784030401066e42e894712aa284c30c88ab05fa066a0edc07310ba042c0fb80331126062400986f30dea1d9c4a38955142622ac17b8633090a076c40f84d3119a19dc65b82130635076e66c82231285042e009811111a201cc42e8417067622ac1b1805b01ae0d0428388cd0e7e134c36484e48067004c08888d100e621740c48337044a00cc1248417067622ac02d846106821c4446686cf09a61392019c677031201cc42e8225066e02c446187e90de61bd44b6876712de251c4aa89e107360b2c16485350be632dc0ed88cd0c4a15bc2b684d3103e034c178803316822d8426a401391aa19f400988930216059604a88cc821701cc42e8189182a059205dc5350be60b0a009c8d5031201cc42e8a0f0102207c62a8059041619c400987970ed21d1404a88d50ce202c424d88c3119a0794243841f180a16ec30884770176002a009c081103e034c0398c550936251c06f827311560bdc00f82130216004a100c41f0f2e1d142dd870d165107961b18bc905ee084c009417b80b205ec50e41898222061c46840138c66004c1ad411180e6217446187e903fe044440f81890452079446a8407059e11e43a2843100a2015c13687930f221c1c3b18a330402134c46684871756129402d82fd0a06173c1e18483115509b620381ff07f228d42c285bf0c4e196c05180d700b508a61b181890222207c039885d0cfa101c46a8bab090e2b120f2c67d0311066e10985a8831304440b2c081103d04460398be910b9042e0b78213059501ce08584d300e616ac4688407103e2bcc06981110b9e08140c48a56822316ac46881110cfa23541f0810b00e619dc0b2865b0d6e0ecc13e82ba82cb0d8c02d86810429044604a810b80e616ac46887e9119a095440f810b010a2352072c42b083e15cc4de80e501fa03fc114847d02c9042e3f480730b56234412a810b103d01ce2d588d1047e224c039881f0222021446a810b81020f8423c81e480e716ac46880d300e6233430583e080e7034c1ed85ab11a2025433e88d507c2066c13684c51376042c196833104f20b2441382f704661e8415a8607115603ac039410b8b56234404a867d11aa0f840cd84c5137609b4109828b115600b408580eb064a0bec1ef87a08337) (ReplayFast.packedGroup 6 0x24d2046c015126a19f4046408f807206f41f683e7053e0b8a046c08d00f701ec468408d8072085c00a89350ce200e4079829f00fd01ee00a8a3a80f30944025c2cb07d205dc1714015802a2344341801511a2069411b4003848e076c088800302ce099c023c11707c90096133817e802b005402583e1004a09d403c80471232132c03d88a30cee04440ed81df011e181a03dc08d070e22ec1748079014e20bc17781a70196011c48c84cb124601ec19c8512811b005403c83e101ce0b9c03c80a7105e011c48c807b0096009413a865d19c613dc18180b51399011e03c807b004a029c00a83e10096126c07082ef070e22ec02388a30cee04440ed808d0c0d011e1748507105e069c06988e90672085433b81e7008e29fc39f87090e2216d4364871f0d3e0b2462c839b038d038603c801507c2039c03c80a7105e034c03d804b004a09d400a83e111d2201419c82150e121c443b18b410cee197467184f7139a114425680d10b5e16d4201806509aa22ec0f8822703b101e603d8025014e20bc00a83e1009616fc1ea80b111d2201404a89230042107c04389190962121c45186bd00f222ec17782e90166038432480ff061e080c0f88695021614f40368473088206fc315406d8a1a01b42018b6108ee1d7c229410b890e27cc0ea84ff0a1a110207fc41f016202cc24387090e22252c3b5876303ba15bc09689a916c207e2070c111048e02de0d981770a7d01ee025802504ea0f54623837b003e0b5c07189cd0b6a19dc032c251059100c606980b6804b029c00a83e1009609fc1d98399078a27341cd893f006201ec32e891900ca13ac274802511760dac07080e7914619dc0b340e1905e0ce444b823105a5009613f8025050a08440a740a7802a0f8402584d7010200bc05084d31232228c45d89230cee107c05380e705de141c51880470a6a16d400240a7802a006613f80e6802b21b400c882f068a029c557801507aa0b1c58280dd8042097200cc0a7155e005426984d70102248c48c80dd11462cfc00c80e105de0e1c0c082e911750066097801881c30374451808107ce19dc12340dd90da029c16384d71232134c4918081155e005447482e70f9e0cdc0c087090e1e0bbc0de896d148a0f9c1cd87bd0f8203f407f83ff049d029e43680a7105e0d1413f804b07660e644e6893f00ca246400a865d006201ec27b82a4814f00540448c670112228c173827f00960ecc1cc89cd127e2464269803100f62b0c491407f85c60fb200ac36310da00541a28c67105e02240c58c46802b21b41ea801509a620bc0538c4700fe2abc163801f01a613dc50c83d6814f0d8c02584230732273432e803100f613a41b5809f0cee01a612882ca802b0d8c02583d5100a248c0348c4700fe09d41bd801f093613dc16b89cd0b6e22b400a88a3014e20bc03280b782462ae2053c1bd087a0f9c15682df014e04d407080dd02d609bc15f406986c6012c2118399139a24fc32e803100f6246427680d706d6186404f876504321c4c35188a314ae10540088ad08097012c22184390cb61964177806909ae0554040406990ca22ec174804b0cb213dc32d82ef08460da42218439016223a4402882f019602dc48c8155068621b41f080951246121c2588ab9083e27cc53f88a30eb61d9429a871f0ece1c4c36f811115460c3c08d82030cca05840348360816f20bc43288bb05d2012c32c84f70cb60bbc21183690a9202d60d380cb0846110c1a1847910da0f8426589230cee02d459783391146076c08885f30a6a326c3be855a816b248c07780fb1146091c088833103be095c154404b8216273402581791231012e08589cd009619dc2a0404b8096228c08589cd016a219445d836b05d2035c0ed811119c6196429a827f09ee050c05b8ac30e7e248c3bf84d3105e069c23c855a816f126c05b886d155e0d140c0882f09a6248a05bc3e1005e0c7c046c1ef098a26ca025c10b139a02d443288bb0096338c32c827f09ee050c023c36b05d2035c4748805011a2b0c5dc89230e121c4438784d30e3e1b3c34f8763105e069c02380b71632325c03580690c4a071c18c81bb069607c435c408d86260ce4633882f07c2134c15d89230a6a107c518404b809619dc1ce404b84fe219445d83ab0c9202d41b582e901ae111c47488050cee09045dc87090e221c7c4f8895d011a0bcc131853101da080c02584090d25090619c8237810220ba085c2370cee196c08584131232035c12088a305ce08dc1b1827f0cb213ac27482bb059600141f0839b155e319c44b818101de10dc26389228483090408884e90cb1090633b82378392196211ac171022108a61ab83f5042d088e0e083ec81d30d5c0da81c105c603a210bc3e507ce0b440bf420f83962fca105c2db0059079613a815483c7031c00241e184260cb20b2c2af02c901ee32d865d19c60ecc0be89cc80570a4c147802b00f5076e12382c883770e9c2548c2b0801066e0b782ca8313135c48e416d848e0faa0b2c26906b1055e4a5878d17f5051638b8797046d0466203845e805b0a7c14a802c8223091c165410d840a035c516837b1389042e177817d0cc103e60de83ec816b0bbc16b8660810b0bdc1c3835a803f27dc00f408383fe27b44d64073883e10b200dc5f30bf6084c16440138026006c0438a0f003f004c00d80870cee)) (q (ReplayFast.packedGroup 6 0xb64005865d03c6029632d8ce30149015601b800b01620e1c1ec800d05de027c2dc870912da2da4387895f0e221b3c3b38205019605c429a819b016e02a418081430cb2021c2df88ff193201543e540b7819603aa052c5b5073d026e4328ce3073d01e62118300802b338c180400b801a00dc0058015010e247404a892700f2046c01783e118be20ca03cc079012a249c043891d114e02940748095124e021c48e880d01e6039c1f3809f06c6020404d8832814b0b541f581c5092501e604a8927010e24744068247114e020412a8832802b002c01b800d002a01e2049c3e707ca06e4099407982220b2c128802d013e083c323836d00f2024c04a85cb010e31ac6408137039e00e2049c0950102172c070407984a200b41078079061a0294016809501d901e6052802d041e0254043803900f2024c48a40a584a2027c1b6802d041e025404380a50102310c415882919f6206a052c0390b620f8200ac00b006e05dc20e80a5002a05b2052c119001602dc01b40558c7e03ec54980a5097612fc02a84270c4a12a40948584824f0d7417f8150823304640068127025604de0438093190104ae01b8251013e049c0068119025601e6128809f010e03c444e8079040a21f452e412b82de021c0788914824f00dc128809f0c8e00b408c816f00160034093820f06c600e46358339010e22742e581ce824f00dc016811902de002c00680ed824e094404f8647005a072c1cd808706da172c107803907b203b40e787170f962272093c89f010e24541078407096a00e208cc177001600dc093800d001600dc0bb812b023217640b7813701020386415881b010e20a407083e0826f00dc0058251013e04640068081010e03c4414412b848e005429f4119801a00dc0bb8119024f06cc29f411982ee1074217809f005a083c01c808110421f440438119105103b61b68647128e1c843e28273069e195405e813702b213dc0b940bf8b9e07ec0ab89630e461c0c1a6813104c603b2054c2b1059101e61cd825118f21f2a005c087001621c4029c0810aea11b2005c00b00f2003402980bf0152219a05fc0bf0355014e03c800b001a1764102812b0455002e03c8037001a002c438891d03fe035c02988a7048e025410b892704b233dc021405390e200345f4807901ae00dc4198011013e0dac4388337001a134c67d8926801700dc006837f0016049c43388590fda143c06b8247012a085c4348271013e191c4b98053039e2b42093c37f03fe049c1a280cb062202fe388870f0d9e257c1a281ff06fe172c0128c2515622d0c5ad8501012a24543fc8059017e133a093c22b004b07fc2e5812a80170dfc01b800d004a219c3f6850f01ae014c40b8339001604fc434809f02de01a2029c0d70a1e004404f8647134e1f243af878d0341009601b800d024e0cdc189837f0be21c244b680990e1e257c0ff80b10b9631d45588ccf168611340128501013e12044b58b7b08d213640298c0c824f0cdc189800d06fe17c4384896d01321c3c4af81ff05ce00dc2e58c750b062ac40418ccf16862d6c226812b004a04f43128501013e134c093840b099e245429880fd0d6101e6043807880fb099c164407980f2003403e815310e2024c433415380fa01e4006834502a624741be82c719dd054e03e80a797d2003203ec07901b208ac03e80a681b30204236407d806e0034073809f0c8e0ba416385d906fa0814058840707f21e243c987910f1a07f438987070ec61f2466681530caa036424f84fd09061ecc03e83f6829f03c404f4079810e01e2096c0b5114d01e60068037025a01e40a780b51139053e05a8cc880f304b46ac8095006e03cc01c831300f2027c636836d001a23fc0a4839b07d20af40a78cef10cd053e05880d308fe026a0a4c1c308e21c5c43389470be104b601b812d011e02d440d412d806e00e4079800d05ce04b440b883310520cdc2e58079013e0db42038082825b023c01b41238102024208bc22709a902ae055809e81d308140a440e18ae60c5c4de40d183922d3a053c081102d02361d98b4e80f7031435840378102004c01b81a5012100de0ae8012801b029c08b800c802b091c01781b902fe08cc4d9832b05f604440b7810e801b00dc006808d002a24d4058808712320f8428780d700f60254491841f018727cc29a8110806f228c0468015126a201404389190a1e02544918031046d0036436812d011a021c48c8015126a003455785d3006d0036006807b010e246404a8923090e023406b8015126a143c1bf822904e21b4c45d400d8186003448c40c389ae20bc00a88a3011a24d402287110d9e032c633886d00b22a4c074400d9146023400a893506fe319c5dc894b0f921c3c52287110ec61b3c06b850f10da23a455c892309a620bc02c817b01a2030c5ba800d0992184c126402584e201940128078811b029c08b808d0246038201dc18500750236053886d011a04b61a28236811b045c04640ab85ee084c0f0832b01de086c055408d814e0384046812380f6046e079824707d610740bb82ca811b01ec0468aaf10da039c16388bb14261c3c5228081160a20ba070c0e1022f005448740e1914603840538087105e005449a808d06fa24640d288d1100a039c45d809b01d3025449140e781e6094417a83e681c3029c04040b5807203a2053c0150cfa) (ReplayFast.packedGroup 6 0xdac4b6869f010600742514031802e00dc13f8047006200dc00681ff047e310c00b827f0016196c2df83990cba055427482cb0736094404f83d900861c24387896d0e3e257c64c846706d607fc05883370f7a25ac10e80830b06258c206856900ed011e0058017006e09fc32d83990766013432e401980aa011c00c83e110cd011e13f8031848e0d5c088807d008d0066283827f07c21f6442c88170cb631b4018808d10d209f400c82ca80ab09fc035816700a90136026815480ab09fc02a806b8cb60ecc046804d0cb9015613f82d507ca196c12883b30cba0054026c4e905750066128809f0d021182002c037002e022413f803d0016003400281ff003223743fc889d0cb6004419b82e70b7e0ecc0d88015013e032426e84e906d61c2438782cb0106258c38f895f07361014205834f16862d6c09d84d4803307fc06b8507052e2f02002c017006e09fc00c865b167e023432e84e9000a0b2c133829f021201fa01ec017006e003401e804d123a023c0e8404d802e00dc01c800d009a196c1cc83b30cba05f411c8be90f75013600b808f006d00f601b8017007a00d601c803510e100f601c805b006b0b54011401b848e03b200bc00b0142005c00d80350cfa12344194035801a081400584d70b9e352428380d71781006e050803500360d1419b847a8037005c1bd80a1001a0814058801b0016173c163815712c61c0c0988b0304f609dc035806f013e0324174826104c6097c384870f16a629144af833d0b0600f4312804d017e14c40ad822f03061bb403d8688806b00dc00b80a10036002c00684d709a601541c3809f05d200d419b810d113a076c088852b020a077c0b182750cb100d6174837b040a02c40a687090e221c3c3b387630e0a257c51988dd0ff219d42e782c7009a00d42c18b0316b609dc151815b0c4a0ca405f406f806e0e1c0528064809b173c102837b0f9e1c3c4af85830c4a291419e82210b920b1c5c0870905ce055c381827b00d604c4581872312c602fc298839b07520b2c0d4853509f6139a00bc037002e018c04f4017801a002c00d80a101ce03c433e82c70b9e0da411f8205016220cc1a285b902ae1c24387870312da29144af8b5b04f609dc22780af067a0134162825f002e01bc5bd8b4481e3039c050800d006e002c26b8063013e19f416385cf123a03c41838479066e1eb430b88a701f317cc0ed40e7814200dc005800d05de196c32e80a50b7e0c0c0ed8065000a0b2404f8c4707360a7c0168163012e134c07383450e39039e1ec820501621cac4b180830e121c3c5b2896d148a101c414889d009a128a050c0a10016039c2de40f58cfa002a073c01b07c102860068205003600dc00585cf0142039c1bd83e1102e254443384cb10d203d442c824703b604442958aa081cf028401b800d05de039c40b865d014a0c0c0ed806510ce31b40a740e7806e0bbc01182db083a00b40da80ec814300dc073809f04a202841c3843d00ca0f9c1e5813281cf039c00d800b001a0ba41f084d7021a219a073c037001606f417783e70cba0294269829f02c60012070c1dd0f3216ea011c3e507da0704016401b81c200dc005800d0036008c63986450f261bf431b83450b620cf404f821b1916323a011c01b01c200340118c730c8a1e4c38981ab08f5008e01b801b047e038400682ef0cb602942df81db00ca0b241ec8c4701ce1b04636881a8037002c00d80230b7900fe17a85a88047003400d8c730f261c4c01b80e1102e081401180a505de0e1c01f402383b601946368c470e55006e00682050162038401b800b004603e41bd8c730f121e4c4b787130cfa20cc06580eb0622027c1828c8b0036064207ccc730f221d1c031809f0b6219f40758833023e034c23c8c05123a0396265892680c7094417a806505960f9c1f2818f0265008e070803707aa002c00680f90046017c35e803f819603ac04f402398e61e443a383f10162159c3c4896f007e1e4c389876706f6081407281190996040440d889f0042008c20f830f0b76018c54b82eb05da1352080c0b10ace31cc3c4896f007e1e4c389837b040a0b9c4bd830f06720354062882b083e04043ca85bb00c6045a08ccc43105232040a540f9806e0bbc05282c9053e00b420e822281c3038411f8b3e81cb0814283810d0c52238a070c00b001a31cc3c8876301c219f40728a330311039659f803701c20034639878d0f221d1c3c480b1005e028404f83d901d6077406b80c501f200342b3896f007e002c2698675083e19bc08081f3099d03860068037001603842de802f191e039426b8d4881cb02c42b38c730f1225bc01f85cf0cfa23c407284d3124d038601b80e1167d03e626b889c81db0bbc1f340e787360944623828281c306f417783e7041603e205bc5c10b9a15f426d84b30c9a1b82046c3990119024e0b4865b127e023202dc05b0cb627bc32e405599c6196c0f2865c806f002c3418012801700dc0058055016e003404982ef01960e1c04f827f01d60f8205bc1230015024e107802d0125015601b8055022205dc0ed80e1033602042fb80a98656328c1984055810e00dc00580a901020244636800d01c209fc1658055016d038601b8247073602a41b1800b001a021c04a8081012223fc0a480b799922272054c0370152024e04982c8815300dc01681cb07da))) (q (q (ReplayFast.packedGroup 6 0x25bc4a38c370e8e16ec50180b8804f009440b801b90d221642588286801b0254003c025000a007c33e803103ee11e4003811309ae134c0de8063013e311c174800d0626006c40688f1123a249c0138a13061e02f401d8743180a0124121813501de03e45c44027804a121c05887090e22251c3b3803b0ec632dc5b08200801b007c0038063013e134c33e847900620014006880d11e2229c0288926800f009433e8031000a001c0f780331066249c20f84f2800f19f40188005003e00741ea8007007e132c04f8c4705d212740fb82c7068a0f8c01480dd1239001e33e803910660bbc00689f7004e338c00340398cfa0014018801f068a00a437a894700c60014509809e8063007443882ef0cba009c671817d169d001600f80048043009400f825100ca00c4034401f876a19dc02d8025003e19dc05883d50ce200e4005802106f60d0c043801d012a219c3ec885f00ae21a404f841f090e0ba432480ff01660384187804703e2042c4b2853d08ca17540364057802a0e1c4fb802701a100e60128039047e0d1401481f70dea251c0308087123a280c02b8363070501860128345047e229c1d28a5701a606bc48e4039803a21c200fc67700b6007c03080030ce2318a00fc0250cee00e4079801f016a000c33880950749016e338846c80af027c6238b7080670bbc019403b804a107c058876703d62a8c01d8cb680ab18d40124053840e1c241cd8767193602ec25f404d92de0132028c025083e07dc1748337044a32e402582490bd6014402b86f303d6008a027c33105f206b2026c025083e18c464d404781aa011a025c025074e17f45ae401b837a006a01fc025048e00fa023c203008500f629a8068803306dc00c403783ee1ca201ac02d04e20eea018c195056a0d7200ac0150a8100be1bd8bb8805b05fc015400d85de009c006402b84a209c40254013820e004a014c1f717dd000e1358002801300241a940279912000a012c187000500762d58002802f177400140158bc6000a004c57b00070024001400d8cba05f400a400782fa08e2001c0170006021c33c8013000e007448e81b108460272003c0030cf2004c00b800d000e020400e846d068a00940138029045209fc2fc402988da034c04a83e10c1631aa013c34510e201d46364025807203cc05a801f18da205a003c081000619c42368017000619e4009800701e600e4006801f17d2016c438401f85aa0fb2003c0030ce20034236800717d2000c33c8013002e00940e68871011a072400f4025800619e40098017039a21944384007801a027c0038025013e001c053846c800f003420d80030c92003433c8013002e11b406680b106d60ba45b887090e221c3c4b6871f16a61d8c4af802b0bf200b427b8007032e0c7450482a303ae009c014822d0412103c5e64027801a17342e08026800f09fc1ab800710b1009e174836b0006192400b83ab032e0c741518026805b005c0018679053a004a015c017000619e4009836b16e21c3c4af87110d3e0334006819d037205fc0e582e30bf209fc01684f70392050c0b08067005e00ac14685bf011a07a44fc83e0805f000c33c8013002e09fc1598216805b000c33c8013002e0a742fc402994720032013c1d700ed008e07e824a803b19c4001401987960faa00bc0030ce2002404380090032014c0048019002e0d0c06c4019800619c400c8009010d00660068019001200740068017012a02040488c4300460f8443380e911fd008e0068205000619e400985cf13f203ac3c4809f12de21941c3809b149616dc456889e803300340048019003b24744388d270f1225bc1f08003001a292c3854019801a0814173801706f60064170830907c21c3c0cf886680330ce406c4017800619e4009800b81c60bbc32e40098cee000a002c039000a0f9c0da82e307c9001601c829f05c6008a001c0f5001a00140018017006e002c26b8833001207fc00c81a70196016428f8a3d06c60dac15e809f04a20f9200cc005000600dc26b8833001a002c00b8009068a07fc478880d07aa04b4173805900320304067801d124e03ec10f821d12ca1c9401386c70d921b344b68947148a070c4bb8b0507020b34254401d8996001200cc83300b2003427780fb01c9002626b8833016223c4406803510e2069c06582d507c2132c2b38927083e11e400488a7048e0f941b1825905d202cc00c801d09f61424014879f0f2e1e74389878b0e8e010c6588c050a6e07d409480b7023a1354027864b0bea099435d4029883e159c07c8594803b0ba420f85670196069c058801d041207d409486890d561bb407b879f0f2e1e7436f878b016e1d1c0b085810a6e01c200ec56701621a6a00ccb2f07e60c2a004c193028e0d8c2374003802e00dc005800d09ae00a4106842304fe24fc0b480cb00120b94001809303fe0d14235400384fe000c1e2825100f1001600b80370016003401e8005123a006448e85f91065006606b8011013e006443881ff0d02010a00cc36b05d2141c06b88f1101a0b540178a330242028c3b28761009207a410481f50dbe257c12d83e1047a28e42df85cd0b820a44298806702bd00160028017006e09fc01e800b001a02c46218019006220a446e8345034e196c2df8399076606c43dd84f709d20444165889d0736094401682e714b2027c04b87090e22) (ReplayFast.packedGroup 5 0xdec00d846c8003009400f801d000e020400480050162002c006841f001e20843e8881b00aa0cdc1128011013e0004384870f128e25b44b78a45028a02b42cc86f701fa15bc2548965198632b2000c025083e0b9c19b804b0c8e089402a837f016201044e5854301aa03140f68b8700321bdc37986f50e3e25bc3e285bb0b36166430484950001006601284690952008c09c814506461c840a04011804a001c002801f04a200ac138806500d200b40dc82b502e2049c0b2400f804a001400380810012007c00e800b001a0d14065834300b23054007809f04e61c443b1808702e9003e00280cb06fe001c00f802b04e200b40ce816505ca29c2006c025016220ac47087fd113e0d1402282250e121c3c4b68a4513c202b417881d3165a036c0c18cc309521152005c025016221a442c8817083e011407d805280130254003c025003e001c123801d001a002400c800b0222076c0ef8443063e164415c83eb025e0cc2004c025000a003426b8009001619f40018011123a249c04f8619083e0ba41b583410ec20604374824514210036004800b000e19f4002800d0006123402f400d804a20cc493847900b2190c1404009804a002c00f8007048e19f4002801d016221c43ec885f10d2000c23c841f0222076c29a81950be628c404282c110ce027c38984d7102e069c06580b3008e010c0f886950e7600343a1877d001214242ad400d804a1d9c4b78be08017001c012801f048e007408881db064213140274007804a001400f80070016003426b800f06f607dc010889f113a107c0c08a31007a0f62010c025066e089412486f30dea25b43808947013204c4017808b0cea035420f8252801f001c00684d7001619f400280030022229c48e8927013e0cdc1a0400d804a002c003867d000a00741d28003068620843e8882b103611e4028809f070e0082005c025000e19f4002801f003a02c4438886910b2000c20f82e706f6002c40b84d710ce18641a38a310eb60174026400b98da169a003c0250cfa001426984cb1886001c00688331036000c173833700150036012867d003e132c0038005068a0a041a186c70d921b34001896d128e291440688a7123a2784056822508c2060c22a8b2c8017089401b4007804a001426984cb188619f400e881710e21f6442f885910ce31b40d3800305ce141c017837b0e22114453f8a770ec61224256842709a10016012801d000a001c005800d0102003c01383a4801f00940038081001a03cc002801f003a091c0b683cb01520aac007823b021e0be41964027804a0df42e980b1004e07dc02a8895113e206c20f834500521bcc37a86fb0ece)) (q (ReplayFast.packedGroup 3 0x34002837f0016007c00080070102021c621834500b2003c46e8343006a027c174827314e21c44387819d03461b3c3a38a4502da049403982bd16c60452007c02506fe121c287818d0da602ac3ad400d800a0dfc005801f0002001c040808718860254189882b11c224541a2834300b2143c06f803508a21b2404f817b024a1b4c09f81030912170c2e881988017007c0008007046a00740058871002a04445a780c7002e1962005c025003e00740038001010e219c04a8869083e02040028c430162002628780c2800300940038081000a0074004800108da0e940018343004a001400e8009000e020400083a50006) (ReplayFast.packedGroup 1 0x4c00280070102021c005800108da0d0c0018c628003009400f8001000a001c0408087188602c4006841f001e0024414400f804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h36 h56 h58 h64 h90 h92 h100 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,Z1712,Z2847⟩,⟨⟨(R u7 Z315 7),Z4007,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1106,(R (R Z2058 u100 100) u120 120),(R u64 Z3280 64)⟩,⟨⟨Z514,Z4118,Z514,Z514⟩,(R Z1282 u90 90),Z2339,Z3528⟩,⟨(R u7 Z716 7),Z1524,(R (R Z2562 u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1791,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),Z2126,Z3338⟩,⟨⟨Z563,Z4140,Z563,Z563⟩,Z1365,Z2368,Z3591⟩,⟨Z765,Z1556,(R u116 Z2627 116),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,(R u101 Z1899 101),(R Z3024 u60 60)⟩,⟨⟨(R u26 Z443 26),Z4064,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u56 Z1189 56),(R u108 Z2197 108),Z3424⟩,⟨(R Z621 u5 5),(R u26 Z1405 26),Z2406,Z3651⟩,⟨Z798,Z1589,(R u56 Z2754 56),Z3866⟩⟩,⟨⟨⟨Z181,Z3986,Z181,Z181⟩,Z1028,Z1957,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,(R Z1233 u120 120),(R u37 Z2285 37),Z3463⟩,⟨Z678,(R Z1499 u125 125),(R u108 Z2474 108),Z3712⟩,⟨(R u65 Z849 65),Z1635,Z2788,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z884 26),(R u36 Z1727 36),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1117,(R u57 Z2070 57),Z3319⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,(R (R u26 Z1310 26) u58 58),Z2344,Z3563⟩,⟨Z728,Z1534,(R (R Z2567 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,(R u36 Z1831 36),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),Z3372⟩,⟨⟨(R Z572 u44 44),Z4146,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1388 u92 92),Z2372,Z3609⟩,⟨Z775,Z1565,(R u124 (R u116 Z2682 116) 124),Z3826⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R Z992 u52 52),(R u37 Z1906 37),(R u57 Z3118 57)⟩,⟨⟨Z451,Z4069,Z451,Z451⟩,(R u56 Z1197 56),(R u108 Z2250 108),Z3433⟩,⟨Z631,Z1447,Z2418,Z3658⟩,⟨Z803,Z1594,Z2760,Z3876⟩⟩,⟨⟨⟨Z261,Z3991,Z261,Z261⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z490 u90 90),Z4091,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2304 101),Z3479⟩,⟨Z683,(R u26 Z1505 26),(R u57 Z2493 57),Z3718⟩,⟨Z864,(R Z1656 u128 128),Z2799,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,Z1737,(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨(R u71 Z331 71),Z4034,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u121 Z2093 121),Z3324⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,(R (R u26 Z1314 26) u58 58),Z2351,Z3569⟩,⟨(R u71 Z742 71),Z1541,Z2594,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z398 1),Z4054,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u108 Z2156 108),Z3385⟩,⟨⟨(R u108 Z581 108),Z4152,(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R Z1392 u92 92) u123 123),Z2376,Z3615⟩,⟨Z782,Z1580,(R u37 Z2719 37),Z3832⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3975,(R u36 Z157 36),(R u36 Z157 36)⟩,Z999,(R u37 Z1913 37),(R u64 Z3161 64)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,Z1210,(R u108 Z2256 108),Z3439⟩,⟨(R Z647 u69 69),Z1472,Z2430,Z3665⟩,⟨Z810,Z1600,(R u56 Z2767 56),Z3895⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3997,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z494,Z4099,Z494,Z494⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3505⟩,⟨Z700,Z1510,(R u121 Z2519 121),Z3724⟩,⟨(R u26 Z869 26),(R u37 (R u1 Z1666 1) 37),(R Z2805 u120 120),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3941,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z916 u90 90),(R Z1759 u100 100),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z335 7),Z4039,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,Z2112,Z3333⟩,⟨⟨Z549,Z4134,Z549,Z549⟩,Z1358,Z2361,Z3577⟩,⟨(R u71 Z749 71),(R Z1551 u90 90),(R Z2618 u52 52),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u101 Z1892 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z427 65),Z4058,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1174 71),(R Z2191 u44 44),Z3401⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,(R u26 Z1397 26),Z2388,Z3635⟩,⟨Z794,Z1584,(R u101 Z2738 101),Z3840⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3982,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u116 Z1009 116),(R u101 Z1934 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u26 Z460 26),Z4081,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1222,(R u124 (R u108 Z2268 108) 124),Z3451⟩,⟨Z659,(R Z1495 u125 125),(R u64 Z2451 64),Z3674⟩,⟨Z833,(R u64 Z1615 64),Z2771,Z3899⟩⟩,⟨⟨⟨Z293,Z4002,Z293,Z293⟩,Z1100,(R u56 (R u36 Z2028 36) 56),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z500,Z4114,Z500,Z500⟩,(R u121 Z1276 121),Z2330,Z3512⟩,⟨Z704,Z1514,Z2537,Z3756⟩,⟨Z876,(R u101 (R u65 Z1692 65) 101),(R u56 Z2810 56),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z881 26),(R u36 Z1723 36),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1107,(R (R Z2060 u100 100) u120 120),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u26 Z1291 26),Z2340,Z3530⟩,⟨(R u7 Z722 7),Z1528,(R (R Z2563 u52 52) u58 58),Z3762⟩⟩,⟨⟨⟨Z61,Z3947,Z61,Z61⟩,Z924,(R Z1813 u100 100),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4044,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),Z2135,Z3339⟩,⟨⟨(R Z569 u44 44),Z4141,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1367,Z2369,Z3593⟩,⟨Z769,Z1558,(R Z2646 u123 123),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z978,(R u101 Z1901 101),(R u57 Z3110 57)⟩,⟨⟨Z444,Z4065,Z444,Z444⟩,Z1193,(R u108 Z2200 108),Z3427⟩,⟨(R Z625 u5 5),(R u26 Z1406 26),Z2408,Z3652⟩,⟨Z799,Z1590,(R u56 Z2755 56),Z3868⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z3211⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,(R Z1234 u120 120),(R u37 Z2290 37),Z3469⟩,⟨Z679,Z1500,(R Z2485 u128 128),Z3713⟩,⟨(R u65 Z851 65),(R Z1653 u92 92),Z2796,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z891,(R u36 Z1728 36),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u57 Z2074 57),Z3321⟩,⟨⟨Z535,Z4123,Z535,Z535⟩,(R (R u26 Z1311 26) u58 58),Z2346,Z3564⟩,⟨(R u71 Z736 71),Z1535,(R u116 Z2568 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z938,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R Z2142 u58 58),Z3375⟩,⟨⟨(R u108 Z576 108),Z4147,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z1389 u92 92) u123 123),Z2373,Z3610⟩,⟨Z776,Z1566,(R u124 (R u116 Z2688 116) 124),Z3827⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3972,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z994 u52 52),(R u37 Z1907 37),(R u57 Z3123 57)⟩,⟨⟨(R u26 Z452 26),Z4070,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1200 56),(R u124 (R u108 Z2252 108) 124),Z3434⟩,⟨Z635,Z1461,Z2420,Z3660⟩,⟨Z804,Z1595,(R u56 Z2764 56),Z3877⟩⟩,⟨⟨⟨Z264,Z3992,Z264,Z264⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z491 u90 90),Z4092,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2307 101),Z3483⟩,⟨Z685,(R u26 Z1506 26),(R u57 Z2497 57),Z3719⟩,⟨Z865,(R (R Z1657 u92 92) u128 128),(R Z2800 u120 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,Z906,Z1756,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨(R u71 Z332 71),Z4035,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,(R u121 Z2096 121),Z3325⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,Z1341,Z2353,Z3570⟩,⟨(R u71 Z745 71),Z1542,Z2613,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z410,Z4055,Z410,Z410⟩,(R u71 Z1169 71),(R Z2168 u122 122),Z3386⟩,⟨⟨(R u108 Z585 108),Z4153,(R u108 Z585 108),(R u108 Z585 108)⟩,(R Z1393 u123 123),Z2377,Z3616⟩,⟨Z785,Z1581,Z2722,Z3833⟩⟩,⟨⟨⟨Z158,Z3978,Z158,Z158⟩,(R u116 Z1000 116),Z1931,(R u64 Z3162 64)⟩,⟨⟨(R u26 Z456 26),Z4074,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1213,(R u124 (R u108 Z2259 108) 124),Z3443⟩,⟨(R Z651 u69 69),Z1484,Z2435,Z3666⟩,⟨(R u1 Z814 1),Z1604,(R u56 Z2768 56),Z3896⟩⟩,⟨⟨⟨Z285,Z3998,Z285,Z285⟩,(R Z1075 u69 69),Z2011,(R u64 Z3267 64)⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,(R u57 Z1253 57),(R u101 Z2320 101),Z3508⟩,⟨Z701,(R u26 Z1511 26),(R u121 Z2525 121),Z3733⟩,⟨Z871,(R u37 (R u1 Z1672 1) 37),Z2806,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R Z1761 u100 100),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),Z2117,Z3335⟩,⟨⟨Z552,Z4135,Z552,Z552⟩,Z1361,Z2362,Z3578⟩,⟨(R u71 Z751 71),Z1553,(R Z2619 u52 52),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u101 Z1895 101),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z431 65),Z4059,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1175 71),(R Z2193 u44 44),Z3408⟩,⟨⟨Z605,Z4161,Z605,Z605⟩,Z1399,Z2389,Z3641⟩,⟨Z795,Z1585,(R u101 Z2742 101),Z3854⟩⟩,⟨⟨⟨Z162,Z3983,Z162,Z162⟩,(R Z1017 u92 92),(R u101 Z1939 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,Z1225,(R u108 (R Z2271 u100 100) 108),Z3454⟩,⟨Z673,(R Z1496 u125 125),(R Z2457 u44 44),Z3707⟩,⟨(R u65 Z840 65),(R u64 Z1616 64),Z2772,Z3900⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4003,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,(R u36 Z2029 36),(R u64 Z3274 64)⟩,⟨⟨Z503,Z4115,Z503,Z503⟩,(R u121 Z1277 121),Z2333,Z3514⟩,⟨(R u7 Z710 7),(R u26 Z1517 26),Z2541,Z3757⟩,⟨Z877,(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z882 26),(R u36 Z1724 36),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z319 71),Z4009,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,Z2064,Z3317⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,(R u26 Z1300 26),Z2341,Z3531⟩,⟨(R u7 Z723 7),Z1529,(R (R Z2565 u52 52) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R Z1814 u100 100),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨⟨(R Z570 u44 44),Z4142,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1378,Z2370,Z3601⟩,⟨Z770,Z1559,(R u124 (R u116 Z2675 116) 124),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57)⟩,⟨⟨(R u26 Z446 26),Z4066,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1194,(R u108 Z2203 108),Z3430⟩,⟨Z628,(R u26 Z1408 26),Z2411,Z3653⟩,⟨Z800,Z1591,(R u56 Z2757 56),Z3874⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3989,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1038,(R u37 (R u7 Z1971 7) 37),(R u64 Z3221 64)⟩,⟨⟨(R Z487 u90 90),Z4089,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1235,(R u37 Z2291 37),Z3472⟩,⟨Z680,(R u26 Z1501 26),Z2488,Z3715⟩,⟨(R u65 Z853 65),(R (R Z1654 u92 92) u128 128),Z2797,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z894,Z1729,(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R u71 Z328 71),Z4015,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,(R u57 Z2076 57),Z3322⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,(R (R u26 Z1312 26) u58 58),Z2347,Z3566⟩,⟨(R u71 Z739 71),Z1536,(R u116 Z2580 116),Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2942 121)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,(R u71 Z1163 71),(R (R Z2143 u44 44) u58 58),Z3382⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,(R (R Z1390 u92 92) u123 123),Z2374,Z3613⟩,⟨Z777,Z1577,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3828⟩⟩,⟨⟨⟨Z155,Z3973,Z155,Z155⟩,(R Z995 u52 52),(R u37 Z1910 37),(R u57 Z3124 57)⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,(R u56 Z1201 56),(R u108 Z2253 108),Z3436⟩,⟨Z637,Z1469,Z2424,Z3661⟩,⟨Z806,Z1597,(R u56 Z2765 56),Z3879⟩⟩,⟨⟨⟨Z267,Z3993,Z267,Z267⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z492 u90 90),Z4093,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3500⟩,⟨Z698,(R u26 Z1507 26),(R u57 Z2499 57),Z3721⟩,⟨(R u26 Z866 26),(R (R Z1658 u92 92) u128 128),(R Z2801 u120 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,Z1757,(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4036,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R u121 Z2102 121),Z3327⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,Z1344,Z2358,Z3572⟩,⟨(R u71 Z746 71),Z1546,(R Z2615 u52 52),Z3784⟩⟩,⟨⟨⟨Z87,Z3959,Z87,Z87⟩,Z952,(R u101 Z1889 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z418 65),Z4056,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2170,Z3388⟩,⟨⟨(R Z593 u92 92),Z4156,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1395 26),Z2382,Z3618⟩,⟨Z787,Z1582,(R u101 Z2729 101),Z3835⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3979,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1002,(R u101 Z1932 101),(R Z3183 u58 58)⟩,⟨⟨(R u26 Z457 26),Z4077,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1219,(R u124 (R u108 Z2261 108) 124),Z3445⟩,⟨Z652,Z1487,Z2437,Z3668⟩,⟨(R u1 Z817 1),Z1606,(R u56 Z2769 56),Z3897⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z1076,(R u36 Z2022 36),(R u64 Z3268 64)⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,(R u57 Z1254 57),(R Z2325 u125 125),Z3509⟩,⟨Z702,(R u26 Z1512 26),(R u121 Z2529 121),Z3746⟩,⟨(R u26 Z873 26),(R u37 (R u1 Z1677 1) 37),(R u56 Z2807 56),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3944,(R u1 Z42 1),(R u1 Z42 1)⟩,Z919,(R Z1762 u100 100),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z342 7),Z4041,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),Z2122,Z3336⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,Z1363,Z2365,Z3579⟩,⟨Z758,Z1554,(R u116 Z2624 116),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 Z1896 101),(R u57 Z3014 57)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,Z1182,(R Z2194 u44 44),Z3410⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,Z1400,Z2394,Z3644⟩,⟨Z796,Z1586,(R Z2748 u125 125),Z3855⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,Z1023,(R u101 Z1940 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z467,Z4085,Z467,Z467⟩,(R Z1230 u120 120),Z2276,Z3456⟩,⟨Z675,(R Z1497 u125 125),(R u108 Z2462 108),Z3708⟩,⟨(R u65 Z843 65),Z1627,Z2784,Z3901⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4004,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1103,(R u56 (R u36 Z2030 36) 56),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,(R u121 Z1279 121),Z2335,Z3515⟩,⟨(R u7 Z713 7),(R u26 Z1518 26),Z2548,Z3758⟩,⟨(R u26 Z878 26),(R u101 (R u65 Z1703 65) 101),(R u56 Z2813 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u36 Z1726 36),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1115,(R u57 Z2067 57),Z3318⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,(R u26 Z1302 26),Z2342,Z3534⟩,⟨(R u7 Z725 7),Z1530,(R Z2566 u58 58),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u36 Z1822 36),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),Z4048,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),(R (R Z2140 u44 44) u58 58),Z3352⟩,⟨⟨(R Z571 u44 44),Z4145,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1384,Z2371,Z3608⟩,⟨Z771,Z1564,(R u116 Z2677 116),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z987,Z1905,(R u57 Z3112 57)⟩,⟨⟨(R u26 Z450 26),Z4068,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u56 Z1195 56),(R Z2222 u123 123),Z3432⟩,⟨Z629,Z1411,Z2414,Z3656⟩,⟨Z801,Z1592,Z2758,Z3875⟩⟩,⟨⟨⟨Z247,Z3990,Z247,Z247⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z489 u90 90),Z4090,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),Z2299,Z3477⟩,⟨Z682,Z1503,(R u57 Z2490 57),Z3716⟩,⟨Z859,(R (R Z1655 u92 92) u128 128),Z2798,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1732,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u71 Z330 71),Z4016,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,(R u57 Z2080 57),Z3323⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R (R u26 Z1313 26) u58 58),Z2348,Z3568⟩,⟨(R u71 Z740 71),Z1540,(R Z2592 u122 122),Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R u108 Z2144 108),Z3384⟩,⟨⟨(R u108 Z579 108),Z4151,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R Z1391 u92 92) u123 123),Z2375,Z3614⟩,⟨Z779,Z1579,Z2700,Z3830⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3974,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z996 u52 52),(R u37 Z1912 37),Z3158⟩,⟨⟨(R u26 Z454 26),Z4072,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1209,(R u124 (R u108 Z2255 108) 124),Z3437⟩,⟨Z644,Z1470,Z2427,Z3663⟩,⟨Z807,Z1598,(R u56 Z2766 56),Z3881⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3994,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3501⟩,⟨Z699,Z1508,(R u57 Z2503 57),Z3722⟩,⟨Z868,Z1659,(R Z2802 u120 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3940,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z912 u90 90),Z1758,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z334,Z4037,Z334,Z334⟩,Z1128,(R u121 Z2106 121),Z3328⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,Z1349,Z2359,Z3574⟩,⟨(R u71 Z748 71),(R Z1547 u90 90),(R Z2616 u52 52),Z3786⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z958,(R u101 Z1891 101),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z424 65),Z4057,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),Z2189,Z3390⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u26 Z1396 26),Z2383,Z3620⟩,⟨Z790,Z1583,(R u101 Z2736 101),Z3839⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3980,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u116 Z1003 116),(R u101 Z1933 101),Z3204⟩,⟨⟨(R u26 Z459 26),Z4078,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1220,(R u124 (R u108 Z2265 108) 124),Z3446⟩,⟨Z656,Z1490,Z2439,Z3670⟩,⟨(R u1 Z823 1),(R u64 Z1610 64),Z2770,Z3898⟩⟩,⟨⟨⟨Z290,Z4001,Z290,Z290⟩,Z1098,(R u56 (R u36 Z2023 36) 56),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,(R u121 Z1274 121),Z2329,Z3510⟩,⟨Z703,(R u26 Z1513 26),(R u121 Z2532 121),Z3752⟩,⟨(R u26 Z875 26),(R u37 (R u1 Z1678 1) 37),(R u56 Z2808 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3945,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u36 Z1773 36),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),Z4042,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1137 7),Z2124,Z3337⟩,⟨⟨Z560,Z4139,Z560,Z560⟩,Z1364,Z2367,Z3589⟩,⟨Z764,Z1555,(R u116 Z2626 116),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u101 Z1898 101),(R u57 Z3015 57)⟩,⟨⟨Z441,Z4063,Z441,Z441⟩,Z1183,(R Z2195 u44 44),Z3412⟩,⟨Z615,Z1402,Z2401,Z3647⟩,⟨Z797,Z1588,Z2753,Z3861⟩⟩,⟨⟨⟨Z179,Z3985,Z179,Z179⟩,Z1025,(R u101 Z1941 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R Z1231 u120 120),(R u37 Z2278 37),Z3458⟩,⟨Z677,(R Z1498 u125 125),(R u108 Z2468 108),Z3710⟩,⟨(R u65 Z847 65),Z1634,Z2786,Z3902⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4006,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1105,Z2052,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u121 Z1280 121),Z2336,Z3524⟩,⟨(R u7 Z714 7),(R u26 Z1519 26),Z2560,Z3759⟩,⟨(R u26 Z879 26),(R u101 (R u65 Z1704 65) 101),Z2843,Z3924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
