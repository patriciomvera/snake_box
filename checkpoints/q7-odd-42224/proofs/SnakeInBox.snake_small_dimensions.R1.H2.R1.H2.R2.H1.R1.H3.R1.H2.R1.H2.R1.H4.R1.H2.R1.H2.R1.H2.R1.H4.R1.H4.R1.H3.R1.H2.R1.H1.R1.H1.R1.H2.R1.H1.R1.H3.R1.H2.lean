import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2479468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 6644129827) (lf 9371810785588483047582) (lf 1013431976714698912)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 128105521160329) (lf 5167947789) (lf 15638257833)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 26941055115281) (lf 4353854988144777773078) (lf 62129856897071)) (node (lf 14832345237) (lf 101717107875993) (lf 105181121531399715726917660) (lf 1108019663920054450))) (node (node (node (lf 2483200005) (lf 3326223) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 1613893) (lf 1053968771944571042)) (node (node (lf 14027202705) (lf 3244399) (lf 14027202705) (lf 14027202705)) (lf 837765199746654370) (lf 1513262256791060496) (lf 15906726115)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 6510288983) (lf 140203773485231)) (node (lf 12819112095) (lf 12953542813) (lf 139103053652125) (lf 17114783975))) (node (node (node (lf 1188963496839159812) (lf 3326245) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 56628003282983) (lf 21878325319) (lf 61029808365639)) (node (node (lf 15944596496403) (lf 102265050841116) (lf 15944596496403) (lf 15944596496403)) (lf 11879686315) (lf 12470404365078758055954) (lf 68727060930605)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 15101272217) (lf 508966138500743216)) (node (lf 35736342732825) (lf 69823350956091) (lf 123710025195735) (lf 2072701))) (node (node (node (lf 9887797121270329483268) (lf 3293509) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035923583082487970) (lf 1044953874766004360) (lf 1908841)) (node (node (lf 702645114753925252) (lf 123156845821996) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040468655) (lf 414379549934518292) (lf 132507057823949)) (node (lf 981886983952621714) (lf 531454995955236886) (lf 68725987057755) (lf 1007699)) (node (lf 88521223381137) (lf 106115691405495) (lf 53332689952801) (lf 572024230268092478)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (lf 12013838499) (lf 4362584112) (lf 6913040483)) (node (node (lf 3288473609) (lf 3178845) (lf 3288473609) (lf 3288473609)) (lf 8560118005452542083208) (lf 14832771277) (lf 16175145129)) (node (node (lf 118209782161559) (lf 117660227125306) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672337) (lf 135804653068487) (lf 69826438324271)) (node (lf 2214846487) (lf 101717040758936) (lf 139103053766869) (lf 138554908639444))) (node (node (node (lf 10000343173) (lf 3227927) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 1459221259950268420) (lf 486445941139456068)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 132506252353741) (lf 1071986469458690218)) (node (node (lf 396334361072533512) (lf 138552693194836) (lf 396334361072533512) (lf 396334361072533512)) (lf 106114751766673) (lf 53332287332377) (lf 1144046262788374702)) (node (lf 14966579355) (lf 16980074653) (lf 1826911) (lf 16577781943))) (node (node (node (lf 92919001325701) (lf 3326247) (lf 92919001325701) (lf 92919001325701)) (lf 10846928735012546469922) (lf 14564253893) (lf 4353900032388126785574)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 14698602707) (lf 59930162339885)) (node (node (lf 10404224882845128286226) (lf 139654083887216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388643) (lf 6241869907) (lf 132507192074417)) (node (lf 53330676293661) (lf 69823350956079) (lf 123710025162911) (lf 8389607516))) (node (node (node (lf 112710479126669) (lf 3260743) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 181426532859980) (lf 7584161895)) (node (node (lf 30238247673875) (lf 1490998) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 119311307415701) (lf 132507057627309)) (node (lf 51129237069845) (lf 105015642841239) (lf 68725718605853) (lf 679987)) (node (lf 123705863938193) (lf 140200686117047) (lf 436900847076180000) (lf 140204243271902)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 4362469408) (lf 6913024035)) (node (node (lf 5436219409) (lf 3244383) (lf 5436219409) (lf 5436219409)) (lf 32438747504683) (lf 13758931085) (lf 7315742819)) (node (node (lf 819742003801809042) (lf 138550948364346) (lf 819742003801809042) (lf 819742003801809042)) (lf 62126769446929) (lf 9076798002144061571222) (lf 13503584176538450182190)) (node (lf 4228112411) (lf 549473243359494186) (lf 139103322218709) (lf 974935))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 15369674949) (lf 125909316706469)) (node (node (lf 10403094675) (lf 1245208) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 16174948497) (lf 62129722712109)) (node (node (lf 119307817394327) (lf 131955757547606) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 14564384981) (lf 62129856946225)) (node (lf 1318945) (lf 16979959965) (lf 69825498701911) (lf 8389615723))) (node (node (node (lf 10268844169) (lf 3326257) (lf 10268844169) (lf 10268844169)) (lf 127004935774371) (lf 14027366537) (lf 135805726941383)) (node (node (lf 10182981046450943836164) (lf 102265856147496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7449468971) (lf 1744981) (lf 110016824868412175078228012)) (node (lf 102814874558611) (lf 837769598262853778) (lf 4501428942933745877018) (lf 1085498367919390896)) (node (lf 53330676293649) (lf 69823216705591) (lf 140202699612319) (lf 16980484317))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 15705260236) (lf 62129454227497)) (node (node (lf 47832447000599) (lf 1753174) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 9003002018649834406036) (lf 139104127393965)) (node (lf 414348759850500116) (lf 7010591510958326464662) (lf 68725987057741) (lf 2007251)) (node (lf 123708011454617) (lf 105015911309471) (lf 123710025212121) (lf 1148553160883421374)))) (node (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 12953526449) (lf 15369789603)) (node (node (lf 11879456905) (lf 3195235) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 1712209) (lf 7449960491)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 1777753) (lf 140203907735783)) (node (lf 6375858207) (lf 4501284809600976371738) (lf 139103322218653) (lf 8523800631))) (node (node (node (lf 7231862348606289805445) (lf 3277089) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 25841275035683) (lf 125908377182341) (lf 9003056068993060733092)) (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (lf 3984712917445207425036) (lf 5839167571) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8855234388183685070992) (lf 14564384921) (lf 508967238281003056)) (node (lf 35736342749209) (lf 1564735) (lf 69825364418591) (lf 8523833435))) (node (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (lf 100617059360931) (lf 972891882010476680) (lf 8781695141208057757862)) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (lf 4058562945784431853606) (lf 414379549934633028) (lf 139104127639781)) (node (lf 120409073868947) (lf 34638307581975) (lf 14967070875) (lf 974947)) (node (lf 123705863954589) (lf 69823216672799) (lf 1144037465621446814) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 7315529805) (lf 15638257893)) (node (node (lf 10256632915856673923090) (lf 1966192) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737416622121) (lf 1761367) (lf 1957999)) (node (lf 10537361557) (lf 9076653869361651826838) (lf 51132995575837) (lf 2023603)) (node (lf 2617548835) (lf 140200551833775) (lf 123709890961617) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (lf 3615787041520735256611) (lf 1581121) (lf 1013431976446263456)) (node (node (lf 1140957193) (lf 3227987) (lf 1140957193) (lf 1140957193)) (lf 6789194545579406164104) (lf 7315628109) (lf 16175145189)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672361) (lf 4353827965996922093590) (lf 69826572574767)) (node (lf 8117288054694580748428) (lf 106115288604825) (lf 123709890978005) (lf 16980549861))) (node (node (node (lf 4630683653) (lf 3195157) (lf 4630683653) (lf 4630683653)) (lf 10773348923200854310916) (lf 55531042086981) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 1513271052884082704) (lf 16040943843)) (node (node (lf 396334361072549908) (lf 125358553464916) (lf 396334361072549908) (lf 396334361072549908)) (lf 106114751766697) (lf 53332287348761) (lf 140203773452463)) (node (lf 14966595743) (lf 16980123835) (lf 8265136760400524181660) (lf 17114783959))) (node (node (node (lf 1188972292932182020) (lf 3211559) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56628540153895) (lf 15503909063) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 11611234445) (lf 14430150867) (lf 62129722466349)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 3959840803) (lf 1008925627905638552) (lf 132507192107241)) (node (lf 53328528777241) (lf 35738356211759) (lf 140202833862875) (lf 68727732019293))) (node (node (node (lf 86321394720901) (lf 3342661) (lf 86321394720901) (lf 86321394720901)) (lf 1035927981531652258) (lf 745549) (lf 62129454243941)) (node (node (lf 954846693886673028) (lf 126455380754476) (lf 954846693886673028) (lf 954846693886673028)) (lf 11745452199) (lf 119311307530437) (lf 132507057823917)) (node (lf 1286173) (lf 531458844581478422) (lf 53332555816989) (lf 1007667)) (node (lf 106113677893785) (lf 140200686117051) (lf 53332555735073) (lf 572022031244836926)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (lf 11476983971) (lf 4362584096) (lf 7181475939)) (node (node (lf 5435957257) (lf 3277149) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123400) (lf 15906513101) (lf 1080992019110461608)) (node (node (lf 100615985488019) (lf 123157785346106) (lf 100615985488019) (lf 100615985488019)) (lf 35737416572945) (lf 122609976533143) (lf 69826438291503)) (node (lf 4228128799) (lf 105565532782744) (lf 121510733455517) (lf 2023543))) (node (node (node (lf 11074084997) (lf 3277079) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 14295867589) (lf 486445941139456036)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 59926672416811) (lf 132505178579089) (lf 1941613)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607917) (lf 5973385241) (lf 1144045712696983726)) (node (lf 12819095703) (lf 12953428125) (lf 53332690034775) (lf 16577650871))) (node (node (node (lf 10268778629) (lf 3309867) (lf 10268778629) (lf 10268778629)) (lf 10847144907794660253730) (lf 13356277897) (lf 4353927054535982366758)) (node (node (lf 46730922074117) (lf 138548935098396) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 14430134419) (lf 68726792233005)) (node (lf 10404368998033204142098) (lf 12282388627) (lf 8255152219) (lf 1085498367919587536)) (node (lf 35736342700049) (lf 69823350956063) (lf 140202833862815) (lf 68727664902236))) (node (node (node (lf 112711552868493) (lf 3293511) (lf 112711552868493) (lf 112711552868493)) (lf 468396903785332744) (lf 1794253) (lf 62129454243881)) (node (node (lf 47830433718291) (lf 1523770) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 121510330671253) (lf 139104127590605)) (node (lf 18143888187405) (lf 100617327796375) (lf 53332555767885) (lf 549504032302579762)) (node (lf 123708011454621) (lf 140200686117039) (lf 436900847076114464) (lf 140204243271870)))) (node (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 12953575609) (lf 13060772241828668530722)) (node (node (lf 10805715085) (lf 3277151) (lf 10805715085) (lf 10805715085)) (lf 58827026571307) (lf 15906611405) (lf 7315742763)) (node (node (lf 963857191877664914) (lf 139650460008506) (lf 963857191877664914) (lf 963857191877664914)) (lf 91880723694654925561987088) (lf 9076770979996205891734) (lf 132507192090855)) (node (lf 6375596059) (lf 549473243359494170) (lf 123709890928797) (lf 974903))) (node (node (node (lf 11074183301) (lf 3326235) (lf 11074183301) (lf 11074183301)) (lf 774711505958748292) (lf 14295801989) (lf 9003074085041039229124)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (lf 59926672416781) (lf 132506252353681) (lf 68726792478821)) (node (node (lf 101715631349909) (lf 138552827412566) (lf 101715631349909) (lf 101715631349909)) (lf 132503030800529) (lf 119311441764505) (lf 62129856716849)) (node (lf 18144022470681) (lf 105565599924380) (lf 53332690001951) (lf 8389615707))) (node (node (node (lf 11342585993) (lf 3211583) (lf 11342585993) (lf 11342585993)) (lf 100617059377319) (lf 14564237449) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 51132995625029) (lf 132507057873125)) (node (lf 120409073885339) (lf 1499191) (lf 14967087323) (lf 1085498367650955440)) (node (lf 87046200935750735069642768) (lf 69823216705583) (lf 140202699579551) (lf 139104597410012))) (node (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (lf 92919941079177) (lf 1679437) (lf 7047258153)) (node (node (lf 30238650327059) (lf 1835104) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 9002984002601856041108) (lf 9298240007368016167084)) (node (lf 414348759850500108) (lf 9076653869361651925158) (lf 53332555702301) (lf 2007219)) (node (lf 123708011454609) (lf 140200551866551) (lf 123710025212113) (lf 1148553160883421374)))) (node (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (lf 24741763391493) (lf 12953526433) (lf 15772475619)) (node (node (lf 14026940553) (lf 3195245) (lf 14026940553) (lf 14026940553)) (lf 129204227498147) (lf 62128917192781) (lf 7181459499)) (node (node (lf 18143619768341) (lf 138551351017536) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 53332287348821) (lf 132507192058031)) (node (lf 3468267126628559306774) (lf 12819325099) (lf 139103053717709) (lf 7986798679))) (node (node (node (lf 1122313) (lf 3326241) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 1026937276964839556) (lf 9003074083391570215076)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (lf 486415151055323148) (lf 6107603027) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1466419) (lf 15101272277) (lf 4169459615997977296944)) (node (lf 53328528793625) (lf 35738356244535) (lf 12913153249393756520478) (lf 8523833403))) (node (node (node (lf 24740957888517) (lf 3178821) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 1044949476048404616) (lf 9076843046387410583718)) (node (node (lf 117108525703317) (lf 102266124582956) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 414379549934632980) (lf 130307900350637)) (node (lf 837756402579759250) (lf 279253416822489110) (lf 999920078253867162) (lf 974931)) (node (lf 106113677910169) (lf 96111964126363120197550110) (lf 1144036915530088606) (lf 572024230805094494))) (node (node (node (lf 1433745) (lf 3178833) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 5436448781) (lf 128108608659625)) (node (node (lf 10256777031044749778962) (lf 2064508) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62125695688745) (lf 47834326425623) (lf 62129856929895)) (node (lf 10537361549) (lf 9076653868811560468630) (lf 68725718556701) (lf 1859795)) (node (lf 2885984291) (lf 140200551833759) (lf 1013431976714764496) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (lf 11208532131) (lf 35738356162593) (lf 1013430876934635680)) (node (node (lf 3288473613) (lf 3277139) (lf 3288473613) (lf 3288473613)) (lf 8560118009301034123428) (lf 6241755149) (lf 132506789388457)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605713) (lf 4353854988144777674774) (lf 69826438324327)) (node (lf 1302559) (lf 105565532897448) (lf 139103322218715) (lf 16980549845))) (node (node (node (lf 4630814725) (lf 3227925) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 55531042021381) (lf 55531981545509)) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 15101206733) (lf 16040943787)) (node (node (lf 396330512580509704) (lf 126458065109076) (lf 396330512580509704) (lf 396330512580509704)) (lf 97318390276241) (lf 5973401625) (lf 1144046262788374758)) (node (lf 10671579287) (lf 12550774941) (lf 9298167940976811278492) (lf 17114783927))) (node (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 15436792007) (lf 4353927054535982596166)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (lf 11879686309) (lf 14698586323) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 3959840787) (lf 1794139) (lf 132507192107217)) (node (lf 35736342732817) (lf 35738356211743) (lf 123710025195679) (lf 68727664902236))) (node (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 876621) (lf 7047274597)) (node (node (lf 954848892909928580) (lf 131952938975276) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819226795) (lf 121510330785989) (lf 139104396091597)) (node (lf 18143888236565) (lf 4353710854812276670486) (lf 68725718605909) (lf 811091)) (node (lf 123705863938201) (lf 106115691372719) (lf 436900847076180048) (lf 4686022498755334094910)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (lf 12013854883) (lf 35738289045536) (lf 6778806307)) (node (node (lf 3288604689) (lf 3162463) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034107016) (lf 14832738501) (lf 1925227)) (node (node (lf 118209782145171) (lf 125356808634426) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446953) (lf 9076798002144061571270) (lf 13503521126143666995246)) (node (lf 6375612447) (lf 1531963) (lf 139103053766813) (lf 1040503))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 15369609413) (lf 468429893160960036)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (lf 59926403964965) (lf 16175079633) (lf 62129722712165)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833297) (lf 6510288921) (lf 1974385)) (node (lf 14966579351) (lf 16980123821) (lf 69825498701915) (lf 1144050110474928310))) (node (node (node (lf 11342520453) (lf 3178801) (lf 11342520453) (lf 11342520453)) (lf 10847144912193109418018) (lf 15638077639) (lf 131407143526599)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 4228259887) (lf 14698569875) (lf 110016382146554406048989228)) (node (lf 10404369013426501148690) (lf 12550824099) (lf 6241869851) (lf 1085498367919587504)) (node (lf 53328528744465) (lf 34638576148527) (lf 140202699612375) (lf 8389492828))) (node (node (node (lf 774704907479523460) (lf 3342663) (lf 774704907479523460) (lf 774704907479523460)) (lf 468400752277372936) (lf 1925325) (lf 7047274537)) (node (node (lf 30238650343447) (lf 1572928) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 9003002018649834406084) (lf 139104127590573)) (node (lf 51129505521677) (lf 105015642742935) (lf 68725987057749) (lf 2023669)) (node (lf 106113677861009) (lf 140200686117023) (lf 436900846807679008) (lf 140204243140798)))) (node (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 12953575601) (lf 15504023779)) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 14832738445) (lf 7449960547)) (node (node (lf 963870386419859607) (lf 116561118134336) (lf 963870386419859607) (lf 963870386419859607)) (lf 91882494582086001678942224) (lf 9076798002144061472918) (lf 140203907735787)) (node (lf 4228112407) (lf 549473243359428634) (lf 139103322218701) (lf 8523800679))) (node (node (node (lf 13221666949) (lf 3178785) (lf 13221666949) (lf 13221666949)) (lf 1026915284114751620) (lf 15369543813) (lf 9003074085041039229092)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (lf 216197523944275980) (lf 1080987069898653840) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607889) (lf 15101272279) (lf 62129722499121)) (node (lf 35736342749213) (lf 138551351525548) (lf 69825498701855) (lf 8389615675))) (node (node (node (lf 11342651529) (lf 3277119) (lf 11342651529) (lf 11342651529)) (lf 127005338443943) (lf 15638143185) (lf 9076870068535266394310)) (node (node (lf 117108257235091) (lf 131952670539816) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 46734814781461) (lf 139104396091627)) (node (lf 102815008776339) (lf 34638307680279) (lf 14832853203) (lf 1085497268139327664)) (node (lf 87046201075363972919820304) (lf 69823216705567) (lf 1008928926708973726) (lf 2089087))) (node (node (node (lf 385055) (lf 3260747) (lf 385055) (lf 385055)) (lf 101716705222823) (lf 5436448837) (lf 7584161833)) (node (node (lf 47832446984211) (lf 1867876) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 9003002017000365523092) (lf 8855504637150434525356)) (node (lf 414348759850450956) (lf 9076653869361651925142) (lf 68725987057693) (lf 2023651)) (node (lf 7084274890716363292816) (lf 140200551866543) (lf 123710025212065) (lf 3162371)))) (node (node (node (node (lf 2483134469) (lf 3260687) (lf 2483134469) (lf 2483134469)) (lf 55528357437477) (lf 12953460897) (lf 15504007331)) (node (node (lf 11879587985) (lf 3309933) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 53331750395921) (lf 4501501009324950700074)) (node (node (lf 13745439023113) (lf 139650862661696) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 5973401685) (lf 140203907735727)) (node (lf 10805829787) (lf 855786745484361882) (lf 121510330736797) (lf 7986798647))) (node (node (node (lf 22541666164741) (lf 3195173) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 1630279) (lf 9003074085041038983332)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 486413501586505740) (lf 5704933395) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 131956697071716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 123709622493337) (lf 508967238280806448)) (node (lf 53330676293663) (lf 35738356244527) (lf 12913288357932669026334) (lf 8255266875))) (node (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (lf 127005875364007) (lf 1044953874094915720) (lf 9076870068535266164902)) (node (node (lf 117108257235077) (lf 105564659515436) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 396363501956268052) (lf 139104127639725)) (node (lf 981871590655615122) (lf 531458844581576742) (lf 1810525) (lf 974899)) (node (lf 123705863954585) (lf 96114251527134608856825886) (lf 1843297) (lf 572024230805094462))) (node (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (lf 101716705222821) (lf 6241755205) (lf 16175145191)) (node (node (lf 10256777044239291965458) (lf 2080894) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62126769446959) (lf 52232641372183) (lf 69826572574827)) (node (lf 10805813397) (lf 106115288719529) (lf 68725718491165) (lf 1859763)) (node (lf 6644080675) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 3252619))))) (node (node (node (node (node (lf 141839281831940) (lf 3350935) (lf 141839281831940) (lf 141839281831940)) (lf 11476967587) (lf 35738289045536) (lf 1859683)) (node (node (lf 2214731785) (lf 3342675) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 7315496973) (lf 15638241449)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446957) (lf 122609976631495) (lf 61030076833839)) (node (lf 2214846491) (lf 105565532897432) (lf 123709890977949) (lf 16443547861))) (node (node (node (lf 9463472261) (lf 3211543) (lf 9463472261) (lf 9463472261)) (lf 125905424130211) (lf 1459212463857246212) (lf 59930162274341)) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (lf 1053944578930204834) (lf 16174948557) (lf 15772442795)) (node (node (lf 396334361072549896) (lf 131955623329876) (lf 396334361072549896) (lf 396334361072549896)) (lf 132503030833321) (lf 6510288981) (lf 1080995317913796782)) (node (lf 12819095707) (lf 16980074669) (lf 9298154428528259072156) (lf 16577781975))) (node (node (node (lf 92918464454789) (lf 3309863) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 14027382981) (lf 4353927054535982596134)) (node (node (lf 15944596496389) (lf 125354795368476) (lf 15944596496389) (lf 15944596496389)) (lf 11611185293) (lf 14295916691) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 12550856883) (lf 6376104027) (lf 132507192107185)) (node (lf 53328528777233) (lf 69823350956087) (lf 140202833862871) (lf 8389607532))) (node (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 876635) (lf 57731273498665)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 117112149942421) (lf 139104396091565)) (node (lf 51129505521691) (lf 105015642841255) (lf 51133398294557) (lf 811059)) (node (lf 106113677893777) (lf 106115691372703) (lf 3579091739248066953248) (lf 140203773386943)))) (node (node (node (node (lf 10872832132) (lf 3326217) (lf 10872832132) (lf 10872832132)) (lf 15235080355) (lf 35738289045536) (lf 7181492323)) (node (node (lf 5436088337) (lf 3211615) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 15906480325) (lf 7449976939)) (node (node (lf 118209782210711) (lf 131953878499386) (lf 118209782210711) (lf 118209782210711)) (lf 62125695639569) (lf 8191327264458147414166) (lf 13503584177088541573166)) (node (lf 2080595991) (lf 34638576115755) (lf 123709890928845) (lf 974951))) (node (node (node (lf 10000375941) (lf 3195163) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 13758931077) (lf 486445941139210276)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 26941055082509) (lf 15101206673) (lf 68727060930667)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 106114751733905) (lf 123709622509781) (lf 62129856946257)) (node (lf 14966841503) (lf 16980123805) (lf 53332690034719) (lf 8523849851))) (node (node (node (lf 92919001391241) (lf 3260721) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707747) (lf 14564335813) (lf 131407143526567)) (node (node (lf 10182728842672787832836) (lf 1376296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449485359) (lf 981902380739747986) (lf 110016824881924623630434348)) (node (lf 120407194837147) (lf 12550824083) (lf 6376087579) (lf 8892402629997261095088)) (node (lf 53330676293657) (lf 34638576148511) (lf 122610245099679) (lf 16980549869))) (node (node (node (lf 918828892453707908) (lf 3162443) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277356552) (lf 1925339) (lf 7584161893)) (node (node (lf 47830836387863) (lf 1736788) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 8117540287063797563540) (lf 130307497500845)) (node (lf 144131132739452940) (lf 135802505322663) (lf 53332555767837) (lf 2007267)) (node (lf 123705863905425) (lf 105015911309487) (lf 436899747296051232) (lf 140203706269886)))) (node (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 12953575585) (lf 15772459235)) (node (node (lf 10805715081) (lf 3342687) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 8707854109071898083468) (lf 8255299691)) (node (node (lf 963870386419851410) (lf 117660629778496) (lf 963870386419851410) (lf 963870386419851410)) (lf 97318524526761) (lf 9076798001593970114710) (lf 132507192090799)) (node (lf 6375596055) (lf 549471593488007194) (lf 123709890863261) (lf 8523800663))) (node (node (node (lf 13221798021) (lf 3211553) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 486415151055323172) (lf 1728595) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 126458870415456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084346957107568115856) (lf 123709622509721) (lf 508967238281003088)) (node (lf 53328528793629) (lf 138550948757660) (lf 69825364451415) (lf 8523833451))) (node (node (node (lf 756688309946753156) (lf 3326271) (lf 756688309946753156) (lf 756688309946753156)) (lf 127005875314855) (lf 1044953874766020804) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 51132995510293) (lf 132507057873069)) (node (lf 120409073901723) (lf 30239992635415) (lf 14967070931) (lf 1007735)) (node (lf 88521357631641) (lf 69823216672815) (lf 1144037465621479582) (lf 69827243663455))) (node (node (node (lf 148437157003280) (lf 3293515) (lf 148437157003280) (lf 148437157003280)) (lf 128104984289447) (lf 6241787981) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 1884262) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688749) (lf 9003002018649834291348) (lf 9298240007367613317292)) (node (lf 10805813403) (lf 9076626847213796245654) (lf 68725718556749) (lf 2023635)) (node (lf 8265006124671624773776) (lf 140200551866527) (lf 123710025113761) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 3293455) (lf 4630618117) (lf 4630618117)) (lf 55528088969221) (lf 869299194036617376) (lf 15772442787)) (node (node (lf 14027071633) (lf 3211631) (lf 14027071633) (lf 14027071633)) (lf 129204361715875) (lf 62128917192721) (lf 16040960235)) (node (node (lf 18143619768329) (lf 117661971955796) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 48934106603545) (lf 140203773485287)) (node (lf 10805829783) (lf 12953542829) (lf 139103053717661) (lf 7986667575))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 21878194247) (lf 1892455)) (node (node (lf 1220629) (lf 1277980) (lf 1220629) (lf 1220629)) (lf 486415151055273996) (lf 6107619411) (lf 68727060930637)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 14564368537) (lf 508967238012370992)) (node (lf 18143888220177) (lf 35738356244511) (lf 12913288357382577635358) (lf 8255135803))) (node (node (node (lf 9887797112474236461060) (lf 3227973) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 819750800968704162) (lf 1044953874766020744) (lf 9076870067985174806694)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 414377900465750036) (lf 139104396091621)) (node (lf 981886983952629915) (lf 531458844581576726) (lf 53332555817045) (lf 1007715)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 53332690051105) (lf 572024230804963390))) (node (node (node (lf 11678236816) (lf 3244369) (lf 11678236816) (lf 11678236816)) (lf 97318121808009) (lf 7315497029) (lf 132506789404841)) (node (node (lf 87421443301523) (lf 102266795671606) (lf 87421443301523) (lf 87421443301523)) (lf 35737416605737) (lf 4353854988144777773126) (lf 69826572574823)) (node (lf 14832378013) (lf 106115288719513) (lf 105180088500219139439820828) (lf 1728691)) (node (lf 2886000675) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2479468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c2595c03301c92ca61dc86f90fb915562aa85530a1925163c68944964f039c2804b25891a122422b4b238df22672590c3e707ca01fa58fc42108ad276e19789da963b1e943f64b1b87f20fec03f4b19895e180a58bc10902792c5602780a296271f24588c76109b118f631e876f0c6d2c3e25c850294fb013453e4b0d8d821f32585c4890ea92c263d787c8960f039c2884b058c2a2bb2581c0e70b521442580c6a505452bfe3c1822f0c692bf63b6876f04aa1c6c32b4afb86662be6029828a95ef1ebc3ef47f591561fd4003485f9152217a57ac2cb06b92bce0d885ee95e3095c577c05505152036454880c95db1e8438c865495d71db4574c6e50fa5277e1be89de95cf144c28a84c90bad2b963da8ae38aea1f2243cc87908d12b8634f875295bf08dc1bd4add8eee13b256dc59f09e12b66261853109e12b5e2c4855a93c30ddc1ba82e913c113de3bf84f289df13bc3b884f695ab039c0914ad380aa1172568c60f0c222592567c76109b52b3607680e90ff92b2e078879f06bd0c66194831900fd2b260e185ee958f0c1c2084819903201da562c30715712b0e304864495830bfc20841618352058255fc4a3157b01dc43d88ab102d2aee12b8372957307242084ab78eca18aa55ac4b909b52ace33b8634956304341bb487390e611a2557c1c108152ab63048628955704242894aa98c5a1d9426e4aa782120dd2552c3b906e52a8e21084e0928b1e3c4a24aa182120e041ba4a9f86621d5254ec12f05052a6e34487549533093c1b94a97886e18ea54ac21b04dd21d6445880188d2200443a4a93846e1922548c23f079a0d724b4c7830c2e25a43e94a8f886a18e2546c75f0c55299630a867b14c9262e0ee898a951718543d384430cf2196a4bec79d12f92a26315875f0f8d2a1e333824304d121be24d849f08d2017c43788ab102129de2c48a76950b07b41978383083d2a0e03b83df15032074451885494ff1ae43e34a7d845e0a2253dc1a3013a01fa53cc43709d929de26284f494eb185421886790c7129ce3c3822f087218e23f8c7190f421d4c52883ed0b961fc2538c71514df1b543a54a6d8b8213242864a6b820a01fa534c1b10815299e26284ec94cb089c31a4a63878e1f7a18fc31f00fd29863d787c494bf1b4c52ec6170c65296e06e84f294b3012c219845c94af0fa43f54a55801a0392529c02f006204dc285845894a30cd4190807e949f0274170807e8fef1fdc4378468949b0424221851294971bfc2d887e0949318243154a47915a1fe2522c49f0e81290e340844494831ebc3e347e3897214023f0c7e30eae1f8251fc7bb072128f63ae87630fbd28ee38e831f0ea528e617582e1051528de3cc83d106bd28d63b187c894670ba41454a31886218ca517c6ff0e6d28b62218516945721c42344a29867a0eec1c943f787ea0fdc03f4a278b8e1e8c3f6491d87a22472512c0db0b3e1e1426184f094471af447a4a218b621f7a50fc31700fd28763d588f094370fcc1ba4a1984a60fbc1b84a178a7e036c09b4a158ef613c2509c4a50c0928462a7854d0bd5283e25685410c0928364e388f494170fac1f6807e94130a2c102828c940f0f841ba4a0584a601fa501c2270511280630a863293ff1bb431a49fd864e1b9c3aa49fb891e12343e949f984ae0a224fbc7190fd527d63c187d290d3228c43449f388861e9c28949f18f5e1b1c3e349ef8f6a1f224f6c787086218e24f5c24f06920dda4f4c3e90f4a1faa4efc25313be0f944f3c77906f12796127834906e1278e16f89e1834201fa4efc3e506e1277618e82530515276e18e807e93b31af43a049d7851a0a2c102823493ab131427849c38f0e1dec30c89c309e5274e3d1851093a3110c32d482f915a20ba4e7c53f01aa04ea4e6c56f0a4e13824e5c38311d92726256845e938f1824332862c938b1e1c21886330ef613b24e1c0d5001d26fe25c89be9383131c05e49bf8a3a13724dec3310e9926ee47a868311f126e61988752936f187c3c049b587a21f7a4d9c7010df626c603b8469103226be4568870935b0dcc1bb81ab0225138e3bd84e30c7126ae1e384089353130c28949a78ade07242f449a58c2a19ec32b49a3834a02dc08849a18b6217a24cfc1c1082126762d487da9337130c2884999834e156a4cbc2430c8d26562cb89938b0e11c24c8c4c30a19263e06a84c709e126362bd87c8931707bc03f496387d2258a3a4c2f10e921d1c13482130c69262601d8126930f01dc0218817115620224c2c79d0c8e1d9c1b0482190da201e03b88071041260e2ba85e89303019c051497f8416098a4bec24306b9258e1c183ed066201fc027896292f7108426e49558f3a25524bcc1cf081525de259860092eb072420549738c1225c610e862a8ffb001c03b87f9115a20623fdc0070ffa1fea4b7c58912db166c238496b87d20fcc1d949698b0a165423849678846259600384690ff622a4439496385160a34102826292c30bc42044805800e201c402495f8f6a1f1a4aec08d12b701dc18a8817115621324acc1e903b201fa4abc67f04ae0a2a4aac2430c8e1d9c1ae4953848e1c04323495181ee16cc1e285010ed20d7a2b9c49b0ae617ba4a7c5630b5617a245ac5210a5a22d24a6c91f0a4224824a1c43109d924ee4a1893b0cd224f24a1c66f0cca250a4a5c3070811) (ReplayFast.packedGroup 6 0x3026421888f18120932309c1f9097a03a426e876b049a189c3098842987b11d42f74c0b8d6a22122a8c4bb028e159c61185508d3712f40a284db0ed60e5c2b385790d362212604c7bb07a22b2c3ef8c07984616ea5ccc52b025200f440b885b103219d43dd878d18162e646048b6d180e26fa61dc1cf18730c342084c37837230d61df840a9867205c40e885b105610a4000803d01fa0492618c2f9077a1022617c3af11d930b644785ba97df1eec60d8bef024530ae45f8c2987622362613c30b0396103a612c1b9032e048a611c4bb0a8e136a605cbf1181530861d788be983f12ec2af85ad0aa107ee1a181fb072d291e52380fc97df1eec0cb8bee983b205c40c885b0ff212f426d84dd08fa10a260dc18b031a1f7a60cc83503a92a2e54588f689ab0d0c26a4c09824604a45f88baf007a206440e885d181620ac60480fc982f1eec2da8bee89ab085c30684d50ed5305635886c311092efe3a0873909362efa609c7bb07a6304638187dc9817302c3b48343068a303e26e84250ff1302e3128bf318162aa2312c217043e1fe425e876b0c4a1372606cbf30c5e302e2118884981312f426d84dd180f15ac2144c058df2195a601c6ab0fa5300635d887297ff0f043ef4bfd87822f1a5fdc84504992fe611b8b7497ef16a45fac6ff0f2a1f6a5f9c6ad0c1618aa5f8c4bb0abe136a5f7c3d50fbd2fb621686790c652fae06485290ade2f2c0b885e9096e05060a085a90ab52fa601d812897cf0f045574be5828a0e5a5f1c1bb02452f8615f82b700be0a5c408c7f710212f7e11b80e706f52f7621e86f90ca92f6e1e483cb10052f6625187f710f52f5e37586d908e12f563dd83c114412f4e34f872697a302bc0894bcf882210240e783b907822f364798a2711f92f2e29480c90ade136a05dc0bb0f012f263dd8a20978f1eec5b34bc585c21c9a5e1c55f0ad621e25e0c3c108112efe37e888494431e5c5104b678f2a2d9a5dec8031777219c2204bb98f3a2ede12186670c1219225dac4990e812ece0d381af0ab52ec62d685b513612ebe01f81cd025117862f08740975b0a543088202975715bc2f44ba98602016415f48e591ca2e9e3728470974b12f426d4ba38de21b7423843999066225a168c7bb0fba0e64168869900ee22943864ba1893626c25cfc5a9087a143a5cec77b0a192e6e17f840897330f443cc833d146e0d745cac23f17292e5e2d487ec972b08ec5664b93843a2a1a5c8c3030e812e3e1838740971b01e419c4b8b8f320d725c4c575039205c25c3c2fd0d5e26c25c2c4b30ea92e0e3d78af7081610243e4818d0a8e16ec0468b81900e225a5bfc71f0c361aa250ac76f1429287e1928a1e96fb035408088a9026a28645bdc04f00fd22de45a892b0a4a22da580c7870c2e1e0244cc34f1131294e02884b10145250e3c389429457124c24784f492c7182c3b548ad8c1a1daa455c7870c7522a61a784c701fe055405e48a38f9a1f1c2b4857d0f6221ca44dc7730efe13d232cc6590eea19720acc159001d22661a6800e912b1b5c238488d87d6258a443c53914a521663cf8b0090af216442b485190b22142424c8591091210642c88409077216441d483390b220ca416c8591059205642c8814901f21644074469912a11a203bc89500ed001e44a800690c32254430486b912a21aa3ffc8a30ffd130645484c0908b22a4422483f915220fa414c8a910512096454882490cf22a44334613915a184a442c8ad14551fe645687f8910722b444d485d915a2172411c8ad1045204e4568812902f22ac40b487791562232309c8990c25130644184c0903f221c260481b910a1302234c87708d101de40f8076902f205c03b4803903601da003c803000d1ffe3ff800696630e045984a53804e294a4a8c79f12a12db628e8ab492e7199c4b94b018a3e2db24a9c79d12a52bee3448afa8c6f19ec31b4ad7898a2b5a52cc53f14b12bf63328a4894330d1c50c4a37867a28da4eec37d13b929de33f8afc94eb1e1c53a497f8f0a29da4a6c2e312fd244e489894c85cf0b9c5804b7989321cfa5bbc6ff16eb18243234b73959e1f225b8c5c70bfd2dbe3d384430ca92db625c8b6b81e21402569c44315a5207640e8076948f001c5238826950312f43b543db95020f6a5b4c0f106c126be23489af111d1fe63fc8006808f011c1414b678dfe1f725b2c56d0f89278e04e89e296c718641084b618ece18aa5afc10d06e92d762e384ad0a6a17ea5adc32d063601fa5acc14b072d2d5e073823706c12606028898085370a6c10848718b521f7a427c4690e1a21c4456889e9073150425685fc892b213c4518838805f013c58a813f092a00bc0374b558f56043c1ba4b538e3a1d425a8c1090a1d2d3e02a813e969b1dec3544b4b8dc618f2106c20f041a1e025a4c5b90b6e26c241ac077102e22ac41a4b478dc608b431e451588422cda287c50f0eee145241ec8ad10792d163d384430a292d0e3fb885a96830f74540ca8100ed2076451881c967f13f43244b3d8a4e14ac45b49138a4e147449549038f221e4c481490b9216244c2d88908930312c44c04b3b8dd21d424cac99511812ce633e87190ea5169e0b185a6966f12e428e84d889ab1d9426a862c966b040c2884637845a185431b4b338aba2c22598c37506e604145024b2f8ea61d542498b2d8d3e)) (q (ReplayFast.packedGroup 6 0xfc1808be0855b0e5440a41d58a5621cc63e81d5011a00fc5d7826f024a0ab410d8a230ff52a061a28a8099470b541678268906f1ed44c641d58a56221463e8ca3106e13740ea87690316061e0c38392994714ac442883718fa328401e81d503120492650c7f710b610a264fc2cf109d3186305862895230cf45484adf867a03b456f483b8e2a1fa21cac873072a030c06587fb06860a541cb819107210e5643c852b18fa06240c58187024a0e541c9803d052a0d14402481590f220ec40a8873100e07541798c7d0186032c63087fa98fb14ac0948c7d024530ce439860d0ff522261a18396906314ac6198803103a20c45ac84dd0ed60d0c1a287fb029600f44448395080a04a25acc769097a2d62638c5c718e132762b68b0886b30d641364c11910a316c60889b099370be41e48408993319f464bc7a90c3a096c32b4c95884a087c5544c938d1e26c2648c8d9191f0eac45f4c8d867a25f2645c3c115ed32261e887dc8d9b1b3444ec4691139288e1a28a22990f023409447098e121f72642c30b18ab072c2084c338a5631543ae875b0f221e4c1c884dd077e30ca641c78d07821f72640c1bb01da049a43ac8750afd31f601e852b10f21fdc416885b085213744df87690eb612f463e80fd032a31fe0c7839298fb00fc01e8c69079e0f344d84c7b8aee31e635f87c498ef04a4270803d085131663068c5898eb185433c863498e715944d8497b817e25ea08fc11f119d31c629a85fe945b1e9c5164c6f8df61912636cc6b0ff62a5601e8a9498d7085411d826898d30d745ca835e98cf10fc3244c638c3218ea630c215052a0adc15a848700bd312e58d87ee988f00f410f826e981b1d843de87bf0da221e2605c1b908152f863fd8baf84de07e41364ba78386048a08fc11f11f52b7e1e7835e957b2fcc60686bb1109288e05583968d372b7c1364613957a128208fc8ef1162047c47542d18f061b7c3e9411f8c26047c34d82d093eb2ebc5d342d194460b424f4c30104dd0b464f488bf17ce23b41d688d905a227d25e7c4a90c010b46295878d037e1eec2a88bef043a2aa45e78423084a206460582d0837f00fc0df8128979f1eec1e982f30fba0b5413442d1843a1e343dd8afd0c562ea43b387650c1622146048819028a0f4c1684baf8dd611c25d3cba71279047e309811f0d362eba4fac8f503f627d25d7c0cb0186032445f83af076223b446c8c3117360bfc1df8c46956f1c6447b411f8c26047c34dc6730d36295e3c188f48d3719cc3e981fb91f21b7c47a411f8c2614ac47e88f90d361f4c3b9876d0f0623d408f88ed075a0ebc46c88bf043a2aa4211842503f623cc25686010b52318c2e383e914ae23c437c87190f222db43f180eb11ee159c0738ad106f608dc32341fb8a5623d446c821d1552109421188bf0ade070c5d78bf117962adc0ba81710bd21d8425e86b50566064c44281fb1031047e295840318aa30c41c58be1117e0ec446c821d05fe2e6c5e7826f08220efc478811f039e18945f5c7910fc52f860e08aaf02460ee41dd80e706ea23a234dc8f90f9e1b5437286df08e21a6c5f588f30b862e6625686008d3714ac3558c5511f223d436a86e50dce11c446c854505fe0874208826f057e2aa40e0803d09022f82309c69b0c26288e06488bf13d30ebc1d888ed11bb313446c48838dda2362309c78d0a5619d43dd8c130c262fbc40c8807112e27a444183c111da0eb41d788d9117e0c0c46e49e98a561e346098bef0c262e640e18a2291bb154460a88dc91071f7c3ee8c230b761bf425c888291bb201c4408741188a128234dc6750d36032451188fd117e27a43c188f5075e0ec447688dd11b2104410e8c4a93d327a43e94c478822072c090881904de08543fc4a23917e0ebc61d88ec8d3714ac33a8c6711fa27a43e987730eda1e0c47a8c4711da0eb41d788d9117e288c181821d0e8209bc13482b70c562ea4622803d094207fc3b387590ebe21f434d87f8988f14ac2018c47061a31545e78c31082210241c588f103820ee41dd84b90f221894474850101ce0dd24f4c8f30d56318447683ad11b20c0c3a0873909321be430089e918c531861868c6108121e941dd88e898cf19d461d8beb0f0623b41d683af11b2288c55b4beb8fa61aac47683ad075e22fc55b81c317d62f5a55bc8f511b222fc10e8ab7179531960e7841098c716a447988e90b8e21644784c618d560c343a0873911e6126437c86010fd6170c1dc8b9b18bf2e8c46c4c5d8f2623a246ec303061a237262dc3d907ae206262cc2170c55315e0ca812298ab00fc0e5812898a7071c2f74c51842609a25dfc741177e127c40c45818da21602627c269002e09b2626c3c11735312e090826e989318443244c47877e06e46204c4588ee11d42704c4390be10a2620c30d081d30fe17d82d305ae09a43138738981321e43fb880510b608e61a188ad085107ee2958bf110f21fdc42d88330a562fc4402823904d2085c21489cd029607ea444c03d004a09ba441c8850da3136c23e84dc8b03200444585808c4b308c40b881d1112224c2dd84b9137e136c23e85808c2714ac3c6803f0252023c0468125175e01cc5f786750e8209b439f826f0d1e1bfc0fc86130ed20cf41a284dd049a00943fc88428c2707e43dd86131812220c31287f9004a086c27084830da1) (ReplayFast.packedGroup 6 0x371e6b58d249b8b16c4510876109fd370e1bb81ab06e537063d787da9b7f039c5874dbd87e61faa6ddc6fb1b730a5c34e4db78696044a6dac5870ab536ce2ce858b08e136c60e185750bdd36be12983f906e536b6142802b051536ae351878095330d2454c4da98962116a6d3c04d086a116a6c1c6c1148102de05b8d829b4b0dcc14580531641368e2218b6f164614326d0c79507921c2c3ee4d9f809a3676117828c9b37122c25a4d998f5e2d9a6cbc6b914813656064857b09b5246643d84a2891f123c21d48e392320c1c4714d9387d61c743f54d918f32316c40c85b50fbd363e30486630c551cce399864696ef1e545bb410b86962c84085807e9b1b1a7c3954d8b867a0f441b24d898c12198c323410b82160dd26c3c05505193616029828c9b0706940894d8181b614fc2774d7f8b861fb26bec34904b60dda6bdc139005204f26bcc02d087535de2bd87f09aeb0a1404c82889ae71ebc5714ab186962ac26b8c22f1adf089c00749e7861a10221b8c9e706e1298e3c68a628cbb1e9c34084430cb902c626680b10ab535b656787c49ad71ec435987c69ad313743b286289acf158c2d685e89867182c619437987060cbc18e8b2100fe04141bc4d658202273a693c6b90f9915a62b48d26997b1ea465e47f58fea216c2134d638d7a236a4fcc38113f1358606e800e9abf0e04082813c9abb04fc0cf813a9ab70b3c165864693ef1e844fb4d5980aa117a6abc6e70765355630a8d538f0618ca6a8c7130c362dba6a7c7130c36195a6a6c08901161d02582c6771609346e68d87c69977110c65d4d4b8b8e1fa2518c7871461352604580870bd9351e2a0853b03a9053e0a7855a970f0c9c3a6484d87860f144038817109a2e1c2b085711a2e21e418a8d458f621adc3e34b87902e21343e487cd0f621ecc5c389b10d960c526a1c1b1083d2e1e35f8b869a83073409347fd847e08ec3fe4d3f884213b269ec3610c92039c21e85129a7714a42b685e89a731da42814d3781e2049a69ac1251a67030c06587f886b30d640934d3188ea26c2697c0db09dd34b637f890e9a571ddc2794d298ac2349e3d987c89a4b1f243e384830ac221ca691c4090822335c1e18d2183a226c268fc30b03a2104268ec5b30b5626c268dc75f0c5134661e483cb136134563578d149a2f0bf45c389b11a2b1ec43e34d13898e003a688c7030dfa26c2687c02900660a22686c02d006e0a22685c0d701be003a4c1c1c3130534262ae80bf160503e605280f89a0f198c3ca86ff15852dde3318b769a0b15743e44d038ebe1f12680c4210c5133fe1a487a904b60dea088c5130a1a06b4057811099fb112c09b448d891a10ea573cb670ebe19120d7c50f0a262b9c3bf81af16a933ee09f80af022d33c63db8cf099f312e427f4cf787920bf42074c018d5a300267ac4c309d933ce37f8b670fc21edc5d84cf18f7226c2677c0e70a1d33b63b2864499d70374279802d027533a62c484f099cf1ee43ed4ce58866296a5d0c49f1741338e0e485ea99c31af439c4cdf92a62b3266ec2290462003a66dc6150cb5336629f84f299af0f1466ac1bd08151ffe1b0835d0ffe065441580fa99a71fe4668c865087d333e2538496999b0b8c10582a2863f0ccc18f4a07868e281a552c2371549332e21f8cc990ce21ca663c6470c8a09044104b0382462c0c2f44821904210fa662c19f0221330e2568460817302e408b4cc1807a031c0944cbf8ec61f7265ec37f16420dcc1ba825d14d50ab635a82ac99771eac08489a899730d2465bc34b001d32d607780eb0ff932ce10e8303150d32c619f83410ff132be213885d10152cee078836289570cb42558b3a995b1e1c218863919571dbc3bd84f2995316c42f247218e421faa653c24304d9320e3cb85b10fb52f763cb84ff17ba1f6a63ec6c712e131c6175825e96b318a43b284d890670e4c055869387220e4c349814b106621e2536c5650f9126ce36087c69273043426589f2926f0c344cf47f18a3e2ad234ac6950ed51a463a08739093e126c4d9442d867a0f444be43cd879e0f3440141d583aa23aa1dac6e10da611c20eac1d5023e23bc45887b50cea19b4339866111f222b447a83b514da19843c68791085a198434884ad18e21fc449743b58ce619b433a88f9115a23d441b852b0f6a1f041da893705521f1c3e488f311da120c2b28c85186230dc49c86cc94db1f1c47b88f30d5612b43a586010fe21be42d487db11f924e640388190d1e1a4c4368897105e320c5ac84410b7a23f427f8c7111e124de330878d126e10b62168938926f1e443308691126e1b8c63e8719095a1d2a4a2c7710c6510b63c5878d0f22251449a8615095a14d4221865514da115c389842d08e132962bd8b08926f19843c88691126e31f6638892e926f24dc37086d31732170c2384be1888e1d2a511c6f90fb524de3d086150e32195c3a5874d09660b7419b48ad8f6a22262b687c88d2324ac49b8443160907560ea88ea855b182c4b841d5916223bc08f8691080620dc45f88890f6a1f242bb85650ada1f1c41b86c70d6e075406180cb055922261d588d8906300cc007469191de1ed441b87c90f8e23b42b28577190a30c461b8819136220bc34886930d6620c406180cb029622243fc48158312065c2f44187877e061c2054395868622b2156c873055a))) (q (q (ReplayFast.packedGroup 6 0xf044ba4ef785fe2ae2778c80317b60be42074eef9dde237477883a511fa233c47d88d90f5e2c243e38ac10ac215c42ef86b7037a074470a89b09de33bc447e4ef592662f544884ef391be2f5446d4ef191d623bc2998bd511e13bbe46e8ee911f923761d883a911fa233c46e88ea9afb1ea46be4eed8f7623aa775c1bd0bd13ba664e88fa9c57196c32c861b1c55231e4968e55118d3b9e70a884f0fb53b960988c7e9dc7034c7664c7f83c22782419cc7f10653b2e30e8eca805700ac01b845a935b00344d64e2d9c5a23f20a8c15101793b6e5428edb0fd933ae084853319d6003a53ec25714fa32e2770c30d0cea09a252dc78714b53b061c082571d8232e41bb4edf8702095c1b84a5b8872296a76ec4b116713b6e2e9807e9db30cd43aa4ed784ae0de41454231887208c44554ed583da076c03f4b878cfe2e1a4ffc783045a27fa5bdc139027e041c5bd4ed387860bf42044ed183c201fa767c10707f934be3ab888892af0c7c4ab49818b3e34ba196c32d03c22602766c0d9001d3b2e12d865a94072c6c5984063849e280a01cc22f00c600e20fbc07b03ed3b265808436808b011409f4ec780a23b0a762c05100fd3b0e0f0813e9d8301241c0825706e20ddc75c8d0f13c604d275fc0491af604ec4f180330505327e3478c9e9d7b197c5218656973b14d43408443173a196a5cfc0e7173d3aee36c863a925f1e3c3c8892e9d73095c6d68cb89d6f13c422484f49d6b19ec30a8a7319721e0273fc4d112de39fa759c4a30bc910de21b84709d63070c0944eaf8c321e02377c4370dde18f250dc34714353ab605780e0935b096c4d64aed8cfa2bb2755c43309dd3aa61a387809d4f1b94253874a9d4b2c6c3f687eb0ba6248638e807e918724842cc88c29d470ee43f64ea1832a049a74fc3b908153a7630a822d0c713a6e073823707720dc212fc20504bd3a6638c86569d2f0ee451344e58ef6139431d4e958bde151c2df4e8b89863a2a749c6150dc628c2748c42f08ad3a3e276803509e13a3604d80a105153a2e29889429d13161c2648df09d0f19c43154e858cfa12b422b4df38c3637ca741c43109dd3a062f484770bd939fe4948db3119539f61a383769cf70c1c73cc3bb081139de0e78ac69ceb108422d4e7386223152550c7ab068e2a82738c311081d39be37e869c9cdb022c39f4e6b83a20c442084c53893e314a734c80510d9380635f8e009ccf1afc3e64e65884618a2731c4210c5d398635f857d0f99397e01d826c9cbb03d43fc4e5b838617a272ccd330c49395e3b08bf49cab16c44d34e538416097a728c1b1023d393e69988189c9b04041bb4aa78f562a9a725c3bb12e9392640688029c8f2e7432f4e4585fe3192721c1d1100d3906121835a9c7f1b1c57e4e3d8ed613ec3244e3b814a0d8271cc305136138de44282f5060a2062200c7d5080138d61a080e906c12e2e19e8b8a9c6715b43e64e3191ea38be33988ce86c706c4207435b86c61d741ad4cff8f52096c67f812d06e538b63cb88f08eb31d9c3ac835c9c570b843944bfb97f62f6a714c60111e5389e47c8e25861a233a54bc2290dde2a5a711c7af1441388636d86ef08e1387e47c8b6711ed38763ab87c697170f445c54c95819632525d2c0c31749386e3dc85ad0fb61cbe39785e490df12dc26d42b990de0ae270cc4391135385e3558a409c2b1f7c16b87da9c2701dc4524e118d8e1f2a707c6d30c69383605281269c171b542384b3589962cd2704c1270252029407e4e07903a20ac07e4e058cce31f2701c6c51c0315c43e64dff8f5e35ac52087c90d8a15844d84dfd9b860dcc10882e507fd37ee0208df9901e21b26fbc37f06e920d641a81d29beb28f44be4c05846e301244ac6e9112937ce14e86d70e261aa26f8c1530ab525163bd894499571e1c65586329ba728c4218853f19553736337873e9a831e142c487d298231e646084bad807e3502526c76f17591bde3d58a4c8de71bcc23686f69a2f0c4468b4da38f4e368a61fc671187d37163cb8dc496771e7c59d45518f7e15425bec38116f933b63cd8cec9b3708bc6cd49d186fa27425d6c77b1b99293629c8a4c94db1ecc536432586862eb2023c325008d36be3c38dd286d71de41b54da78d0e369a6cfc6871b3d362e3cc8d8a9a971e946d74c1f8f46352a555c7ab15552ace30a8ab297db1ee460f4beb8c2a2fb25d1c51d17d523965d188e495631eac5584d518cfa3542454c0d5115137be3ba82e505da1aa26f6c40908220ef40e88802998715046614aa38eda1dd416886df0aba2a8c3194c6f897612f44028c6e9bd7082c1304c6f90da21e421f8c6e9bd3154c2ed4de78f7e1daa6f2c43109e52e9e0788523174d378e1dd840a9bc301e40278ddf822e04f26eec5830b1e11c26edc08f011a1cf2676cced0a0537663ba876d0c69366e34384351b4e366c31e4cdb84ae1ea466d4dd1865e36126d2c3e1068e0dca023c22b008d274634087a904ae110c4e8865b065e0c746e849d184ae1a046d289d0999716c42d68cca94fb1a1c53e4da58efa1dd412b86811b49375e34386329bab1af417b87389ba710c452ec68714b9035e06b800e99b719ec66d436b8efe0dac28b4dd18efa2c845aa807e9b9f0d1c12983ef06e5373627684f1006a02bc0074dcb875a23626c7c6bd1b1d372630e82510cad) (ReplayFast.packedGroup 6 0xe0407c890711ea3cb408481af06ee10f411b8630920f02d43c2876d191603e4463891311e216c422287850eda0e045ea8055143a039c0828ba30a02241c3b08dcf00fe24945fa8981124d28763b6877318fe04f2463c3811e7a034c76640b5918e2a9405a87ab088a322c07c8a1d0b62148447b88bf0c1219940e480550bda17a424c855d08b210846018628943b287405a4adb80aa2b6a463c0b50f56111464580f9118e015447a8adb88621a1c22e48c7954a02d43d5844519160e0407c8913118e0154343845d00c610d40078101027a06c478d88ee954b02d43d58f52841f02fc5b641f781b62b6a05acc8b070203e405a8055041e07dc22288f711e222fc2d8852103923c842f6834709322a9422f8e7d8d1223e24c0c6891e9d07de6458381041e042407c8055027a07dc11b80b5035e10f4318cf1511ed07de73e81f706e1083e6458055016a188c1c080f91eae3b3410780db0b3e26041d88ec71aba04fc2788a15086610ac03f877f098a003c1298dcf166211c46fe89e305ca0bb410989d70d5219843558e631301083e1c080551eae23c447785b11e1a2e8c127825301ce075e0eb800e816b322c07c8f55016a111447a805507021a1c031845f08ba10d40078cb9020204f404f89e0816b0e0407c8f3d11ea0e0402a8109027a18c40fb89e3016a367c4e7820e8c630e0402a8109027a0dd41b8877f1972094c2888a7b1b3d02d6343838100aa042409e8347154227844f1809f1b3e0a3423080e50c6202d43c04f55991603e401c88f49d9b0e040848f3d13d63b3201cc38100aa3d5c3438063001e3d5406c84451aba00e27abc10101a604ea7aacee31e793d4e1d48f209ea3185c3544aa58dfe36245528a4a9e9f12c422f41af821206ba645c8f3191623b27a6c1950a013d2e06d88be9e733ba44774f2d91de244c7964ef9934e22fa690c61d11ed322e4678d211e42348407c87ab02123be477488ef098614442d488eb191623ea77ccd211df223ac6268c289a4334840e48f471e71348645f83a911f6335464d8a41161215842418d21074b0e9446c4f3f9d02253c4d84f2786023c9a79ec1091e7a3cfc09d4f4985fe236a7a3cac11e6f0e9c46c420f868e1eac08484c31cfa003c1078f369c0b18247024f4588621a0c22b4f438a4223c27a0c3a9117d3cfe0258cb89e7b1eac084813b0272025c4f04dd38d06374a79dc975117d3ce66b988fa9e6f1e143c04f35812217b26f2c7871bc93cce1d488fa9e6323ac1e0840a9e5712642f74f158c1219943244ee58f0618e207cc0f911f9366e44f870e9247089450f828283ef06840fb83fe918f231c4914d2d84a60a0a07cc0f911e52c9e2058409011a0bd441a4039886a00e46cd831f1b3d03e607c88ec83af012406c82e9026a075c03f40f981f23caa485c53311e10ba602781e1026903e659388f705d214e479888f10b6203e41b7c0e7174503e669680f900aa14e41c08ee51e2a3ccc09a81d703c23cbc1dc836f13c6242c1454f3380aa0e04771824f13ca0ee4485828900c608944964f1580aa0e0450c8f151dc604d4768c1d71da13c5650c824f13ca0ee41f8807f15f63c5457b86ff128d3b961c089eb1dc93cc645f88fb0ade2c22174c2e901ce14e477988f085d314e428c82e91e5b3c6c0e488be9e3723c42d88f1a85d30ba41e08da9875223aa174cb2711ee03e402a853907020ba409a80d301b20ea4485800f12c22822174c2e901f2015429c838103c2075c797836f1df6242c6d44efb943201fa174c53901f22c9c28c82e9068e34b447885b1134e3bea696c349069603e402a83811a5a3b3409a4d2d868e03e402a853907022c9c0f081d71e5e3cb447b83b912171a2469685b112162ff44984f2f940a0dc2796c34706ce36a61ff82df051534b634487df0fc21eec69642e98a72111402a83810a320dd41bb83b9049e0ba477288f111ee16c47968135017e269c77d83f100fe292c4df88c908421a246d44f2d8b6206c478dcf2d0bd13b967728f1a8faf1d7c3eb86469e5b15bc45f4bff8f762ffa794c5df081537ae1718dea81f323b407c88f291bb1024205830b106903e646e851906a6046447e88fb1e5223c471180f91e5714fc47740f98ada03e2794c8fb0a6632744774f279a9209ba690cd451a422b0246ec8dd11d93c96320876a91bb23744794f0999363c22791c0871069237646e88fc9e4323c478fcbd511d53c7618284109e373b8c09a40f9879616c45b68ba30bd203e40e8882917b53bfe36f86830c69237646788dd1dfd3c6656088d89e2f17a42b788ee9deb0bb475e4ef38b622e8a496cef51de627c44968bd512193c563ee87e10f5e16c44994b2791da2c9c4794eef808e003a593ceef0702095c3d4851911fa14e45934f139e1e23e2593c8f10b622f5478588eb0ec22c9c73e4f119e1a23ba787c66f11e93c362d88ba317aa039c73e88ea9e1716c412b87a914421f6c1dc86f906e61df475e4eef91da3bbc4794f099e0e1044205830b17b53c1e0da81c5100521ae43588469e0317a4740855f110933561e58cd49b8b16c467c4cc98b6228846e28b370bca1edc3dc844108ea3322777ceef1e0223f4782c8fb1ae622fa781cc9d11953c0677788fd119e3bfe45f81c915720bfc46c840b074e3bf61e088ea9df323ac77c88be9df723145ea88c09df3)) (q (ReplayFast.packedGroup 6 0x23a4584856511d61ebc63d8d17068e007c2ee8c41082220d404088b116623d663d488f6990b1edc3dc858098e71f743ef87030c4916063b0858098831ebc00f85dd0dfe19a4208898d143a1cfa090c8fb024223e259fcf590fbd04864678f650f5e14ac33a8c7318821f743ef8703039606e41868ee9167e308c0908baf1a6531ce1e583c90f5e31ec5848d15190a31ca7b2c8cf1eca007c1868675081217741e583c9078e1ebc63d898d061a10445848d150aca3c8c1368baf049a210e44288429ecb3d9447d88f9119e1bfc3d7866b061a2d9c1e483cb18f61ce43578c8518e62c227b2c8fb11f2233c37f87af003e1774335830d16ce36844c6873f079628742084f638aee1b143e24f618dda25a44ff4ee983723ba27afc5991ca13d760c688349eb71cc420441ff872207fc1254f599936102c0c688dc9eaf1d4c3aa86d50e553616344831f1812094c1424c098d120c7c6c2807e82d31eec25c851d0fba1f7c0b486fd0b6e108c2128c09068a05141c941698c5235a43b3876502d20e4a7aac44513913d4e34480550a820a2414682dd13170c7c4c5810702793d3e027813e9e7b0c1c6704b198a822c6279dc6ab15f93cd62bc842309b135f60e28d7c9e571dd435449c98d122722778c21d1b1d232636088c895771ea455d401f803e23ca774c1cb103130165c58c050fb9007e3ea8403003d395637187549b8b132c0868510803f007c7744c779e561d422c0c581159d138636f86850e9d007e2708f3511e6073c2058411078223ac1d483a7117e2364064856f139a05d4183801f1e512ede4e6812900323ca258fcb1f09b1138679a88f3039e138445f8ac1185113860e78529019215bc5e581bf1caa269c09184e1174a37142f784b71de223c42d480e708ea217c4338829145a31dc21f80fd176e23da79ac03911613ace4038bb111023aca796c2d30c8d3ca629485ef0252022c62284a300863c8640788809e37351471c4f1590be109a788c4bb097a052a786c42309c13c2e30b86349dd7182c34e4ebb8f7216b43ef4b3d8a5a2cf44594e3799ae38dc6914039807223f26ecccd71a8a38e46914ce981ba270a638cb0f10ca110201cc03911e52b9e37f8ae6978308941288286944b18243b5490b860e2f02427c6171d7500e601c88ec90471e142628ce8903f19ec7724631900a207a01cc0391e1600e447483c71e7600e44748823109e289447883a90b6218c4475484f9216208c299803911d223c40e4884e921722fc485882391de208c7744ac3994a23ea411c8ef104623b2489c6651585208e63883c70232149c2058913037a07440e488bf075223ac3dd833d14c6177c1ae882306bd37162da8eea9227149c4894d6183a2103c63fc0910bdd244e1e385b1122637143f08a3d0c860d72411c82309b61d8476387dd10560b5440e4823814a03ec413882b1046207406782d5004631fa4c0c22d1bb107861e3866d130207824a8c0d51ac1213e29085b1078e298c3b187610f6e1ee41ae895109fe1f842f682d50c8612765d0870d109e229c24e88069e1723a447d87af078e2c247948a629e0b10d431e40f98dfe03e277acd1119e21f72766c7e10fbe1ee46884ec7897212f407d4ec3820e143a472c6d511c933be121866d0c96261421e8cee9cd3090c5ba4e5785960b3c723ccbf06b9390e0e88d7d860a103a583c779160d231e10f88c6960f0cec3bf8b0706bd227662780408d9f110c5a280e70f4e0d6c1af82370ec628f43ee85a90df2391a0a8c89d0d9d034e069815082d305a426c4cc9861607142074cb78d863442645c1bd1c8531fe58887dc98e300e4474490b87523c7c4854151869e054261ac3c711d105460818150980739a42204b3f8f5e31ec6884aa58cb619541028c70943b023c41a4981848619b46fa8e410eb22cfa0f0c3c7048625f46fa8e4112aa0cfc1a081970e1603ec413882b03c21fe2496c08d1e69249e1ae835f01ea1ff2492c6f9046e1962489cdc5144211043db87b9199221942b58884918f109431646318f76298a0f0c81d0616313a0a8c4cb02a100e601c88fc835f190c39f417f837a30d207cc6470ebe2fd201cc03911e502d672b8500807323b405a8c8b01f200e40d78f0502fe1ea41c088c701ce3d0c49288f082ff0e0448988f102fe039c492417f84ae1ea41c08edf1afa0ddc75f8cb6807302d47828c8b01f200e40f080550eee1db406d84f1070205fc09f41e19916015405a863111e216c40f080e7174623ba0f0cc8b070203e409d817d027900e605a8631191603e479c8055118e041408080db070204fc0f0807f04a6373c01c892d12460c5c141822b001d231e06d8381027604e4174804919722782318cc8b01f21eac4638f048c3b273c6b040b5816a23b20fbc78503ed02d6318861d016924962d885010ec23c2a483c67b1ae227e230ec0f9191606bc47885b1117e072430e834717fe23aa30ec2570f520e041bb8dc306e604044838049009e003c03f861d1de9241e1c087a904ae0dcc1dc868105160bc4206463181f2322c05a81af0c620e043d481af04ae1dbc3b98ebd1b860dcc17683a907fd18c612b87a9070218c406d859f03ee28543bf8ebd1b860dcc176807f009e3b0a318c2570f520e0478888f0835f095c3d4838102122ac476f89eb1d7e003a05ac0b50f061e143b687731916) (ReplayFast.packedGroup 6 0x8ec38688a7114a201c079800693fb1e342ee87df0ce633241b18c9b081606d440e80771032224c452870d08ce182c2dd88c713f907863c681e091bb1e3464d840b12ba23724feccb1124d27262ae8df091cb22c437e8aa111663df447288cf07021504256868900aa27244fe8e7119863aac01b823491cb0d8c5cd84ad0a82102420582f10362283c30185850b521f8437c88e50ea12b0e3448752892b354437b8939088613247428ecb001e10bc23843158fba102420582cf011a306c0e9c315092a074a37ecac3154222cc2ee88fb0f5e1e341b18b3f0df92a8647783c711d20f0447588f511663d944588f41068e0ee41b188f91542233c7188f371e1220347328b9d043a0bfc212804104dd2e767328f09101a0f1c10e82ff173a18b4134860d17f53df61b188f89ef7157458488fa91671e343ea84030072007c4594f79868e2a827b2c8f511de3dd41e088eb1eca23ea7bbc885185a3b9a7bac9f111f509161ae835f048e09145664f618cc63d824d0c52313413dce2bb86cc9edf13b47b3c42b08e1246674089190bd93d8637f8f3c82871eec0a185b5147a0e4a583c5a9160d3d7619e8aca9347145c4d1855a993f290458484830a8e327a7aac5611e353d4e5208b091a8a120c43a4f1b8d961adc43c4ef58dc218ca766c60f0c8934e60788d38980b1e6460240d781ae13c269ccd391595035e74780d6975f1b1468c492581e22ebc492835a9c1f185c7074ce988621a1c4f68ce919593aae344831f141139c60ee8d5e84b309641b84e4781ba3aaa21cc4391c8d39961858c729c8f03742774ab38c2a19dc55986331d96382e01b800e9393150402a89c9070227e47a98444954315041c0805515422aec7aa4e078d06012c21a8cc297f70f245fd4c258dca382a022c0dd00891a4e2418692973b19b430488c7043a0bfc560826f038a0102424c0bd0eee27823d4c849114d0d8e7238e07173a1f040b481190e5a134447587bb0f1a007c5b385dd11ee304c3ee87df1ce22f9c37c88bf184a16641b18e650372046c7748807146e34cc44b88e90f52095c4d288f5072a12e47b34e659c8e102a1b1ce2706c6047a723ce071df938963d4825706f5381e7128f411739063e0c780ab1c0d38960b481c117b62e7265fc567029930960b4878d0a5639c400f85dd173a1f046124baf8f3232fc5654b9d8e5a2bc63c6812082d31e340b4493b9d8a11620b4c72d175e2bc4090801f0bba05a445f894b0762102417e893a95e31cb47b7495d8312306c3b1835e83ff0cf43dd81ff17151b3e381823f1c8d15e60c9818f147a0d7a0b4c1690e5a2ebc204840b036a22c43968121060e0bf4188801f1c4a23a446c8af10bba201c44b895d11ee2d1447a85790fbe1f84766875f0e6239922bcc5a90bba201c44b895d11ee15e42db88f10a6e1b3a2bcc807112e3bd42dd857908462cda4aec6ff12ba2d9a5a2c67b1ee524ee49d88da95e31984334866f1ee905a65788169003e17743968baf08120bf449d88ea95e31cb409081691e8124ee76d87bb0fbd238e47888f702122d120b4c8b115e21cb40908f6f175e007c201840905e205a4330866912763d8447141698e5a007c47587bb0fba1f7c70f86f90e6216a43d48257134a23d40b48b9d11e12bc63968af09db7102c204808d1eb91d6e25c875a9d830bd478d4cef8f3a33ba75ac7a91d8139a63c38eb49b771ea47344c6f8d6236ea333c79d0ccd280e3d28a02935b1ea44d64ad38d022b4a54bc787152d1d6e3ad8c6e924f1e7c4934c858f5e3212367c7990d9d3b5e3d18eda9bfb0d246fe4ec186fa3b5a6a3c2651a8d03e63ca80f895cf1e545734eb58f523ad2675c4c319d53a963d28ea49cd319ec7604dbb8f7a36ea0eac26503a91f5e3ab87d68ccf199c73449ad869226b25cec7a717392b4e29c8ad2963307bc58c481f8c2a207a672c53f19c93bfe3c18efe997714c465d44e38f0e138a272c77109c93a7633d8e9c99ff0d2467f4e938cee3a4a54bc619152d37163d58dc4967b177459e484f8f06213a50dc7a514353b2e3d48eca9ca70b8c7294af1975e3894204493b87021984578893a91c70bc41c08af111c53dd647a88f71ee718544ff4f6f975e3dba7b8c04f0505137e3b284de9edf04841d3894b11b12ebe1e088eb175e3d040904baf878e2ebc4744f6d8cea09b25d7c3c102422ebc47583b9068e22c41c08abb11ee3da433483cb0792007c2ee8f6d080a2f6a7b6c81710f61bfc7b5c7390e7e11e42504bdb88220c1c79b4baf878223ac0908e2718e60ee445883cb07922f6c46783471e6e203433a8f6b1eda033406287fb00822eba7b6c51d09722db436885671a2226c435887389ed7203433a88f102121eac1bd8237113a09b2087c10f00fd3da61888c73838a1042612cc850fbe30946394f67897616ea620ccb106bd2e0e0e080c90245048609088fa92bb1f8457387630f720d7c27e85ba8243048447c46fd8f5e1f7400f85dd0dfa10241678b828dfb2c242b285770f5e2bdc3ee8409081616e41678f1b12b904863d7812118823d9c2958af70fba31ec37c86fd0e0639c47b480cb1c3e2d24478865d046e095c474835b06ba0cfc5664f69984a308c4d84e71839639c27b3c3c111d6360c7b2cca51eb70e9445f4c4198821ebc3ee8f5b0f8d310609083b907820f1c1e483cb194a)))) (q (q (q (ReplayFast.packedGroup 6 0x19c410e82688d37085411e832480d301a447d43df877201a447d88f1144e23cc0e783df17b623aa1efc52b07721a6c3ab83df11f120e62b7817087bf23c447580691072007c1a988f3039e3a940408411059a0f7a3abc8f911d601a44788757107303243e1cf4111f51d5e1dc869b11d623a4034875711f623cc46781cf1e8d1d5e1e283c30f4601a41dc88fb11e61d5c0e787ed0fd607ec47a84110b9a1c5434282d105e22c2c23847578eae15ac7864757839e007c208812917e2022440e8817112621ec2df86fd894617b234dca2711e101a600f806911f90f7e1d28a8280d301a447988ad00d223cc459835307bd141e0cc8f4c874b062c62b40698bba007c03488f90a0e29b468a8295110a21f444786371072345c2de83bd133e10445d188eb117e046c3f8869b0f860e9231bc19503322e8a283c06911f2177445987a5077223c42e387f30df2141c2088a6d1a2a0a544428ee90a5629b414a8d15110a21f420881c1117e01cc16983bd11d618dc37e88ce8c6f0e9431b86690cde237447b46378ebe1d5c39c86470d561f0c35c86c111ee2c4c47a88d9084218da1d2c7c70d820e9246ec8f510e2336a283c8f90a560b34183850710720efc45ecf5b11d501a645987a50772100c08c88bb1afe289c3f687eb00f212cc47885a90e2a2e8c23880e7032a11cc45e8411133e06c445f859700d2284c0f088cf0716286c6a348bd94da020417882cd1d82234446c86e30d062e12459c8bd11d20f0c1e288b311e522f647485dd0a560ee400f83bb07860f1453688eb107223e451388f101e22e8c28385a90b7a22fc3f687ef112622f43bb8715058a272423848db8cce23d2468c49511e9230625487eb0e3a1fb42e588bb12b201a40f048bd8952165c3f786010e3a256242ac9590b2e25da1efc1cf18ca0b341ef81991a750f7e2b6852b003e0f7c162885491771fb43f585cb124122ce0e7856d0a5617bc6328a6d0f922c4c04887b11a6120e65368d15052a26c468b8c5483c30c7c0f048358f2233e237ec6751ed50aee2bb8508803b0aec15b801d00bd1a963528ccc8d3701cc16b84a10e7919664d785bc8a1716f44478893110a15dc16245098d961f32283c98d0ec2365224aca6d1ad626c42bb83a78d8a1f3219bc5a910b10b1653687c90f9a2c4c3d8847f10010a562bb8e66803f1e3400f8409081602340dc83370589007e77e801f11f61e3414a840b0372102404683378f5e2c2452087dd0aca15dc1678c92852b0b146528295058b007c47d429587920f2c58485650aee3d6c6a28295039626c214acb090aee1594760841082df30cc316401f8f1a14ac00f85dd0f8205bc14a88eb07821eec61b840908161f74615808d059e0b1413e8e4e852b05bc18a427d86860a5451f416f9e820e3413e82650a5607040648b83066e102c208812901ce0ee41e383cb079202247be8c35068e38940b780ab1032063c4178cbf16d905be064816f02e20acc157855d05a223d457e88f6866f14ac1b181c10192102c208812907960f24044895a858b1e3464286250fbd09f63c6801f09a209f416282a918560c565f388ea858b1f0408c82c5062a22ec4688599078229a408f43158f820c541e08c4d08163d7c45e43158f82230446d85991ca22b02162c1c117ce10447a488d084fb3d041d388cf03823c620f0c0530145074e32c88f6832f059c0b284da81a70d8c20187d5116603cc45880d3032e099447c85410f061b7c0e984ad0d06381c4b487550e963bfc16282e1066e01e40f780511632117c2ed85070a16142409e878119720e120cbc8b106c622cc07980d311f21e0c36f84ad0d0625a43a587550c6a18cc17084210a821f4c2ae8b37119e23c402a827d1315034e06988fa82433d6c77e40d391661e34458812101a61e34584855d15ee102c2d481b11071034e6528efd1eb622cc2ee8315078223ac0f0851d194a0f1c47483b9116222cc079878d0242381c34185410f5e065c1a388bf11e212540f280d302121eac007837b0f8e186410286ab068e1eac084837b1bd618d431e8771073a2aac0bc8cfc83c30f1c45888b3032e23a43c68d450f5e2c242bb85650aba32941e483cb077204841b185dd068e233c0f082ff15823ddc4788f230cda04243d5869a83c31e341e483cb06c6177446788bf05fe2b040f28f23107216a467c87db1dce190c336826c832f23ec37e81e104ca22cc2ee87af06c632940cb46fd91f6078445985dd062b1ebc3c68ca50812102c18282f5183620d211fc049197107861e088eb078e22c445988e907721e347bc812083a7161416841978f1a0c52079c8ef11ea07840cb8aa111ca03cc45985dd047e1e341b18409081602340e9895d0ec62bd441a423f83c2065c55088b30bba1e34205895d164d07860cb8aa111ca03cc1b1823f1efa1bf455088b103c222ca438c8f7088623c20f0c541095a0784330840908160bc40d88a0f0b0a2cba0f0c78d0812102c6be82f5036206d430181e110e116ee19388d883a702343ee8c1b059e074a11fc78d0812102c0e281b51cae256a0f0c75f19e2108c3648628832f239447440f39166177407988dd11d103ce459878d0ce6177466488e903c203cc3ee87e10ec61d7c3dc835f06ba231c0cb823f103a224c49385ba81e727f43c6867319920d8c3b1875f0f6e0d7c1ae88c7047e) (ReplayFast.packedGroup 6 0x135e344822d08622d2a24ac4371de9101e113828486df21cc3d98d24858b11dc43a420198ca39ac426414f8ba2053a0d5c8eb02df23a47ae88f082970bd431240ef8ad6157c26b816e80d3388431d401f803e23f446088f3029606ac44b892701de0b1420388f911ba070445f81b100d2279c46788fb0eda1dbc08c820111ee095c75e836f0b321f9c58d84af0c0108060a5892701de225c3c882c5080e230425c852b00d2007c08c86650c12125406488fb11f222fc739836f11ba10241f981b90236356c47582011745125629589270f22052c44b80ef058a19943048407097225dc2c083f311d5101e460852b003e125446e81b914da35ac203811b0a162e8a203c4b90da221cc4428867111e11042de8834858b1bf44ca40ef918223cc493852b029603bc47b876d0e321fa42d487910ede33e421e8aec81df196c39689270f2212e444b852b029601a400f86650c1225dc1fc83f31166032406582c511d622fc593859912b202045cc85a901de1f8a162c0cb0192225c0a58791097214ac332860912ee0fcc1fc82c50e5a1db4034801f1222232c593808110aa25a4077c11b01de356c203485592b220ec5cc8855132503be30486650f2212e40778cb5100e20641ca88a70f7a1efc442870f0846191c0fc89c69167225c0a589270f2212e4295865b0cca18244bb83f3058a23ac2c0c7910a56199430488c1097201a455788dd081216046ad8395150226bc77442c5918212e4295801f11ba06c40dc8a6d1ad60b145d1883502361b4424a8bbb10e5196e459852b124e052c4ca88dd037206c4460876f003e0b1441a843d0cb62bb447b465b924e052c4ca88dd0a56007c46081b103720b145d1811b0cb622ea162ca6d0b5216f45cc88930aba0b1232dc89707e601a43c8840905e223740dc81b10e5a134408c8b6d0cb615744728b9903aa1f9c4e48d5b0cc21d4c2598b26917718fc0a5899516321db445d84b311a1249e0d588f0912f06ac44b88f111d22c64493499594ae23ea44bcb19112d25de3b687ed0fd616a437c876d0ee614045ef8646835701a44ca81ab11f223ec205840903820c1c61541ab916626540a5876d0b8e307c3f68a270e3a06ac073807f0a5623ec5c188bf12b216644bb49958dfa2c6444b88b30b8e052c4ca8a278ee21db457a449580d21e3c304866511ba06e40e584091ab612524cac14b144e0fcc60f871d0eda171c41d810f163223740d889770aba27bc4ca4b85819235da5c0c461148611625bfc4b115352cfe3d2807f16361c8c3f54b39872e1f4a593c7a5163622ea0a5c14b1633070446e4b0b8daa2dfa57ac5350a2116063de87bf0b01286e4bc88f292430a4416c414b916622fc49080691852052c3d28a1b1543252c47c4a1b8b321f4c2d086d508e2170c50d87e88297248445f83a911d6052c4744a1b8e3a1d144ac860093eb2f5c4fa86d51279284e3cf8d38941f06841fe4921924223ea101cad10c8e1a64101496180a6116a490c8b30dfa248403484ad12c22ce24fec5a91745248637e84ad11a31cb403488f70f1e102c20481b903960bc432d88e512421f1c35587550cc21a0c6ad88d092431ed445e48e594da1d7c304860f0f923dcc3e348979166225c37ec069081606e437e48b3918223ca37ec06908121bf447c48978bba01a400f889711e2102c2048a6d0372072c49088e8912f22fc2e388dd0362225c47285c71d1222cc60f49c980d2102c20481b90396196c4ad49af9a66303a4c5c6e10d061d2a472ca270b8e100c60f87150e3a0ff44ac81a7112e239423849698b521402493c0f10a3e01a45d18acb06b6102c204833f059606e40e581cf1cb23ba2490c0f110b20d6c2de82cb1701052e19e87930a5601a41af835d15be102c20480e902360b2c0e58ee9100e20bc606839302963c442a684da91cb13246da48dd80d2102a460c06912f1225e2cb8bce8dfb0a545368d168cb70aec5368ec08c6f00ec73a4069803e01a447e462581120bfc4c3427b93f61bac6aa427987160dd213ac65b11ed063e064856f16d901a600f84d10232063c27c84b90a3e01a4312827511e6150c0e78411179622fc166863711d21e941dc84030fda1fac2d486f9174620d449685e90bda039c21e8a831032157424c8f010dfa1dcc1ba837b071609ec13c845e8dfb1ef43e98c290d560c1c14b8eeb03f509d60c780690f22189447487a50a3e12e41dc8403023235fc3f687eb0b520dbc45f850101ce225c47c88bb0e2a1bf423887730dca0dd41bd838b04f609d45c248978f2212e428f80c91e9a0704739899f059a04a44df80191872261a37ec7150dfa11c21b7c7a50fda16a43f58d7f0806225c3b9878311ea23041c5836f06e923063d287eb0df2230447c866f1e7a30a2460c7eb1afe1c544608470912f166437c87d318521a7c5eb847111ea1b9447c87438cde3cf22d0c6e50b421f4a312c18f00d20eec07888eb0a3e0ea45c188be872f15745b642019032201c3128d33112e0d0c2de87bf0a9e1dac1008396831f14ac0c788f08dfb1b942ca87d287bf1d0c3e9418f80d20f7c1dd83bd0772289c47986fd1cee063c61546fd8772289c47981cf077623a43d183bf077a23e475287ed0fd602042d485cd0e2a201c238888108e61bf241cc4bb09b5063e06481cf1572048c188818f107122ce38a84708eaf)) (q (ReplayFast.packedGroup 6 0x32e4084837f1af5312621f8c48983716d460d85e89b2b14c42864d8d86061ce24b0c6890962258262bc5a90fc92f1638e83eb0fdd18fe31f8c56973318fc5e248f7973223da468c8d111ed2f4e31f8bd2967f2cfc47b4b0b961623da13dc27b11ed301660288f6924b249447b4d818c7e3d5a6bfce2511ed2ace55988f69afb372447b4abb957623da5a2cb4511ed207e40f88f697832f0447b4d779c5623da483c90711ed2a9655288f6997732ec47b49ad935a23da497c63f125d26964d288f694fb29f447b4d6f9dba23da5c3cb8711ed255e4ab88f69aab3b7c47b4a01940223da6a8ce6911ed353e74e88f69a8f3b2c47b4ad395a623da69dceb511ed34e66dd88f69a633af447b4cff99fe23da692ce9311ed27464e888f69a2f37cc47b4a2d945a23da67ec63f1c3d336e6d188f68def1bdc47b465d8cba23da5b7cb6f11ed33366a888f6998b353c47b49f793ee23da4fcc9f911ed2c1658288f697bb2f7447b4cbd997a23da49cc93911ed2fae5f588f698eb31d447b4c99993223da64bcc9711ed29de53b88f694cb299447b4a7594ea23da4f9c9f311ed097612e88f684ab095447b46538ca623da128c25111ed096e12d88f68887110c47b471b8e3623da391c72311ed1c7e38f88f68e271c4c47b464d8c9a23da12bc25711ed1e863d088f68f4f1e9c47b488d8c7e223233fc67f11ed19ee33d88f68d031a0447b46798cf223da33ec67d11ed253631f894c84c318fc13047278c7e1c9a131c63f04c5197e32f88f68caf195c47b46558caa23da392c63f0e49194632888f68c9f193c47b46218c7e188230dc61b11ed185630a88f6888b18fc222472b8c7e1caa345c63f0d1519de33b88f68f5b18fc3d64cc38da61d2a65fc565107121ae134808904d5092e220886b0495327e57e80250c512f8e0768be281a7007c06947a98f521c4228ac51508ad300e601841093671ed44d94c9380760a0a646c05502122c5c4ef8ed499131e941f487ec990b127c187874082633b5409889de95b714fc56d4c7380aa0e0c14641b78ade06da631cd1111761ce258bc539162d315e258807b0d121d4c6c68b7e98ab01246ce4407849e101a626c4c30a6613c2407c80f114d30d63418a3098531ecc2b087c497231b045c84a9586062a52367c3d70d9d26d63dd89b4983f1aac53041b381da06cc0914c0f8eea1fb243bcd111ba91fde03c80991bbd1c262b7852b0f2603240948123139a2fc456785e910aa022c076801908ea10a442d8877102e1fdc2df83d70e112b263d187ea836f06dc2f448558ade2b22273c6c71a3501a626284e700d11a4e3558e628a9b21544ba41878ce62a220a1c3d50285059e1c08349049e3dc450140ab8f6a0eec19e879306be0e4c0c3840b0f8e1f24055854d02ce1a4a2f1c97f08e10b163608d150f8e1f343a087b30bc60b12606ce2118c501a63c3877b00d1302e3e48f550f8d300e204826904de062c1698f2295131b1c10e8a8897f7140427f80eb18052f7e011842897b716742158d80979f38844554bbb8a3a20d230ec0550a660e043d5810913d6187409d4baf9a8a0aec5368872973b1a1c78244918f760a5c73741618ab20582018c031092210ea5ccc67f1d722aea40ec2fb061e2072289c4cb0206144a5c1c575161903ee1b0835d032a03ea5b8cdab0fd52d7e7698e6116ba0f144884b5d9a2a15a473089b11a2e31ca56ec76d15b92c9e09580af19892c66674868714e635ba57ac79111e1120636482bf090218ba05ac79701692bb638082410c95295e187826c944f1eec64442e58fd60b943544a1b8f6a1daa4e4c30f05f626c24d7c7b10d661f1243fc85f10fd264e258875292ef0f044b4c7af0f1a2bdc3ee840914821cc464f45058b6214124acc18b1e45064e1ea839303261f7a495c7390e821c0450e492796f2116a491c6fb1d9924462b48409081606d468b48e18f4a0dcc57d8b1a91bf03245d348dd87360b9415048d18f423a62465c46b08de1bd2464c51d09722e8c27f80f51805230628084ff01ee2ef23abc3030ead22ee3ed87e1059a33c2161c2c3073922de127892291671a1472a4897839e14b42f481990bde1f343e484790f6226c242ac1cf0a5a15d463282cd0ad21f343e489830bde11e43d88199012226c2426c7af1cca15a45d787c68cb70eec646450b833e044a155c7b50f8e0e440c3840905920aac4ad4205840a08241b9403983de3b5401c44bf83163a82100c47d0c51072e709870e837323ec47481b90faa142c0e584bf11c208044bc44bf823222dc0e588df11c203c40e7885483971e4c08c88b70dfa1c640e5865b097d1bf61e28c0a897f24ac07884be8397072c78e450b83721e8c285852d11e5142e37e850b11c11bf650d86fd039e23ca37ec411060a2134479450b92f231941dc884d172e24b20dcc8fb0dfa142c46c88e9120617743ea88970372072c47880f10a4a1c6425f4897920617743ea88f101e21494208830505ea102c1e284be90ab049c208840b01120f0c1e2895a897f2074403889310aa1f243e38f1b097e151c28048558ec21ecc2de85008e330f0c17a84088a171c6446c885503620704285855d0b2623243e648559d2e102a38cc5c70f4620ec6ee8b5c8dfb007c477465b839e1044182884d12f1189626284708c031b6c785458186962d7a285c52f16e1) (ReplayFast.packedGroup 6 0x3f160f8841e9f8716c44964ca78616329a60cc1231832049239dc7110e75312607880ed10062b344338c48847732c4620835d01d208ec3fc44df819a109426f88c69a6b2b3469a881894af00fc52b4fc1895a07942a086049f7f1a1c4f64fbd8d8e1f3216ec2dd04c53eee34484ad08c13ee601c807e998b19fc12b8cc49b3722146cd4e9b8f0a16443e94ced8dfe33b45738e9b0c953ede13482370cad241e69c8101120d3ed616284089f5f07a403f4e5d8ae215846ec408785fe19b4121841117361c641368c4f18d635141e280870396206472e898497c314d47d74b058b863962500cab7160a19dc5f08a009e37294420a8f1a9f672f642f74fb183be17243014faf895a171c7918bc51e92180a795c3330c7d28ee3448a3a8e430b7c16d8f2b0e412cbe3448331165d18c6318876a9f5b17fc24486029f5716543e9486199660c0c10e866f0d7a3ea43a0873904de328c156862f09360064388842710c22292367c303043a19bc35e8fa90d9e1d0413789710c5e126c24f80190ebe109c42e8d90828b05140a389649f5319bc35e821d060609bc31787411a9a006443f4a9b864e2a6a7d3c5350bf53e963c68af6923f148448f4fa396b61d427d0c1df03e601fa7cfc6b90f8a1d7c7434f9d8b8217ea7cdc4ad08bd0aae2598602811b39e4205808d05553b2e3448eca9f331e8c2e387ec9f2f014c1434f739eb23dca7cac525123d3e4e6b5884c9f2316147c7c59508e13c662c28470951718543898e0f14be1b4c3548d170466081c705450f8a82042454584430a1e097478c4f8d82120dfc0f8813d1b3a01445908aa6853f0a7c3544eab83e6077c7554f8b898a160c4a14f8988623a2c52f8f829e2b130c3d384431b2a19f478a489390d2224a661c713198539663d08e589dfb1e9c2618efc9f0f2d0c2134caf995e010a7c2caf70812102c2a3818d061626c2162c41103161b0439c82c505ae2d727c1c58f1f03160c2384f7f802611ec0304f7d8d82298260cc08718313de606988ee9eef12a43024233801200341194f7384ae26927b8cb211bed2e3603e8b8c85b30a44179824107a61c2c16c4f6f82c603821abc76706ae19227b2c4af08b13d7e3a38f1a9eaf155c3c04f558b7e2246448888f10ce221421f89229e9f149c2b68b729e93077c03f4f23895e07cc3014f1d8a6a143278dc5cb0fdd3c6629c85c900fe3b14257845e9e2b12b429d85c1088633347b384569e2307c409c4f0d94a22cba785c5530aae13b2784c4a90b1e17ea782c4b314153c0633c861514613bf62218d949deb17fc04f85fa9dd71e8c2e3883a9dbf395436a87d29dbb1644766c4ad0bf53b2e25687549d7b171c3f44eab80fe294438d87529d0b15040f8860484070014101470983861c22464c79f119139d635c8e84848b1e7412241ff87a207fa460c79f1181064e3dd8192837309940dc495d83162572367c7990d9d125623584948af31e642bc4a9d87062a72674c53f19d1395629d8e5495db19ac57645058f2e14120f0c07903c1399e3448eaa9c8f0e0c73a4c8d8a72399a513c799144d26d63cc89b4968f0dfc646498b894e262a01cc07b007123ce3428b46918714fc72345dd8b22230a2a1c5dd0a8516962ee85a48b4717742d144b58bba12d22ebc5dd0bad17562ee85d48bb317742ec46038c0623ca2fec5fd11e517fe2ff88f28bf717ec47946058c0a23ca0f7c1ef11e507ce0f988f283b3076447941dd83ba23ca0efc1df11e517062e088f28b0f161c47945858b0a23ca2c1c58311e507c60f888f28a5f14bc47945378a6e23ca29ac53511e515062a088f28bf317e447944b3896623ca2fbc5f711e512be25788f2895b12b447945f58bea23ca2f9c5f311e517262e488f28b97172c47945c58b8a23ca2e1c5c311e5171e2e388f2895312a4479458f8b1e23ca2cbc59711e516562ca88f2894b129447945938b2623ca0f2c1e511e507a60f488f28b33166447945f18be223ca29ec53d11e516462c888f283d707ac479453b8a7623ca537c71314dd37361868dcc9d731b645184eb58f061bac5f542758f4e110c13a4eab86622bba752cb090ac215c466a8ec0980b0f446024ea1886214fc4e14e9d801a002c0704d2b8eda34aa54eced504a62a744ef4d6f96fe3cec6b74e998f4e110c0884e9785d6098a6c3c6891b0d39361a58e4c9b4b3d646d24e9398da09b401f88029d1309841b9487f88ea109c43f84a08cbf1be432f4e858cde1f1c3af86290c561f3473088a3004a15ec78a4a8f8d0e2a3a50dc33d143539d60f68f4e99b71a0466d4e718f5e0cf41e88ca5146e290453682bb106534ee34080551a7539be1c0805512ad23de12b837d06622bec59088f69b270b5c3874ce988621e1c6748adb044e08bc222800f098603542794cad9b2601fa577c38315dd138e3c38431195a138c27a4e698c2a1e02733c4430a25396655b87e89caf0c1c20649f38a6227ca72ac78512de3dba728c2f1083d393e30d87130d5138ae36c8dae9c4b19fc19886d50e261d3258cc53f1631387e76a813c9c2734847ac83490f0136f63d28dbc9c0f0efc6f9c1b5081537ae12b83709bbf2c8420f405f8082017c409880a9bbb04141b84dd587022aea6e4c0f1146d36ee24c8b9096532ca41b946f385521bca6dac4c30f4e1e026d5c5750f99368e06487f09b3b))) (q (q (ReplayFast.packedGroup 6 0x258422d88f90cc21cca163c3810342093c0d38b1b009e0b1c00782e981ba14fc09d42c78702069c58d804f1ac9069e0eb81a104ae1e6c1b38253025e09fc0d381d70342095c3cd824f04a60e0400782e9009203741f88fb9026906860eb81a107de0fe416341a1834204bc1c08317001e0d2c726878b0f4a09fc0d3c0d51382069c03f83ff00722df218bc38113d61e2c3d2827f05d20fc403f804f007214fc09e42e983ae0b1e78f88fc83430e040d08b1b001609cc0e4804711b20ee457d8e5711f106861c08ebf00920ee40eb84f91c5a09fc47e80dd026a068401c807f07de3f1c47541d791e214e40eb427f91de034c47e41d7858e075c0d883b9081609fa163c8f102120e0402a813c854b013c0f7813c83af23c43d5810907022a9c3bf81d70a6e32e42888d7b0b9207bc79741d791e204246aa838106e2094c11b8aa70efe1eac2c0827f13d60a94304878f0cca192421e8aab06d614642d481d711e2187447742a591e20e0455387730efa32e454788f483af075c77c427f825e23b2139c8bf1dc60ba2138c49308e108fe02388b7001d0896547800e82ab367c0508da6817b0d2c50c815500fe02f41f8877706e905560aa8efa840f0c5c696413187020d24127822716c6101c16d831f064e04146e183710eda0fc470782a4825f0e040988273047e09fc0978dde826308fc1c08271026204243d58ab114d627ac4184131847e04c470f8101040e20c41388e670262391c1c0813f03c606c4493823f1c3e04041038e0b11ce0b1c69d844504e227744ed8459093212d4235846d001e08ac58e83e50a4e1c9417782a70bde0e8c2b78940840f0b1c0988d3b088a09c41c089dd13b60a2c47384d1047e002c1038209044e1a2411289271c8e0f946a582ef0e4a11b421d84b508b10896138838113ba276c1458689047e089c11288e7058e04c470f810101ce19842688d3b04262cac6b183a107720fa448688fd127a3bcc49842c7870208fc09881f1027e387c08088e709a22cac1c081f1027e24d459081811fb904c6138838107c22d1c08089dd13be01fc004813113b60a2c11f868708aa08d41638b1487c309c473382710702239c69d85411ac60ee41f483e1121223f45e48a4b121d358e1b88a9901ce1e944788d5f9de623f25a3c00f04e234ec11f8213070208bc019822b11ea29ac46c810513b60a2c3448a0d9b1e23e231fcd8f11b109c650683e107d22c841dc823f04e234ec47e88eb0f762d9c31f88f8950b3e443e94a0d847e094c76a838104e2107a4a0cf031199239e473894111dd27761f38ddc928334ec30e84451fce277476a83810a7e29646af800f13b62822473cd3b047e0e043308b470d121a1c2228feb11de14fc6b28a0d08b212647f88fef1fe6003c11f82131a76089454283b907c23fd448688f90d7a239c49ec78f0dfe358a486c941127a2f1c4864ff595fa2504517893c9fe72c8425a800f09122b7454c4ff19a762d1c222853f08b207c42578b211269387e1c08e1e9fdf0e041f487a51532003a506c687084228327f6c7bb1905283669d823f042628327f5c445006e00cc477853f11863fac7238459091212d258ec3e907022c7420f85d503e100be01786049fd707c429e813e9fcf040406a8a6a9f8f2f2429e4e1f93be387a535c38113be3b5409a4273847e0e04139804f16420dc211fcb4711e229ac7e38381047e252254ec8f90d0a23d24a4c0550a8204f211fcd3b14d608fc1c08a9d1292107c19888f892930ee459083e1082a18fc4a48bc9121d3f1e7f382531f8d3f9e1c08fe713b610546ee4fc7820a0db4542807e953b08fc69d8fc7153a3f9a7e3c23f1a760e044ed8415020a0dc454ec2370cd223f42d880f894d73f1c54e4935870224d420f423f847e280c1f48a84926b357c4ed49279daa0e047238a6b027124264988935178e242231cc6b91b5509de2a985d4847f0e0411f827705062a741b3841e86f315ec5b94277847e0d241a587791a760e044ed837903b60f9c0828277026a249c31c4ed7806a32e2493cee312a20c7419882f101ca00d447c86691dae1fac22286f9124d18e64ed81db047e0e0408281350ef20de413b87730efa32e401a863911fa1de41bc8237066234ec47c8b7711e93fa665c8cbc9ac71f7454687bb1ac53f9e1c08283153a377e0278dde89c71a1c2714fe583de077403f4adb80aa187456d8445120d3f8e15483b29fc312bc03f4fdf83de12bc3014fdd895e1812349c6930fa53f6e1fb8f989fb30c1417a880284a33484128827489e725442794fd7895a38a27eac5a90bfd3f4e29d8fd1895a18127e7c53d0b22263a5a7c541169d3f361e38968947b12b43a54071947a23ec03883c711da0f444758fcb9ae63f261d088be9f8f0c7476a4e97874623aa547c22f151d023e04785e891ab3cdc47547698cf619dc46a43558ed20d5428048a18b621d9445084fe947b01c41e883c70e1b1c3447548a18ebe1904641470d874623b2321c8ef1162233c56d88f4893b282474b448380aa14fc09f42d5852e0a444d840718b6214843c98a210fc228f43b0835d09fe0b5432188c10b621e4c2908a210fc228f41ae82d50ec213fc32182370df210f40e9866100e1023e04785e480e301c42d8852114421f847e187610f721edc27f849d088217944328867110a228424187410e19) (ReplayFast.packedGroup 6 0x2122017c381007202f4017806500c60a92032c0390a81018e027838100f222dc50f81ef0202003c0328047895e028a017c039017a07bc0278079008e00bc0eb84f900c623e4737831f09661114051813180622582031c8d903ae13e401c804711ea00bc05e8063023203cc47e87a50cde1af427c86291e7a181c30486f904ae34c205ec047023200bc07988fd0f4a23d401c838114062c6c1a583490fd61fb400785cb009201fc59f82530e3a0b8414188f9042608ac31f409f92be23aa031c04f084215042578b80805f011c01c81d709f20e0403180dd01aa036c0078055013e041409588b7017a00bc09841558b221812017c4af11ea1994304844511b214f4017833311f21af46808458826301541c0806301ba0354007809f020a22dc46c824f008e23d40eb84f91eb2255c6908d3111f21be43a140bd813e041403180dd01aa003c12781d709f201fc05e8f591a4233fc1768d30817b01541c0806301ba0354007809f020a22dc06d807f025e02f46e783b2817b00e402388f500aa0e0403180dd01aa003c04f8105116e23641a48a0311fa01fc4f888fb0b22093c29e877515ba108405e828305b6084205ec213138d027e02a806301ba035400780db007214f40978381054a04f40ee807f116e28641d9406380aa00e429e804711ea075c27c812f070204ec6ae813f020207bc03f8253013e003c1a488b71406236447e89f111f61e142c884ef09e22854210877700c6373c6fe82ed0426271c698409f870200e429e8d5d027e07bc03f813b0202011c47a800b013e382c1158d2b09de23646e7855d0b2223ac47d87b51c21027e1c080390a7a357409f81ef00fe094c02388f5040e0a0c46c8a4f118616442fa88fb189627c447e40638efe1ddc598404780c61a1c023409d8da2308c32c404783ae011c024890709f2111411783810512094c04e815500fd02760238049045e0e041448253013a1cb4483803900f2077409a80dd006a23bc31e836317a623f42e58c4a813b011c11780490012188c01c838111f22a7404f809d020a07746bd81350a7a00d413f863d07f63d7a023c623017a0404082804711f22a7404e4047808e04640b48adb11dd02f6023862303ae13e408c82651a72111405e81690c8502f602381670c4600e41c088f9153a04c4007834b1ef214f43c380d5098e270409c84f1017a07940ee858302bd068602a85411f35059e01c8381054a14f47bc404780720e0447e8047049e003c1a58101140607bc4a44047870223f43d28e4d001e1a1c0b34039808e2b6c01c416787020d241138d751405027e1c08c55080e003a04ec381063e04c462a800e8073075c2908039020a039c1c0809d11fa059c03f804f0342027c7ac825712ae0a2c6bb843d0a0906860eb809d11fa16c429087910072039c2808bd50ec223ac64187df068e0ee40d0416783ae027447e85b111ea14843c88039020a039c0b3850117aa1d844758c83068e0fbc0d0cdd50dfe39f20b3c05504a6075c27c838114720a241458213063e287c16f88f911b2363c7ac8d310efa375204ec0470072041408081d709f20e043d2809d02ce01fc58d8a0304a62a643b9877f001e012406e8d0d147213d413b8c4a82cf02743d288f500720414027809f04ae39bc4fc81a111f2084c46c866f0d7a18ac79e86070df2195a04fc1d7008e00e408084f9088a013c1c0853f14b2117c007824f1d1902763d288f503ae011c01c8105020213e41c08a4300aa14fc344868111f2027c04e8483008a036c00788bf153222dc0e483b91cae236204fc7a507022c6c5018a990ee61dfc672800e813b14fc02a809d013e11642108433138e003c1098166834304140808381009e08fa023c8ef007204041c0811900c603cc0d0804706da09cc1638eee808f068408c803911de075c28d806301e623f447a879101ce069c08083811532003c17488f90cde1f8c2d487f30df23cf446c8047046e362412b42e9834201ec01c81d7020a13e41c08e6f088a00de4b08037181109ce46c88fd0072075c03188f501ce0e041dc836904e50b1e0d0804f023200e447781d700c603cc47e88f501ce069c082838106922a6445b83b911b209ce13988e111f109ce3c8851b0cde1af41838e570bc21f8a0d0c1190072018c07988fd16360682031c1050202075c27c838100aa1a1c4838063088a003c1178155140a0a220d3c8ef0f4a357a0d0c1d70f2223bc28d803901ce046407988fd0f4a2e5c3f14039870206844f2837104a600e445f8ed11dc6069a01cc1d7034235543cd838106e208dc4f2827311de146c16382e9034e00e404e87a506ea0d2c00788ef1b3e23d433286090c8e1be43f985a9134d0b1e16382e9817e09cc477856f03ae2db447742c787020684797827303ae35543cd8371046e27940d381a304fe1e94501877d0ee60d2c3f9800f0df22a3c47a866516e9069e1c081a684e7075c0d08d550f360e044f28273001e0d2c06a83750f4a23f401c80bd1e3d00e60278039026909ce1c0804905d1069e02a81348343068412b824f03ae0e040d38b1b04e60b1c47784b90a3615bc18b84d90ade146c0e48c3d039215bc28d84b909b6253c06680c515a10c5e1c081a1049e069c58d8273058e23bc2b781c904ae08dc0eb88ef0a3612e458d804f0f3613e422283b9081a13642f784210932)) (q (ReplayFast.packedGroup 6 0x26ec47c8dd9095a14d42e387ed0c06278c3aa473d9fca180a07bc8ed0f821db407b872d15d22bc447e873d03730c1c3608719081210446a2829514da0ee41e287f313621be46ed40f791f223b4556876d149e23c407b878711ea1b1c4f8895f0f9a1f1c47e88eb0aba1d8c57781b90fd92bbe1dc83f708162b2c25981b1116214f430240f791e22ab4477827f14da0aec57785a903722e8c1dc80f71d821022577c8ef003e22c455688f904fe23c40698e5915cf1114043815f119d293e4768aad0ee21db41a98ae711ea1e1c477827f003e171c4588f990fd214dc38e8511149e3b3a573caad05521f0431186c715ce27c43c4895f0f9a23f429788eb0aba3bd47ed4aad95de23bc3c388f50d8e1c646148aad0f992bbe71986cb0d6e34a471b45099a521c646ec85710a1106e639e88f90faa0d4c15487c10b8e23c44fb8445010e233c0dc815f11611cf63ea85a90d820c1c574801f1c66171c4788b5f08222e8c0c487191a8a0aec5368a1d110a2e3c39e889f0cd21c42574c30711de3ed43c38f0e95cf23644f886c70e321f3447e87c70b8e1ecc556c5711bb1291e3e488fa818732547b1857b0aca259406183a5183128fe2b08e1b185126462b88c78864f0cf41e88a3e82231464296852511e214ac47783270b223a2c47a8ae70f0a33d421081190fa61aac08880d7155a1e9a286c4ad1f3a3b7a088c7850b221f4c35588f11d1623d45738cf508422ab443840d78f0a164467a8ad9098614344d481110b82084476b8e55136e035a193c52511e214b409088ed064e17d62fa88fc864f23ec29588ef0a4a23c42618519064e23d45998942864f23ec3d7878d024223b429588ef0a4a23c4261852d0a322b9c19386091b2e23e42568fb114a229043558ecb0ea2233c37c86670c8a1f6c474843d0b521eac28643278a5a1494478852b11de23ec3d78f1514fe23e2090c8fb132223f43c6852d0a4a23c429588ef148e22fc2c98e8b11ea1ebc09089f111b2290435586b30d8a1ae447c87c9095a0c9c34488750e9e151c5114ae78cca2b9a090c52b11de1494478852d148e22fc2c98e8b11ea23ec4c888fd0f5e1e3446789f114821acc3628c9b0f9204847c24a47932223f447d852b11de149447881c115d23a2c47a8a47119e3e4c2054ae993223dec47e49918a5623bc29288f10a5a14643d185c7132221c457488bf0382171c3d18ea308152ba63c787a30b8e264421e88fb0b263a2c47a86650c12191437c8ae915de23ac0558c4b11d12bbe1fb87f295d307a425785fc95cf3c5433788f8948f23ec3d7878d0a4a14b40e08e7511f212b434487c70822102c35586b30d8a0bc41e5874f0ad21be44428c2d0fb521a670a808f103103f607e8a471056184411e886918cd2b6e5a588d895a32f5c74d4ab191de2aae00f88b086570cac46c4a6b8b362ba2533c39f11b1293e3b687ed07ea0fdc7f282aa948b15d4671446b88d61ce2521cd0b117d287e408806085bf0b7c3f54a19811e385475942e78a4212e426c42e385ce0a8417186568eb71824211875a8e1b1c3447d4a158f0a1f4a502c6c712bd280e35a86c9110927e601788b093d716b467349e5837a074440c49d98abe13624e0c4d9097a12ec4b2499785ae3cb24bdc2d30491255e304862d0c520ac420843938f760e4c13e8144928307647d746cf8d9e218249ec309148924d61138316924f1bfc7f6490d91ea24264b988ce826304c40f048e78dfe10fc436886711ce28bc39c80910936201c1ec8cf291cf1ac43618ccb19ce21ca470c6c30e6d234618189d8919323a403888f0916f1eac1c0489d8f763012424cbf112c916ae2d588c8906719a437f879316ce1d8c573835f173e1f82418c9db15dd1f5e12a8aee8beb14d42e38f991e46282a0ddc1bb07b217d23cdc833146d050619e83d10f760e4c0a089b486ab2cec1aa83608477070c2968cc10ce61e4c1218667177238d421f886504761fe465882d7042e0d844358c48835315640d485d48f173e842ff86050b963f82399c6b90cde346a392c1b513611a5e7848f810bf51a56261852f09e1190e29d8f8a8c7f1a5c34a461d913a3db22fac0ed0af216d40cd45e1884e008c00c8128819f1c54354839b0fd50296293801f1ac22054401882510523b1c26c84db0046029406745c9895a1d4228dc01f01e5142e20581b11fa513064d787c50d8a21e2249c619069a1e02235c62918c2182438844558f621ecc4394021802a0084135443b868238ea144c68700aa25245ab8288881b16a42fe4267904e0c3c133881901f603dc1b044078f2619b44cb43ff895211c21f8ced507c33b1458b40638972150403d805100c625ec09f43a18df2315c714416984ae1a040b4438186923aba1b6cbc51f4238a21b5c23716ea095a1b4c5a90b62164429d8ecc86cf1c2c12083c91b421f5c3f042518d02094218bc6191f7d035e2cf80d685d31e0c73442db8b12299a163c4b90a3616c45ee42a58a7a3c42056c0ad01e21302139c4610a62111211fcf2b164108d625881e0845708ac7a4841e845707cc20f42119d1e3ab4278420786fa0dc420f850b033e002400682351b09069e20f81eb076d06860d2855a82d30df41f38b2113b62be20b3c61b0d51057e34481a0817b161471440658cfa2342031c07f1d8a07bc7b2813d087a36fa01cc079033a) (q (ReplayFast.packedGroup 6 0x10b4475471191de30d447c463b8cce265447d88db080e1d94303866d12aa090c3c9864b0cce047447683a3075a23ac46c863b0dda07ea31dc1190fa6157438882130c76108426c843111dd1c46121866d04d209ac4358303079a23e4433880d008210fc61a8015003226fc47746ed8d561bb438887388e9314cc2618de4823b22c408e82430cda03c44c2411d9162090c33687931c6a2614203864b12aa1844088866d0486047416680ed087e219443687f9100e00f40108c868d470e2420f450d8dbe1a0c256878305a21d543a58f910d461d221acc5910f0a130c286411d989e334a08dc11d023600841ac82cd15991c4618188d88627182437f87991a0e254c4f5843f11ce21b4433885118021cdc39c849f0625197e5c587dd046e197a383c30319c11b8e735817f1bda0bf440142d385a62a0a2d0cef10e223cf21cfc169073d0b6e3c282da8b1b12b433e8eaa847f08fc0b4424788220bc4123454f9a0a0752255c4ab11b111ee2e387ee87ef108c5888f62814b02941af43b387621ebc7528c0b191610421d8c7af1b420f244b443a98a76250a196c54710e90c5e2638d131ae20c5a123c55d18ed091617882ff0eaa079e37188d88107070c094817502e217a42f780831efe11ec2a7881083c32b9447d417997b6036c6d989d508e1053e6a08470826339643b687e90df21fb40a788ed026223bc3c388f50cca18241f188eb07d223a419e8a0b01020cd41dc8407119e1a245bf888d0d5622c457e8629004a0912098c13111f61db43f6814f11da0f8c47587b507d223a450584b1066a0ee426887890d061d543558b6517c23c8c47885411eba22c20a7c13111f639643b687e90e3a1be40bc814f11de1e24311817b0aba15b45278ecc82f729b43e487cd16262dcc3d8847f004632820a7c76d0fd21c743f6883b0ee2053c5278ecd1e123e020a7c3b912ea22fc0a789791161053e6d98bdb08e237c40a7817a82f31dc43b68519022222c439e85270a4223bc4788d950f0e10f43cd88f482631db43f4871d1cb21fb43c288ef026205e4476801f1162078428c85270e79078638383b282f31db43f683e311d63224474833d14160cd472c87c1132a18243c783b90fd21be420388cf0d1235bc1ae8213046e3e5a098ce590f8226543c287830eda1fa438e86f90fda22fc0988179185d04c645f86650c1223bc478844503ce23b400f81e111620fcc1fb8ed1096223a43338131119d079e2228a0b03ce0cd464488e9080e233c4b08053096200c405141e191d623bc25c851d117e1e3c1dc801f076622c4323817b030a0fec474833d048e1dac1af80a50f7a1efc2b583b11362390c46c417b88060ee403f83fd065a00bc46c8b9b119d05e620187a30fd21c741d481790ee21e14477801f116214e44e981091d9d05e63d1883b07521fa438e87c10b4211c4264858d0ab6053c3e9817902f605dc03f87470e8a2b640f08a53023d1a763e088f5132a1a74168479b8f1e244a39ec4ad0e791c1e1dc89748d3b16342d084708767007c45883b30aba16142ca8c2508e23bac4788445097213642108715149e12b422c875100a21c8403f8fe50a110ece1d988ef1d3630942e18a4f1db90ece256801f1162100c3358fe503ca1c7434e876d0fa61b9c61283b30b860fd43f7469d8fd21fac2e189e3184a1d42335ca4f0c09191601788e885271c1c149869c8b6b1a144c0408d867a0eec046422d8d0e08b463940f98cd61bfc24f849b13d616d407c87e10fb609043af87610f6e33c43228885031a33422dac66b0dfe127c24d85b10b6a331c3078bb119962bb22bcc5790ae22c222bcc3d1067a1ed44af8d290f35066e2da83d9102a15e44ae819a9403163c23849c581e234cc638494181660d4228fc0f10a3e0492445c4ad1d091e7675587551c521714528422984522362138cde51d06131413844878652106c05142b597be136202fc2b5056e004c243805e8e331e7469e45bd845a23622bfca0904c5152e36087388a13172c3014485936623ea21ccba10e6d10363078c6e873f29f455d429f9ee63d6412b8a7d165106e646c839f11d506362d98f4c831335143e487c70aba1aac36386cb11ea26c4040818911de15ec7e088be831314f43c384390c0a17fc4c784a90b96170c007847100fe187c38a829e81ef06c4206408791da35140dc850909f203dc3e08719010e2c243e68a4711fa1aac36386c10d961ecc47a88f9110a2ba47748a0115ce22c2043c8ed0a12293c2ae818d031211dc2bb857d0d9611f424288ef117e3d4c3e3895f0ec623ac04383070e821ccc15f866911ea084c53a408791fa23b40dc8509149e23e42568aef0c0a27dc4a080871476233a0c6c55d14da152c47787c70d561b1c36088f5137627120c4c55d11da1c646a281b90a122214400888f11162ba477488b1031226c476081c5135622fc2de8aad1f8223e20c4c18d031206d45d1857e95d3102c20883c51d812ab66a288011116221443287190a121e4c360830716be1f1c20484110afe1d841e28ee90a3a13fc50e84410cd22e3a527c5410a762ac20dcc8ed11e21c645278e5d149e157429a8aad148223f43d185c71d9a23e418381b91f6a23bc3378e8b11e92ab629a86c70d8223d447c8e8b095a09fc2e385fa949f1c643e08b090f9a291c47e86ab0d8e1b0436587b30f46) (ReplayFast.packedGroup 6 0x1ba446c435b8dce2362194c32911b10bce2b689af07ee1f345898d1f14da0dbc5ec8627084a221440685ef13ca010417c826e8483136c3b2897084371e8c75e403f807e27a2076cca305e609044cb8920807b1e4c121866d000203b4135886b194600f46248e4106c232c41d540ed848638d410d82150ff22194076875906b61924078843e81db08541218e3504361fe416b83ab06c203b456683011d250eae16b885310ca007c3b3833d0c9210fc42c87d903320f72187ca13087a2492185cacb12610a6e2188b091482157435589450751099e29b85fe84730bb43934223899e26da0fec61f0535062676d81990cb105e602a828282cb1e9c64684430d02094452c800e829312ec2d687b908c61e343ed870317da306c4348bf113b2023c2f4880310ba20bc0118165014e1fec11c814882371bfc00040db822222c2009c11b002607f461080db115a23ea06dc18904ce004c0fe87930cda000445f88ef02f214fc06d417984860cf41b0897d03c62a441e780e71716285c01d826d11f605e43da878711ea18241d58bb882f314fc0bc868d023a324206dc8f111de1e8c121833d01b6130c3a487190c1223d2009c11b03c2004c1d681fd8cb623b2009c8d904ce1e4c336824302360cf44be83cf07720d845c58a9100021be43f78ac90b5223c429080f503fa09a413583251e4e04741e686990d1e1fec00982bc83fb0f3c10d82150ff61e2418083cc8313099c19e897d07721e4c121836100021be4564818882370cf44be83b904862e2c00086f9023623f43f785c7067a1e4c1b08189916203c4478411b84862e2c47e865b023623b208ec303061d046e08d88fb03e2196c1218b8b0f260cf41b080e7023625f41dc80010df21fbc2e1811d0b8e172c2d4866d0fd623c43b680f50972147431f88350c8215043b587bf031223e40fe86ab17ae23d457e8c9f042e259c31441fd8fa615741d68b6d11b202fc1818e5f026d06266128a510b910476477811d11f623e46128e9a823b23b447788fb15a223d41d6886111b1046e19e879304860d845c58a910cb6000433687b50236047408c81890ad20c2c53f87c71a2a26cc7308731110a21e41348c4f104e2104111800503fa38f407d43ab89f61daa0c4c33d06c2039c47688ef03e222fc29e859301b618142778451026d047608d879304862e2c000866d11fa090c19e836101ce25f41e783b917162a4432d86f903120c2c4588e3501e2047420288d91a8a3a4c187c30103950c2e3da85690f8e1f24347857d1b35062637c82430df622c44d988d901ce03c452b811d080a15a473089b0823b245448b84c30a5e1e8c2e3851082371e4c3da833d12fa0f3c1dc824306c22e2c548865b00021be441b8189023a31ec4d988d902361014476411b80021bec121866d0f2622e42958a57136212ec65f876b0c22046a08ec8370f6a0ee419e830f11b20c2c08e83ab11990c2e37c8793061610163f785c7075622bc07888c4861f0aec6a28a6d1b3506263c9833d12fa0f3c548865b0312099a185c6f908f61fbc48b85a9097214747928cf8831323b441b81f1191e1ed43e088d9090a29b40c488f884cf090c5c588fc823b0eec48e40018616000420283b9179a047418580010a6e1e4c2038cef0ebe2672122c13d015e04fa000c30b0002199c122866d04860c3c1368303061a11dc46c82fb04d6084c08e81190f26101c4c286070ece184407a826710421fe2187c2450616047408c82430cda2024187861d1e423daa404c245061a23b4122830311b200041d688fa88ef236449983ad122d0006122880900021014121866d130a0654187811d02320c2c40e82fb100e220418184070c1e11dc39b86bf139215a464844778e6a128423b8d02903b0c3c39c873f0d7e1284790861c861f0c3c7364001823a19b41218119048a10143c98985032a101c30887670cce09ac1368303061e207417d8803105620fc41d80fb0002088a41dc66d0486091413682fb080a26140ca830f10060c0c46c826b0426101c30886070cce0c2c07a87fb1043008401289bf11ea204640888ee901319b4121811d023209142028985032a202447648118862190c5e7480987860c3439f826d0116392430e424591b623e44048245088a0c2c08e80870a8212b47a288ef11ca101a404c8f1088a0c2c08e88db0c4623e44dd8541095a222c22b8f450aba108459b88ee8fc312b434187548a1b1e1c3bd8ce51d4113ce68984f2848b1114185811d048619b42868933128e15042568667127e3d14341892908be1f8401d891b048a09b23f0c51d09721504256888b0d06157458f464b9fca3dda286c8f90cce23d418582430cda143231dc6d50dca170c238430b880e1d7c3c9830b0a3218ec67785a90fb6090c33689850c96039c21e852711de26a43dbc7a311f91c4660688d88c773d0c18544058cda2552185c2430cda1e4c4c284070c9625540ca86110c760f0c38880f509fa1e24186830b080a205c48c4789989e09b43fd8d4910051c4633689550c760f0c1e384070c22090c4c281950f26192c333811d02321e241e183c704861c4420289e504d2313c41e82228e2320843888ca68f130bfc627826d0f120744388c08b0e22224c21f4789902e202402047119d2a17b231dc8db080e1d7c303863b11122b8c3e388ed19221aac3608710885b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c00688fd1162088c6e583a30f1a0ebc45f86d51d361a343e0872d119e23bc08888eb019200f43dd88e90556054410e80ca82a31b5474d88ef1b961cb447a89bb0c2e1f8477f8d531546106420a8233040a382a065c60912e6032c0a88a810729058604a822303e202541d78dcb0daa11b40b08537095a3ec43018a510ea21c5c03f8a53110e01ba0b0c09502c20dfc09781f1075e1b5474d800d095a1504404807d020a277409c8d7b14aa09820b0c00d11fa1b541d18161085a23a2160ce9b11dd088e256867d14dd060e30586b50c55025600688fd0f1a30940c180951b963e3c16883a3075e106420d847111ea22fc475847309523ddc111821d0f7638a43a88519116216a437c87e5007e0ab41e983d513620aac29d88ee855703242a840958306309423884730b2a12a41d78aeb117e088c00688fd11620b441d180651b961e3447a88eb01b61eec04a83b9082a105c1d08750812b003447e821d055602541b9823704d20bc43a882eb04550aae6238cc105e2350a111c5951115060e6128161919e038e1988eca812b23a41e8833d064e0a5c1c940658ee61f4a006c00d0c76060c04a836d1e0a0192006c00d1f220254445809501c605840c1836d0b96294476588ce830700347c84161801a3e4404a84b314161f4c032876d0b9632b2071c4ad012a060c7d082651d361f0407181610be20e8c08f4161812a00347c8836c81c70254256818301c605820c1c32116a5058603f8fa10a11038e04a800d00f63e443c54095812a058474d80e30b2a12a45758f7703063f9410dc8b111de007c47641838e3a0b7c3a841618dca038e04a800d08e2170c067c5851d99025652788ec80cb1fb43f7876d0e8a1f4a006c7150daa00343f4876d0fa601942fc82c080cb1c5400687ef00ca0aac5054065801a1c5436a87ef0fd21dd4354839b1bde1e9450784ad0c05003636a87150b960b9437780950b3200343548b4d0ede1dd43be8b71079a025436a8715001a1aa430b8e9b1dd62c2c22282e50ea2172c390807f013217c422c848d001213ac2cc88bf0aba29ec08b813701c5003600687a50b961c5436a82e50ea2294418f87211d3629c403f8099012a17c43d08eeb088a0e142cc88bf0aba29ec341845909d60582006c6a70b961c5436a82e50ea20c7c52887210dde3a6c775846f0fd601940c180cf0d1e0ff40068349044501960328e5304b636f415041838f0602542cc88bf0be2157438a86d505ca1d442e5872100fe026453d831f14a21bbc74d8eeb088a1164275848d00160a846de838502c304fc071c8b111de368c10d40958e2a1b5417287510b961c8403f809514f629443778e9b0fa61dbc3b686a90fd6033c3478fe3001a002c0b081831f82038a172c5cb0daa17cc25987d300fe1dbc3b682e485831b543a887e90fde1dd43b68f1b0d521f4c1cd82c10b323f8a10dc21b11e120ee41d88fc907b23a404388fa907703cc476483591f223bc1b188ec8917122c202482f8a4a1b1c3e5855d0afa3f4c0d8858d01d618243c4482b9f0e18a2413c4c30a623792410c4310c861c4240eca511f89206e6ab8e9a90232c1447e47f7848a1fda0f2c1e5117d013e02782451bc120263028de90c051fd62ae85751e9613ba092c987024910d621a8ad28f531e1c2188b1901aa131c66c44d38f4e134a18bc67b0c2a354453983168b27164c45f41eb83d622fa3abc6bd043a1d5c65182ad18b21ea412647d98706233a155c1f305551ee670681288f4714b40e782468f1318ac314822104321fd23adc47d10e91d663d187808e9319a41838fb48bbb177434a45ab8f1a304a162cb9b05fe19d416244d5898627ca116c3230459134e1288c8d001d0bce339801f0a4e0bca1cac6c912c90d0e2d58964864b1ef44b142178b763b2a031c07900c5080e3c786650c121b1c314876b09a61f2a0a8c609118e0e5426a8c59068608f410b84bb155211fc192820302a11cc619e8c688e4f004c475471184521c42075c0eb0182048a38cc53b095a1e1c34184311e8a190c38c8a5f08e211143708bea8e331e1c7c446fb9b8e380c22a463383ce2b6c3198cab0066270a2bfc3ab08e10a2e2bf828a8deb00341a58e88806f01e45bf8961006e123a054c0a910351aee6c9897b0c8d1a163428e0e89d713ac01a848c89b710cc29d859109d903f640a80fc897b12f406284da8c5b10943ad40ef97e618bc554862d0d7603bc30689c0819710940658aa88b6b204446c44878b6a2362116c22d11b10b8e24388d885530aa417146f18552232a0d3c2a9034d081e15482068ddf3e8c46c46e995362362118c23111b11b9e1548b8c84670aa411946dd9a9e2362034c06911b11b6e5e088d88daf345c46c46a59a4a236234ccb8711b11a3e15488dc85870b0c46c41fd83fa2362320c8b311b1180630088d88c7f23cc46c44d789ae2362313c2a90d49187e5a288d88c3b1bbc46c45c993fe23622d6c89511b113ee71088d8899f2a5c46c448599ba236218cc31911b111ee5ad88d888ef0aa44eb406780ce2362160c2c111b10c6e18d88d880df0aa4037429d853a2362231c6dd11b1101e36d88d8880b0aa437a432386462362036c2a900d90ce6154833885470aa415142a185520a82035c06b11b10fde37888d8854f0aa415343cd855225aa1dbc2a9076d0eb636b88d88757) (ReplayFast.packedGroup 6 0x11ce3c3882088cf1e14535439f86fa0e7a216c5411f190ffe2a08fde87df19dc66143cd8c2e3ae21d7c5bb0c810e861998b7e854f188c153439b83ce121a1cac37f13b90e3e3c28fce86bb3d6466243558daa393a179c22f17390b2e3d58580856b1494078835481771b647a840b9822e02e405d427f801a23e20e8c6090d7a0c1c56386290e8206d4211861282e314343d44145803e23bc27d823081e7170c47e405b82e205d402d814481a703240e1817480bf1e1c2368494803b05ec477801f116223ec07988eb003a017c01788e91c9630aa052c78d17fd017e467801d01e623ac477817b11f609fc02f8e27157230aa02fc05f077225d4615405f8a4e27dc32d88e90f4a1fb42d489a71855007607988eb11de007c45880d300be39ec18388e9005e233c33a801d0d86126c3a0401d814a05fc735830708120ef440388a70cea1b8c42f8527003a119c25d8bf10b420ad200ec30708120ef455c8e6b02fe00744d840a582fe39ac1838409077a201c55c855f0ad62f0c00ec6b10039017e47780f311d605fc13f817b11f6007c45888f900be15742af856b05a223d416581d1014a00bc62e88e91cf20cf41dd8e371fb20d7c19288291d8d029647a88cf1c6230c415689b080bf23ec475801f1162100c02f8fe302c61a7405287150f4a00bc3f588cf07722e6a02fc17f003e22c431182cb03920744052802f119e38c417f821d173630c4156826f09020ee44d8805f13ee12ec3df838f0f1e2892052cc5d11d239e419e83bb05ea0292165c01f1162378c560813191d200bc46740f391de149c00f82f3117e15bc0e489a70bde16a41ae80f311ea23f41ca8ab912ea0c1418382f50772066447c881710f604c43f68c0f09461de421182ca872b05ec1c9cf3711f50d76477852705e622fc2b781c90bde12640bd88fb0c463cdc2088ac105e20c1c46788f903f62a743aa42f382f63cca165cb3709b223c425b8758837b21c422d417b91de34bc47785270ada1f243d88d291c662c4c23f8879037a05ec4748cd70786348c6458c7f100d05ee477801f1162149c2b68b731c6600bc467817b0d720db20bdc8ef0a4e15b4179817a837b15b429387c91a5238cc58987630f6211fc2058409110a06f400f89e505f2233c14bc9f911d106f61ae82cb13c9007620881bd1a3e30c44f289b110260a5c00e4077902e01dc42d88a50bc211aa1c2c5691ad6380c50f432d835a04f214ec5df0659059e14e8166819f0d1c067436f8b8e23f21b6c56d16263454700836f0046310a0a4c55f02910d1640189b10ff60a5c1a28be486b3131429e858309e107be2a0805103de04fa19bc03108b50bbe35a8db885cb12c476c427384e6116a16ac5b10a462f7215bce530d51017615f82b700ba0b52153c9f5076a251a151cea911d509e6474807110e1099e3d78c82847f23e4111c00d11f5081e2c588be82fb3d642218c8d0dee1dc426483b5156501163bb877b0f76197a016c0dd06fe011409f8cbd005a1dcc27b41778f0e163c53c412b91f6038647587b514fd032e2e0826680f71c6c3a6403d854e0bba006c03d0b0a12b400685c11f4d003601e858500f6038400688fd025622c40bb88bf0f1a372c16887c10e5a05f407183a3040e23d447788cf11d608743dd80ca840f12b403d803d0b0a19f43ce417d81c204ac458825902fa088c256812b007a161403d8dcb05a20034198868911ee08fc6c08253040d09662958f948447038447784ad007a1614070812b116205dc45f821111e223a4078812303620cdc7144211819223ba0bec6ab007a161403d8dcb05a208440be8fd68423003447e812b116200f42c282d100f6372c07086ab11de05dc45f878d0e5a16a40fd8e310a5603246b488f1119e243421284b903ef31645fd417d921a16320bbc3af00f5055e2e28998825700f42c2888b00f5038603d803d0b0a222c070852f06b1038629d803d0b0a0b4403d800d075e3a6c35584c50f0a372c23789d51d1e08442568fd31d3a03842fd81df03e6106c20b858d016618847ab87ad1e5e243203dc8ed001a23f403d88e9078e00f42c2850b025501ee01e858505a2003447e81510a7601ea099cda9117d033e7ac8d7f04f101ee01e858508de033c08c812b0f0a131474d89d51d1e0d6c2568fd3197217ec0d8817d0b8a15647f18e9d03ea01ec151839d0772102c476412b807a003447e858505a20542067c00d007a161416888b1019e155c09581f7107504ae01e80cf0aae17144588157001a161416884ad10123f9441d8785131e206c4ea8e8f07de04ac0998259001d033e067803c82af00f42e084c90f56055c45881090a6e14420abc00d02ae0b9401e85850b8213242ad81770bfd055e00681570f0a088a0abc119007a16142e084c90ab600343e9835b1fc6055c17285ff1dea07d2172c52f04450b7e28d88ee85831e345114115833e2c9c34a811482c314f4325403d801a00f40b082d10b22088e13f88ec819719942958a490d6a0aac065415182a223ba0b0c03d02c211c437282c1007a003447e84d102a1058636a8e9b11de003447e86d51d36054628d88ec812b3f9429b8b7a807b00f404a81510cda233a0a8c03d0cc205443c1827b044611c20a8c0951c6200f204acc25012a3894198803d0cc20ffc3aa4095807a1cb433289f501c500f604a86d502c2)) (q (ReplayFast.packedGroup 6 0x34389871b004e12c4253874500fe019401b844308e2194432987d30ee22ecc015837b119100de03d80270e8a019438d84b100fe129c38983a3001a1f0423887d30eda1dc43c28bb30056015c0d185cf006d015e03d871b004e12c403f84a70e2611c43a287d30ee200ac5d987850eda01941d1800d0f82145c2ad819d006f232447b8df7023d00ae0d681a0804f1c4c03d8c210cfa003401386e50f9e1d1c0158037020e02bc29880b3025a015c3cf8f591a8e344c27a8f67197202dc3c0864f06f6104c1bb40578a6213a47b7845b08e202c402b80790bb104b6219847108b600a44bf40b38056003433e8c2100f61c4c01386e50f9e1d1c01b8107015e146435582d11b960e8c23886510c9a1124262897f0f0202cc7b7800b06a20da447540af88e2208c16d84c508663dbc05880af016613542ec80791766068c02b841f08be0e24328865306f5041e01580270e8e1b9438d871300f630846e588c30a7e3b5403784711046294c2628fe900fe2ecc20f812d09aa1e7a01bc02b004e1f3c372807b18420e8c33e8037020e14fc6ac410791ee003403680978a621aa2036c8f70f3d00de47b871308e21944329864d098a399c75b878101663dbc00583508057003404b88f704f2025c01387470dca1c6c389807b05a2372c33e800d0f3a00c401b8c73070601540158476806f01b42384031806e258420d80310469025e01387470dca1c6c38986f900f60b4461083a30cfa00343e08471020e01e4105879d0542150c264811f012e116c247800902b6156c2d488eb0f76148a150c0791daa3b1419b80a284170034610871b004e1d1c22188c9021e3b541bf841f07720e8c006813991d62f24478410780fe041c221865311920e54087c8b1042223bc2b787a111e1041e3ce806d1daa14e44648b2106fe107a036c07f0a861e9c26485cf021e268a013c71b00f60b441d1867d001a1f0417280650eaa1ddc03f8419083a285401387d30eda082c3ce811f197a14e446440278cfa372c610807b05ca1ddc50a8755083a106438d807f00ca0e8c00687c115d6082c150802700da333c083845f0a72047a083c45300ae144c08380e50271009e2178497004e116a150c8c9197a042c6a385431d22003a105c4430ca61e8a03dc67d0fa2082c190807a841715542c4859b1b960e8c10582a106aa11c2105c00d0aaa16242cd867d08e21c4c1aa8c99041609e40e9455591de1ea4006867d18421e9c22185550a721eb445845558aaa2c942d147ad801a149c3d484430aba308433e81c3042227342f7842109322fa422d47a991e2003433e87d105ca1574610879f0f4a22c40e189a08f4b3d6465e88ef074619f4006877d11d61eec16347a39b8623223d0c52115691e7e464800c8f3b115c6bc845e821f043c51647978a4e247a3c5c8b104223ac2353c4d50d4e3bf2349c7850b121a4c4bf47778cfe2a7a3b1c56f18410f4e33e8992828316243c283a311d630843e986ab05a223d46e584c5028223a447b8369119e38c416d821d1cc50da6006814311ea23dc29f8531119e38c445888f1043a0ab45d48bc903860da41e98f3e816f02dc56b81ad0bb11d762848f408eb325d47a044d7801a2a820a9cf370b7a29d447d85bd0c3a1e1c300847102a6135c47c41538f5e13143c686ff16ce0f2c1e487db16ba16a410381528e7b1d2428487c28e571edc1b7855e8e5314e422247238f1a305c33986bd0606304c0a48bbe8e4316a40738a2c8e3f19f451e415382a6156a38ecf4b18991c5606f8d128e0f1aac36085bd0c691bde10389d48dc70fcc2ee46b19e96164c27746a98986135477e8e99035a208c2eb46a7835a175a34ec6f90bb91a5637c85d281b3012c06c813e8d1f16a42fc406780ce028a338c4b9177a140a11cc60f047217e232fc6f90c1d0c7e18f8ac28cb70eb4377464b8b821772320c5c100fd18ee2568fd30d1217ec0d180f3063e2b847b3416382c63f8a2d1c1630b4516960b185a483eb058c0fa43b782c60eda072c16301c901be0b1806e80db058c036415d82c605720adc16302b507660ec88be83d307a445f45998b3222fa2cbc597117d161e2c388be80cf019c45f40d981b222fa06fc0df117d06060c088be83c7078c45f459f8b3e22fa2cec59d117d054e0a988be8baf1f542eb45d98faa1762319c7d50e5518863ea87288bb71f542ed46138fe623f2307c7e911f917e63f688fc8bbb1fac47e45d38fde23f22e5c5cb11f9174638f88fc8b9b174447e43f587ea23f21f6c3ed11f90fae1f588fc87f30fe447e43fb87f623f22e3c5cd11f917162e988fc8b871c8c47e43e387c623f21f4c3e911f9170638e88fc8b431c5447e4595956e23f22c6c7e711f90fce1f988fc8b171e8447e45818f4a23f22afc5311335091e123800c8ab31e7c4e2419b8f32066a2abc79719d90cce3d1800c806f0ccc01b40f98f2a03e2294c609193d0ad63cf82b48a471e343ed40d78a76035a167c7870c650476167811c8a3719d46c6450f8f2a2282285c677151514260e08ac689ef14b45f140d38ade034a177c7bd05dd13ae3c285dc8527183c14944db8ce2234226cc6710e0d0fc62a0873c833f0dfc1f84039833e00e225dc5211f8512a600c8cae894719e428744958f5e1f721abc75d06ad09ee3c1827a892314a442a448d8d621242243c78509b5) (ReplayFast.packedGroup 6 0x17f40f288b0840316e42db8b49100e1b1410084c086f728843c7851919fa12b400688fb0fbe16a41aa88ed166629a42fe435583e2180a07dc4f9088a233c510815f19f9008633682430876008407d843f0c921d9c30887fe81f721944368cb1105a03ea16ccc1b1431091e2908ca8828711bc23685a5048e009c2d18785074623ac1bd801311d20d546e5872d09a21574346814301b6148447884c30f5604246728cb90abe37dc1f385d6828723d410e869b028625cc4e386c9077a071c16c8eb2877b359c02d80231f0d0e1e0a1866d0f1e03b47598301038e09bc04585ee86f711bc23685a5048e009c33686d50b46372c34685a106ea23a4000824306ee17742e987750f6e30d42ea88f5030a087408ec11d04d10dde03c841509621d421bac3e906e90d56237846d0b46169436a835486eb16042ee424788de11b42d286d50b46091c1aac6171869091e47681c908de11b42d287c1048e041c29085a111e21edc74f85dc848f11bc23685a50daa1f0447681c9020e16841234351828616ac6298bbf182a20621a6c58b00f20aa219dc5370b963b0a0a5c01f060a3f6442f814104320884566814b024d050657e8141138d0cde2e589da866701ec379401186aa0cec1a683510022003c615834b155e0cdc4744011866623e41aa834d0ee60dd43e9888311ea19bc355833b11d6044400f8779002230ac62f8c3703822abc5f38f690a8a0ee41de85f90bba200c2d480f30df2217c7408439084e31821bac33b11d60d54088801f11de1de42ae85910b3e073c5578be70bd20ee4347435186760d24474833706a10cce1aa834d06b60cec475801f11de019461583330b3616245f383698b4211c21a6c33b06aa100c00f88ef069a23e400681cf08160cdc474834b0692003c0b180df0b3e0da21a6c33b11d60d5400f88ef0efe1de43b9872d1cf60c1c73b88e90812267c2c8834b06920ee41e0800f01be177474d8e190d3e28ac202433b86aa0dd419d875d11f10cee1ba840302320d1c1c388e911320d341aa81110ef21dcc00681cf06760ee41e38f410bf217745608ab90b5217042ca88cf05e217a4131855d07be36b21bacf3706a90d7e21f879a86ab23ec1aa889911d602ac65c88e886ab100c1aa8347107a3d6c1aa88fb06be0d1c47483c706ea0f0c37e8403107a0ee43bc8b5f038223e420885dd0bf21be42e085950b96000403f808112b50dd647d835f06aa0d1c47483c3078e044437e8403107a007c477877d039e15346948c6501be0dd447a8145040e38621bacd6b1c0622144d8888f125a022469b85be86ab23ec00f88ef11d61ed43e4855d06aa2b9406f83698866226a1aac01f11de1dfc3b988fb11d61ed43e4855d06a90d7e00f88ef0efe1dcc55789790b260d565278e8e86770d441a7800f06762b2c478801f11de102c0e781c101be13aa1a8c01f11de0d4c19d834d18ba23ac56588f112f20cec1af80e70e5614bc3dd8b070fbd0cde1dd88ea86431d5c26c42dd866a107a157c2a90bba107c2e18338855316542ee42a187d2107a141c9fd07fd09e62718fbf0c2e39fa11ac00b1a1e0b7462a42258ee2132c112420b886a134a0ffc8df0e11075e3eb8ed4820f041c47d40cf88060ee41e380cf11d104e647c878d11d60f046098bfd17ce102c2048f071162389c1868845005e07fc4744107820e04e400688f905be164447a8f370a7613447d48f610e86233c37c8681060e252c4d583b911d20d1c7ac8c9704ae35fc32e8a4d1a6104e600688f90272242c475413985be003447c88eb07822ff409c88b117ce30aa0cece13001d04e62c8800d071e230c007840905e2389c02a86810db5041e16f81391162073c47a8f31033a3cdc0e7852d0f0a075c2ae859b0b12167c2f786a708e2359c55c8975020e1a3404886c91a31075e2988ad919ea02fc210812301ce13543328956833b073c29688f10b6217b47408f371e822b1c0ce413982723d040e481d711e201c4474802f0469075e7a081c909f2082c0eb82359e8e233a105c8e9078e1d6209cc2df11d60f0429f8785027225d4261859f1e9613c20d2c97509ad068629881650d51067655c897509760bd41e58abe82831b242f0412d86de180a08fcb250f39041e57e840b0822086411083c907960c14157880302e605d405387fa80f7003403d88fa816f3e0447740b386de1edc30740b18b021b8a057c58b0bb901ee355855d0f9901e61f683eb00fd012634484ad137100260048049050600cc09f81350a6e045a036c81108e1015e59083e5082a12cc3198752807b16041f485f8804f009c01bc58b0b2a17741f68a5107d60f4c03f40278cfa0e8c6e580271d4e00dc01e867d1eb23264238861b05520d5201ec00d08e233344644037804e372c1d1846f006e29441e9807f007a19f400688c90886074c11b88eb171623a201ec25d19320f9401e403780f630840068037035a06940158ad709922324082810e806f01e40068057098a132401b8b211191015e03e802700f619f40068bb3015e00dc03680570a7e3b5416d844b088e04f420c875280db01ec5d980af006e009c33e800d0f3e3d6432a877d1bee015e45a8140806f009c03d83a30cfa00343e0803700da015a057c5cf1459015e4648f590caa1df46fb83750836047a01bc0791842003422188c9021e1e94478402780f6))) (q (q (ReplayFast.packedGroup 6 0x139a049c1190a7613cc73a88f90b760e4c0e581e90125031645888ed00ce19141a9883d11f623b4062819700ce2d7c47c853d099103160cb853d11ea144c062415b88e203cc0ad8ad683a3072c1d68216832f019c1c588f5032e23b4477801f1162191400688f90cde0c1c35e801f11621d0424c854103a207942cc860483a319bc79e86f9060e10247698f6907720744057419780ce23b4477801f116200bc47688f511de007c458819706de02cc3db85f905da1be427c83ff00fe0cec21e879b10e1065e474838b120630ac47688ef071623d400688f911e2147425c8f351da63da479b88eb067a0eec7038325081626c40cb87bf14510fce0798e28871723b4477801f11620e2c476806707e300bc41e43c980aa150467d8948871723d4033838b11d90e4e25684d71d950e2e477801f116223bc01788fb071615ec69388f90b761f343558eca871713cc474416187f62d5208fc581023d056e2c8853d071e056a08fc25308090316358847b11f1019e467806711ea23b40628161023d072e29d84ad0d2e03cc500809281631be4058411f823e22c447d800d126e23e208fc67307160e4c08f88f900562bd4474858103960fcc1a380b106e61be45fc859487270fc41d38e650ad235ac45889b107862aba0b0c8f511da0584062823f0ce613441868fa9072623ec74d86ab18be23a439c80f30b02197a1c9c30d1cf20e4c47543a78afa0e9a0b0c8ed018a019c47a811f11f223d40e5816111d2123c0588595088a12720e5c8eb1c0e35ac2b48e6511d630c44f7857d136105863398d6b1cca2a2406880ab11d60f2417c81610002072c1f8c1b5078a102a0b0c58b10221b5c1e984710b1e05821e4ce65082210240da83b9078617740e580010b15047e6b585691cca1ccc4f38c391cc230fc39240c591da23bc00f88b111ea23b4033811f0f6e0dbc29b80c511f609fc05985f905da3f9428b40c586de23d4477857b0f9a39d435586c7018a23e21d5c78f09d6317208fc8ed11de007c47a8067075623ec478800d04fe389c204807307720f242c085dd0bf21be42d48dcd1776126421e8c390362150400686051f22047c34585d08793003471388e91cf223521d5c8ef0af615047de88ef0af623c459b87cd1cea108435588f9018a12b40ec85a90dde2eec2e0843d127509a62c080b107e60f241ce41f587e217042a140c5895a07641f885c10ddd01ce35e821d0ce614744b9826f055a18bc62c801900e62af43fc8567018a20e2039c80b113e0104039808b0e75024e7e984ad034607d40798093044616842388f670756125a015c36f0e56130c2978f0904d211c42c1802b0bfe3bd40fa42698b4202ca111c65b095611c20f4c5a10b9617cc32d41d980fa129a061c5411fa1019e46788f503b2061c11188ed00ce0764458801f11ea19cc47c86bd1e7a1b3c4868756807f19cc10e854b0d8e2bf47cf852b151a2d843ab8c950f2600fc635826919460ab46348b950185076603388ed185613c447d8aab11de164c7ad88eb12be1aac7e984ad03b207a432086ee89e330ac27888fa8aab257c45e41f78f2219cc57e81f68a870fe42e94067919e019c11185430aaa166447a81e511f223b426d84990cd5155603388fa8a87019c61588fa8a2f0dbc30180b309321be46e64067823223d447680671c5e233c10e82ff1805144e2c981e51fa511ee210873280cf07942788541095a1814301807b0b9611ec37785c11d8a019c03f44f3815622f2278c8f911ea3d6c07044eb8f222bd41b788e289d30ee434e43f5888233e21e9c3f50c95077e1e9834c82270fa41be812f0b02077c7d0825313be0dcc1a5803d06de044a26bc07b0bf5132610b805500f618ec7dd44c186fe20741db8105140d12c61bf8fc486370c6c23d84a78b960fc224ec4ad0a8216041f980b10bf217042d085cb01e63d9c49d448f82121caa23bc58103d60fa41be841f13b6172c2fc41dd86de2d420cec3310cfe10d20adc5ff03ba056a06fc59f0f0a130c56c80df033905a61dc8bc702d111b6350869f16dd117e1f185dc819716140f880ca88a712743a6444b81e600f20d4ce2900f61d42068c6f900021652002c5d30bba1edc0d440038006001406844498cd21bfc2a5443b8f262da221ac5950ea612cc1a642c1895a14ec7e985fb083a16a41608750885f1a7c30785dd07da09da20cc1cf12f2257c6948411059a0efc35b86cb1c7110161fc83728793189c1b9412d8a6e04b205bc6f9001a23ec3d7878d133a134429d83c91f421c5c05b8ecc879300341e488fa87cb289c47543df8ba6172c52883df095a1d4a1efc5d30b96294407987190d1212b433e87510d5624342d642018b2a02ba07dc20101f50f2659985fe86f7385c4de420184020dec47d4201879208043c78d991c4612543ef86f90b5223e44588623137612b438c88ef15622e1447681eb1c5201ec3a543c984020dec47d8b6711f2388c1de88ed0e323de21decb090aba222a1bdca21001a33f210fc8ef086214343c386430b6a08a427d823109e50806100837b01b5080647a8609144219b43c78b6711f2003447d84950fbe1c1438585a90b6e08043c7800d11f6125438286f911ea3814304866d095a0ef4476832b0ea21aac03d8c5915fa18a4530888b1c52087c23e88b1036207ac0758964877b293c5998cc9184e) (ReplayFast.packedGroup 6 0xac0f882a1007a172c1ba82e100fe026403988ef04d22f3447885f1027a039c141409d86e636dc1b8409b8a7a0552040c5c3015d01ae035802b006200340398bcd074623ac6e588e901c20cf42d488f10bf210ec46782430b1501ae015803100e62f346e58067001a22c40f8841f0dce01ac29e8591071e0314302811700fe04f4170845115ba1772035c02b00ce01cc01888b103e2107c17888f51842372c03588e9032e2e4c467407391ea00c401583a311d6372c033800d07720fa41f68079082e02047898c5d00e6233c47488f9152a1cc2039c8b100e6032c1b7853701663eb437c88e908e2174400088ce80e722c4039853d0b220e3c3028117013604f2039c8cf1842372c00688ef11e223e4181807280d7028401581f3116204b4018800d00560ca447a82f111e223bc467807311f1019e018800d005623d403388f907060df4458806b0826106c5e6809d1d3616443c28f1318ba23a406d88f1025616a42e98e290d3e122a095c0f10d7a140425b87650c5214ec69f409d805600c42098bcd074623d40338c2111d60e0c458837d042206ac62e825911d223c4477833d079e03c425c8ba3064a0272033c031001a00ac03383e906fe00f45e688b10b5201ac070c8f5119e23e40e588f080cf0e2401882ed005601ac47a806701c217e2033c58b00ce23a2070c8e911ea00c401582ed0bba172c035806707ee170c7c8826900fd01ae0188dcb0055019e13f8cb30fb100fe6498126806323ec01f802b11ea0384018837d02260a841918331035223e2018c0e1007e00ac47a812b11f20cc40fb80310456107c03e85c10ba617dc0d383310ea2174c0798332806323d4015803f025623e407080310d8e07dc0ce86090f1e0cc403383b711d623a431487b5067a286c3e5820308fa1524477887507be1be417740318056106c5e6802b066200c476584ad00f638a2018c02b03be172c015819d088a01fc035853b006101ae25980f30662181403d81e90eaa0a04171806b08e107de19881f703be08aa0fbc38301b60cc47e4838314ce067403388b103ee17e43db88f1170a23bc29d839283ef22c4474878f0b520dbc47880f1174614044778761105d04ae01588f51cea04aa0d4c66f05e2276c2e585d30df2152a095cfc903ed0386185812b005601e40f9803f07da276c1f180e1096606a471485a11f06085a070c02b07c623d407088f8825700ac1f1830b076e00ac03c83ed07c623d4095822311f10c2e01583e311ea07de0fb8c9085db104c01541f78d8e027a0efc5c10091013e1c1804e839719cc292821d0d7a2a54743876503ed00fe47d803f119d019e3308665086900fe03381cb05da160447a802b03be00fc36388f912e60aa2176c8f50056077c36382ed0ba60c2c4b98594861700ac47a803f11f10bb647a802b03be00fc36385a906de0bb44b9820085db240c33989051262149407885010eca31f20efc03f0d8e0fb403c81f303be25cc47c84b30b2a29440d441df87da0fa41f183b9007e0dbc0ef8a51121e24147ae893083bf0fa41b7858d077200fc10e86730d8e25cc5b081df0616241201fc21d0d8e2bf42c584d90df21774363895f0606100c1f183e911fe00fc36741cb8396233a130c5351e45072e033826105da00ac01e81ca85db00ac033826103960bb47d088f9063317041ba42ed99220dbc07988f911e22e1447783750b4211c429d83ac8397046401582ed0632174c1958fa103961a8a195c6f90b82170c0008904863304642e580f306321a8c7d085f7065624142e086ef0667196c2bf432b99220dbc47883bb170a23ba176c02b07da0bb403c4223896603cc2c6822285db00ac0f9831905da23a2130c8f5071600aa033c8fb116200ac130806706560574474432b865600ac033833311d20dfc47c81d910390cce47a802b1f920382195c067066600aa130c32b11f50416082839504c20d246fb432b80ce22c401588f506660e2c47488f9065612c2199c3e911d1019e47d88cf00ce22c401581f111ea00ac1ff88f901a207642568a5101860ccc3a843ff843a19cc7cf83fb8aba36ec742406780ce23ea1fbc58b0ba21772033c067119d0eb62c78f7680cf23d4015806707160eb41ddc8f901a20f7a1d6c3ed00f20c640f982ec87171ae44af81b880cf019c015833b94ce085a176c8f901a212cc255865b03520abe079847084d312bc742421791de074641b88ea83970cac47c415d83e20dfc1f4841f0b0213041db86e7068e281c134844b020205720cbc58b00f20aba08ac52f06de1cac08a85fe82b7027442c40c581321fda033cc91005723d447681970056003474d88f90d56019c062830702b6267c458415b801a23e42c8853d060e19bc56381b1176a1812062ce9b1e6e118c1fb8093116211c40e088eb01e6102c1dc83bb0bf2160447440939d360fdc2318f3702b5019e00688f918563d0418388eb1cf223a42c0840909d21d0a015c8fb012623b406288f5032e019c0e581d10d8e046406d899f060e0bd418288f900562abc5028e1d0f8e23c454187610a0d074608c8e7503a223e20e5c21711ea065c2688067039619bc33288f90a760bb210bc8f500ce155435586b9042e23e218fc9ef11d5024e47d88ed018a23d40cb8067010e024a176c4ad0b2a1c7c18f83330b9617ea0e5c6c70f8e1ecc7de8d450eb6)) (q (ReplayFast.packedGroup 6 0xc09788f5001203bc47c88e90cc61af407080550c120e8c475833d022623bc29f81150426040c22286290842116424c87370df2013c03c84b50bba166c56e404f825e07b402741038f0a000c02a83830f6e130c672811702f208340078103139d045e3db832f13b601e4053411591ea03bc50641138f1e198c35e86090ade149c57e821904422d64206862d097a108c6f3896481df23d40018055070604bc19886891b0e0a2c10985c11e761d32070c055070604bc0f180e111f2308408988fb01de23ba089cf4b090503be2b68d2681c30cc4344801b083d02ce05f856f010a18ac059894f1865032e304866f0d7a14b40e18afd043218a42b9893d01961e2425480c10251032e3168bca818b1b1c6d5408b9016223c02185bf0116179a059c1b1038e05ac09a82bf057a039c16486708007000c47640af88420b9a053c5c50bf1028e2e685a280ef1184394845a803728cc145400380ee000c00d800911ea2b1447c80a707e2028a053c009003a134447a80770006072400d88f9014e22c406d899f02c60bd4182838d034a0ee410086090cca02bc4748a830b0206141d2819907a601fc0608e8107421aac3c440af85ea1bf40a540a791f2002403b81c9014e3a7c10040a7803619143c988f90012007426888f500ee000c0e486090cca102c20880550d120f0c1e282f1060a3f6440c880710be229c053821304420ac41438629046e109c32384650e1d029e0e48afd138e1b241598a03084e158c011817480ef01dc4764083959a020a04dc9871a69020e0418d33101620640218c80810714b427b812480ef002404d88f50106000c00d8265003a134405388f91e261af418388b101b6073c5c7849f0936103c3a182d700ee12fc1d284a9002a11ac4078042814f00742cf878509a23d043e986ab1162036c47581cf186e104420582f5060a3f641dc82010cca14a442f81410432261c3dc87fa813723b404180030036026c47c86451cf604ca04dc083001200743c2859f1e961f4c37286d50bc63d2c29f86f71ecd020e001801b001223d404d88f911da020c051c8fb0d8e0074268808711d2028c30486651c7e1f1c3e682210f661ec42b8882a8147028c458409b8006002404188ed012339dc45840838006006c030c3f111d9009611b83648007006c1328009000623b401288f906b630ac0e4801d0f0a3cdc3e988eb0aba102c2088e4b1c0e0b344ad80910bde14b414b402591da000c00d800911ea029c04d86450cde072400e84d11162036c2b98f3708223da420588eb05fa0efc4018819100e217c40980610d5a31845f98025084d018643c8563028e020c0b980c700c1029e47680090006026c050c1c91e6e378c475409b9856000a042c8150b661f8a00fc42316b1000e47d88ed010a007c00481cf0036099447a80a111f21534296809b11d2028c30486650f1e3d6c4758c65081635ac69486fb186e356c41288451c0622144d8889f01121aec0018128814716042a6801f11de19fc2ca835d04ae195c6be81d30ede1dec521802b1d6d026e132809a814323b400488f5010a1ae42a68554810b23ec476801b00120284042409b811a22f2042c8b104ca026c32281c9082225d4166857515ca335c694895b012202142f785eb02ea05cc29080a7029a0e642df40a191da002400d88f5116218e404dc4f30c8900ae2ce820708e1006e4678009003600ac72288ec813319cc296821d01922aa4211856f038606fc5f881831f6501ce3c288f906b635043e980951855006e476802b05fe002455c88f500560874476801b001219cc00e87850b3e01cc47c87d3116230947a5869280e700742688673043a1af44308afd064100ae00d802b11de1e144768009185601cc47c835b1a821f4c04ac59b028611c2039c00900d70c3455c40418ffa0b4a015c4d10055001e29386730ade137c25e80ef08462fcc6298afd18b2001c3fc8965108e202c020826f04d60bec12687fd0b5e06da033c5d102cd006e46788fb11da002447a818700363d6c4758d1f1ad6380c6948c3102fe26c200dc575039225d42b489af0822347c70182f9136206445c4817300360e1201fc1091af632e4553816107f20f82018c07f1d8a028a015c8ed003a0022005c01d11d9002647a802b00620034033806b11f200246e583a311d6046435e800b03623e840898417083a2f3404088e901b623c419e8afd01e210ec1098237007d002e035806700620034015800b1d3601cc20f89db063a172c2e985f917a6162a039c02b0062002c3c2800902321644033806b00e604541d188eb077205ba005c02b0062019c035807300160022039c03d066e0a82005cc21042200340058bcd083e276c18e85cb0ba617e43b6858b17a61f4c478839711dd002e1d183b900f206ac1b78260801301ac0338031005622c409781f1001214f42c885ff0b960dbc1e44009805601ac01888b100ce00340f88009179a107c4ed831d0b96174c2fc876d0b162f4c3e9855d11de23c41078b4e801300c4015806700d622c40f8812f18420fb41f5841500e6032c3db836f0a6e2cd404a80b31f5a0394238800b0012098c2e840738056019c03583ed116204bc0f883c880d700c4006802b1b9601cc5e6806b007a16a404c80e111610266015803100d600f42e5837500ce07c415082e100fe028404d806700d6) (ReplayFast.packedGroup 6 0x182457e852912a61ce439b862904320c2423a84a119be026c43e83d91881022e46788ed00061f6402a854103e20e8c09e88eb01ce0f4406f804f11e212e428e80e88107001c3968003011614f4097837f03e210b446b85911d3609a42ff86f11642176c03ac6e7083d0026003800311ea020c77888fb00ea23a400488ef0f0a045c47880951976130c26a86a70a6204342c488231d1e3dba08bc8f5000e000c778821d0e5a3c4c3c686bd0b62148454685230e06288408b8e868013001c18188f5043a000c3968f130d7a149c0a480090e463164156862f08d2146c49e84db084a212c3818d1117620a640db82b880eb23d410e800700ea1b3a041c0830226001c001872d1e261e3447a86bd119e23ec47483a3025e23ac45880db0f76305c609893d100621140928219044209245bb89d1177a23c465a8504824b000c003812f11621cb478988f50d7a2bf4315868113a23d64303876505aa23c208ec007000623d4305848c822f24f43b284ff031a2ef2041c00300e20d4c0898107000e1cb478988f5010623bc46788fb11e20c4c0d04083800601c4003872d1e2623d435e8527001224f446788f10626052403a82190442013c45881bb10ee020a027c9cb15a614e42698035009d01d647a80070d7a1cb478980030a4e052449e8009151a2fcc55e8c1100ea3642089c0030207041c47640ef8f32316c57b40df80060f4406f40ed8c520884184887e81d31e646c5832704fa140c148824a81bf001c5e3800281332dbc236827505d6188204ac5311272037a022c1eb0b263f4a01cc0c9038615bc2938bb6803f110c00cc3d1136a28dc0228720800f000c47a800711f200347ba4007800623d44f888f50006041c47688f911f6009c332801f003222c406d81c31ace02544748007119e243410e8099055a33043648f87138d001e00181c31ace000c08388ed06fa0cc4003868904260a341428dd11b0a00ec026824f164204a4007841f017e0d2c01c4095803222c447a8003020e23b447c88fb004e007c03880950476233a04ac00311f2007c00c80db1162070c6b38265000e000c03888f5020e23b447c88fb004e1e3400f801901b622c40e18d670c1208641108095074623ac3dd8a37067a03a43184095838615bc0648f28800f23d4001810711da23ec013866515fa060c00381410d922d0a00cc8f50006041c47688f911f6009c3328609003e03bc474812f119e0e8c10e8973055a23ac4e386ab0d92108404a878d182e03b41c385630ade3e1c4d8801913d1025628c85270a4223bc47887850986350404a84ec81df046447a8003020e23b447c88fb004e199403880ef119e08741218bb9150e271c135843f060200646fd40ef8006041c47688f90e1a2e2c11b8e66803f000c00f89f111e902ce47a86c700b32904001401f8006041c47d8c2111d900262b586c9003d001e198800311ea009c332800d0a4e2bf40c186ab0d921d8c34487550e9a126437c85e519961e6a001c059000e000c0dc80b315ca0022063c5c10e9903162c5861b0ba2195a059c0b311f503062a982388167001c6e580028103009c47c40598006001c648404f80aa1a04040813e800f031447a8059000600240278007030e23ea003c673043a009c47c86bd0a361be41ba88e910c213442b78527000e0844120404f818a002447a8125119e031402c8003001223d401388f91e261af402780db1162070c2b9893d0d0202cc47780c101ce038447483e906fa37aa060c123024e031c06080430f12202c30687f881c3039c07884d511e102ce0e1856f019212440c78b59025212644388636809f233c3ec80e1074623ac0978c5d11d2009c47c86bd016623bc29f804e8167015419e856f097a2d64210842508462b4c47884b916da0c9405982190685038628c8527009e23ba069c8f9019726cc08140c581de23ec47a86c7000602767e4809e8107149c041408b91a604bc48040819aba276c0eb404f8b1601540b2804f00f202042fc8ed5065a01fa02cc003001223d4062878f11ea199407086090006002402c826501b622c477888f9121a1aac36486b51842070c660811d11d20dd437c85a10c8e08f404588ef08ce053a045c56f019212f44244059800623d40708009184222c402c80cb11f1016600188f50012038461088cf066222c40e180db0f1e199402c858107d20df41ba803d083e1be42d081a306d602741b885c701ce11c409184670421016600480e111ea000c61088b101b623a402c8e970d561e3c467833115be022c47784670d12016a045c1c30ade237c06489cd055604a42128a03011501660018e97000623d400480e11842036c458878f0cca18243148afd043208844748adf00b223bc2338421119e0cc4344805b0daa30942f182db017e14c45d388f080b71d346a0836880b3070c2b780d30192108c155805b159e01641498344818b23ec0628a0502073f2447540e181c223d4089800301c2040c08b812b022b045447c41058b0204141e983b6825723d4001800911f223a408e8125818a23ea08ec2430002034410e866515fa1aac35a83770bba174c3b687b70fa609dc0c2811c822f03844674115863204161bf83e90b023b5416e810500fd044e35e89088207038447a80ef119e381447d40ef9842000a070c8f5001203bc47c800301c2040c73a88fa8207)))) (q (q (q (ReplayFast.packedGroup 6 0x2a941818b0d114621c415f8c6d02da03aa031c0030cf20a6a024c8e90222260c2d4806300e2012202cc003006e35cc38c40458e32000a018c265008a00c447c40498006162c62e88e90222099430a8f0114ea19e407086ab154a10f443885030ec21f1a022c8e9006e011400186150cee017c3c3807111e2130c3d3889d11d6142c23882071b6a124c44c8a431c310026004804900b20224001858b0c2a1e1c47488cf0222317433d8a730e0e257c47583e311322f342fc878111e216a425b8b6a8113000c3c388cf08622e0c36e4059800618543c388cf0cf61c1c5204049801200c60658c90802f000c32184fb1e01002600188f90ed2002400b8595069a0cd421a8753022212646d84017800623e430a876900be35cc00b400991f223a401b800311f218543b4805f0012005e46780b706f5002600186150ed201c42bc88cf11e223ac26187a700061e1c53988990f01001e3118003800e002400180171ae6041a003c8ed000e372c47d8009000635cc00bc049000600c402c8049015a02cc05280b3002e0d4c0988049015a23d435c88f9013602cc35580030f5e002400b8353000e22c429681cf1b4202242f784990dd2233a044c8f50012000c29681cf0d8a1acc2b0887318ca33546ff8829011212ec704409b81660124056809b014b000c47a80091936347c66a8dfe813723d402480ad0d7223e435580a9119d005e0248003002e00c63e08102802f0024001804911ea02b404d80cf002e23b4530857111d2199c38280d6802f033c47a809b0cca18240018049015a1ebc004803111de02cc00b88b1119e02942998a611a021fd200bc09b019e02cc02480ad00061e3453088e9078e005c382849481af000c00488f5078e2ee46658df4819f000c02480ad11ea1b14359809b0f5e00243c680b311d20f1c75d8da1110a279420540b3809223b204dc003009202b4004803111de23b447483c700e2026c7d2405980920164056c003020e246a054c0030f1a00c44778009000e1a6437c82671b82026e2d48062812b2b5450340639dfa23c200bc0090ae2158447a8609000601c43d7852d0f1a00c44008873110a217c4338063012a1dac19f83410ff623d43328003001201c42968031087e17841ab89c7002e049a04ac0ad0152048a031c009000607342ef80ee809f07b44f0404d919e013c478403189a20134004401986fe07ac2a0842d01b223c428e80631fd100260188049003223bc0048031000e299c0e84009801200c60018151003300c42688007000623d404a80191eb629045848d6b0d8a022c041829d1f49006604a80190062000c47a88ed14820e9c3598c9b1cca15a447a8003136221346f94095822600c6004803100061ebc00388f914ce23ac4af8b330d560b02046c0d502020a92018c8f5011a002200cc031000623d400c8d97020d006600c803111ea02366cb8002806300c44674049800e3242018c09511f214f402a8fbb0866001c2dd868911ea08fc00180490f1a057c21e8421013623b405986db001e035421584ad0c8a023447586d7113222a4238858313aa056453b8fe508020b0c01840b38c1219944e3821315260a1a052c64511e20f1c07d409b812a0d4c024864511d9025611f80030092001c47c85bb001a12b43448095014a23b404d88b111e223a409083c7061d026e268809a814b1a2425680070b76134478a88ed0137000c47a86650c121e343d788e914c60f1c24a86f90e0a1d3c35587c50c5214a42a3847d1f0d025647c86890a7612b400180491162001c2dd823f06a6025405288f1013625dc4758f5b01b6000c4bb88eb000e0704557899f0762033c1e5895b01ce022409340a5809223b204dc0030f1a1ebc47a86090cca111422b8421138e18a435586b30d8a1d3c37c84950c8e1f6c0fc85b7108625ea04acf1509f21a2429d84ad0006001c2dd88ed166602547ad800311ea29042b48d6b074e1aac439874f10ce1be41af409591d6020c07b80a4811723ac1e088ec81073cc4476404991f2001c2dd8003047e1ebc3c6853b00922c8c1c9404d809a3274001404d80060b7c00cc8ed001323ec6e580078166000c083800911f623b400c8007060623d410e80030e5a3c4c3c686bd18420e8c4758c1309022ea474384db09421d9c43d8193102d0066001810711da23ec00480070e5a3c4c47a86bd119e006447783a311d60134474808306fa05a404589d1157626b43bf834b090e003a045c00311ea001c3968f130d7a1bfc3048afd0e7203b439b404d91da23ec1d188eb0f76164429d88cf067a0f4402688b115962d9c47888710f4e035a026c3530fb201540f88e85027a17fc24c81ad145e013c1e44019919e000c08388ed11f6001c3968f130f1a23d435e801911d20df41d1812f11d622c406d8c21019204740b485511ad2108c4398867108a01344e88257088223c46df8370809b001c00188f50d7a2bf45e38b77043225ea00cc003020e23b447d8009000e1cb4789878d11ea1af404588b101b6025402682190442006447880f10ab22c3c28f84411a9a37e4021401980061e3422180191d2d013604a8007000623d4467872d1e261e3435e8a8d16c218bc31584210c0e183402688f1159610ec07883d704962c3a026c6810a6a110c1288cdb08ba132c026800e812b001c00188f50e5a3c4c3c686bd0dfe) (ReplayFast.packedGroup 6 0x7e00f88f080470024011800a809b149c2b68b1116c9008e474809901d200244778c210ade009c47c85271b9601344678303097a314c4678675001223bc62e852702e6059c04488f1166e2db4042842100461ff462881328113059c018817316de022437c81fa809b0024477858b018a30842b7800711623b541c18265001223bc018840302e6063c105804d00aa2cdc5b68421017e056409a80cf017203fc007417190be02b2074c0e9032503162c585c3018903a6074852711f615b45d782bb16262dcc42f8023015903a66488a6703c223aa04cc009001623240ba80e9004e0262074c8c902ea03a4018808881d31a04018817102e603a400788e9119205cc3d384cb113a06a41a788ea83270024477417582ea00240054175919205d47e588fa82eb23ac474878d003d02660b98167013105960048f38824323bc47d88e91ce223aa044c7a702e6059c2218aa502d90206044822c80130024040802f0a7e059c0bc819305b611c2062c25502e9025e0b380c4811303cc2c185fe8103025c044800911623d6404081a7014a035c09040818442020446783750cea1be40fd81a6811300240448238824311c426281a9002223b2044c09700123d640908173034e0594355878d01de03dc18186750a8a02244758c13182e2efa0b2c221119d048600b816502420d2412d81d303fa1894709416582e607e40ef8f591a26003c1a581a8812f025c004858b02ca069c01780f7098a25fc0d48033041222644a040978012025c11cc1a7034a05e411bc0d708e1025e0048097119108d607580d908e108c670b80ea800708d4001422f8e0e000a112c2250005087e13c80028417082c00141ff843e000a003c00703fd054e0a9800282ef05dc001422d95a2000a115c8b7000508a61538002817702ec001417d82fa000a113c00706d9088e342800284430c5c001421d859e000a10cc8270005085e2398002841f16f4001420d9c56000a102c22d0005080e28680028403121400141fb8dda000a0fcc883000507de30f800283d30e6c00141e78fc2000a0efc2310005075e30e800283a708a400141d184e2000a0e6c3a90005072e6f28002838f0a7c00141bb8702000a0dbc493000506b649a800283570a2400141a985d2000a0d3cf010005069632180028347128c00141a187de000a0cec4e30005065e483800283270f34001418f951e000a0c3cce90005060e52f800282ff30d400141799d6a000a0bac9a5000505ce30a800282e32994001406980d2000a0b7c27b000505b663a800282d7001c38441678cf2000a0b2ca7500050586741800282bf1c440014159903e000a0aacd53000505461da8002829f0bcc001414d875e000a0a5cec90005051e4c58002828b180400141438c7e000a0a0c4e1000504fe6e98002827b213c00141339dca000a096ca5b000504ae27280028253172400141279d16000a092cdaf000504862678002823b2514001411794ba000a089cdd7000504464f68002821b367c00141079462000a081c2d1000504060038c1c81f7001c36640f797ae000a077c00703f503b6580800281d722ac00140e995fe000a070c0071375037e369800281b3101c00140d78db2000a067c227000502de117800281671a0c00140ad800e10a2054c6e1000502963758002813718d4001408d8c7a000a033c6190005017e30b800280b3079c00140498dbe000a018c783000500be2188002805b1a1c00140178f0e000a004c00909a223ec01688ed002e00bc46780310092016416288f880b3000c33b8595192e254400186770f0e10c4780853f14be09c2024c00311da00bc4678f590c2a1e1c26882c511f219dc02f897711d6022428584708063002401688fb00b2005e00188ed09a2005c03388f9058a0c5c4674017802e23b4458854d009100b600188fb00123d64031803100b202341f482a911f200b429e844b02ba0fdc21b86b0805b000c031837f1eb229d429f8b83046608140f1802d001d02361bf809b0a7a07c4046802d001e096c6d288eb014a26cc47c40a58006185433b805f016e326204dc00308623c0429f87f5183d00c603188cf00ce23e433a803101360c0c4d9854b016223aa04dca6711d6005c572804980061e1c2188f0114ea13ec11484c5040e290c27a403180c6019c47c88cf0cea3d6401883030a961be402440318062005a044c0030f0e131475440318f1a1ebc03180db00ce23e44678a3f1322000c3c686751eb218543c38f0100621aac27d88f1190a131475485b11c4623ac1ea8c6280cf000c33b861500be3d643c384311e02297c355847112be13141514063873e000a004c8fb001222c4031883d00b1018e02c80630006162c30a8067119e00dc47c83030cea29d433c854b04261be47db4071961a23e2033c1710005018e02c8c5d11d21ebc031853d03e2019c52086cb0d821adc58485690aba3f547734067800614f47a585931d05018e6b9800300e223c43c38b330e3901660018f0114ea14fc203822912a209c2018c0030c2a3c0433c86a50131002647d8009000618543c388ed11d220f400880ab11d600c42c58781098e13140a284fb001e019c2678470806323b47e688e8801300c400440498006185453a867904263eda018c03100b223e4024800311d2018c2c586750222099430a8f0114ea19e400b86ab0426)) (q (ReplayFast.packedGroup 6 0x2fc29884c3004d00de10c80bf0a62130c01180278aea22c406d8d7303861edc581402391f6009c01b8c91013207ac2a0802301a6222c25680b303b23c3204cc099077a002447c83030891026604e809901a5027610288ce8133222c2568587165e233a01bc8fb004e00dc64881eb013223e40228fc911d61ed42a74099801219b418186c1013211242a580b1013d025e00484450a2a23c202bc017005e14ec2c9821709de1c5427640378012009c0f58403119e324401b88ef012e0d4c23b87af00ae23e4360844917ea2d9c530830905ee06641ed85650aee10344d8405780120df401680e30662037c02b841e812f009c4678c9101a600dc0f580e3095a01ec06f80a91c5211c405c80f2806f164c00f81ad1485009e0138097006e23ea028c37f0f56042458b853900a236747b8409984ca3f24026409791f63244477802f0a7e01fc3fa807080ff02cc03f4085805a20c203fc017005e14fc7a5813f03060742037c2010469019652880c700fd00de7e48036804f3f2401388fb006f22243da88ea804f23bc01388fb006e019c032809d00db1aac360817f11f101960048067005e005c0e9815f022213147e4820701c223ac09388f1124e018e2c081ba806f324401b802f002e290c10c88f100ca13d42ae859d040e11c402f868d00da16040768347013e018c36088f880db00243c787af0b623df453086cb05b101963bd84c501a6018e0a8817e804f036c01384030026049c0c08218809b00244748727119d004e464800911d222c446788f10026090c00080f1056a2eb472085b305ae2d0201fc05f08e1009e00481ad004e1e3c01b803f1486086410f801f126602dc73f82071a26003c346812504520d2c355866901da160428785b10dfe292c4cb80b513d6065421c403f835a290c00f859d040e11c401f8124808f0df40d6802d0646083c08682850222374400782530eea042a013c8fb004e1dd40168107007f1aac04e4027835a009c5218219003e232473f842f0249009e0d68027035a290c00f859d040e11c409286ab0d3e117c04f401f835a00bc00b801e804f009c4644037916a009e5218218803f067427a80b71a2500660d6802d002e083c0eb814508e2081c521819c8013006400f804d006e009c00488ed003a3de40424027803e013400c8047004e0dfc01b800902ce372c01f806303e215040328051095e07bc2308035806a0392032cf5902e62c8420f833904ba0b8432b40639b9605e41d18027006e00c47ac800902e623bc46788f911d60c0c33a806306ea174401e86f908e2154c7ab81fb00c9018e2b7852702920d42026c009156223b400c801f02f2018c1f483f7009a112c2384063803e00640238dcb001222c4031804d11de0e8c467805d8a561e3410881bf04fe23ac1818675152a16ac2a88bef0202205c10a887b00ba32dc7b5404d808e059c00488b104222cf43c5803b11de2734248856f0fe2108424c81bc808f308400c403f80623d641a58233035205b426680f6803300fc00f80470032002447788fb11da05ec03688f9006e00240bd806d1c4e293c0d183ab11e2147420884091a2a29b414a818b10e6196443383f4807f006404c403780aa065a00cc019006e03fc47d403781b20066023801f009a23ec1bf81e3007e2bd401b800911de32440378018807f14e401f406f91f21b04719404d91f61e34023801f001223bc00c8047003e002447787af009a2d943608c90809b002447787af02ce3d640b988f902fa0b1c47840478012086c47d8047009a007c1f4800911de22c42bd821100de2db4044cbcd11e101be00488ef0af622c40e180090422036c4778b6d1cb6048c47885a901ce21bc516404d803e011c1f480630326013422583f703d6002446784710b2e3f240ea404d80c600dc45888cf11f2324433a856d0d822a545c887c5093611540b8804c808f03640048ab111da059400f8fc903d61e3400488fb0f5e011c4678b3303a9011e1be81c6804703cc2c385fe803f008c044801f00a6011c03781210772025c4678b9b11d9025e01881f901962a12042c00d11f2014c2c588cf11da279c1dc80ba80df014c2c5803102e60314037812107fa283c2e5860f0ba211c42c281571c5217fc266818f089e003c067815880df23a40428f41001a23e40fb800911de162c47688f1060e12e428e840908220ee41e181c50bf216a44604053806202947d540478046022400f80470062059c0bc812100f20fac0f984af00a6097c0b680f70b0a0fca029c1210b1605cc04b865708e2163405e40479842372c01881730d0203140b78fa102420fb403c89db031e01bc02980468243162c05dc5f907ee0aba042c2510109007e00480230112003441a80230112007c45881f102f2150447483a311d60cf41e887bb144e26d41c886f90b520a3c2ff80bb1e3103a612280e4803f317447483a311d6372400f406d8b2a12b40a381a100d90226044802311d223ec07480ff11da20f45af812111f103fe07f800911de15ec41b813391d62c3453340e98112036647d8009194a23ba065c1730ba203640744089811223a447d80cb11da20f427941218b2a016438f40cb9922032c07fc03711f103a615b809681733f240904089811202660048f7911d902267e4800911de23a447d88eb1ce23242042c58b02e60dbc22182251e39) (ReplayFast.packedGroup 6 0x23a447585270ade1034012801b0fa6019402585a313f6122403b40658eea1edc08980af11e1009619e8185079e205401280848097002423780c08037002435580f70a8a1a4417882f700362e84579841e807300fc01c8001184223e447488cf01de038408182e501a201e403281470146174a01cc03911f100fe036804b007e00243c786ff13d619a446488ef11d213e429c85270ade20cc629819b07ae200c433843f124610e436189b080bb002437f8070809700fc102807a807f23e400083a3009a00e600480b3000201241c180550662114c73340238012000c0008187000f0e8c02640038002001c4588c210026084401180030bea23bc225803101ee2ce44784003800e22c401180090002372c6108013042209fc33486ff11de14ac01c803107460174467837d1dda2d9c5fa800307722db42ab855d09fa1f4c09186ab0362394439c4039988a2382011c001000e22c461080130422003401b88f9007223bc2fa88e9001230846e581b3074623ac478840d004500e600985190096096201bc27f074623a400486ff07c9004e0008053034a08dc74d40079162004c00080371842070c003803d0b522cf478b400780023084009800711dd004e4588001006e308401488f9005e00e427c801306ea00f42d480090df214b433480311cb615743e980a501ae07ec5e985e300fa2f444ef88ce802700e40008c21080613e401788e900262e9c10680bf12fe25b400f4039800200dc610852d038623c4261812704321edc2988d08806f00dc01c810f00d900e627c803f006e2cf401c806f00121bfc334808900e2233a044c0090f2a1bfc4f586690f5600041be83a311d605a460b85ab081a0b2c54c8439001e1aac0a7407181f20c0c39f406f9b96000201cc037167a13e401f88b106a601b400481c304221e5409188ef007215bc3368cc1013d01b66108000807f00dc00088b111de23a40b58c20806f000401b802900da00cc47c88b5001222c447888cf01f216c42f681c3184100ce01780310986049c10c87ab0b12166c01f84710f0204f40198cb880db00a401b807b11f100a60178001016600a201bc02f000200b401488f9006e0e8c00488f1124e23aa01bc20d12de049a014c04908ce05546a0803e804712e40ad4001800223ea001c0090cd214ac3c78b6717ea0e946118891180d0006014803700e200040118003025e057419d400380da008c00188ef0af62c34533804c8007002400081f10a82008c0168383000501b6004806d00dd01c600480010a82011447c866909a201c40ff800107f62c32038c009030e233a01bc029004600dc0388088800701545a7800301d102266c1833a80f70024467811b11d101c62688037000215046c181fe806f00240008047006e01be22288f900021504011888b095a02cc59283550aa6169a01bc0010a8223e444584ad006d011e02288f8806f3ec403d8036805300040238029004623bc2bd89ef116223ac5c283e3011101b600085f480970dbc79180791799011e5848029004615ec477403794a2079a014c009006e11140008045008e00a42ae804a809f017c037404b91f227bc0994029800214ec0d2802f0046073456e81610ef6131c7b7802900663d9422c80eb00f2129459685dc808f00040118b330a7600bc0e681610ef6131c7b78033046100de000853b008a069426181770bea00dc00487af024e157401788f908e2046c5308bf500be23a4355806d0b52371410080ea806f049c2ae88f9002e11c4467805f005a08bc3e64021801214842d887bb124e148c38282d905ce11d41234001800223ea002c53f005e011a000c021006e008c00080050aea2c24004812f0aea23c447785211e9e2b8c3e68b13044e1ec43d9847f11f2041407d4005840615d457187cd0f6a01b40dc40018046008400288e9001224bc20188c90012090c000866d15ca15d451a87c9013225f41b0875f0ec2148416b818d0c922d0427e808e800b233c0048023006e081402a8383005a15d401088c9161a23e47338331009e253400d828b0ef20edc51c80050739008601088fa808f02cc10e4021806e008c02385390232008c038802106fe01443d5810903da278465c804b027602fc477852706f10086004878f0aea13e44678d730f6e0254474804d11de23e400083e30a4e1be401086131ada16a4397409980121e3c3368ae50aea1f2451a875f11d20024121897d06c219244cb8195087e0f7442b886c812b02cc3db87cd0d560b9403c80a700c901c60118575005a01541028d730f6e01c4027c009070604bc19883b707a60a2a023c539098604b4023837f00a21eac0848cb9009d011e00482190986061c6b987b7002e25440db804c806f23ec01b8023008e100c45a80131162260c47885a90b6200f2009c8b50025011e0118037008e23bc458857504221fc44784007800e23a2023c009035a00bc01680230aea00dc222809506fa011c58688f906622584086800f069635cc2c0811f0215025645a88b1001200bc0e18db111e223a424c80f1131209ca01bc8fb09f2008c04c8353006e025400485751162036c47788cf0f1e03240e1866d1982048c04fcba501f9025601b8099004623bc59e837d0f5622c40e180c915ca0254475409d802e0b2c6e283e707d23c2c2eb4099804613e401b88b111de05ac47440278432))) (q (q (ReplayFast.packedGroup 6 0xd8c3db836f0a6e3d6c2fe804d11d60424009895f0a22113422386ab02390036000800711f60084005826507e2191401384f28017000c00088f900160084007801b0006008400e88f9001a005a007c001107a003a00dc0031ef2007447c801b05fe10440d88007000a12b42a080b303ea030c1b7855d012d005e00380590636079a009c0070a6e0772006c0031ef1002e005800c801f004c0078017119e23a447c805901a212b4059874a802f000c7bc8020802723e400784ad0299003e00080030015001647780038012001c002800f0b22008401280030cda007c7a5802b158206c40da81c50026001c004830d000a14f437f83670e7e1ce424c84790bfa33c45fb400f800e002400f80d501ba003c0018021004a0c343368f4b09a223ec014841116be074c0da88e900d22d741b3801700c5000e01080030066001c002800d11f2007c7a5802100560c1c0038005004210444d581b1002500ae0038005001a3cdc09c80928007001c00f8f4b0042000c013c8fb16be00ca001c007003e008406a80dd002e23e446780271cfa003c02c8002803f001c002801706b208b400f8025005e0024010830d0f1e00142c984090cda10440c58f690aba23ec5af8b3300221f22014c2c511f500960028046803f007c0038005002e0d64116401f803e00cc010401f8042007c47d80270049007e4678007000a23e400b83591cfa006c00380050a7a005c10e820f04463d9a002c035000a007c0358020800b007c01080051dee00a2002c005003e01cc47d401f806a007c01081c9158e00ac01a8021014200ca00fc8f90056012401a8021119e00cc73e8ab905e225d41e3801e806b001c7a5802b0b3e00ba019c131000d00be003853f02c100ae00288fa8053001447c88fb0b3e040a002c007001200143c78669005202fc7a585750042072420584110f9a0c4417e87350d7e1abc5c48a45142206446b98d1d1ea900a6002802900420c3455c8009000a00842688749000e005c017853f02c2072c37b859d098e013c23840298f82006c0108007000a233c322802581562d7c45e401b8002001c01288ec800b000400d88f9000a00a477b88ec805301fc00340278002001c012c3f1119d006e00288cf0002001c3e08060800b001c00288f8803304640034015831624aa008c0090ebe1ed44cb8a82800f000410d8019001200540088021003623ec11f8e9b0cd20c1c35580f708121ce40798006803300240108011002a13443a48046802b004400a88fb003222c4010801b133e0bc417f8307119e23e40778e7d003f040c2cd805a8033005447d80210022167c081809111f1005645880010022008400d852d039e25e40438d291582104420c88cf05ea0c145418897074a157405f801e8023004400a88fb03f23a6a00ac8b1004200640e080db08222abc2b482cd004a24dc7398d151cc22d7443984bf074a203400a8042804b011c008c0190042009c47d81f9116200440128937119d0096107802f0049004601088b1002207e447c8073119e040c6a0820f028607a4095814a804f008400c854d11610096016808c8033006402b40239eb60c7a00cc8b10042008c00c8c3b119d008e47c8059002e02cc0178003023a060c521802b09e9006e00d88b10046009447c85090041009600d88f90012008c458802103822ff467b88eb1e6e23ec5ae83cb1b31008e000821b0012006c47c8023116213440108bfd0e7a23aa011c009000230ac47d87af003623e45b38f5b0115006e000821b1162008c47d800d0042073c00d88cf158230ac5f388d480370024458802311f600342968021039e006c39687951cfa009401988f10b6217b4740849919aa1044178830511761be40a040259856054c18a4023808a000445880230042073c2a68f5b0105008e1d980208037000410d801b11f60034458802111d20f1c4bc401b808a006c4644021800223b200dc01b00b2005c01380b30432000c521401b80021f0441e40138a7a0202003c3b90d29000e03381d301350006003800303e215040008dcb003604bc1d1827f0026233c47583030041004e0048003000e10b4222837f025e07c42a08013000230846e5800d07d216041ba82a1004a0b8437a83391d8a07bc01a8f648043002433487bb0dfe2fd42d48b790c05006e0048001000e372c009801b0bea09fc334800303e21e3c2a083a311de23a447888eb0a3a12e419e802104860c0c34d8f6d189e0d8401d80e701ea04dc40280bf10c6137436880ac8043001c00083a311d60cf400181f10a82004c61087d9119e06ac02a8b4f016e03a200dc001006e001e0048003000200c4003812f06fe006c39680211b960fa41ba803d0df216a4012802300521e5c2ea827708de1f4c5cc8c210d56107c28d81b11756234a014c37f0212067c175837080470004018802f0a7e3c2c01185d4804b076c03a402386fe00c4261809d045633aa010c01b0006001c0048023025e000447788cf0042149c02881b103c615bc07c85ee804700040198021801223c4290812f119e19a402e8dca803700240018007025e0454004801b06fe1e3c00088f911de03bc07082e5184215bc1d18b2111d60084478805102123b5420e837105d61d3200dc02911f1001e00180010046001c0048001007e0e8c02a8383005a00e461086690e5a372c3c7803111de) (ReplayFast.packedGroup 3 0x6e01080070006014c01881f90fa61614238805f005a04a2000c00102c5000e001801c800b12f400240198032287200bc3630009005659b800480272db400240118a3a0012004c7010011003e0668004801b19a400440078006002400c8021001619a400e872d11f600344678e27001e001c3608ac1002a2e6a003c02100161cb471388cf000e23c47ad8003000a00640048021001619a41b1801d11d60a5453689e71a2a30e46188189077e25645dd8a1d035e09b2007c009000a003446788fb0042002c334878f06c62d7c4c68e6112223da461c81b50021001e003855d0045001e0028003000e008400e81e50016)) (q (ReplayFast.packedGroup 2 0x3420483b9179a00c400c87d31f2223c42ae80150842045a00cc6ab01ee1ce4079869480130084005801b060e000c0038031001a16643e986ab0812104439c87410316002400c401b801600840068007000630ac00b8f691e6e1cb44758e070036233c713804d186210242c088070772177444086f91ed5) (q (ReplayFast.packedGroup 1 0x2f34208818b1ed200c4478800100220e3400c87d30aba3e440098015000a003c210813d0426007446780411dc1007600380210006002c00b801b060e) (ReplayFast.packedGroup 0 0x58021002e000c003801b060e003400484090772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479468 : (runProg 6 (evenMask 217) (s2479468,get4 s2479468 0) p2479468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h90 h94 h100 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z830 1),Z1604,(R Z2485 u128 128)⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,Z1016,(R u37 Z1912 37),(R u100 Z2683 100)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1194,(R Z2193 u171 171),Z2813⟩,⟨(R u94 Z697 94),Z1428,Z2353,(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1712,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z370 71),Z3821,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1070 u69 69),(R (R Z2033 u36 36) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1217,(R u60 Z2229 60),Z2847⟩,⟨(R u71 Z739 71),(R u94 Z1529 94),Z2375,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3496,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z924,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2606⟩,⟨⟨Z441,Z3964,Z441,Z441⟩,(R u94 Z1104 94),(R Z2086 u33 33),Z2768⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u57 Z1251 57),(R u100 Z2267 100),(R (R Z2885 u64 64) u184 184)⟩,⟨Z770,Z1557,Z2409,Z3158⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3639,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z966 u67 67),(R u100 Z1870 100),Z2647⟩,⟨⟨(R Z487 u90 90),Z4010,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1165 71),(R (R Z2143 u58 58) u170 170),Z2791⟩,⟨(R Z651 u69 69),(R (R Z1365 u28 28) u155 155),Z2332,(R u57 Z2924 57)⟩,⟨Z795,Z1580,Z2444,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z845 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z340 7),Z3742,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1020,(R u101 Z1933 101),(R u100 Z2692 100)⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1198,Z2213,Z2821⟩,⟨(R u7 Z710 7),(R (R Z1444 u90 90) u124 124),Z2361,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3425,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R (R Z1735 u33 33) u36 36),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z396 1),Z3854,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,Z2051,(R Z2748 u125 125)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4138,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1222,Z2236,(R Z2856 u103 103)⟩,⟨(R u71 Z746 71),(R u94 Z1536 94),Z2382,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z181,Z3506,Z181,Z181⟩,(R Z938 u3 3),(R u100 Z1846 100),(R Z2618 u179 179)⟩,⟨⟨Z453,Z3976,Z453,Z453⟩,(R u7 Z1132 7),(R u121 Z2102 121),Z2772⟩,⟨⟨(R Z620 u5 5),Z4164,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1276 121),(R u37 Z2281 37),Z2892⟩,⟨Z774,Z1562,Z2415,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z288,Z3647,Z288,Z288⟩,(R (R Z992 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2652 60)⟩,⟨⟨Z496,(R (R Z4017 u26 26) u90 90),Z496,Z496⟩,(R u71 Z1172 71),Z2158,Z2795⟩,⟨Z659,Z1379,Z2339,(R u57 Z2928 57)⟩,⟨Z799,Z1586,(R (R Z2458 u64 64) u176 176),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,Z859,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z344 7),Z3753,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1025,(R u101 Z1938 101),(R u37 Z2706 37)⟩,⟨⟨(R Z540 u67 67),Z4063,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1202,Z2219,(R Z2832 u39 39)⟩,⟨(R u7 Z719 7),(R (R Z1469 u30 30) u157 157),Z2367,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R u100 Z1752 100),Z2577⟩,⟨⟨(R u65 Z418 65),(R (R Z3942 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R u100 Z2056 100),Z2757⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,Z1226,(R u100 Z2251 100),Z2863⟩,⟨Z758,(R u94 Z1546 94),Z2388,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3551,(R u100 Z185 100),(R u100 Z185 100)⟩,Z947,(R u100 Z1857 100),Z2637⟩,⟨⟨(R Z465 u26 26),Z3983,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u7 Z1145 7),Z2117,Z2778⟩,⟨Z631,(R Z1282 u90 90),(R Z2299 u173 173),(R Z2909 u128 128)⟩,⟨Z778,Z1566,Z2424,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,Z997,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2660⟩,⟨⟨Z503,(R (R Z4026 u26 26) u90 90),Z503,Z503⟩,Z1182,Z2166,Z2799⟩,⟨(R (R Z675 u30 30) u142 142),Z1388,Z2343,(R u121 Z2933 121)⟩,⟨Z803,Z1591,Z2462,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,(R u94 Z1643 94),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z366 71),Z3767,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),Z2011,(R u37 Z2716 37)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1210,Z2223,Z2837⟩,⟨(R u7 Z725 7),(R Z1473 u157 157),Z2371,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z87,Z3472,Z87,Z87⟩,Z918,Z1758,Z2591⟩,⟨⟨(R u65 Z427 65),Z3959,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1099 u150 150),(R u57 Z2067 57),Z2764⟩,⟨⟨Z595,Z4152,Z595,Z595⟩,Z1231,(R u100 Z2258 100),(R (R Z2881 u64 64) u184 184)⟩,⟨Z764,Z1553,Z2401,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z261,Z3613,Z261,Z261⟩,Z954,(R u100 Z1866 100),Z2643⟩,⟨⟨Z477,(R (R Z3999 u26 26) u90 90),Z477,Z477⟩,(R Z1151 u151 151),(R (R Z2138 u58 58) u170 170),Z2784⟩,⟨Z644,Z1358,(R u101 Z2317 101),(R u57 Z2920 57)⟩,⟨Z788,Z1572,(R Z2433 u103 103),Z3231⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3670,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1004,(R u37 Z1908 37),(R u100 Z2676 100)⟩,⟨⟨(R Z514 u3 3),(R (R Z4030 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1187,Z2170,Z2806⟩,⟨(R u94 Z684 94),Z1392,Z2347,(R u121 Z2938 121)⟩,⟨(R u1 Z814 1),Z1597,Z2472,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z833 u145 145),Z1606,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z335 7),Z3701,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1017,(R u37 Z1913 37),(R u100 Z2685 100)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,Z1195,(R Z2194 u171 171),Z2815⟩,⟨Z700,Z1437,Z2356,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z889 u26 26),Z1729,Z2541⟩,⟨⟨Z386,Z3823,Z386,Z386⟩,(R Z1072 u69 69),(R (R Z2034 u36 36) u39 39),(R u101 Z2738 101)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4134,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1219,Z2230,Z2850⟩,⟨(R u71 Z740 71),(R u94 Z1530 94),Z2377,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3500,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z926,(R u100 Z1799 100),Z2613⟩,⟨⟨Z444,Z3971,Z444,Z444⟩,(R u94 Z1110 94),(R u121 Z2093 121),Z2769⟩,⟨⟨Z602,Z4158,Z602,Z602⟩,(R u57 Z1253 57),(R Z2272 u124 124),Z2886⟩,⟨Z771,Z1558,Z2411,Z3166⟩⟩,⟨⟨⟨Z284,Z3641,Z284,Z284⟩,(R Z969 u67 67),(R u37 Z1875 37),Z2648⟩,⟨⟨(R Z490 u90 90),Z4012,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1167 71),Z2145,Z2792⟩,⟨Z652,(R (R Z1366 u28 28) u155 155),Z2333,(R u57 Z2925 57)⟩,⟨Z796,Z1583,Z2450,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z849 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z341 7),Z3746,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1021,(R u101 Z1934 101),(R Z2695 u124 124)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,Z1199,Z2214,Z2824⟩,⟨(R u7 Z713 7),(R (R Z1446 u90 90) u124 124),Z2362,Z2999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,(R u100 Z1749 100),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1080,Z2053,Z2753⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,Z1223,(R u60 Z2239 60),(R Z2858 u103 103)⟩,⟨(R u71 Z748 71),(R u94 Z1540 94),Z2383,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3524,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z940 u3 3),(R u100 Z1848 100),(R Z2619 u179 179)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R u7 Z1135 7),(R u121 Z2106 121),Z2773⟩,⟨(R Z621 u5 5),(R u121 Z1277 121),(R u37 Z2284 37),(R Z2906 u128 128)⟩,⟨Z775,Z1563,Z2418,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨Z289,Z3649,Z289,Z289⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1891 101),Z2654⟩,⟨⟨Z497,(R (R Z4018 u26 26) u90 90),Z497,Z497⟩,(R u71 Z1174 71),Z2161,Z2796⟩,⟨Z663,Z1381,Z2340,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z800,Z1588,(R (R Z2459 u64 64) u176 176),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,(R u94 Z1633 94),(R Z2511 u33 33)⟩,⟨⟨(R u71 Z362 71),Z3754,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1027,(R u101 Z1939 101),(R u37 Z2710 37)⟩,⟨⟨(R Z541 u67 67),Z4064,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1203,Z2220,Z2833⟩,⟨(R u7 Z720 7),(R (R Z1470 u30 30) u157 157),Z2368,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z911 u90 90),(R u100 Z1753 100),Z2588⟩,⟨⟨(R u65 Z421 65),Z3951,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1092,Z2057,Z2758⟩,⟨⟨Z584,Z4145,Z584,Z584⟩,Z1227,Z2253,Z2869⟩,⟨Z759,(R u94 (R Z1547 u90 90) 94),Z2389,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3608,(R u100 Z186 100),(R u100 Z186 100)⟩,Z948,(R u100 Z1859 100),Z2639⟩,⟨⟨Z467,Z3990,Z467,Z467⟩,(R u7 Z1146 7),Z2122,Z2780⟩,⟨Z635,Z1341,(R u101 Z2304 101),(R Z2910 u128 128)⟩,⟨Z780,Z1568,Z2427,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3665,(R u7 Z305 7),(R u7 Z305 7)⟩,Z999,Z1905,(R u60 Z2662 60)⟩,⟨⟨Z505,(R (R Z4027 u26 26) u90 90),Z505,Z505⟩,Z1183,Z2167,Z2801⟩,⟨(R (R Z676 u30 30) u142 142),Z1389,Z2344,(R u121 Z2934 121)⟩,⟨Z804,Z1592,Z2463,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,Z876,(R u94 Z1644 94),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z367 71),Z3811,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1056,Z2025,(R u37 Z2719 37)⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,Z1212,Z2224,Z2839⟩,⟨(R Z728 u143 143),(R u94 Z1475 94),Z2372,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z141,Z3475,Z141,Z141⟩,Z919,(R Z1763 u97 97),Z2592⟩,⟨⟨(R u65 Z428 65),Z3960,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2070 57),Z2765⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1235,(R u100 Z2260 100),(R Z2882 u184 184)⟩,⟨Z765,Z1554,(R Z2404 u39 39),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z264,Z3632,Z264,Z264⟩,Z958,(R u100 Z1867 100),Z2644⟩,⟨⟨Z479,Z4001,Z479,Z479⟩,(R u71 Z1158 71),(R (R Z2140 u58 58) u170 170),Z2786⟩,⟨(R Z646 u69 69),(R (R Z1362 u28 28) u155 155),(R Z2325 u125 125),(R u57 Z2921 57)⟩,⟨Z790,Z1574,(R Z2434 u103 103),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3689,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1005,(R u37 Z1909 37),Z2677⟩,⟨⟨(R Z515 u3 3),(R (R Z4032 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1189,Z2185,Z2807⟩,⟨(R u94 Z686 94),Z1393,Z2348,(R u121 Z2942 121)⟩,⟨(R u1 Z817 1),Z1598,(R Z2482 u128 128),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1614,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z337 7),Z3703,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1018,(R u37 Z1914 37),Z2686⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1196,(R Z2195 u171 171),Z2817⟩,⟨Z705,(R (R Z1442 u90 90) u124 124),Z2358,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3415,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,Z1732,Z2551⟩,⟨⟨(R u1 Z389 1),Z3824,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1073 u69 69),(R u100 Z2048 100),(R u101 Z2742 101)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4135,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1220,(R u60 Z2233 60),(R Z2853 u103 103)⟩,⟨(R u71 Z742 71),(R u94 Z1534 94),Z2379,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z178,Z3501,Z178,Z178⟩,Z932,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2615 u179 179)⟩,⟨⟨Z447,Z3972,Z447,Z447⟩,(R u94 Z1113 94),(R u121 Z2096 121),Z2770⟩,⟨⟨Z605,Z4161,Z605,Z605⟩,(R u57 Z1254 57),Z2276,Z2888⟩,⟨Z772,Z1559,Z2412,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z285,Z3644,Z285,Z285⟩,Z970,(R u37 Z1876 37),(R u60 Z2649 60)⟩,⟨⟨(R Z491 u90 90),Z4013,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1169 71),Z2148,Z2793⟩,⟨Z653,(R Z1367 u155 155),Z2335,(R u57 Z2926 57)⟩,⟨Z797,Z1584,(R (R Z2456 u64 64) u176 176),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z851 65),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z342 7),Z3750,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1022,(R u101 Z1936 101),Z2700⟩,⟨⟨Z535,Z4059,Z535,Z535⟩,Z1200,Z2217,(R Z2829 u39 39)⟩,⟨(R u7 Z714 7),Z1447,Z2365,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R u100 Z1750 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z3868,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1083,(R u100 Z2054 100),Z2754⟩,⟨⟨Z575,Z4141,Z575,Z575⟩,Z1224,(R u60 Z2242 60),Z2859⟩,⟨(R u71 Z749 71),(R u94 Z1541 94),Z2385,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3545,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z943 u3 3),(R u100 Z1850 100),Z2632⟩,⟨⟨Z458,Z3979,Z458,Z458⟩,(R u7 Z1137 7),(R u121 Z2109 121),Z2776⟩,⟨(R Z625 u5 5),(R u121 Z1279 121),(R u37 Z2285 37),(R Z2907 u128 128)⟩,⟨Z776,Z1564,Z2420,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3651,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1892 101),(R u60 Z2656 60)⟩,⟨⟨Z499,(R (R Z4019 u26 26) u90 90),Z499,Z499⟩,(R u71 Z1175 71),Z2164,Z2797⟩,⟨Z667,Z1384,Z2341,(R u121 Z2930 121)⟩,⟨Z801,Z1589,(R (R Z2460 u64 64) u176 176),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,(R u94 Z1634 94),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z363 71),Z3756,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,(R u101 Z1940 101),(R u37 Z2712 37)⟩,⟨⟨(R Z544 u67 67),Z4070,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1205,Z2221,Z2834⟩,⟨(R u7 Z722 7),(R (R Z1471 u30 30) u157 157),Z2369,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z915 u90 90),(R u100 Z1754 100),Z2589⟩,⟨⟨(R u65 Z422 65),Z3952,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1097 u30 30) u150 150),(R Z2061 u103 103),Z2760⟩,⟨⟨Z593,Z4146,Z593,Z593⟩,Z1228,(R u100 Z2254 100),Z2875⟩,⟨Z761,(R u94 (R Z1548 u90 90) 94),Z2392,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3610,(R u100 Z187 100),(R u100 Z187 100)⟩,Z950,(R u100 Z1861 100),Z2641⟩,⟨⟨Z470,Z3995,Z470,Z470⟩,(R u7 Z1148 7),Z2126,Z2781⟩,⟨Z637,Z1353,(R u101 Z2307 101),(R Z2911 u128 128)⟩,⟨Z782,Z1569,(R Z2430 u103 103),Z3211⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3666,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1001,(R u37 Z1906 37),(R u60 Z2665 60)⟩,⟨⟨Z509,(R (R Z4028 u26 26) u90 90),Z509,Z509⟩,Z1184,Z2168,Z2802⟩,⟨(R (R Z678 u30 30) u142 142),Z1390,Z2345,(R u121 Z2936 121)⟩,⟨Z805,Z1594,Z2465,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3386,(R u1 Z41 1),(R u1 Z41 1)⟩,Z877,(R u94 Z1646 94),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z368 71),Z3816,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,Z2026,(R Z2722 u181 181)⟩,⟨⟨Z548,Z4078,Z548,Z548⟩,Z1213,(R u60 Z2226 60),Z2841⟩,⟨(R u71 Z733 71),(R Z1499 u125 125),Z2373,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z155,Z3489,Z155,Z155⟩,Z921,Z1765,Z2593⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2074 57),Z2766⟩,⟨⟨Z597,Z4154,Z597,Z597⟩,(R u57 Z1248 57),Z2262,(R (R Z2883 u64 64) u184 184)⟩,⟨Z768,Z1555,(R Z2406 u39 39),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z267,Z3633,Z267,Z267⟩,Z961,(R u100 Z1868 100),Z2645⟩,⟨⟨Z481,Z4002,Z481,Z481⟩,(R u71 Z1161 71),(R (R Z2141 u58 58) u170 170),Z2788⟩,⟨(R Z647 u69 69),(R (R Z1363 u28 28) u155 155),Z2329,(R u57 Z2922 57)⟩,⟨Z791,Z1577,Z2435,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3690,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1007,(R u37 Z1910 37),(R u100 Z2679 100)⟩,⟨⟨(R Z519 u3 3),(R (R Z4033 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1191,Z2188,Z2808⟩,⟨(R u94 Z690 94),Z1425,Z2349,(R u121 Z2943 121)⟩,⟨(R u1 Z821 1),Z1600,Z2483,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3328,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z843 65),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2488⟩,⟨⟨(R u7 Z339 7),Z3706,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R u37 Z1915 37),(R u100 Z2689 100)⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,Z1197,Z2207,Z2819⟩,⟨(R u7 Z707 7),(R (R Z1443 u90 90) u124 124),Z2359,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,(R (R Z1734 u33 33) u36 36),Z2560⟩,⟨⟨(R u1 Z392 1),Z3825,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1074 u69 69),(R u100 Z2049 100),(R u101 Z2745 101)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4136,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1221,(R u60 Z2235 60),(R Z2855 u103 103)⟩,⟨(R u71 Z745 71),(R u94 Z1535 94),Z2380,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z179,Z3505,Z179,Z179⟩,Z935,(R u100 Z1845 100),(R Z2616 u179 179)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R u94 Z1119 94),(R u121 Z2100 121),Z2771⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z2889⟩,⟨Z773,Z1560,Z2414,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z287,Z3645,Z287,Z287⟩,Z971,(R u37 Z1885 37),Z2651⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,(R u71 Z1171 71),Z2152,Z2794⟩,⟨Z656,Z1378,Z2336,(R u57 Z2927 57)⟩,⟨Z798,Z1585,(R Z2457 u176 176),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3359,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z853 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z343 7),Z3752,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R u101 Z1937 101),(R u37 Z2703 37)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,Z1201,Z2218,(R Z2830 u39 39)⟩,⟨(R u7 Z716 7),Z1458,Z2366,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,(R u100 Z1751 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1088,(R u100 Z2055 100),Z2755⟩,⟨⟨Z577,Z4142,Z577,Z577⟩,Z1225,Z2250,Z2862⟩,⟨(R u71 Z751 71),(R u94 Z1542 94),Z2386,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z184,Z3548,Z184,Z184⟩,Z945,(R u100 Z1855 100),Z2633⟩,⟨⟨(R Z461 u26 26),(R (R Z3981 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1139 7),(R Z2112 u97 97),Z2777⟩,⟨Z629,(R u121 Z1280 121),(R u37 Z2291 37),Z2908⟩,⟨Z777,Z1565,Z2421,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3661,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1901 101),(R u60 Z2658 60)⟩,⟨⟨Z500,(R (R Z4025 u26 26) u90 90),Z500,Z500⟩,Z1177,Z2165,Z2798⟩,⟨(R (R Z673 u30 30) u142 142),Z1385,Z2342,(R u121 Z2932 121)⟩,⟨Z802,Z1590,(R (R Z2461 u64 64) u176 176),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,(R u94 Z1635 94),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z365 71),Z3757,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,Z1957,(R u37 Z2714 37)⟩,⟨⟨(R Z545 u67 67),Z4071,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1209,Z2222,Z2836⟩,⟨(R u7 Z723 7),(R (R Z1472 u30 30) u157 157),Z2370,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1755,Z2590⟩,⟨⟨(R u65 Z424 65),Z3953,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1098 u30 30) u150 150),Z2064,Z2762⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1229,Z2256,(R (R Z2880 u64 64) u184 184)⟩,⟨Z762,(R u94 (R Z1551 u90 90) 94),Z2394,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3612,(R Z188 u67 67),(R Z188 u67 67)⟩,Z952,(R u100 Z1865 100),Z2642⟩,⟨⟨Z473,Z3997,Z473,Z473⟩,(R u7 Z1149 7),Z2135,Z2783⟩,⟨Z641,Z1355,(R u101 Z2313 101),(R u57 Z2919 57)⟩,⟨Z785,Z1571,(R Z2432 u103 103),Z3225⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3668,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1003,(R u37 Z1907 37),Z2674⟩,⟨⟨Z512,(R (R Z4029 u26 26) u90 90),Z512,Z512⟩,Z1186,Z2169,Z2805⟩,⟨(R u94 Z681 94),Z1391,Z2346,(R u121 Z2937 121)⟩,⟨Z808,Z1595,Z2470,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3388,(R u1 Z42 1),(R u1 Z42 1)⟩,Z880,(R Z1657 u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z369 71),Z3820,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1062,Z2031,(R u101 Z2729 101)⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,Z1215,Z2227,Z2843⟩,⟨(R u71 Z736 71),(R u94 Z1528 94),Z2374,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z158,Z3491,Z158,Z158⟩,Z922,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2594⟩,⟨⟨Z440,(R (R Z3962 u26 26) u90 90),Z440,Z440⟩,(R (R Z1102 u30 30) u150 150),(R u57 Z2076 57),Z2767⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R u57 Z1250 57),(R u100 Z2264 100),(R (R Z2884 u64 64) u184 184)⟩,⟨Z769,Z1556,(R Z2408 u39 39),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3635,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z964 u67 67),(R u100 Z1869 100),Z2646⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),Z2790⟩,⟨(R Z649 u69 69),(R (R Z1364 u28 28) u155 155),Z2330,(R u57 Z2923 57)⟩,⟨Z794,Z1579,Z2439,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3691,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1008,(R u37 Z1911 37),Z2680⟩,⟨⟨Z520,Z4034,Z520,Z520⟩,Z1193,(R Z2191 u171 171),Z2811⟩,⟨(R u94 Z694 94),Z1426,Z2351,(R u121 Z2944 121)⟩,⟨(R u1 Z823 1),Z1603,(R Z2484 u128 128),Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479468 ok2479468)
