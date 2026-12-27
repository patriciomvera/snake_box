import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 117661166649416) (lf 2113570) (lf 2113570)) (lf 16040452263) (lf 5973401673) (lf 974903)) (node (lf 9731940489) (lf 8187789338) (lf 53332690051105) (lf 139654890127584)) (node (lf 3468267126628559306774) (lf 918844288368394372) (lf 7047258185) (lf 3211601)) (node (lf 100617059360931) (lf 15906480269) (lf 130307497500845) (lf 16912711804))) (node (node (node (lf 1237127) (lf 16107823216) (lf 1237127) (lf 1237127)) (lf 62125695639569) (lf 6376087579) (lf 8389615707)) (node (lf 118207768879251) (lf 69823350956087) (lf 7181459491) (lf 3227913)) (node (lf 88521357631641) (lf 3246987285079943315464) (lf 1080992019110461640) (lf 3252619)) (node (lf 828759099802173576) (lf 62127843385361) (lf 140203907735783) (lf 100067101294636))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 139103322218715) (lf 8389607516)) (node (lf 119309428007049) (lf 140200551833759) (lf 1099005867797004484) (lf 3326235)) (node (lf 352291) (lf 8560262138234951729288) (lf 15772442795) (lf 16107233392)) (node (lf 1417261) (lf 14698602707) (lf 16175194349) (lf 12214460470))) (node (node (lf 647215) (lf 105015642742935) (lf 105784551419033653416149022) (lf 572024230804963390)) (node (lf 990879889489084556) (lf 7121298999747529801888) (lf 9076843046387410583718) (lf 3350935)) (node (lf 56627600613411) (lf 1925315) (lf 68726792233005) (lf 16107372656)) (node (lf 4228259887) (lf 4353827965996922093590) (lf 2056439) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 131954818023496) (lf 1597573) (lf 1597573)) (lf 35737416622125) (lf 6510288969) (lf 7986798679)) (node (lf 11879456905) (lf 139101174472877) (lf 436900846807679008) (lf 3162371)) (node (lf 10671579287) (lf 1468220762757857351) (lf 62129453998121) (lf 3244383)) (node (lf 8486285992611741450374) (lf 778319) (lf 1957999) (lf 105564391079976))) (node (node (node (lf 40134926016521) (lf 17047347326) (lf 40134926016521) (lf 40134926016521)) (lf 97318524526761) (lf 14967070931) (lf 1040507)) (node (lf 100615985488019) (lf 4228309023) (lf 15772475619) (lf 3244303)) (node (lf 123705863954585) (lf 3837319128084159954952) (lf 7315742819) (lf 1278087)) (node (lf 8560118009301034123400) (lf 101553901350691461298487312) (lf 9372026984762365821102) (lf 11543371820))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827497287824) (lf 123709890863261) (lf 16980599005)) (node (lf 972878684850667656) (lf 35738356162593) (lf 61029808365639) (lf 3326241)) (node (lf 11476983971) (lf 745549) (lf 68727060930667) (lf 11275534376)) (node (lf 7315267629) (lf 6241804357) (lf 1007735) (lf 125356540198966))) (node (node (lf 1695889) (lf 9076653869361651925142) (lf 140202833862875) (lf 17114718399)) (node (lf 990895282853224588) (lf 1859779) (lf 62129454243941) (lf 3342661)) (node (lf 30239724199971) (lf 5436448837) (lf 132507057873069) (lf 11544002604)) (node (lf 7449468971) (lf 9076798002144061571270) (lf 2056419) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 14362992726) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 123709622395033) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 138551351550108) (lf 15101272273) (lf 3252619)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 128108608659625) (lf 3178861)) (node (lf 2751782921) (lf 1827023) (lf 62129856897071) (lf 13892911144))) (node (node (node (lf 92918464454789) (lf 131955757547606) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 1810525) (lf 16980599019)) (node (lf 7896026205551422750854) (lf 69823216672815) (lf 6778806341) (lf 3162391)) (node (lf 106113677893777) (lf 114912455614601) (lf 8255299691) (lf 12886007872)) (node (lf 3020251171) (lf 123709085524113) (lf 62129856946225) (lf 125355869110316))) (node (node (node (lf 95118293049477) (lf 139654083887216) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 1826911) (lf 16980353213)) (node (lf 155037179559963) (lf 4362469408) (lf 4353900032388126785574) (lf 3227943)) (node (lf 368675) (lf 1486246157188972620) (lf 68727060930661) (lf 1597592)) (node (lf 1062952877965025450) (lf 761925) (lf 1007699) (lf 139650191573046))) (node (node (lf 927837191354318982) (lf 106115288719529) (lf 140202699612375) (lf 17114833089)) (node (lf 4228128799) (lf 6778593349) (lf 7584161895) (lf 3342663)) (node (lf 10847144907794660253730) (lf 7315497029) (lf 139104396091621) (lf 13423050824)) (node (lf 11879702699) (lf 9076798002144061472918) (lf 1859763) (lf 15033983072)))) (node (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 6376104027) (lf 16577650871)) (node (lf 47832447049751) (lf 4362592287) (lf 7181475939) (lf 3326211)) (node (lf 53330676293663) (lf 44535120453701) (lf 132506789388489) (lf 3244399)) (node (lf 128104984289447) (lf 62128917192781) (lf 110620845065368920025317422) (lf 126455112319016))) (node (node (node (lf 110512261111941) (lf 126458870415456) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 6510321741) (lf 2072701)) (node (lf 119307280507017) (lf 140200686117047) (lf 130307766132933) (lf 3326231)) (node (lf 123705863905425) (lf 128107668971721) (lf 16040960235) (lf 14362402902)) (node (lf 129204361732267) (lf 1728595) (lf 508967238281003056) (lf 139649520484396))) (node (node (lf 385041) (lf 64874877337622) (lf 53332690001951) (lf 69827243663423)) (node (lf 119857371906203) (lf 12953559217) (lf 131407143297191) (lf 3244331)) (node (lf 827437) (lf 1925325) (lf 68727060930605) (lf 14362542166)) (node (lf 1062952877965025420) (lf 47834326425623) (lf 2056437) (lf 13893107776))) (node (node (lf 5435957257) (lf 105565532897448) (lf 9371954918371161129118) (lf 16980517089)) (node (lf 6375596059) (lf 112713432342661) (lf 7047274537) (lf 3260747)) (node (lf 127004935774371) (lf 14832738501) (lf 139104396091565) (lf 15033663584)) (node (lf 11745452199) (lf 5973401673) (lf 2023543) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 6510288969) (lf 8523800679)) (node (lf 11879456909) (lf 8187625498) (lf 53332689952801) (lf 139654890127552)) (node (lf 10805829787) (lf 1026932878448541828) (lf 7047258153) (lf 3244369)) (node (lf 127005875298467) (lf 1695823) (lf 139104127393965) (lf 17046929534))) (node (node (node (lf 1368199) (lf 16912449615) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 14967087323) (lf 1024123)) (node (lf 100615985504407) (lf 69823350956079) (lf 15504023779) (lf 3326217)) (node (lf 106113677910173) (lf 3837283095438648967176) (lf 1080992019110232232) (lf 3187075)) (node (lf 1044936280432255142) (lf 62128917192721) (lf 140203773485287) (lf 105564659515436))) (node (node (node (lf 7379382255801213173892) (lf 131956697071716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030800529) (lf 123709890977949) (lf 68727664902236)) (node (lf 828750302635278472) (lf 1144019871287591070) (lf 1099008066820260036) (lf 3178785)) (node (lf 811043) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 16912539772)) (node (lf 3288703019) (lf 14430134419) (lf 16175194289) (lf 13893025846))) (node (node (lf 1216014783430770704) (lf 135801968320663) (lf 105785658228184424664121374) (lf 572024230268092478)) (node (lf 990895282853224602) (lf 1614019) (lf 9076870068535266164902) (lf 3178821)) (node (lf 30239724216359) (lf 1925339) (lf 110016382146554406048989228) (lf 16912679036)) (node (lf 7449485359) (lf 4353854988144777674774) (lf 2023651) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 123709622509769) (lf 7986798647)) (node (lf 11879587985) (lf 139101174472861) (lf 436899747296051232) (lf 3187075)) (node (lf 12819095707) (lf 1468229558850879559) (lf 7047028777) (lf 3277151)) (node (lf 8486322024707295297670) (lf 909391) (lf 62129856929895) (lf 13087604776))) (node (node (node (lf 145138219352073) (lf 123159664394326) (lf 145138219352073) (lf 145138219352073)) (lf 106114751783085) (lf 14967070875) (lf 1007723)) (node (lf 118209782145171) (lf 8523341879) (lf 15504007331) (lf 3260687)) (node (lf 88521223381137) (lf 114912455614661) (lf 8255283307) (lf 11275395112)) (node (lf 1044936280432255112) (lf 114912724066449) (lf 9372022478413690945710) (lf 13892943916))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 12282388643) (lf 139103322218653) (lf 16980598973)) (node (lf 7969822190145161576584) (lf 4362584112) (lf 61029808136231) (lf 3178789)) (node (lf 15235080355) (lf 745551) (lf 62129722712109) (lf 11543969836)) (node (lf 486415151055323148) (lf 761939) (lf 974947) (lf 126456051843126))) (node (node (lf 1433759) (lf 9076626847213796245654) (lf 140202833862871) (lf 9408965512754617893054)) (node (lf 1302559) (lf 1613893) (lf 7047274597) (lf 3211591)) (node (lf 56628540137507) (lf 6241787981) (lf 139104127639781) (lf 12215091254)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 2056403) (lf 1597519)))) (node (node (node (node (lf 1597603) (lf 15033172047) (lf 1597603) (lf 1597603)) (lf 35737416605737) (lf 123159866687688) (lf 17114783927)) (node (lf 10403111059) (lf 1564735) (lf 8302034753247350751392) (lf 3260675)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 132506789404873) (lf 3195245)) (node (lf 3288670217) (lf 1958095) (lf 69826572574767) (lf 117659019165736))) (node (node (node (lf 110510650499205) (lf 138552827412566) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766697) (lf 6510321755) (lf 16980599003)) (node (lf 88520954929289) (lf 69823216672799) (lf 7315693637) (lf 3211543)) (node (lf 123705863938193) (lf 119310502125705) (lf 7449960491) (lf 13422878792)) (node (lf 7181017131) (lf 132505178546321) (lf 62129722695761) (lf 126455380754476))) (node (node (node (lf 112711552966797) (lf 139654889193596) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 53332690034775) (lf 139104664527069)) (node (lf 87421711769747) (lf 12953575613) (lf 4353927054535982366758) (lf 3309863)) (node (lf 827427) (lf 1695949) (lf 62129722662989) (lf 13423018056)) (node (lf 1062946280693907596) (lf 50583441129540) (lf 811091) (lf 13087801408))) (node (node (lf 1187857) (lf 106115288719513) (lf 122610245099679) (lf 17114734817)) (node (lf 6375612447) (lf 6778626117) (lf 62129454243913) (lf 3162443)) (node (lf 10847144912193109418018) (lf 7315628109) (lf 132507057823949) (lf 1278031)) (node (lf 11879702695) (lf 9076798001593970114710) (lf 1728691) (lf 15302418532)))) (node (node (node (node (lf 13221601413) (lf 15435874383) (lf 13221601413) (lf 13221601413)) (lf 62125695672337) (lf 6241869907) (lf 2056315)) (node (lf 152835740385303) (lf 8523358271) (lf 6778806307) (lf 3350935)) (node (lf 53330676293649) (lf 44535120453641) (lf 132506789388457) (lf 3285391)) (node (lf 101716168335497) (lf 53331750395921) (lf 110621361578709332567638062) (lf 131952670539816))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607917) (lf 8389402717) (lf 68727732019293)) (node (lf 101715631349897) (lf 140200686117039) (lf 9003074085041039229124) (lf 3195163)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 15906726115) (lf 15033491552)) (node (lf 129204227498147) (lf 712787) (lf 4169459615997977296944) (lf 105565330604086))) (node (node (lf 647185) (lf 105015777091763) (lf 69825498701855) (lf 69826438225983)) (node (lf 119857371898002) (lf 12953526449) (lf 9076870068535266394310) (lf 3309867)) (node (lf 1315106069726691362) (lf 1794255) (lf 62129722466349) (lf 15033630816)) (node (lf 1433647) (lf 52232641372183) (lf 2007267) (lf 117660629778496))) (node (node (lf 3288604689) (lf 105565532782744) (lf 9371950412022486253726) (lf 16980517057)) (node (lf 4228112407) (lf 125907571875973) (lf 57731273269289) (lf 3293515)) (node (lf 100617059377319) (lf 15906480325) (lf 132507057627309) (lf 15302099044)) (node (lf 12819226795) (lf 729175) (lf 1040503) (lf 17047249022))))) (node (node (node (node (node (lf 1204357) (lf 125357748158536) (lf 1204357) (lf 1204357)) (lf 8781505959783715651750) (lf 794713) (lf 8523800663)) (node (lf 14026940557) (lf 67074370387994) (lf 436900847076180048) (lf 139654084690112)) (node (lf 10805829783) (lf 1630279) (lf 7584161865) (lf 3342673)) (node (lf 127005875364007) (lf 663631) (lf 8855504637150434525356) (lf 94569274638376))) (node (node (node (lf 1630343) (lf 16913129596) (lf 1630343) (lf 1630343)) (lf 91880723694654925561987088) (lf 14832853203) (lf 8523833451)) (node (lf 118208171548823) (lf 69823350956063) (lf 15772459235) (lf 3162383)) (node (lf 123705863954589) (lf 3837319124235667931144) (lf 1925227) (lf 3219847)) (node (lf 1044931881915957384) (lf 101553310987325458780586000) (lf 140203773452463) (lf 13087637548))) (node (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7084346957107568115856) (lf 139103053766813) (lf 8389492828)) (node (lf 972865490711134344) (lf 1144019320927797406) (lf 1099008067021611204) (lf 3211553)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 1941613) (lf 17046757502)) (node (lf 59926672416811) (lf 14698569875) (lf 16175145169) (lf 117659958689846))) (node (node (lf 1302673) (lf 7010591510958326464662) (lf 105785658223678075989245982) (lf 572022031244836926)) (node (lf 8117414157133615939724) (lf 1630403) (lf 9076870067985174806694) (lf 3195205)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 17046896766)) (node (lf 3154468903) (lf 119311441649815) (lf 2023635) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 139651399532616) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 123709622509721) (lf 7986667575)) (node (lf 14027071633) (lf 139100905906333) (lf 15101321433) (lf 3195139)) (node (lf 14966579355) (lf 1468229559387799623) (lf 132506789404901) (lf 3318163)) (node (lf 1384489) (lf 1712335) (lf 69826572574827) (lf 109962437656616))) (node (node (node (lf 145140366835721) (lf 125358687682646) (lf 145140366835721) (lf 145140366835721)) (lf 132503030849709) (lf 14698569883) (lf 1007707)) (node (lf 118209782210711) (lf 8523341871) (lf 1876069) (lf 3293455)) (node (lf 106113677893785) (lf 128106595147973) (lf 7315742763) (lf 11543830572)) (node (lf 1400875) (lf 132506252353741) (lf 1974385) (lf 117659287601196))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 139103053652125) (lf 16980549821)) (node (lf 972878685320454280) (lf 4362584096) (lf 4353927054535982596166) (lf 3195173)) (node (lf 1017911383730471075) (lf 876623) (lf 68726792478821) (lf 12215058486)) (node (lf 130304812884109) (lf 680005) (lf 974931) (lf 131953610063926))) (node (node (lf 1695903) (lf 9076653869361651826838) (lf 123710025162911) (lf 17114833137)) (node (lf 2214846491) (lf 5167980613) (lf 57731273498697) (lf 3227975)) (node (lf 56628540203047) (lf 7315529805) (lf 130307900350637) (lf 12886179904)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 2056371) (lf 1695939)))) (node (node (node (node (lf 873787397950718084) (lf 15034081376) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 123159866572952) (lf 16577781975)) (node (lf 945853788618670227) (lf 4362592311) (lf 1859683) (lf 3285391)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 132506789404841) (lf 3309933)) (node (lf 468400752277372936) (lf 1712209) (lf 69826438324327) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 139652339056726) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 68725987057755) (lf 17114816747)) (node (lf 119307817394327) (lf 106115691372719) (lf 486445941139456068) (lf 3227927)) (node (lf 123708011454621) (lf 128106595147913) (lf 7181459499) (lf 1105999)) (node (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 62129722695729) (lf 131952938975276))) (node (node (lf 918828891648401540) (lf 64875347238950) (lf 69825498701915) (lf 9335178535360133824700)) (node (lf 120407194837147) (lf 12953575601) (lf 4353927053985891008550) (lf 3326247)) (node (lf 368681) (lf 1679555) (lf 62129722662957) (lf 1245263)) (node (lf 8707709976289488486540) (lf 1761367) (lf 67078128943186) (lf 109964048269376))) (node (node (lf 2214731785) (lf 101717107875993) (lf 140202699579551) (lf 17114734785)) (node (lf 2080595991) (lf 1459221259950293061) (lf 62129454243881) (lf 3195211)) (node (lf 96218610196643) (lf 14027432133) (lf 132507057823917) (lf 1695900)) (node (lf 12819243183) (lf 1777753) (lf 9224480056518695862450) (lf 15436636262)))) (node (node (node (node (lf 107761535877253) (lf 15436734566) (lf 107761535877253) (lf 107761535877253)) (lf 35737416572945) (lf 8255152219) (lf 8523849851)) (node (lf 152837887868951) (lf 35738356211759) (lf 7181492323) (lf 3178761)) (node (lf 1297071879269629968) (lf 57729796874309) (lf 128108474212521) (lf 3309935)) (node (lf 128104447402121) (lf 62128917192777) (lf 110621361574202983892762670) (lf 138549740404776))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 68725987057741) (lf 68727664902236)) (node (lf 119307817394313) (lf 140200686117023) (lf 1099008067021611234) (lf 3244315)) (node (lf 1335331) (lf 7969930299079227113608) (lf 15906726059) (lf 15301927012)) (node (lf 128654538801323) (lf 745555) (lf 508967238012370992) (lf 13087719478))) (node (node (lf 385055) (lf 105015777091751) (lf 69825364451415) (lf 572024230805094494)) (node (lf 121506572230797) (lf 12953526433) (lf 9076870068535266394278) (lf 3178801)) (node (lf 1368103) (lf 1925327) (lf 68726792429645) (lf 15302066276)) (node (lf 3288719403) (lf 4353854988144777773126) (lf 2007251) (lf 123158187999296))) (node (node (lf 5436088337) (lf 4161093658) (lf 1843297) (lf 16980385985)) (node (lf 6375596055) (lf 125907840311429) (lf 7584161893) (lf 3342667)) (node (lf 127005338443943) (lf 13758931085) (lf 139104127590605) (lf 15436316774)) (node (lf 16040452267) (lf 53332287348809) (lf 974951) (lf 13422420040))))) (node (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 729161) (lf 8523800631)) (node (lf 10805715081) (lf 106115557073053) (lf 436900847076180000) (lf 138554573062336)) (node (lf 12819112095) (lf 56630687899719) (lf 7584161833) (lf 3211615)) (node (lf 6715398561535624495238) (lf 647239) (lf 9298240007368015970476) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 17046683727) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 14832853147) (lf 8523833435)) (node (lf 118209782161559) (lf 4228309039) (lf 15369789603) (lf 3211535)) (node (lf 106113677910169) (lf 3837319128084159971336) (lf 7449976939) (lf 1245319)) (node (lf 1044936279962468488) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 109962706092076))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (lf 8855234388183685070992) (lf 139103322218701) (lf 16980599021)) (node (lf 972878685320454294) (lf 1581121) (lf 1892455) (lf 3244321)) (node (lf 6644097059) (lf 647245) (lf 62129722712165) (lf 1278104)) (node (lf 7315234859) (lf 981902380672499858) (lf 8892402629997261095088) (lf 123157516910646))) (node (node (lf 1433745) (lf 9076653869361651925158) (lf 123710025195735) (lf 17114718431)) (node (lf 990895282651873420) (lf 1728707) (lf 1908841) (lf 3227973)) (node (lf 56628540153895) (lf 1679437) (lf 132507057873125) (lf 11275567144)) (node (lf 4228243499) (lf 122609976533143) (lf 2023603) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 14362001487) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 119311441666201) (lf 17114783975)) (node (lf 14027202705) (lf 105565801250972) (lf 15101305049) (lf 3227907)) (node (lf 12819095703) (lf 127008023060679) (lf 128108608659657) (lf 3342687)) (node (lf 3288670247) (lf 1695943) (lf 69826572574823) (lf 11274936360))) (node (node (node (lf 84122371432581) (lf 126458199326806) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783081) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 7895918115861830975622) (lf 8523341855) (lf 7315693667) (lf 3326223)) (node (lf 123705863938201) (lf 110514274869385) (lf 7449960547) (lf 12214919222)) (node (lf 3154485291) (lf 132506252353737) (lf 62129856946257) (lf 123156845821996))) (node (node (node (lf 112711552868493) (lf 138554572243056) (lf 112711552868493) (lf 112711552868493)) (lf 100067571941522) (lf 1135030266232520908) (lf 16980484317)) (node (lf 1269787) (lf 35738289045536) (lf 4353927054535982596134) (lf 3211559)) (node (lf 335907) (lf 876635) (lf 68726792478765) (lf 12886147136)) (node (lf 846773498580123788) (lf 761945) (lf 1007715) (lf 138550679928886))) (node (node (lf 1695919) (lf 9076653868811560468630) (lf 140202833862815) (lf 17114833121)) (node (lf 2214846487) (lf 55530505183301) (lf 57731273498665) (lf 3260743)) (node (lf 10846928735012546469922) (lf 6241755205) (lf 139104127639725) (lf 1597596)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 1859795) (lf 14362894422)))) (node (node (node (node (lf 9463472261) (lf 15301640271) (lf 9463472261) (lf 9463472261)) (lf 35737416605713) (lf 1794139) (lf 16577781943)) (node (lf 1237015) (lf 4362592303) (lf 6913040483) (lf 3293443)) (node (lf 1318945) (lf 1646665) (lf 128108608430249) (lf 3211631)) (node (lf 97318121824393) (lf 53331750395977) (lf 69826438291503) (lf 125355600674856))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833321) (lf 8389369947) (lf 17114816731)) (node (lf 101715094462601) (lf 106115691372703) (lf 130307497681093) (lf 3277079)) (node (lf 106113677861009) (lf 128107668906181) (lf 4501501009324950700074) (lf 1695879)) (node (lf 96218878664867) (lf 8855446076609906966672) (lf 508967238281003088) (lf 138550008840236))) (node (node (lf 253969) (lf 64875347238934) (lf 69825498701911) (lf 2089087)) (node (lf 120407060603027) (lf 12953575585) (lf 128108608413863) (lf 3195179)) (node (lf 827433) (lf 1794253) (lf 68727060930637) (lf 1695896)) (node (lf 1062952877763674252) (lf 52232641470487) (lf 2023669) (lf 12885549120))) (node (node (lf 3288473609) (lf 106115288604825) (lf 8265145767599913156766) (lf 17114603713)) (node (lf 4228112411) (lf 125907840344261) (lf 7047274569) (lf 3244363)) (node (lf 100616656707747) (lf 15906513101) (lf 139104396091597) (lf 14362574934)) (node (lf 16040468655) (lf 6510288983) (lf 16980549861) (lf 16107724912)))) (node (node (node (node (lf 1122439) (lf 16107044943) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 6241869851) (lf 8389615723)) (node (lf 100615582834835) (lf 35738356211743) (lf 6913024035) (lf 3211529)) (node (lf 1297089471455674384) (lf 3837319128084159971396) (lf 132506789159081) (lf 3342703)) (node (lf 128104984289417) (lf 53331750363153) (lf 132507192090855) (lf 139649252048936))) (node (node (node (lf 110512261177481) (lf 139653010145376) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 8389369933) (lf 8389607532)) (node (lf 119309428072601) (lf 140200551833775) (lf 1062977070778040516) (lf 3277083)) (node (lf 319523) (lf 8560226109437932765320) (lf 16040943787) (lf 15436144742)) (node (lf 128654538793122) (lf 6107619411) (lf 508966138500743216) (lf 109963377180726))) (node (node (lf 647199) (lf 100617327796375) (lf 69825364418591) (lf 572024230805094462)) (node (lf 846764701413228684) (lf 12953460897) (lf 8781695141208057757862) (lf 3244337)) (node (lf 30239321546787) (lf 1794243) (lf 68726792429613) (lf 15436284006)) (node (lf 3288719399) (lf 4353854988144777773078) (lf 2007219) (lf 125357211287616))) (node (node (lf 5436219409) (lf 8187789354) (lf 53332690051153) (lf 16175079617)) (node (lf 6375858207) (lf 1026932878649893058) (lf 62129454227497) (lf 3178833)) (node (lf 127005875314855) (lf 14832738445) (lf 139104127590573) (lf 16107405424)) (node (lf 12819226791) (lf 6510288983) (lf 974935) (lf 13893173320))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27b62fc85fb0bfe17f43f387db0fc2029c206846b113a0fac2f985eb116722cc13749df8c46175431f81430a5221c237ec293009a221c07046998f761f5c347c6230c0222d41e5868f0ba908f621d8980845b08f411680708d1f050c000868f0e421af434c86e10dfa188c21b843f13be0d44154853513d7034414149e9812e279e0ae8258879f0f3c45a49e5837605324f1c601116a10dc4ef49e1887622d24efc62304ae09fc140814101ea1a4606880010d221af237ac3510b321bd4392871693bb0fec3ac49db8c3202b413449d98042008c3a2861304dd275e05383ea93ab010406649d38e92055c3ae49d182ae210a4e7c0350185244e1828912939b19ac2c485b69387270c03149cb890a0c641ee49c98946185427249c7880e101440149c580c604744e1c6a50e461b0a4e0c615110926fe2ba84c487e3019c03282c487d70fac2f283f08d9b1c9436649bd8c2a0c3c1f849bb812e031a355c71b0d5526e61d182210b7924de2fd8936936f10143ad49b582ba06924d9c1570f6126c620283fb105526be2ff86010f890c0e1718302935b0eec1fd83d29357154432249a981420fb225fc4a3097d269e04b88e6918f09a413380a3118d26962788505100d268e14989a18b12197a4cfc42508460fa2495c5fb125526762f983ec856b0adc15a8070933705640aa8796933305543c4499782aa1d2244fc23f113d265615f82c100e1264e05380ca93230eec18383e0931f00ec048495f82a2190432285610ab2207c4af498d8c8217441e944c5898a176c25f498b87760f822afc55f0ab2210a4c4c17d0b4a13724c3c5190975261621888b4930700e40d349818c3a19024bfc4a312d925f6121897b807e06a21dfc3bf08a60f724bcc61d0cc125de026812b01d125d6391868900011b9e39086e692e7077c12a4971808206a24b7c2eb07a51a8639086a092db183c2d084da915709c4455496b87de0fc41e0847892d31bf41a849678be609a24b2c39f064d041e135826903fe041a4b1c5d70bba0cce1f6833307e525862f784e492bf188430f887092bb01041a0495b89e6256426884cd02d6162c4384959893a127c4384955804e2552499c2f11265255e1ce832892ab05740ca4953860e13424a8c239045601c236ec3db064d089611286dd00c5253e10c82d08d4f1a9c031494d892e13324a5c1570f3d252610982d0928f014c0eb48cb8afa232a4a2c29504a9250e0f881bc928305fc133493f86fa130a49ec50d097924ee1ce848a927302ac13549378c021f4237bc6f706a124d60328067058524ce24b84b4926317ac2f0892f814e0fba48cc093123124b60538268925717f442649298bd21764493c51d0979248e28884bc91970bdc25d46498c5e1e0c324864b0c8e18bc3fd88291196186c49389230f72014c07381d7019e06b4141492792521f9c2f485d90eca04b449349298bd2176416386850eca04bc493c0e906fa014c26187b9124b056442349238bd217640aa879f02b2211c28d84bc9243045c16840b38166068237cc17704cd1a561a886950df1247e02981d8923b058c1538254923707e40a481be9233042406d491785f6130248ac1a7097a13041bd8019060122060948880922714241ce83269223029c135490f89461854187850f09c124362ac886a921714440d149098aa218fa483c08b00e1241605283ec88cf119c481c3c107d12406051807091ff045c16648fd8542198247dc4310c8123e611880708de716840bf84dc8d171a2c379835091ef029c18783ee91eb163c22b866291e71c9434648f1874616fa477c3150a2e0c42476c61d0c7d23ae293852f096923a6086842b08f1239e1dd83de8ccb0c9403c831e8cc719942e4866291cb18a413f48e3825a04bc3ee48e18c0e0aac12b48cf8822233a46fc3b907d9237611782e103fe06a246dc58f0b6d23662f4865491af0c3c1f948d58dea0d42469c61304d1234615587e6919f04bc06248cd88ae1982465c6310c660d92464c51f0355231e0bd8070918b08dc0d548c38afe12f2460c571097922fe30982c104d122f60bf81a691771adc377c71b0ddd22e6187861507dd22de30e855f0c7d22d6311864091671364335417582ea0692458c177049609aa457c01505c60b941a048ad8c020952455c17b1147228c15a88a98bce09b2453c17704960992452c1f5020f041c03848a3856a0992450c38d071e0d0a44fc22f00e1227630883ec91370c3c27048998d661aee39286ba912f225c11982370fc5225e3d182410f691b5e0da86d70d9d225628e81a48daf1c9436b489384ee08cc0d048918cde1f72447c78d100a146c40446b18dc61c8c358488d85561982445c06306a21a9c39286f491130a841654887819e0a02442c4a30a221372441c167099d220609c807090ff0ee42ea487d8c16096243dc04d03b11abe378869b80c61a6c357418b8292062a43cc43b0c812186305886090ef090c01d81a890eb0004031868d0e4a1a9a439c0010d231a44347487180020d4434787210ded21be2a2863e90db000434d869890d7188c31f486980f6219e03182270dbb1a9439186dc90cb14540bf81a890c70bc41e9436186c20052430c16704a9217e0b68591099d217604c829f04ad216e3e584f10f99216642c884109e2210a42cc4fd09d6212242bc7c909fa1f3242ac2190595) (q (ReplayFast.packedGroup 6 0x1d2c3a38a89851a221a543c29b150b087c1654a838eaa1d94338866f0cda1d3c3ad876114eb087c53a8a67145e0b4253ac299023229d2109c29b04252a06219848694ff19c433e883e912322443f34a7d94f6214433c883e94f719bc336883a94f30e141c585bc94ef15fc4214a75843e0b3a539c2e705d217d23f7c7ef05e929c641386710fad29be1cc8439090929b634686ce94d719f433d883a946b18542878a3494d30a641664a67841a0a5c1654a6394c61f9c532c66d0fc5298e3388a618cf6214252fc7b9108e29762bf85f70ca9291631480fd1489296e07880f30cc129661c583890cb9295e314845b148928ae2df85b9073228aa52ac629055a164c32f48d991b2130a529c2eb003929363c88a4c94a3162426e45538aa61bda527c29b0cc12936004801300221c6a525c29b146d292614982e0948f163c301865c948b0abc330498785ee261a521c2f70a1e12ea520c6310ad6195250fc7d9143d281e0048a06936705544d94a3f860a162426d4a3d85460a9434b46ff874e1a2c37f4a3b8c520a6c46647a58f86004c00480110f4928e631488cc946f18a44fb4a35861e128c48784db040216a429c84bc946710cc21c896894630a6c1654a2f823628b60a78874872f0e7c1cb8a22945716343724a29894616fc2de85450b1212ec26d82eb144f0c1418f48cd8c0a23324fbc60313ed289634b86ed0615288e22a845b111525864b083f2941f00245074a2180221c8a50fc013002200243c54a1b8c0e058c12a466787d60fbc3338a1a943b018c38e8598943717bc26d4a198732222a50bc3eb07da00941e083c300260b9a50ac451060a0faa509c5331423000436d81b4941f004400987129133034444c809c941b17bc1f44a0b8a8a16fa109c2130595282600980110ea1281e00980110e49237e22888de940b10843484a03870e1abc18649fd898212f41bd83009397181c12a495b8c1e168c26d40b18f1e21d2049c109012602c249dc81310e91c3e10885491115066e0ae8259012e03140cd80c688c318744bc82cd05961904079841908c201ec34d870e91d31b8443a48d5846609dc17047fb902a0ffc40847f988121d4a3fbc3eb07da185418947f5807a0ecc04847f3806202423f8c4990ba91fbe24d85d48fdb1e5c2a8879a89bf137c2f184e28fd7182c4ad47e9881224ea00ac74100291f4e39d87e88f7b1d0c3e947518e4e1d423d2c72f0f791e2e39887a48edf1ce43c547298e7e1dba392c7290e491c8e39e87228e431d14390471b8e561c6a389c72d0e251c36399870c8df70e3c47446e18e6a1b82172c02505c9170610185c08317008c0c54315871e0c52188c38f06210c4e1c7831286cb1cdc37d430d870e0c32185c38706150c261c383088027004c1b2400980120d92008c01106c900563fb80148fd31fc400a47d38ff200523a8c75100291ef63de80148f4b1f4c00a478b8fde00523b7c7f500291c963b780148e471fcc00a47218ff6005238dc78b00291c4e3d280148e1b1fa400a46fb8fda0052370c7eb00290d7e1af801485cb0b9400a42e785ce00521aac35500290b8e171801485d30ba400a46d58dc21b52364c6e10d911b0637086c08d731b8435c46a38dc21a8a1a8c70d06a1018e386806280031c3400046938e361a4a368c7210da11ad639086b48ddb1c8437646e58e4a2352346c7250d191ab639287128d531c9437246a58e461a921a8c6fb06a1018e35680628d4b1a9403146978d52018a000c69700011a4e34980008b8319a429c85c10b51256e176895a93130ff44e548c784ea231a48ac00912292176306885c8deb0e2c37a485f8c16217a4bec51f12f923be3078988897f144425f48e985ca23ba462c51b1189166e1c5859a874f0e141d34599871616622cec38b0b3911961c4846488c30e2423044638712118a1d2c38507490ea61c283a886030b8c1804045803e0112021c01f00850ed61c683b4876f0e341db40af804202ba058c0210161062e0fc818a8313008c0c445a78726169a0c3c023030d11e61c88478878f0b9c1e342ff85c60bfa2d4c3930b5111ee1c8847a88ef0e4423b431585ca0c52188c2e5062116ae1c985aa86270b941894699872223a20dcc699037227f2500c58f13ff125c26749fd8ee622d44ef843b0f0619dc3bc49fb8c2a0c3c26d495d861e2572355c6ab00c523ce04e868f800223cc35941b98d1e1d5c34c8287130a1a3c4fd86770eca187431f854501d2038c3a8891f03a2013402881b893f71a3c45a843b0eb527e603e85bc8d1b1a3400049ed88a225e24bbc03103411bf630e89ec8d1f1a6414386fd07061a3c3e1827305c20ae44ef88288d1f0e0c34746fd8d320a1c4c286fd04e60b844bb82b493ef163c32f46fd8d321bf433b89f70f82277c3e849f793f2278e15589e2837327dc0dc807093f3209c34745038a06141c42149f781aa034c1b2801513eb06ec0e841b9837206dc1b280d7002927be2a2886a93db10ec31e4887910e038a452c2f1063d1bf64f088130d1e1f1a34cc6990e9d022e04588a48d3327bc37e869913c21f744f6874e8dfb1bf43b649f3894e053237ec6230d32261437e87d713be1f9a37ec7310fb21bf44ca49df8bf6277c4c049f1815609a24f7c9e111c61db2344c00102b61a2439186ca93db27b445a87d713bf10fc21b83cb13bd) (ReplayFast.packedGroup 6 0x24e630c8938951b18645c4459f8a26167a53fc571167d29062fb8a4094ef15bc549489194fe22424adca77151912a6254895a941f1eac50746fb804a1bea18ac02506290c4e012831297530b2c168829702361a5a5cec82900122e725d3c14903112e9621883d29747175c2f189fc97430e74279831e973f0e7418f4b9d9052004c00887208853044c2148478973713cc1838af795ee0f825ccc5e30bae12f25cbc51d05f62dd41bb84c4972305fc30b8aec96c708fc5ae489b8afe0762117c5170c2e05fc187889b09c208fc1178b90913705fc28b8b6311352b7622b845515b9260e28e898296c717c42f1817f0a2e2d8a576c51115d92e56175831e972717cc12f83f2972317c44ed4b8f82f608bc0d14311804a0c424edc2b513b601c25c6ca070086069a483c4f30b1e241a5c5c17f09be170c0d14b89878602ac1f94b87873e046c245495389da125c4a94b4f969e2ca25c2c457119a17441ee410f84d6043c1334b8382260fca5c0c097131514de2c581b30a6d2dfe14687a2815f09340574b7d8eee0a1c3d64b7b8042008c1354b7982f60afc1334b77846a00c40d546f984961be255ecabd07c12dd601c82fb067d2dce0a8887296e315644764b6396c6099c0d4803f056919a60bf84dd04ce09ac087866896df180c15185970cbd1ac61e98ac105ea1ac404d4b6d807206aa1bbc377076d2dae3ed82190f592da63f082190f652d9e125824d0f152d961558a3696c7007c01181a89507181c54186a708b61982500c60314012d8612682b516c201c25aac353071a0e3c5aa833a96c302a41344b5f808206aa5aec03f03552d6e08d82c904fe05040ee887496b3092c0c1826a96af001c0c44b5580320c0a5a9c24b05c9281e0d18089034d24e6126893891531dd4503426591520992483c3070c0a115c26685cf0cb923f62fd88fc8207040c48344e38c2a145c18784e2927f07ec0ff814c87030e0449f4b518f4205543c34b4f8c3e153431f4b4d873a121255dc49915752d2e2c784ce84db09dc11f822f056a01c4051826c9203185c48048bd84ea22f25a4c27510c90416066810501912d1e13a817f03520334064810511f11b463688696968b078c0ef84ce968709ac2f9889c86470ca419184010619089e0ab82269683054c439422782b2089a59fc50d094612ee2fb84ba967b04c459e459f8b3e12a44fd4b3d824601c21bfc0e301be0dfc02a4b3b8946243c56989fa967315d425f81d906fb006c1be830080ef01dc03c85be92ff14344bf4b1d963a18fa59bc07900ea122259acabd07b92cce30f854f0c7d1c3e11185570e1d2cc63838462965f058c0af88748ccf0c3c3334b2d87720f4a595c2a113952c9e59382ca886b10d431086409653190431f8373086a1bda593c18f04a92c9616582d115d20a7408d888a96470874590c11b05a12c7e08b80c2963b173c25a4b1b89ea2c2a58bc549162d2c66108870f11162c5e30f863e962b164c2c6888a96270e745844b11873a13cc46d453d80a207640e7853d037d19a6334820305852c3e0ae84d2961b0bb418f4b0b8b2216f2584c4f3060e0c9a500c4e914012c1e29885d4960b092c30b818304dd2c0e1ce8488960327dc2e784cc95ff0b3c33188cd0232046c2c9858d0c4e222c5158a1906e6121257ec3eb07de25ac2f9811313b52be63128af88aa70eec1ee45478a8e154a57dc58f13ee198c3128a2295f3189c44542ef85de0c7a57bc5d309992bd6313865c94330e8c50c4af3860e1332578c39d0a1216f2577c5550b712bb625184e09183146c4604aeb8c461f3a574c29f15cf04641664ae584b2095434980fb0d6e0272571c5dd07d12b86375830895bf181c56f48f9848623e256fc2a104ad2b761848adb8dda1bda357c4cf099a05943578308920309cc15a826704d206144804ad9849609341714ad782ce065256ac60508ae197251fc60507ba28fc32e4ad38402061a568c4b50ba60f4a567c27f050214b406886c112d12b3621b864095971ebc1438778917302ac1e188b8959314bc2ea4ac785562182562c2a9054e1a5a561c5dd0975072e2fc85fb0bfe24ac49b87451052203441a84a3075e102c487830f0306136c1a184670676167c00c82e305ee0042023c0470366072a43dc23910f52b0607780fd090d03b614c82cd01da0a0255fc49909692af62e984d095771bdc24d8872957308ec0dc4ab7841a0a8c1654ab58c2e12ac0c184dc956707bc44549df84261d5431188b50c7e053c21d8373086e21b43ad89df12d21d942a48ab18ce61d82557c14f0d192ab6155865e8e2b0aac14245638ac60d4438a4aab82861752554c58d0cbd234e15c88d2954f03d4140463d887e155c31e4aa5870a0e242424aa3870a0e2c2db4aa18946143c25e4a9f902e222a109c2130e91235e30a88d6953b14641804a9b80a2007254cc13f03292a5e0b981948427084c3b14a958552095a548c8250026002400887bc8aef2a442bb4a938af2160c5104a918ae215f4510c8210026002400880148aef210c40c8577002600245104a778af229da547c5ff11cd2a363da85710f612a2e10a821f0f452a0e15982b10d4d282610f82d08427084c3a781550e961d1c14480e900a2014c5048a830caa17dc4e94a838afe274a504c7570c6218cc5044a2b8b7e28ac1d186a684272a0c314829b0426))) (q (ReplayFast.packedGroup 6 0x16b432b86810eae04ec30e82450d9a1f6403487370c7e15643d58791846606e2034c0690f211b3612286230d9a242440c46cd8d9a20740348791071e0e4c28884a3170a2fbc26d815d02fe183c3e18be310511b365f5881917d2188c12282c70c7201a43c885ad07220e4c2fe84f10c7e15142ab854901da19045f68293052a0a5c3e186130cd617a42ec892909861ffc17586cd05a21a1c08b843107060e341c8849307ea10dc445807d00ea0ca25f8c30707b91b36122855900d20e0c111870f0d4e106c36685d5093e056a5f6c623048a03b41c182810596107c3874beb8c4624241224be9848a292c4144bdd87060b3412b825501de2f6609f88749733155c3224069848a01a458b83830c462e6445a863f083e155c2b44b9980d2188c1228bb705060a0458b814103ce28424b0c38f07220e4c4b04af385561fee338882880d301a43e186010ff61f644128af310520aac3148bed0cc22d56408845706a52bce3fd87d9096319c441240698ff61f644128069051205543d5435b812e2a3a1a9c67d102901a612887fb0fb220940c6835b06ba0d4c33888290bf618a43ab8273115219f4096881513de295c0348811048a17ec56a858d08ae0e0c1dd8a6f151e175404d84b10d7228ca258c5fb08ae2a3c1dd89ad131212c43584069871e0d6c036806907222a340538af301b6030c20780df002e011257fc67d10492286139812d05c11fee41287fb11421f0c368c29311120a6c41441738da205ca579c38f0722275a450ca85048922261c883930c5e184c33547fb904a1fec40a88890cde20a2444c245043e22223fdc2450a0e180410f838308fa228441482a117da20443fd8afe9143055c40c82950c020e3c1c9886104aa20740ae84a30c1e1392410c5d1148d15a65d786f6830f05240c3433b812e0f8a122c75717d620941c9838d0ad2208457985c7040e2fa433f8bf10ce61f64414833b1142103420888110ffe2d545fc8393071a15a4410867f0fb21e4419d80690b8e01bc12281c10a1619cc4148bf1040e0e3c5cc881d170a2ad430b84db0bb62f625ccc981086e0eec18383dd0c3a0e0c4c0863f059610fc32d84cd0a52125c2b14b558ffe0e4c1c685691042171c10382370f5618741c1898105a210fc21b8a5b0596222459982a30f86222c03a807d16aa207418384f7064d2d560bf8bdc9143209441487d9040e0e341c8898105a210c408b849286770e342b48737071e0e441fa8b55080e0fec3ff881111420cec01b83eb01420b8c2538b9915c612f25fcc8890f852fde202881497d32fac5f44bf5813e09aa5f7c5fd0aee2e1440e4beb95e615a4410838d0726171c33d866d10521f641038a3097b31e442b4882100de062449e8bd897cf173c2674be582ca0652496c61912592bce579882517ca19e44104be5902a2fac4108af3104a2f9433688290706295c14d862905962d6c1664b21842e2c82579c82115e62f9c3d549ef93de1d5a5f3c1591032146c0aa879095e7208445a8be717e22fbc41488ed06e610c40e0882107060d6c1ae838d07220d4c21b88a90eae04bc249840d10222bcc5f9c6f71682158a5f8c5fb0ce620a2579c4e70a52149c2a688190a3214343ff8af310392fbe339882087b30f642684bed871e0e441c9886104aa095c40e815d012e25825f5c7d9104219fc410867b17d320945f3c9e1102927be1c7839107ea27ba5f2c5fb0cda20a25ecc157103127be4eb87fa8aef17f43008bd88ad320842bb835b14ee27bc2b44be3854209525f0c21711152f6640e817f0f8515de3d5857717b12f7e3728209042e1a9a2bbc35b06ba05642bb4bdd8a2a2e125aac3f5080e2d543ff49618c2a25825edc35b06ba0d4c09688a897b327bc4124bd7889a11140094bd5887619125e5c20717952f4e0ab884097a31b1c08f45cb8b9609525e7c1f70b511a3e347809a979b0c344b24bcb85260b2a4e8c9d10f352f2654287e6978f13fc0eb4bc58f2a087c41d4bc38c3a233227fc56d09fd15be2c1856f002513fe2c0801289d313a427f884109ea210a27fc4ef09fe2122274c7970f3613a43cc4bc18b9218fa4b2c02912c92efe27d8167060e1834200886109a2134c2e9865b07b9272e15589ca977b0a342bf86330ca92eee367817297731f3c5758878976f0a0c0e3863e976b015406a80e4976701440ec471d8cc207bc32e406380c61c725d8c67b0f9d2a7626184bd06f22a722b3c567097926a623583c3135110f62ae843d0c892ebe0a78872975b1a8c3784bab84e609a24e1c9c3023d2e4e02980e494a3182c0b382588af7057452845698af615a45484ac38bde2b0a5c7c2770076030a59cc237167123de30c88f69713008c01284de970b0e3c1c984de95ff115c57f4b1984462c625a3c515168d0e5e1c4839696f318145c24b1587162c5250cc38514312dd6306825696c3100c5374a238712288a57bc60915ed08be138822e95bb0e2456e498380162d82333c60f0ccd14f6003853c820f2dec08349159306245247bc40f11ed2db61388b8e9637083c58d4b3b8a1e2cea566c621159923662fb88d893eb15b44fa4977846a25da499c5e7172513b6276893296ab2d544504b3f8a3a2dd2549c51d16d9290e3098b78925f1864497493d894624f2460c5f71181261e2518a428ae715cc4c3487b850e21ea547c3fb151d) (q (ReplayFast.packedGroup 6 0x20fc605885307ea128c61688510a1617ec41f87650bfe20d449b80a7073a305c0aa82eb0f72308c615c9e110a5308e2fb8bfe96ab09345aa4be9926e17ec3b285ff106a072c5e4c0a704e6031a0e5c5fb0bfe20d43b289370bf22f244288be90f3e072c206883f185630b46134be9814e1d1413a817f0a2a2fa461b41cb8bf6072c61343918bf61d942ff8835126e029c3a285f918461e7c13a817f0a2a2fa461841cb8bf62f2442887650bfe20d449b80a70e8a17e4251850d185e1e7c61c883f0396142c33c88530bf61d942ff8835126e029c2e48407178e17740628641125e009c1e88390985f09d40bf8be9185d30e66158c2d8ae217dc49e4bc98bf617fc41a87650b5a30b45e44c37927209ac61ac24b0e41308e2fd8c269793308c14985fb0eca17fc41a8937014e2f243cf8c3384ea031a617cc2f15d92f262fd8bc898632044617cb4704d5308e2fd87650bfe20d449b80a71852308c3cf4c2d881a1a12615c5fb1816214a614c27502fe0992611c5fb1846309e0ab8846984b280c1934c238bf616b4342868308fa19240aa87b90f06260c4f74c2182fe09b260fc04d0aed30765d782ed0ded306e0bf826d03513066180805306f203a260bc329004e030a461c137024e01c2333c5f711850e3e288840f061e01044878667068205e4050838e982b190421b8bfc982700443a84c11853a08441654c0f825601c2606c0090022004c3914c0b8b9221e2432c7c310c930260bf827517f601c42f88c078b4a1bea602c4c3065a12f2601c03d119d30062e48a6701da1a9c10e8ba897ff15fc2614bfd8b922c5c31e86f697f72dec3ab86dc97f305dc0d346bb80920072201c4030d752d6e08c8b5a97ef00f403848c7918e1e725f7c21f15e12fb643c880a97d71f243e7836b0f992fa601a827502fe09945e0808b01852db62888914940f00d406448c782ae211240ac8c70c061814417422f84e205fc117851107262db450385df10291bee27286fb09b92f8e282831e97bb242441885150b42137a506c40b0a2e0c3c50684e0942b025c50a4bdb8ad6130a5ebc5fd0bfe20ba5e3c5c910c618fa5e0c17f03452e865d088430a0220225d0c50509fa20125c6c17f168e2bb25c2c17b00e12d561e185f496a725841374b47849a2d4a59ec30d063d0ec648783b1030a01c257fc0090022004c3b74afd8022002400987d295e700440098728942f004400980090e5125b6188882f12fe20c20b9c19503d605ca289c51312d927be1468a5c93b7142c28388089367055c41649958042008c1324983907e112c3c1496b88620382463c8c71099258614982cc92b7025c4a8c15d12030a4c13248f985d60ca2463c6091069227e2d084dc9113266c4d987849103122c20c846490c7151425e48298a8a2f0200bc01717ad08be00b822e904b005c44f456f802e15ba27fc01709fd207600b8bc68207005c081426d802e09b240cc0171305205600b89da9023005c57e47ff802e2d1a3fdc01716791f6600b89008f87005c47c4009802e0022008c01700211eae00b89508eeb005c50b4013802e004a15ac0170569022e00b808a8eaf005c4ca46dd802e231a116c0170459041e00b81068da3005c4b546cd802e2202038c01700e11aee2e6843b10c515de06f80e9084e036a258c69907d90eae2c084b085f300cc17c83ab068912c617e84c487271444251891517190e461828324871f0bec171438392b61edc2ba884e86d717244844365890e0dac244435d85360b3200bc0170aee1d5a1a9c0350039091610c819f852a0b2a034c3071741005e00b87d9048a1b344128069033e21543d5828d0ee9067e366882505260a6c4148889052a1f0a05ec0790b7901b608d822305a101a600b87d90d9a209403487c30da21dd4366882505960b3408b806d102a112c071866f019e20a4037c629050101b6122821104460e0c08c86a716b61aec346862d01a2050413e4069802e1f6412282950596088c1088bdc802f1b3441287fb002e0a4c034824500de01b432b80bd10220b1451b881d02fe25840538756817b02f43668afe817b005c1498a391029005e3ab819f1052005c366882500d209dc05e86190c2e204440e867d048a163c278881513de115c56a85cf0ba2133c1ef815d012e09920cfc6cd096102f63e186cd104a091457983530c52238451b815d0cc2025c40e896116a9005e3ab86cd104a005c3e18af306ba095c5f1809700d209dc366882515e609141c7839306ca02f41708671033e20a426f8a37103902f6122806900821ffc2828027012e0e3c1c88117027602f440a8bf707d60e7458186dd10210e3609688d486cb01a413b8bdb01850d7600b87c302ba0d4e366882515e6095200bc2450d9a2094444882900d209c45c2881d0b1e13c400b815d099e173c52387570d9a2094444882916aa0e3c1c880a712662eaa00bc2450d9a2094444882900d209c45c2881d0b1e13c437c838f00de0d741c68267037e09341b2801710322cfc1a94be385161dd21a9c7ff048a1b344128be3040e16f41ce835297c701a413881a1006a1d5a00bc6cd104a01a40ac87ab04660a240e7801703412e16034838f072605fc13385f109c91cde31189088d9b22d439b88290d9a1f6421d8677102915de03485770bfa17fc300881d10221f0c05389608e6f091436687d90c72) (ReplayFast.packedGroup 6 0x1e6c31785ff0bfa17e425185f7080a0be43c68505073a01b404282eb07a2130c242854508a2273217cc40f05f1168601c85ff0b921f6c407882b09c60a4c05645138082145c45e44e38bfe00cc3c9817f04ea072c2fc8c29132a099c37c809f014617c42ef876f18122db44bb882d075305643d64039839600e4338874e80731d6c3aa803905260c8e2e480ad85962d6c166403980661d240bf875b0bfe1d640e585fd0bf617e43368761136e0ea43ae84fd00da05640a9874b10da25d4378869d005600e43a982f1073a0c8a01cc17f061e138c28b85a509c217c425589d904de02ac056875100e200e411a81a48753128c28885f7121e199c3a9874b0a0a0e7410c8a28810b0c7c194830d175a00aa019c033039619dc042860107520ec64b787c687530ea40428033039617e415c8273132a0ec40538bab04ca228c2f9815d0cea23dc4ed85c9018605540138195040e0b84565887908d31edc1438780876317fc0428833181620aa1d4c08503071d8c605875a82e700240098c12810b072c3388033839617fc2fe85c900660fd4042817308fa103420587550ea6142c33783a90ec505ce0b987dd0306302c3f2418382e62e240b9808500661d3c20787d507ea142c3ee85ff0bfa17ec25185f702aa2abc53187a30dd60e742bf830d172a130a0b9c18d02e6060c5588c0b118d060e0b9808500660fd42ff85fd0b92060c20783b1102620f4401850b07532abc31f8641175e1bac3808373086e0f445fe830d063e19941d443b182e63002195ca09150a01b45f78b1702322aca0c1c4a3010a00cc0e5875b082a24dc18785130ec105ce53d85f7094612b40e5862f0c72021401983f50b9a05cc2078c3902aa2e940a781550bee17fc2fe8a09150a03c40c187af10062abc2bf86eb0d8a130c186811f05d619920c1c21f14f217dc036832b073a2fbc2d08182865725d4346869d0d4e00b40f581948307130c0f782eb14060c7a0b9c5f7006605543a5857f15421052042c03307ea072c2ff85fd0fb61d64618847d082220042858157105a0ec44b64033839618042ff85f9006605cc0c187db0f7611ac4d480a7113a0fac2f985eb0782009419588b30d9a0b043ab80db0cde1f944c284930eda0214070418382e600cc3008c3b08d2244c0e58183031a029c3398bbb13a111a62fc8601039600cc61d8173030606342ff85fd0b9211a413c87cf16a2053c41487bf0a16101c3b5812f019a21b432080270de20f44186832490530c3c59d882908ce13fa414c46b061e143c23383e909522b0c17b87a488d317e40e5818308d6029c44e83eb0be617ac012867311660a4c3ab8073150a207c617432b8b4a0afc33541838bfe20cc4d985ff0b921ddc40781cb0bfa05540a787ad030625b44398c14830726bc2ff88cf0306110c2248afe830726bc467850f094604bc2ff85f910522a8426285dd05ee0bec57f846909260cac27081830bb210bc06b876e919f143c2d184a90ada2ad426282fb065e0b9404f88ce987705cc5bfc66f039505ce0b98b7f1713055c3ef4b7f82e629ee53d8ab182ae20da53dc157029e205c53d491382ae1f220b9c5c902e61f7448988790fc9244e61881730fba072c01986010f760be43ea862f12261db40aa8b7e922718043dd80a70bf6298c20285f70a160e742d0865508621fa4242811708a203141f58027122516862a2857f151616fa0b9c60102e61f1c2d0896f98161f3a2d0c405094606340e586010b9a18bc2fb876b16a215fc1468a5d098610c44b741739862128c01981cb0b9217e4053817305f230ec4e38803107a2eec285883b0b4214344bf8bc717120c142ee81550c8218fc1f687af07a2151423a822d156130ee0b98c019816053c4118a7b90e61a3460042f9814e0c3c47b88b90a1e243c4de84a90782008c0c2818308ea0b9c03882f9001105ce05381cb02e629ec5ddc6010bfa087c2838a09022e03140138a85155e2a640ca81eb177505ce2fb81cb0c5e18e405384a3095a18042fe85cd080a05cc0aa8ba5870624f4261877f0f6a0bac1468ba514b930e633689da82e7087c2838a09022e046408d80c5004e2a1453c8a9902e500be0178c3782560312618c5ff0fb620ac6188c0b106530c60e585ff186219b44184c318bfe203c1c84ab18b8e09ee1ca831e806706344e9818d04f61d3c0e58c31156230c423e86010e9a17fc3ac85fd0a0e30dc0198753080e0ec65048a85155e03c437586c5061a047c03e8029064d00ce05680ab00420c3c287890f076206140c1834300e200cc3a84c378bfe1d640e58c3108d6128c300874d0bf222741f585f30bba09ac26b866f178e1d8a618c4a30bfe1d643aa81cb0eb626dc49b87610b4214344bf89fb060a1d4c2858965185f17240768c1794ce28b249bc755072317240768a6700da28b20e5c5ff0bf617e449b87650e8a20d405381cb07221e7c13a817f185224e4135808b04961c845f4c03503410e462fd8c27126e17ec3b287450bfe20d405381cb11460e442068be9107d228e13988c3030a228a1c8c5fb0eca072c1c8812f0f050e462fd87e70396045c60b83911412214260bc5fb107e072c5f4c117187221442fd8a090fcd072e2fd87650bfe20d449b80a70e8a072c5f4879f18522e3c15a4be98bf6309c2fd87650bfe20d449b81cb04e62fa4207880d081a)))) (q (q (ReplayFast.packedGroup 6 0x1b841ae8ab712da28ba489c83b0aee09bc0358188907715dc08580de8807080c37d432b88ae2a3a045c4030fba1f9c1958275011612c63ed86291225022e13a817f014e24e461487010f16000c01a80c301160682201c4b1107e1cec409832b0a2627641888403107618a414d835d14aa26a24ecc27502fe029c49c8c290e020a4c3e989cd859a00d458f44b18656144c20980a7096230a408c89609227115c0bf8617119a1974149858904ce17c437d44b187ea09d40bf84c707aa029c207893918521c0414982cb059a081c08b811b1782030c28a8027006a0054258870c86570cac3ee87e707ea1f5c2638251139a1f5420787db08ae24dc547830b0dd61bc435c809b01de03ec48988ba939b0cac3ee87e70f1208f43f283f50fae131c18b850b02ae104c3ef83d50bee295c0aa87a3029e15fc5d7886d139a1bc45e68696939b295449e87e286570cac4d9c83f0f2a2adc409862905360d744d4c0ed12df0b2c03d89c29177121c1b284330dc915a61b8856886570cac45d8967904e1e7c4b382d1059a087410682991459259e41381190236305a45dc3f512da103c18b84c704a2259c3c98457126e2a3c18588bb013525b61528ae692cf0fd42078317098e2adc1ae8119023624ac49b880f145924de22b855292570e1c51249138c4a2332481c457119a2de44d684850c4a189c185836915b523be11e8780919f1e0c3b980ac917328ec419489d94761e4a2bcc6550af21a12366c23d104602b22e4c28d03861e7c0aa87b8838717243c28629053609fc0e182ca8b932adc314835d14ae2964517432b87ea1724413879f101a055c42386cd10a621e421d898d0c8a187c310815505da0cac2b146cd985a1a122e4c5c9113a1b3244fc5cd05960b343c7862916b522762fb85cd09c5219623c83f28e03185c5ac46cd8b92138c2d085cd82ae0e46314829b06ba205c1c845a18b421a122e4c4e3156e08f4411835d14ae28ba2d0c5711279138e3c780ad8c520a6c05644b18a0a0e741088c24880709d40bf86170a2a13842f8826b021e02e443243b18e3a1bd432e427b816a09ea1c8cb5b05950dae00b80e2864702fc13dc12b020d02ae1e180ab012a1a645464183954e2b3a01cc24d078602ac2588094806700cc2fe8039107224ac2fc875f17ae103430087cb014e11ac1f58025062619bc339884910960fb42f585dd0be617bc3be8c030eae19ac137820106d6169c4208539180900e62fe8033007224ac2e486710305072e336884a807317f4019892b007221243368c0b109500e62fe80330bf22f5c3af86010f9600e420287e1014e09d40c6881b0bfe072c20789a50626201c191839d05260994134893300da1144042822f87a212120e5c5fd006617e45eb875f0c021f2c01c80a704ea1f8440d80b106260c8c497829312cd02c602080c8807300cc2fe87e1007221242e480b1030721e442540b1806619b44954039806617f43cc881b072100ce30081cb007202c433987cd0c0202c40e580390b5a00cc3378bea8067180405885f9039626bc3a680330f0e17343df850500721034235872f0b92128c28888ef0d9a19bc3e78407178e177432083e908620f44182827b092502c601c81cb0bf202c40bf818308d608bc0538275081a2d0a117c1cb007219cc3b0822f0eba0ec41b5876287632dfc01c422f8bf202c40bf80390306072c2358a0d0ea614143aa80330b922bb4182866f0ec6101c32083d1086e0c943328bfd0d4200aa0c1c039039617fc33988310bfe1d64058817f0bf2144c1888aed105a060c1b58832830717fc2fc80b102fe1d6427182930072144c1888aed105a17240ac87770f5a04bc2258a88816300e401981cb0bfe17242fc87490f26029c235840d07d6227401285f30bd619cc459879b05260ae43ab878900e60b2c10880ed04fe050405840398c02060c01c83b08307168401c81cb0b921c040bf8183057209c41328995014e08bc3b1875d0cea24243b041838e0205fc2d080390bf2060c0538275185224e413585f3049620a447b88b90fba1f943ef84030fa9060e01c81828e0300e401985c90f3a21e43ca46c5864a199401545a18bfe00cc3c9817f007220cc3ac81cb0b9217e4289831115da2f7441644e38bfe138c3ac40398c0200e40e585a10ce21eea2d0c0390c021f1c30085f9039626bc3a680330f0e17343df84090bfe17f433685a10f9a1f2442b87008b9b103c18780410a2e2574254834306ea1e9423889028b4319b43e684a30a2217dc33387a1043216843df84090a0a0e7451445a18e5e0e3a01cc1cb0ce200e401981cb0bfe17f42fc85a1014e173416086c504ea05fc49c826b0be217cc12588f71052227c45c87dd0f161f543ef8405000600d4178875710ca01cc3f1839d010922e60bf827503960b0414988cf1172244c001803510ca207c19149138dc20c8a467c17f03961f4c41b80030eae25dc0ac87ae913f139c44f8ba091731724076827f059601b40ee8141040e2fa447448298bbe17c40bf8b6d17191b162e6829300661e243c783230f29173601c85a1014e00cc0e585ff0bfa30a433687890f361e542e6879709fa1b143c684090e030e7403682f101091b160538b05185200cc0e585fb0bf2103c47b88b9137a17cc38d847513b209bc01b818500e230dc3b345cd8066072c33680a71852) (q (ReplayFast.packedGroup 6 0xa8c0e181cd03fe2cdc2a141ff89f20e1c22b8195099619743128a330d72026a0fac6b302c21a320e6c2a5043a15a451e4017898e005c2b78792817711545404017919e07fc196808b098e02fc46480370296073401e80bb0c3200e405381f5002d052e2f98b47125d005e2638619014e08f4035808b017e00f401b826f02ba06245d3814b002e0cbc12d83330722125c27584d08667131426084ff08e6258a12dc25b111209762fb84c084b71edc101c1550f39005e26380bf014e1864497893107d617741dc83c10d320cd444488c7051a005a0fac23d003e186412d825d0226042c1f689630bde0ee41e082e7029a0cd444481bb0eea014c41d828d118d073604584c7017e232401b80bb0c3200e405386d103f60cc45a382e5030209bc0fa8203127e12542f784a70666222434c84790846038407181cd0b8e2744274858f0999232604580a7132a031219ac4c1097a0bac17b84ff07a601544b541ff8116131c05f8619014e07fc19a892f07d617cc228842904de057419684e709a2173c527432d870e02b20ffc08b098e02fc30c8039014e031408b812102561b44012807103fe2d1c172818116a507fe30c86d1065a045c0ff84ad003a014444441ff8c321b441968305003a01440ff879712921ec20ffc4e70a3207fc131c58f0c32133426985cf02ba27dc32e829308a2267413741ff8f3625243da40bf814e1864189892f0da20fac2f9806b00ca048421480c504de2d5c02240ab827e1342045c1ff0fce022c05f80ab062a104c3c180410fce1d1413a88f5013e028c464826312c21c844b787b917f2249628e892492df0684114823500e125863a28a0d108e25840d348c98fce010447a80a3013e09d44b787210df20a4c51287b910aa0b2c4288207119128960bb8275034208a4161496f814601043a28275141a211c4b081590f722ddc038817b034d258619b815915361ee247ac2751352030c08b812111e902ae20783130f0609d430c80a711621d1405589a90e4200d44f280c300d6045c47ac96112cd0d760bd81a083ff07fc3ee808b107202fc47a8097014e20ac547845f0fba204c314829b06ba2dbc4b74a0d85f61aec5cb87c3152523fe3e181a091eb23fc13a8413008223d24d9c9a913652766149865b161e099247fc40f062609d430c88b1015623fc3e94995822e0d720ffc0bf011609ec4ca845108ae1f6c30c80a7081e0c4c1f985f303fe1db24cac27b132a025c0538a8f0fb5265613d89950ed925461ee85d10ba619844a884d0932b09ec05f8275132a1f6c209804114720a4c132817b0e6227624cac0bf04ea1864458891305262654132826902f609343c5876d13cb00d44ecc9a9018626ce0908070935300ec09580c29333048460740ab849a02aa13dc27b071202b24b6c1f50341259e4ca8b8504c9244e314866091ff00d447ac29b117323fc0614323800600d4061811702560484038817b12c2099213dc629149d07fe053861904ea2dec134826b04f602ac0bb81ff018600d401d82e7170601c205fc0bf06461f9c3ee889f847a1f92417c71d090e121452d86ff80fa2712191c3231365194e16582cd043a270a191c0bf06461e7c11e879c8ad31ad404d4323817e0c8c329882710a620d443c843b0c3e18844d685690c89194e11e88b88647103c05f83f50646209c429880d10f210ec30f8621183a2632191c6cd017f02fc3b680bf07ea022c19187db0b871f743f387e1077624dc3148ad509921752191c7890c32029c207831302ae1f7c4cc87a3051a170c2f685eb0c6218cc19183f3143e1a642268b928b870a342078313014e186452e8445089a287c2e185f3049a092c1f9878b0d3211e4028812101bd170e252828d14ba10c42bf85f70c320fd42fa83b907a60bac26145778bee19542b88684817f26cc05f85c30f0502fe05f80b50146027c01085c30f3e05543dc828d0aee194c0288c348ca715dc028804d02ae1c840388847030206dc4f945c3817e029c44e80bf014e170a05fc0bf1365176e03a89c28b9b18a41ae8a6701da270c14d807b059502fe05f89668b9311345ce459782aa1e7a2bcc3070ee10dae1c3845711ea233433186250c4e165c2bc8387059e0d941b5820d060e1bd205fc0bf113a170e0458a3b0add15e608c811b0a8515be407882f0c52295c1ae8b6f145d150e35586b701350dae16783650912087437f41fb803e2fda0e1caa5054a115c54784870136046c35a8a3c829315c428c84bc817f022c30c840f062602fc0a485df0bda17cc12583f30386233c14681fb04ca06240358479088a15e20fdc28d0526044c23c844514ba227a0a4c8cf0c3202fc135808b04d207fc0c4814b174e103c18981c30586172408983f30bba17ac00b40bf87ea022c20783130c3202fc0a485f10bbe17cc126824b07e6070c46784510d320a3407180df0862111402884850e361c341ce86850b9a29dc54e414989c6233c48980bf0116103c18986190b92070c2b781490bb617741f984510d32038c1b586530376150c2c4829b0cc5052630c856f03f609bc0a4814b002d15be2f5863112d9005e2fa83c10ade19540e880170d0a170c2a141fb8c3209740fd82c30226042c1f9836b0bde27920fdc1fb03ea24fc0e885ef0a7625b61f9869906d5244e467808b081e0c4c05580bf0c32172448981c300a2) (ReplayFast.packedGroup 6 0x976288825c84c7098c3bb425b8f9a1f1448387be83871b3444f416982d2096c15581c283eb13ac4a641c3880a1f5c151818d04aa095c0e18457126e233404c8663099618940f6833514661b5409f81708387095c12a813f080a1f5c27d416984b605a421c82a1059a046408d848111fa2cac274866303da2be20b4c16905420954150840509d2115c23981f510ba24dc331811b060e07b421181c282d30a8420284e916562b7c560809d09f61adc0b486ab059f046c167807f091507d6150845703ea24dc33184cb04a913ee43686930d1a1adc04e805d00ae2b045418625146513a61c583890cc5096e00b825b0f750e463468b210d4d0a8e151839089c70ff427d8307166912c622b83fd169911fe5078a410f6111ce1ff8457054223f42e886250c4e095442e83dd0cc612240f684cb073728642cc86f50e3e0e6c34d442d85f61312058c58f016110a658a8af90cbd108e33186610b262d8457c4403877602721d8c0a507d50dae0b389fe85470dac00b87bb0f120aac44f801705461eea1b5c36b09c50e7e2fb83b086d70dac1cf40c9806e03221d8c4a3029228d21cfc01704b50e463ee80170f8e1e541b5c2a1164d0cd624386ff09090a8e0ab87df0bee21842d087e084b71f0405641ff80fa270a0e6c07b039907d649b88cd070e0c2c312862712061bac21c86e4838723f4331862507162872045c5d50cb2133a01cc4cb0b79005e01c8275002e20fc202808b03ea185c0bf81c303fe009c020880d06222bb4423850105e20ca41ce88510a2a2e2a0ffc017007207d43c1808b002e1f9c13a87450ffe03340828851022e04ac03880bf129e1ee20fac017107e10143c1803904ea1d14413808b04a221340ff8835077607d40138041101a13dc18383dd13160c9c22c8097073e026c06386b71366076c35541f5802e022c01c87e7107e1e0c0ff88350776213420282750e8a23d40668105012e045c09583e100e20c1c0bd880d017e1ee449281a9040e0b4205fc17b0452068201cc017107e1e7c0458783017e00e441a81f502aa005c1c8878283eb20d44068155104e1f9c20281570f060a8c5c3825b08b2305a01cc617107e029c01c81f5137a0c3c47b86d1085204845828721006e03120fac0a70f3e055c42384a302aa1ee415181f5066a1c84022893516090cd600c8c23076107d642384a3014e185c20287b9054607d40a58721160a24fc1618121018907d654d80c505d6045c19a83d2817f005c3f3883f0f0610143cf882704a221340aa80bf0c3220d41dd81f51646299c0a7815705461a341e9836b08b21a9a1c8cc2707760e4205fc251002e1f9c3cf883f109a05543c1808b017e20d41dd81f5101a309c1c8c7b9107e101425682a307a60bac1c843b1916a214a1c8c6850a3226fa1b5c3bb11ce12141b486b085471ee4218843b10a619241468a5e83eb0eec413840509f20c1c1df83dd1316116415182ed12b2026c0fa84d0854710144d6847f063d02fe3cf883f104e1e0c05f8039054600dc390813d1646299c34686a7065b046453442a38f3e20fc3c181550f7202fc05382a30e42032461342a3904e04f45918a67018a1a3408b8a690d4d032617d8a9a8163133c2e78a46802f005c04582a30162070c19680c90fb90cb60bf86170e7609d401a803b06d6027c05187d300e20cb437c436b8c2e1c04135824d0fa50cee41083de8163005c04581ff1362022c00b81ff054620ac41c80b10fba0104064c275132a0332058c08b002e0a8c3ee80b108be0eec13a8251100613dc18383e1012e27640648027064e0b3404d807d0d6a2f42064c275019102c613a827b11ce200c04b80b0866b237c24342a3802e09d404582a3066a070c2584335802e022c3f083350fb61db422b83ff134e09d422b83ff04f61f5402080cb025604844b3829314710cd604581fe8667144445e432d8956100a151c08b002e0cb415181c382fe185c13a80a7038624e44588a0705c90cbe00f80c8865b005c04581ff0545023602082750a3a2fe41a1834105f622bc56c809f0196023408341ff84ea07fa152c09f019109ee27b830704f50a8e51d880f015909ee19d895084c71df43bf89070ee1070e0538810802f005c0e140db81f60f7a00bc27b0f12005c3b6840502aa1e8c52b8629113e1f8430b87d701b61f6c22b83bb07ba2b54417871d0baa0c142c484390866125429784e509b60ec4445815d09ce088459b819481b70a3420286170116029c131845101b5098e1f685dd0b422e2206dc617011600e405386290fae20bc330843105262c143c5805101d2039c090869901b610b41f6425b877626244d64017802e070e40987950b9a1f7200bc1c30fae005c263808b04a207fc3ed84570c52101452b8a8f15aa025c2ca80c70136045c45d86b283ff18640538811010e03240ff83128387005c263808b04a21014467825b113a070c2b7425b8c32029c05f8811010e03240ffc037168d021e30c80a70192031c0438106839b01fc2444017802e073404b80a706561f6a0e6c0170f1218a40aa889f0eda10143c484c70116170c3ed80bf0c3213e40e6845107da0fac2f785dd07720c142ea8263092e1f8c0a487de839b1e8c14684050fae291c41787e30862055c3ef85f7177a15dc52085e90ae6287a00bc4051476005a0e1c937070e115c547836b054a))) (q (q (ReplayFast.packedGroup 6 0x2154036811702320d9c50b8417088a0f1406b8047085e114414b8a6f11150d1602082fb0d7610b41bb8b97068a103c18a45b585ee15f42624047888a035c02380e08b6717dc333436780da16b442c85f71226213431784050a0a2694273875f0a8a16d42d982cb05a203c41b38a7b0a4a152c3d98667918e15dc0648af286cf0d9c2ad87b3118e199c06484a515e529ee165881b14f6121454083bd07a60bac2624a81964a25a437b86950d721bb4385809b0616262c2324a7b903610cc14b888a90eb141427e881b10962c5c43c896f10e9129e2d68859094e04f427387e11036199c3d98b69129e04644398ba890eb10ec20286210d16263437182f489c7142c2ff8167060e138c2cd84d308b2127c2e581ef10e929de53b8a4f0fb929de3f281570fae05540a7862314ee18fc2ab8549133929e61e585d494ef1f8c31187d70ce61f9c4c08437087e18fc2b183cb0a5228f2534c3fb1311297e0208517034d106e20d85d4949f27843f249238946248a2b0cb731666158456686f688cf00cc1e083e908ce11c400b442d8a3a10b251ec0330c52175251dc515178102861e180a107dd21d64b28874813b096412a80fb01390ab615688e50cbe14cc0a08a108c0b0ab415589cb11ca197c09f8a128677181419d4a358b2205942694a31805208840ca4a2f8c522ab2516c6230ba928a62a28bb292a7254c3f3456f8ade1d6a157c0f10bb503e6157828101f219824bec5b90b7e16440ff41c9839216f24aec58b12b924ae309826712fa1d5a156c2ad04fe07a432f43df87be0f7404c892a944b05dc47f46f38c261454379432f80420cba433c17d180d077614a8860838b188c31f827f01da0b2c0ee81c510cd287615480fd113d286e09c88c3002d166e2ff830709ee1342031c38b00c6166a506c56d0b0527c612689f093ff019c11a853c93cb025c44f4031827e1a2200ec0310039277e0ef82ca93b31f3c2fb87c8937b00fc19f4961959a173c24b849d0c82258431f49b781fa118a434c4f1099d216e14a87c690af139c42d886910ad169e14a87ce8a7f14fc0fe85a693670c1c40544498f02112441e49a78096074a2a9c3890aa526765668870932b203c4454553870e154c40749898bfe154a2b0c43f0ac219124b7c43f173125ae52c861d104506c60d888e489d314a42ea445f94da20821d3c4e90eaa0e9c23e87630536117a329c4b506e60f4a274c913074e19e43b044738bf60a6c1d3847d09d20b2c31484730cbd117e30e85fb1226194c22f49638016000c3a843a78bf61aaa1b2c48906ca0e9a4b0c43f0ac5153e2b0854f12d1257624e84cc8af7181c2bd4953806615ca2b3c4a50acd254600c80cc929b20cc053876288c317ec23049138bf6244a4a4c0ef04ad250607a8256926f1444434491385361aac23e82cb042213a4489882f859a0b2c03d882e8cd3185c33449358c2e24d2305c623176d14de2a5853686d7182c1b5490387ee240a47ec61311f923d628b88f4918f17dc463442989d210a21cdc38b07351a8e5bd86a289c7182427146698a2219a2459c613116524d61388c1a92630ac450d41ff870a07fa058c60301610a8e30182a2924b18245cd45378c5614da488c18d13bd13be00189e486d713bc1b549038c0a24da47fc00d12dd23f613a8bfa91ef185c61046bb80621aea47ac40f12b9237e2518b6c919f00cc12c40a9849a02a22bbc28d0aed0976251825c8d9b182436641498bee0522464c60912a520a62f38828918f11145de48bb826e2e3a44fc03304ad0e0e23e89b6866b17dc19a41f9895a0e0a0c3c1f9030d21a625186668fff141c3a446998076068223fc47f0f6218f62fb86988b871dec52e87688a27141c0ca43a58b7216f41b683a488c3118442785130c7916c6175889e8a270a6c41185130f9e2b7c3ff82cc8a27208c14d85b110961d8c355847d04ea0b2c16685130446084408b880b080e170c41989c301e603bc47345c3881a029c06345b18d5611f42c7866305960b3407982230422270a230c5b1103e18f40c6829b08bf187432f86ab08fa117c16581e308c1117e4c08437087e18744bc865f05960b3422f81e30b8621a22d8c29b0c3a197c2d8863e8c7b18f44278a870f3918f614d863d103e1e6c30e86ab08fa194a31ec29b150a1e3c30e89810c7a10dc16582cd14b62c6244fc4311359194e3298660913b1864488482f81e6270a410ca99152d16c62d882ca902305140b847ff81de13ea329cab7059a03cc32947758ab21e9a054c0a901a6025238fc51f0f862d7403847058076033237fc07d023d1bd618989d710011b4620689d68d9b0eec1fcc3f917e11ac630b89408af7272c2bd865e8d57195c16385728d33113434c46a3821e23fa190c321065213dc1864573802e15cc3a74669894620a433446998afa19522e6c6a30e09170e5998be08b43055c0aa85628b2b10e41cc848a82e7113422281728b07129425e4577889a160c32a4573802e1d6c00b856f8eaa02b22b4c62708aa19820b4cae917be2c9200bc1690fce005c3e8883f104e150e574829509f51466294863e89ff00a4597439182a20e4227dc2cb059a095403d81df17b111ce166807b03c6296c4e142a38b1e2c020b4c01702d21f1c3ee82a11026095c1518b2a884708645184335894a2f6a151c2cb059a077c03d80ef1385) (ReplayFast.packedGroup 6 0x2c3e98735078a1e2a0b4c4570b0500960068963003e00840628183015a003400580030fa618041288025003e1cd40108117065e09ac243848b08a20e5439283eb025a1ce43c5801704f20eec4d6845305d60da419e873305e21fa418e83190e7a1d0428d897f137e011c3968959099a2c1c0b4426b822e02b4006800b00061f4c300843108761c943a1812d0f16005c317826b0cda27bc3a0894f0e5909ae39e80ad001a000c0058153059a2ba414e88e90cda01b43a0418387ea02b4300802500420fec20287390e760fac228846b0b061d12056c72f015a184c3a2800d0016000c0c184730f15060e39780ad0c261d1431486190e72185c02385f900461cd401086050e8609ac3d98265052625e432f845d0c7e26041b983bb03061754264898a84d71cbc006800300161d44139826a8c0b1cbc05686130e8a18a430c87390bf20034001800b0cfa19ec3e9874108ae1812135c72f015a186439c800d0006002c3e58750815b1cbc01080ad001a002c0018799003e1c9c061812d0e4902b6006800300161e2c239800d0016000c3c580ad0e5e0084011826505261b4439340ad815a0034001800b0e4209ac337873a84d702b4006800300161c843c5866d0e821cbc39a872704ea29d439540ad8e8609ac39880ad0e5e008c01087b304ca0a4c15c87450e72007c010877d01860034001800b02761cfa3e5c01f00420fd41ff80cb02761cea3d9c72f0f330034139896284d709ac3bec00d12c51b4600f8021117109ae3a180230e5e0084311801f001a000c005826b0fa61b44395827503422f2c13246d181da1cd40e5426b8e861cbc00f8735001a000c010800b0e4a04bc3af80c304ea1caa056c7430c461cbc012800d0006002c056878b0e4e11cc39088790e7611ac36840ad80661cbc012802300421c9c139826b04ca17cc14982b9015a0fca39fcbc30fa5181601280230042291c330865d0e7e0a4c2c4861709ca17c413740ad93da1d12023c047107202b43f0867d0c091d7e311863f029e035a056c0ad0c0b212c3118033103618fc32083cb1556035a2a0c6230c7e054c06b44238526215214dc5bf053e07fa056c0ad008e20e43378679109a108c42440ad815a2134023866f107102b614d80858c5200cc156406f8082029c42c88ab1185011e02387990ebe01bc21880ad109211f401980850fc2005c10f88b5033e212c2a087ca810b01bc2188085116a212a042c033008e1e6404287cb02aa19c442685b38c521812042c0ad1092011c3cc85070ebe16cc019873f038219c4144884d0c520ab414980850a7b09cc17082070f56028c061895504c90216096877c808f1d7c23e803313c2212c02388410efa05643d980850a7a005a042c7b3051a00cc1c682930ce2213431482ac808f278442585f700de1df4222844d142e15ac2528047124e201a023c06f13c2212c21880ad109210143be8445089a285c3af8047031a0e743f4808505d60cd2042c329135a01d4042472980ea0c9a023c0ad1092011c4d24573874608842df4345825a09dc020840f019901be0568849068a210445d884b0efa1ca4019847d0cae15cc145875f025a038c067884102b22f4c3d98799071a0a4c03748bb887626aa394c84d0ce20d1445d875f109a21040ac872891772f4c3cc47298a7a1eca2dacb410d2d02d646180b51155150e1448a5c868b11f4019877d068a1e642a187e10d562784425864913de16ca2a1c3450f321df40aa87b30b6a0a1c52088c7142e014c074812d0ebd0d163af803308fa150c00b87e10efa1cfc45d87cb04ea184c2178345006a00ec39487570df10d1613a803308fa005c3f0873f068a045c4cc82d102f6081c0d048bb90360f121a2c0ad109211f440d80c3019a025c45d87cb085e029c209851d068a2fe439448bb80da00cc5748c1117b209622a1c77d08fa1cfc09682770a86030c45d80970f96227c149899301c60b8408488248a871df409680ad109210140138041006a00ec40389a5073a0ca4175899301d2232c42588d90a8627bc02a48d98afa2362465c2c710361cfc3c888ca9327206c14582871096232e2b087b2917722ec096873f018603340518413104a14740d548bb8e7e186405388bb116222ac4618819018600d4394488d808209dc0d5487583de16f242cc40f13251aee01a81aa8ccf05dc0d140ad815a1f8433d85b593c2212a2d9c1550f65072e5918c16815b206c056884d13c2072a2c1c6291119150e3198631142d1506309862f10721df43cc873f17a605542fb87b30aee150446389ef142e10c419a84a505d62b642fa8405165915063cc828d00a22f4c2fb88c70afe032431e81d70a4612f42a08a168a7b1f8440d873f0efa0f1414687cb0c2609d4217853d046a08a43ab80710df2028c27787288a7b09d4253872906bb14f401a835c894f09d412581770d3223f2217c275013e09344d488fc878b00cc2a1437781da13ea1b3c2ab0501035e3208373006626741e584e8808f16b427385070f3211f41a285f701ae011c1b385e90c66232c50b43678b66010439f8277051604b431e8a17088a06ac5b18bb51049035e2fb84e701ad011e2d6885909ce21d42fb804701af15ac2c140478fc21d7c3be8875094e16b42738859134a141c3cc847d068a1ca4489884d0c5e00cc2da8405103616cc3d98b69129e)) (q (ReplayFast.packedGroup 6 0x28f229fc27705aa1fec22fc0a304c90c96019827700de20ac17f88030082163c278883d02ba05ec26788070b9e27dc149827701861de4051828b0ff6228217fc58f09e20c1c587853e80df09dc03780a7004618a451b8a4705261144496893304c90a660198a2e81271f7401980930bce0a643e3832505fe1ccc2c48a2e85ff057417f4325864a0e860ae89ca864b20dc27e85e70be21f7413b832500820f141d081a906321ebc103858915dd0c9641b84fd0fba09dc19243a191261f7214cc277049609340bf873517d21f4a049c45f0532024c41b87dd04ee19343e38743064b200c4e382f1006629540ac858311c21ebc50e82330342009c192832907b60e84501464d84ee145439a869881271f7413b85f704d61174049845f0c2e27f222fc15d02fe0bfe4e587c681271174049429989ce141427e8803106e024e3ee80410da21ce413b877911c60a2c1a280c304ba2d8c04982fb06fd0326019883d0d561d6c41f8a7d0cda03243268299106e0bfc3d7845f09ce141c282879510062154020852110b5117e10c885505a203c40aa879502a21d144ba85450d861bfc2df435384ea1ac217fc8130e721e545e28507033e2a1453382d1029e0abc22f42998192193441e80330d56192441f875b095a05643bc87af0aee21240ab8795053210bc0bf82750e86092c3e982ff00a20d4a424c83d02b21ebc3bc828d10911936326883c909709d40bf8742819320f4064864d8bbe17dc326883702b21ebc424c0330d5620fc3ad81570f2a0a641908778819320f401986ab14fa13c441f875b019220dc24b81590f5e055c3ca8779051a0a6421783211092092c2a287d3096a014401a8a52909310bc13a832104961f4c4ff8bb30452210627785db814601c2190c275085e290c47e881b00ca307a064c0330d5629f441f866d0192184c14c40c9806613c4355883f0eb6204c06487af04322154168829301e21de44be85450a96156c42d8155052a0a5c0a881c70f2a24ec0ff85db085e21c4346827500e618b437586b30df223f4141809b0fa617c4210842d09862a3c40189c705d60c82064c0330d56192441f875b01921e5414c877904ea15fc146857713de231c2188afd066a2834175851d135a0c044158bb313fe066605381990eae099214cc03310261f1c42d80208193210410f818d006613c435586490eb6204c14c80a7150a299c168877905260abc2bb88c7032a2bf40ae8335141a09bc3f080c900190a66128882b1362087c01984f1102628245428a67029e0a64157868d03fe065435985bd0136132c4c548418f8e216c43048399346099a414c23f131d000e0018ab880df000c037453d800614f205ac003016920960018a1a9037000c4cc4815800624aa3c8c0030f211c7e001871e811b000c046473580061cd21c7c003071d201e00188c28e57000c39546d180061b423fdc0031049040e001810284db000c13647f780061fea3f0c00315b1145600185148f87000c3e147d9800629ca3d5c0030f550b8e00182e285d3000c174435f80060d7a3e5c003115d0d86001836085cf000c173435580060d523d9c0030fed06e600181b8856b000c15a475780061d5a36ec0030db908b6001822c80e3000c038441f8c4618fc45a860b083e153a3ccc45b14b6121a3bec619125e029c20688648767147c1d989bc8a7f0c1c27b858f124a025c48082a2898f131c29f404790ce011a3a2c923008d1d0e52f80468e8328ec02346f38de6011a39fc9c1008d15ee2bd80468e7b2d2402346b18d62011a39dcb91008d1ce649b80468deb131c37a425d84ba011a131c4c704c519a6334804686670ccc023439f873e011a380c701008d1cd647b8046871f0e3c02342f985f2011a399c885008d1cc641480468e5f131c40a472d9852011a395c8a3008d1c9e45980468df723d402346d1926a011a30bc8df008d185637d804687270e4c023460f91ae011a302caed008d17e659c80468b5727ec02345a59676011a2cfc59f008d168e49e80468a4729fc0234521917a011a28bca3f008d14563ec80468a23261c023450f9542011a254c4a9008d14364e48046897f12fc02344fb9216011a272c90f008d06160c2804682fb05f402344d989b2011a26bc4d7008d05e60bc8046861f0c3c02344e18b4a011a26fc5a3008d12ae255804682ff05fc02344dd8c1e011a26dc615008d128e28a804688bb144402343c58a2e011a1b4c617008d0cf628780468317131c0c54189898e0622197c4e5008d0c7626f804686331374023431589c2011a189c4db008d09ae25180468307131c18a4169898e16aa056c4c70a41008e2638312803f1434023400d898e148a005c3a10b79000e00680030016008c398801f0e49008e05686010e6a0a54010c4fb113e03bc166401f804604d4006800b000602b4300801f0e6a008439380c304ee1cac0aa875f0b661d0c3388720804b0bb419040238306003400580030efa09ac3e980250e8610ec39a8879131a2b3432285610c3e0dc438986f700462ebc395402584d6000c005800d0e4a05a439c877d004a103c001831904ee1cac0ab873d051604b433d831d02aa1cb218ec5f7183215fc26284c30946148a18cc77d025a007c01080c282d302b43008003001600340b487d28047008c00f889282d302b433881690e8909ae056800d0006) (ReplayFast.packedGroup 6 0xbe41a385e91182192431986310c3617842fb8a1f0fc615f426189290e8a0bf43ea822f080e27dc14982ff0df21f6c4f88354868f17a446086490c6618c430d85f705f2287c2be8745045e09d43a742f988e61922117c7e30f760aac4fb420b8b22082c2de419188ca016c38487070dda1b94184895c80c310344eb405f88160fa202dc34d06960d1c030805f00b606441fa83fb080a101c4ca87550ffa08bc2358611070a2a7c26a830f05f20e1a1c2c191080a08bc3ca8385103d08be11785530fad08be0c88405080e1ff425d8521045d064629080330a460644117c6730b7506461a6805b00c20d1c1a5805f0066148c1c5881f070a2a7c0c887fd0a421a0c3aa8411045e1ecc4ca846b0c221354187838795c61844187838f067a09ac25483e90b4a12f426083c106f6004a117c75507120e1c117834d00b601841a3834b00be0e1454f84d505f1148e2908823087615ea25dc5fd069a016c030805f068e0d2c2ff8995061e18043e0840b0a46275c3aa438b8a421e542dd43858a42208c1c583850aa212ea291c34d06960d1c030805f00b617ec2ff8523104d16ee4b588268a43135429081910ff9148e23589948a431ea43eb84730f521d541a6805b00c2017c1a3834b0f66265420784db061e119c4138521153e0cf42dd84a90a45148629081570f1d1f4e1a1834106ea00223d9c389070e29a23d4c2c707120e2c0198a710c5219723c8c6070b6509ee301827a85ff180c17f43df8c1a0f7a001c2c7000503e631480f88ef30b1c3c8477381e225221fcc60907f11d6e3038940816709dc059474184ee1d02370c4f514691aae2848a308d0f09dc35540a1881e0282342c1371051160e30385828d03019c412467f8a3626fa00bc67b002d11f623e8680882711f4209441588fa1052227c47d089d19f623e8684892711f434343b788fa0eda23cc47d08f111de23e847680df124c0374139827201ba092c12500dd04a6094806e8887110c0374441888201ba09dc13b00dd1036206806e8817102c0374411882201ba248c49100dd0ebe1d7806e88db11b4037446f88de01ba235c46b00dd0eb61d6806e888f111c037412f825e01ba099c13300dd112e225806e891b123403746798cfe01ba247c48f00dd19de33c806e8cdf19bc03746738cee01ba09ac13500dd005e3368679002d193633e806e8b7717dc2be85108af71014552455388e6209a291c01300220024370452189aa06443fe83c50a421f0429187d70eaa010414a819f040e26d445645238a421f0401982c7071628bc538452189aa06443fe83c50eaa010429044bb89fa16da193c4db061e0c52117c989101d0646117850503221e3c26a8aa30a8a0e1c1c28407063e0bac17884bf102d08be117875b00dd08be01985bb08120e1c1c2822f05d60c9c5f1881e864f209c3368779104508be2048387070a08bc40b8501114908be0c8878f09aa11743bc882304d60e2c1c285230976207c2a285050b6d064618b850b00660e141c38755080e0c9c18f82eb0aa60bc440b819100de0e241174191806606442bd85bb8c5229622bdc66f104d0646019896b104e11ac20684d50066064c0c8857b0f66025c05382590f8115ee135838b070a177426186730a8a16ec40f44d58af6209c326806f09aa1ff43bc88230cda1dcc40f477988120e241c2877889ab19340378389070a101426a88230ef310ec24244d589aa125c40b8773103e12540a447738c9a01bc202857b104e135424b881707160e142788aa50b7a10c421d8773104618bc4f787a9043229c2326c64d0eb71f4c40f464d89aa125c24f838b070a13c432687d70eb616f410c86888c9b15ec33b88268af700cc26a85cf14b1135601984d5102e13ac2bd44d58066135440f84f10af513563bc878f07160e1c019857b09aa13dc0ae87fd0eaa146c020864d0fae1f740d3820704ea067c3e047dd80820692326c2410c991f4e339882708e619fc3eb4779806613e42bd475b89f200cc2bd875b103e00cc1c585cf0712197441387790f2b19cc0374779880a2a9421d866d10451d6e27c838b070a087c2de457b870e0e2c266456f97e621aa00bc9530066005c2b7876486ef0aac2bd406f80de0ddc3ca88130ebd194611a822900e102ce403817b016622aa1bbc3770ef1081612a827f02ba06b410243778eb619441bb87dd050e238c1c6806f0c460a4c3288287116a10c444347c7800a014441d4021806600821bbc06f0c461d6c40980330fa609d43e3885b06ed1f4e0378639058e1a1c03786230eb618fc2a28651102608dc3bc87af0a8220dc462851b006a26fc0d1830106b2014c38247af8a3e2d7a382c91b03a51bfe1268bf48da3162419746c38a3a245a355c1370e09071e0e382828d330f1402086d08ca31ebc03788130ac1190e1e586428c9b09dc4b845a38146031a050c30f014115c62b885a2864b194417042ad856a1b72081c4ab06d2092c2fa40c983e2040a037c83d01921f744488a6b00de0c943e387dd107a05543d782890c52141c019875b055a1de447182930a790c960aa803314aa18a44e58a2f0556160c0af858d143a024e5088a05050901be3ca875b107a03243ee8a6b112200cc049858f00de28bc3e3406f81921f7441e889114d6024c13b803300de20ac4d883bb05fe200c02083250a7e06a428e8837092e))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc2f3827501721dbc053826507e6057422880b0817313cc019830708021a5202dc2750d320da40bf87350e82068427d80b3006a00ec28a82b50be20934125872d0e460d84386835f06aa025c05180a701722bfc1da80710802011c156847b05e20eec1e9832b00b50a3e42287b10abe21aa094c139025201c20ccc183066500be0cc884f0ac200ba02dc43100dd00be0cc846110a21a443e68613109e1d844f0805b1062103423580a707da17ac3b086910f9a016c41880a7033211844288613109e2784206846b07da17cc4eb83df0efe04bc1ae8015018a00bc01b875700461c9a02dc199109e188c01983fb07761a94147843f086e1754250805a87bf0664427877f08c221443b0842f0b761e6a1aec199109e04f4147c62301ae21aa0ccc76108e6214453e877f0332210c1ef87b50d220a343e6832d051e2d044e8840b049a092c13a820706ba00521efc3df033311cc53e82090bee0be42398a7d0efe214431c87610f6a1a440fc88c7051a27bc2bb87cd0862288419684a5039612f4261879b0a3a0bac1808275135a27fc5d9819910610826196815110e6082420543df82b2210a147c32113a1085e0e0828e8413085c104821282f312ac0bc832687b3057404b88ce8737066c0d2414788222752045c08b13c61e02045c3d9011618041dd8b65139628f452a814714da05c2045c2990c020e6c27c816710c2196c04585d309920fec1ee439b8736055c3bd439b80ae0e6c2dd8780873709ac1cd83d9802e1dfa1cdc5f712261db41cd8431088e11044d688a905d62f6a1cdc0430a8605543b44373839a12ec243436f86de0c2c56a86eb0c4a0bf21b7c6590baa096c297830b063b1bb412340578556015a0e6c1cd090d022e045825884b7115c2e9825b07b9022e1ec808a84b7173c2648ad480af115c1ff860116ea233433180990ba2189c312858904aa0f740ae81ed060a132c18e839b09ce121402b825b07be135c34e836f065213fc015405788ae18041ff88cd0c4e198c3128b75013209540f685d107ba132c1cd848502ba1624182831d09ce015c59b83d10651073603e848480af015c22b83ff119a198c0e685d10c4e18941ee839b0616121437586ed05fa1c641b985bf0b31073622b81cc843b087456b466586961a721d6c3ad0601172617985528b5f11142e4431f802e19f2031c307092e0bc4366898b119213342768665063e03f40f688eb0b5e018a357c43b080a1a92054c09f135202a403842ad8d2e0ab2353c5ad002e214c56686a5087e0f2c2b085ad006613a6311886b09d2016a352cacd0c822634322861f06e21584319469b95d22c8c109820d053a0b2a34bc24b049a1c8234ac58f15ee0a8c4ad84d28d230a54010464790aa054414b8646826704cc038427b8802115c13d4343875e0d0a0e2c19f059a01ec0e24521829e148429680f7850609fc07b8690807f00fc0d240c186d203021bac3730a4e0dd2345c269125a025c41a872f13211a16377870a8c971b9c123464790e6084a2b7c5890625016e02d856e8c67016c5f945bb80b61d7a010c05b0041150602d85408ac3016c2b045b580b629d206bc05b01ad107e02d841e8b43016c2da41cb80b6072a271c05b09c515ee02d899c8a8f016c2a342af80b60aba0e2c05b0389158e02d89608a9f016c2a7455380b621c227fc05b09fd148e02d882e8723016c1c8452180b6168226bc05b15f1135602d8aba8977016c4e244a980b6270a112c05b0449102e02d8ba887d7016c5a743e580b628ca1d0c05b16310e3e02d8afa8717016c594438980b62cba1c3c05b0d5d0e1602d8a2a8703016c562437580b6158a1a8c05b11150d3602d83508697016c345434780b61a5217ec05b0dc90b7602d896885af016c34d42d580b61a9a12dc05b0d49091e02d86f68427016c34b420580b61c3a0ebc05b12b1039e02d87ea819311741bb40c182fe1cca05bc5050f19022652a8a57008b0e7418f83290052280a021c6330c6217a42fb80430022004c00482e30c8e130a021c5e90bee15f426182fd06f20dd417b8381019219243178633008a23043a2802301120a2c07380e90fee048c326891905ba04c416f812d08f2105445583eb0086096c1d081a08113186c2f585ed0bd21d1c34280890bc217b415640458c960112044c76b11c20aac4e58097050209fc0ae80cf035a053404a8354808b075c2f485f70afa12f426182fd06f20dd417b8381019219242fd862f0c6618c430d85e10bd617b431c867b0c9a00340228089016e084c28a8b5101f21e4447082ab036228e447940b78bf60b7416b80b7100e14545a882ab0532162410240b7882a1d1c0738123123211e413483ed16a20c444e5815d065e162414c408980ce16a404486810fee1d1a044c06508f2084c048808904e6030405b8b5107da0c441d0832e81130194170829307e22334044879302aa1eb2044c89d09ae1df2022c2df05b60b545e78213008a022406680c30826025c1f2892d0a1a279c5a84045808a091c06680c303e6104c1f2832e83af17a42fb857d097a130c17e837905ee0e04064862f0c62178431c867b051207640eb82330f5608e416f82db179e246c006804504260cbc188822f814a030a064c6330c6217a42fb822f05f2287c3c4857d0702130c1bc81550f461db4146891f128e039c06480e8845f) (q (ReplayFast.packedGroup 6 0x97e04787ac84530934125876f04ea023c3d686bb04520b4c3bb408f801e05644164049801e20b41488041009220c404788fd0bbe17b4425818306820cfc20888bb076e05643bb88330aee1eb2047c041001e20b413a808f035305fc0d482350751023e0208183067e023c0d54049852209d402488fd102a0ecc0c1817e8093010414882750be2093412586f30ede060c1d987770356069c0f982d2801f0a4413a800f008214741998bf903060124418825f076623f42f885df049a1b0c3b7425f852209d417d87e111fa290c032871e80930a4413a80410666060c28e84f10356081c0de82fb0fc2012447e82350f5906f619f84c5072a282a024c2910c26010400a87db04ea14745fc82fb0fc21dbc04f842304d1003e148861304ea0124007824b02ee09ec521810f13e623fc35181bd0f5a20c41ac8007121a0c0419a883280930c4439d82910cae00543ed804903ef02d43b7404980920a4447e85ed0eae00d430980150fb609d43bb825f0a3600bc169806b02f602fc0d087ad03ee0824335848d04c50b4e13a884084bf177c2f882750d7624540f9825f09dd012601a827500ce1ddc40d80cd0eee0124033881b002a1f6c20982d309221fca169c073048608d401787ad0c8e253c0788854855b2a4c0478b3e852300543ed8473106909ee01a803b05a61dba131c01504ea033408b813905a201c405f8b6a833b09d43c1819d106a029c30c88b106461c820cec5fd04a20c1c200819d02a21a3435986cd131603f404d419d831a10042fe8290816b012c0ce85fd031a093413188fd016a1e0c13d883508020a46136813f00c61a2213dc24d04ea22741e1817b015109b62cd88c9093e1a2205ac24d04c623f404f8005009609d40ac88470412101c3538783005e04bc42a80c305261a2c05a826484c7027c13a803b046217f434080c28463027c12682750c2609a414988b88097012c00a87d508e620342178770809709d4118880904f6203419c804b0e1a092c0bb84a711fa069c11a80ad0f4e27cc4a183590602243419a880a809709ec4068339002a1f54118880904ea012c13187a6809709ec406833904ea02fc0254263901a08642b082d11016045c06180cd014e104c337404b84620054136827b101a0ce413a8263055a025c0518801151e01c4328845112ee2ddc025826105b2269c0e784b90afe2a6c14842d9898e0b62136c23104f6203419c8275015a20140d381ab02f609b432880a304c50ce601a803b0e1a0b4e12588fc84f700543ea823114962022118c0150faa08c4386827b051f092c253824311f908c600a87d50b5a0634118888f04f609d401a81590f4e08dc0d0817b0bfa067414782ad1002057424b84cf0b120b4a16cc6130cd618d448d42d382f6184c32b8263012e098447384510cd6186c3248bed0f29098e13a8262855b09d40538262851f0fd41fd88010dea1014235427b88e62032118c231100a09d413d86bb0cce1c3213dc23704db05643d3423184ea065c38686bb0f8608c4051826389de1dc20cec01504ea139c27884f709d620243ea8805032e0674131870d0d76081c3e180a31242030a131c4f709e22024275880504ea139c0ce80150faa093404f8473101a22fc0f8c7c30355067601d8035032e1c3412688fd101a005423987d4832f09d4125817713e6199c0f887c3046e043c2eb8567037902ce2fe80b282df19ec3bf414d856e117a093c62915a902ce278858f17ce27da02dc0410822032a00ac01500b605ec40382750d0e176c063405b824e016c13a82510a7e068c44e80b30342139c0138041006a00ec47e82b50dba09942f18097013e028c038819702de06743b7814d036e1eb445b882d0a362434418419d84a2016c0938275113a14fc0d184e70342010401a803b11fa0ad436e85e304ca025c04f80b305c2028c0388027032e05bc0c6819d0e1a05340db87a7116e2434447419d8c72016c13a840104f619e4136416f83b61cbc0c68835101a1c841838401027a05340db86230f722af432083e302de21ac20c86d50a9d065e1638197106a203442984010c9a2c4c5314197812e0b840cb894d051619ec131864c832f065c405867b0c9a20241ff84570675065e200819704f619e4156419784f6193205ac19d1745005605a8275002a0a3c05a82750ff614fc051819701850a3e17082b50076068413080c2802b016c05a812704ea0b64169892d06ba0104208888d06721ebc28e81a109ce05740bb83b511fa234c338898f013e0f7c1438049051e005445d87bc87bf1e043bf88bb0ef50ed623e828b0f060ed44188a0110590ed622b80b10efd0d76093827505a624b402d85fd07ea104c33986790c9a09b4404880d1016200427886950af223b4143877484db09d4496805b0bfa0ab413688ed06ba20c42ac8b7c86bb016c2fe8275060e0bfc4c5877f012e22ac13488a709de1794054801484db2b3441a88510d9a0c1c4b78b1705fa262c38389b6824f09d41368127034202cc12f80c2855b213c429880b05fe20ca093c26d04ea1fec09380a3018509b62f382ad032e09b2156c24d049600d415680170cf227843de42ad84ea00ec15a80b305c20934125803506aa0d7c1b087e10bbe17c400a82ad0e4219c43de86231212303439284c3050e161a156c24d0082092c01a870d00b613cc01d82b50046) (ReplayFast.packedGroup 6 0x3da114c62906ed05de0ac8082825713c42c786010546095c50a86628107020c3dc81770f4604ac33887b6825705dc3d1812b0ce507ee208813b01990436215810d08ed07de30e88ed0a9a15744c08b41095e106c12341f38aa213f458e412b880a04aa0f8c531159107ae42f816d053a172a0d5c02d0a2506a614a8ae9059a2d0403d8212833b10141678ac1042604fc439418f93ca030a041c0830f221e820bcc545097212dc2b785b682ef020c34887a08273192c17a412b81061e84300812b0f0a04e432086a5131a191456685cf0c3e25bc17585450aa2154c12387b1027e1b9c35a84c505ea02742cd845c827304e41e580830f4210dc21f860109d104e621b843f0796020c3d08601162e154c0a18a2c825704ac1e5843f086e04e45d781128273020c3d086010baa053c28c855282571a94320861f029e25bc2bd41138c3e18841234105879a175203fc5b900fe16da02dc51d0082016c4f481a681331acc110818f05aa027404c8258816b180427c88828107020c08282730e9502160fd8858807b104401e80cc8107041404182b90109020e04181050ed21d2c14580150f6e16ec3c240838ed2044c2f685e104ce0414134812b05c207cc05a80e901c6020c0848070825704143b4812d0e95044e3b4810502261edc05a874b020a19c43dc8033002a22843c28207002e19343da8a5714aa141c0ab87b108fe17dc20b86550a8a0e12089c1050c461d2c00a886b0f0a053c06b4085852602143dc409182fe0f14048410b86e20db4194407f80fe0892082c1050f6a042c3d180170f6e10ec23987950f71042e08287b50216005c3db410b8f4604143da84730d4a1ee42028794820b04143d18a8b0a0e042c542819503d6282407881071412046c23987b90cde16ec3db410b8f4604145048075150a03c45338107975e084a082c7850f4600cc239874b0f7209d400783d507f6041408387a70a022d0403187690d8e05fc023804f034201cc09589a9040e033404b82d108262a3c079811e820f1d2c00783fb077600cc020810702a6212c24b886d0baa18b431582dd05e6194a082c7850e96003c1ea87a308e61ee413a87b1020a010428e833317f2060c3b4842f034e1c4c0bd82ad05a504163d887850e96003c1ea87a70622041439d410789fa13ac3da804704861cf2082c03104d903661e28178816b1d2c00a8889086226143db8769088a1134507844b080a1d2c139812d0c6217dc25280b505d626b41e987ad0772186405385f5018600643f040b5930a1edc3b48445089a0cd450740ad8c1a0efc0eb84d081530eec1fb84570a2d0256144889a812309c415b82b50ff625ea00ec51f0039023e11b87ae810f0c145c0404f80760104019800f04ea1d5c02382650096025c2008990808f05fc1b4800f07aa09d447e87570be2099402385da80930bf4598401d808210441a1400f84ea003c0538619116201240278293010e103c00e802302fe24e44e682e4803b003c047804f049a09d449c817b0039023e027800f014e186404883f3022601ac13a88b1011e0d7c23c872513521d5a047c00f014e09d40474091801e17cc2ee83c30c3209d405388b10bd61f64047c035009e0a4c45c8048810f021c027811705260b340244087801e029c619406b809e003c30c80a704ea1034035814b113a05ec0bf8087020e01c402d81130046275a043c03b0272032a035c00f081a029c13a8a06809f003c30c80a704ea24b42f9804f081a0fb4063846d0272259a027c04f001e029c39684eb092e17f413a826502ba0124267892d0be61344182892f081e012c17888eb126611441fa84730c3227c40ce815308ea21b44b383e500762c7c243404f801e029c396806b00961024027406b801e029c13a826502f624b42ef85f100822164207881b02961b0c3bd404f8092003c053872d04ea09940bd892d0bbe17c430c89f11162012c011893308a2013c27782e306c20d7c1aa872313c22a441048bff0e25013e392877b13c200d43c088c1018600bc08b8b028093003c13a8619014e22c400a80490f16093449c89f1010e05ec0bf840f00460072024c0a704ea00d4024806700d605ec4b6896680930054053827509de1db200ec275014e0f0c0548095151a042c21580d8801f003c416801d02ee092c0d483a8803b003c4168159003a003c148861304ea1eb4024824d0dfe23f411a804f000a0c0a027c35906f6013c38240498f5a0074148827504f60b8c02481a112ee19443ab845e80931eb4148827b0092007413a80bf001e05fc3bb881b05a603345bb83370159012600e801b0eee08dc13a81ab017e206c16985c50121007602481051062128c28f808f0f5a0a4414782910cae00543ed8275016a09ec3b78777017e014400e82d2820b097c148861304ea04140bf86ff035217c412580470ede25dc3ab807101461cb20d4c29104ea184c37f827b11fa043c4bb8a250edd04160d4800f002a1f6c2d68049015a010413a8411020a098a0d4c5ad0092003c0568041105a0a4445d877710660a3421781a915361dba0d4c24b064101261488657002a1f6c13a8049045223f4032803b035207c45128b7703ed07c60d4829111fa1eb401d80651002003c416827505b207c441842d98aaa13b20d4c29111fa00ec007882d04ea06a2114c275049a092c3b7822916ee))) (q (ReplayFast.packedGroup 6 0x15fc04141ed846a020a0dac237010506ce11c8082828b0a1c04140258efe1d840128277054100be04b80a5113e1fec5244025805e1f8c19f884f0c9a0cfc427802f0fc619c442880150f9a0094084c2ab0365009601787e3002a1f34300810907ea0cfc427828b0ce2214402b8831068a20240968083071a0a4c0c7889f115a15a401386290532295c2c181ed11320a140a28533072e06d436c86db0dda00941a6433f805e1f8c096831a8093148c07f8048821300bc3f1812d0d0e031c08480cc86371584154c7790105042601787e3006a025c084828b050e213c041802f0fc600543e6889f11c20aa44288673086a107c30586c101a1042601787e3002a1f3404b812d113e0a4c16b82e106fe04243fd42d7850e0e32150c02f0fc507760f681ef1159073e0e780828357186403f41938f76003c3c44191877a115431383490bf619742c98799067e0a3c0c881cd04261aa43f78872832310245a641498b1e01e2083c34b0e22159205ec625155102b603c816709f218040ee891d10c20aa408380bd03260a84202867105ae10ec2198439015a19d442740ad82ce21841548259139624742c581ab02920d4424480ad0d56064216bc2a9032622d42458675109e0e8c5d783808543041c20280bd020e077453b862f09f2059c300891d10c20aa40c9829304b2272c03c8589054211443358a630c221f6c1eb859501590a8605e810703ba29dc27c81670c02247443082a9032601e41b98489086629940d5c58b143102f60b389cb0b76214c430860109f2041c1548259123a077403c8017032621442c584050b2a052405e80ad82ce21841548259123a02b42c584c907b61754244862d1431064e25d807500f60652083c5bb02ce21844e581dd020e064c3268852832707740b389cb0b76064a083c1070327224433987e482930ef420186b905b9041e14a88d0817b053c5724079829213e40b38079020e065203cc14900f2059c27c86010326134c05e85bd063606ac2e683a4851320cc32687da817b088405e4107841e218443e80fb0442041a0a4c289029105ce24f8ae4829301e40a4884f0cf21f9403c879510c20a84429414982922b1c428802f05ad052633b807982ce13e403c83ff0c0210242698309016b1bc435c809c80f301e405a849f10e61a6a04cc881091101e60b980b5093a127c2e7849502ce13e4430836b0c022ebc34686b3013a138c1c586010d66027402b815500f202640a482d7909e19c43f14149829219d43f241498cf605243ea409990a629843f340798c0201e40f0809882e70dac16b817310890b5e430836b05ae0a543ef42d78ce20b5a03ccaf1032a16e42de807906da06ac2b286ad0d3d0b5e1b58ac7108d0ab625d859482e705cc144c0b502aa158a0b9c0b5162e173c24f8641087e15ea014c39d05ae0e744b28221005216fa060c2ab158e0c3c4e5865f02ba1b4203fc1730e9e0f7413883af074e1d841c18033018213c41568a5514ae163c0938a3705221d6414989f10df21d441ef8083051201fc3a343df89e20dde1b78a1903920dda060c3af018219c43b240c187be18a406043df84e2141427e875301221d72060c17f04e200cc060875d02b2020c11981a303420f14013875305e2255a1eec3af074e1d841c181730e9e00cc3a487ff13a617dc0218155029e020c2bf86710a861d942188baf0d1a1bac1e6826b0a1e130c3a982eb09620e7459e43cd8b1e02c458d85bd090a122c11080f304250ede11084ba874f05cc33d874e85df150c04142d794060b5c17782dc82e70e9c3b283af02e617dc3ae8b41076a19b43b04173874e1d9431783af07061d1c104832d0106072c3a4866d0ec201b41da86a1168200ac3ae89ef0e7205cc2788a0d066a147417589570ea50ed6036832d0816084410943af8cde19343b28367874e1d3a048c09106cd071614a81c4875b23ec48843a98d1a046a1ccca5d01050e1e2ba808284fb0a9c45681e504f9078e2df81e30b6d04e656686410c8a263430f8371027107d62fe81f48567147444640b189ea163c1ce83a307320a4415980b10cc619740b285cf0ba2189426b84cd05fa036c57042b389ea163c1ce83a30732115c22d8387093a288c56e86e080530c3450186eb0052042c17e410188b60acc560875b0ee604021cac45b0812259416b438588860e12172c8c7010500463b885090efd0026009800900220b92174c4ab05d10e4e21d880a870b0e142238448870b2a4422588a886f715642dc4377943216da1b7c49d0a6d0d9e39886b0818303041b4817f0e6220e206dc45901b50d7e03e872886bb115c56a82910cc617441b783dc86870aac472433f8e3a073416a4161893e05845a5433b937e020a19cc17f072508ee11d8082866f0ffc191c3bb07a50c0e1448082859f1dec16787370f0105de1448176859f1dec16782d98ce21e0a167c64d056e1dac155808b0c5218040c68b6511c222b42c18a5714aa0a640ac84550b1a226414281450dae204215bc0150e8d01fe163818d010601fc1198a28855b19c400a876480c711cc031429188aa2bd208dc11902360b52147c43307a504ce021844b13dd0496092813284f70ebc1d6407780ee00aa134c62906cd098e00a878c84bf086c478424380ae1d62093c58f024d06ce3148033050206c43308a57140903de1a781b30c56) (q (ReplayFast.packedGroup 6 0xf540c1810f04ea03f44068411008214745fc834105f60a9439040fd8fa205dc3cf806b021e0fec1dd816100660c1c1fc898b01fa1a3c00881510265043e423816102ee1e7c3e8803302b21d9400a827500d61f9c1fd80111306005c11c812f01d20fdc0a3805109fa203434b806306d205fc1a986ff021e0b0c39082e9127d05863b287d102ee1e7c13a8161028e05e6097801082c305dc3cf88530fa21504423862300d60f54188873b02c21902046c06b07aa10440208199011905de0bb815502ae211c0088179058e067c0168852833f0c7c0994181830206dc4f9419d90a2101c353417990a2005c2dd885282ef00443e887e702ee214c3b281550fce309c00b88510a0e08d4096828b06920ad41ef417780221d940968561005a000c428406987fa01a20b7c01710a105960998010826b04d40084113962a0d72081c1dd0b72077c0f088ac81ff17ec0fb40db96820faa06bc2eb144e05e2064c1bb069903061ce8409065102862fd8a54812308cc1594089878a010406c80a10f95013e16d80c6805b2b344b78b17175e091a008c0110f0200b4566896f162e091c5d780110f0200b44b78acd0ac200cc31188b5083629e2016c0110f021dfc016804e808f128c0bf8877008d00b63bf802d0cea1e0a016c02d0ece00443c08747011204ec18d4089802223ba016c1550e8e1dfc0088781005a013e3b684730d5e1e543c1402d80221e04163823b0cea1e0c11e813b037100a65608388802300a4016804f0ef617dc044876d042e08d41c58767029e15c428780010efe004436985b51412087c542869114ce0abc410408980520c0c20f876b01120b62027c02902ee00b43b6821708e61d1c3c181570ece054c5a080010d7a1b4c02e876b02fe09d4027804680bb00cc14a825502e2017413e81e501a218b413f4029805a00a42ef85f70ef600cc048876d08e61d1c3c1815702b21d9c0a980010da603043b5829504aa277c0b840c182fe09d447e804f809e07b40d04091805217dc3bd81570ece0b3c0b7408b8c561fc2044c2ab005a272c1a181b102aa06bc53688108053035c3b6816f01ae1db43268671005a00a43b580890ece09c400a82cf01220ce2044c02d0ce200a43b584050f0617ec28381570ef6010c135841f05de08d421884c30a1e0bac3b889ad011100a620287830c5217ec01682ab01161ddc26d80c90a0e24c412a82570b0629142b48299017a057404b84510b12036c3bd80290ee2183c2f780c081b7141c3bb84050f0617ec016839f0a1a1dc4182839501120bb416e40c981161ddc26d86290ece0b3c13580c881af00b416382f90e8e11cc3c184dd0cda1dfc07f86550cde10c42da876701ae1dac081817f008e09d433484250dfe036c3bd40d7852a035a07fc2f908e61e0c336877f0cde193c2da876701fe044c081c02d08e61e0c26e8747058e1dac0bf804704ea003c33486ff07aa1dec1e380db82b2040c06d40ff88e61e0c337864f005a0be4336877f0e8e0b1c07f876b022709140cf8c110352170a07fc36306ae13740bf804704ea19a437f8065007607041d580db86d61c9206bc60104aa095c608819c805b035c3b6869101ae1db423987830ed6044c3c08747056e0ea418b802d0ece03fc34680db00da19b43bf40ff808204f40a8815304621dec39282350859036e06b876d0e8e1dac15b840507520c5c0168767001e0f540c183bb008209d42fe86b301b6045c08c811b0136076c5478481090626b417580c3014601c41d9877f09e2084458540db85a20b340f080db05a900b620284f91646053c43989750d1a1c0c34e802d02ca083408d82d5059a03fc1b2420d841a2f920b2c21f1412144c0b2811a8753035c3b682b70ed6044c3c08771002e1dfc036839d079a053c5048b1b07510f363b8839d09ee10143a385fd0ece003c2bc806916120efc4ae82ed0cca00aa15bc0d70eda11cc3c181130cde1e0201ec03d00e1044e43583cf0e8e17f415b86a50c8215442ab85490b9e188409c81130aa62ebc35a813f0ece166c04e800f0ed50ade31d8161886e10fc2fe81d714f1035e0b087810c461d1c43c813b056e188c43582a901ae053c3b342b78ac21e020b0c1610ece19c433d87830efe2d9415b876a82c3058402185fd09f2055433882ef0f06005c32684310efe10145d783cc883f1d1c0aa80150ecd05860b7877b09d617f4338864d0f0610142c78291059e1d9c058816110e6151c46d441b8286135434443eb87d610f4089440b801e1f121ffc0330baa14d414143f7804a1e6a113c03309d6125c16582cd168a01ec11342d795822a52041c2d7010502fe05f8082811f023c0414095812a020a099c13301050c86190808287db194404143e38f8e020a001c00301050f7e29e808287bb27bc04143db97fe020a1ebc5f901050eae5128082871b0e3404143a793fe020a1d2ca0d01050e8e33f8082872f215c041438b8e72020a1c0c57701050dfe1d5808286db27d4041436b92ee020a1a6c81d01050d2643d8082867f2354041428d8f56020a0dcc1b9010508b61168082809b013404141b7836e020a115c22b010506ee0dd8082850f15b404141c183821612028c051010508e61468082846708cc0414055838201520e9c1d3010507560ea808280a7014c04142378b02020a0e8c1d1010507660ec8082846b) (ReplayFast.packedGroup 6 0xc6618c876285cf17741e186c305cd0c66282880b09fa2114283879d09e2058441983fb00820ccc3e78601063210440fd87e51226096c0bc8217010f0314043860482c3058404441fb808209dc0fd43198a0a202c283879d09e20c643b1831f80561f9413b87428633141440585070f3a13c40ae817d02fe1f3c3b18041057b00ac3f28277100e233c04b80c2857700cc42284730fca1d8c00a81590b661f3a0f6c1ed0f11095e203875280f31e7403c87ce849f0af415d80708013096c2f48257048a00241894007800e093a17dc7e10a290be63148285140a1982177c7e30cee1f92167c4d5096907b616782ef0fca1abc16787e303da0672177c0170fc50b3e177802d0fca0ba416742ef8a0e101453b814f10da1bc40ab81550fbe08e4017823504d617dc287843109861f54175839d066e2cf2167c15702aa1f7c11c802e8223077c2de40df87de044416740cd85ca037a01bc037019900fe03883ed007d037e0dd8a1e8023037c00840e581ca0042070c0e10021038e0718010847308e400842e988960042090c1210021048e0918010809b0134008405180a20042098c131002104b6096801085170a2c008405380a60042172c44d0021037606e801081ab035400840d381a6004216ec6570cf90b6632b847c858b195c16242d38cae1a0a167c65708f105a632b8168859b195c2d440278cd6009a164c46f004d0b0e33980268583137c01342bd857a009a15dc2bb004d0afe15f802685730b0401342b788e2009a159c475004d0ac62708026854b0ae4013428f8cea009a13ec671004d096e26e802684af18dc01342458c6a009a113c611004d08263098026807b04a401e41018c0e0402058c6030161018e3048062840b0ac44b941f18c560ffa0f4c60304b507962fe88688183141406041cb877a0a3a0cbc61d0cbd03261b180c8829b146c0cb414380860bba09cc273029904960f2881082370c0c2344031806600c208cc00f0e760f541884031928a243401840bf83d2284a047c125002101b6337802680bb07c41a8402b823200aa023c017054100ae019801108e6009c02385ad00da017417c80bf076a1bb435082090b6a21cc5a08239005604fc0a189450f9227641cb878705ca0e2c31e87a509a2129419a808f05d6030418440bf817e21cc1da40bf8c2601fc17c803300da004409e815102a604fc0a78143076a08e437686a1005602fc3cb85f7046a0b941ee863d149a10c41d2833509ce0bac06089ad0f1a0c24268850e817f08e42178275001e0c842f885df011e1c8c01a83a7017d023e1ee85b107b5017602385ad058e124a023c473004e00cc202832d00220b1c15080170ec6072c104879d036a011c42286890a3604f409f89450f9e10bc13a86bb0f79011e3ce81531682000435e86df0da6011c3e78295044e0172023c7630066094413a800f0d1e011c04783bb13660f8208cc4050876190421a8bd5131a187c1b8811905fa12cc09c843b0d5e14143f4839d059221d408d4119886a2f5416682cb0232081435742318316074a10bc033033502fe05f82d2841b06d425186ba81eb03d444c41f788d6009a0f9c15500d50646219819081d303a400841ed8fc619dc3f2861d0fca076e45a886b159a10fc29041c19066015c3e741bb888a00420dbc385002106160c283188157127c05541af85f6130a0d4c40d0bba175c2368904833f11cc0cec795004d06662de837b073a202a0bbc9850fc9051653b878882671eec48987cc825f015c3c94083881e010428f859f09b60c3c04184670fa5043e0aa83f681fb00cc50e8773160501ae0a28010804f009c3b2402f80860e62013c133080a043c03580270f3e00bc4298649063e03f4097884705de10c400b8851006600442d78525015a247416b8baf02df1c64109859d137104ce035802f10a61a44448412f804e252a087c02f10a6009c3cf850702dd03f60138596805f009c2dd879e804f009c2d680fd0d0604cc18d8852804f004403580fd10a6009c0c683f7005e211c019812f0d4e06742b083f5101a06d40cd8041112900be07e8853004e0634087880d05e207cc1fb8679005d043e013806b002204bc0c680410822043c1fb851f006605640da839a821f03f400885ad021e1a0a0b0c2fb0df504ce0138178805f00bc3f340fd804e00bc4484089881e020e26d8088805f1a440354027831a2784429813313c2214c0138847008617dc0418011005e08e40cf8381071a04b411983e305660c02017c9e110a6009c423806b01060bac008804302ee1f9c13b828b025a03f431e8a41086226b441a8345005e273c180408380d6009c42389e110a6004404181610fce05de5748c11072105864f08853004e211c041833501fb27844298027108e010c145863d025a09dc03582510b5e2e7407180e901aa1fec170829307e2063c01a80548107010c0cf82ef066a16ba013c06b004e1a443f340278022063407e83f709fa058440682f102b20304013808282c30044020810f82b2020e096827700d6020c149818e81fb278400b885280d701ac615876500d605dc3cf87d1002a1f9c07e8847002208240cf40fd82ee1e7c3e880150fce01ac00b83f716820ed2035c7650fa205dc3cf810f02c217dc03580fc8267005c1fb40fd84ea0da4135817f08ba185c04689fc80d71f440bb879f00d6)))) (q (q (ReplayFast.packedGroup 6 0x18a1a9c38b00c50d3625f8062820f02bc08341438286018a017c02f00c506f60de8062829b0534031405b80b6018a04ac09500c5010e0218062868b02bc1ba4343815e1a2219ec6c300c50cee22e806286731cfc03143358e66018a199c73b00c50cbe3a2806284d709ac03143278a1e018a18fc60500c50be619e806285ef169403142f589ca018a179c4fb00c5007e00f806284bb097403142f187ae018a174c51100c50b3e1d28062857f0e8c03142bb897a018a15bc9fd00c50a9e19a806283f307e4031429986fe018a14ac36d00c50a1e5d18062850b0cec031427f850e018a133c56b00c50936260806282b702bc0ad424b815e159211bc0af05e9084611b8062841b15f403141fd8986018a0d6c4c500c505ae252806282af0e1c03141258a36018a091c5f700c5036e17b8062817f147403140af895a018a03bc2e1024602ba031c0bf052a036c031815700ed0416093875880c7018c2fd8295017e101427e8191168204942a384990c4a041455f40db81b602fa06fc679109d02fe17c8063017e084406f806308e61f9411c82e9052a0bbc3c485fb02d61eec1968179001e0eec51e862914aa038c07484970932126c50880cf00a201341b4828516ce0a4c36e416b80c617ec10885b281bf037c09a821102d6000c1fb416b81be1cdc14a40ff8cf20fda06fc0df00c6193415d40f5802a037e326879c817f03fc14a4089933e020e06f83e880ef0fdc031847300ee1e7433d878880ef020c031847307ee02fc044807707ed02fe03b80151761020e108806308e6225c1fb8083017e151403b80f5011102fe14a8501017d03d614a840500c60bc40e58057042201dc13b806b025a0b840e88293035a227c07a86290e29020e0318473010601dc044c67b0ec5020e031805708e608440b5808304ee19ec10688330112202a0b5c063042217ec4e582990556295c0b5824c82d307f40b441f584961c6a0eec9a1065d05c62d582bf064e080416641598cf2009203bc0170fc9018e03b89e100c504460b881dd022101de0ac8763052a01dc108815900e6055c3ce4073825a01ac00a8277067e1f3c149824f0076063a014c293049e22b444f8073005104c6091813082b309f403bc29502b201da041c0830fa9036e06d829480ef099c03b412184b60f0415b830f07e502fe20282f103962b4421c82ce8117048406a80e280ef0ccc5318063052a0c7c0c6874f017e1eec0c983bb00ee1f54045884a82a72b0422c88e681170a540c68339080a13f424b85d50c5a022c092c1531682154c2a3843905e502fe09284970e9e063419c807702a621b405f83bb011617541f2862d0b9226b205fc40509fa054c43686f116821c2424b885f061207d44ae80bf07ca0b5c1b98465084218b41414125831a1d3c19c840509fa01dc0a98b4110da000437886d306160d0c0b8812502060a9c13f862d0a8d0d0e34986b710da233c12a809d01f6100c1df808b0aa6151c1f282f385e62b4203bc40509fa0bc40e580c102a62d044ba85470d3a01da199c26700c60ccc14a408381061f6a199c0db0fc90c86081877309750c7e18f82670f110c7e5c482678056018a132c04d0fe9088e015814480c70b0c03140af84ce02bc1324189814604e40c4824b1755018e03680628423056414a4063863e018c0ce802480c7018c108829480c70a5418f832100c60f540078333066d018e0ce802500c6084639b832c80c70d0c007873700c60d24405406387f617fc27e83bb04120bc4031832302fe2d041a283fb09fa0bc403184b5092a173c30a80ed0b1216e411182110b410d0e4d7873710661f3c1fd83bb09fa304442e8b410426088c14d84b30a8e12bc1a18322869305e413a8146868b151c2578343883a175219bc6910f9d05ce104817286430cdc190417382f605ca1a0c91b03a50ce62ff860103250cde14a831f0667067439b8024865b0ebc3b1431f863e0be4036879c8653067c150432180da1f9218fc29505f206743f681530c8a18fc21f861f0af50b3e1788501059d0be60ab8294855b07dc4eb4295855a21142b08295055a27844224295855a211414a86230d221f242dd875d055a21140198797001e0b261dd85d50c8210dc21f841a852b1f7c09a87df055a211415485bb0f2d00c614a8a8500610a6e01082d1053a0a6a156c2ad0fbe00ac15687df057b11cc03642ad857a1f24156875d002a266a156c2bd0f920a2c33d88430c9a09f43ae80150f2e140c3ae80150f2e02840198a57025a10140c883df058e0a4c15a8073055a10a215fc53b0a7216aa15ec27d0c9a015c01982ab11c209a42b480f4849b02fc17c4131826201c20b9c2bf04cd059e0268070816b13e40b380b5061205cc2684137881a0b241d8411b854a09cc0638137036601ac17040c7825a0ad413980cb0236093417080c7051a028c040424d825a00543ce811b051e213c18c83de818f04b415a827302360b8411d82d881031cac13987010236031c24780810f7a085e02880e881031cac139824d018603a4040851483f716b416c40cb802a080a043c79d1016211428e826b01960c9c41985ff0ec601041fd831f082207ec3f2891304b605e404340cb8f3a202c3b182bd02fe1f3c0be815d0082233c04b80cb0252085a065c02b0fca04b413b80ca857b05fc3e7817d02ba1d8c02082bd0821) (q (ReplayFast.packedGroup 6 0x106c02a8aeb14f222d2018c0310f7d014e0c681b900a60fb431181a900c618fa02acc1100172c5c282802105fa0a7c38b83a106a216740054045982225bc5668b170092091c2bd86ed0d6a04fc1858a690139007e022801380020b0c008c01100120cec000826b026a004c13b801f0f9e0aac114818f006a0a1a00fc01f0cf22dc4012401f84ee04d419d826b003e08cc035833f0b821aec17982b7050e05f418982c503520c42009c00900020cb430e856100d621bc0e04009831a00cc00083170012004c02280af033a0a840438561031a015457582c90f8901560c6803100a71f6c31182c8808b1d343b1818d0e9e00c40e2402984b609ac0fb830f02c2017a009c00105860026004801188e61eec4f187e48013000409a8159062e06340438b710551000e0698114800300040018009005607b4091802b080a096c00880170faa035c150401186a600ac3a78151015e097443680f70fb60bac1f289ac801300040158a4e8003000c13e8bb9000200cc00189e10f3a00244058155051e213c1ce84050a160b1c00987e9090a287401483bb135a114c176891d0976004411081070a4e2bc2014c50b00ae01541a7830d0d0a1192009c28f109e0e74202850b086610e401483bb123a03f40094029887210cc147884f073a1014285891d01fa01141e480138022041c294852b0ba900462b9805d0b6d00263ce803302aa1e74202828f109e004c4198763063207cc17c82c704b604b403889ad02a60bac0148053123a0dcc228800905820ac4008813d0d1a06b416a85450ae5004618a83051316025c0df8011084e037413f844f03aa0a641aa80d305190046008811502cd002617c825b004e00242ec821105d101c63b181f305f210c4029c12d01c603a40868053009a093c00482c1056201c4548401385f209ac17b85ab05ea0b040ae88cf012e048413f801301b606b2038c08b00e1002612d8009004d015e02a830d0de21bb4364816f00b2047202ac9650976058c1078af103de0952000c003000e00043e7856100a9000600180010066096c02b856100e60c5c1888413063e1d8c096819a80e7063414780870049015e003805500e5001e12d82b1066900060c6803307aa001c035828f02a20094041808706321a4c000839d0d6e1b4c088809c800f015c19d818d00660a3c0128083010e0c641ce80890a8a001a044c10304be16dc2c4833902ba095412c80fb16e6084a003c4050ab6152c5b98247000e072a041c55917a9015e02b82f1004a020c039c0730ec5020e21d82a9022e04b43f4875280af0cec0c6826b062e0a3c2d580250562021c02ac1310551000e001802b0f7607b402b80930fb5000e001867b058e10140418545041a099c11a808900aa1f343d2841701761f140c387bf0a0a0e742df8215012a1e1a05dc4050bf6115c481832b14de02ec282839d1606097c0f180ef097502ee1ae830b0b1a0c7204ac12309b602bc06b87be80ab08d433d826b00aa025405d82f902e2055409740bb846a15142fd84050cf60b1c05b825f064202ec2ca80d5073a03f458a85b681ab08d40aa878c812b043c11a405580ae08d4133820d0a8a101433d82c7024609ac19d80250516024c57f8417037601544008505073a03f412f81030b6e12ec0af4055825a09dc19e804111ba0154032823f058a0b8202ac05500e20354072409384d60cec26d822881131d341218003010608d44cb80030cf6020c0c38057046a151420280250ea614141ce80fd0322040c12f85b714062c3458a40838bf6000c202867b0086048c041808901261e1c3e68191012a1f1422b828b14de195421884b102a60734089409582460c9c04a40938106101433d8043024609ac02b8109025e20c4283893103e6195421881010386200404980448387048c193410982460c9c0848303003102560f981550033010c091865504d607f41be83790602025400c82db05be08bc14640898486000c041867b0086048c13584db064e105405b828b0caa0224049c2eb03f90226202843107a61d841dc80890ea60c145cf408382460cba001c0030385001e17581ac800702f400382010126074400380830006007e19d823304ee0d3400f81a306fa0d641a0408389b6103c18783270bba020a100c5450dfa09fa0e8c23d0ec5070611981d10699001e05e800702ae0b620afc5951629001e00380bd847a04243e74007800e024e11e81c0803f0244142400389b617ec00182e7047a1f3c3ce880b080a272c07e82ab0b062474314815f017a024a001c26b003e08040968002850b0cec1198277069a1aec180420184521f3a0c3c26b05f205c2003c06b06c6001c0c382d900d6007c11d828503a30df40ec418784d60be42d582f5040209ac17c85ab05ea0b340c3823b03a1001e1b18233069a07640e8837d12360bd2002c005000d04be097878686db1e1c348878886d724341014365921a043a19ac17d06690d5e3e786910fc909fe108827f15210c56135831515a60c4a06bc39d0a0a0cec13580d68487090c3a64125824a009205bc9db016e0fda06bc32f01ae0932173c7910f9902de4ed80b680c7218c031416185ce018a057c16100c5021e0578086806302bc018416582ca018a0d7c1af00c5046608c806281af035c031408d811a018a064c0c900c506060c08062812302440314235846a) (ReplayFast.packedGroup 6 0x17f45b9870904261a3404c821b06be1acc0cc84cb01390116000839d09e2082c20482c71606121425d807507a2030201dc0071016243401bc001046609dc096806b067e093c01d804d0342062c0e74025804a008413e402580420a3c42783f70c46076a010c001004a001c202803709e2008402a8057008a014c13140578002180c2c78291073a2c442de820b0ab6152c10d838f06a2288c0788b0280ab00042c784f1080a001c163814308620154022801504e61e340588a370b7a122c1498207022e0c9202ac001080a13c42c7839d169a16f4245845b00f612ec00081df03c202ca022c001000e00f65b287be8043000401b858f09e2008401e839d03922c42010c001004a00dc010803d120e06ac3ac4021800200940a18431006e163c2788405058e00f41ce87e90b7a01ec3a68021000100f60038752806f009401b867b021d00de00080250246001c11a81430cf600f400682e5037628840b582ba804b07ec0188025047a032c05e40258062009411e884f03f208ec139812d00d60b8415a804d03b10096012801393c21e740098000804b00040038277004a049412082bf02ae068c1be82308053001c4058393116900860a480010c0603f41028224800f00dc003827d00aa00a4022800109e20054003812d0042101402c805300ad016600084050b1e13c400a82c7028610c402d80578002049c3c9405580520114003827d0002001c33d812d0042101402a40458052001c13e800100b2011402b40538002163c029405980ae001c163809102861014000858f09e210c402c805b81622c6c24584850b7a03cc1db405980022d943c340578002001c33d87cd015a0fda01bc64d000d00a6003864d000e09f401b800100520414000838300ab20c41dd81e9147900de01b81ab000d014e05882150b79013e00080458c06163c14884f114ae02841bb403f8c32010c0918b54807b19ec0124037806e00045b2874c806f1d84014c67b000f00dc01e8203000200dc2fe8007005204d400a827700b61f3a01ec0070586000401480910f3a13e40038679109e01ac09a81490f9e28dc14983de806f00a400385bb0ac2000433c83f7082204d4163809103720a341618b650f0e09cc2d140298ec6001c2b0813505520022003c031000e158406580070ac2080c01880070ac21f3c09680bf04ee010406183d9034d002e5b287ce800f000401880910016001a009c0ad0f9d002e000806b00620244096827300160b6410482a500230b8411581890519002e139806b025a08ec17082650569001e4f087cf015a1e72000c0130002002c008800703da006601582bc8027001c33d800100160044326827d0026006405b810f080a17ec0c8862914aa295c5b986bd042603440e3825e803300040058007002604b4326828b02860b9411a800104e6048c135801903fa104c4a8830080271934096827d0026055417c801106d209ac31480a90f2600862078bc88027048c11a8326801700041b4807f000f004c00080070022002c1288223033a0a840f6802106321e7410f82d1029e2a140788baf0d1a1b1c367811f00b201d44104021962e2b344b78561005a0d2c1a386cb0d7e056c0a0862301da27aa009c001000e004400580128023212c08c400b80160b0c00380010022002c1478021019610ec4af402180020a94096827306d201ac17081b3051a145409c85a30bda104c159802709b224ca005c011000e04b4000827306d209ac2fd80210016031c065808100d606cc05382e10c520c44149826103b9002e005867906c9002e2dd800a8043001c0008015047a031c3ce815500d601340d982d902ae0762008c0070002005401080110f3a055408d4011858604b417c8985005205540358217002100a614783f70106002e4c2812d00d6085c005402185f2001c096800104e60084063806700ca0214419803d06d209ac31480a880430be4003812d000209cc11e8411006e1584008c2c704d606e40d9851505f6177c126400b84e600541638369037208ac0d98515103207d2003c0110ec6001c000802100620674150802904ae1d8c3a9819d054214140c68333060a25bc58b8acd048e1a8436283d105d6002c322402180221d8c0038001006206741508021005300b43a4402185f200a4019836904d605fc1998021060a1d644ee898b0ac2025c022826f057200fa022c5df067a2d1a018c01100561d3a008c0110ec500a61b4826b05620612008c00713c20b0a003c36703a204d4196831b001100060008007002201b2010c0d9005100460198001000e0044010867702660aac13481b10b0603e450240218002193400340118cee0d4c32682a1122607b2005c5450699001e00080070022013c0188045033a02dc150800b0f9e1f94405879d043e008420382d10536053c14e829f055e07fc4ba85bd02161c44293824a80170674150802d0f121e1c3c68c1112de2b34005404586ae0674150802d033a0a8418b80330f1201143c3404f802200041614011800e0044018c56104050046003879100221f3a00fc40d014a013a009c47303d900462dd8786801326144888748800f000419d80090022004c00f80070ac21f3c3f2880b080e067415083190432253c010829b053a0a7c157854503fe23e40d6400786ae06741508007011e0cec0c6803304d6014c018896f159a))) (q (q (ReplayFast.packedGroup 6 0x1e744b78acd004628b2003c003000a004c00489130056001c218800b043e2a14504829301e200b441981b7175e07dc11382450d8e009c08f858913f1002e45a879c800f0014015800b0006244c0038a85005a20cc01a81f700de169c4a68031002e0cc400a4007800a00ac001801300660024489879d0f2625bc58b801f060a00c4003836c801705e4005403b811a002a007c00f001500060f5800080730004025800a806f08740004035881a002a017c411001500a64be8000804b2c24000402383ae000200ec0410015006e2658000802f0314005401580460002009c4f10001003618380008013002c000800500120634015800d0d221f3c1a18349027e09b4025400d8002002c002800309e217f41ea802b02f2244c4b78acd162e15ec0eb801f027e0c1c0f280350b221044020804906b60312004c0010016000c2fe8009081620cc4b78acd162e091c35a8873027e0272004c00b001e0634002833700160004002800309e217f44898227005607dc206896f159a2c5c1a1841b048e007c09f86b5060a02741f48aeb10fd00160068009000a001c3c4815502c900360038005028900260028003003a001c3c4800902aa001c2028239005e10c4066832305d60a9a004c0070f1205540038001024616b411a8239005e03340b580090016001c11c802f019a05ac2d682350fb6048c3c48317081e06bc00687bb007e052c1b08181052a03240268248801b00042fe80b4800b0014009800300da00040058007031a00540bc800d0f7609d405c81470fa90056003800b032601b4006cb650001001600280030002101427885fd001a0f540c1836f16e61b1c0a8897510da1b8c1f2832302a6005418387e906be047200ac00700160bac3ea8237017e01040de859504360472006c00b000e0004202804f031a13c42fe819316e6054438489750d1a21b437186eb0d6602740b6800d0faa0e7407e82130132086c01c835e801b002c00080070e1206340c9840509e217f418b830912ba0f9416b821306e6097c232855b046e072a002c01302ca001c00580030b5a004c0068405046a010c09182390caa10c406682e502d60a9c16782eb017e0f4c191830107721f6c0078005006d004e00387e50ac2001c00187e5002600540008007001613c42fe8b1712de2b340bc801f05fa06e4182870707da03ac09b84630fb61b3454787d5012e104402080c4802b001c00185ad05a5004e0038a4e8007001c0238007002e001c00987e5002a007400d8561000e002c04f82a1033a0004003800b054217f430e88ed13022b340bc83450372065c32e822d05261144001401b8052005600387e5002a001c1508561001606d40bc81b8802b001c00a401780560ca2009c0070542005c00382a1002600ac0cf4013800e004c2b087e48027001c1508017000e0a84009801b003a067c0124035800217f440083bb145900c6005840d0559009600580070542004c00d801d02ee0bbc3c480250f162d9c0c08129033a00040058007054217f44c0861d11da10dc21f81b9068a18cc11681970cba14b4051829308a204540678282804b002c0bc805101c2053c067862305020a0c0f38a110a5a190c0f8401b801604940da82bf04ea053435d82e28027001c15080170036009400e80070025009600e8473000e000400582790f121eec0128a5102f226ea014c001000e1e2405687ba804b002c0038001081a10443c487bb0faa2efc3ed401d800e088a00dc0010016001c1508157024a06d415f802500360b8c13d85c7033a00a40208411003a05d40c18129018a0f9c239817700dd00a6000837d0602074c1ac81688037002c0008035003608c40d24025800e00ac00ac6af0fc9004600084f1043215644a782cb01e225f2005c001002200ac19685fd00162b344b781d7002a22d200fc001015615ea00ac3cb1459002e00380110056002c009c19d05410046003874e801b001c16e81648017001c1b34009801a0aea003c01105860044004800b002a0004009858f031a17f40038023058e1934405807904e618a405c865d0512114403040158b760022005c01100160cb2009c64d01bd002e00480110c3a04d41d64009800217f400880070016002407f858f09e2007c00a878d08020c1c49280130545005607f8007002a00942008028804b000400a84f10bfa001c3268024805300f400040258002163c40587cf060e2494151825309a5007e008800b001203fc5b880010276193407f8025000213c42c785fd000e1874154878d08020c1c4fb89250027134c129878704e60bfa005c0010022004c004800b0f262d94205400b803e2dc4000864d0f3a0054005402581ea002a00fc0010c9a103409d806b003e03d43ce87cf067e0a4c095401f82760b1c0dc801f051900260098011001219345b88762801300443268135004a00243ce40258c9a1d8c1198135058e06e2010c5610f39004e1fb86790023008413e8013004a0084014803104120a941b58001025a09cc0358010805300940038013002a1fe40108029007624343b1403b800209c400a8209054a001c011823300d60b8408b8131160605cc0bd84510be601dc20a83e88027008413e8012806f089c2fa4013804a00840188013006e00ec04187cf0002102400380fd008a014c2298069060e039a029c00109e210240a8839d0416) (ReplayFast.packedGroup 2 0xfec00880f10052152c2ad811700022dcc0a882af03fe091c43680250dd2202c11b802f003a0c8c00b841906b500260788219001e00a42ac85a6800f001c00480050006004c01983fb0056087c5428a09029e03c45d7868d0d8e1acc08f807d00ea00dc2de81950136006c4c54009800600cc00383bb0012)) (q (ReplayFast.packedGroup 1 0x140018013000e215410c82d101e2244c015800907f6004400087cf041200ec01c800d06be0a5c25440018006004c002802b000e215410c82d10012) (ReplayFast.packedGroup 0 0x80190009000600381550042))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h42 h58 h60 h64 h90 h93 h106 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4106,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R u71 Z1174 71),(R u60 Z2231 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z361 71),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2439,(R u128 (R Z3311 u124 124) 128)⟩,⟨(R Z728 u143 143),(R Z1760 u106 106),(R u60 Z2661 60),Z3690⟩,⟨Z954,(R u101 Z1941 101),Z2798,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4125,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1201,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨Z523,Z1560,(R u57 Z2506 57),Z3353⟩,⟨Z785,(R Z1840 u164 164),(R Z2694 u124 124),Z3854⟩,⟨(R Z1017 u82 82),Z2030,Z2837,Z4000⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,Z1226,Z2358,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z592,Z1598,(R Z2591 u82 82),Z3449⟩,⟨(R u18 (R u1 Z817 1) 18),Z1868,(R u101 Z2745 101),Z3932⟩,⟨Z1076,(R u121 Z2102 121),(R u128 Z2887 128),Z4039⟩⟩,⟨⟨(R u7 Z316 7),Z1384,Z2404,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z700 u74 74),Z1653,Z2644,Z3613⟩,⟨Z921,(R u101 Z1899 101),Z2773,(R Z3956 u12 12)⟩,⟨(R u7 Z1137 7),(R Z2194 u171 171),(R u121 Z2935 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4110,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1184,(R u60 Z2240 60),(R u57 Z3013 57)⟩,⟨(R u71 Z366 71),Z1541,(R (R Z2460 u64 64) u176 176),Z3317⟩,⟨(R u71 Z742 71),(R (R Z1787 u3 3) u33 33),Z2666,Z3753⟩,⟨Z966,(R u37 (R u7 Z1973 7) 37),Z2806,Z3984⟩⟩,⟨⟨⟨Z160,Z4131,Z160,Z160⟩,Z1209,(R u101 Z2313 101),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z531,(R u29 Z1565 29),(R u121 Z2525 121),Z3385⟩,⟨Z791,(R Z1844 u164 164),(R u37 Z2706 37),(R Z3898 u14 14)⟩,⟨Z1021,Z2035,Z2856,Z4006⟩⟩,⟨⟨⟨Z284,Z4158,Z284,Z284⟩,Z1233,Z2370,(R u128 Z3187 128)⟩,⟨(R Z596 u74 74),Z1614,Z2606,Z3475⟩,⟨(R u65 Z849 65),(R u37 Z1875 37),Z2755,(R Z3940 u12 12)⟩,⟨(R u18 Z1089 18),(R u42 Z2122 42),(R u57 Z2919 57),Z4044⟩⟩,⟨⟨(R u71 Z322 71),Z1390,Z2411,(R u128 Z3246 128)⟩,⟨(R Z704 u74 74),(R u101 (R u65 Z1704 65) 101),Z2648,Z3641⟩,⟨Z928,(R u37 Z1906 37),Z2783,(R Z3961 u14 14)⟩,⟨(R u7 Z1145 7),Z2217,(R u121 Z2939 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,Z2267,(R u121 Z3037 121)⟩,⟨Z386,(R (R Z1549 u90 90) u93 93),(R u128 Z2478 128),Z3322⟩,⟨(R u71 Z749 71),Z1813,Z2677,Z3810⟩,⟨(R u18 Z973 18),(R u101 (R u71 Z1999 71) 101),Z2813,Z3989⟩⟩,⟨⟨⟨Z179,Z4143,Z179,Z179⟩,Z1215,Z2329,(R u121 Z3136 121)⟩,⟨Z545,Z1571,(R u18 Z2551 18),Z3422⟩,⟨Z798,Z1851,(R u37 Z2714 37),Z3910⟩,⟨(R u29 Z1028 29),Z2055,Z2863,Z4011⟩⟩,⟨⟨⟨Z290,Z4164,Z290,Z290⟩,Z1341,Z2382,(R u128 Z3200 128)⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2618 u179 179),Z3501⟩,⟨(R u26 (R u18 Z869 18) 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2764,(R Z3947 u12 12)⟩,⟨(R Z1124 u82 82),(R u42 (R u10 Z2135 10) 42),(R u57 Z2924 57),Z4049⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1425,Z2420,(R u128 Z3294 128)⟩,⟨(R u7 Z713 7),(R u42 Z1726 42),(R u60 Z2652 60),Z3651⟩,⟨(R Z940 u3 3),(R u37 Z1911 37),Z2790,(R Z3968 u14 14)⟩,⟨(R u71 Z1158 71),Z2221,(R u121 Z2943 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨Z512,(R u29 Z1556 29),(R u57 Z2493 57),Z3327⟩,⟨Z768,Z1819,Z2685,Z3821⟩,⟨Z1003,Z2025,Z2829,Z3994⟩⟩,⟨⟨⟨Z183,Z4148,Z183,Z183⟩,Z1222,(R u42 Z2340 42),Z3158⟩,⟨Z581,Z1586,Z2579,Z3430⟩,⟨Z802,Z1861,(R u101 Z2729 101),Z3924⟩,⟨Z1053,Z2064,(R (R Z2881 u64 64) u184 184),Z4016⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2389,Z3226⟩,⟨(R (R Z649 u69 69) u93 93),(R u128 Z1647 128),Z2639,Z3521⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1892 101),Z2768,(R Z3952 u12 12)⟩,⟨(R Z1128 u82 82),Z2185,(R u121 Z2931 121),Z4069⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1442 u90 90) u124 124),Z2432,(R u128 Z3304 128)⟩,⟨(R u7 Z720 7),Z1751,(R u60 Z2656 60),Z3666⟩,⟨Z947,(R u101 Z1936 101),Z2794,(R Z3973 u14 14)⟩,⟨(R u71 Z1167 71),(R u42 Z2225 42),Z2999,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1175 71),(R u42 Z2234 42),(R u57 Z3010 57)⟩,⟨(R u71 Z363 71),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2444,(R u128 (R Z3312 u124 124) 128)⟩,⟨(R u71 Z733 71),(R Z1763 u106 106),(R u60 Z2662 60),Z3691⟩,⟨Z958,Z1958,Z2799,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4128,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R u101 Z2304 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨Z525,Z1562,(R u121 Z2516 121),Z3359⟩,⟨Z787,(R Z1841 u164 164),(R Z2698 u124 124),Z3866⟩,⟨(R Z1018 u82 82),Z2031,Z2843,Z4002⟩⟩,⟨⟨⟨Z189,Z4154,Z189,Z189⟩,Z1227,Z2359,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z593 u74 74),(R Z1603 u93 93),(R Z2592 u82 82),Z3469⟩,⟨(R u18 (R u1 Z821 1) 18),Z1869,Z2748,Z3936⟩,⟨(R u18 Z1077 18),(R u121 Z2106 121),(R u128 Z2894 128),Z4040⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1387,Z2406,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z701 u74 74),(R u101 (R u65 Z1692 65) 101),Z2645,Z3632⟩,⟨Z922,(R u101 Z1901 101),Z2776,(R Z3958 u12 12)⟩,⟨(R u7 Z1139 7),(R Z2195 u171 171),(R u121 Z2936 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,Z2254,(R u57 Z3014 57)⟩,⟨(R u71 Z368 71),Z1542,(R (R Z2461 u64 64) u176 176),Z3318⟩,⟨(R u71 Z745 71),(R (R Z1788 u3 3) u33 33),(R u60 Z2667 60),Z3754⟩,⟨Z969,(R u37 (R u7 Z1974 7) 37),Z2807,Z3986⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4140,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1210,(R u101 Z2317 101),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z535,(R u29 Z1566 29),(R u121 Z2529 121),Z3386⟩,⟨Z795,Z1845,(R u37 Z2708 37),Z3900⟩,⟨(R Z1022 u82 82),Z2050,Z2858,Z4007⟩⟩,⟨⟨⟨Z285,Z4160,Z285,Z285⟩,(R u121 Z1276 121),Z2371,(R u128 Z3188 128)⟩,⟨Z597,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z3488⟩,⟨(R u65 Z853 65),(R u37 Z1879 37),Z2757,(R Z3941 u12 12)⟩,⟨(R (R Z1100 u30 30) u150 150),(R u42 (R u10 Z2124 10) 42),(R u57 Z2920 57),Z4045⟩⟩,⟨⟨(R u71 Z330 71),Z1391,Z2414,Z3263⟩,⟨Z705,Z1712,(R u60 Z2649 60),Z3644⟩,⟨Z932,(R u37 Z1907 37),Z2784,(R Z3963 u14 14)⟩,⟨(R u7 Z1146 7),Z2218,(R u121 Z2940 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,(R (R Z2270 u106 106) u124 124),(R u121 Z3038 121)⟩,⟨(R u65 Z424 65),Z1553,Z2483,Z3323⟩,⟨(R u71 Z751 71),Z1814,Z2679,Z3811⟩,⟨(R u18 Z982 18),(R u101 (R u71 Z2000 71) 101),Z2815,Z3991⟩⟩,⟨⟨⟨Z180,Z4145,Z180,Z180⟩,Z1219,(R u42 Z2330 42),(R u121 Z3137 121)⟩,⟨Z577,Z1572,(R u18 Z2560 18),Z3424⟩,⟨Z799,Z1853,(R u37 Z2716 37),Z3916⟩,⟨(R u29 Z1032 29),Z2056,Z2871,Z4012⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,Z1358,Z2383,Z3201⟩,⟨Z626,(R u128 Z1636 128),(R Z2619 u179 179),Z3505⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1889 101),Z2765,(R Z3948 u12 12)⟩,⟨(R Z1125 u82 82),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u57 Z2926 57),Z4066⟩⟩,⟨⟨Z334,Z1426,Z2421,(R u128 Z3298 128)⟩,⟨(R u7 Z714 7),(R u42 Z1729 42),Z2653,Z3661⟩,⟨(R Z943 u3 3),(R u37 Z1913 37),Z2791,(R Z3969 u14 14)⟩,⟨(R u71 Z1161 71),Z2222,(R u121 Z2944 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1198,(R u37 Z2281 37),Z3105⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R u29 Z1557 29),(R u57 Z2497 57),Z3328⟩,⟨Z778,Z1825,Z2686,Z3823⟩,⟨Z1004,Z2026,Z2830,Z3995⟩⟩,⟨⟨⟨Z184,Z4149,Z184,Z184⟩,Z1223,(R u42 Z2341 42),Z3166⟩,⟨Z589,Z1588,Z2588,Z3443⟩,⟨Z803,Z1865,(R u101 Z2732 101),Z3926⟩,⟨Z1056,(R u57 (R u42 Z2067 42) 57),(R Z2882 u184 184),Z4035⟩⟩,⟨⟨(R u7 Z306 7),Z1368,Z2392,Z3231⟩,⟨(R (R Z651 u69 69) u93 93),(R u128 Z1650 128),Z2641,Z3524⟩,⟨(R u18 (R Z887 u2 2) 18),(R u101 Z1895 101),Z2769,(R Z3953 u12 12)⟩,⟨Z1129,Z2188,(R u121 Z2932 121),Z4071⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1446 u90 90) u124 124),Z2434,(R u128 Z3305 128)⟩,⟨(R u7 Z722 7),Z1754,Z2657,Z3668⟩,⟨Z948,(R u101 Z1937 101),Z2795,(R Z3974 u14 14)⟩,⟨(R u71 Z1169 71),(R u60 (R u42 Z2226 42) 60),(R u60 (R u57 Z3000 57) 60),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1177,(R u60 (R u42 Z2235 42) 60),(R u57 Z3011 57)⟩,⟨(R u71 Z364 71),(R (R u29 (R Z1473 u25 25) 29) u157 157),(R (R Z2456 u64 64) u176 176),(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u71 Z736 71),Z1765,(R u60 Z2664 60),Z3696⟩,⟨Z961,(R u37 (R u7 Z1962 7) 37),Z2802,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4129,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1203,(R u101 Z2307 101),(R u57 Z3116 57)⟩,⟨Z526,Z1563,(R u121 Z2519 121),Z3382⟩,⟨Z788,(R Z1842 u164 164),Z2700,Z3868⟩,⟨(R Z1019 u82 82),Z2033,Z2850,Z4004⟩⟩,⟨⟨⟨Z190,Z4156,Z190,Z190⟩,Z1229,Z2365,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z594 u74 74),(R Z1605 u93 93),(R Z2593 u82 82),Z3470⟩,⟨(R u1 Z823 1),Z1870,Z2753,Z3938⟩,⟨Z1080,(R u121 Z2109 121),(R u128 Z2902 128),Z4042⟩⟩,⟨⟨(R u71 Z320 71),Z1388,Z2408,(R (R Z3236 u64 64) u191 191)⟩,⟨Z702,(R u101 (R u65 Z1698 65) 101),Z2646,Z3633⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2778,(R Z3959 u12 12)⟩,⟨(R u7 Z1141 7),Z2205,(R u121 Z2937 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2256,(R u57 Z3015 57)⟩,⟨(R u71 Z369 71),Z1546,(R u128 Z2467 128),Z3319⟩,⟨(R u71 Z746 71),(R (R Z1791 u3 3) u33 33),Z2674,Z3756⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),Z2808,Z3987⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4141,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1212,(R u101 Z2320 101),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z538,(R u29 Z1568 29),Z2541,Z3388⟩,⟨Z796,Z1847,(R u37 Z2710 37),Z3902⟩,⟨Z1023,Z2051,Z2859,Z4009⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R u121 Z1277 121),Z2375,(R u128 Z3197 128)⟩,⟨(R Z598 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2615 u179 179),Z3489⟩,⟨(R Z859 u82 82),(R u37 Z1880 37),Z2758,(R Z3943 u12 12)⟩,⟨Z1122,(R u42 (R u10 Z2126 10) 42),(R u57 Z2921 57),Z4046⟩⟩,⟨⟨(R u71 Z331 71),Z1392,Z2415,(R u128 Z3292 128)⟩,⟨(R u7 Z707 7),(R u42 Z1723 42),Z2650,Z3645⟩,⟨Z935,(R u37 Z1908 37),Z2786,(R Z3965 u14 14)⟩,⟨(R u7 Z1148 7),Z2219,(R u121 Z2941 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,(R (R Z2275 u106 106) u124 124),(R u121 Z3039 121)⟩,⟨(R Z436 u74 74),(R u29 Z1554 29),Z2488,Z3324⟩,⟨Z754,Z1817,Z2680,Z3816⟩,⟨(R (R Z995 u28 28) u148 148),Z2011,Z2817,Z3992⟩⟩,⟨⟨⟨Z181,Z4146,Z181,Z181⟩,Z1220,Z2332,(R u121 Z3142 121)⟩,⟨Z579,Z1584,(R (R Z2562 u58 58) u178 178),Z3425⟩,⟨Z800,Z1854,(R u37 Z2719 37),Z3919⟩,⟨(R Z1046 u5 5),Z2060,Z2872,Z4013⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2385,Z3209⟩,⟨Z629,(R u128 Z1641 128),(R Z2620 u179 179),Z3506⟩,⟨(R u26 (R u18 Z875 18) 26),(R u101 Z1890 101),Z2766,(R Z3949 u12 12)⟩,⟨Z1126,Z2170,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4067⟩⟩,⟨⟨(R u7 Z339 7),Z1428,Z2427,(R u128 Z3299 128)⟩,⟨(R u7 Z716 7),(R (R Z1735 u2 2) u33 33),Z2654,Z3663⟩,⟨Z944,(R u101 Z1932 101),Z2792,(R Z3970 u14 14)⟩,⟨(R u71 Z1163 71),Z2223,(R u121 Z2945 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4123,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1199,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1558,(R u57 Z2499 57),Z3351⟩,⟨(R (R Z779 u12 12) u14 14),Z1830,Z2689,Z3824⟩,⟨Z1006,Z2028,Z2832,Z3997⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,Z1224,Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z590,Z1589,(R Z2589 u82 82),Z3445⟩,⟨Z811,Z1866,(R u101 Z2736 101),Z3928⟩,⟨(R (R Z1073 u69 69) u93 93),(R u57 (R u42 Z2070 42) 57),(R (R Z2884 u64 64) u184 184),Z4037⟩⟩,⟨⟨(R u7 Z314 7),Z1372,Z2394,(R (R Z3232 u64 64) u191 191)⟩,⟨Z687,(R u128 Z1651 128),Z2642,Z3545⟩,⟨Z917,(R u101 Z1896 101),Z2770,(R Z3954 u12 12)⟩,⟨(R u7 Z1132 7),(R Z2191 u171 171),(R u121 Z2933 121),Z4072⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2435,(R u128 Z3306 128)⟩,⟨(R u7 Z723 7),Z1757,(R u60 Z2658 60),Z3670⟩,⟨Z950,(R u101 Z1938 101),Z2796,(R Z3975 u14 14)⟩,⟨(R u71 Z1171 71),Z2228,(R u60 (R u57 Z3001 57) 60),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,(R u60 (R u42 Z2237 42) 60),(R u57 Z3012 57)⟩,⟨(R u71 Z365 71),Z1540,(R (R Z2458 u64 64) u176 176),(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u71 Z739 71),Z1773,(R u60 Z2665 60),Z3752⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),Z2803,Z3982⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1205,(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨Z529,(R u29 Z1564 29),(R u121 Z2523 121),Z3384⟩,⟨Z790,(R Z1843 u164 164),(R u37 Z2703 37),(R Z3896 u12 12)⟩,⟨(R Z1020 u82 82),Z2034,Z2855,Z4005⟩⟩,⟨⟨⟨Z247,Z4157,Z247,Z247⟩,Z1231,Z2369,(R u128 Z3186 128)⟩,⟨(R Z595 u74 74),Z1606,Z2594,Z3471⟩,⟨(R u1 Z827 1),(R u37 Z1873 37),Z2754,(R (R Z3939 u12 12) u14 14)⟩,⟨(R u18 Z1083 18),(R Z2112 u106 106),Z2908,Z4043⟩⟩,⟨⟨(R u71 Z321 71),Z1389,Z2409,(R u128 Z3245 128)⟩,⟨(R Z703 u74 74),(R u101 (R u65 Z1703 65) 101),Z2647,Z3635⟩,⟨Z926,Z1905,Z2780,(R Z3960 u14 14)⟩,⟨(R u7 Z1143 7),Z2214,(R u121 Z2938 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,Z2258,(R u121 Z3036 121)⟩,⟨(R u71 Z370 71),(R (R Z1547 u90 90) u93 93),(R u128 Z2473 128),Z3321⟩,⟨(R u71 Z748 71),Z1799,Z2676,Z3757⟩,⟨(R u18 Z971 18),(R u101 (R u71 Z1997 71) 101),Z2811,Z3988⟩⟩,⟨⟨⟨Z178,Z4142,Z178,Z178⟩,Z1213,Z2325,(R u121 Z3132 121)⟩,⟨Z541,(R u29 Z1569 29),(R u18 Z2548 18),Z3390⟩,⟨Z797,Z1848,(R u37 Z2712 37),Z3906⟩,⟨(R u29 Z1025 29),Z2054,Z2862,Z4010⟩⟩,⟨⟨⟨Z289,Z4163,Z289,Z289⟩,(R (R Z1282 u90 90) u93 93),(R Z2376 u106 106),(R u128 Z3198 128)⟩,⟨Z599,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3500⟩,⟨(R u26 (R u18 Z866 18) 26),(R u37 Z1885 37),Z2762,(R Z3945 u12 12)⟩,⟨(R Z1123 u82 82),(R u42 (R u10 Z2130 10) 42),(R u57 Z2923 57),Z4048⟩⟩,⟨⟨(R u71 Z332 71),Z1393,Z2418,(R u128 Z3293 128)⟩,⟨(R u7 Z710 7),Z1724,Z2651,Z3647⟩,⟨(R Z938 u3 3),(R u37 Z1910 37),Z2788,(R Z3967 u14 14)⟩,⟨(R u7 Z1149 7),Z2220,(R u121 Z2942 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1196,Z2276,(R u121 Z3040 121)⟩,⟨Z493,(R u29 Z1555 29),(R u57 Z2490 57),Z3325⟩,⟨Z758,Z1818,Z2683,Z3820⟩,⟨Z1002,Z2022,Z2824,Z3993⟩⟩,⟨⟨⟨Z182,Z4147,Z182,Z182⟩,Z1221,(R u42 Z2335 42),(R u121 Z3143 121)⟩,⟨Z580,Z1585,Z2573,Z3427⟩,⟨Z801,Z1858,(R Z2722 u181 181),Z3920⟩,⟨Z1050,Z2061,(R (R Z2880 u64 64) u184 184),Z4015⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2388,Z3211⟩,⟨Z632,(R u128 Z1642 128),Z2630,Z3519⟩,⟨(R u26 (R u18 Z879 18) 26),(R u101 Z1891 101),Z2767,(R Z3950 u12 12)⟩,⟨(R Z1127 u82 82),Z2183,(R u121 Z2930 121),Z4068⟩⟩,⟨⟨(R u7 Z340 7),Z1437,Z2430,(R u128 Z3300 128)⟩,⟨(R u7 Z719 7),Z1750,(R u60 Z2655 60),Z3665⟩,⟨Z945,(R u101 Z1934 101),Z2793,(R Z3972 u14 14)⟩,⟨(R u71 Z1165 71),(R u42 Z2224 42),(R u121 Z2977 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1200,(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨Z522,Z1559,(R u57 Z2503 57),Z3352⟩,⟨(R (R Z780 u12 12) u14 14),(R Z1839 u164 164),Z2692,Z3825⟩,⟨Z1015,Z2029,Z2833,Z3998⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,Z1225,(R u42 Z2346 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z591,Z1597,(R Z2590 u82 82),Z3446⟩,⟨(R u18 (R u1 Z814 1) 18),Z1867,(R u101 Z2742 101),Z3930⟩,⟨(R (R Z1075 u69 69) u93 93),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),Z4038⟩⟩,⟨⟨(R u7 Z315 7),Z1381,Z2401,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z699 u74 74),(R u128 Z1652 128),Z2643,Z3547⟩,⟨Z919,(R u101 Z1898 101),Z2771,(R Z3955 u12 12)⟩,⟨(R u7 Z1135 7),(R Z2193 u171 171),(R u121 Z2934 121),Z4073⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2437,(R u128 Z3310 128)⟩,⟨(R u7 Z725 7),(R Z1759 u106 106),Z2660,Z3689⟩,⟨Z952,(R u101 Z1940 101),Z2797,(R Z3976 u14 14)⟩,⟨(R u71 Z1172 71),(R u60 Z2229 60),(R u60 (R u57 Z3002 57) 60),Z4104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
