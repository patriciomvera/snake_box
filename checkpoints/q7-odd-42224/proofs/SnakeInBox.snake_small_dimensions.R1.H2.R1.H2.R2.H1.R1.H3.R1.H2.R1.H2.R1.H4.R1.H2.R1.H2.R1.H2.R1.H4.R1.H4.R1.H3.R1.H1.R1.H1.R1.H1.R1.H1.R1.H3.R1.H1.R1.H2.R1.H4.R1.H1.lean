import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (lf 55528357437477) (lf 46734412161093) (lf 13208364209916567371814)) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (lf 10920940888539839889416) (lf 6241755205) (lf 16980484301)) (node (lf 10256632915856673923090) (lf 12819226791) (lf 1540282755513466950) (lf 16846250171)) (node (lf 4228112407) (lf 100617327796375) (lf 1826911) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 117111478853765) (lf 1908841)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 53331750395977) (lf 131407344877742)) (node (lf 84122774184073) (lf 11879702697) (lf 123709622493337) (lf 210014908956734)) (node (lf 2214846489) (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 3506473))) (node (node (node (lf 9740061028098951421956) (lf 3375461) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56627600613411) (lf 48933166948361) (lf 1925227)) (node (node (lf 5704425491) (lf 1867876) (lf 5704425491) (lf 5704425491)) (lf 1417261) (lf 1008921229187940496) (lf 1007699)) (node (lf 3959676955) (lf 3959873587) (lf 14967070931) (lf 3522821)) (node (lf 106113677910169) (lf 35738356244511) (lf 6778806307) (lf 3506485))) (node (node (node (lf 3020038157) (lf 3539307) (lf 3020038157) (lf 3020038157)) (lf 127005875298467) (lf 7969930299079227113608) (lf 59930565189677)) (node (lf 117108257235077) (lf 3288719399) (lf 12544200349672429617172) (lf 1126035161941164210)) (node (lf 6241394709) (lf 1387137825643986964) (lf 68725718556749) (lf 3522835)) (node (lf 6644129827) (lf 105015911309487) (lf 13134568226422340206628) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 46734143692805) (lf 131407277777063)) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (lf 92919941079177) (lf 7315496973) (lf 139104127590573)) (node (lf 100615985488019) (lf 1450033) (lf 1540282755110715414) (lf 208915598884972)) (node (lf 10805829787) (lf 855784546461073558) (lf 6510338079) (lf 3457315))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 125908377182341) (lf 57731139051561)) (node (node (lf 3422740499) (lf 1376296) (lf 3422740499) (lf 3422740499)) (lf 58827831877675) (lf 1513254010118275088) (lf 16040730801)) (node (lf 119307280507017) (lf 12953460909) (lf 119311240331416) (lf 3187075)) (node (lf 53330676293663) (lf 12550840493) (lf 123709890961569) (lf 3326251))) (node (node (node (lf 92918464454789) (lf 3506533) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 99135754527523827993837576) (lf 7449960491)) (node (lf 5704458261) (lf 59926403964941) (lf 5704933395) (lf 679987)) (node (lf 102815008776339) (lf 3959840787) (lf 16846119067) (lf 3227913)) (node (lf 123705863905425) (lf 4362592287) (lf 15504023779) (lf 3424567))) (node (node (node (lf 5167751181) (lf 3244399) (lf 5167751181) (lf 5167751181)) (lf 1035927981531652258) (lf 8560262142083443753096) (lf 59930162339885)) (node (lf 954846693886673028) (lf 7449468971) (lf 121510599237829) (lf 1024123)) (node (lf 1279072873855795220) (lf 1387137825643986964) (lf 123709890978005) (lf 3375385)) (node (lf 12013838499) (lf 1581121) (lf 130307766132901) (lf 3195205)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 88255274378863047984037892) (lf 55530505150469) (lf 131407143297191)) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (lf 97318121808009) (lf 14832738501) (lf 7449960551)) (node (lf 1253401) (lf 35737416605737) (lf 5973385241) (lf 16980599021)) (node (lf 10671579287) (lf 1107989974220062870) (lf 15034212570) (lf 3227943))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (lf 125906229436549) (lf 1630279) (lf 128108608659625)) (node (node (lf 12013707411) (lf 1474612) (lf 12013707411) (lf 12013707411)) (lf 96218878664867) (lf 14027432137) (lf 15638077617)) (node (lf 720660063086346376) (lf 11879653521) (lf 6241869907) (lf 3293443)) (node (lf 4362346513) (lf 16980123829) (lf 8302034753247350751392) (lf 3457325))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 119310502125765) (lf 15906726115)) (node (lf 3556941829) (lf 11068532857727317475340) (lf 14295916691) (lf 2023635)) (node (lf 119857371898002) (lf 12148170899) (lf 6510321755) (lf 3260687)) (node (lf 1008894837821472912) (lf 4228341791) (lf 15504007331) (lf 3359035))) (node (node (node (lf 112161729912964) (lf 3482023) (lf 112161729912964) (lf 112161729912964)) (lf 57727112241189) (lf 1794253) (lf 15906726117)) (node (lf 1237015) (lf 91277957943850287122169894) (lf 990910679573217476) (lf 1007723)) (node (lf 1302559) (lf 99517749035156) (lf 139103322218709) (lf 3522841)) (node (lf 1351717) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3375433)))) (node (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 117111747322053) (lf 8781695141208057757862)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 1044928033423917192) (lf 14832738445) (lf 16040943847)) (node (lf 10330573011789929414664) (lf 11215841098488869093392) (lf 53332287332377) (lf 8255299679)) (node (lf 14966579351) (lf 11585104751532957909018) (lf 12986944728738600517712) (lf 3375401))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (lf 8412526040113556504708) (lf 1884359) (lf 15638241481)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 837765199746654370) (lf 15101206729) (lf 130857723101360)) (node (lf 972865490711134344) (lf 3691421747) (lf 14967087323) (lf 3449251)) (node (lf 53328528744465) (lf 138551351525548) (lf 1013430876934635680) (lf 3375413))) (node (node (node (lf 756688309946753156) (lf 3178857) (lf 756688309946753156) (lf 756688309946753156)) (lf 127005338443943) (lf 128107668906181) (lf 16040943787)) (node (lf 99516071190675) (lf 11879686285) (lf 12544200349672429731908) (lf 2056371)) (node (lf 1812111373) (lf 12550824099) (lf 68725987057749) (lf 3457297)) (node (lf 2885984291) (lf 106115691405487) (lf 57731139264549) (lf 3350935))) (node (node (node (lf 1433745) (lf 3473779) (lf 1433745) (lf 1433745)) (lf 57727649128457) (lf 1679437) (lf 130307900350637)) (node (lf 2080579607) (lf 16040468655) (lf 990910679573102740) (lf 8255135803)) (node (lf 6375612447) (lf 1396146124410372118) (lf 1135030266232520916) (lf 3391773)) (node (lf 29140078338083) (lf 12953575585) (lf 1892455) (lf 3490121))))) (node (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 55530505183301) (lf 13208337187768711561254)) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (lf 10920940892388331929608) (lf 7315497029) (lf 16980484269)) (node (lf 87421443301523) (lf 16040452263) (lf 1540282755513466902) (lf 16846119099)) (node (lf 6375596055) (lf 105015642742935) (lf 6510338139) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 125907571875973) (lf 57731273498697)) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 58827026571307) (lf 44535388905489) (lf 16040960233)) (node (lf 119307280507029) (lf 12953460911) (lf 119311307448473) (lf 210014103650366)) (node (lf 4362346527) (lf 12953542837) (lf 123710025212121) (lf 3522857))) (node (node (node (lf 9740205143287027277828) (lf 3391845) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 30239724216359) (lf 57729259970569) (lf 7449976939)) (node (node (lf 46732801122323) (lf 1884262) (lf 46732801122323) (lf 46732801122323)) (lf 26941055131685) (lf 1728595) (lf 1007667)) (node (lf 3959644179) (lf 3691405347) (lf 16846151899) (lf 3547567)) (node (lf 123705863954585) (lf 4362592315) (lf 7181492323) (lf 3522869))) (node (node (node (lf 5167521805) (lf 3309933) (lf 5167521805) (lf 5167521805)) (lf 127005875364007) (lf 8560226109437932765320) (lf 68726792478765)) (node (lf 117110136316053) (lf 4228259887) (lf 121510599237843) (lf 16577781943)) (node (lf 6241394701) (lf 169328347856932) (lf 6241820749) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 105015911309471) (lf 13134550210374361710628) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 55530236715013) (lf 131407143526599)) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (lf 128104447402149) (lf 100344827939109294114897932) (lf 130307497500845)) (node (lf 86871620378770) (lf 26941189365801) (lf 1777753) (lf 208915598884956)) (node (lf 10805829783) (lf 1107989974220161190) (lf 778331) (lf 3522851))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 954875284611965060) (lf 1621353597059760200)) (node (node (lf 82814444134824463330082835) (lf 1409068) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831894059) (lf 1513262256791060496) (lf 15906709713)) (node (lf 88520954912905) (lf 11879686289) (lf 123159866572952) (lf 3195139)) (node (lf 2214797329) (lf 16980074677) (lf 123709890896033) (lf 3375405))) (node (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 99135754527527676485877768) (lf 7181459499)) (node (lf 29138736029701) (lf 59926672416805) (lf 745555) (lf 1666398938913718322)) (node (lf 120407194820755) (lf 12282405043) (lf 9224371956933029675162) (lf 3162383)) (node (lf 123708011454617) (lf 34638576148527) (lf 15772459235) (lf 3473719))) (node (node (node (lf 94567664820356) (lf 3285391) (lf 94567664820356) (lf 94567664820356)) (lf 1384489) (lf 876621) (lf 68726792233005)) (node (lf 954862087250813074) (lf 4228243495) (lf 121510599237781) (lf 8389615723)) (node (lf 1279072873855795212) (lf 169328347742228) (lf 139103322218715) (lf 3408153)) (node (lf 11476983971) (lf 1441187619047604256) (lf 128108474179749) (lf 3227973)))) (node (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (lf 95119098552483) (lf 55531042021381) (lf 135805189808295)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 792726454291169416) (lf 15906480325) (lf 7449960495)) (node (lf 10330320810210796666888) (lf 26941055115281) (lf 6510288969) (lf 16980599005)) (node (lf 12819095707) (lf 9076653868811560468630) (lf 15034212510) (lf 3260711))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 6912811079) (lf 15638257865)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (lf 102815948431523) (lf 114912724066449) (lf 130857723298000)) (node (lf 7969714099905612644488) (lf 12953460881) (lf 6241869851) (lf 3326211)) (node (lf 6509830161) (lf 16980123821) (lf 1013431976714764448) (lf 3522861))) (node (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707747) (lf 110514274869385) (lf 16846266603)) (node (lf 5704425477) (lf 11068532859376786243596) (lf 14698569875) (lf 2023603)) (node (lf 119859250970779) (lf 12550856883) (lf 68725718605909) (lf 3293455)) (node (lf 1008911880453079184) (lf 4228309039) (lf 15772442787) (lf 3391803))) (node (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (lf 57727649128487) (lf 1925325) (lf 16980484331)) (node (lf 30238247673875) (lf 11879702699) (lf 990910679573217428) (lf 1007707)) (node (lf 2214846491) (lf 1499191) (lf 139103322218701) (lf 3195163)) (node (lf 24741763391523) (lf 1441187619047604256) (lf 1044961022799544484) (lf 3408201)))) (node (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 1044931881915957384) (lf 15906480269) (lf 16040943791)) (node (lf 10330573015638421454856) (lf 11215908654132681342992) (lf 48933972287513) (lf 7449862207)) (node (lf 14966841503) (lf 11585104751532957843482) (lf 106389051217826615441096736) (lf 3408169))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113757855876) (lf 1646665) (lf 15638241449)) (node (node (lf 1677893651) (lf 1638472) (lf 1677893651) (lf 1677893651)) (lf 1053937981860438178) (lf 123709085524113) (lf 130857454665904)) (node (lf 972865490711117960) (lf 3959857203) (lf 14832853203) (lf 3457285)) (node (lf 53330676293657) (lf 138550948823212) (lf 1859683) (lf 3391797))) (node (node (node (lf 900803498022609028) (lf 3211625) (lf 900803498022609028) (lf 900803498022609028)) (lf 127005875314855) (lf 128106595131529) (lf 9224444023324234498218)) (node (lf 117108257235091) (lf 11611185293) (lf 12544200349672429731860) (lf 1859795)) (node (lf 6241345557) (lf 12550824083) (lf 6510321749) (lf 3490065)) (node (lf 2886000675) (lf 106115691405471) (lf 59930162520101) (lf 3375425))) (node (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (lf 10920688686960707141640) (lf 5436448837) (lf 16980484325)) (node (lf 3691192343) (lf 11745452199) (lf 6376071239) (lf 16980599019)) (node (lf 2080595991) (lf 1396149973036613654) (lf 1135030266232520908) (lf 3490077)) (node (lf 55528357404707) (lf 12953460897) (lf 61029942616135) (lf 3539273))))) (node (node (node (node (node (lf 141839281831940) (lf 3342667) (lf 141839281831940) (lf 141839281831940)) (lf 55528894308389) (lf 42336097181701) (lf 13208364209916567142438)) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (lf 10920940892388331913224) (lf 7315628109) (lf 15906480301)) (node (lf 100615582834835) (lf 16040583343) (lf 1540279456575832086) (lf 2072701)) (node (lf 6375858207) (lf 135802505322663) (lf 6510338139) (lf 3359011))) (node (node (node (lf 11074183301) (lf 3473751) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 32438613270563) (lf 53331750395921) (lf 16040960209)) (node (lf 88520954929289) (lf 97318390276241) (lf 123709622395033) (lf 1720442135247568958)) (node (lf 6509830175) (lf 12953542829) (lf 123710025179345) (lf 3244331))) (node (node (node (lf 9740205152083120300036) (lf 3424613) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628003282983) (lf 57729796874249) (lf 7315742763)) (node (node (lf 1677893637) (lf 2064508) (lf 1677893637) (lf 1677893637)) (lf 59926672416811) (lf 696403) (lf 811091)) (node (lf 6107389979) (lf 3691405331) (lf 14967070875) (lf 3383707)) (node (lf 123708011454623) (lf 4362592311) (lf 6913024035) (lf 3359031))) (node (node (node (lf 3020005381) (lf 3162479) (lf 3020005381) (lf 3020005381)) (lf 819750800968704162) (lf 8560262138234951729288) (lf 68726792429645)) (node (lf 117110136283269) (lf 7449485359) (lf 121510330785989) (lf 16577773750)) (node (lf 6241296397) (lf 169328347856916) (lf 8389369941) (lf 3227927)) (node (lf 11208532131) (lf 864796144299262110) (lf 13134568224772871192612) (lf 3547567)))) (node (node (node (node (lf 10872832132) (lf 3178833) (lf 10872832132) (lf 10872832132)) (lf 55528357404677) (lf 55531042086981) (lf 131407143526567)) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (lf 97318121824393) (lf 14027432133) (lf 9298226494919463764140)) (node (lf 100066162573463) (lf 35737416622125) (lf 6510288981) (lf 1711436586065690716)) (node (lf 12819112095) (lf 1107989974220161174) (lf 778271) (lf 3178789))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 1026932878649892996) (lf 15638257893)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 10994736874783114616866) (lf 1513262256791027728) (lf 15906709681)) (node (lf 119307817394325) (lf 106114751733905) (lf 1794139) (lf 3227907)) (node (lf 4362346521) (lf 16980074669) (lf 123709622460577) (lf 3391789))) (node (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (lf 10846928735012546469922) (lf 99135754527527676485861384) (lf 109412288176133265261609002)) (node (lf 46730922074117) (lf 11068262641749675245580) (lf 679955) (lf 2056439)) (node (lf 120409073901723) (lf 12550840499) (lf 1810525) (lf 3211535)) (node (lf 123708011454609) (lf 4228341815) (lf 15369789603) (lf 3506487))) (node (node (node (lf 112159850864772) (lf 3309935) (lf 112159850864772) (lf 112159850864772)) (lf 26940786663461) (lf 876635) (lf 13429720636300764741676)) (node (lf 954862087049461892) (lf 7449468967) (lf 119311307415701) (lf 8389615707)) (node (lf 1279072873453092876) (lf 12148170917) (lf 139103053766869) (lf 3424537)) (node (lf 12013854883) (lf 175926223028272) (lf 130307497435301) (lf 3162439)))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (lf 99517145063587) (lf 11953868503918762827780) (lf 9076870068535266394310)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 1044931881915957412) (lf 13758931085) (lf 7449927727)) (node (lf 84628054144109948558278664) (lf 35737416605713) (lf 6510288921) (lf 16980484317)) (node (lf 14966579355) (lf 1531963) (lf 14967062686) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855906) (lf 179227241021511) (lf 15638257833)) (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 129205167038635) (lf 15101206733) (lf 130857723297968)) (node (lf 972865490711134356) (lf 7084346957107568115856) (lf 6107586587) (lf 3350935)) (node (lf 6510092321) (lf 16980025517) (lf 1013431976714698912) (lf 3359023))) (node (node (node (lf 110512261177481) (lf 3506535) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774371) (lf 119311039013063) (lf 15906726059)) (node (lf 5704687637) (lf 11879686315) (lf 1744981) (lf 2056419)) (node (lf 119859250946194) (lf 12282388643) (lf 6241869909) (lf 3326223)) (node (lf 1335331) (lf 4228309023) (lf 1876069) (lf 3440955))) (node (node (node (lf 148437157003280) (lf 3391859) (lf 148437157003280) (lf 148437157003280)) (lf 57727112241161) (lf 1925339) (lf 15906726061)) (node (lf 1677910035) (lf 11879702695) (lf 972894631594852500) (lf 1007675)) (node (lf 2214846487) (lf 1396149973036711974) (lf 139103053717709) (lf 3244315)) (node (lf 29139809902627) (lf 175926222913568) (lf 1062975421309026468) (lf 3424585)))) (node (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 112713432342661) (lf 9076870068535266164902)) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 16040911023)) (node (lf 10330573015638421438472) (lf 11879702701) (lf 53332287234073) (lf 210014909087838)) (node (lf 8191210140627843104918) (lf 11585104749883086422042) (lf 12986944728738600517664) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 29138736029715) (lf 1736788) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430763) (lf 14027399313) (lf 129757943038128)) (node (lf 1269787) (lf 3557187619) (lf 16846135515) (lf 3482023)) (node (lf 53330676293649) (lf 1564735) (lf 6913040483) (lf 3424565))) (node (node (node (lf 900812294115631236) (lf 3228009) (lf 900812294115631236) (lf 900812294115631236)) (lf 100617059360931) (lf 128107668906121) (lf 1941613)) (node (lf 117110136283283) (lf 15906218149) (lf 12544182333624451366932) (lf 1859763)) (node (lf 6241345549) (lf 6863008549520194945170) (lf 6510321741) (lf 3391763)) (node (lf 6644097059) (lf 106115691372719) (lf 59930162274341) (lf 3408193))) (node (node (node (lf 11678236816) (lf 3539315) (lf 11678236816) (lf 11678236816)) (lf 10920940892388331929636) (lf 6241787981) (lf 15906676941)) (node (lf 3691175955) (lf 12819226795) (lf 6376022039) (lf 16980599003)) (node (lf 4228112411) (lf 11437260579116744491030) (lf 1135028616763703500) (lf 3522845)) (node (lf 55528894275619) (lf 106115624206496) (lf 61029808365607) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 55531042054213) (lf 13208364209366475784230)) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (lf 97318121824421) (lf 6241755149) (lf 139104127590605)) (node (lf 100615985504407) (lf 8781505959783715651750) (lf 1540282755513368598) (lf 1711436586065690716)) (node (lf 86441664369572614550798358) (lf 135801968320663) (lf 794719) (lf 3391779))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 125907840311429) (lf 57731273269289)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 58826892337187) (lf 53331750363153) (lf 16040960177)) (node (lf 119307817394327) (lf 11879686313) (lf 123159866671304) (lf 3162371)) (node (lf 35736342749209) (lf 16980123835) (lf 123709890961617) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3457381) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 99135754527527676485877828) (lf 7449960547)) (node (lf 3556974613) (lf 59926403964965) (lf 6107603027) (lf 811059)) (node (lf 10404369013426501148690) (lf 3959840803) (lf 14698569883) (lf 3178761)) (node (lf 106113677861009) (lf 4362592303) (lf 13060772241828668530722) (lf 3408183))) (node (node (node (lf 5167489029) (lf 3211631) (lf 5167489029) (lf 5167489029)) (lf 1035923583082487970) (lf 8560262142083443769480) (lf 68726792429613)) (node (lf 810731505810817156) (lf 3154468903) (lf 121510330785941) (lf 2056315)) (node (lf 1279039888104259596) (lf 1387137825643986964) (lf 8389369933) (lf 3277079)) (node (lf 11476967587) (lf 860289795624386718) (lf 13134568226422339960868) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 46734412128261) (lf 135805726941383)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128104984289447) (lf 14832771277) (lf 1957999)) (node (lf 100066162565266) (lf 35737416622121) (lf 5973385289) (lf 208915598770268)) (node (lf 14966595743) (lf 1107986125593821334) (lf 123710025195679) (lf 3211559))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 22541129293829) (lf 22541129293829)) (lf 125905692565637) (lf 1026937276964839556) (lf 128108608659657)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 10994736881380318601250) (lf 123709085556937) (lf 15906513073)) (node (lf 119307280490633) (lf 12953460905) (lf 6376104027) (lf 3252619)) (node (lf 6509830169) (lf 12953493677) (lf 1013431976714764496) (lf 3440941))) (node (node (node (lf 110512261111941) (lf 3408231) (lf 110512261111941) (lf 110512261111941)) (lf 10847144907794660253730) (lf 114912455614661) (lf 16040960235)) (node (lf 46732801155093) (lf 11068532859376786292772) (lf 14698586323) (lf 2023651)) (node (lf 102265185853586) (lf 12148170915) (lf 68725987057755) (lf 3244303)) (node (lf 864779649745617040) (lf 4228341807) (lf 15772475619) (lf 3522871))) (node (node (node (lf 112161729937549) (lf 3342703) (lf 112161729937549) (lf 112161729937549)) (lf 22542605918217) (lf 181426532859980) (lf 13429788191944845393964)) (node (lf 954862087250813060) (lf 7449600047) (lf 121510330671253) (lf 8389615675)) (node (lf 1279072873855746060) (lf 12148056213) (lf 123709890928845) (lf 3490073)) (node (lf 8338730055520019054755) (lf 175926223028256) (lf 1062977070778040516) (lf 3227975)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130211) (lf 11953940561512800755716) (lf 9076870068535266394278)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 8560081976655523119240) (lf 15906611405) (lf 1648378493627318318)) (node (lf 10330573015638421454868) (lf 35737416572945) (lf 5973286937) (lf 139105000063196)) (node (lf 12819095703) (lf 11585104751532957909034) (lf 1843297) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 40134925950981) (lf 40134925950981)) (lf 8412490009117514285188) (lf 1638599) (lf 128108608430249)) (node (node (lf 7748434236364146507923) (lf 1572928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167022243) (lf 14027432081) (lf 1071986469257216176)) (node (lf 972861642219094152) (lf 1466419) (lf 104576584825608357357961242) (lf 3416479)) (node (lf 35736342700049) (lf 105565599989932) (lf 1013431976446263456) (lf 3309873))) (node (node (node (lf 110512261243017) (lf 3539303) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 114912455598217) (lf 16040943843)) (node (lf 46732801122309) (lf 11879686309) (lf 48933972369477) (lf 2056403)) (node (lf 2214813717) (lf 12282388627) (lf 8389369947) (lf 3440913)) (node (lf 2617548835) (lf 106115691405495) (lf 57731139264581) (lf 3522875))) (node (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (lf 57727112224777) (lf 15705260236) (lf 139104127639781)) (node (lf 30238650343447) (lf 12819243183) (lf 990909030104334484) (lf 8255266875)) (node (lf 4228128799) (lf 1396149973036711958) (lf 1008927827197329612) (lf 3277083)) (node (lf 55528088969251) (lf 12953575601) (lf 1062977070777794724) (lf 3457353)))) (node (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 125908377215173) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 1712209) (lf 131407411994799)) (node (lf 88520954929301) (lf 106114751783081) (lf 123709622493385) (lf 210014909087806)) (node (lf 1318945) (lf 12819325099) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 44535120437257) (lf 15638012073)) (node (node (lf 3556941843) (lf 1835104) (lf 3556941843) (lf 3556941843)) (lf 1053944578930204834) (lf 15101206673) (lf 1007715)) (node (lf 2080595987) (lf 3557187603) (lf 14832853147) (lf 3514795)) (node (lf 87046201075363972919787536) (lf 35738356244535) (lf 7181475939) (lf 3473717))) (node (node (node (lf 900812294652502148) (lf 3391851) (lf 900812294652502148) (lf 900812294652502148)) (lf 127005338427555) (lf 8560262142083443769540) (lf 68726792478821)) (node (lf 99516071190661) (lf 8707655931444491223180) (lf 12544200348022960848916) (lf 1728691)) (node (lf 2214764557) (lf 1482805) (lf 8389402717) (lf 3490067)) (node (lf 3422904355) (lf 106115691372703) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 89464347790445215167578120) (lf 7315529805) (lf 15906676909)) (node (lf 3691241495) (lf 16040452267) (lf 6375923735) (lf 16980598971)) (node (lf 6375596059) (lf 105015642841255) (lf 1135030266232471756) (lf 3359007)) (node (lf 29140078370853) (lf 1613893) (lf 13208364209916567371846) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fae43f87ea94fb03ec08c4a7b80ae0a6a53cc0f10a091d2643f874894ef1b3453ac6810e2d04ae049801902560162539c36514e3246426d4a6f8a5613e2402c80508dd29b611e839294d7046c50283f494d30aec1d04a67823a29963dd836494c70ce41bc4a618ada152a52fc4a7089525b61c7838d060225b252ec38905120dc252dc37114b31b7c27a4a578d861b1c3868a558ee21782529c5c30b8a2362528c55909b5293e1df834107d623be477897e949b1b0426d4a4b86720d8a524c205148f0ce41b34a45847a0e3a511c4071445290e36484da94831c3440dc81b09b52866129893492ff03ec1bb49718866180a423c7070ee325fc423451d8a3a28623b7c9710edd1db6440876c8e871d0c3b8474d8e9a01d251fc7bb023928f624686bc947710cc2de85fe944b07bc1de8a24947313dc1ff8448946f1b5c2dc848d09e11e7e3ef87c913f91cf639e879e946b12a403a880d11061d2a519c25b071523ae36c86cd001602b4475838f06020e32518c8e705091e76440879c945f12542fa4a2d8c5a17c2515c3f311cf239c3ce4a298a9a1382400c80108dd289e0d683ee944b0a7c1cb4a238b7a177a510c5e30d8a137250fc40712bd28660d78a18943b088c2f84a1b8a36286601f811c942f033c26e4a15865e1af2509c1250525284631f86bc883b107400f849c941f094c1c54a0d884a17d2505c8390edd282636a85cb11b61c5a503c4230be52816473876c8e731ef43df87390e7a22344238a038e1a1afc2f04a01867624324f0c5c90c6227824ffc34b071d244e0e1891293fb091c1ba49fb8c4a091c13e41518dc20e84267819102a127e61238627050127ce2b689f2903f033c1b5423b912e207a11ac235001208ea4fbc1c7065a0ff24fac42509e127ce26784f693e3172420f862f0be527be11484290be527b633986b293d71a642e7861493d3041c03e49e7878a0fb24f2c8ff1399278e26784f093c3085c2f849df91da221a4eec32100f9276e33885cb0bdd276607084f493af0134210846493ab106427847fd86660c8c03e47298e521ff423749d386760d8a4e8c37706ea03f412582490e5d273e21c8637086d2736374870893970cec1b488ff0e112726440888c938f131428149c58892022422349c3819e146c1b286c909b927062de8600937f1bd41cb49bd8d861c82471c8e306c5260e45882051181206e44688179102205a39fc7bd0f821ce439f888d1036260a4ddc3cd06ed26e6348871c936f1b0c38549b5883e17ba4d9c5cd0be120563ff846e8ef71cfc3bd47378e6e205426e43db84260a4a1ecc3d907b522562c387208e8b1bd42c38745112a1c824d8c25707c20e22157c2cd05a6191415749af8db613ca4d6c4b90a4a16e24d5c92b110d26a62de85e2934f0a6c0f2829c934b0f5c1c649a384ae01f24d0c5bd12f1267e48c84dc933b085c14c499b8b9217ba3bcc88b0ef126661fa899792b20daa4cac67b0be1264e19386830d7926462d785b9031e073a4c7c3270539263624984910e2d262e12d829893131ba43338708930f134427a49858dde1c2a4c1c4df0d821c2a4c0c6cf0be1259e16989670e1125fe438888e92fb107c2f9497b84a60d541c7497991c6178a1edc3db00f925de4238871103125ae12b896b07ba25d6369839092e7094c1aa838892e320e4448496f85ee25b60c6807c92d70f741c44969863e095c14d477d8e861df24b3c88f0f6321c43d84965863e01f2421c88b1085258e14e829b03ca08e24b0c4cf09e5253636d85cd129a13d24afc4c509b925762b2870c8ee722143b947ad91161eb24adc0dd12950d861f5836112b3233c3ee49578a46036c09b49558972119a4a9c525117d254625c85b8929f148c45e494d81b600324a5c4d1016d211644088449293131426f4947865e1ad24a2c0e30a4604da4a1c32f0d7517f62fe871e8f2721ac3c94941923a0fc249fc92b105d24f6476879892770f3439047c58f8a225c3b4493980ea11bc3a688850ffd24de23a857a926b0e2c1c78197021524c649887c492670ffc27a49318e8a1f6c1f74837907220da497c59d111322244458830923b247444a4851910221423e7c7430f9d24b62ad81b50b3924ae44b889492530d2c1c649278dfe1b82492c5870b39248e44d87c991021f22490c89b10472204411491f8326152a48ec8970fb51f0e3a187c28f771eec445876a9237197438448738d961c2c4398897110d246647e87c0922f036c26884f2922b15943854913839201f2488c8730d951d5619781c107f9011603a80450e96220c3a3473580ea1cd43aa490f8abe1672486c1ff06c5242e1058362921307ac13449078cba1c32482c67f045a17c2481c20506c5240619d870d06ca23fe469888c91fb1cfc40d48fb86760d9247cc4c509b523de1f788f58fba23ce445888891e316f410082470bc21804420884d912e2132477c7db11db225c3e248eb801a099c056838e91d3001c005823691cf22043ef48e582de05a4032814302821cbe00280750e5622143a6472d800a1cbc39648e38f7e2386438884691bf0ce41b247e38e861f8a46ec88b1029236e2b5857308ed2366002846f0e5a21fc40048d78ae21c5a46ac4750af9234e39c87bc91a31bbc38448cf91161eea466c63504b60a6a465c5030d920dda464c5510b061672463c41f09e1) (q (ReplayFast.packedGroup 6 0x6840b44ad9879a2b625bcc7f511192dde26983510dc12dd6446881709c12dce446881709b12dc62e4890496df132426e4b6d8b7e2bfa1e0c69b0d7105ce1e0817307dd219e433869696d70d1c2e0878496d30bb4172827c96cf1bbc48a417382e60e625b2c2e50ffd2d8e2df85de96c31a442ff4b5f8d8a180a5aec8010b821cb25adc30f078e0fb25acc63316af1b8c2e882610c2d2d5618b8938968b2d141cb4b53879a1c7a18dc7b7063519b6336886388de218a5a8c317036e0fd259cc5c116712d3e01d811c969b06dc39d4b4b8b9a17d25a4c63908552d1e019820705092d161a4872c968719ec38b431386260a12522c28101e229125a0c0390356047259fc68108ed2cf625c85b496770f541e9874c967307dc2f04b37807206dc08e4b35836a0fba416c8050e521ccc3f38347105a105a240c4db09021372599c4c7028a155429b84c70a5e136a590c6f503062c820bbc17702f21c82598c89d0fee17fa597c6f506552cb620389a193420da2595c1bb16530f0c580891d07dd2c9e19d8ad0964b161c38e4b2391fa23e2590c3d10e4115fe20d857e963f106c31785ee963b04f42c0854a96370f0c4774b198bc6212c42487c311fa0d9c3648a16962f25641f64b1591f6233c3ee83c307dd2c4e1e18a26962307fc4cc4b0f878e0f2439d4b0d8b7a18942f04b0b90861fca584c84b0bc52c1e47085e0960b1a1c33b847696071f6c4958b018dea0f0c44a4aff8402178257ec38b071e065c57dc0ad02152be6473827c95ef0c041334af5884617ba579c71d15e324842804aef880e178a576c4a7094216223f7c73b0fde10d2575c24715d316f43014ae78c52101c5104ae58b022a22571c1930336152a430c86106cd16262c2858912712b8615285c50ebd2b7e189806105a52b763e3897e95b7132426d4ad986821bd44bf8ad78f92226c44a4ad592461c7a569c3b511612b460678364959f1924565c07510da1a5a530c649000b00143d382ac93971bd444a48ef86220fb243bc2a90ffd0f2e1e58876912f2314445c3b111612216150872e910700fc440c0fb02321da447689ba90ff23bc513487d8be617c4249842a90f70a944df474b80c2129c3a5487984020a1243bc34104860dd243ac6d709e521c61a982b30426094c0f786cf071e0e2c08383e100fa0144192829290cb0ce440a836510c3233c3e3485f8e06152a42ec5cb0dc10d6e1ad83590019214e02984bd013d12be20c84af0ade127241ec33d067e1cb222ec45d09e920e62df832a905b1704195414986b613440818149016d20ae36b84f4904f1b7c27b481586720dda30ec33906e9186630c86cf0c391e362c38a7e84231c9c396878d10021994108480b8dde272a3ecc6fd14c11cce3ec87328f531f643d447978fb21e5a237c82d08dd01d64168074800b20b400245c790fe171a404c87f10b91e4643f87908ecb21fc3b247ef90fe1fba403c88510291cae442872a8fd322143f4474191061d023f6c88310c91f9644187ec83c71f940f141878fca061a055c7e50155005e3f280168f471f943d147b38fca1eca3c3c8810f0d1fd644087f48f0b222c3c2478191161e023adc88b0eb51d4e44587528fa7222c3e9476190721d823abc8390ead1d2e41c874a900720e441347f990721fe23bfc8710efd1d76438875c8e9f21c43a7473190e21cc23fbc87110a51ed643887f68a6f225c29b42f1912e0bc23afc8970ebd1d6644b87588d9721e4365478b90f61b2a3c4c87d0d951e1e43b86ca8f0b21d4365464d90c219323c0c85f0c99171e41e85c68a6f20ac29b448b900e122a3bfc80909151d86405848a88df200c23742f18f6a0bc20f1c78b03c51d7e3c281e28ebb1e240f1475b8f0e078a0c3c781030d1d663bf818681571d8405547578ebe02aa3a9c75d0155023e3ab808e8e9f1d64047474b8eb6023a03ac75300e91d063a580748e771d3c03a40178e82005a398c73b002d001639880048e671ccc002443d8a2610f2478c62511e12a262888aca946f15bc51b4a838c7e2a0a530c4cf14c1275e29189d693630d4c4d849bb868226ea484c2fb12110bfe17f8a88959b29343854acb898a03ec28147518ea201d24e4c56513912b2619f833d04061cb2395c72b00092b1e0248292958b091c1404ac387321f5e3f287d68fa3225c3e8496f813225ba560c5cd03dd244636385e08657225c488431d86560c7403e483f800a171c39987d9107d2afe0818abd89a602da3ffc46f0d2e1ffc44288669577149425c85b0803f0144548813b0932007c0384a4394860d9255cc8ff06d52ade40d870a956b015c09d4ab38cfe17da558c1ed0dc12abe2c6858b12712ab611e829a887b166421e8500955701e403b83e6939303544e4486b8dd21c2a3a8c86b0ea12aa619c89fc954f19d435c4aa5803a17ca551c38d0716041c4d14aa1820a04c23dec6e90f792a7e35d86bd092e193c23b4a9d804a03b254dc3bd0d1e1c7a54cc491091e117a54bc3df07ba01f254aca570e720d8a453c20b03fe229a549c3391219259619689649523014404f4a8f88e62352546c4c50a0915fe31c85ee8af315fc238857893930d943dec7bd13921c2a545c5c90b961a82544c65905752a1e11485f0950b0acc0f74a838662015414d4a8186760da22c1c4cb0b06140253fc6e90e411c9e44187270009) (ReplayFast.packedGroup 6 0x82c1b44ccd89a2332c36f837099970854112800c982313d427983ff0a9a30442ef4cc989ea13cc248842c998f07c41b84cc5852a006c14d4a1986aa2862661c2210539283e1aa8a0e9983134405684f696bf2d7c2824cbf8cb20e82643c25b071d2b3628c833b159902d605a8c86959b033c2ac8acc997b076c1264cbb878e1a5438f4cb9809e32de114829c996b124c35e4851836a156c4284cb3898a32ba658c3cd1395326e0648c9a995f0324656c565156d324e6498898959b2b341b44cab913223cc3834ca989e6329e06e800c994b22344c44c9b8aca326a651c7c31501328626280c90aca327e3338a40993b1ba42c38c9499371ba4520485190a2167264cc65d0d792b5e07d83cd15ae3242647c357152e323c03e476f8ede045264bc64f0d4132562af81af125d324e479898899230d041e6837c991f04241c64c8d80ae0a72645c055053932261d583b1116a0f0c45b4c878322042a065c0cb006a0472155c80105561cea642c5cf0d32187a4efc34113fa277c3854c8386aa09841c7453780ba04e2284c135003204e20bec92b04761ba42c585370a1229fc0be8100959b1f0446988fd111a2b3258cc51b0c522c62640c295012a0a6263fc58712e931f62c38c7b836a25d6374855f125d0e264ba838898f31b0438e40ef8866144c2c380ef0d7e1b145794c7784ca1b8c1334c758d0e11da639c6810ce611da517c49b145d02be26980af0a95254628f8950949b29343834c7189ba1b142ef4b5d8b7e2d721c8c32d063e2a5c03e8107072131be082895694ab29544c44c338aae30ca613c36b06c602fc06886c3067a26dc39687090aae159c6134ba38dc62e8a3f3c7270fce1052636c107027131ae09d818b026d31a612d829b027604dc0c589dc98cf13cc27880b907fe25e41b54c658f221cea631c05708cd318605f836498bf07f43964c5d8c5a266a5b8c62d16e1316e197829498b31a642e7861698af040c0984a1d8b9219fc50e4089811202142d04c5596be14024d5c9ab0e3d314e19386b48dd71bac331870898a3067c1fe4c4f8ab214645384c4d8aca2df2625c0fb018e2192624c07900b5311e2c68a7e988b090c11f872e98870ca433f85ef0be21af4117848d0855310631380fb0a2e10cc62085050d921b141bc8baf975e180a620c829104a1f3c3fb83790d8e180a61fc539153d30f61bc8c3b8d92141249fc721127e167261cc283127a0dea61bc247078a1ba419c861d04da1f1c44988a1119e1c24385871f14fe215448684850d2214bc336426d86721f8c3e187cf04da0fb256ac61b0c2a08f43478ad50c392c2e2ef8b0b088d30c6376858318621c2a61ac6d109e930ce376870a84db0dd41368362986323cc4104c2f8fee2062616c0c7035a28fe51f836a98570dac1b180cb107930a63a6873b0e5620f405e8364922324441b14a71819e29c4449888d0f86205c5214a71819e26dc3858ad10d8229c2613c65f10012c662038b18984b1d3410181f5067e1caa611c99f06d530861e383c912712b261b58ac906c9294626280cf14a124be497870a940b0fbc502811a911322243854c1f8032009414c4c1d835e243a60dc65f139921464288830983326ac4e640a38146040260bc76502013056180819b07c9304e071822d178930463b8870e981f157c4354c0d939a0f1447b4bcd979a141a605c5bd172530263c4832b0f86204c443836909be17743864c07892210ba5f1c7cd0f92200c44d8be297c32f842f74c058dba0e32601c92b16492ff63788bfc980313142804bff8de62c925fec6f312712fee379889497f314045fbc6c50bfd2fd62e786e097e7038427a801d026d2fc62b684f297df10844ec4bed81f614544bf86c90a051476063851c97d71b142f24be9908216f442685fe97cf1af435982f90d412f9635e86b305f22a2a586c20516192f8e28186c111292f86014842a84df188c2de826e920710cc2ff48558672240a428c8dd09b514761b587bb0a3909be410882510861ed43fb85e3089209bc30140ef8bfe21544288803113614043608b2481d703ac00380ee97bf0de43e2811897bb156c5edc4c509b614045ecc8dd104125de4bb84d89633033c58c4bd7831e16525eac32b0f712f4e2e6821d12f92f461a78a18979f06bc08b4bcd900621525e2c37114b60d441a78bc49797172430d4a3194620fd25e4c6df09e5265631d8994978f148c27a4bc5885200325e1c78711192f060d483ee96cf24641b2481b8192159440d8b66977f12c424e4bbd841e0d9a5ddc97f17062a224eec33113b92ee601a872e976f0ce41e283769387233c46e89c2976b0d2c1c549a586a6269258cc20516321b1c362899f06cd2c661028b18976712e42344bb1848e27f43028baf8fee1f2a5d6c4f109e62eae013842c975307b41324ba78066031408e4ba58d861c7a5d1ca9707160e3413189e896db19845b64ba18996133446c42b7856e07ba5cfc35506ae00325cec0f901ea1cba1a1c343068a1caa5cdc6c90a012e6620f85f3172f1b6c27a4b958eda20ca5c9cb8f0cce2384447870896eb03242b28b7516cd2e4647f8984971f199c57f4b8d860609925c5c5df0d8a13625c4c5cd1209286e06481ad14352e1e2638553170b2dcc3854b8390061f324afc51112bd2e061a5837096ff0d441a7800c96fb144447c4b7b8282))) (q (q (ReplayFast.packedGroup 6 0xeac4624deb9bba22fc45b81b51152142c2c3894112ea23124a0cc89076a0eac45588b5062225045804de980ee06340988de7803601726f2c0d901be00326f1ca35118937863b885e69bbb373445b8ddd0a46377e21b825b0dc618d430d86dd071e335c0948daa9bbb22fc6edc50b1bb3161c6e14dd78dd22ada611c205080e308a473c7ff16b6239c5b44dd59a561ffc38e4dd387da1f6c3ee892b119e26f44864dcd8a1622c445f88b71152161c0da8dc312ea148c46288bb1b9a22ac1d68dd1916a373e1e18b0396062cd26e6c587036a0c440ff83f513321f6c3ee87e101a224ac4678837121a16844de883d094e2c3a6e1c8b1117a13146e14b1186222c426e5c371044a33226e4c25b0696174410a82fc97eb1bec5fa4db18ba236c26e3c01b0052118a6cac00b1b29371622489c50081370e06a88509b83009c2f94dad84b636b45cf838e93b310a44ec439184b60e426dfc3330d7907060e381c1024e01f413183889a872e7c6a1800c9b7b10a411785f49b77071c0e0807c9b7313d46dbc01d1991314e31a8c528d0b22ac342867508ed36d633e867108ed36ce1148217001936ae4ee88cc87b70e3c1c48dab173d0c96673832507b60032507ca0f0716003436f8c1f084213d2345c6b3013b027435a46798bea1a2c33c84770ad2278a6d8c2610c352676129899c9173143428988b8808f011c09d4daf80a601f26d6c04b04b60e241c78da3183e25bc0984dab8096142409b896f004a0a4a6d4cb7310d5369e60d8b64939f187c4e786169b4b19dc2fa4da384b633145cf4da189e6114427b4d9f8be6367621284769b37109434585f69b330ccc25e8a9e9b2f02b40734d9584c224d26c9c42109f1364634084b10d65363e31785c9136a2c14267856d118d363648c8cec960f1efc32e8b069b1703c46c4c23d077a0e226c3c1e504c933b628d8cec9b0b19143364443888617826c1c5c90cfe26d26c0c3ff09f135fe1d688aa9afb13c401384f29af715b42ba8476975713c4279898d175535e604b809d053535de2a186e08f7b1ef41b14d198b9e1c0468c4d758df61bf423b4a45948a046223ec59d08fa16825f1c58717c535ce20084d89ae304841494cc78c3e18842dd8cc70bc135be21985009387270c44c4d6d88fa24e26b5c0b5071134de69b836a98cb31941284d69843a08c46b3c4d100193596262858710a132ce2888cb28f7704643dd8a489ac707ac1324d61955e1c726afc0f10a0d3576348866c9ab704141c74d5983fe0daa6abc0430e921cea22cc4f709e617ac014845908593556123837a9a7b0d0469e4d53840a0a026a8c339078a0dd26a7c63b044e316a47ac9e711ea27326a6c7d30f8d238e10288e31619352e66b8ce300f935261f688f51311351e4ac88de962f2c5c1b54d458dc6350e130838a9a831eec08b47278e4e1d1a506c0cf11490d6612a83588437086c3458a0c9a7f031c0d6899894bf00f452f4d3d879a0dd269dc8cf11e626dc1b2493788e624da69cc3f507de0dac1b18317161e34de068883c9a6b1eec1b54d33819e136a698c587127d29be27b8a6f1a2718e46894d2f841220f2652c8d31949259e333820112cd34b618286b89a571c84177871c9a5306e401c811a9a4f01d44364d258f8223f45be4b498bea17c42488b489a3f199c1058d1e9a47199c374870c9a4319c42f84d1f8dde2a0447f870c9a3b1f0c6154ab78aca13142878ab685fb335c1c581ef05fa0f9268dc20303ea1cb23e2c7c506ed2a164de89fc86b30d642e88213150921e631488789a330ad433a86990cb5345e2ad80d5098a14345394d158e0219541d04d138db617ba688c9b5083e148c5cb4c698ada1c5a2e9c05102610ade2e982b6946b1564374870b110e24ac592850d047613142c3888d102e13644488837087a225417789c7030216742cc808d08f628d20bec4cb02f92cce31a8c688df31be45994ad78dea2b5a50ec62d14392f460058bd08e9706cc3a54a518a3229425c3c6ed170d2b861a38ae091d7001c4754ce7864a339a511c623144532e631e8cb8945b172451642b786b20ada58fc5c9163d15fe33e857e98bb19ec62e414981b60522687c525176534360f5826690c30ce4067886106f1342e29c8594985f16f426284330a1e101c3018c2f09b934262878433098a16f431184070bc62104424823b0ff223f4282844909ba03c401680b9026d341e367887c9a0b037c11283709a0704d4680c09300b904360cb810c99ff107c27a49df81f614545e74931926218721dfc6ef077e277a620c247188133f632e870e99f700f401b872e99f323fc3874cf78ad215bc23b4cf58816083c2f14a658a2e299408b4cf38b7a188c2f04bf7847621345fb850499e3230c677c25b0dc62f2a563c32d158d33b60678ceb880e1372674c3d706a60e2a673c221158d2f2e3188bca99cb01ec4b58ce5000e042a672c07900b625a2640cc8100b60a62671c35304ae0f841c54049865a012414e4ae98c462ba250cc00b1431338611d850095df188c2de8aee99bf129c2d049718c4616f44b84cdd81ca2e0266dc4030816236266cc587112a1b042804cd7871e065c1c54cd58dd21c72669c3410b7a092415281fb0c061d6e3ad884e8f17200c3c54cd1898a15940648a40975f200c424437d975e0df25c5c70d111a205c4228b8a999f) (ReplayFast.packedGroup 6 0x21aa137c33b04dd31fe2e5865a979b08ac10c8bad9ace3322496c50d1259160e11d8d5f0b05272e2678bac926f25c42898433179924be1f787db0fba24ac46789bd06c520ae25e84668ee722fc3b988b68f4b0a7c0f747738ee606a446188a90f4a31fc49788c5105622d41e18d89139520ae1a580e3125e23141b885870dc60ea445581b50abe0c446c783f1077a0e341c5810504c60984006802909f22e5c4158937057605426c7c7db0fba1f8449588f3106e335438789890b3e1a3c32e88c1093e18b43594c7f8b0e0d2c37188bd036a156c2868dee8f4b22a445881b518fe23143d28a4298ff303c630c89317fb1f8c3e18c608f4b161c45881b517fa1f744678395184a1e946bf490d8b0e22c444a89bd0de21bcc1b18801130611f46c7851311751e963d288cf0f5a0c440ff8dd3121a0f1c587833d00c20aba3b9c773117d318660b8c259bf20cfc6304c1796b637ec1f78dfd07e91dce3b988b6978311f446489388ee71dcc6e849a98462087409a810500191dce6f987730172038c45488b1036a370c462855f181e34ec44987dd0f860fd45ad8bc118491dce6f985f9035210e44548587135223143b983a9115606d42af8c7f0a2622ec7068989182e1c3a706c88d1122211441b859f093e2f744608d398b7a18945c74bdd883e18e422f477391520e541b98111116206d43b98c0f1176224c3f187c31a7207c45ee8982982f197460b88c0935306a445483951be6135408883ab036a2ff43ee87e1119e210c41b89a89be737cc6f188bc9be737cc4548e09925e22c26f9c35f1bbb22f42c38b9a9bb704d4049896c984b0dac1b283171849370e45880b9162235fa6c4c8991a2323cc60747738a261dca60bc6391a2126a645e89a90c4e189445d8c17118126a645e88b106e626a428988bb182e23044c185bd161a0dac1b185e3017e034419e84830fcd305e20f89f309ea2c1468949a9836a161c3b9859d1176153427c83ff083e23044c189a897fb380c6bf4bdd8c722e625cdc50d1b852ab63c387d4947316f44604381820e015c4ee829b053a0e0c1c08dc7097a2a8a4d8c0d517b91e3e5808433113e200c60041a9835222fa394c72b0f1e09322c1c92b0e5106a645b858306962ca46f981a8928328d445e41a98b062ca46ee81a8927f37941b84747991223120d4c50b0352253c2c3892d105e24ac58088b50756378a0d4c8c30696142c45d85270b0e10cc0718371044e332c460894b0c4604f407786910d2a06a446283ab191222d44e586f51142227c3eb880317360e620d4c55f0351160e2c188b68e5308ec42685010d821b143908d890c05160e594826b1bba142c6ed88b11186253c45d858301e2061e21985870a0e208c44d81868b07161c2858941117a3774461894f11762ca42858373022202a403988b4815306d42c384330dea0f0c580833b127e228444f889d0aba15443f187d7100620dc3fb83f10732141c2808cdf0282029c362874680e706d42c3843306e604441a989b10152228444f889d0fc61f0c3fc8803106e1fdc28385830a02337c2ce85a108fa1b2436284cd0a9a127c03983f10792305a039c43304d60dcc08883090e8e01cc0b8807d00a228e434786910e5128e621980ef0c0e1884556474782021d8c3b388070ea21a441708606815326c41a98587086609ac1b98111030e1d1c1de83c9078e25cc1c4838d047a1b3c05487670ea201fc66f807d105e0524426800d15d223041148994815310cc0518101015213342808829104a1f0c3fb836915d207c44ca88c08e8f06d42c3843306e61c844de872319b21afc37886f30d1e1a54414882504761f8c3e187b50fee20bc1f88cdf0b3a168423e83090a9a127c394c46f0e521edc3ca874706322ff43018a39049a02e40fc836897fb188431186b70cf6230251cc3730c0608f4126838f00021b440208a38830f06d42c384330a0e20a411d882f1192337c2ce847d030e0f245fe41878f861f8c39089bd0e460fc4378869508de24e440087b7030e04fc18c815b06d207e4104872c8ee706d42c384330ee6228444f87e3100620dc1f78bc10a0e140466f8e088ee706d42c384331c1a141c2c1850119b21b0426683c9078e2c9408086910ec61d9c3b988070ea2051c2ae806308fa05ac3be883a9c1b06d42c3882904761f8c41783ef1782232466f847d17fb0f1c49c8bfd0d222c926edc4d51bb5268e4d183889c17094c0064b29965222da6e6c0b9156d2bde57b89fe92ef16f420389770bc52ca645f88a91b9a142c4978b28928331ec462492f836a2502428c0b910a109be5ea89d2837b101c13741a98dd2161c435892f186222440d481bd106e24e42508598965331f44624a43965222d2418c55b01aa290c41889249487233c46e8a429ba70c446e94d0d85f63432704c4cd182f305c5874e07862a0fd2702c67b0c7217c26f8c6e304b627fc082834b1be1273e18289ce9c070c441fa4e018ab6035447c4dff8b0e096c37188950e3a0ef4347838b0dba273a66fc1b319bd37f618b8b0e9bf7068c0d8873a9bf3346c69b4bc187922f02600c587180137de19f81009a6f34dc1b14df5892237aa641c6e3190537ae62e867b085600a45164ddd8dc637741a58deb04b627fc6f9c105024637c666583709bdf1674417823b1256271c58080f1116a0e341de878d1bdb)) (q (ReplayFast.packedGroup 6 0xeac2fa8b49085629dc25a89ff071a30542da49558c7e2552708c8bb171314944d4c0570c7e12e421c84668703089c1b88de50b9a0e023b0c627115112b61a588bb0c721d8445586e90bf2221c449889112561f8c38f8cbb0d2212b2408c9a906e11d861168b89127d12b663d856514fe156c45d84b90a4a1ba42cb831107e205dc39a8811095a10e4557845f0cd601a41ff87609ae7159463d8d729c1f1c24446884514462302401c89f10063836262850f1add382633d8a09132937fe1c58cd713ba01f418286ba9ae71314557850f1ae530be3118c2e9bfb332c4544df98972149422f4aff8b7a189457f4df3954601440e4813a8883110426f4a338dc628ca6d2c019004e2eca2adc55b117d32ae0db874c936708744d9455b87d213542ad49bd8dd21aec35e868f0cba32ac38f4921924226f26b2c0cd1b4934c633f86bc915f184435b455b9bc622fc45783ab1bf206ec28c855b191234c2457cdf91be622bc28c80c91ac937e607f88a485d70bac3004df58d1e1ada692cd2506cd37ce41988b69bdf234c4468c0e8113022408d4dcb903e234c4468dee91ef159447b4dc3847a00b414b4da5806604726b4cb431bea31726a3c31103fe265c1f54d2f95a234bc40f4833917e22f42ad8832994b104c50b4bf1867e351a419c0ff114a22fc45e851903762fc440b883312492fc60678b7c977b190c4004b9b8eea051a5b3c66719f12ca620f89f1160735a427a4b0181c22532061c0c316ce2dba4e8c6671819272637483c511da24ac2fe881509fa29fa207c40f01a6137a4cfc34313a1251637489c88bfb0ce41e288ed12560cac2fe8d5092630d4406c8370925b2a1c21547238b96369207fc0ff117d1bce652890a8de3133c5f840ff81fe22da0dac227178903fe07f8073165103fe496826d00e603fc45983c5075622d42c381b5076a1bd41a08b011156228444f87e30f9e1f5c41b83f1137e0e641848315061a0aa40a08bc10a2622ec02b89450c7e03c414d823d1921075e1b882271b9503fe4588b9b078a161c0da8b03166a24c43ed87dd11da24ac3bc88cf176e225439180fd01fe1bc437982ed125e237c0eb80d10e561cb43a687751002051c2ae806302d51f861e28dc301fe161c0da8b3512621f6c3f0892b106e22543918cdf0de20bb45e040d781ae104c4cf8bbc9a8f030c6a34bbd81ae2ef2698c8b50dea34c25b7c0c316dd31ae635810f026d2ec62198bb09bdf1594435426d84da22fa44ec89f113a352e40187f718ab144c313843318a934461ff865d0bcd09b613688b6935710dc30c43bf8dd20f141df870b0d2e26aa136c07304da2ca645988c5078a2ca2136c8a904da3822252c6970ffe21bc2528734965306d4688490d8ada3672136c07304da22a445988c50b0e352a136c8a9165224b403988b3078a0d7c0da826d07de24c441d88a10fba091c46788c3184a24324e4c3391391377621185f69b872f8c40a4adb81862b6a688c3ef1a221f72491c6f51a7a248c3904d4b878a09b44508a7e9a8f1324539492d925a22da4e0c24713811ede1238d3c863301d43db8318925b2e6c1e288bd166a1f8441b85871259218e6a383ee8cdf218c3374d0582b6136263dc31703620fca5d6c0d511bd23de47b886a973701cc4594b8d8dfa367427b4a85804610b2507c3111a91273e3f188ee9317230c4b7c6271175255e30d861503ca2e32428c68f047a18623b9c2430ffd1d76476892b150918de118821d00191676664802909e9074e105836a83530d2c2ce80a910a101ce45b807306961dcc0d48637009601442ce81d30dc6096c4ff8d4b020a3724006459d80ae012c0718371042a089c5d641d38ee618dc0288073069606a43ae86d10b3a036408280b7026a06240e9459d8b3a22fa3aec7730c6e0144039834b03521d7406c88b9820a25b409a475d8ee618dc03988bf00ae0144025834b1172230c3ae800d04a6352a31bc07306961dcc0d480a90c6e214607183711a0a0854006463783521dcc03988bf015216761cf85870696332c45e8371098a21421cfc50d11790e06113863b06e2037c43e418785fa0e7c0f740a981b2041409b4073917e22dc03987730352231437480a91b1237fa054c8c50872161c0da8c0f0abe31ec4488513106e22ec2cf8057093e18fc2334073916e06a43b980730dc6096c45883db020a161c0da8b9b0152144c45d80570c6e283c4c5829b077a07c4184896f07e204ec3ed87dd017224ac46789bd06d102a62c386e304b60f6c08280f1015220bc2ce854d030e0e2c6a186df1af9061e2ce854d0dc6096c1ed81071b560144090807d135e273a054c587047624ac28186c11bfd01ce3b981a907021b4421c88b11186161c5cd8073117602a4082810700ae370a054c05712ae2fcc09c800d12e6063441581d280e709ac1b981110a2602a40c380731169370e31f89dd13ae370a6ecc41f0c7a11923c7c21705250e060d487730f1e015c6ee8439036a376408281071bde22d41e18b0111421f8c1f883090c7e0e026f7cce300fa20ae31f882a9bb3015c4bd813712ae374e070800c87030e046e1c9a700192e6e5cd88bc8f1f1dcc1b9811111621e3c6e188c3117622d428980a89b8709ac46188bb0a26061c039c0f100e51e3e45c8dd88ebb22ec45e878f11691b2e3ae86ca9b1f15946afcbfd1126) (ReplayFast.packedGroup 6 0x1fd45c484070702230227dc6e9122a224c3f184fb182d181e1d488aa8147131465680a30a0513ee3748915111a205c443884d0aca13142ad83c9078a1c6c6fc850b09f6143c45d84b91472117c1ff84df0182034c39685c50482181a51cc6210c7228e42ff4df98eca2454443884d047613144528cad0fea030406980a307fe1cb454685c5048210cc30088bb0c4237e2714c6e304b60e4a700c8b111522c444554c878dc6321a6efc54d16f91f163e28e20974b23b44958ba512fd2f360ba81770d860dda584c3410dea2c2469e422d845a2f32059c28b01650836062820c92ef188c4bb4dad8dc636b26cac50d1c0130062868c0098631b8c6ca42c78c460b1a059c25b01650836205820c85fb0d5417e454f8a9e30c26d8c5251bbd248e1e68922936314344d84d438dc6350a6d6c6311b59030e19f80c2938318944e043918dc60e426cac3551b292fbe2918bee905701544154d4586aa35126c1c62d1b05174e0e385d28437173410d4a858dc636c224ac4951509358e17d8d629c4f1b1426f4ad395a622aa712c6e31185388e0d883f480271f0c3be8d3706ca059c009883c9c4306b40648116927f0ef41e183c5116a22cc1a686e3071a0e2c08282610c6e24fa70fc3a9116938762628caf8dd232ba4e1c71f07fe270a697c0d5143f143c46f8919143d32ae37486eb100e200469787b911a624ac3ef8cbb07de069c6554ad186722b4270dc50f143d09363c8824c9c2b1314195480f901e12aa6ffc7c7119e2eb26ebc0d506d5369e4438893047624ac3f18e0d19761c7c1f78691036e2aba536ca6d0c0d361637487bd0e161b1c44688450bc53416557850298731fec450844909fe29fa465c6e90f0a21cc3c387dd1132158444683ed1b4e1c7a3a3c0fb007e0c4447788f518721d1c3ed866b0cc6090c476823b155e232a5a6c65d13992cf60d38b4c96130e5c0ed824e850700fc1414aeb8dd20e5c6c289cc8ebb0f143ed88ed109a1d746aa84ff15d51d1e0db803b14d50a4606a8dd6809f013c371825b150637fa027c0c90e0a1d1c25c88a90c7e384c17b834b022213540278371044a02cc5418dff0d9a10e4584851108c600b414886bb0d7a195c347871500f60c144d181cf01e22cf408a85810ed224ac39240b384ae0a1c32b404f9c26230446185bd01920eac45a87050e8e135425c863f05ee0ed4455834b02220dbc645807b009e03a405080ad01661b3421c84c50cae2c24231828d0712066c0c68b3d0a9a15cc2b5871516fa11dc3598813103a1904347892b06561df4392834702de162c6824b09931a10ba32bc6bb0d7a19cc350404f804e013a059c077097202b4059838d12da066c59e85730ad61c4c38a84770dc2195c359404f897218fc0278e14841b01941068035002e2c2270cc0190525385e1a582271b9a0dc2645c63f13ba322c12b8294991718fc4ee8c8b00f9385621c8462983f307c6404e13844e3822163c4070b7a1f4c42182c7072d37de12d86350dc6307c5cf838f19ae04846d54df184c609844898237003604ea6f4c7170b6a1bf42ca4d0580ca01a446c4103922604ec09a8051020601f2638c5df18e21b1c3628d0507310b1e51182c70bc52ba64c48667111a2114511492d80a204ea3c9c04b00191d9e36686cf0c7619ec60a898d125908ae2de8433098a0dcc426892b065608ac5748cbb067a1d9c3c9824c8e331afc42687190b053726461843b0c42188c460867b182a2824543842b08e612d45f34c158c7619ec50485ee8e6f16342c584c5100e2abc3b189c501461cdc3f9422b898a0dcc11d858306562a342c68df6830f230c45d81870dc60d2c5c2837104c6356c31b418781b218dc0c34219845608640064b858a4a244c09a813b020e36ba0c3c0d901be1b8c1a58de51a8609842e8818696c301740984ae788762b9c21b8cf107d2230c46086e3080e2d844628df1075637246f24b618a1e131437487f495cf10ec1a583e916c22b9c46188c50dc62e141d583710c6e04144ff8c1507192e162e486e3069603646f2863704c20eac17e4ae796c222a446088c5076a22ac10083110c52101c262850f170a178c5b685e70d8e1afc33483ab116a2b9c409881d0fa224ac3f189bf0e3e1c8463d82e9155d2b9e31484070bc62b9c26c80d3018215545ae4c159bd2098c1f24b85909621243f188fd07e213740b084d896c32d8446186e30dd210ec1a5855b1b9a0dc431b810513fe0e346f48263122601f40988097012a159431689bc96c31ba44608407098a143c3fac5651709128e0d884a285ef1bd41d588b485e716bc2db85730ad6244c23b8c730d361bec35c82f505ee0bcc1c586cf0cb51c6638c85fe89470c541f8412d9182101c31185bd098a143c219812d06e207c42f189771082158c2aa884d16c2201a096c50f0172379450f8c2f03aa204c126892b1975023e2ad867b141210ec26a83e9011e037c06c812d0c6e17d45a4842b08e212d42d785b903861652047c34b076a22ac45483110ec210ec1d58371116a07c431b82310142041404786f500c5023e1f487990fb60fc40cf8131005a017413f807900ee08f41f2838880c710cc28784c506e608ec49585830a0a1c7c65d858b0b1a040434887630ece1d9440387511bf6018c2518401007a27143fa808e825b19ec504834b01be0364091812d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x197c3f88447138a201c40741bd914a005445883e901fe22f44548205037a18942de85f9045a23146eb87bf0e7a23842f183ff080e22ec00a88b107d2229407f88bd097210e42628461005a0a1418888ab049a0eb445a424d8dea09ba116c0151162363c45e41bd8c4a16f42858525117610cc20384c5037a178c4bb8e0d108221242c5858d109a1fe44b885ff088e271412286911ad908666ce84f083bb09bc2618c668353093440041a38dd2068c435854d139a199460d8989067616f461988010f2206a44208cf503ba07f41088ba102862b0c3c441dd90821ee454085e3017236020d4c7d1109a24ac1cb8971197632f20d1c33b0b7a221c44687d1109a24ac1958845072e25c465d84cd19ea076c3944177840a1ba45fe889311422734619871f0cca306c473404781c2011a0b9c6e90a9a3184385416d8dd22ff4425889311422c3460d8c2714fe32ec33288d3155e1f7c63d40df8e020e82039c5cb0ce226d200ac35f002a0fa445288bd01c603fc290807301522312039c8a506be005445e83e900e622cc07f8521078a038c06f88a9036a0fa407f852101c622a466684f30a9a1ba4460808102761c2c0cf85ab110e224c49587e30e3e0fc43478309137a1ae43108635118619742de8c1081bf22941af8015117a038c37483e900e622cc07f8521078a037c4608bc5182618dc45584d1122e23bc27a854d0fb61f7420f85eb11da24ac479871f136e1a3c4fe8375118608f44d540df80e60fa4452835f002a22f407188b301fe14841e28a0f1156037c461816d0dbe134410c837082db1ba41e284f30a9a15a42b7870b08ee221c44986411a321f443f188b516b631ec1a083bf02e6349a06fc6e9078a18943ae8b5b13ce0fbc18b819f026a03c46aa87c70f9223cc44d8c1b0e121c2c53f81770cca14bc49c408180ae012c664407386be00541f48081114a22f445481a90a4201ca040c35f002a020445288bd118a038c1f480ff0a4202a62b886f110ea028e6398716810309ac1af801507d2037c45288bd04da0d2c07183711c4a028c29080a911560c440f888c31c4a1ba413588c11be2199c4c489670716221c44983bd12561f8c3d9871f14fe0fc416782e90c9216340408aca81bf1ba4135834b06be00541f488a501fe22f4071852106e207c40b686d109ea13cc1ff80290a9a061c06f88c0830f18942de85e30ee21c2a0b6c34b01c60dc429080a3115605b446080a98c6e04146ed80a882db189460540a38696038c1b88521045a08640518b8481bf18dc20f81051a0602a2051c0791171023e06f823106e1018e03a8795098a093c0ee8786808702dc368896c802b22c4021806311660054462808f075622d41a083b511560bdc051812d0fb6128c1f783ed03460c3439a807510de1e540b688a10f9e1f5c584416d8e3e1a5c3248647137e1314556412d868223b43e8892b1a7a26fc38f82ed0c922c2434b879710dd028e1a08b1b0fb61f7447687d112561de44dd8d3d079626fc1cc871f0e42060c11f86490286051434b87ff10d221bc2b180690e5a1cd406981b102dd023e2ad83ab116a0d041da88ab05ee22942fc808f1152384c5c488c1117616f41638623080e1f741f684c50656210451182cb0bc5023e1a0879f1635005600a88b500c622cc021808f06821ba447b8915034606c4443889311da1f4449587e31a7a26fc38f89e705c22b3a047c0631166010c047401580c622cc0218395014617e437488f70aca24540d181b1110e224c446892b0fc61df440b871f13ce0b943a880750e9a1ddc436869708da191c2628873068a0d0c0a380d309be00540b640a39186023e37488f70aca24540d181b1110e2234476892b102e1c7c3908cbb0d221d34262899f081e2aba031c8a51162010c05188b50702061c56988c30dea22941a583730ab61354031826b1c22384c6e4808f10061c82047c8c1080e10cc28784c50dea22942c6808f0fb61f743e8823b125623744218c71151a32ec26c84850cc21cda047c3ed07de128c1868dfb0e9a1e4409640638dea22941a5855b115223bc3ed892b0e42160403188bb097214941794063915223bc3ee87db06221bd4452808f0ec223040318349058d0e061a5855b07d217e43718ae7117618cc292838113fe0e2c66b810507ca0c145ab8de5001a01341b8802917650e0613082631bca2e120c3c8c5014622d437a88b10086230c452834b0ab623dc48a83810362221c449888d115224ac3f18817108a1c7c3908cbb0d2235cc55784ad118216f4312840d02bf19942ef40a3916237b445288b10ab6010c26a83e902be0f8c1f08913014617e45738187117618cc2928daf170a2ecc06f842f08e212442ca8aba8147010c45888a50ab61ba4051415f8dd20d2c2ad83e90c0e028c2fc8a3315ce22a40c383111a922302051c607069624541c08893139e22a2021c8b1077a0f0c45a88a5078a22cc303834d19122314374891511261f8c3d987a3014628cc49f86e3115223041c58c170622199c4b38201047a1d241fa8adf00ca057c13d8ab70085028e1e188b5078a22cc4528c89118a1ba448a888d108a205c44987e3110e08ec2b28607069a13142ad83c9118610e41c088a9182e0c4469c84fb0eca0fd44608e0d0146067c45d850b097218e422f83ff09be02e44084381898a38442878e1109aa) (q (ReplayFast.packedGroup 6 0x1ee446985570ace23b449587df111a18745db8a7f0e3e0fbc60d82ed030604ce0d88938811723040b581011176231400a88b1114a0fa407f837301861ba431184330266155c2b381771836309c3dc88d312561f7c53f8cbb07da0fbc0458aae83c3038427c416b91760ef408083c3116a22941e288b306a628cc4618433002a22c446283e901fe010429081e102d6153448b817d01c200344b981210c7626720bec5211be61b44279416b878e0f241e283c310d61ef44438893067a0cfc3f187c30efa0dac69b80d10eea2c3c6fd872b07ea1d8c041817d028e05aa0f0c8bb077a04041e188b5114a0f1445983531466230c2198015116223141f480ff0082148446085bd0c4604cc2a685570ace05dc60d8c2100fe2a8c3688c6682ef188c2de88871126223442687c3108a17fc69b8bbd19e504ce4358d850f7a221c201840b067a0cfc52b883d0e56197c400876302f904064628015116222a4080813302db1ba45fe8893114227343858c330e3e12143218801184a234c3ef88ef0cd904ce08088a9118a22ec3148015116205b40bb4101802a22c446288a917fa224c4e6865d03c2159c2ab88a5008204cc1f480ff0a42153448b85d511760f1445983c7079210dc13e88c3131608ac2e1810084fb17243168a2d0bde2a14127c029001908ae00a88b1118a22a45fe8893139a215c0f085670aae04cc2ea88bb078e0f24461898b086617fc34881018cda0c4408041e1802a22a44588d5f118904ce00a88a91176231445888c11abe18a41e383c917fa155c2b3889318362d54080cc33127200f40d88a308083005445883e9114a03fc45e80410266231433d8a09020207c470485f5145a22a41ff88c303fe080c45583ad116a0f0c37a833b01aa23ec3dc87c10f861f4447e8399028a050c0f0878909be158c52941e1898a22f2080c133118a010445e801511620fa445280ff0cf628246eb87b90f8224ac47e81010a4a18e425c85ef0d7a1acc1ff82f90d1e244c4d685b70a9a160406a8c7909bd040609988c500820fa445280ff0cf62824080863b1c1230545438767085611cc25a86bd17ce0a1c21b8bca8203005445888a507d203fc45e8133118a375c3dc88ed008219ec50488a9045604044598aa9118618b45168d690d9a10dc4ab4101845622ec00a88b1117a04cc4628dd70f7208ec3e880410cf617541b9824f0d8e1afc13e854d0e2e1bec37e86ff08ee22d423c8399072e143c299864b03c220043b285c71c1a10cc2c68a8d0286040213ec8bb117a1b143e088fd0f7208ec2878bf109b20ffc200840918ba230c706858b14a5093e00a88b1117a04cc46280410cf6093c2a687170dfe22d4136c4c50499093e45d8015116222f46eb87c111fa08b6262850f01aa136a115c8bb002a22c445e8133118a375c3df873d0f8223f402083c3116a0eb437f88ab1ad22d0c18888c31316153406a828504fa00dc01e8241161e1cb4264844115b504ce452801511620fa407f88bd008204cc0de86390a4a2514459822d1152015c4aa899d001a04146d68438837b18e402684231a1d04ce00a88b1117a0a4445d412584121bac165880107da20f43c287dc80c71c6c2ff404187d2229407f8041118604cc454863500c6049429284b9037a1acc35d8c7313ba15ac0e189ac824b005445888bd114a0fa407f8041026622a406188b304562302061c8c30c6a38946fb8db104b62ccc12783da80c722f402088c3026622a431a88c1002a22c41f488a501fe231409288b3078a0ce413681f1041622ac19380630cba176c16385dd1176030c02b84b912aa22bc14b406386720f1437489cd11ea3034443888d011623b4495861d179a0b8403142c7917a230402088c5114a005445883e901fe04cc454812511660f1419c8407098a143c5c388ca81870054458820f0dd2142c0618b87098a232c2ed85d916ba15845c54125918637dc6d88b3300ae0492136c6e9078a0ce452587bd0f72234c2a9856111da24ac3ef888d0c3a1c7c4f38c1b05c21ffa092c8c31c4a37dc12d826d166604941ed426d918618d46fb8db1166604d4127c04b020a10dc542800c8267010446188c1117a005445883e9114a03fc102822d118a375c46987df026622ec29284b90c6606f43598c730d0615ac45589ad033e380a0dec6990d3a244c46d85b88267230400a88b1117a08146eb87c111fa035470d40419182005445883e9114a03fc2fc85bd037a093c4628041116609b416380570c7e12e45d9899307fe22ac1058a4b0f721efc47688e1176e1794078865d0d662f9c239869b085e244c6d28132858f0054458822b117909be23b86fb0e2d09b61f480ff117a1494115cd2f117501061f488a501fe093c46288c1037a17e45c48041114a06f413585f9002a22f445883e901fe22ec6e484071a12143c219822b041e07f43f888131b8a2dbc3934041914a06f413585bd0bf2005445e88b107d203fc285852511763724203843304561fc44098841089227145b78cf50bc601040fe8726845710cc38c822a849f22f400a88b1049e2514459424f918206f42fc88bd07d2229407f824f135222943748015116209ac46088bb080e383c574865f1a12143c10781fd01862e1c108424f914a23040de86e9002a22c413588bd07d203fc2cb850b0a4a22ec31184071c1e08ac2198b870cca) (ReplayFast.packedGroup 6 0x224c68e873a842307f4107820b04210ade28b85bd0866188c115803b052d0ace0fe820f041606b406383ef0fba084646788f306ca273460d8c33067e084214bc11d14ce1da4364823b109a018c280422b878e2e74587883d14c9086e1e383c90dd22c3c03a8c2b10da1ee4469892b111a273460d86650d2e35820f0c6230b7a022c1e383c900760c6469f41dd8eda20f43ef8c16837b28c41428b3d0f36233c61541b19a7e2ff418b8893186630820d1c1ad018e265c1f7416d8a2e31f20b5cc3b12fd04b66be8ca88203145463e40ff878a312a061cc2b107a2f52045c66714a9010607d88ed174a21441bd401587d2005445888a501fe010404580c3025a23044c18101041622a425c8133915618fc4c9412d8ae205aa080c52101520544070857103e222c446089830202082c45486d70df61bf445584f108ee0c9c51b81e10562244a061c08b03e222941f480ff00821484061812d083e18e40de894d0be504b606180151162022c0f888a51182260c10588a91156015c31f898e8187231404581f1114a0fa407f80410a4204cc061863b020633dc0b985cd0be219744e6888711da04b414a86af13ba070c2dc412d802a22c411e82531aa222ca081c5cb1a41030e099826b118a1ba400a88b1020622d41e180c3116605b44e4812c82db0f0c37487b90fb6221c47d83ef02c21c2a061c103116a0f0c460813304d622ec46288a5002a22c41f480ff008214841b980c30c46068a081c133002a22c404588c1041622ac19381f100820fa445280ff02da040c0d888c31a3233dc452804102660d640a88635002a22cc46286e911620fa407f8521135e13cc368843715a906c600a88a511620fa407f8041011607c409988c1041622ac1938103116605b446285bd0362130c0ee80090566078410d854d19ee21ac15b8887047a23b430e421b914a0fa407f80410a4213c20f0c495085a124c16f41dd802a22c41f488a501fe2314099816d0082022c0f888c1041622ac1938103116616f40d884c31176188c2908151118213cc27a8c110ad215bc24a865d08ee0ad416f41b186721ba42fe88730f721f6c46f816107dd040e290887102a2040c12b8ce305261b44040416d802a22c404588c1041622ac19381f1114a0fa407f80410a420ef41e288b310e20d4c0a88df30da233240408bf3070e0a4a0a8c0db1ba504ce45d88c5002a22c404581f1115208144c181ff115619fc51688c3131610cc09988b5078605b2099c8a50082005445883e901fe148446281330116260c0a881f103fe22ac33f8a2d118630dc4598b9f02e6173410286e9056607bc5fe823d10ae224c30189cd0e1630cc2e185670cd905e64be8b01173105ce0a88917001904ce00a88b102e62312045c8a507d203fc0208521011615c448b8133036205e40bb8057001a25440e181e0836304cc452804107d203fc04585710a42245c0d8417982660054458817911660ce41e288a500820fa407f808b0ae2148448b80a90202038452586d70dfe1c4400687b909e222d41db82130fa2125419389bf053e0b7a0b5cb430dfe05aa0bcc8a500820fa407f808b0ae2148448b813302f205dc02b800d03ba078631f89dd134d07760e18c6c82f304cc452804107d203fc04585710a42245c0bc81b182a2003410b8e0882f304cc0458041114a00541f480ff0ae2148448b80a90202038436a86cd0dfe00341db825304260bf2099c179002a22c4099804107d2229407f808b0ae2148425c89510b5e067c2c0892e82fb09741c44179878622d40998041002a0fa445280ff011615c429080a912a202e41d6819f1c0105de0708d9282d715c4290891702a205dc0064133914a010400a83e901fe022c2b88521122e04cc0a8800d02d605de5a183b70df61bf410d847682d7229402083e901fe022c2b881330dfe2d0a0a8c42903c104ce45d80151152010445883e9114a03fc04585710e0a1484460862902a204cc45a86f50676274c0ee87b90f7e16fc08087d111c20edc36b86fb0dfa0e6416084f108ee05141ff84790cde179a099c08b00820fa445280ff0a4204ca0a8c04107d2229407f8521078622d4099c6ff020315c45d588d7099e31ca045c01511622314374808b11660f14080408b811604cc452805707d203fc020852112aa10e46fb8b3282670054454808b118a1ba445888a507d203fc020852117fa224c45089cd0e1630cc32e84850a9a04cc460816d083e231c1de83c3122e13e436d86df0da21b5c45a80e10bea00340f281e702a20e4a099cc1b184e234c3ef8b5b0266308449c8a7f02f20fba099c3171c45022e0b588c50dd20054458808b1166040619c8a4b0f7a1ee446985570ace23b449587df111a18745db8a7f0e3e0fbc4e682ed0306190c099408b8082022c2ea816b020223143748015116222941f480ff0a4210dc67788c303621c2c2a6891702fa08ac45a89d302ee1ee2115c3e901fe14841f183e1122601f4028813902760e0c05c80e1162e0034184878e82fb0fa407f8521122e05f405c80e1162e00341848253042e35c44b941b1910e224c49587e30f8632ec1f78d371bf505f65e4817c82ef26142b38c3306761ba43e8892b07320e5c53f871f1976056c3248aeb155e2a044ac84a28207244c08187930275022e0b588c50dd2005445888c1011622cc19c8a4b0f7a))) (q (q (ReplayFast.packedGroup 6 0x22c410c88bd00061bfc00a88bb0a2e0eb4455820b035a031c616836b0f821efc50588e1022e03ec459835311ae19746398cf3099e389449385bb0886179210cc0151176000c2628ced103a1f0c40f820b1afd029600180a5117e077e1d58dd081672f8c4bf892117d9029600181251176005428b811107d2077445a83c30dea077c1da88ab035a02cc459834101f6293c4bf830d062a1f243e687d5141626fc1cc811b022e0a940a080a5177102ce2b8834b043233341b884f7044a10b43408a77096a02cc1c58cd713ba34b41f2421986960ed407280dd06de00345e882530d9e1b340f78c8111ae195435682bd18920a4a0efc1dd116a0f0c46088bb002a22f40648e1b103a1f8c5134125800622ec00a88a9007e230428b8219116a0f0c0ef803f076a22ac0d68124843322ec4548015007e145c0ee81df9162260c61641dd8756000a0b5c7db047624ac66c41658dae1bec37e8218828f08144e94125862228ac43c4063818e28fa020c20b0b0e031c51f836b006a1f043df8a0b106e238408b847d1192168407a8b5d088a10fc2f14003800622cc1e2801500c622ec21b81250c760e1c28b816b008210cc4614125802a231445980ff116222a462088c3024a2dc445541258a2e0f1447787db008218843a340c381ca329a001c8bb00c6059421b8cef1186005428b80030baa231406188b1024a1ba40d680c707de1f6c3ee892b11e634ec38f89cd1866159c6ae41258dd206b406381a307de1f6c3ee87df1256233c4798d3b0eda29fc1b289cd1866159c08b84fd0d8e0492061c06311760594001843719de230c06188bd002a0444113834b0435030e00a85170baa231437481dd0c7622c453885530ac2369c4e68cab115619b4111864313862aca001c06302ca10dc67788c3117600541e188b506a609ac46281df117a09ec45880031156088c2198517077a06b406380c3023a299c3b4876b0d8e1b2411d884d11e60a5c2808505139a188438d80f10cba260453640c3818e06b41e383c9006a00ec115833d06ca234c3ef831907e9004e10481f90595000e28b81ad018e000c08e8a67185a1db419e82090fbe381c1154003818e06b41e383c907861ba401a803b161e1d4411580130eee000c0fc85c5028e132c061427b80c6059400a83c3116a0d4c088822704370dc407280dd001a094c31d8c1e83bf005428b8e1d1189077670b88c482cb23140b288b5117622a400a8517078600fc37481ad144e28143ed87dd0fbe03d43e8892b11e61db453f871f174e04742c586e9139a21ac242864302b620141cd839903be1cca0dec66b0cc620120b2c8a902ca22c400a81dd117505961d488ab062222ec00a8517007e23140d68a6b07ea03d43ee87df0f5a23cc3b6879d023a2e9c4e6886b0dd630cc3358165100a1ccc0f9827b03b60b320b6c22501ca0dc2031c015118a018c45f816d1175018e00a8063116a0f0c0de8381116506f603188b5002a086c4608063116a06f415988bd002a04441f483b9064e0d2c10f837101ca03740068a1904a61b3c14981ef00b60ac403b83e515f625ca159c8c51176005428d840716e906f645d88c500c622d44548015037a230210dc2f3116106f60d680150a2e00fc1e186e907de28143ed87dd125623cc53f8c1b10d614bc27e8b6b077d018e00a8063116606f407f88b0837b22cc46288c10c0e00540d3c1ad13a1018e0d388c1002a018c458826b118a22ec0de81e0840f26241058d49110e0c34163892b188d078615981a28117082c04541bd802a09ac28b8353077a06f44618e2901e206b406381170ed6233c108836a837b005413584330c4616f428b81ad018e0a5c01a81e103fa0ada0dbc3c7079226241058893058e1f8c3e183f5035330ac59e406380c60d4c1b9826b118a1ba445d8015022210dc1d488ab0cce2624443888d109a24ac4228a7f0e3e162c34781a91186389412d8afd198e18620d4c5bd0c4632ec4b88cf30d22177c0fd84030351018e46288bb06a60ef451988c30c4616f400a851708660ea44558989110e21340318582834f22a445d88c51182069c0de81b683bb145c0ee41b7802a06b41f7891d14fe162c374871f002a145c01f862907de28143ee87e309fe23cc61c81b7183627342ee88e6837b005401f88c10c520f1c10388b11306086c18b81bc840f081c0d68014840f081c3ee88f31312181a103c3f50622181a0dbc4030cca11245bc8708834f22ec46080150a2e00fc3148597118a10cc10383db0ed21f6c3f884490896100c18781a7036e2d6c1ca430f82360fcc07c830f062e0e521edc8bb118a23042cb8207125629fc2c585bd086618a442685ff0d2225c41208015035a0efe28b803f0c520fbc50287e301ea336c61c42078866005428b803f0c520f241e382070fb61fc4224844b08062d441ca4207886616f4314823b109a25c42ff82410e361a4428084cb099a336c22487f31086177c2f18665040e2e821cac741101a12aa1c3c7db144d0e061a0897f11da1f6c58943598cfa17ba1a2c7030dc1077601f81dc85fb161c62a4013878e0f245878013112627343758c330cd624e2179c1ad05e505ae07d88ed047605aa05ec7e30f862d445878c2b1a3602f456441dd835a031c6168a67023a080c0ee42f3818e2c52176c1ad018e218a165c3c9078e30a2163c989062a) (ReplayFast.packedGroup 6 0x28a2020c8bd0082000c459855b0972004c1e28015118206b4064804f1162029419c8a4b06c201143dc830911da21341ba823d00e622ac34186bd0d7218fc319868f115227044614073897204441f48d47010622a46398a830ad62642027c0150006156c00983c507560ed445a88ab068201140398bba808b142c07d87c4808322f402788b107d2004c41980030972029402088c1002a1444022404f917a156c45e80150a2222f4020804f118101ce25c81ad0b0201cc2d787dd0e2a0fac041c30906221af431f88a880e7237406485811bbe16ba020c0150006004c45e8073077a0f0c45a804111620fa441980cf0972029404140cb88621182041c3ad097222c41a986ff02220fa40d68d3f1c020c2431f86bd18e619cc2b585af019626442a284391a8a01e45344045898a005440f87c111fa285c2098d33019e120446987df1416004c001843b035a30b4710855507d603d407c8b5d049a22d46bf80871a8e0c34022404f800612e4009801507d20d2c17b83ab076a22d445581ad010622a431f804e8107005406481ad098a000c21d831107d61f6c3ee87df11ba2dac3b684dd09021be47108b371aca03d45ce882d16ba0a8433086930f0101ce28588bd1182004c001801507d201cc45888330972131404181a3014b22c44608983041604cc45440838026000c21d801507860f241e388b5075a22ac0d680cf04162c4440f8d3f185a1f0418a88fd194a0112039c8c1117a01042858013000600540d680c907de1f6c3ee87df0eda047408b80f111ba24ac064834b0a1610ec17b871f075613145be895f01ea22d42408555082620b45b586930d222e744618039190e22a2020cc89002700544628013020222fa009c01300e622c2009c013002a000c10c8041017a107c46286e9014a221c449863912561f8c3e185f30e3e0fbc1f681f105ca06a2009c0030432010405e841f0a3e004c04188ab1152088c33c40bd8a3e1b6c2e58cf7118d020e10c80030a3e010420f88c5002a02f444980828027029444987e30f8600540d680c707ea0dac18a801280e7010400182190a3e12e431c8bdd01fe01cc67b40ff918e10e426880df8c6e27c2052c2190006010420f88c50a3e020e43589cd0a9a197468988c68083005402088b1010603fc4594083802a230446280411162020c0f08083002a010445889830345020e00a88c1118a010445880030432147c1de83c307920f1c0d680c7014a020c1fa8d3f04221f72041c8a9002a044c4558327000618fc25c80c7035a22d41a986e902220fa418c807f0106069c44988a110d627342a6865d0d6e1a3c38e85810b62073c0c5818900f638a435082b501bd069e3e1877d06d60d940b78167041e0cfc2ab883d1735029645888c1002a260c0524113836e081a020c8c1008222cc1e281a7115600541d483811169010646081a7115608640018041052e22a2020c8c50432069c455827b056222d400184d50dd210ec00a81ad16261f6c3ee87df0fa224ac42188f30eda21ac6198c1b0ace200423788050fd61e9c38f81b105ca2d9418b85bd0c4a1cd40208b210066031408941b18006231437482190a3e069c455827b056222d400a8b130fb624ac38f868f0fba23cc4e6865d10d6153425c82b30d6e0b5416c84af056e230c0d88b59025a1b5c267865b08ed0ade462801516261f74479886b0ace306c619846f0f4e20043f587df0f3a210c3ed892b0fa2086426a86e9000610ec2de862519762d1c02042b3918a005458987dd11e621ac2b38c1b186611bc3d388010fd61f7c3ce88430fb624ac3e8821909aa1ba4001843b0c4218cc5a388c30b7a32ec02042b1834e181a13dc3c31c3d069e462801504f6069c459427b918a262444987e3002a289c1a588c51312223442288930fc6199c10c80030a3e00541de82b1115228cc46181ad0b7a0fd4184863f04f607c4665836f0bca134449942b1862206b41fa4297843e18fc193827b86960dc414a80e501ba382a115c9b30c6e3774006421b8a22131464d4219917a231426280150a2232ba059c0fb0a2a161c05941f789e2077620c847683b3020c0b741b18db61744096416b981e031c55c40a5817a224c0524125965622d2065c4b910562642052c9cd183619940d84041882a178c0fb82ad1689000e00188b1014a22d445d8015018e06b419d86f50786145c0d18a270fb61f7c3e8892b0eda0e5c38f80cb023a045c17481d900762e72001c0a5116a000c6e788be8007000c02081251c2622a2092c0a5116a0f0c00a81ad07de1f7c3b68003008222ec28b803f1436047445e80b90ae22d0c36b86fb1719029605288bf002a06ec02088bb0a2e10dc00183ab075a22c445587e1018e22cc7008cef118610cc092816b1669049628b858703ba10cc06381bb07920f1c092836b041207e411541dd837600ec18a84a700c2337c3a78834824b161c3dc87c1047624ac41b850117821b044dc40a583ba22c400a8003018e06b41d686ff0082380460a867b1c12263411488d70855010600a8125117e06ec5218125117e00540dd80a51162230445d80030a2e0eb402088aa824b000c00a88bb118202944588219116a086c45e812504f60c9c34188d70df61bf4063847711f612d43dc89930d722134310863511861a3c51d427b87d20eda10dc4c51b1a2c9a10cc8c1014a)) (q (ReplayFast.packedGroup 6 0x7da393c30907f91c8620f85d8887f1bec21f85430cb51c6627d832f0ce6150c35a4701808a0e1a379c6d10dbe36ec0e383dd15451bae2928e2506aa1b82372c43708d91b8e1cd8051152d1b0e54b83fc8d83041c1c446a1874e22d2188c2610b622a6c1c542e38dea0f3c34a8310830308ec4268b5e810f091c19c8379155206044fd8d5305c6021c6ab469f865a2a42044c5870b2e02cc07d83d307aa141c28180890fde130c21d852b09e11a7617a82648d37031c5e7411d8c7e12f408e4699818e237a349c56501aa1a0c1b487c111a623f44468a4c8d071b0c3648a408bf30e8c45a43ef8bf20fba099c5f902650ed62fc83b487530ea4461439b8736230a06fc0df1185040608088c28cf327ac46146578bf2195a13ec27d118519be51988c28c8f2ca446146359ad2230a319c957118518c66f588c28c5f320c461462d97ea230a1c8c3911185187e61888c28c37314c46146199b56230a30bcd43118507060e088c28c2b2a1446146139a8a230a308c5f91a19183e6c188c28c1b3214461460b8bf22f9a304ca1d118517f64cd88c28bef316446145dd945a230a2eccc5d118517465d188c28b9f2c7c46145c996b2230a2d8cb57118516862fc88ea8b1b2784461458393e2230a12fc25f1185098e13188c284b30964461455b8c22230a12ac2551185098613088c28aab1a7446145538c12230a2a1c699118514de30588c28a5f1a7c46145258ba2230a12dc25b118513fe30988c289f718d446144af8c62230a256c62f118512ae31988c2895317e448442678bf2099a134c5f904d1128e30f88c2890b1864461447d8c2e230a236c61b1185111630a88c28887183c46144418c1a230a21fc5cf118510e62e488c2885f17e421c44198bf21a8220ac8cd1185103e31688c287eb17e437243f38ce21aca1f8c161023506e601f8ac4811306e404443ef860a1a821f6c565120d0fae27484ef0275049e6dd812712d50f960d6880087c7246454043e19bde0d8a052c0c7014904ce25e80790c7e1aec64b813287b7012c65b41cf84a6073a172c0b901c20dac4a688d305ca17ba0bcc41f0a4605e21e4c63913690f1e1a880dd027a252a1e2c35112b50f0e37a893a822f03dc0d08116877f00c439843b9877a0d821dbc0d915410ed61a5800b020a2bdc1c643ad835e018a1d5c84311e6280a1d4c6330d321ad2114c33b165d01261148048873718d46d18a3286230c4439286c515e10e1e37a8399137e05040a188848703142429b436199261e3219ac33504f50d66421878519ea057a19ecd39066b199c42343199b121e3218bc7cb1a961f3218ac0e30269057e26684cb1742336c0af431196621c92187c20b05ae0da4201840b0f722e84670430d8dbe130c53c838e85f3091430242f78dea2d4a179c6ef06550bc619c86f285db031c4ef42838c4e0a0a172c88d19f903f62198627048e0ce41b187b90f7e23b4426873d13fa0de430189f907aa0f4c07e85c519f50b661e6886485af25e41b442b583fe0ad216acbc30e190b3625e86ba8597161c28342c786821f5c3e78375072e08f43d242b78676242a15ac03f147d0ace1e7839705d21c7a158c47108ea1a3214bc6d709e109ee3148b8e849b18ec69842198316042a108c2270c760a720c1c1831029081e102828483e719f435e41e19052215c5fc41df9b3a0d620e7c217052906ee33381b7841633ca0d8c5bd07fe1792052c0a511bd06b61078c5e83531dac08d41a78a8616520d1c0c9189904ce25e8a10824b0a84178411d80aa118a009c6ef0025044e19d8a7282032634343899a81ff07cc05ec24115c102a623b84791271029607d8d4081331ee411d8a8881072d742f14045868e21ea020cbe10be1005631d86b480270cec5ea88fa8007004c458800311660f1417680148027000c4598013075622d41a083c510fe0052001c0450082004c0018083115600540888099117e0eb40924083814a22c400a81110006004c020804501320b0445f81bb083e10ec0638e010c7a19ec2fb81f10105029600a81110006004c02080450132107c33d86390bee26d41b785cb1af629ba04cc41f0ae2147c05e88c709f21b7c36884d1099e2c142fa8025001a079457e404f8d8e1792022c8c1008a013c45888bf002a06b40638b15116a004c001843b075a22ac105808386d626640d187c1062a0c341e488370e82203428a85870b4211f425440738a2a2492027c8bf03be004a022c015035a23040098041000604441f485710a3e011405484b90172235c4a889910b5e19746398683031e01e426788ab09e235f41ff8b9f009e22c405283b706d61efc47085e50b7616f47128926809f00540888afb0026010400183e906de32241d5812d19160f9461888a90712230c1888201047a189457c83ea808b147c2b886d713aa35d2020c0130006005445e80410cf618e402288b3078a156c25c8a090d7a381418481f1035a0fac3ee88cf103e013c4584045917a156c45e8015019206b400180410c72004c33d83e90972282435e86b31c0a15fc2f7830903e20b5c0148b9f008a22c41db881f0dfe1f044698b430ef61f7c2a6856b07d605a423b83bd027a32fa022c0130082000c45e86390cf628242f783ff1c0a12e435e82d70d660be41848015019206b41f48c891c260fac19a87dd00ee026446e8de90a22) (ReplayFast.packedGroup 6 0x25162da85b3097214a249fc51f127b12e42dc493b88e212d42da819b0b2924ce25c892f8fb616d2496c9531569249e3b283d8924b12e43594921864613ec12c8294863f0c7c6dd491d8a46231a48ac4390be1244e32186968ef3269c3bc490985520a8449c490783960ff224dc09f0d7a126c038442b896a10aa480c437090923de0628b4091eb36ec09d47398e722152477c09f00f923ae003800b01ba04b427b851f0859239e35e86b909f61a3c2198be919e5236e113810291af18fc25c84688c330d2c12d8cd70c310c8627d825b0bed0a66113800900960f6c0478299064209a23aec0d9020a1d72466c5710e2d232e017828491930f341a08005137d22fe1ef88be91870c8c19987fd10662a5c45fc109071122e62f886b506062a2a457c05d18ad0cc6198813291471f4438048858286051446c487f886e111218ec31d0d7121ee0e281cd00f921d62138b428b5b01e42604375897e16b436141b9848e0d040dc893d06e921ce37789008fbf18fc3ef486990d21a5a31ac4270c6921c621c841f10a215fc4ed84768e8f01dc3a3486d81c6167409d8db714b5219625c87db839a07143ed48638206367a428c4cf0ad2231a423c53b0a7e17cc10e800d06a202da41ec34b1c4a1b821f9c54307e51bfe20f87bd13e611da2e7c4c50a1e136a259c33b034f03540d3442781521e7220dca0d1179069e1b481658f8223f46ca40a9884e05941d8867b083607c437e86fb0dfe1b9c1d9847708f222d445e88ab11620cec06a83690f721efc47687d1034e22cc3db83cd0b9e0e6445d81430151069e1d8841b07661bec37e842704d611dc2d0867b034e173c21b827c85eb16542da41a782ca0ec445886ff116a0cec20d81f1117a03541b487c111fa1ee411d86fb0dfa109c13584770e2620f40d388bb1b2a38340e58581096a16d20d3c1a710660f7417a83fd1b2a072a0d3c6cd0db2335c1c581a7152e0fe46ca84b30b6920f60b283b111621bfc45a833b083607c445e80d506d21efc39e87c114161bec37e842708ee1b3436c86d5114a03542bf88bb12de146c01f8a4490670794133482b896a16e2213c42711511686003800b0465109e2138d7481530e641cb80450282051415082a9015223640308409077d109e33d86d50c760cbc51e85ee883720ac37f88b5103e0cec1af800302ca1bf437d86d5117a2c146ba88b7115217d41ff841b091a12442138833079a22cc41e83b3115607fc06a83690f8223f442388a51b2a1682423c0d512bd20f636a86fd160a103c2f84835871a041430b48339aea1b5437e8b050bea106c45d83ff08f2207c0b2882b115222f437f88b50dce000c45b833b076622ac06a81ff06d21ee43df87d107320e5c022814502860aa446c8065006e1cc2415c6d51329207e458881587621e722d0c1cb102a168407648158db21b5440a8107020a069c00685b50a4e04ec40f805d03de01e415e481f87061ff41fe48158d9a1b641c6813507be069c29385b4862f34f41bc80fb1145059637e86fb0daa36740b287110be9059637d86fd1b3a1b5c18b8d750aea13dc0b2821d194d0596458800302ca22da18bc6fd0df61b5c01284770aea13da0b2c6fb0dfa367436a8b3f0bde18ec0b28111062d059637d86fd1b3a1b5459f85ef06be05942074811925632c218bc6fb0dfa367426a86d70daa0d7c33d85f5102213dc1d980250f1e08ca0b2c6fb0dfa367440a86d50cf618e42fa88a50df61bf46ce86ff0d9a1b5c36c83b30e26059427b81230a42009411981e5071e22cc45a88a91176161c12383cd062e187240ac6fd0df61b5463a85ee902335d42ba88bc901f15046bb45478a8e1524370480d838a01f2402c34b095e089c337825b07ee0a52401c22712611fd60e581348fdf12e407181cb026a16e40cc85690ffa2a7a3f5c4b50ade16ba3f1c51f01bd1f86256843913691f7e25c86bc8fbb16bc2dc818f039a1f6e03e87fd0aaa1aea3cfc953039616e2159c6f5056506e631381b883bf11c40ef469f8c7e1e7a2cbc1c70d3d07de28f81f682ef148c0bb45278b2e149a0e8c59703a115ee2cb857a8aef165c2bb452b8b2e14aa260c5970981164e2cb85928b23165c2c845798b2e15e22dbc5b7117d16d62da88be8b6716cc45f45af8b5e22fa2dcc5b9117d07260e488be839b073445f41c3838622fa0e2c1c5117d15ae2b588be8ad315a445f45a98b5222fa0e5c1cb117d16962d288be8b5716ac45f45a78b4e22fa2d6c5ad117d12fe25f88be897712ec45f44b9897222fa2c7c58f117d12d625a88be8adf15bc45f45738ae622fa2d1c5a3117d148629088be8ae315c445f451f8a3e22fa3e2c54313d91ef633b89b483ef1b5c37d86fd03ed1eb64e987a5874a22d23cfc32f14f51e7600188b68f2f0f94336479588aa113c27a4063840a018a163c3cd058d1e4e20f852312991e3e005800901cd1e263dc88ed1a791e063e088fd03451b8e6dd8257142625aa20ac6e308291de618182688eef18fc646477586ae356a3b6c63912f91dae10a825509f6316a3b3c34f042a0dc2179c34105e51d960e3892c8ec70bd46c3475d869625ac2e98dbb152e2974098439b84b60cbc5418a9707351d3e06a856514e51d262e6800c8e8f041c1c04741828a05a2323c4ed06e1037e06f80dd0c8d1cde33d85dc811f0d2c04741f79af6))))) (q (q (q (ReplayFast.packedGroup 6 0x268446042bb84320ff20e7c78f015a00341108e18822b35f46cb84f2811b03a4063833b0866141c41488250f861d0c3da836903e20a541498621005a0b8c2258449022a023423d81a1072903a628a8c9c811722c445282c10116230407483d719d2031c1a98d6b0d9a0e841c480f1114a18ec14a8cc50536073c6d9802d015a0aec02d841f186a142c1c8851e85770bfc03c8d790576345435b40e98116230407483bd152e0c641dcc63b097e0e7e35d86bd0c9e0fba074c8b50116230445888a50c760a54662829b03e22e7c1c586cf01d2024e02d809307f903a64da865d018e202a045c8b1114a03a41cf83b9071203c433385bd0b0e022c4e68887047624ac28385fb19a90e7e2ea82c10e0a08541eb83ba842b0e241fe8219039a062c003800b04720a4c645805a81d310bc2ea82c10e0a142c28a8517117618fc25c87df0d76117c158864f03b90156454879d067e096c16d88a500aa07c410f82271bfa085445588c10b7a03a445e80c309a20e8c1d888b5118a1bd4333839f0e1a22344488845106e179467983ff117613d428f8587035e142c487439f91820ec446284d10a9a157c27984f711d6147c1ba84931176188c47340e991521e7402a82271182087c45582db114a144426280c901d10af62888ca081d30e8c1d888b5118a159437a8c9e80ab1e741a588a9067e096c16d8293057a0dc419688bd07622314452801901d222fc056896b0712144426281a300fa0ef440980550126025c11d892b117614a46b7878d0b0216da15ec79d069622a416d800b17a21b3c0f783af07460e7c15e807b021625aa1cfc00900160cfc454879d0526195432c839f12e62a5c04b86b8873f0cfc4548293052a0b6c08580770c7e016a1c8c1af0ede303a19fc8a9065e1e72196c0c317010c865cf8827004a386212dc8a904b60b6c27d8321064e000c45b839b05360a54662805b1af20c9619382dd0d790c8645483250f3a096c27d8e250696335c4ee8295044e230433783bd0c3222ac1908a97012635e41d888c50d7a0d84346849712750c9645484fb04b60b6c00188b707360cbc14a8cc51c4a286421b8cf10471078e15281e2863f27cc15842db9152007c3ce428f886e128a146c389071a20cc7124193801601ec3688c77016e064c1c4404380ee06240214287828a050449c426d8d8e1afc1cc4217897e027a109c04b1985072625f85b8829f0f7c3604127880619a458541218396148409d401f84d60a340908dfd116236cc46083910b7a07c40a788b5003e09b445e401f851a007c45d84d50392049c4ac41c9803e22ec291876504ae1a7a0a7c121003e22ec146814f049e00340e480250a461d9461a8ce283930a3409083d704d637f400f88bb00ae2a740e4896b1b7604c20e4c01f117622f4262826b051a04846fe88b101e207241cf85871b2a2f6428141c980ae072c4a98966829f0a3400f88bb024f079434f4121803e22ec02b828d03e2002c3ae8c6f020a22c445e896b1b7625e4098896d017223146ca881d0f862a04350411f880224e200fc28d03e20e441b9826b029e03c4082801f0a1637f421988b11b6623042de8623023e22f42908121001a075410988ab0b0e0b2c49b8821104a210c3da87f70bc206ec67a81c90bfe1984462869517420e9c39488b5067e02fc0a1875282430a3411088ab001e007c1c881f1029e03c428581051b66230408f88bd0a4209ac6fe88b10866049c0838965059620a441087d7108606ec46283a707fa22d41de8a97067601fc380411f88662a345d78aee803f048400f8dbb12d2053c08f86f303960414146839104d637f445884330876161c4d888bd0c761672090c14f020a10ec14681f10722006c0288121152e2e7c0068aa3042e1b444608cc91a1222f200fc01f152e259a00fc01f02760e4414680250172053c0838965020a03c40f8837304d6144c6fe800d086622c40ea8213042e269c2c382cb115623043108821104a16f449b88430fee178467a85ff0c861a54187833f0e51007e0a7810712ca04144b38383097e0c9400f85b8829f25ac6dd828f02720a340a782db07120a1c48342db829e2a5c196828d12d636ec1478131004a0dd454882db0931053e146896b1b760a3c098843b0a4e13ac0a880db0426085c4bd89731156230436683bd07be0f5c1b08593029e23143ec80a2851f0a341448051152e0e22146c31f0dc60a3409880b9027211fc11e89570722174c4bc8521051e0fdc14e8415117618ec61788c0893301c424c893a882b0a3418f86e30272174c20a428f817208f41fe838d051e1b0c46088bd185e22ea361c6cf12b50a3623f831f00a20a34361497980ae254c09c45d387220c7c2e98977065e0ff24bbca9707ee04ca2e9c6e3063e174c4bb8a9700a2149c09c49778dc611fc18f89f707fa268c146852718d9174e2e9847e8dc711fc12b86e288ff11fc4b283f70d81174e18f825704a605442e9804b02621b8e083838313ee01f22e9c31f001a041419785d30d850c7e18f86e292cf259c1fe496d946a25624b3cc6d12c91d966dd876513d204d24adcdc11a0d255e4ab832f05261b8c1bf83fc92b3054445e495780962e7a4aacb9f0ba1105629088bc87230e4420a447f85261b8c02886c2888f19742fe41c9890611fc22341c38392070c03e49518f86274a4a6cd110e2d) (q (ReplayFast.packedGroup 6 0xc24142437f865222aa1acc57514e90d0e1d288aa867f0f343d2433186862cea196c8b1034e22f217fc2ff05720bec23e4321818e074a175c4331ade141c26580f912710b763308669100d0b6e26484c711b10b5617782ea84b7096c45942c98dea0e640228884858f12e4215409d813a130209bc1351a0204da15dc6f5058d0a3e29282611c4a172414742ab8dae1bec37e81dd09ed022628a87b90f8208ec505883701110a6e00a88b28527082c2f3428b86820f3437a8399163a0f0a144c953039604ea12bc4d1021d094e071805311e908e621080e509e9057e362815e844b15c410ac865127d074628f8850839f10e420785f2839b342c2dc41ad8b02161c2b8851f097216ba0c5c8dd034506262b686fd099e2eaa0b3c56d13c5047629087f480c30194030811586821c0204dc09b073214cc29a82d481371f543e88787110e14c4386407f8d220aa432687d7137d0056454833f0f3a005412b804300fe21ec04d821f05120a2c11283fd152e12fc24d409b8f3a22a400a804304a60b6c45283b1118a1ba41968cb3117901fe021879d05b601262c383b1118a1ba41d888c5114a145464a404391520b6c12d833f0f3a005402188bd04ae229403f863b022a012402a809b023a21d432b85750981026e02a863b02660ff404d86568267022c4624049914a010c03f863b117a094c1c2837f152e0ee4024800d09a20474213887510ba35ea08ec0e9118904561298cb9001a010c45e841f04ae10bc08e8c8f0d9e1db41e482890cf6376446280938116147a03fc8bd1162095c11e88c100fe23141d983a7115622d4063820b0dea2a043dc87c115c21dec04988bb0c7e25dc099865700aa0ff403e84b1035e063c0c48d750fb231cc23b87170c8215340b7816901d7019410a4093818e082c54087bf11c21f043bd87b90fa20cec2de8623036e08340e88661090622141ce839905920ef4628816680ff095c04988bb01d208f443d83fd077a2a5c1eb807f116a031c19d86230dd216f44b88857109e1f0c3eb878515020e644df84cb099a07f40d68141055611ac1ac409392ee03a402a408b81d22292021c043118a22944588257146a1ba4067887b07fa2a5c1eb83b9066212fc45a88bb0a36159446088bb080e188c19d811519322e2a021c4d51162095c45280eb076622ac021808b00a9010e06783a7116a0ecc455809309aa095c045865707fa026c03e818b0216230433d88b91b660d5c021410b8676082c0d340938676188431f863b1176023646085bd080e0742045c3a7116a0ef454b807f066222ec04688c10c7621d433d86570d16123c545804080ab073440683fc802b22a412d833f0f3a0154458808b117a0b6c20d810b002a22940e783d7116a0cec54b80931506230445d85bd0c46101c0e88209876622aa0e7c8b107ae22d419d8a97118a073c45d851b041223042de8623080e0b5c0f882930529082631d83b9052a07c456641cf95062a5a00ac8a50a22131400a83a5116a0ecc40d88c4802b0e2c26288a50a2235ac45888ab002a0ff40e7819f0a9a34cc1d38813103a22d411487c30efa17142e18a8102de05a4104821580d2221200ac38b118a1ba41c486cd1ad60ff445588c5114a144410c800b0776334415e83a10cba230417f8014839f1b34368838907fa062c38b8875042a31cc2c9854a8217015404588b105b6106c45e88a90f3a0cfc12d8b9f198a188408588bb039e2a5c11c42939176188446085bd080e074445583b3118a159408a41d184160b5a0e7cb9f066e073c56388c103e22cb208ac6ef1176188446085bd1a3e101c6048b8b05ae131c264865f0cca1e5a085cb9f0c7e3312045c05511521e7419f825b05b6229404588c5022a042c0e8823986ae088615d838883a30e241c586d10d9a0ff40c5821900fa2bec003822119ca016c14981d10ae22334660849308b107460c581d084430e2c3688389015a088414a829308b61172110c389015a002c003838b0d9e08841d98239136a1a1c37f42218c7a0ecc11c410b914a04544588a83118a073403b807f0712229445d8093118216f4311810b19d20e2c45a8337173e339c5638029115607c4190854d07fa35ec0cf8641018e0da416b808d0f82100c1e783d10ef61d0449c410b8da214ac57d810b000e33220e7c357173e36cc56341cd839a0ff208ac8c511620ef454b83d700fe22d454188bb076622ac04688c1012718ec33d8d790d790236063833b0b7a082c3118369041a228c3dc408b80aa22c4454879d067e096c16d88a5011622ac04983bd07be2a5c1ee83d700fe22d40e78115039a12fc2da80c70b721604285851f0b2a22ec23a8433011a106407a80f904420a5431082e30e76093431088c10b7a06b435c8b071501088616e831c822b157c08a41cf87ae22ac1de854d022a153437483d7116a2a5c1de856f0ad211dc4c2888712561c7c34784bf154d045645a89850e8a221a049c08b115622c4452838901e2024c1c586df173e0884149802d0032007419084f50a160c940638390812722c404588ab074a22d419d8389114a1b4406380e9039e024c19284f507fe045414d43258b520ff208ac4e9003a045422b845b064a0a5208accc9044618ec14a40938712073c45888a5018e0e9445a833b022a147c27b83ff0576001c049829b85260a6c0f882230c42) (ReplayFast.packedGroup 6 0x40a256c4ef004e301a24dc4c90182136a066c413019a2882039c1af00e62e544ef42ff890e24c2109c21311550b0616082fe863f0b0418f431d863a22aa24ccdbd1155124e16085a08923183c45544898c3622aa158c2c10561121e16088e8849b093445544839b3622aa23fc609115511ae62188aa88bf0b044b14071858201c21ddc2c10d1908de160823684670b04119406f858201ba035c2c100d50ae616082b885bf0b7c4554235858208d215fc2c1057d0d2616083ba866319d445543278d1222aa117c22f11550c4e19388aa843f087c45542d580720c4a092c84d16d20c2c12282d502490b6e6948330845b333443641fd8dde1594270881d102e1f0c44681fd150102ae1a481430176133405588290a0907f60fe85db12b9083e2b2822c83fb205c446881303fa083c377833b12ba0cac32f866505b506160fe820f0009060e0c28182815b04e4056813a875f0ebc455445b897218e435e44598db62fbc3c9431b81c618dc52d407580ea0c6a093c4a1024d10ae3c5850087db0d0419543e58d8a135c26484c707ca0b5a1dcc4b909561f6a1d9c63b00810d8e11884ad140d0d8633f88aa86b712f40298468838712e40e141bf8ea21e0c0df433f8972254c3ed832d84ea14e42db43298bb221d4486863484e30ccc35b4065898a1ba42c3850d15e5005e1388621000622dc00b88c10c5222ec03288ab06520cb4458833f114a0ecc46283e10972072c4a98275187e16da19fc8b1000622dc19f833912fe1f1c46787ac865b01940bd421583360f9a0bdc8ab00060ebc45b4065802e230431488bb04e609c4310824700ca05ec10a42af879a0d8210ac8b11182000c45b83b10746231445a8667042a229413a855f08b509d625c879e842b23043748003116e0af445e80e9042906b63748341079a26ec6a6839882ff150c23b417b8a9a005c460827304e205ec45a83cd02fe231433384591a4505fe032881e82f701944588003029b0e8c45b4065848e005c4608629117601944628339000622dc13982710486053445e81ad074e242c45a87b90f7e0f3437a87d112561ec41cb872507320184154814505a619a43ff414d800622dc00b88c1048e188431488bb00ca231419c8275029a345c25c81cb12a61f142dc856b0ae611da0a6c4d5114a106c07d85110f75019617888c0802f0cb41dc8247000622dc1398271047e090c11e826b02f6005c45a8343116a1ba400188b70c420b04032814d02fe22f41d188b106720d8c469888d12b905fe21c81d10ad2133c0bf84290be6009427b417f8ad211c421b848500e2155435386a510f616e42da85210b1e017c477414d8e060e8c458833906c61efc46987b1111a0b3c386829f0a9a17f448a802906b6029c25c84bf07b20e8421b814d090a155403e40a78fb61af42da858f0ff9019645a86e90a5a175400188b7037a198c33587a91002171c1d188b106720d8c3dc87bf06561ec415780651741005e19686e9077214b4123843904ea09cc1388621047e0d041e6817f110e224c47687d10f861ecc4dd89d301e222c448288ab073204f4053842b05a619740de85fd122a1ccc1ff8637002e0d4426980b9016d05fe1e6834102f60cb437483b90a5a091c21c85d504ea09cc1388621047e090c0bf88ed0fa226ec1f688ab120a22c44e989bf07321efc053845f0e1a191433688c909061224068873088bf24ac3748003116e22ac33f83290d6a1a3c3928439120a22c429685d508d6192c22f446b8dd2159c23543ed91da26ec3e883cd06821ba429685d5000622dc1f689bf11620aa44e987bf0f6211ac33582d3090e1c32235c92b10021ffc2e3872508bf13f4114417f879a0d040bd832d0dd20ee42968471048e10e42ea8003116e09cc13886210ed21eac3dc89d31162241445583ed13761f1c3e487d3113626fc154817f08560b4c32e866b1366245440086371012134c315843b008215a4096417f865a1ba41a083cd048e10e4310890511560e644df82a902f60ee4296847104e609c411f824302fe117621582d282ff142c37484390baa188432e81bd0cd6245440087ff0c6e202439280a10c5605fc399843b0e6a010447b8521114910ae1e6806087db11c4078843901f622940e5842b023a04d445e895307da0102215c0e31bca22f41f689b282f70cb41dc852d048e10e42ea8003116e09d413982710c42090c215890511560e8c45a83cd06821ba42af845b037a198c33588010ffe202438f88a1113e1f3c3eb862b0e9626ec1cc817b0e69116e1e6870f08b3221c44987d10f660184169442b91620f8619c83e0865b0ee423a8003116e09c446283b110ea22c46bd856b06720cb21dcc621048e08f41dc8415887236d44da841487730ee445e8a350772188412388c5084e21d408085768773091c11e83b90872000c45b86211b6a10ac23b857f096a1af43fe87db0c6a231445e84390bfa245424885b50b7206640ca850b086e14a423684c50da61b4422c88b1136618dc6f280b688b30ce43a7442b887211cc1f984b900810ee63108247047a0ee46da84158bfa36742a189008773147c43843a5899e231a1c8cb9113a50bb617680c71a690e2e19d8d168447088c4554269898235e403c8097134e09a20e1c1c30b6d0dee1a083cd137d0de655988aa866331141bd833106f10e164448598850b))) (q (q (ReplayFast.packedGroup 6 0x226447988d083db133c13588b304ca07b43708703116a0aec45082f6872f22ec31488c086cb18844b788c5005e176433d8329084a0d162a1809d07e50bee071852117890bae48d85dc84e312f413842ad86460bec35b844f09090a2e25c83f3087215fc19f847684a7148c12941fd86a60d12070ce25008e36ec0e382630ba21b742aa84a2808f0384023813b0ba2007452c41b18ade27d208fc39707320ab40a2846e81af047c4e9404f809e03544098e1b1175013e45d8407005e231406b854d01aa013c3ce8343116a143c0fe404f81aa199c10581d3009e1efc26f88e117d5035e06b88a5047606c445a879d039600bc46280d5051616042628e0d0a1e287c611825a851716cc28581b78a660d0a0d8c33b036203541b241b1805e231420387c111fa159406a894881af101c01788c51632146c00a85c7116500be01786fd0ad621d43ce8209076206c417588a5118222c445e820b036e22d459387b90f821efc3e8892b11fa238406b88bb163233b457784c30516096a06bc2eb114a06c445e802f0ad61e741d888b1036e22d459387c111fa1ee437a841b10ea230429684b901ae0ee42de865681af10ec11d833b0b7216d42858581098a257c4e380f50902035c30c882c860f155435a42bf857e0c1a1c6c0c9018e22b2175c02f0ad61e7413a83b10362082443a88c1116222ec45e82b58416035470d881d036e19620fbc58f123d06de1d3879c83631e74017856b10ea06c413a8521031106c63ce802f0dfa0e9c466865d0ad60ec41048875114a230445888b50416031c54087bf11c206dc45d851f127e059c0d883b8836f031c1058a810f7e238439e87c11416145c0db81f7115200fc15a8b410ba618a443c828103422ce41858c6483ef09ac12d83cd1895057615282a911b100be017879c811b0d1c15282410d9500be017862118e6023419780cd0d7a22ec25a84771aea1c64466862302ba2302046cc73005e1884454808d03ee230431488bb097208941dc82eb0d7a22f423b87fd0ae629dc13a868b0b6a24ec1d888a50b0206644588099071a22ca0fbc02f0c4221d405481010ae211dc1758630811b1884312896f118212e41d383b110ea08243058be5116a22c42a6857113b607dc19d88bd07fe03541b487c111fa2522021c3d1050d00ee43d85ab078100be01d86730df60ec445888cd117a0354021802f002a22a44598719019a0ce445d8209011a057633984730b960eca017c6730df6233445e802f118205741ff89db0c72143c45d415d8ce61bec1d888b1119a22f406a820903fe0e9c45a8a810f8223f438b854d129100be33986fb076222c446688bd01aa190410283a7116a1bd419d8a810f721f043df87d111fa23841f286c50b7a170421f829f072e0e741e783d1028a050c20684df0ac605744428939005e1cc2206c407081a104c41643e58452135c2f1404380861a82175c4b909561f1208fc7b90fa20dea066c32f0fbd010e01d86730df60ec44588043114a0cec46688bd01aa1c5c104854d019a23041058d24819b0cec06a86410b9607dc1b487b90f821efc3bd88fd0e7a2dec37c84e109b60ffc36289db0bb218ec31c88a911760b54092811e808700ec33986fb119a22f445880d50086230410485cb019a2a040fbc1f103fe265445440cd8df619cc38b854d16461f02021c03b0ce61bec466820911620cec45e80d504160da433787c1117623f413a854d11f100ee63984770ae621d410483a70762230445a88b104160cec01d81cb04ea20ac45d850b0a4222f406a866e807715cc43a88c1076222c41d388b5067608241058479114a031c1b487b90f821efc3e88a0b11fa238434b803b117a07dc06686f90592201c1e683cf07a222cc3a68b41008507de2b9820910ea2304105833b06d21efc47086970f7211e4285851b07ca20ac45d82290b7a0ee201dc3a7116a0ec42b9820910ea11e446681f70dae22ec01d850b0aed00ee45888a5018e0cec17581ab0076299a175c875118222c4105833b018e0da43df88e10d2e1ee4495823b0fa21bd414383d105d51a5e2df86610bc10bae37a8287079e1cd455782eb10de1a5c38e4287872e0e6415082868d1b0aa4164468b8db21c5a341c0cf0a2213143418a728d131b7400d8aa484a70d2c12985d0830310cc0c04687820a04da33fc7fd120d168637787d5111a0e5c1cc870d054205140a085a08ceb18dc1b84091812201aa26ec6c50bae1372299c20b0a6519be203836905ae1f0436288fd19d519b6695886883a703540e94659994622d2237c46f0f4d195e26282288cab342c2db464d894224e2008c0111aa5192e28f83b91279051e0a388b48c8f132c49c431b883e148c07189870635190e5818b8084a701e4129463d86c2177230dc3bd00a9186637b88388c1f0d2c2e845ad8b5a1ada304c2010cce0eaa04cc09915a1176e04f8a9683e712d40f945d3818e03ec01f87ba8b8f033c2b284e10b87246456845a9879a22d22bbc57709e1168639a81bc8b33191c2f945779afa10b423884b50fd62f5c2dc404f8416199c40e88190f8623840278cce8a6b1974668451d83fe1472016c02d040d14ce33386928a63001c02e80ac8a4f12fc0e6c1cd0b6d140e03b8197070113f62c389b089d3189c48144c98b7a189421989710bfe09043218ba0873f0e7c1fe44c78c76) (ReplayFast.packedGroup 6 0x9ac0e5806f116612e44388275067e23040e6856f08ee0c9c03d8091975217da037c02b000622dc0e581ed0a3e011c5cf85d100ee12ec0e6402b8122231403781ed000622dc059802b01f222c437480890c4208e446082b71312221c449892b0f862c9442a868f11660d241a9827904e2174213cc9a5068a04140bb800c847336d43f040f98636094c46088b3055e17e2037c003116e01bc1d788b080df024446281ed092223040158685000622dc1bf80b30a461ba43108c0f110e224c49587c3164a215434788b304e21adc2e884b10dbe2e7c2bd8d7c805709ac0f68003116e022405982790c42024407c802b075e260c45888c5068622d42af83908057230426784710a46231413582b1058225b41728421047201341ad823500de00aa172c8c10cce1ba4135800d05fe22c43848887112624ac3e18b2510aa1a3c459827112a90b06291800b056e22c412980e3178e114c63542b78cce1ba43848887112624ac3e18b2510aa1a3c2e488b284f3133c29184390b06124418d83a513b207a6119853d03d21b8207cc26b13ae03e446084390b06124418d846d03ca08ca07cc8c50dd2175407c88c504f2014c267826b088a121436e85250ba225b434e83e5178e0ac422b86b684f3275c291826b08ca119c20f84bd118209e422284850daa1b74292800d0ba2245c4598d6304ca0f9429f8301055e0e8445a42798dd203e63478d89164902ce09980918112000c45b81ed0c4208241d383b1116a22c404883590e42230413c823d002e17dc45982b708ee1f043df80f9099e282c3d88b9f17de108405988a484f307b439088c1000622dc310820901220d641d888b1074e22d40448279018a1b7436f88b30dd62e7c1608bef0842229415b87c10f7e282c3d880b318e610fc23b40b3818e06bc0ff852d0ada059c38b850b0cba28fc5a080b284f3000c45b81ed076222c41d388b50112230406288b3028e03e6310820901f2024637d86fd0e221c4c6ba81dd055612c45df841d01221af207cc3b111620e9c45a82090c420d6407c86db099e31cc23b8543087e16c416040f98f7e23843d887c1141623040ff84d50c5a1bac37084771af616ec29687170cba2b7c2f283ff063e13c405c89590a1622940d78a3f01671a6c13c80f90575022600188b703da188436982e51c4a22cc00b808911820c9c05988c5074e0ec445a82db916203163c488548167230471288b30dd202cc157866706ca22d2059ce2511660f1c60740738abe161c28a80fb00e602cc60e80c501760f54417883b11da1d0c16d43e591821ba42c388b30a5a0f9432f86651b1237521f2c6e90abe1c1c1e3c887125632c41d9c34311690d962af870711261f0c5498364868b1c1424b857a864f147c1dc84b9044a24fc0e685b7118a15342b4856f032a066c3748a9f08ee0c241bf85430cce0804359870d1a2a221c44988b50fa21ecc22e40899c4a160c3f081f10cba02243f181d1160a0f9446240898fc2107c71288b30da21b3c45b8345118a1ef41938b051af627cc48e80b9114a2b6404488b51ab20d961d188b0868b1f8432e8583083e38941a283b31b690d1632e81f107c90b9636886cf03da188431288c1083e26d44be867b1b6a07c44628345063624742918bc7116215341724345914a03a40e841ed872e0d9437480030c4209ac45b896f087207b448a85fd03e20d1445883c708261a3c2a18d9d099e109424081fd116a2c944a888a0890310941cb862112de07b4135891508721202212c3970c4225bc0f6826b000622dc1a284130d1e0d941e388b1122a07c43748e2511662c9445087c31495104e1e385fd084a24542518e25086e104c24244a3887221fa1e3c915087207dc21b83c683ef17f42148915087215542a1887b1b3a133c2b480a7097e1aa403e858f0b6613b421b81f71c4a2e7c13e81090a8e02da0fbc6330d9a07dc02a4345872e18844b781ed0bfa10a448a8439000622dc135821d0c6e359c0618345081a15a427980a70b4a10dc25f83c70aaa01f40a5854b078a11be36681090c650f1e35a8485088a38943b14345872e18844b781ed0bfa10941e383451b390f1e1cb896f0c4207b448a821d018617f42148d6716fe18dc21c846f0c420e5c4b78365000622dc0f68915074622d431b86e91166005c1e68341196222843e787d719220e6407883c6890310dc319446f9c4a20f42a3853d078a13cc082852a881b17f421c8d9d082a150c20684370cf1104e3b185ad1b0d10363668e251ac6196a0d6c439086e11142428e25047a06b21d9c4cf087208741d180c3116a13dc2a6853d0e1e20f44438811116507b61cb8db5099e19744b78439000622dc1b2862103da38944598017076607c42f683e5046208741d180c3116a13dc27a83cd0ad2211c28580f117c632421f2c8b31162279452543b391660d8437481ad116207fc52588d3111a0baa0d6c8b311760ecc17d88a50a2e00fc07d83a3116a34f444081ad0f9a282c1e0c15702350ece2c389230bf107b61cb896f000622dc1b28621086e07b215dc2d3059e01a448441ed9b6a133c1b0865d08721c14135846d03da07c42f6863303ca07f445a82bb06960d2215dc4cf0dc214f427b80b90186202c45841ed8872111435285550d1e11b46da84cf0cba1ba42f9842903da2e7c0fe86e1101e22d429e892f164a)) (q (ReplayFast.packedGroup 6 0x18dc21c85ed0d6a1af42068555097e15a44b0807d0b4a052c21b80b708de152a0efc4b51969074614e8371003a2dfa0dfc341079a22343ea83af1a460dec2b3868c837b082c5b38a4a8363254c25c81cb0659069e23981de82e312a416f414d83a2147c20f863913b611dc0ef86db036103e60638d58815308042e082a5068e2ce43af8273059d02763fe8333115d019604e86b28057133c290856909e5004e00188b70026229405488b100ca2304312802b117a0e5c31088970aca0e8c45a8a35077212e41d7895304ea0cfc2db82010cce348c0e68a9f112605c40cc83090efa1ecc09a82cf15be02e415082a5037e2392054c013114a01944608625005622f400188b7072e188410280d5015222cc00b8a4901221f0446988b511fa22346ca802f04ea0d0c462854d1a4502a6712835f01f212e40178275067e231454f80a906fd03e651a81a7118a0cec35040a98e0a0d241eb89a5020e28d433f40138006004c054814d116102a6009802b117a000c45b80a901f106de1d888c481f322d437a801311620194460802b117a000c45b802f118a0af41d7401382220194460802b117a000c45b841b040a03e401788c5098a14440db88b50026175c13b40f9805622f4088841b189e231407c8d7f1ab21f0447e802b1b2a22f207cc065118200ac45e81110836146410288b50dea0cec1b387b90f8223f426e8e1481272a5c1fb84bf0d790196032896f0056188404988c5084e040431840938c4200ac032896f000622dc07c88b30dd206f445888bd0dd2159406a809301aa15942ee85fd03e20ffc39f836a837b0e8c45a81bd114a22f445d851b0a6a17f41ff8b74837b0d2c7128439011e174443e81c706660dbc31b83b7020a025c35e8db50a8e2af207cc0f9116200ac00b88bd00ca000c45b88bb01aa02445d688b50f820e9c47e88c50aca173a07cc06512de00ac45e8003116e22ec1d883a3118a22d42b286e9002e1884262850f01f21f3c69e41138dd20e640a2804501a603041c38733037a2b7a07cc81d1126136438683ff088d01be5bf863700dd02466ff8d3c80cb000c45b80910876175401586210c5621643f2843500ca22f414584fd015308944584065887602442ea862b10b21f9421a8065116600ac45e8003116e229428880f901f622c454683b11042062c462406f95820032032c1ed0c4202447128003116e10e421d85d5005618ac42d88590fd21f943f6843500ca111430a827d0d4a00346e38a0680cb10e42bf88bd015201bc29d854100ca19ec4628a35077212e42da4065922a17f4127844f0b92029c43a868f00ca2312054cdb508ee24542fe8543051e093a037ce25117a10e40fe88b5015200bc19f88c500de1b6413c406f917a229428884c51c4a10e421d85d50dc220f45cf806f1162003c1b0841b022607fc2b0841704ed02a6712843901521b84037867b1bc507b631080911c4a00ac45e8003116e10e421d85d506ae07b4218862b10b21fb411784d30dc202a413c422f887215fc7128db508ee150c1178271191d02a660088231136208447986e70152231403285590f1a0bbc489870684f310e42bf84b907e611dc407853d125d09de45e88a508360f8c4af422f9c4a098c297847c83db0d5c0488e25005622f400188b70c4210e4222868f087617542bf86790c5611dc42c84d3101e1f943708435015214f44628065126503e619c8017019e03ec288886104ee2f7a048c0910c42000c45b802b01f207b445e82258762378a0f6c8bd03da12e41d888c504d61594112822b08b62f942f885ef0c160d443fe832310660ffc54782750b7216d41d188a50a1606640cd88b5019213841c98813116623b43db42258aca12e4374865d0e1a223440b81a3044a22944a981cc83db12e41d888c50dd2071443d87fd08b61aec2b2865d0ce20fbc1818bb50e1a22cc44388ed0f6e17e207cc003116e024401588bd0c4209ac07c83f509720ec446286e903da0e7c3fe82251302230c11542258aca12e432e8db50e1a163c44685b7102e254c0d188a483db072c1fd88a508b6144429a40f98122000c45b83b101f223120f4c4bd1b7d03e60158940812300ac45e8003116e1884048870501f228d425c81cb12a609d42db85391b6a2a3c30540f9916200ac45e8003116e229420d80f90a221ba42ac858714a22f6c40985fb180503e628880f906fe05e60ff8dca81f3116c32e836103fe1a4a049c65d06c21c3447f8d58812322c445e88c5005e08241d3808983fe12cc45a406f8dba2bd45cf402b8c4207b401586251182107c4ed806f011223146bd8874811313542178bdd129e024a037c02b0c4a230431081ed083e276c0448003116e127c25c84b108ee133c03783b1118a1ba45e980c319fe13dc285854d0b0e0e12037c41f13b612c423b84b900de231407c836106f20f240f8822f0f26024445240f99162133c13581ff0122229422c817917de07a448e409182d622c2037c56d10e900ae00188b703da00ac04884b900dd02462b4864a80df01bc45281ed0056147c0448003116e188404883b9044a21c449f8a9f039a16dc46288c10a9a0dfc1ef81990dd2199c38688930f8624a4059c321116102460f6802b0112000c45b86211166147c13583b910e224fc54f88c10ade0c8c193809108ed01be0f6802b0a3e022400188b70c42) (ReplayFast.packedGroup 6 0xbc019819903221f6406240338066133c085403380f61bf408d887504120e9c0148ae302161c5c32e80af010610c46d080b9016200bc460888b116a22a4452820b067614541d68033007102d6227845502cd02c62918dbb02ce114c09c40af8eaa0552041c06b005212ac242823d0dfa046c5718875074e222c0418e25180a1112035c0290236150c03584b10d4a04b423b40a988ee052c55f406b8a86046c43a83b1041200a4255802f00d61a0438886a7021605040ab8177015202c405780b51116229c45282ed116502d671286151ace13dc0ee8b9f016a1b84220838e815f13b4073846308ee02bc02c80770b2502c6210847708c600644f940a98052042c01783b10236150c03586810e221a9c0a0815702ee142c32e887504120e9c2188477088614dc22884cf13e61b8405c83370162039c00788a5111600e60d788a706d628fc3dc87bf118222d445480390fa208ec3d888e10e020b2c05483cf173905de23b86f102ce133c21080e7015e164c571818f07f9055e085806b0d4e1c4434085550a86046c104802902ee36ec038847710a6133c03e8ae307f90506085806b0e221a0408d83b1074e00a4255814102aa148c631415584d6046c43a8209005e222c460825b114a082c17641418736150c23b84430ab614dc267869f1b421b8405880e700120d72096c6fd0e2d01ae01484ab0412046c2a181e900d60ec41d38129818a00ba035c7170dfa0aac0ee8477093a1074035411b805212ac38a810b0246046c3e28d7a82470c8c183411b8052042c255871503d208241d3807d02360ae40968d7a8237046c0178029021615b42c885750e2a0e9c255800b0a4a11dc0aa8543025a0ea42e481eb07ee0fec242847d033a115461a80f1017222cc1d3888b05b222d208dc10b0ada1c5410483a7005212ac0ee84ef09ca150c09687c5055a1e5415c81eb0909042e1d883a7005e042c39b81f1117a22d425988b082170ec410483a7005e230445e88b5021622c2080c091116903862928ab0818b22f4051c8b5071622c2041c8c1115222d406288b280cb230445488b505b622ca014c88b00ca0ad401788c111760e9c10488b504160cec0418621072e22a412d832f0e3235ec07080a3020211c437e87170cba046c1b480b913e610b400e80290539046e29683cd0dea1ee43df87d112561ec41bd839900c2011415482a1027a050c0a082d319b61f642c0872516ca12942ae877e82031c646bd83a7116a0f34197833b0dea0824105802f18e611dc16e86b508f2123434784f701720da43dc87bf0fa224ac1bd839900c2011439282a90542050c0a288850b12336c1df40e18e3235ec032818918e611dc16e8717091a0a5a041c2b5074e22d419d86f500ca2304104820b11760d7c26a802f010622cc12d826b0a3a08d4452811b06d21ee43df87d111c20404070895906aa14941308a250c25040603288c109aa028c21b812902022564091862e8253135437e82df0dd6256208dc2b500ca230445d808311660824017825b0a3a229413583a7116a0cec10580b901a210dc07081010a5a1bf42b682df0e2e2104425865d0fa21ecc56f8701077a0f440e08727057504060518e2504120e9c0328c7302021b646ba87130ba212dc27b8333038e1af424a86b9013e154c094838e820338941ac86eb08ee04b430682630571028e36b84cf09c6028a070c4371c4a019437880e10236332409b86170dae0e0c1ac860d08ed020e1d388b506760824105802f00620da454980bf01a222a427d832f01720f3437a802f0b0e144c041882f108204043e988990e4a1a3c35a871105be31ca080c3cd0dea0e6408a815702b6129c2cd4083879a1bd43e8892b06f6011439282a905420402018c3cd0dea1ee43e087bf0fa223841bd8399008a1a5c15081430282051466d85e70cd20b1404182cf00621d2a172c3cd0fa224ac159837b008a0bdc15481018e56219a032c02f084e0ca433d840f0202150c03242df8ada25344f942b587620ad216ec4fb14290ad645d88b1117a18d446082b504110b3e3a6893905ba2d8a166c4ab059902d605a87d90332164a160c4ab12490af61028738856f10cc28b8448855f15a44b042998a2e29f213cc54d0c1109de476823b1879021e102808684e70d54188409b8dda026a03fc6f700fd09c629187ee830b082c0c2424d8da20c3208dc0070235064e2868830815703d405541098212064a117c51119a1075e66681d6831b063428141c392a6070a112c63b053107b626888ea835b10e41b1416f881e0fca0b4c63b11b50586189824c824b1bec092412d8ce610fa092c67718fd046e06d868681d70ba453040bd81a202fc46c4043867600bc45280c7035e03e43dc87c10f7e1f4405e877b0e7a23840728875118218942de8b6d11c619a416a81250cba239438b85510dce010c49c40e58a9a35ec0b4816f0c8203aa011c8a907fe077c0d6800901ca00740148023085223041cb812d02361f6c35d85b5013e15542a1807d0b1e11da096c8c1005e23142a6856908ee150c35a865d0d0a08042f387711a45046e24f8b81116622ec454802f118a04b42858521114a03ec01f844d0fe21fec3f988ed0e8623cc4dd811b023222d40b08d230c0d06b60ef88a9005e231421681ed018613b427789b3043a1f7435281ac83db077c2168b7f06e2)))) (q (q (q (ReplayFast.packedGroup 6 0xf3408a8411050d026e4698845122101ee1a4807107b212fc2cb404f805e23140278db511821a1432e854d0f3a016445d80391162082c0de8157152a18a412d404f8f3a016403d80391182013c458407b80b200bc462865d0a9a0d846da8569117a01ec01c88b080f7035467c806b91be356414d4059805e231432e854d00b222c40358db5029a06c445e8683114901ae01788c500b222c432e854d00d615a415881b1083621cc1d9406b918200bc46280590a9a1a1403588a516ce02ca035c4b9092e11dc327854d0cba00bc462805911621a141058a950c421aec3fe8323028222a40e1819b037a046c4594059806601ac02c404f8ad2013c45e406b807205dc24b865d005e12e40198639117a1aec191857d0a72070c0574059892e00bc03d83ae806705dc0a080330a9a00bc2b4814d1152231434286e9067a2302025c4b9005e072c4a985b7025a342a01cc0390096016429c853b0ad2042c08788b280b300e402588a900661534017805880970ebc24b802f065e012c2be81550ce20622025c02f08ea0ac40b3863b009500e601984970cba15340178039117a15a402c818d0dd236d445288c1117611dc00a86850b7a188c32088b307461c3445a8887111a0f341a088ed0fa221141bb80450136177c0798cda80b323143748db5118222ec34285bd066900e632e802f015d00ce24b802f0066235402c8039081e00bc24b806a80b300cc0bb8497005e12e425586bb06fe01ec2558033117a00bc14580c4807300cc0bb8497005e016435d837f007201ee158857c807305dc02c86bb007200cc21c807b039e21f4013800917020dc434e86d308f901ee24b81770ce2016435d87fd0fb600cc118821d00f600341b6836f015101ee24b802f0afa14e429485b680b300e401988bd092e00bc35785ab097e169c1d783fd0afa0ac454b843900b217b4118821d06de003442385310219016621c81cf10fa0074013813b018900e60198177092e00bc19781410afa11d41d781670776012c14e81cf003a016a019c17700660d4406e803900b20cbc0a081d70b4e1aea02cc18f00660d4406e83310ce2121c1b84039831e00cc09083310ce213ec17f8058806704840c783310ce200cc36986d100f600e425580590396148443640598746016203dc76b02da003201cc0330da604840c783310ce205dc01c8485086e12e41dc851f0d7616dc3fe82710336065468a8059915222cc01788c5116a153402c80171a7a23043e388f31a4501661a083cd114a230413c8adc807304840bb80390d3a1aec2d585a7097202d201cc4ff0da604840c786710012079412f887b00720164275837080b31b44664886d01720e8c45980b1115100e62b484b90a3e36642db805908cd00ce090818f0ca2194c2b48177092e00cc03d847d086e12e41dc81410a3e16dc01c8d990012038427280df00b309c402c40398d3a00e203dc033095610da019c121031e194419886530ce219e430686210d5a1aac25584fb00f609946c3803280f708f418089070a9a00bc459807b0dc20cdc1a683170f8e23144548609118101ee2b4807b0b2a138c2db819f005e231445288a9118222ec07d851704f200fc0d44121831e194432981770696389441e84e709ca1344271828f06e2003400d802101be048421b89350cf2098c35686ab10f606462ed8054831f125c0c4418d805e23120c4c56908ed05de3ce81771166125c32784770ad222f429c802f02f60eec35386a3031222940878167009506261d188b50cba00bc46286ef045d05de01784970c9e11dc2b488bd0a7614e432e879d021602ba025c29d0eee24c402582fb0e9221f20b3c2270776087a0aac02f03960554290857c82af231445d88c11162348c3b881ba82ab15f4071822c828318fc25c89428273254c02b892d095a235a02dc6bb053a12fc02d412f84d60052096c1cb0b6e14e40cc83150af904a60e58a9707be12fc32a410b892e00bc1d7857d08ea14f429f82b1011e01c4089810b0cfe041c094410b83962a5c1fb810b097e027c2f485b7025e2e02094c1cb033a19fa089c4391079043e1b981cb092e00bc0878db50afa148407185b7062a04ec35784b91b720ff40c68256821f00bc46283a3116a1bbc0bd8373039622a432e854d0ad206c415888bd11761c344438893111a1ecc40b81130b6e1abc25f83fd070214c40c6810e82271f4401788c50a5a0d04285849b098a173c17984d901a60ffc2008a53039e0f340f881128237072c01788c5092e1534483867f06fe0ccc3578107023614e42d18db50a121ba4460833d12a9046e2db819d0a4214fc2be410b952e0f741fb84bf08321aea06fc4b9095611a2062c65d015d02d636988a907460ff418083e71b0e06341b880b9116602c645d88b5114a145c44140af918a020e10d88a480731aec01c84b90b560ff418082650a4a21fa01cc039005215e2032c8b515ae229201cc0390a7611d435d86b5005215a4070826500f21304032806b87760eba032c0df0b0610e422a863280731aec014803904ca0c042bd85ab07f900e635d80290a4a11142bd84b9086d00ce1a780e109ce0dc2014c0290956046c0358d91006631cc137403380d6046c43a83b104120e9c01484ab08ea00cc3fe82cd0d7601f401c8129016a121411e825900c900e613185c907ba0afa019c3b1074e) (ReplayFast.packedGroup 6 0x41a185a91895012e0d781928067000400188b700630824462402185460a9c397401b809a0652000c0690dd2230433380010a9a1c343b88094800300c43ce807f00d2012c01988bb0002020445e808311520e5c04688b306963894088861f01862e04243893504c621ec11e82370042006c127803f1182080427c84f7098602ec42587a304fe0c241ba8190817701a4025803311760004018879d010222f403f808311520e5c04688b30222187c0618b81046e003c1d188b51182199c3748201019a09ec5b68b390d8e221404a855716ba02ec07a87571122262204ac8c1006622ec00080310f3a020445e807f010622a4034827b0d8e0e5c5b6804b011a22cc1a58e250222187c0618b81090e24d4131823d046e003c1d188b50cce1ba410080cd007e1c3430488870f361f4413f82c90612186a046c8c10cce1ba410080cd0a2e00fc0aa80fb012a21e416a808d0d8a16fc1858d04819b159c2018de10e19025601f827b066a212c3a18138811b20a4410874302720eaa041c32f09f61dac0618083011a00e42d382dc811b030c66684f703be07440f6824e8107333427a859d03a101fe0348001006622ec3ce804b0dd223042de862300fe22a401f8d39067a21044248557074621343fc88b501fe145c21982b709d202ac3488cda80ff23040348033117616f40258623041a00043ce86e90cce09ac14d83a3116a0d041e681bf00fe21143c38cf303f6057a019c0310f3a020445e851f00660ee432580f302ae15a40bf403380d200c43ce8081117a000401988a90a3e12e402581110dd223043338705067a153449f85af038a21ec3fe859505620abc35c80c315f61a3c18288f102fa22ca040c04b022201a446086670105012e018879d000222940e58081011a22f429080e3062a04ec0ab804b10da1b7c1b880950036241c02e81970a4d012e0258274811b00c4000808100d222a400988c104020e8c45a86e90cce1594691833d14ae221c449888d0fa21ecc4228adf16da179c1ff8407011a22ec459895309560d6c3074081800200c40e580cd117a14840718081027503360188059117601a437488c10cce101c2b2850f01c9016613a805901990396262812c806700c4017800109720334019851f056224fc2d781c50b2902ce1d1832f09720ee40a080cd07360ff40bb8555042a16d2040c0e3199a0202054c6f507d9022e1e1834106f60bdc2c282b310ed00c603480310115026e45a834105c901a600188b7036e0002018c003116e00044608031118a199c374855f0e16221c44688910476211441b8069053622cc100801317260cf42f386c5146a22f412988bb0b0e10f2046c0a9118101a601888c50abe1ba438588871256000c45b80010746014e65888b48063000c45b83b10003000437488c10cce22c41058003116e01a404680530062229405987b90f7e234c476873d0f6223844468adf0e1a25742a685570ace22f432588bb072e00fc59c8b6d05260a0443c8cdb10020c2c3c8893904a206841ea818301ee04fc3ac4031800622dc458800100d2014c04686e90e0a23040e580e511660ce40de80310a9a22f43258521072e026a072ce2502160f5c1a4409b8dd22304333820b15260af404d87b90f7e15342ab85670f5e226c47688e10b662b7c5b68581100e2cec30e87730e4902f629081cb02ae06c40bf80f280a7023446086670416000c45b8c0f0abe224c44687c3108a03e454988a5116628d405e83370d8e295c2e885e50c420e5c02984bd07fe253c23440bd9182303c44987c31215023613586e91182199c00188b71a720cf4046884b0a9a157c2b288b50f8622f407c8a93114a22cc13a81cb0a420452034c001118222c4178829a808724ac46085bf0b822d742c3872d0cda2ffa018c66701aa257447f8cce8003059446288b11182082c00188b7117a00bc01483a70b7a22d437a833b0062189402180691176144c2c38433024e10ac265808d0cc202f400082a504821d6c26440bd817a0c3a046c8c104162c340728ca3109501a646086250dea16f445e820b129e01a454080b901a202fc07286690cc202342f1884101fe2e84114408d88760ffc3f38bc709860232072c0bf01a20cec37a88c104162c34420884b0fa203fc3d981590e5a2b7c150870107a21cea034c8c10c4a0cec37a85bd04161ee43e087bf0fa203fc114877b11c2130c57f8b6d0bc619a41ff8bc709e202e407281a503660a1c1e78646806322c44628003116e05941d388b5117a0a6c1e6803118962292018c29b079a000c45b88a9065e22c419d86f5118200a42de802f0416067445d86230062291c06880690cd2198416487d50f0e10cc6698ba080d31bd446085bd00fe33cc42088450fa20e64164815b080601a20cec63f00ae117c21789d682cb231445888c1005e05940e9419580a625520c7cdc314c501a603484a10915056616881590739033e45888b3019e22f20b6c2550185059e25c81cc82af15bc4154155807e1e6c3d08609141604e607d82990a2e0fc2096cb730e190486255847c823723041cb88bb080e389c2f141158e8e0f5c33f410f827209d2086c03f0531042e33f8349020e2692079c4b909560b0402787dc819f033c2e18b7c81c31de435a40df8dfa31a204ac0951bcd03163ba83b704c636ba05ac1cb0b6d02c60a7867e8153)) (q (ReplayFast.packedGroup 6 0x20d4c6890001069e0fb8000833f08e40004125824a0002037c06f000106761458000832f131c00041958c7a00020c9c6750001000e001883e832307cc000418d8b3200020c4c6430001061e0da8000830b088c000418388b200020bfc45b000105de241800082eb10540004173835a00020b7cdb3000105b63f0800082d3109c0004167844a00020b2c863000105860b7800082bf05a4000415b900600020acc3db0001023e047800082af0f240004155887200020a8c58d0001051e2c18000827f103c000413b88fe000209ac5dd000104b66da8000825709f4000412984220002093c161000104865a5800080830104000411d84560002081c1030001046e0b98000823318dc000411593660002088cbdd0001043e43e800082171c8c00040f993b2000207bcd9d000103d66a7800081e72d2400040e9945e0002072c46b0001035e2bf8000819b27bc00040cb8be6000205ec231000102ee10e8000813718e4000409588460002046c67d0001022e2f68000810f17ac000408388520002040c5ef000101d62fa800080e7173400040698b960002031c3610001018631d800080a719ec000404d844e0002021c41f0001008e000840f0872069c1a588051c4a229407487e3004610dc5c08679088a18dc23b85550ad2203c64784bf125d00c60008e250872103c0d3849106c210dc24c827d173e19e406d81051296151c23b402b899e07f2008c8c50f3a00044588011114a038c018804d05f600ac10e8042809b0004458801102f6229418d86e911660e8c45d88b506820f342af804d0e1e19ac3318053105e144c2c3889519be22843eb828680a71f44495808a809b157c45a83cd06821ba4443888f0fa224ac030837b07320bdc15983c317f60aa40a187ff15da026c33584050efd00c600080e3087212bc4f788030ece0032008c8c50f3a0044458800111661ba41d188b500621f8c04188ba80470004061821d0fc610e420788630bba17cc2b484cf09da008c35787dc8087000420784151b6a048c132403180e622ca016c001029a103c1b0837f03ee1ad2008c001022210e445888a9095e27bc1138b7f0b060dc40b68c8080071754000c011117a00043ce8031005a2304000879d009a0ebc4588015040a000c374855f181e061c443888d112208ec4268845106e2c3433280431176102c2c384c90879010e026802d00021e741d788b1002a010c4528003181e224c3e188c1040a157c374818707fe221c2de8343116a2a0411480b909862f1a021c8c1040a05ac001402d80021e7401880010f3a01341d788b1118200541028053114a0d0c45a833b0006303c44987c306d202fc068888d108a221c49586f5005a22ec1cb806300861784114865f0b0e132c6ea402d918200043ce83af116200541028343116a0cec0018c0f11261f0c1b480b9110e24ac37a8e250022253c00d84ab18de04ec139800d1b7610845cb802c80a7013446080010f3a0ebc4588015040a000c0b58030809b22cc3ce8001041223140018c0f110e24ac02980810f3900ce01b8448802300cc51a80038006004445e40038002000c45b8343000201a40bd88b500ea260c4588003116e072c46080d5028e1f043df88fd11c201344598209118a15941bf890702360f7c4a98166809b00040bd88b1031a230406a8bad0aca1ee443987d10cbe199402640698002000c45b8343118222d403a818d00d222c40a38781114901d646080330aca01a445880d511f621cc3dc865f0cca1f44026829a80d300040bd404d86761bd400083cd01220dec173808c805b38941318555024100463ce802d03961484000837f00d200b40268001075e260c4588111118222cc42a87b90f7e23b439e88e100ea10ec05e85bd0c4a091c04380110bc501d6460804d000200b40188521075e22c40e588b310aa1ee43e888ed06721ba44c183971176018c03a854d152a197c1a188b5079a035c69e83cb011b076c08f4075918221543dc892b0fa223b419c86e9000216cc2c08343116a0f3406b8d3d07961c940ed8649023d018e33280cc805b000403183af11620d0c45a804d114a230410280c706d61efc470873d0f821dec3dc884d0a3e0fa41bf84b9011a15342b4804f153e1ae431084ab0d1e16f42ff86010bc610c412283ff08c201d4016408d8972081428f826b0c9624fc2de8625161a178c32e83ff0d7213e4347812b019617fa031c00100c605ec4584083879a0d0401f851701f622044bf87c70f9a1f4c50583c107310206000834280c723040268205072e0fa445288bb018e00fc1b587bf0e7a081c14082e10a2e018a03acb7b00ea06ac0ec4063818e2304102836b0f82282c0008b4100c604640ba807480ff036c082811c809b01344544069920e2a5c09481c8809b1e740008313031a013429081cb07fa055c03f829b117602040348189010502064608001075e0d0c45a834100fe22c418981cb07fa0ef429081570dd216f43118433010221044438cf501061534386865f0cca02344b8837d109e03c43c2813502be07540a8408d8682092c124811f17422ab2041c5210b66066c4e58594810310cc46086230b7a0d0437480010fa2213419589bf12e217fc26684cb0c92092c12480eb030a336c06882d680ff072c0874069866201a2026c00105360ebc458804d114901a62a18488809b) (ReplayFast.packedGroup 6 0x5e0978011800600444588017000a22ec45988a906720e9c10488b503fe0f343db87c70f96233c3e9873d1ab227e4068803d0e01005e001800500c2014c0d8832f0d7a123c13440118006001400888c5117622cc4548c0f048e221c11d884d05f9004e0ff80fc802322f400188b1000a018419788c51166303c443892b00220d2445a8063030a05dc17b82691be9004645980051176231419780610686303c4488837110e23b400b83e101a202fc0f881f9052a1cac11e861d1676144c2c38cde800b004401780110762004c00a88b10022001410483a7011222f2009c8b1000622cc00288bd0026004400d88a9074e091c080401b8006026c008805300ae0cbc070869e8027004c01780108027004c1d880108027001445288b1009622f2002c0430022026c0b4805306b2020406f80048023231400d8011029a000c217801b12a609d425c809b153202d429c857c8023000c00e8011117a229400d84b90136008c05781a30cba204c0bf811d0d6608ec19187fd06a221ec20c847308ea040c2be8945002606640cd828d1165008e001815f01ea0504010c3030831004600e801b114a22c445e838d00221e04035401d829a006e4628003085e04cc4a085230306157c4358587063222441de883702ae044424f86af18a2167a00bcc0f11261f0c035401389722b942da4011813600c2002c06908ed000e00b88150f3a00b400280031c4a005c0478013069625540aa813f097e024c027801d0259001600b8003075e0014016801504d6389409f8011017a046402f802304c621ec64784bf0666027c0c880708023005c001801102aa2e040878027019500163ce8003002e2314002801702e6000c255802d002222f471281550972035c0b0861f08ee02bc0068b770a7a197405340178f3a00a446288b1002e22ec00882911179005e3ce8017118a00ac4a980030036072c0568289095600440aa80ed012a00940654017918a22c400b88a5002222f4001817900290076407892e802f005c3ce84ab0061005e45888a50022313c45e40058dd20d2c2e881c700ee023c71284ab018a00142b2870b110e24ac139800c800b004445e4003804200bc3ce8005002e007401b80030042072c0088155027e04b409a8041022a02f408c81911bca0272001c471002222f4462879d000a159401b88bb11660e8c45a83cd02f61ba40aa813f008219743868887111a1f4440b84c50a1e01141bd849b0b9e0bcc15480d3000500de3ce801d004201f200ec8b3003a22d41e68341114a231400888bd12fe062c3e3401d8f3a0e8c0024017800a1e74010801c800b2314458805900f622d445488b3079a0ce43748011117a1e74010813f0aca03545d6809110e61ee43df88d3048608fc00b87d10e7a0dec1cc8645028605140418031023e001445d840100ce00dc1018730810707fc2d0866b058a232c0ae407b80f622a44588011117a1e74459808311760d0c54987c111fa083a041c02102aa12e40b080d708ed01ee23888b111661ba400888bd0f3a00840aa813f00f60cfc5d688d3111a257432e804080f7004445e88a50aca033a02cc79d11622314010805900f613ec4598011117a011c452878115a10166197802109f622cc00888bd097205fc02c804f114a24bc2c0809880fb04fc0ce401d809a055427d80cb002202cc197810f003a04a203dc4fb002205540724047865e0644483815900f500ce2048032806312e41bf80630d790086010802d918a00ae4a080118f3a00a40084013973e20d2008c79d002600ac462801106be00c401685210396011c4aa805180ee149a016c6e90056007c7128155027e014421b8445005a1a3c32e8c191649014609f802b0086148c0cf835b099e2fbc4aa4031802600c4015402d826a124c095402b8042014400888c5005a0dcc14d8e2502aa01f432e89cd11261f0c50088b5005604b203ec16d06e60a6c135835f026a124c21b812a805b0044452879d118a00b40ca81f102d50146009802180521e72009c79d118a004c008835f1166008409f81550a42072c0a68051005a01f421b86330da203e411981e502ea12142b481a70d4a16e203ec521065e05bc48380db124e0d22016c13b005901460a68521027e055409a8165009e046c2dc85b3097e1a942c7843700fa097c242402180221ba401081f107c100861af8195035e224c3e18a9311520cbc09d8155027e033414a829d12420954028800d00fa05241a44013918a044c008835f0dd204340f888b3114a292c3e087bf11a6282c3d8888d028e22ec1f080130cba022c096804f0e1a14b4267856709ee312c28b8139014a009407383d307aa021401a8163014224e401082d0802722ec09f81f114961efc39e8013027e048c0aa808101060d7c0a8894705ba05bc6b38543097e03dc03e85690b1e052c42f8348802722a40d38013007e0a1435a4147969a05b2086c0110dd222cc452869911a622343e08a0b0f7223b40638147117604d432e870d021a04fc0a388bb065e03ec0c78138821b04344544113802223140ca813b005a07c41f088b280231e7400888c4804738940aa86e480230044458834b0046038c04785d117020e8c03b80bb1ace044c0dd8153036906ee0478549036b003408283c480031d240004113822600020d8c875000106be1758000835b0bec000414d829a))) (q (q (ReplayFast.packedGroup 5 0x25bc2af834b0dd222ec1d18513116a161c21980ef146a002c1c282e30d2222f441784a1094e038c4878b81034a046449c83b5020a04244a5852d02a500560248008802703a40384007800e003e0db8008800f000c003826b002600240028015039622ec45983a3048e22d400780bd06de046404e8907155614c402e850b0a4204c445e80f108662a345c18c90801f22cc00980150012001445d86e9035a22f46e68009074622d41b886dd16fe143c00184c5001e1594374801707fe100403a865d025a1c34520852d110e030452980a8802f13146d44015800e002400288bb1166229400d83a3002d001e00a801300120014454804d00c2065c07a832f0252007402d8007003206a40c9401d8042000a009c011002622cc00483a3116a000c1238587113a32c200dc17b0011005e0018247116a1edc1e687c70f9606e43e9873d06f60b0c14140138026005600180091152056c026800500c2059c000810f001a038c0c3834f0319004e45488b300120e8c07a823d00c9004600288ba8017000c2198587047621344958c550a0e362c44a400980060054009801f0022072c002802f002e0d241eb8907016219fc191833304ce041c3a3800b001214840768b60802f000c01781cb00c60dfc48383dd07be2a5c25f8051063a148420c847308ea15f417a40138006004445880151166001445d801b002e004c454401b800622cc00288bb003a22a43b083b300060ce43db83cd0f8e233c3e988df13a60dec06880bf03ea03ac5d840158036000c45888a5018e004400288bb002a00fc4b784330a2e008c0ff806b147e1f043df81a103561fe439e82b708960a0423d82450729008e00185170866031c01f806306fe0d0c45a833b11f6299c3dc87c1034206ac42687f9056e112c24f847b0d720e5434782f8803722c445988a5000a22ec34c87b90f82282c001823b018e10cc07d851718960a6413b8505022e006c1e9803504921334397401d80060dfc0318061024e007c0c28213032212fc14a806d02e1006e0d58b4e802f00bc03080468023004400b83a70145005e6f18011917a000c00b801106e6001400d801f116222ec14d85130ec210cc2c381b1074e08246bd88b503fe0cec171801d0d1e07843e187d700461fc452f802515020cec06880bf0e021cac1e8874c804b000c12085c503c5008e001823b109a35bc36284e8803b000c0b483590362014c00f8005024a18440a787fd0d72130404b8079038e0fac15c81e70215006e00b801106e6001445288b111760a6c28e8208802f005c0018005118a22ec37487610a2610cc2c380ef0d2a1a442af8975070a153c0d981a50c99) (ReplayFast.packedGroup 4 0x229428b80030022001c1b9829b0c4e229400483af0e0a0e8c45a84330156003445e80af019215940d18bdb0cd6198c40988190b16200407f87b500661cb2006c0070012003405e8cdc801b000c2198009000e0dcc14d88a5007e189c135800500be003411e80190fe20adc1ff801506de030c06e80730242004c065800f0d5a005a00ac00700122e0400a84d1023100660018009000e0e8c45a834b0fa208ec126801506de030c03981ef053e004c007838901e22fdc28385050e361b244df40138012004c1d740178442001a00ac00b0012001c1d780051702046445f87fd002a00e42b7856900e211dc007803b07f9005600380091702002c27984f706ea021c04586bc801b000c0038373053609ac002805f00160024452803f0c4e0ebc00687990fe20adc1ff801506de030c06e80730242032c04686ad00e2003c02a83fd043205f200ac00b0012001c1d78b81031207c405d827f1ace0c2427b856f064a01c4007400d800610cc004800b000e0e8c45a83730536189c00287d1047621340c086030c0a03c42dd86c70d8a14042c0871b04da26fc09e829f078a01bc08c800d04ba2e0443d8015007213bc03a401580160024003834b0b6616d40c686b106e9003e0058007152e0fdc1fc82168017003c0018009000e005400f88a9000a)) (q (ReplayFast.packedGroup 2 0x1c004800b000a072c04788bd0aca22ec21984c50a1e004405c80d91bca0dbc5208bdb000219742c0812101e60b1c2da40118006002c00483a30396001c00f808f069600145c08119076a041404e86d1021204dc05b837502a6151429f85b4801f002c004800701c606b4290807f031202ec127400d8022) (ReplayFast.packedGroup 0 0x1e7400483b1118a000c374800d001e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h120 h122 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,Z877,Z1723,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z994 u28 28),(R u37 Z1910 37),(R u120 Z2793 120)⟩,⟨(R Z514 u3 3),(R u71 Z1172 71),(R (R u43 Z2191 43) u59 59),(R u121 Z3149 121)⟩,⟨(R u7 Z722 7),Z1381,Z2382,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1753,Z2647⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,Z1025,Z2022,(R (R Z2858 u103 103) u127 127)⟩,⟨Z574,(R u120 Z1215 120),Z2262,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u14 Z759 14),Z1499,(R Z2460 u64 64),Z3514⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3775,(R Z162 u3 3),(R Z162 u3 3)⟩,Z921,Z1833,Z2700⟩,⟨⟨(R u14 Z447 14),(R (R Z4155 u60 60) u124 124),(R u14 Z447 14),(R u14 Z447 14)⟩,Z1076,(R Z2059 u103 103),(R u57 Z2924 57)⟩,⟨(R u14 Z602 14),(R u57 Z1248 57),(R u101 Z2313 101),Z3338⟩,⟨Z790,Z1556,(R u57 Z2497 57),Z3569⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3809,(R u14 Z261 14),(R u14 Z261 14)⟩,Z958,Z1866,Z2760⟩,⟨Z481,(R u7 Z1135 7),(R Z2143 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u14 Z665 14),(R (R Z1309 u28 28) u30 30),Z2346,Z3410⟩,⟨(R u1 Z830 1),Z1590,(R Z2563 u58 58),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,Z1727,Z2627⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,Z999,(R u37 Z1915 37),Z2797⟩,⟨Z531,Z1182,(R (R u43 Z2196 43) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z733 71),(R Z1388 u92 92),(R u63 Z2392 63),Z3483⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1758,Z2663⟩,⟨⟨(R u1 Z401 1),(R (R Z3996 u60 60) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1032,(R (R Z2034 u39 39) u56 56),(R u120 Z2895 120)⟩,⟨Z581,(R u120 Z1223 120),(R (R Z2273 u107 107) u124 124),Z3318⟩,⟨Z768,(R u94 Z1531 94),Z2474,Z3525⟩⟩,⟨⟨⟨Z179,Z3782,Z179,Z179⟩,Z932,Z1842,(R u37 Z2716 37)⟩,⟨(R u14 Z453 14),Z1086,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨Z637,(R u57 Z1254 57),(R u101 Z2322 101),Z3353⟩,⟨Z802,(R u63 Z1563 63),(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3821,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z969 u67 67),Z1870,Z2772⟩,⟨(R Z488 u78 78),(R u7 Z1145 7),Z2154,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R u14 Z675 14) u30 30),(R (R Z1313 u30 30) u58 58),Z2356,Z3432⟩,⟨(R u65 Z845 65),Z1606,Z2580,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z887,Z1731,Z2639⟩,⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1008,(R u101 Z1936 101),(R u63 Z2817 63)⟩,⟨Z546,Z1193,(R u43 Z2227 43),(R u94 Z3193 94)⟩,⟨(R u71 Z742 71),(R Z1392 u92 92),(R (R (R Z2429 u103 103) u107 107) u127 127),Z3501⟩⟩,⟨⟨⟨Z154,Z3759,Z154,Z154⟩,Z910,Z1765,Z2677⟩,⟨⟨(R u65 Z421 65),(R (R Z4031 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1050,(R u120 Z2049 120),(R u120 Z2904 120)⟩,⟨(R Z593 u92 92),(R u120 Z1227 120),(R u37 Z2281 37),Z3325⟩,⟨(R u14 Z772 14),(R u94 Z1539 94),Z2483,Z3531⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,(R Z943 u3 3),Z1846,(R u101 Z2732 101)⟩,⟨(R u14 Z457 14),(R Z1101 u30 30),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨(R (R Z647 u69 69) u78 78),(R u121 Z1271 121),(R u14 Z2333 14),Z3386⟩,⟨(R Z806 u78 78),(R u63 Z1569 63),(R u121 Z2529 121),Z3589⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3830,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z974,(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨Z493,Z1151,(R Z2164 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z705,(R (R Z1338 u92 92) u122 122),Z2367,Z3439⟩,⟨Z864,(R (R Z1630 u30 30) u64 64),(R Z2589 u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1749,Z2643⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R u120 Z2833 120)⟩,⟨(R Z570 u28 28),(R Z1205 u56 56),Z2236,(R u63 Z3225 63)⟩,⟨(R u71 Z749 71),(R Z1470 u30 30),(R Z2456 u64 64),Z3508⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,Z915,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u120 Z2685 120)⟩,⟨⟨Z440,Z4105,Z440,Z440⟩,(R Z1070 u69 69),(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z597 u92 92),(R u57 Z1239 57),(R u101 Z2304 101),Z3333⟩,⟨Z776,(R u94 (R Z1550 u78 78) 94),(R Z2487 u128 128),Z3563⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3793,(R Z188 u67 67),(R Z188 u67 67)⟩,Z950,Z1858,(R u101 Z2742 101)⟩,⟨Z469,(R u94 Z1116 94),(R Z2138 u58 58),(R u121 Z2941 121)⟩,⟨(R u14 Z657 14),(R u121 Z1279 121),Z2341,Z3395⟩,⟨(R u1 Z817 1),Z1581,Z2545,Z3613⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3839,(R u71 Z321 71),(R u71 Z321 71)⟩,Z989,Z1905,Z2786⟩,⟨(R u43 Z500 43),(R u71 Z1165 71),(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨(R u7 Z714 7),(R (R Z1365 u28 28) u59 59),(R Z2378 u78 78),Z3452⟩,⟨Z869,(R u94 Z1635 94),Z2594,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,Z1724,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z995 u28 28),(R u37 Z1911 37),(R u120 Z2794 120)⟩,⟨Z520,(R u71 Z1174 71),(R (R u43 Z2193 43) u59 59),(R u121 Z3150 121)⟩,⟨(R u7 Z723 7),Z1384,(R u43 Z2383 43),Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1754,Z2650⟩,⟨⟨(R u1 Z389 1),Z3944,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1027,Z2024,(R u120 Z2886 120)⟩,⟨Z576,(R u120 Z1217 120),Z2264,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u14 Z761 14),(R u94 Z1527 94),Z2462,Z3515⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3776,(R Z163 u3 3),(R Z163 u3 3)⟩,Z922,Z1834,(R u37 Z2703 37)⟩,⟨⟨Z450,(R (R Z4159 u60 60) u124 124),Z450,Z450⟩,Z1077,Z2064,(R u57 Z2925 57)⟩,⟨(R u14 Z605 14),(R u57 Z1250 57),(R u101 Z2316 101),Z3339⟩,⟨Z791,(R u63 Z1557 63),(R u57 Z2499 57),Z3570⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3816,(R u14 Z262 14),(R u14 Z262 14)⟩,Z961,Z1867,Z2762⟩,⟨Z482,(R u7 Z1137 7),Z2144,(R u121 Z3040 121)⟩,⟨(R u14 Z667 14),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u14 Z2347 14),Z3424⟩,⟨Z833,Z1591,(R Z2565 u58 58),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1728,Z2632⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1000,Z1931,Z2798⟩,⟨(R (R Z541 u67 67) u107 107),Z1183,Z2223,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z736 71),(R Z1389 u92 92),(R u63 (R u43 Z2394 43) 63),Z3486⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,Z907,(R Z1760 u97 97),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z410,(R (R Z4014 u60 60) u124 124),Z410,Z410⟩,Z1038,(R (R Z2035 u39 39) u56 56),(R u120 Z2897 120)⟩,⟨Z583,(R u120 Z1224 120),(R (R Z2274 u107 107) u124 124),Z3319⟩,⟨(R u14 Z769 14),(R u94 Z1533 94),Z2476,Z3527⟩⟩,⟨⟨⟨Z181,Z3783,Z181,Z181⟩,Z935,Z1843,(R u37 Z2719 37)⟩,⟨Z454,Z1089,(R u57 (R u43 Z2076 43) 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z638,(R u121 Z1265 121),Z2325,Z3382⟩,⟨Z803,Z1564,(R u121 Z2519 121),Z3577⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z3823,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z970,(R u37 Z1876 37),Z2773⟩,⟨(R Z489 u78 78),(R u7 Z1146 7),Z2156,(R u57 Z3110 57)⟩,⟨(R (R u14 Z676 14) u30 30),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3433⟩,⟨(R u65 Z849 65),(R (R Z1627 u28 28) u30 30),Z2583,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,Z891,Z1732,Z2640⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u63 Z2821 63)⟩,⟨(R Z567 u28 28),Z1194,(R u43 Z2228 43),(R u94 Z3194 94)⟩,⟨(R u71 Z745 71),Z1393,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3503⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,Z911,(R u43 Z1773 43),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z4047 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1054,Z2050,(R (R u120 Z2906 120) u128 128)⟩,⟨Z594,(R u120 Z1228 120),(R u37 Z2285 37),Z3327⟩,⟨(R u14 Z773 14),(R u94 Z1541 94),(R Z2484 u128 128),Z3534⟩⟩,⟨⟨⟨Z185,Z3789,Z185,Z185⟩,Z945,Z1848,(R u101 Z2734 101)⟩,⟨(R u14 Z458 14),(R Z1102 u30 30),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨(R (R Z649 u69 69) u78 78),(R u121 Z1274 121),Z2335,Z3388⟩,⟨(R Z808 u78 78),(R u63 Z1571 63),(R u121 Z2532 121),Z3591⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,Z977,(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨Z496,(R u71 Z1158 71),(R Z2166 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z707 7),Z1341,Z2369,Z3443⟩,⟨Z865,(R (R Z1631 u28 28) u64 64),(R Z2591 u122 122),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1750,Z2644⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u120 Z2836 120)⟩,⟨(R Z571 u28 28),(R Z1206 u56 56),Z2238,(R u63 Z3231 63)⟩,⟨(R u71 Z751 71),(R Z1471 u30 30),Z2457,Z3509⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,Z916,Z1818,(R u120 Z2686 120)⟩,⟨⟨(R u14 Z441 14),(R (R Z4111 u60 60) u124 124),(R u14 Z441 14),(R u14 Z441 14)⟩,(R Z1072 u69 69),Z2055,(R (R u120 Z2910 120) u128 128)⟩,⟨(R Z598 u92 92),(R u57 Z1242 57),(R u101 Z2307 101),Z3334⟩,⟨Z777,(R u94 (R Z1551 u78 78) 94),Z2488,Z3564⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3794,(R Z189 u67 67),(R Z189 u67 67)⟩,Z952,Z1860,Z2748⟩,⟨Z470,(R u94 Z1119 94),(R Z2140 u58 58),(R u121 Z2942 121)⟩,⟨(R u14 Z659 14),(R u121 Z1280 121),(R u14 Z2342 14),Z3397⟩,⟨(R u1 Z823 1),Z1582,Z2548,Z3614⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z991 u28 28),(R u37 Z1906 37),(R u120 Z2790 120)⟩,⟨(R u43 Z503 43),(R u71 Z1167 71),(R u43 Z2175 43),(R u121 Z3136 121)⟩,⟨(R u7 Z716 7),(R (R Z1366 u28 28) u59 59),(R Z2379 u78 78),Z3456⟩,⟨Z871,(R u94 Z1646 94),Z2600,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3670,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z879,Z1725,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z996 u28 28),(R u37 Z1913 37),(R u120 Z2795 120)⟩,⟨Z522,(R u71 Z1175 71),(R (R u43 Z2194 43) u59 59),Z3158⟩,⟨(R u7 Z725 7),Z1385,(R u63 Z2385 63),Z3477⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,Z1755,Z2651⟩,⟨⟨(R u1 Z392 1),(R (R Z3957 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1028,Z2026,(R u120 Z2888 120)⟩,⟨Z577,Z1220,Z2267,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u14 Z762 14),(R u94 Z1528 94),Z2466,Z3521⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3778,(R Z164 u3 3),(R Z164 u3 3)⟩,Z924,Z1837,(R u37 Z2710 37)⟩,⟨⟨(R u14 Z451 14),(R (R Z4165 u60 60) u124 124),(R u14 Z451 14),(R u14 Z451 14)⟩,Z1080,(R u57 (R u43 Z2067 43) 57),(R u57 Z2926 57)⟩,⟨(R u14 Z609 14),(R u57 Z1251 57),(R u101 Z2317 101),Z3341⟩,⟨Z794,(R u63 Z1560 63),(R u57 Z2503 57),Z3572⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3818,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z964 u67 67),Z1868,Z2770⟩,⟨Z486,(R u7 Z1139 7),Z2148,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨(R u14 Z670 14),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u14 Z2348 14),Z3425⟩,⟨(R u65 Z840 65),(R Z1603 u127 127),(R Z2566 u58 58),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3689,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z883,Z1729,Z2633⟩,⟨⟨(R u7 Z343 7),Z3876,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1002,(R u101 Z1932 101),Z2804⟩,⟨(R (R Z544 u67 67) u107 107),Z1184,(R u43 Z2224 43),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z739 71),(R Z1390 u92 92),(R u63 (R u43 Z2401 43) 63),Z3488⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z908,(R Z1761 u97 97),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z415 65),Z4025,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1046 u5 5),(R (R Z2036 u39 39) u56 56),(R u120 Z2898 120)⟩,⟨Z585,Z1225,Z2276,Z3321⟩,⟨(R u14 Z770 14),(R u94 Z1535 94),Z2479,Z3528⟩⟩,⟨⟨⟨Z182,Z3784,Z182,Z182⟩,(R Z938 u3 3),Z1844,Z2722⟩,⟨Z455,(R Z1097 u30 30),(R u57 (R u43 Z2080 43) 57),(R u121 Z2935 121)⟩,⟨Z641,(R u121 Z1268 121),Z2329,Z3384⟩,⟨Z804,(R u63 Z1566 63),(R u121 Z2523 121),Z3578⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3824,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z971,(R u37 Z1885 37),(R Z2776 u56 56)⟩,⟨(R Z491 u78 78),(R u7 Z1148 7),Z2158,(R u57 Z3111 57)⟩,⟨(R (R u14 Z677 14) u30 30),(R u94 Z1319 94),Z2361,Z3434⟩,⟨(R u65 Z851 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2586,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,Z892,(R Z1734 u33 33),Z2641⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1018 u92 92),(R u101 Z1938 101),(R u63 Z2824 63)⟩,⟨Z568,Z1196,(R u43 Z2230 43),(R u94 Z3204 94)⟩,⟨(R u71 Z746 71),Z1447,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3505⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,Z912,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z4062 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1058,(R u120 Z2051 120),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z595 u92 92),Z1229,(R u37 Z2294 37),Z3328⟩,⟨(R u14 Z774 14),(R u94 Z1544 94),(R Z2485 u128 128),Z3536⟩⟩,⟨⟨⟨Z186,Z3791,Z186,Z186⟩,Z947,Z1849,(R u101 Z2736 101)⟩,⟨(R u14 Z459 14),(R u94 Z1104 94),Z2117,(R u121 Z2939 121)⟩,⟨(R (R Z650 u69 69) u78 78),(R u121 Z1276 121),(R u14 Z2336 14),Z3390⟩,⟨Z811,(R u63 Z1572 63),Z2541,Z3593⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3835,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z980,(R u101 Z1901 101),(R u120 Z2783 120)⟩,⟨(R u43 Z497 43),(R u71 Z1161 71),(R Z2167 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u7 Z710 7),(R (R Z1363 u28 28) u59 59),Z2372,Z3445⟩,⟨Z866,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2592 u122 122),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1751,Z2645⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1022 u92 92),Z1957,(R u120 Z2839 120)⟩,⟨(R Z572 u28 28),(R u120 Z1212 120),Z2241,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z754,(R Z1472 u30 30),(R Z2458 u64 64),Z3510⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,Z917,Z1819,Z2689⟩,⟨⟨Z443,(R (R Z4137 u60 60) u124 124),Z443,Z443⟩,(R Z1073 u69 69),(R u120 Z2056 120),(R (R u120 Z2911 120) u128 128)⟩,⟨Z599,(R u57 Z1244 57),(R u101 Z2310 101),Z3335⟩,⟨Z778,Z1553,(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3795,(R Z190 u67 67),(R Z190 u67 67)⟩,Z954,Z1864,Z2753⟩,⟨Z476,(R u94 Z1120 94),(R Z2141 u58 58),(R u121 Z2943 121)⟩,⟨(R u14 Z661 14),Z1282,(R u14 Z2344 14),Z3403⟩,⟨(R u1 Z827 1),Z1584,Z2560,Z3615⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3841,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z992 u28 28),(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨(R u43 Z509 43),(R u71 Z1169 71),(R u43 Z2183 43),(R u121 Z3137 121)⟩,⟨(R u7 Z719 7),(R Z1367 u59 59),(R Z2380 u78 78),Z3458⟩,⟨Z873,(R (R Z1657 u92 92) u128 128),Z2607,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1726,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,Z997,(R u37 Z1914 37),Z2796⟩,⟨Z525,Z1177,(R (R u43 Z2195 43) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨Z728,Z1387,(R u63 (R u43 Z2388 43) 63),Z3479⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,Z905,Z1757,Z2657⟩,⟨⟨(R u1 Z398 1),Z3993,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1030,Z2029,(R u120 Z2889 120)⟩,⟨Z579,(R u120 Z1221 120),(R (R Z2270 u107 107) u124 124),Z3317⟩,⟨Z764,(R u94 Z1530 94),Z2472,Z3524⟩⟩,⟨⟨⟨Z178,Z3780,Z178,Z178⟩,Z926,Z1839,(R u37 Z2712 37)⟩,⟨(R u14 Z452 14),Z1083,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨(R Z625 u5 5),(R u57 Z1253 57),(R u101 Z2320 101),Z3351⟩,⟨Z801,(R u63 Z1562 63),(R Z2511 u33 33),Z3574⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3820,(R u14 Z265 14),(R u14 Z265 14)⟩,(R Z966 u67 67),Z1869,Z2771⟩,⟨(R Z487 u78 78),(R u7 Z1141 7),Z2150,Z3105⟩,⟨(R (R u14 Z673 14) u30 30),(R (R Z1312 u28 28) u58 58),(R u14 Z2349 14),Z3427⟩,⟨(R u65 Z843 65),(R Z1605 u127 127),(R Z2567 u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z884,Z1730,Z2637⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,Z1003,(R u101 Z1933 101),Z2806⟩,⟨(R (R Z545 u67 67) u107 107),Z1187,(R u43 Z2225 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z740 71),(R Z1391 u92 92),Z2412,Z3500⟩⟩,⟨⟨⟨Z153,Z3758,Z153,Z153⟩,Z909,(R Z1763 u97 97),Z2676⟩,⟨⟨(R u65 Z418 65),Z4027,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1049 u5 5),Z2048,(R u120 Z2901 120)⟩,⟨Z587,(R u120 Z1226 120),(R u37 Z2278 37),Z3322⟩,⟨(R u14 Z771 14),(R u94 Z1537 94),(R Z2482 u128 128),Z3530⟩⟩,⟨⟨⟨Z183,Z3786,Z183,Z183⟩,(R Z940 u3 3),Z1845,(R u101 Z2729 101)⟩,⟨Z456,(R Z1098 u30 30),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨(R (R Z646 u69 69) u78 78),(R u121 Z1270 121),Z2332,Z3385⟩,⟨(R Z805 u78 78),(R u63 Z1568 63),(R u121 Z2525 121),Z3579⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z3825,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z973,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2777 u56 56)⟩,⟨(R Z492 u78 78),(R u7 Z1149 7),Z2161,(R u57 Z3112 57)⟩,⟨(R (R u14 Z678 14) u30 30),(R u94 Z1331 94),Z2366,Z3437⟩,⟨Z859,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2588 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨Z61,Z3710,Z61,Z61⟩,Z894,(R Z1735 u33 33),Z2642⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1019,(R u101 Z1939 101),(R (R Z2829 u39 39) u56 56)⟩,⟨(R Z569 u28 28),Z1199,(R u43 Z2232 43),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z748 71),(R Z1469 u30 30),Z2435,Z3506⟩⟩,⟨⟨⟨Z157,Z3762,Z157,Z157⟩,Z913,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2683⟩,⟨⟨Z436,(R (R Z4076 u60 60) u124 124),Z436,Z436⟩,Z1067,(R u120 Z2053 120),(R u120 Z2908 120)⟩,⟨(R Z596 u92 92),Z1235,Z2299,Z3331⟩,⟨Z775,(R u94 (R Z1547 u78 78) 94),(R Z2486 u128 128),Z3550⟩⟩,⟨⟨⟨Z187,Z3792,Z187,Z187⟩,Z948,Z1857,(R u101 Z2738 101)⟩,⟨Z460,(R u94 Z1113 94),Z2119,(R u121 Z2940 121)⟩,⟨(R u14 Z653 14),(R u121 Z1277 121),(R u14 Z2339 14),Z3394⟩,⟨(R u1 Z814 1),Z1580,Z2544,Z3596⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,Z986,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2784⟩,⟨Z499,(R u71 Z1163 71),(R Z2168 u122 122),(R u57 Z3123 57)⟩,⟨(R u7 Z713 7),(R (R Z1364 u28 28) u59 59),(R Z2377 u78 78),Z3446⟩,⟨Z868,(R u94 Z1634 94),(R Z2593 u122 122),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1752,Z2646⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,Z1023,Z2011,Z2845⟩,⟨Z573,Z1213,Z2260,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z758,(R u94 Z1475 94),(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨Z161,Z3774,Z161,Z161⟩,Z919,Z1831,(R u120 Z2692 120)⟩,⟨⟨(R u14 Z446 14),(R (R Z4150 u60 60) u124 124),(R u14 Z446 14),(R u14 Z446 14)⟩,(R Z1074 u69 69),(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨(R u14 Z600 14),(R u57 Z1245 57),(R u101 Z2311 101),Z3337⟩,⟨Z783,Z1554,(R u57 Z2493 57),Z3568⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3803,(R Z191 u67 67),(R Z191 u67 67)⟩,Z956,Z1865,Z2758⟩,⟨Z480,Z1125,(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨(R u14 Z663 14),Z1288,(R u14 Z2345 14),Z3408⟩,⟨(R u1 Z828 1),Z1585,(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨Z334,Z3854,Z334,Z334⟩,Z993,(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨(R u43 Z512 43),(R u71 Z1171 71),(R u43 Z2188 43),(R u121 Z3138 121)⟩,⟨(R u7 Z720 7),Z1378,(R Z2381 u78 78),Z3460⟩,⟨Z875,Z1712,(R Z2615 u59 59),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
