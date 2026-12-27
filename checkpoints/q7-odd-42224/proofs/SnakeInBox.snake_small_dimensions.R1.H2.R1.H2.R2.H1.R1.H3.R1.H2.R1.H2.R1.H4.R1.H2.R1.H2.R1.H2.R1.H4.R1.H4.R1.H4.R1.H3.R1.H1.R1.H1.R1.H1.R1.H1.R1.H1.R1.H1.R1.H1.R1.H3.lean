import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1795488 : Store4 := (node (node (node (node (node (lf 286725) (lf 1053937981860438178) (lf 68725718556701) (lf 3506535)) (node (lf 5435957261) (lf 1387137825643986964) (lf 109412288176133265261609002) (lf 94568200896536)) (node (lf 1253401) (lf 175926223028256) (lf 1720444884831944766) (lf 16107601972)) (node (lf 88521357631641) (lf 663631) (lf 3522869) (lf 13893173320))) (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 69825498701911) (lf 3187075)) (node (lf 5570256915) (lf 104466222637210) (lf 139104396091621) (lf 138548666662936)) (node (lf 32437539397651) (lf 55531042054213) (lf 3547567) (lf 16912449590)) (node (lf 6644097059) (lf 132506252353681) (lf 3522881) (lf 15302516836))) (node (node (lf 1237127) (lf 16040452267) (lf 15101321425) (lf 10200743943)) (node (lf 46732801122309) (lf 106115557073053) (lf 132507192107217) (lf 10469818396)) (node (lf 8117414157133615939732) (lf 57729796874249) (lf 3277079) (lf 12885450816)) (node (lf 12148056227) (lf 120960574849172) (lf 3342673) (lf 15033172054))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 15839568068) (lf 14228185172)) (node (lf 117110136283269) (lf 69823350956079) (lf 8523833451) (lf 16107536428)) (node (lf 18144022470681) (lf 1925327) (lf 3391779) (lf 14228676692)) (node (lf 10846928735012479320070) (lf 6376087579) (lf 3375457) (lf 16912449638)))) (node (node (node (lf 1335429) (lf 59926672416811) (lf 123709890977949) (lf 3211631)) (node (lf 3288604689) (lf 12617949332) (lf 1941613) (lf 105563317338136)) (node (lf 18143619751945) (lf 106115624304816) (lf 3187075) (lf 12885426230)) (node (lf 88521223381137) (lf 1712335) (lf 3473719) (lf 125357748158536))) (node (node (lf 10000343173) (lf 4228259887) (lf 52232909938719) (lf 3416479)) (node (lf 29138736029715) (lf 106115557187757) (lf 139104396091565) (lf 10469425180)) (node (lf 102814874558611) (lf 97926681115943859833552900) (lf 3326217) (lf 13087752250)) (node (lf 11476983971) (lf 5704933395) (lf 3408201) (lf 1966287))) (node (node (lf 40133852274697) (lf 1450033) (lf 1013431976714698912) (lf 11543830572)) (node (lf 99516071190675) (lf 139100905971885) (lf 132506990543024) (lf 98967589650476)) (node (lf 4228128799) (lf 12101532530700077023240) (lf 3473689) (lf 13893107776)) (node (lf 11611185285) (lf 1540282755446259734) (lf 3473749) (lf 16912449622))) (node (node (lf 647185) (lf 16174686353) (lf 61029942616103) (lf 15033491552)) (node (lf 7822230220957885309060) (lf 69823216705591) (lf 1711436586065690716) (lf 102266661453876)) (node (lf 18143888220177) (lf 6241787981) (lf 3309863) (lf 15033983072)) (node (lf 11812520100) (lf 1810525) (lf 3514795) (lf 16912466044)))) (node (node (node (lf 1597587) (lf 11068532857727317475340) (lf 139103322218701) (lf 3482023)) (node (lf 11879456905) (lf 30239992635415) (lf 68726792429645) (lf 10201194520)) (node (lf 1261025489527668744) (lf 565315) (lf 3260675) (lf 647222)) (node (lf 106113677861009) (lf 1712209) (lf 3391803) (lf 13422805064))) (node (node (lf 13221666949) (lf 4228243495) (lf 1843297) (lf 3539325)) (node (lf 29139004497941) (lf 103916399665309) (lf 8855504637150434525356) (lf 13087506460)) (node (lf 51129505521691) (lf 8412670172896167502018) (lf 3244303) (lf 116560715481146)) (node (lf 55528357404707) (lf 51132995625029) (lf 3162443) (lf 1695870))) (node (node (lf 13490004101) (lf 11879702701) (lf 7181492323) (lf 1105974)) (node (lf 117110136283283) (lf 9298010295745849426076) (lf 811091) (lf 13087637548)) (node (lf 6375596055) (lf 647245) (lf 3244315) (lf 125357211287616)) (node (lf 15369281669) (lf 1843401) (lf 3408215) (lf 16107962464))) (node (node (lf 9961593105864873607174) (lf 3557187619) (lf 13208337187768711561254) (lf 1106022)) (node (lf 30238650343447) (lf 106115691405487) (lf 208915598770268) (lf 109963242962996)) (node (lf 53328528777233) (lf 14027432133) (lf 3457325) (lf 1597542)) (node (lf 1400875) (lf 68725718605909) (lf 3424613) (lf 1400875)))) (node (node (node (lf 872488965) (lf 130303739076749) (lf 139103053652125) (lf 3506547)) (node (lf 14027202705) (lf 1396149973036613654) (lf 132507057873125) (lf 123155503644696)) (node (lf 10805780617) (lf 1614019) (lf 3350935) (lf 15033172022)) (node (lf 2617548835) (lf 12396576851988690042896) (lf 3375425) (lf 1695830))) (node (node (lf 188423) (lf 12819243183) (lf 12986944728738600452128) (lf 3441023)) (node (lf 46732801155093) (lf 139100906021021) (lf 69826438291503) (lf 116558702215196)) (node (lf 103914386186389) (lf 56630687899719) (lf 3178773) (lf 12483084346)) (node (lf 55528357404677) (lf 1531274456545656852) (lf 3293515) (lf 14227914836))) (node (node (lf 24740957921293) (lf 132504104607919) (lf 13134568226422340206660) (lf 12886007872)) (node (lf 99516071190661) (lf 35738356244511) (lf 8523849851) (lf 11543429164)) (node (lf 12819095707) (lf 1695949) (lf 3440925) (lf 12885934144)) (node (lf 1368103) (lf 6376104027) (lf 3539287) (lf 16107995236))) (node (node (lf 1433759) (lf 3691405331) (lf 7449976939) (lf 16912539772)) (node (lf 47832447049751) (lf 1581121) (lf 139104060407996) (lf 12080300084)) (node (lf 53330676293657) (lf 15906480325) (lf 3391797) (lf 16913031292)) (node (lf 10994736874783114616866) (lf 68725987057741) (lf 3359079) (lf 10994736874783114616866))))) (node (node (node (node (lf 9518817198302440767492) (lf 1053944579064430763) (lf 105180088500219139439820828) (lf 3539303)) (node (lf 2214731785) (lf 1387137825643986964) (lf 16040960235) (lf 98966247473176)) (node (lf 18143619768341) (lf 1441187619047604256) (lf 1720444884026638398) (lf 138550545711156)) (node (lf 106113677910173) (lf 647239) (lf 3359031) (lf 116561655005256))) (node (node (lf 4630683653) (lf 1433647) (lf 53332690001951) (lf 3219847)) (node (lf 10403094675) (lf 103366643761306) (lf 132507057823949) (lf 10201579544)) (node (lf 50031738724379) (lf 46734143692805) (lf 3383707) (lf 1032246)) (node (lf 87650737709102135901454371) (lf 8265082710607389065360) (lf 3547567) (lf 835663))) (node (node (lf 1368199) (lf 12819226791) (lf 15101305041) (lf 10201653272)) (node (lf 83417800140907063963435012) (lf 139101174472877) (lf 132507124990160) (lf 16107405340)) (node (lf 8117414157133615890572) (lf 12101532530700077023300) (lf 3375385) (lf 13087801408)) (node (lf 15369281699) (lf 1540282755446358086) (lf 3375445) (lf 15301640278))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 15839568036) (lf 704519)) (node (lf 6641530511650192507012) (lf 69823350956063) (lf 8523833435) (lf 138550008840236)) (node (lf 35736342749209) (lf 1925339) (lf 3178789) (lf 704579)) (node (lf 10847144907794593103878) (lf 6107586587) (lf 3408225) (lf 1032294)))) (node (node (node (lf 1597573) (lf 59926403964965) (lf 139103053766869) (lf 3285391)) (node (lf 5436088337) (lf 12148048020) (lf 68726792478821) (lf 10201096216)) (node (lf 1261025489527685140) (lf 106115624304800) (lf 3195139) (lf 548918)) (node (lf 106113677893785) (lf 1695943) (lf 3506487) (lf 13422608456))) (node (node (lf 11074084997) (lf 7449485359) (lf 69825364418591) (lf 3441021)) (node (lf 46730922074131) (lf 106115557187741) (lf 139104127590605) (lf 102265050841116)) (node (lf 120409073885339) (lf 125908377215173) (lf 3178765) (lf 109963645616186)) (node (lf 93469629776035) (lf 6107619411) (lf 3424585) (lf 16912449615))) (node (node (lf 9740205138888510980100) (lf 35737416622125) (lf 6913040483) (lf 12080021511)) (node (lf 117108257235091) (lf 139100905971869) (lf 1007715) (lf 11543167020)) (node (lf 6375612447) (lf 14027399365) (lf 3490073) (lf 116561118134336)) (node (lf 15369347237) (lf 1843413) (lf 3490133) (lf 1032278))) (node (node (lf 385055) (lf 132504104607889) (lf 61029808365607) (lf 15301640199)) (node (lf 1237015) (lf 69823216705567) (lf 208915598884972) (lf 105565196386356)) (node (lf 35736342732825) (lf 7315529805) (lf 3326247) (lf 15301640259)) (node (lf 11141415048) (lf 53332555817045) (lf 3539297) (lf 11141415048)))) (node (node (node (lf 1597603) (lf 11068532859376786243596) (lf 139103322218653) (lf 3359091)) (node (lf 14026940553) (lf 1396149973036711974) (lf 68726792429613) (lf 13892780056)) (node (lf 10805780631) (lf 581699) (lf 3285391) (lf 1695798)) (node (lf 123708011454609) (lf 53331750395977) (lf 3440955) (lf 14227767375))) (node (node (lf 13221798021) (lf 7449468967) (lf 53332690051153) (lf 3359103)) (node (lf 46731190542357) (lf 139100906021045) (lf 1957999) (lf 109961632350236)) (node (lf 51129505521677) (lf 7822338331541218279556) (lf 3260687) (lf 12482953274)) (node (lf 55528894275619) (lf 1531274456545771588) (lf 3195211) (lf 14227783764))) (node (node (lf 10268844169) (lf 106114751783085) (lf 6913024035) (lf 12482723847)) (node (lf 86321931657349) (lf 9298023808193998979228) (lf 811059) (lf 109962706092076)) (node (lf 6375858207) (lf 745551) (lf 3277083) (lf 12885737536)) (node (lf 125905692565637) (lf 1843353) (lf 3424599) (lf 138553498501216))) (node (node (lf 1302673) (lf 3557187603) (lf 13208364209366475784230) (lf 1966087)) (node (lf 47832447000599) (lf 106115691405471) (lf 16980476124) (lf 12080242740)) (node (lf 53330676293661) (lf 14832771277) (lf 3522861) (lf 1966147)) (node (lf 32438613270563) (lf 53332555767885) (lf 3457381) (lf 32438613270563)))) (node (node (node (lf 2483101701) (lf 6936768500368374268044) (lf 8265136760400524181660) (lf 3539315)) (node (lf 1543675923) (lf 11585104751532957909034) (lf 139104396091627) (lf 125354526933016)) (node (lf 720660063086346376) (lf 1613893) (lf 3449251) (lf 15301640246)) (node (lf 2885984291) (lf 132506252353741) (lf 3408193) (lf 15033172047))) (node (node (lf 319495) (lf 16040468655) (lf 1585320401457348640) (lf 3473791)) (node (lf 29139004465157) (lf 106115557138605) (lf 13503516619794991923246) (lf 10469687324)) (node (lf 121506572230805) (lf 1646665) (lf 3195157) (lf 16107651130)) (node (lf 55528894275589) (lf 14832804037) (lf 3342667) (lf 16107864148))) (node (node (lf 24740957888517) (lf 12953460909) (lf 13134568226422340206628) (lf 13422878792)) (node (lf 117110136316053) (lf 69823350956091) (lf 8389615723) (lf 123156845821996)) (node (lf 12819095703) (lf 1794253) (lf 3490077) (lf 13423370312)) (node (lf 30239724199971) (lf 6241869907) (lf 3277149) (lf 138553766936676))) (node (node (lf 1695903) (lf 1482805) (lf 7315742763) (lf 1032199)) (node (lf 84023517438318590189256710) (lf 35738356162593) (lf 139104060407996) (lf 123157382692916)) (node (lf 53330676293649) (lf 15906611405) (lf 3424565) (lf 1032259)) (node (lf 102816082665643) (lf 68725987057693) (lf 3408231) (lf 102816082665643))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 105181121531399715726917660) (lf 3359083)) (node (lf 3288473609) (lf 169328347742228) (lf 16040943787) (lf 10200989720)) (node (lf 13745439023113) (lf 1441187619047604256) (lf 14093884496544365527102) (lf 12080627764)) (node (lf 106113677910169) (lf 778319) (lf 3408183) (lf 13422477384))) (node (node (lf 4630814725) (lf 3288719403) (lf 69825498701855) (lf 3375485)) (node (lf 84672462880915) (lf 104466155389082) (lf 132507057823917) (lf 94568469331996)) (node (lf 10404368998033204142098) (lf 55530236715013) (lf 3178761) (lf 105565599039546)) (node (lf 11208532131) (lf 5839167571) (lf 3227973) (lf 1695846))) (node (node (lf 1122313) (lf 16040452263) (lf 15101304993) (lf 10469212167)) (node (lf 83418980732527781374738436) (lf 139101174472861) (lf 132507124990128) (lf 138548935098396)) (node (lf 2214846491) (lf 12101424440460528091144) (lf 3408153) (lf 109964048269376)) (node (lf 125906229436579) (lf 1540282755446358038) (lf 3391829) (lf 835670))) (node (node (lf 918828891648401540) (lf 12953460881) (lf 15369535652) (lf 1106006)) (node (lf 7822122132367603810436) (lf 34638576148527) (lf 8523833403) (lf 11543756844)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 3211559) (lf 1597526)) (node (lf 95668720124038) (lf 14832853147) (lf 3440993) (lf 16913399932)))) (node (node (node (lf 1335431) (lf 59926672416781) (lf 139103053766813) (lf 3309935)) (node (lf 5436219409) (lf 103366241058964) (lf 59930565189677) (lf 13087473688)) (node (lf 1261021641035644936) (lf 106115624206496) (lf 3227907) (lf 1597494)) (node (lf 106113677893777) (lf 1827023) (lf 3522871) (lf 16107765832))) (node (node (lf 13221568645) (lf 3154468903) (lf 105784551419033653416149022) (lf 3473789)) (node (lf 46732801122323) (lf 139101174472891) (lf 139104127590573) (lf 105563585773596)) (node (lf 981871590655615122) (lf 125908377247941) (lf 3162383) (lf 12482895930)) (node (lf 1351717) (lf 5839151123) (lf 3457353) (lf 16913129596))) (node (node (lf 9731907717) (lf 35737416605713) (lf 7181475939) (lf 12080701492)) (node (lf 99516339626131) (lf 139100905906333) (lf 1007699) (lf 102266124582956)) (node (lf 2080595991) (lf 14027399305) (lf 3522841) (lf 12885606464)) (node (lf 12148056197) (lf 1745097) (lf 3539285) (lf 125359358771296))) (node (node (lf 647199) (lf 3691421747) (lf 61029808136231) (lf 15301927012)) (node (lf 30238247673875) (lf 69823216672815) (lf 208915598884956) (lf 12080144436)) (node (lf 53328528777241) (lf 6241755205) (lf 3309867) (lf 15302418532)) (node (lf 11812520072) (lf 68725987057755) (lf 3375461) (lf 11812520072)))) (node (node (node (lf 873787397950718084) (lf 103915728511141) (lf 139103053717709) (lf 3391859)) (node (lf 11879587985) (lf 1396149973036711958) (lf 59930162339885) (lf 116558433779736)) (node (lf 10268893321) (lf 680003) (lf 3293443) (lf 14227767350)) (node (lf 8264866511433774596240) (lf 53331750395921) (lf 3522875) (lf 14228774996))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 53332690051105) (lf 3383707)) (node (lf 29138736029701) (lf 103916399599773) (lf 69826438324327) (lf 10469629980)) (node (lf 10478164982626875818004) (lf 8412670170696942895236) (lf 3293455) (lf 123157785346106)) (node (lf 29140078338053) (lf 1531274456545771540) (lf 3244363) (lf 123159530176596))) (node (node (lf 13490069641) (lf 12953460911) (lf 1876069) (lf 12483354682)) (node (lf 99516339658901) (lf 1564735) (lf 679987) (lf 13892943916)) (node (lf 10805829787) (lf 876623) (lf 3326235) (lf 16107700288)) (node (lf 125906229436549) (lf 1646745) (lf 3473751) (lf 15033417824))) (node (node (lf 1433745) (lf 3959873587) (lf 57731273498697) (lf 1966215)) (node (lf 47830836371475) (lf 105565935485086) (lf 16980476092) (lf 13893009460)) (node (lf 35736342700049) (lf 15906513101) (lf 3178801) (lf 1966275)) (node (lf 58826892337187) (lf 68725987057749) (lf 3506533) (lf 58826892337187)))) (node (node (node (lf 4630585349) (lf 8707709976289488486564) (lf 53332690034775) (lf 3252619)) (node (lf 1812111379) (lf 11585104751532957909018) (lf 139104127639781) (lf 10201382936)) (node (lf 1269787) (lf 46734412161093) (lf 3514795) (lf 835638)) (node (lf 2886000675) (lf 132506252353737) (lf 3440961) (lf 15034081376))) (node (node (lf 581639) (lf 11745452199) (lf 1585320401457250336) (lf 3506559)) (node (lf 46731190509573) (lf 106115557138589) (lf 13503584176538449985582) (lf 123155772080156)) (node (lf 6936696433977169445004) (lf 44535120453701) (lf 3211543) (lf 138550948364346)) (node (lf 10773348923200854310916) (lf 14832803989) (lf 3178833) (lf 138552693194836))) (node (node (lf 9887797112474236461060) (lf 11879686289) (lf 13134550210374361710628) (lf 647175)) (node (lf 99516339626117) (lf 35738356211743) (lf 8389615707) (lf 125355869110316)) (node (lf 14966841503) (lf 1925325) (lf 3522845) (lf 647235)) (node (lf 56628540137507) (lf 6241869851) (lf 3318163) (lf 15301853284))) (node (node (lf 1695919) (lf 169328347856932) (lf 7449960491) (lf 1106046)) (node (lf 84023517546408279781031942) (lf 1441187619047604256) (lf 1720444884832075870) (lf 125356405981236)) (node (lf 87046200935750735069642768) (lf 14832738445) (lf 3473717) (lf 1597566)) (node (lf 102815948431523) (lf 68725718556749) (lf 3424615) (lf 102815948431523))))) (node (node (node (node (lf 1204357) (lf 26941055131685) (lf 139103322218715) (lf 3309933)) (node (lf 5435957257) (lf 12617949348) (lf 130857723322538) (lf 102264782405656)) (node (lf 18143619768329) (lf 175926222913568) (lf 3162371) (lf 12482723894)) (node (lf 123708011454623) (lf 909391) (lf 3424567) (lf 123158724870216))) (node (node (lf 78582687194285503361908741) (lf 3288719399) (lf 69825364451415) (lf 3391869)) (node (lf 1220629) (lf 106115557187765) (lf 139104396091597) (lf 98966515908636)) (node (lf 102815008792731) (lf 55531042021381) (lf 3227913) (lf 12482797626)) (node (lf 11476967587) (lf 6107603027) (lf 3375433) (lf 1966159))) (node (node (lf 40133852209157) (lf 16040583343) (lf 15101206689) (lf 10470088732)) (node (lf 86321931657363) (lf 103915996946589) (lf 132507124760752) (lf 10470015004)) (node (lf 2214846487) (lf 12101532526851584983048) (lf 3424537) (lf 12885549120)) (node (lf 12148121765) (lf 1540278906820018198) (lf 3424597) (lf 1966166))) (node (node (lf 253969) (lf 16174817457) (lf 129757741613220) (lf 15033171975)) (node (lf 7822230220957885309074) (lf 34638576148511) (lf 2072701) (lf 12080037940)) (node (lf 53330676293663) (lf 5436448837) (lf 3227943) (lf 15033172035)) (node (lf 11879620745) (lf 122060556427418) (lf 3490145) (lf 1966206)))) (node (node (node (lf 1335443) (lf 11068532859376786292772) (lf 139103322218709) (lf 3342703)) (node (lf 10805715081) (lf 103366241058964) (lf 68726792478765) (lf 109961363914776)) (node (lf 1261025489527685128) (lf 106115489988768) (lf 3252619) (lf 13422362678)) (node (lf 123708011454621) (lf 1958095) (lf 3359035) (lf 138551887888456))) (node (node (lf 11074183301) (lf 4228243499) (lf 122610177917086) (lf 3506557)) (node (lf 15944596496389) (lf 103916399665325) (lf 139104127393965) (lf 10469531676)) (node (lf 1286173) (lf 125908377182341) (lf 3211535) (lf 13893058618)) (node (lf 29140078338083) (lf 1744981) (lf 3490121) (lf 1032271))) (node (node (lf 10268778629) (lf 1369121227842879504) (lf 6778806307) (lf 442375)) (node (lf 117108525670547) (lf 7084401006900703232156) (lf 1007667) (lf 105564659515436)) (node (lf 4228112407) (lf 936859236700815496) (lf 3195163) (lf 123158187999296)) (node (lf 15369412773) (lf 1745049) (lf 3359063) (lf 15033221216))) (node (node (lf 647215) (lf 3959857203) (lf 13208364209916567371846) (lf 835591)) (node (lf 47830433718291) (lf 69823216672799) (lf 1711436586065690716) (lf 13087703092)) (node (lf 35736342732817) (lf 7315628109) (lf 3440941) (lf 835651)) (node (lf 11812503688) (lf 53332555816989) (lf 3391845) (lf 11812503688)))) (node (node (node (lf 1089541) (lf 130304812884133) (lf 139103053717661) (lf 3424627)) (node (lf 14027071633) (lf 1396146124410372118) (lf 13429720636300764741676) (lf 10201251864)) (node (lf 10268876937) (lf 811075) (lf 3326211) (lf 704566)) (node (lf 1335331) (lf 53331750363153) (lf 3350935) (lf 704591))) (node (node (lf 73735) (lf 11879702695) (lf 1585320401457348688) (lf 3408255)) (node (lf 46730922074117) (lf 139100906021037) (lf 69826438324271) (lf 13892812828)) (node (lf 10478164982626875768844) (lf 8412670172895966150788) (lf 3326223) (lf 125356808634426)) (node (lf 55528894341157) (lf 1531270608053633044) (lf 3260747) (lf 125358553464916))) (node (node (lf 7379382255801213173892) (lf 16174686383) (lf 59930162520101) (lf 12885426183)) (node (lf 117108525703317) (lf 35738356244535) (lf 1666398938913718322) (lf 116559775957036)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 3391773) (lf 138551351017536)) (node (lf 8412526040113556504708) (lf 123159531028632) (lf 3490135) (lf 15301656676))) (node (node (lf 1302663) (lf 3691405347) (lf 1925227) (lf 16912449543)) (node (lf 47832446984211) (lf 105015844126878) (lf 16980345020) (lf 116560312827956)) (node (lf 53328528744465) (lf 14832738501) (lf 3375413) (lf 16912449603)) (node (lf 58827831877675) (lf 53332555767837) (lf 3539301) (lf 58827831877675)))) (node (node (node (lf 4630618117) (lf 8707709974640019669132) (lf 69825498701915) (lf 3449251)) (node (lf 1812127763) (lf 104466222637226) (lf 139104127639725) (lf 16107372568)) (node (lf 32437673631771) (lf 55530505183301) (lf 3522821) (lf 1966134)) (node (lf 3422871587) (lf 132505178546321) (lf 3506497) (lf 15301640271))) (node (node (lf 1122439) (lf 12819226795) (lf 1585320401323032608) (lf 3539327)) (node (lf 46732801187861) (lf 139101174472885) (lf 131407344681134) (lf 125354795368476)) (node (lf 8117288054694580748428) (lf 44535120437257) (lf 3227927) (lf 12483280954)) (node (lf 11611185315) (lf 14295802005) (lf 3211601) (lf 14228111444))) (node (node (lf 95118293082253) (lf 16174686381) (lf 13134568224772871192612) (lf 14227767303)) (node (lf 117110136348821) (lf 69823350956087) (lf 8389615675) (lf 11543560236)) (node (lf 1318945) (lf 1794255) (lf 3178785) (lf 14227767363)) (node (lf 56628540203047) (lf 6376087635) (lf 3342687) (lf 1966182))) (node (node (lf 927837191354318982) (lf 169328347856916) (lf 7181459499) (lf 85772107743256)) (node (lf 86871620378758) (lf 175926223028272) (lf 1720444884832075838) (lf 12080431156)) (node (lf 87046201075363972919820304) (lf 15906480269) (lf 3506485) (lf 13422420040)) (node (lf 129205167038635) (lf 51132995575837) (lf 3457383) (lf 129205167038635))))))
set_option maxRecDepth 524288 in
private def p1795488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd618c8334871b0e342174241871e12fa09dc241090904b609d812c92ab244c2764953874a03cc1e249518a8214ce29980709197000c465853c8af710042bd494f81e61cca285c50b000516562d185948b1f09bc26f829d0b1e09f2454c29d0b1f15dc11cc6350b1d025604a823884bb097445448338c6a20ca286c125000614342a845b386ae12ec2d986230c11241e483827e929b2094142494b8856109c428455f8abe01c24a4c437067a0f0a2afc52d0c42157a4a3c07500e60bda2bdc0bf0af5251617487e68a67182c2994943884224aa1f2c3e50541250639a873f08421cca19bc319066d24fe26c84ec927b0e941da493b8966131a439c30b061e056c439493984ca21ca49bc77506c924d61c78389098d24ce26683b292630e941e348c780a214e22bdc27f0af6231c2764485890a0802497c1d108c5086e0df81fd043524b6134805503d910761d5841d078524ae26c85008a0f188428380028b4b18742d245278c3a149a2e9c3430786173c2d3451b8876146c2e94929894e13ca493c27f124b20dc1da492387f613b22ddc5bb06ad2476088854b923a152a490c26d123f02e413f491d8bd215fc13f491b84da0a5a2a6c54d08b524661d28321076e21d422c491785620a1a229c45108a61ff248ac3f50769204e16b827505fa204c4814913899a0ed2488c0f101da202a487c3f50fa9209e1908826921b0b1c143490b874a24261da85cb8b9617a431784ec920f13541da490589de22d41da490381e60a5243fc33908e1094e130825300fd17ce0b6843e8a9b21fc2f945478c3e151a290c5210a9914be29780708b0715e408845238b06148c2cc830092030b5418648ff81be0a2247ec39900e216f4310852c844312bc11047f185921fc247dc1cf050d23e60d6828a8b6b16d41ab483982d60c022e2c8390b89209e22584588c27112c1d283b7104e184c2e1443386860ecc21983c28c2718d43094435886a042a47bc0b911eb05e408548f3864221aa478c3f711df0c841dc48ed82f20c02475c0b9076d0dfe162818b09f60dfc0a145b78bb6144e1ab85130b6d0886031822091d3118c3ee48e78bd2152a407c80f0a8d087e15b81ff043d239646b81d103d6118c2328379005a0cca471c07504c20bdc18648e1807200ec14b484d82f2213427548df81720a122e7c6350b9d04b605183e5025923760c882650619236e15382868a7307440f540c58006031428386210a71236615f84f691af0744197c32f08c9235616f82fe8c6718cc31a857691a7204431248d184ae01fa467c49908c116c6135825900fd142628485b106ad233614a829301ee077c0ee880a9197188c28548c989b213aa463c61f0c55231604280830609230e1d283c491830d1c0438342917f02e413f84d5076d22f6272829a9177133c28048b988ba202413e48b7848a08ec0f648b58c56171e30f85c691670ba414a48b1899e13b22adc5b306ad147628e855a915f09bc14148ad8ea212843aa48ab8a46163c14e42f383fa0a8a178c2f105e52266210850082ab055415082a302ae2262454c25100fd229e15c84f682730a7c09c82a4914b033414448a3882e0b1427b48a1908e189244fc267034b07b40d281ee913b20dc1db489b906e0a0a44cc23f00fd155e3148556912f128423148958912224e1f484f29123097c25484c8911f071c446c25f03dd222e1bc837709e52226064828a910f136424984ea910b137c2764883899a13b2440c5e3087921fe308862c90fb096c0e381ee86570cac232487b84da0a0243cc28110ef202422e42f385e601fa43ac5f30c22172211cc23902ae01fa2aec5210ab915c6308857090e7095403f45ef8c5217ba438c1c1050d21be15f828690db12a427a451b8a361792435c3a5076d21a620084ee8a9f14f4311854e8adf15bc2bd4867857e0a22432c0c9051115be30f856e9097212c2e248638fe6166a3b0c3f707711ca63b080148be3187c2f846558e52195400a486184ce131242fc46909fd217613381ec90b7099c263485988d613fa181c83d0605215e42385e090ab042c429c5830c6a150a428c07106ae14bc31185b2909f105c27b484d90360c1a2f3c5e90bcd189e21d8627109718a42f1484981a20a2241ec83d0c6517f630f85fc8b1b14842c648478c6a18ca422c4210875210e31c85878c3e161a420c639107f187c2e9483d8c6a16622c0c5210b0120ee08685798af220e63148544906f208c2bf4835880213b2419c61309ad20c61d28401076914de133818506191496038804b0a5a1884292451980e2146429b482f87f610ea416c1b704f906a60d481e49057099c0f4482986360eda413c3a509ad20963fb862a904714742e5482184de09fa40ec1791039207e40d8300903b0c04276881b8b3620663148626902f076440ac1ad03d117e631a85f890271664408c6350b05203e30f859c901b04dc09a805b0242047c405c00300e2142c311852e8a1f000c286c50f0a1920262be88078c2217ca402c26f04f9200e136827c900309b413f45a18a4216823ffc6290b891ff600183570a1a18742da47fb814e0a2a3fcc59d04da09f43fbc51b0af51fd61d08269098d145e00185190a2d1fce31485788aeb097c262424f80e2093c29686210ae91fc60e382868fdf1cac39b873106420eca3f6c0f3078d1fae1f7841d0875) (ReplayFast.packedGroup 6 0x15fa167c8930e721ccc167848907a21cac4ec873709421cea4ecc47513b1276e05c861e90eb21d41d949d986720e942258321123211642f685f50b9e16bc1e38347020a0f4c34349d7836e0a12167c2cf11270f2c39842cf859e224a4b9c5c9100e15842e185f90b9e112c19c8459078611bc46084790972252a449c3af0e660e94449897293ab05ac1da89d38b8a042a4e8c8330aed273e1d283af0fdd25ce39983d307a21c1c39c86870e561fbc079833912e6170a167c9c108c6073c0e582cf082613ca4dfc4f509ee127c4df49cd878a1b4408549cb857e23ea4dfc72f081626fa4e4c16d0215271e25084f4938b16cc30049c3839e0a2a4e0c4f709ea101c324c72f093a12ac32449bf882a19224dec1cf0e6d0b7616e8167060126ee41b827e937306ec14049a7803600744d349b782520a824dac903131e254a4d9c0bf135d234613488d09363011c40549af85be187a4d6c26d05be0a524d5c1c7055e0a1a4d4c7f30ffe22fa4d3c89d05012696079810a8b1316b42c443ab87560eb43fe4429878e0f241d6850f0b6a10a428a40f590a216d4211850f01ea230a13cc27704f2142a4d1c51b12a526862a385e4933f12cc237462d900e18b4275499d884213f24cdc3b713331714086499788b213441d9499585360a7423d81250aaa16ea4c9c3a707e2260c2764991874a0ce40798643052d263e2d9858a931b1a9c16086c893171a94452859693131aa406e8610930f047c0b08134930b0ba413a868d1086240a40ec3f51039260e31585c7076525fe3cd897e85b30ea41db4151828e054421d414585b20c040a2829c85cf09d407882e6930316d4227850e8c0f19143578850892f123c3664357892e0d5c30344b7896e13fa4bfc6670ece21424bec6bd058e1b6a2dbc16501e2043a201c5b7080525ee15e82bb0d4925e618a8311076525de470864e92eb1e7c3b5866b10a125ce2e783c692e30af4185496f82ea14524b6c231052d0b9e1738294837b1e540de47a1894213ca302c9370c0912be25484af0f4124de25084ab0f431ea449b46058fb21e842538013001618124b5c70109421bf24acc2ef05da14ba202c17306010db64ac83b506da10124b4c0cd01ba18524b3c3eb0875259601c8037021d258e15f82cb0d59176e1b483670771144e1c0838508790db61da836d076d101628985db0809258618a8311076d257e0b182d90601257625684f892b7058c0a8810a92b30e9c1ec83b492af02e441048cb919603f2488c149029614020bfc55f02fd23961c3838509f90bae272842505d514c629886388e1b03cc210870c91c702e443942eb85d614020dec00b037922ce16d88388efb1f3c3be87c490e7208416d87788efb0e9435846478016191a3bcc86306011dd617082e30a2914261cc85090b791dc62f785a88edb17dc22e4769895612742a4476589ca0b6c44c45498dea15223adc17902d61af23a1c7130026002c00886108e531ffc358470d874a23d4377c3c50da3173c2a146b181660fdc1da468d89ca226233cc8990e2d19b627e8841078519a6190845c8ccb0fac1f985ba8cab0e5c1c98654886b03cc1d285770afe173c4738823086919862258470886b254c21a83b48c93002c324465b8c3a0a0232ac41f084a2142099c3a501e60ed4099810a8ca31b5437084a70c9b002c3264605802216e22b6c3a9076915260098011001618120fcc5610a91000e001856d03f1193600880130b2d153e092854f01f5192600980110ca9191e00980110bad06f600981bc8c87162c2d983c68c6b1194231862986f20c62311c7670f36199c405462183fa0a7a30fc26d0ac609fc30ec7f30b09186e13882730a1d158e13682948a0f09b414941bd802217fa0aac5070a1e158c2da8491037901de03b8154802b19d400a46198cd2186230bc6790c2d185632186148c231944308460b8cb2182a302c64d0c0917fe33087288bd319942ff45dd8ce217a22ebc6470bb916e633685d68b4719f42dc45978c92168a1b2c65b0b2d06a602181a88027004c1b2400b80160d92008c01106c900563ba80148c331da400a46178ef2005230ac68d0029184638680148c171d0c00a46058dde00522ffc765002917a63b880148bbb1ac400a45d78eda00522dcc77d0029168e36880148b2f1d6c00a456b8b2e15aa2aac5970aa914a62cb852886af17741ab40718bba01c2001c5dd0005144630585108acf18742b3453f8c3a14fa2adc6230ab5142e311850a8a77188c29d451f8c42147a013c5a3004d15ce2d185728a63187c29845ab8c3e16aa296c6290a59068e31481a28b2318a42c845b38bd2175a2d7c5e90b5d16b630885fe8ac318442d644818c6a120226bc61909ad14d630d84d68a63185c26b452d8c2a135a240c60509010d5e2dc8356834715840d140718a6a01c228fc52d00e114562988070804f147c01340038a2a000a288c5110005010602088728a4b00e448844bf8016239225ec07311c512ee1c385b288a70c5c229415580f60552242c0370a490dfe20c837e843f127c10f442f84ea22ca0f0c03b03c1078e01d81e2885b0e1c25e439987020e621d1c38709750cce1c2842c86530c44194404b806e012a07ec03901f903ee01c80fa86330c641994057807e015a11ec389074503fe02080fe835308f40d441e580860792198c3190661)) (q (ReplayFast.packedGroup 6 0xa5c15e84d5032a0f1c1e883390e55125e51080f1008a07b40ec870704da03c4022877103de06b440185771022253c14b43c589b6123c275416582f20c1a078c7330e0e1dc4079849702ca04344498707059e1cf41e2872501e21dc432987270e5a02ac05b873f05be0bfc50785990a2e204413b890282cb0f1439280f10e0e151c2ce816505fd125e1e2872501e21dc4383873502f20c1c2ce854714450f1639f8a1f10761cd4167873d09b226643b887070ca61c9c3968733128203cc50b82ef05da0f142a185e10c4a043c41784ed02ee1aac1f683f90582125c42843c59022173c42383c50792267426a829708da1ce241dc7710e0e0f2c1e887330e621cac07986ef0dd220ec08687390a86173c4ff4a1f8e66289439a82cf0e7a136427586310a421dc438380f30796043450f8730944b0b3c39e84d909d618c429087710e0e10c439d82670e6603cc50b810f05aa057c1864a23929e043a4ccc9991443099c39d4a1f817220ec374499993320c2416a873f142e1cca4f2c02b00ad26663b882cf0e7a266418786ab02be0f2c39880b3080204442a287ff127a1cca4ccc18f061d03c6078873291070fd4458442390321ffc1fa8883122903c621182490ee21c1c07980f10e4a1bbc374883b133220ec1d282cf0e7a24f448a84010e6a1aac0c789e490771dc405380b30d560af414446ef81e609b405c883b123d03c621187710e0e03cc07886530e4e1cb439f82df142e0f44395873913fe17642d085210b1a0c040868295053205d405580b704ee089c40544238e62108c201c73107961cd21ecc26d09b203cc481861f0b0a161c05888190c722324276892b09fe0f641b784790805108e1e684310ee21ccc395870701e603c4167873d0ca61c9c396873f1282285c114873909b20ce41e485d90ba220fc29088190c72043c276899d02ee0fb41fc84b510a1059616f873e82c324ac0a5c83d11d903c612487330e0e052c13686e909aa1dc407881650e6a058408783cb07a2150c398872b0b9e27fc39c416582ca108c377810e82c31dc40af816302c21c9435589e5857a0c3a0a5c7070ee203c44f28543143e043c0b2814b0e6a26d44494a1f8e0e1dc40788149021d2796383877101e220442e7890302a627943958739143b0ce41e44a1b90a6240a1b8c263094a118423184c903a60dc418c458981e60ce450d83c709aa134414b858908e1286e2ec85d50b1a16b414b84d308e128660bc83f50875285e167873d09b21c1c3b880f30e6a2504324c8990c7e18f42c685b30c91285626a83c690af140442b843a941b13fc421829893ff03cc19c893093b302ac05b850a8ee31a1c4ec89ff0d0d158622c87710685107626e841d141a13b207ac5cf0bf2158440380f49427205c13e49ff859e1cf41e983cf13fd284627684eb06de0fb42da4a0f8b3620642cc884709b224ac27f88c909da0f6423c836f0b7527fe4ff8730863b0c8c18e8452941b20642e84a0b8b5a17222c1c58305092826142827d140f02d430d49258a5e1454285861b015209fa07ac32108ea112c19c882708ba1074460846f08e2124424581bb036608cc07a48b1817222c4318862b0b02171c48348b1817222c4276891f099a2492502c86b0e65280e17082e310a1189e31384ec94030c04407810e905f05b441749df93be178a450c4fd114223224ffc733074a1cd41fa873f1282136427686250c5618bc2e785c713fb179c4a483b293f7232416f881e938b27141e44377863212ac1bb84f893c3119423184ab0631215642a856292e72784476452b8b16161c2d9863912e5017628f852b00b9212e42583b293ef13844fb49f9874a0f0a2d3c34308de17e42d349f789c621424fac0d5051127ce1e189f189a211ba3f7c0f30c93240c26a83c4859f192439282cf0fde1a1c4f7c7330e6a1cfc4a0870701e60b7c4f549ed88c20dc411dc4c9098608ec12049eb91da16642e7884712e70f1426688988fdf276439c87ef079e1cc23f7c33b0e760ebc3f78737112b1284445c46108c6222c01983188fdf0c8423a8455059e1cd41d7833b0ca61c9c396873f12821ccc19c83a50ba60f0c1c985d112e617bc3f78895104d27a605889e78a96042a4dfc26d137d27961ea8687079a254c39849e3867211ba4f0c86304fd277e3ff83b481d3160414240e788de18042fe85b30c720f0c266899c800f039c00380e884cb0634132830e8c931ce438389df0dd209b416787350c920f543438733079a1cc44dfc0b9086a247a324c72b0e0e277c37482cf0e6a1ccc4a083390c920b1435589bf017e02c439883cf0d0d26fe4df8687079e1cc44e7c3f7138126fe13680f313c209fa324c4f709ea0fa44df89e30e6202fc1d286ab078610342e886490ffe273a4f1c3cf082e1a1c05886aa937f0fa413689c10e620f3c20589bf0d0e192436680f30e6e06dc14089e193ba0f224e0c3a5076a27041e149df8e0e0b3c15f84f707d20a2439c87331282029c1de8731074a0ed42e185cf12a60f0c343833913b30f5439549c18ffe1742167c9c10e6e0f4439582cf08ea1ce2167c7390e7e270439b83cb0e621ccc1d282cf0ca61c9c396872b13b20c8424484f509e60b0c1f486cd0fde12544b949c18e660f2c39883d10e561ce419c82cf13820afc37483a50e0e0f4c136868701e6247c1e389dd8b66) (ReplayFast.packedGroup 6 0x142c304827d08ea0ce42bb857d13e2201c518848d0859035e23a833908960a042bb857f0afa173c4738807021628c451c817701ad06a60cb81ad02761c8c3e580db079e1a8c07980a701be033c38285a304da0a040d385770272204424b413b8e7e04ec0cbc065012a0cec1e786a30fc61f7423a87cb146e1c8a09dc0db00ca0f3c3518723035a04ec1e587d50352065c51982bd0eb205e427841978e4609d40cb87ca835319f43d882d505ae1d6431482c1057a075a09dc1ad0e4609d41e786a30f96070409d81978e0a09f409fc61d120504ee39182d70eb20f2c40740d7891a12542144095879a1e42032c0db0f961f8c3d7867b0ef61c8c03280a701be035c06787050d46168c13680f3032e070c1958791067209fc30f89e70aee15fc0a488110b9e239c14b83c7021a077c1d68049136101961e587e701b61f2c33e87b10e461f541e683cf101e13043518759049209a412f825711a205e402b88130066049c09d81c308ca07ac1dd832d035201941528095027d04ee2d180a502b60a9409d820106ba126411e84c281b71b1c1e587d501b60f3c391870504da1f2c35180b10a97152c316480f8fce099c26047ed893e13d2316c0f3139113061e683cf0981148e291850681b728f436383cb0faa036c3f482bf05661d6439f817309e31f2c39183cd079e1a8c409824909821f9a06dca3d0d8e0f2c3ea87cb0e46203c37280db051628fc39187cb0d8e0f2c3ea8a3d101e1b9406d828b035a13c43e587e30e460f341e787910d460ce451885ed0c5a173c26687ec947f124c278c1cf0fb9036e05380d101b6168c351819701e608360b683fb0f5e19ec3bd810b0a8615142a388110aae20642ce813700b208343ac82a70e7e09d440682e5052908360b2820d09e1203e3e5872305760abc3ac873f02e60b5c0e3828b014e036c35180f31072203c0854a3d90e221242d14a3b856613da51cc3250376117251bc58903b2024251ac723137e1f2a519c8a510e2106c2d14a31889611d422d4a2f884226d24f8c5cf0bf227c41e34a2d8c7e165445e437d81720df2515c841133928a624e84f49053134441484648123024402b81ea8c530c241858255030500c60e789c30062119423183bf0c5100c60188464944f02cc4784a25856621c2330c4750cc1288e2e783c293030c8423a84931301041604881048cd311d4225866894430e5c21e487f88ea112c43f4a1f894e284250bc31f064a1ff2507c44b08ea0c844ff899708b928162108899099a0f0a082c10503d527be23a844b0ac1130626084c5098e0dd411e865380ea194a260c4c10992281403a824513dd2816120835d047a194e04987268983120c26082410ca601d44f7c8b713cb27940f449eb89b213f23fac4c5098e0dd404b823c8057099c4f581e903da00ac02b80750fea0e841208483099127ae1338653088e0e84186824303ca002402b81a483630c844c041a384ea112c0ee81f3036211c40d185fa93bf0f1c4dec5b309ad26661d28401016624121b1c35d06c5265e2d985f493130ce407989c508dd2606277862b0b8e17c44cb4941836e0a0a496c871131123e623a844b0642171c2f888ef08ba029c47c492383d200ac0f6489385c212e427f472b82e60fdc395487d857a14c6452841b10e2186220dc0dd0a610d8e1b1841a90770ac4144482b816610044844303856600cc3b282db06050a8615982a08ef31aa4165839e8a630734147439f8d522294143828903822622072c4e50eca09d4298405587d213da028c3d10eb21f9c1338051038203940f6892d069a131c2648483048201e4123805481cb194c0f2839f00f2090c02ac30d06120af40ca405184ce0f441e6882b00aa07bc02880e486f31d94019433786f20cda112c2250c6d172e26c85ca8ee32064274473b8c56221a39bc03f008607b2399c3a501661004249890485f7136421082fa8e5b256429784250a011cae4ef843a8e4f07b435bc1a503c9194e26484c7048a120c12042fb87f605b431340e5850e0a2c15e80e5001e079403c8243032a0c32112c819110d015602a81ee833705ec17d829b033608944054647816a011c088409183d202440f545fd817e02c434a4575884205cc26c83fb0c4d153626c892289f310844f544db8d6e191a265c84b086d08fe2fe86390c0216cc1e184cd09f9039e19c842101ce132c268866c835708fc12181aa838b071414344a789b6122c275449785aa158a1f7c3ef083e10ea226c44d1301100e2a68886845308a421f843b011a054c28a437d86420eda167c419094e13e20c1c18d030601fa084c141027a0df4032410783160c3a082c28b0052015a078c105020e1de413f40338e0e1cfc167873d09b203c40228771092e1c9416f8109102200cc4fd84eb020e18c414c85a103b2235412481ec80671cfc167873d09b21c1c24b872505be042442384ff09661224019873709261b342ba873a8067125c392877113de118423183cb07a21cec019831906ba27b2084c73f0e0e125c39282df01e201143b885990b862354476830104921cd42018107021207bc1e88a0513b61cac37483211379125e39f80f1008a0b3c39e84970dd22884329862510fa07bc36681cf110e1cda329c5cf1022125c3748a210e721c1c07880450ee204040f681a503b20794399807500f2090c079830d0612))) (q (q (ReplayFast.packedGroup 6 0x1e043a4801707aa1c4c349879904da200c16f813e826712241af836106b20acc15c86f509b606dc38988030afe15f447388230ae2201c5188781126a0f541e682490d261e643ca8133042501f603e807b05e903fe3d4835f00fa0d840f8865b01fe08dc30282030402122449a82490e26289437a81b7100615bc107466185660a1a32dc7a90cab1eb432884890e9224d412487130f62235440d88c88ca3099c49a46218c5623222bcc8091009121e20984f684bb0aac13282f10c51086e17f881b110d08660a7810a83fb218c40041ab90220a62093c63709fd017e2bc810a801b0ad40fe805f001a049c151405f856a017c310400d801a097410d412b84da240a02fc1fd001a04ac15a806300be004c17882a302b20bd40d582470432121a326c6790e310dee27a837b09ed1876174829285e7102c20a874282570ad409582f28c1302ac2b6439f825e0e7a1bac4c706ea1312303c20b09d516de3fb873a8b4709bc4a044fb893613ea2afc11d115506c624981b08a73099c18744f1881a13da260c4f5059e103424d8742897f126c27a44af83760552251c5330a8203f224fc7dd05be1c6a24bc7f310320a1413e8a07143d12361fd81730842215a21bc401121505f62af817c88672294438841b0c2d10b6087885305310eb613682df12e50db64b0836c846b128c4f6413b809204ea045c3f509b213b43128847133a173c1d284210c56171c1d9862f0bce252444c82351186053c1c38039087610dc045836711f90db61c2836c8453144c1144133816604ca028c3d500a10eae1888a1686ef0e1432a433586ee0cd2197c38512950cb600489e086570c541d542d78d6a181a152c8c7097d09a626e899284af11d4413423781fe194203bc07300ed08364bd898c83d703544b440ff893e12ba07ac49d126d025636a864c802f005c3df80f5012a02e412b8704812b03fc3ac8095002e1efc3e580f50e4603cc08087e3046e077416b870504d20a9436381eb05761fa437287e7041a014401587d485af09b41408577086a173c3ea89ff07a21e42152c3a504d223ec36387dd141e1e441e887d50c5a1714358423781fe1d6404a80170f7e1f2c07a872301e60e943f181ef0e0a09a436382a511f61f74507879107a21f5411b86b0854b1d6408082a70e7e09d402889910f2109a615e8a3284af03fc3ac80f5002e1efc05380b305120af4363423781e6170c2e688110a420a64316810b05aa1b1c0af897083f30afc4e341ef84da02e432d829681ff1c8c07a8095002e1efc3e580f3074a1f8c3d780ff0e0a09b405c82810aee15fc40885cf11ce0a5c4a989ff021604344ad81df0106269c24240ff8e4603d404a80170f7e1f2c07983a50fc603fc0e787dd0896283c3c881ef0d8e02cc0b5810b07a2151439487d483df28cc16582b10fd21cfc13a82d709be06fe481858d0a6903fe39180f5002e1efc0df87ca812b02540f78758812b1c8c3e580f5002e1efc07f8705035a0a1c14580a703d61fa41d288db05760af439f86e5012a1b1a0f7c0170f7e1c8c3e580f501fe1c140d681bf850e0a2c05381eb0fd203cc1d287e3037e1b1c48b873f04ea0b5c26f89030b0a1ffc296844b10521f720f5c0f305960afc15986c70eb21cfc0b5827505ae286c08541bf8802275207fc0f5002e1efc39181ad0f961f8c3d780ff063611943ee83210f220f4451a87d481ff02e413680f3074a266c475801b0b86173440885cf0a42240c14b895313fe042c0ef81530106121207ac6a301ea0f543c840f5802e0cec07a87dd01fe1fa444584a10fcd03fe07a87dd002e1a8c19d81a903a2070c2d181ad0f961efc3f1833901fe1c141d28723100615dc2bf87f71046173c31583c701d606fc18d8461091207ac1e987d483d7005c3df87cb074a0fd448a84ef014e02fc26f80a50d8e04a401941bf802e1a8c19d80f50fba06a40d680ff0e0a1c8c401857f10461f2c3df83a5037e243c1d941bf87a61a8a0d4c0db0c6903d600b87bf06421f8c23a844b0f961a8c07f87050e4609b43d7867b0ef60f4c3ea80f50fd206a437281b7117103d619083a507ea0ecc2e180f50b9106a600b87bf06421f2c07f8705074a1f8c0cb82cd056e1b1c39f80bf113a20820cbc32109ea13dc24483e910ea209a0adc44b074a0ce4190847114160eda07fc6a3002e1efc3e587e307aa0f4c3c887d5067203fc14580a701aa036408b86c70c6a1f7447885c30bf21e4401881eb0fba076433040ff8fc61f2c35183d50f220ce41e987d5002e1efc1d281ad039e1f742258475064211742f685f50b9e16bc411843281b7002406bc04f0a7207bc11b81e4812b137c20089050912124c474406581b20734145401781b61c1406b80950fba019400b87cb0fc61ebc33d877b0e460f341e783cb0f221a8c3ea833908ea162407981d903be07740f58045027603fc2a1810d0b6e02a440540ff9022173c2b183c9078e054c07f413b872e05dc1a481f9021d03fe1d6880a81b7035c03280e10515035e03281cd00ca0f3c35180950fba0f343c883cb0faa06b40e480d70dc9025603281d1065e019606d80650fba02541e786a30276065c0d681a907961f5407f86e501ae0ac451940ff837e0ad42d18129136e02940ad80fe81af1f8c39187cb08ea16240ee81df0e0a09b407987af0cf61dec06b80a9016a) (ReplayFast.packedGroup 6 0x9b410f83d50f2e1aec3b180fb0ac6204408983270db1044e00680630a7a1cec2f48113022a07240e9814281f70f543c2879705be0404075853d0db215043e181b70642200c2bf87f71046167403580fa8a83271c3e3453d801a018c39d85e903a600d229dc49d08c514460cc81e28663139419388471132027a030c29300c20a5204fc4e504da0b7c4088239108e26b414e82eb0a02027c1f0854e864f15dc2cc880105ba02b41bc415181820c9c44e815082cf10940b342d989ca0e2c3cc880484a303041938151106e0ee20fdc1ad100503ee17f82dd049a092c4a880fa83b702b447d406780ce03ec0ed895083cf05ec182808d087d054606089b8823721c443285ff1026079a061c1f706ed01862b68061076a13340fd84ff0a8208cc29940618ada026c07d853d0a8214ec29980c30466008c46340358392013c0308035000a046c0a1406b815a0b62033c5170a22142c2a080fb00d6019c0a8872d09c21992110c8050c661d9208dc11b0662094411046118fe6200a2b6c387070a140a1bcc5770b32200440182ff018206bc126824b10150326384871506f21b9c06487790e0e07fc210871686f31c242b686cb0e2a0f5438b870f0e521aa41bc871b036e18421bcc70f0e2a1c7419c871f0f3a271c41f82b90c720de2308c3210e3a112c19c847508ba265c3ce456d8e2a1c2438b8421074a1c4c35482cd097503261598871027e019406486108a93209440040c5833203dc06244bb90da1c7a1cac3a30976183c1ca851885eb05cc1fd881e85470d842b141ff87ee05cc42b84cd0e5507ee1d283a901f506f6056856c8283069c308413d8f961f12094c4f706f613d4206849b0379031e16784f709ea103424d854880c70ae40638129136e0a8c0ff81fb05ea04f40a08063081a004241dc383070e1e5c3ce88410a05087e455866283a70ae44ae840d083201840e9821f0015035606a883a8983130427b48fb8752249a478c0bf03fb07f418043f387e612ea474c087087d1946205865091c30b54174872511c2022c3ab48e1856604fc143829f019203640d3860a8e5713943958033014e04fa445c7210aea1c5a3d8c6a90f621b1435d86b305be222a468c0bf1001207e40f893e918f24cc27f48b9807200ec14c48ab80720d8447042f582ae0bd2445c42107ea1d244a1484b8112212a052c1290149050e030814290eb1b7419086d28e0f0b7c16d870690e7029c47948638ae207b242dc92f063211823d4c6b90f521e72429c87f06722712427c6e90eca1be23f5c3690fd62142425c08d08790876166821c907b107c4b348298f5a166a2b2c0bf139d114637c86f10dee1a9c2108450830307040e6861882fb0c0417f8089049605f208dc11b03010786285856503c1031601080c4904f07040e6860a902707040e685fe901f07040e685e88ff71b143ed872b039e1fea404c08b0d89062642385cf12561e3c0c487c88fd30364145467b809e034c33d4181830201fa0c4c3391409046e0298189023519ee08d81810cf5146e225832110ea1172228c33902e60fdc28d879c824f114425a852d024d1c8e20087228fbb0b3443647cb81161f823d8c3cf0d711eb63f987ff120d1ea636083390d651e9627f850309b210843e4435987ee0d620b8c17114411e7621089f88627211c2e78313140a1d8a01ec039007a24c433146ab8d761d94355473d8f921d9439e479983360bfa0b3c16708751e5621083a501161b143c787db02e60fdc190884b0875123626c848c8f031084346884111851dee3e487bd0d8a1ca621087288e930e9431b863d0ffe16cc4fe473f818e034c30b473b818e034c2f4472f880a20f43b24729874a1c4a391c0bf09b215ec26a89088287050c01a841906611c4e05f872a8d271054009c00b00261a4a37ac191030a01fa36ac41906311a4e00886148cf7062403f45b98016004400985b88cf30adc27a419b82ce066a32dc17310e510e61fb84388cab202422f4651882a1872314c00b0022004c2f446218802249a30ec0110016004c30c425d80260d9203dc07b04b916c603d8938801b01ec006457980f618a20c1c07b030515c603d88d0801701ec005401180f60042129c07b04a5004e03d8012808301ec020456f80f616c2178c07b05e101fe03d807e8a57129c0d9815489b70ae442744c3904a247a04cc581123d024e049809903d912c641b891e871f1224310436988760da421e438b85b60c021c4c2df046d0d86210852a86bf0ab427a4359874a02fc1da434f91f61fc42584337839a079a124c819127d08de07989da8427076407f420f86720f0a101c199101508061d284210e55079e06c828e80f701ec3d48389071e130a09fc2b3051104ce2108a1c825b077428540ff84ea187203dc7a900f6097c49a407d84da0b7c149407b8daa1ea432a87a90f4a03fc244835f06c2181403d872f025a1c4c13a84f70f62139449a8799026601f437a413389420e2c1c482870512079c0e680a7077a1e5419b8613069e0c843c0412d8e5e19443a487a5091201f437a835906be0d8416584db002e24d438982490f3204b434983d30f3a05cc181412d82d6204a03ec44b036e04fc2bc845a80f7122403d813304021bd4151807d11b204b4144407d80fa0a7a100c44b036e04fc22d85f70b02200c389413f836e0e241c7847510b6)) (q (ReplayFast.packedGroup 6 0x4a075c599108e22ea072c229084214fc06bc0fd04e6076a06ac4cd09c20db2064c31506221d7c475868a817b00e432f88f70c81026e0108563013602f2006c00d002d02b605689bb00d5031643b8802817b0bfc18085070112089c1014063892627ea006c3cf001a018c3e9874f018a1bec3e087190f6a018406480bd0f9d032626c82df0cce1e6c08085990c4a2354180893f1192100435e897d01aa05f41048735122209d451640bd87aa1e1c19c83a509b20b7c33387670f3620442e78847126213fc44980f901ee03242008437103e02f40b788cd04ee188a064c2df0cce1e6c08086bd12fa03540be87350b3609d407f846b0a59031600687190e9e018c3e987b50cce1d9c3cd81010f820e943e7806589b209b42bd82df024e03042bb85990c4a200c4008065119224fc01080ad07e20ff40aa8453033214d42c6807c818309b416f8811108e20cc42c807c814b0b7c408884710be01f2032c2df060205f40a38911108626b2031c3cf001a1d3c38c83d50f82019437d80630e6a018416586bd04ea13943da83a50f0e0b7c33387670f3600c43e683210f9e0ce423a844b0c2614b4033c9df017a16142d480f911822332032c00d0e9e019c032873480cf1c6413687b50f820e9416f84e500ce1af405f88f1124e09fc09888a880cf0f5409780670db61f743e8406789ca1c6413682df0cce1e6c0808067100606b40db87cd065a035c31a40678aee1fdc11c859d028a05f2032c00d0e321d3c13687b50f820e941ea878705be199c3b3879b00ca1af405f89b311e2249c13f80f701f205bc1ff85770afe1fdc40888230b3a01f41db82ff044e0c8c31189f7034220ca032c00d057213dc20684190c3a12fc3e8406385660186438886500ca186201ac5b7105900361e7800c80470b7c15180f90842044a006c3d5001a1d2c38a82df006a1ef401186f70f66250c31b88190236123435c82c70dae221c01887b6804700343a5871505be00d43de875f0cbe040413682f50f66250c31f85810b1a200413e8293018a26b2006c03500c20f5401a81010192003401180c90e061f241d284210f1e1eac3bb82df00c600cc39e84e504ea1e04072863f0e9203dc07c859507ee0fac45e829d08fe04942aa866480c70e9421080d50f2a11543fd400d806a003406482df0202029403180670ef600cc15a80fa80470b7c17a808b0045003601a800d00c31d5c045874c801b00d4006402387ea24fc31785e702ce18ac2e3897905be1364312884709fe15b431885a1102222e446a81e70456018429784d504f2245401183b2814b05cc478400d801a05cc44582df11e2029408a400d87aa04043d880c9001a0294033c3f505be09b4045821f03b61e5c3b1893f0c4a18c43178811108e16842c085e7135a01f40f382dd1002030403340a581161be4438833710ca17a2006c2df07aa04043e4811500c60a8c07d803301d6003439f811f014a22343f240a58e7e013c052411f801a0724052c0a50c2d04563818871066e219430b40fb8dc61f2421087ab0cee1ddc16f8327031204f2064c72101161c5a01ac0c9006a1d2c07d82df0f261d7c32f83d50f661e0c21081150dee0b2c15982c90d7200cc36b817309ca09d43b283030c7e18f4126824b0b2a179c45e829d03ee047c3f5411588420b7c3c9875f0cbe09b415180f9022a0ae416680330dae1d9431f85a10b2a0bfc45e8207044103ee06480350e96046c37b82df0f261d7c32f83d50f661e0c21082a301f203ec08ac6b9022705cc20285230b32167c42385e71132140c0b884e104661faa07dc1290f7500d607d803501920f543a687450842044c37582b312c61c941fb88e10e921a32089c4210e8a044c356856506721d4a089c26d05721c942728755074a1d143a983390f3a1744296844b0ea222b449787a10daa118207dc03507aa1d343a283a50eaa271c3a98751018711d40cb4035806a032408982df02e623c41fb83d501f607fc15982c9084200cc36c86630ec61e1427282750f8a00c43e188f90b26179431c88bd087e224c0614113819200d408083d50226045416582b30d761aac31e85b30f51045635386f90de20ae4427863d0b661e7419c86fe82270b7c136821f00c600cc15c82b70d6a1abc35d86a5064e173c3d4406385be09b410f8062806b032416f803510e2219419b89f50bae07fc21085e8806b032416f803502e623c407dc12f07aa114437f4035819200d4069c6a7013f031c380403585be0404136821f006a00cc031c06308420e9415187651076039407b863f062e16842c085951042030416c406389ca0b7c136821f0f2e1d8c04f85770b321784410880507160b7417f80c1015a05ec0cd85930b22161c31b89ad00ce01f201ac3d501f6018c089803510da1b0a031c2df054603e407b8421107609b410f806301a615dc1bc8803036e1daa069c2df054603e4210883b074a09b410f88110b9e211c189807d0f3a226428184e109c608cc23683950f161f5c19083f30995018e16f82a301f203dc210883b04da087c4e380630ee60de2031c2df084220442e7884700fa1e74281846d0fbd00d616f82a301d60f54089800d00c621b406980350029034e25681cb03a60cd4233403581a600d2089c3a50da6045443a81130b8601541d94115938e1b82089c5cf0f3a0ce436f40fb85be) (q (ReplayFast.packedGroup 6 0xe4006869901ae049c158873504ea136400f86db0cce1e6c17f830112be092c12685190bbe03f42c28637120624ac055833307be0fc448440fd89b2164440c88bd041213aa00fc2af003e0b6c39a403980320be41d78039003b00743e940858eb60c0201cc03900320be41d780250df6003434c8531024d00e600c80d6803f0b2416381270fa5006617c800d075e009400c868300721c0c09e801f01090336076850c811b092c126852f101a142c2ac85c70c11006600c81ad050e00e404680fd00660be40068125019a1c840b387c8824b1a84043867f0e5e1a5a07ec08d007200640d682f9001a198414386a105620494362408d8072023400c40c78bce144a046c2df05b600cc0d6828705661c8201cc03905f20ebc01284d9001a1a0c40e82f9075e009409e803989b200640d680c7103a05e41fa84d905be0b84171817b0516144c50c843f014e108421189090b3615141d4816511ea023401c40c785f2003407d401985f20ebc00e8019001a1a84063803305b623b42cc88470e79031e17c83af003a0064006802502621a8407e86c5018e049207ec2b10865031e00c82f9075e007408d404b838e243201cc0390945006617c800d018e0b7c34282f9075e031c1fa84d9004a0074098817902f610fc00c808d02e1006650c842107ea05e421f851305c60b8416f84d902fa13b4318862b0a4215cc2e3896512f218243ba852f0a4e14fc07e88f5021e02cc05b89d900960e4c1bb8019091e07d4108417d9432108416d803313561b620bdc3f50492178a0b8c4ed10360592063c2f9001a031c07d416f844e08ac5064167884228bc4a98155908222ea098c13d0e061364006881d0d05031e26c881c803b04c400e80c701ae02cc0b58719060216742a389a50f81031e00e80c70d7a050e1658530820724c4368810c815702dc0558103052a0a64267827709fe08cc311401d818e04c400e82b3006603360668142828b07340e08014819b0fdc05982db0199050e16582b300660b6c0bc83010b32211c355412587ee02cc066c179024900760988179018e051406682d505be0b6c01982a1023a050c05983f7026a15642ab85470b8e178c00e4143854204fc051892c819b05e406680b307ee0496202815502850336066803302f20c042cf85e7107a16742a3896509ca166442384ff0d1a0bac2b682391022051c13a842f01fe22f414e823303ee059c07681250aa6155429981550ec619920b3c1790602166411c814704ea22f440880ff033a1394423829d0b3e179c41e859d0a8e259434682eb016e02ac09285510ec6143a066c13f014e051c3868871050e00bc35d80cd0bd1050e2cf85e702f2059c0a141478e3e13043544145818e051416f82db006626ac36541458262031c02a8179028e05140aa88c502de079a0aac59d0b3e151c2f388e90221051e0bc8155028e193a0aac155006605e40b888b3060a139442b8425070a1de4127822b044e13fc42180fe82e3139442b84250b3e179c0a2814282df26840884167884a059c42b85e30ffe244a0aac14513561b2c38686d8828710fc41e85990b36167442387ff0a8e050a0a3c039006e00ec216414392ca15b408883b90bb60c440a14145814e0a2202ec4bb0d95006600c805c803b044400e83b882870cfc1cc85bf0b7a156c28f84e1096d031e09880250df6031c00f813d85be1b9a00fc13d0d4e0fdc05981790602166c2ce859f0aae1ffc2a385e7003d04f615c817906021664423884e818f009437d8131010b1c0406386a70166080437c401f8ec204dc00f8084803b00740424131801a009434186990d3e044c098867f03fe108434b4131859603da08ac1c1039a1852043c2cb05120b2c43881ea804b0034012874f0d121d2c38489bf0e9902161dc843f0222021c2ed833f0732012c29485c0804b003404280250d2a1ed43de811505be1c5208ac4d90f261d7c32f88ed02c216642cd841f108e1fcc40c84ff119224fc23c836f0b7616d45048131035e06d408a8516826316d41ab81b3037604a60aa81158c3602a44b94025810a045401287d301ae02e409488010e3104a626c85770fee211c2ce862b09fe0c0417f88c9127e08ac0ba816306de11e41f8897e824f1af43ad811f8802207a012c085022a0034441802502370b7c3904115801a1a6435080fb81161a5a04dc8010136200a042c00d010a1a543da81790f7603ec01982db07161664423868d0f6503ee3da80e50d7202c41d6871481cb0ae409440c981e60a8a042c00d010a1a6406480d785be1c62064c719017b08dc3e04085801a03ec05c817911c600cc06482df05c6039415b82b9022a166c2a285e3060e02f447a81110a2602143ba853f01ae1aa208ac0b90fe61eb446f83e907ee1b0c35287a1036e1afa072c0c905c60b7c07d81790172003402a87ad0b3615142f18307017a23d4072843a81af1ca41fb80d6819303ec006802582f202e418089730b32166c2ce84cf09aa09b41388273108e1fcc3ff85471132140447588df019202f447a8425004a232a07dc00d01f6044e16f868481f703ec0068115059a0adc33f81130d0d045607d800d10da1a7a089c5fd0cb503ee0068681022619fc07d82b90d0e1904345869106621a12089c7290d2d03ee00680fb0cfe17f41fb8829080903ee34f80f7859e13dc27a840d0936) (ReplayFast.packedGroup 6 0xc5c226407d89b60392035c2db0e5d0016002867a80cf0af41cf4065881e1942025c2bf10e10066139827e8023004403380650095004600c8011007a019437f406780320f4c34e8065802200641d7806700ca225c07e81d101110196035801907a60194048808d04da0b7c03e87c91206263c4ff407d84da0b7c05c84d9116220044ed85770afe03c44088847018202942d7807d09fe0ec42368346812301ac00c83d300ca1c84046806b00ce004438b83a5067602e41d7817d012206b40e8828506321fdc1c784608123118c23284890636232445a88ea80cb006421886a10c821a2c348869700ca1a12033c06b00320f4c033869e80cb0e94032406b8022115400c83af012200f4035896b01fa24bc044c17d07a20c62035c019002200f40358019002200f438183d30d061b9c37c864b0dda0222048c01100321c0401ec3d1006100ee469842e803b073c15280908023006401d80110fae1f641e9869b0e36127c3e180f307a21e244ff85d90b1a158c21786fd00660acc0dc40118076004400e803d013a031405c80d701561f1206bc0b90e2e23cc2e6858112ae237c01981b70d9612a433c40c5803202b61e9869c8157200441b88f2807b006401d801d07a6004401e83d101ae1a3a01ec44b08ea0c8405580b9135216142fd85d10b5200f408982df04da27fc4ed80c5052602b43cb8763037606cc0ef850f0a4a05c4024891c822700f4190847508961c2c38b8339123200e423788c1068612d425c836b065d02ae190847508961a1434b80c5067206dc34084a904be224426283910966169a00ec01d0fbd027600c83d30d3a02361e880d680971f141c4871c803b004400e804b00cf1f1c1c4871e80971a7c1ea878c803b0044190804b1352174438f89ff0f8d004600c803b002200741e9808d0d061bb432586e70df20b7c07983a500ce1a9c0c4803309ca09d42178113136a16142278427085616443ff829d11e6027405b850c811b0f4c3e2869d0e3a035407986c100cf05ac05989d311e500761e8878a8023006401d8067002202ac00e806b87a21bc200ec3d10e1e035407986b302d602cc08585430a8a20443ff842f127a00cc1f48a3a8023006403580110dce1be407989ff0bb217442c687ff085e23cc01980b303350046190847508961fc400883a5032e0acc019870709ca044c388864f0e161de4365816b0166009c48c801d11e6184c24485cd033e13cc2d0855d07d20bf44c3808c822709d40df4011803203543f8832108ea112c3cb87630e2e1b6416f80110066139413a813d0b0a151414a829303ba077c35d816b0166009c08880490a490356165848680230acc33084f509ee0dec407849b080e0042035c01900d60f443c640ab87a21e12035c7c70e021c7c07989ff141e17640d6858d0cc210bc01940678896006401d83d100960f4c320868b0d221a0c34286970d1e06d40d78113010e0e9423a8321067200cc340867f09ca09d409e80670c25012e00c83d30d3d00ee00c83d300761a6c3b5866b0fb60f443eb871b0f8602243c4403b80761f8400c804b0f920e941e986a10862112c39082df04da03540df404b87a61a843e4870307a21f84390878f13fe283c2e881ad0ffe21cc145403b809600ec00c806b0155035e38783890f0901ae05c83d10f4619bc3b7878b064209a43e2817b10d500ee055801907a213640b7806b00760e24387403b91620fc405c84d9064200744798613007605ec136870a80d722c41f884d902de112c05c80d70f0a198c3b18475064201aa06bc887036e2532025c11f0dfe02ac26c87c50f4619bc38e83a510561b0406b804b0dbd035e24980d702c627ea08fc0ab023e0704373411f889602ac26c801907a60f440e4811f026204943598785074a06fc13a8033056221c420d88a506c9049623a8125039a283c2c481ad03b204120e6c6d900961aea098c4d90e1e04c4092804b0d95072616f87070e1e26ac09286ca8383192c376801907a21be404486f0815700641e980ab0d061a44345864108621a1434b83a500ca1a72055c4d907a60f4434e86970d1e0e94190812501561a04025867e81ab09b416f80d5136901ae0bd88bf00d615f43fb88070c56095c51c852b08b9035613680b901e6240c4d985850ffe035204ac4ab0129002e008800b04b906e627a84f706f6126c20385b8836b0acc27a84f706f6126c2038012835f0b24436419b8d4e062620988a682fb0d7411a417b8b9a171c2c0862b123e237c4648887094e09c413984ae82df1e5c1d28383070e0e1433640d781e60b7c26c821b110e05bc12686250a2a20442b38903053209dc0f1408985be13644ff85d90ba220fc2d088190c720bfc18088c9127e24ac27f8893011211e406b41318e361c3c38b86a9064204c20b8c16312dd059e14d819d03c5047e0b5811e82b7131c264849b0481009e02d81b9008e009c3b6413d8642112c2c885ef0536095c105845c82630e940554127858e0a22092c887092618ac2f8825681fb128423040d787fa0cba055c401130620d201cc3a5041d007e03f8247098d007623a815a8033006417c83af003a006438c801905f20ebc01286fb0072003434c80d7024e0ac439a812f09b21d9c3cd8275003e16642cd88110472206421782e7053a13b427580ed07ba0ff44ca401f80320be41d780250df6))))) (q (q (q (ReplayFast.packedGroup 6 0xbac280864707c2148c062842f03ba0332074c7c10f9a1c643ee89030db616140db861081cb1be437d89850dcd03261d7809b00fa045402ec05d01ca03cc06480d50d79039637c81250d75017637387170e320174354409181221c3a04dc71f0f8e1f44064870081231bc43c280c90f0d02161e5808880d700c4011801d01120f2c02387f1013600cc035878501221e1a035c08501ca2614035877881cb13943cb87630cc61f0c38b87c50db209d423a88ed0b3216744088239108e16ac07f842f117a224c28084ff03ba03b40fb841f08da0ddc1d58342810b1f0438c87cf067203e42cc81430109026e159813f077a13da048c9850e1d02260448047003a024444a809a81ab05ac058885481230be400880910dee008c3d987b701aa1ae40c4803304de026c38a89030b0a1fcc2c88805117a06b40db81f10dae097c254821c81ab02c438a80f3135d0226044802302020f5a044c047003a008c04480110f661ee419c871501f2166406a88390d71036e3e380a30fa1031e3ad83010b3a167c2a385e70222031c05886bb108a1af2063c6f9108a1bea051c14b0ec9024601286f6811b00443da408980221e0a02ec421016210140758972808f007401182db05be00cc02380a300221b9c38a871700ba1c640bc84210e3e01f43d086a907d20bcc058843b0a7617ac0d680e880bb103c3d0871e808f0b7c38782df008e04bc15c8146808f0b7c051808d0dce0f2c3ad80470d960adc02e40478e361c4432787170e3206dc35484210162160c14280470afe15f447385e7100e042c1b483ef087a03bc0448341067e117201dc3f1074e2422010c1b701b50076011803b004202443e981010f921c8416f80c901e61c0c1b0801d03b20a62048c02100220f2c3de40218076008c07880fd01ca00cc16d8101018e0244476816100421664210813d10221c5c109801c81230b6c3b387c10e3209d404889030df620440e7859911661af406f828a81cb031c09880e5006204f2072c3af08aa008416f82e305c21c3c385864f0e2e039438e402182f2136408288ed0e2e1d8c33185990b3609b409489fb0a46211c40c89730042066427f80a90a1e11e450840e589b205e4210862707da0fe419c811f096a03944ce413d89b21b9c37c82df01e610843244131818e04043b387c10e320b7c07980910df6007409881d903561662098c1cf050e0ac404240e58c7e18dc31e85a11032179c0b283c501c9047e2da88510b4a01241cb843d0bd6179429085ab0c8e0ca41a240fd879603c207cc0f31022173c08f40f185f203c4012803b002200c437b40f18076008c21880f100221e4c3af80fc81e300f407c408d85be004438a403b804600ec04680f10fa61c8416f80c90f9104a616f87f911d903c61e580f0824f02c430f412582d602c40fe408d8076008c046876b0f3e04943e140e59096093a046c03b01e2008c1e5808d0f0a1c3c3c382df0209023626c80c7011a049c0b180e4824f1d8c094813c811b031c26c82df05c60b84385864f0e2e1c640bc84210c4e0fe41f6808d037606cc0a0408d82620234093409185be02420b1c315062e1c2c13681be825306cc0dd81b709b21d8c33187c111da05842cd841f1032232450f84a70251031e26c88e50f3618f40bc80c682830504253848b0c6218bc42685810bce212c49241418b6a280c30d850f009202a448e413d89b2198c3e084970b3623b2098c17509b2125c21083971101023623a833909b205e424b842101ce02342f18369087a12d41cb8a02824f0b8417184d90eea01c4504860d0aee1fdc423862b1192129c24883a3065e13f2092c71b093e041404840e5820a024438c403b80761c0c07880230f921c8407280f3079613e43e9403b80761f0c01180f107961f34210849f02c1047e50a8902807703c41e580230076045637c86e70df6018e16f80f309f100ee011811500c61d6c0bc85310f821c64158897d01e600cc01d888680c7049408f810500c5049616f87070d520ac447f40638e321af4031897d0a61047e38b86bb00c6037c09386d8822b05ac08a811f0aea1c6416f806301e6280436d8045111d047e38b87c105be0bd208dc5cf085104563e885750f8d044e07080d100290416210816081e303c400887bd00221d7c3c982f9004a10c401180fd8e2a0b7c04887b281f3004437b40f18046004408086f70f061ef43db87b90e2a1ecc22584750b12076408281ad038e1b5c06dc4930805026e00887ba810f09bc019402381b6021c34180110d2a1a44345864107960f3434c86970d1e026c3508685004619fc20b80f10d361e8434f40f18c821a2c34880110d2a0f2c34c8697079a1a3c34280230cfe1a7c008807d01ee1a1c1668221036e1a0204dc0110d2a0f2c34c86970d061a4434586410d0a0b7c151894301f218fc2d085810b1a026a072c0a30235021e06d80110d2a1a1416f83cb0d321a5c07286a1010e19fc078806b0d0d03c6330813f01a20452072c3cb0d321a5c4a1848d0c6e19fc40c80df05120b1c340888713861a6a06dc2f901af0f4c00640c584ea204411c884701fe22f427f823308fa03141d1856b0c1d028e16a82df0e0e0a841598661027e0a7c01780a30281031613a84e502ce03fa013c0af004d030623a851a813b074406d4091846e0f62013c325004d02361f6841c8113) (ReplayFast.packedGroup 6 0x1b0438e800907a20f3407e87ce80571f7c02787cf07a200aa07ec0fd0f71013e086804f05aa1f8c38e80230f89043634e886510e20cdc2ee404f809e0c2207ec4310f8a1df42e2805c81370964184407181c20a3a027c2670fbd00be2e3802e809b1d4c016c01d0fc5002633880170f8a007438e800704ce00ac3e78029001200b41e7805302321ee418682f10116037c3f0824702b609041ae823c805b007403880068053099c0d281ed03ca22dc12187f5061900260048029005a0134027892307ae07941e0824501fa131a015c3d3005501c6133869d00ae008c0478900803302a400c401b81e602e413685c30b9a20442e785810a4204ac14b893105020434085809b0462006c041848500e20ce42b48510823f09bc2728832822b0c3c184819105e103f61b9823c81d708944a140d781ae0f3c3dd83d504ce0f4c0758375098e08f403a809300a61ada075c3d507a61ed425987b30f7a1efc3d2863710321efc3c187b901ce11d43db88c902fa122442d40d787aa0f3c38a87bb0f061ee413383d30f7e1cdc3da87b308420ce406b82ad0e62139406f82bf04ea12cc37b85050c7e18f431d85810b6616b41e184d1142611ca06fc3750fea131c18689470479035e184830f0dea091c3fa40b7858621b2055c1b710f20a0c18f83250aee0cac511404989be20ca01ec04902ee043a003c0d70d121d3400386eb0e1209b401e8745020203cc05b874b07ae02e40558757074a005c26c87530672277c225811f0ea102ae3a580070dd600f43a28755112a02ac3a840b781e6001c375826d007a1d141e5874f0eb21d4c2108339079217642e8883f0a42163440c8639025610bc14b82ed05de1c9405b875709b61ab4058862c816f195c3a3874113d624fc23484b507da0fe409d8850800f00f43a2800701ae00c4344801705161d443848753035a03cc19c8a0f0e960f2c3a7842101a217642e7858d0bc210bc39280eb027e1ab44178756807b001c32b87470e820f441ea83cd0e9e1a243a580b70dd6014421087090512011c01e895281230f341e88362807b17643ab852100ba258a017c5e51089001e0038745079a0f4401780b70dd500be00387450e9a0f543448709079a1d2c1e8874f014e00bc2e185cf12a61084028402f874a1ac448a893d0eae0fa44b184f6800f00f4003802f0ea20efc2324007800e0034003833b07ad00f6003874f014e1c2401e86eb01ae1a243a680fd01e61d2c06f86ad0c5a150c2e7801702661d4a01ec7530e12001c3a780a70eb20034344874d10020ce407985770b9e0342003c74d07961d2c0038751014e03f2003c1150e9a10c405386570e8e0ebc1d2803d07a61bac34480070e1203cc097826d0dde200402f8237009215dc048881112da05fa08fc74d007a1bac384892113ba27fa08ac3cb0e9503f606b86890e1223cc2e185cf13fe1d4a05bc0250eb1011e1fa84d908420e9401180f31346254c17782ed02ee17642e8852f0b1a1ffc48a80b7008d038e3ff881912a9034621083c8819f102c34940cb84de20b202ec0b30c5900be01783cf001e038a017c02f0c16033c02e80d101961d5c16981cb042a085c3a8875501a21bac05381ad050a1fdc31585770bf2033c35687590a9a1d3c26284c9073a12cc3a2875301fa1d32065c0a700ba034437581ad050a15dc408802f0c16032c3448115056e1c9413787590e120ba4481874c822b034401781d70eaa12841de84f280bb035c08a811f0eb21a243aa80d10dd600bc0d680e3001e033c0eb86ad00ba21b43ab40e38eb21a2406886eb005e06b430580e3034e029c384887b0aee20443a680f3025610bc16a81390e49047e06886eb005e029c0d681c30c16032c06786890d5a0a142bf88e707961d3c384862d0e9904561e5874e81a3034441341118bb2180c4f9400388f606741168002820b2214412882081fb112c23a89e281eb09b42a540f184da279a077c0f304da27a2076c49309be09d423a844b052a16142c885ef103214b414d829d08b213bc05083db03ee07cc1d540eb8562229414388ff1025017e02f880081d3090c0f240c981921f12072c0b310610376244890481b7126c3e840d581ea181424d87d8819b21c420d88a50029032637f82370e39031e00e8016814b02e4137892681470fdc09a409182a6024204dc1490431011e4ec8279008e14b2048c149029e2732031c79700c5023605c892100bf03cc02f40898ae21322042c3a5139901f61c189f90f2d01ae06e81d50519018e3b1866310a1011e0d08296806f134c22f402381e600da00ec01d079a008a01bc421006d008e00887150f66008c0238063011901762a680b11299011e1e8801c806f0d8448181550fdd00760358089008e0074011805d010a00dc01980db022a024403e87848123028c38c80f30f42035420b86bc80fb13943cb87630cc61f0438b87c502f223b429185990b3a07740ef8811108e02942a385ab085e13fc2808647096a11b41bb852500920d2201bc3af01361e8403e83e9082a102c08a875b01220c0406385990b3e00dc2f380c9108a1f3c38c833901f103263b187c10e2e1f14314843b087e148c23b81df06ed0316079861e80bb01ac0448047003a008c04280c90066036c272809101ca09bc02e812f01d205e447685990b3a204411c88470626151c4bb829d0c9a)) (q (ReplayFast.packedGroup 6 0x11d419085a681db00643c9838500fa1764014c581005103a62258475002100a604e871103f618d200cc019004b0f2c0014019805217842f585cf0bf2160429080250031036604d803280331d74037865d070a0e1c1c183cf079a1a443bf87970032191c1e183c909aa1344079827d08e606640f040298a2600963d583cf0d2205b40bc86b511461d1a008c383070e11ba006c0c7000d000e3e880030f9a00940e584a508c5000e00686fb0faa00a435e801101b21cd426f8025040a1d9c333871904ea0ba407487b500c2100446883a904a215dc3fb8811047218ac283829b000621a2074c3cf0d3202c430f80f30f810366063874f004a036437d81c711b5036601486bd018e1d3c01282a904b61c6413680d90d3202c4400857710220c2416a89030f810366063874f004a0aa406c4029818e1d3c01282c10051037e12181e880e30af447f402784ce0452012c025001a1bea012c719004e00943e8406583160c32030c0bf0c41009603087c1079e1ed41d2826d0022019449384010049019603083cf0f6a02fc012c6bd079e005c01282e900e61cd2030c2d50d32019400b874f05d2099c39a830d00e61f040af80ef0d79009e03280270e9e09b428380610fee18ac2bb8847002e004426c84ff119212cc24488610fa101860ec827d035a031c3a781e904ce1f42013c071004e1cd42c287f304da09fc03d86bd11a202c406b8698804f004436d826d0b0a1fcc13e88190b22137c303829a801f0c84309400d804e1a6403080df001e009c34c818105161f4408b889f0019037e013869901be22243f4861881bf073c3e6801101be124c0e386da81bf009c34c87c100120f543c3833908ea112c0d6845b0bda17e423784b3004e1a643e883d5001a0a9c13380de817b01cc0194027817a1f3401380c70e9e21f435e81cf00221ed43ea84d908c612244cc87c0817b1f5400884d9004e1ed4063874f10fa1af43e080bd0576266424986da817b1d3c014c0290fa1009e05e87cd00120f343e0878700ca009c3a782a7057600cc36d87190022199c3cd80f301da0ba43ea402790e2009a05ec3cd0061004600880718e9e019600e87d480231f4c00886fb057e018405e807100221bec3e9806506c603a408dc2bf003e13d41bd834e81d301941eb40db891213d2032c0bd077a019205ec7d30022236437d407180221bec3e982bf0a61019600886fb10ce1f4a013c8490c3206040384011804e1ed403280110fa901963e980270faa1d3c3da806501b61a6407482ad017a00ca074c7b500ca1d3c06d86990172199c3cd87c10e32006c02a893c81b71f343e080db013600cc13783d50f0e13dc16182c50db61af40db80bf113623ca06dc0db07aa1e1a06dc7cd07d2036c36d82c301b200cc3e083a506420ecc2e1811f0896002206dc7c1074a06dc1ea878701820022032c74f0f6a03a41f4806500660d7c156837b093a187420686bd0e3202fc08d88d080cb1ed4074874f01b6019205ec71905d202f208dc57f104624f43e040db8f6a05043e0800904de0fa4333879b01b61e1c09f811b0505050605380bf0d7a0b141bf840d1452187209fc3a509ca09bc2bb857f0b9e20cc4118039076606f4213831c823706b40d440db87aa01963e086990e320ba411b40278fa6005c013806501b603a63d087d081b71f341e7801d0e9e009c03280e90db6026c01986990f82032c2bb881101b61c62074c2c309ed036e079842e804f0f3401380db09e5009e00e874f01d21b6c45186bd0012009c1e78698804f1e1c3e083390e3209b423b86670ece1e6c05880f313ce05a409f87cd036e11d4225882d0c3e162401388790aee0bb40ee831f023504fe24e83bb08c104f619c8931132e095a09dc3cf0d3e1f1c079871e82630f3c34f40d9805604540c28130802b03644328014815b035c34f402b805602b2039c02b00e5013e015804e803f00ac00f4029805600a208ac02b022902260158088827300ac37a407b805601ea09ac02b0af104ce0158182826300ac1294129805615ba092c02b05e101fe015807e819300ac2d8404d81622722021c2bf061d00fe26784d5120900ae33a867d003a1964021803f10b90026015800907a61f3a016c247048100ae34e802b0dfe01343f0802d0d8203243dc8401024a17342c089210e39032600483cb0f9d00b6016875300121f3c338807b0e7204a434e802b0e3a032400b412580561bfc05c893d0f89013602680090f9e0494094c3cb0f7104963f1869d00561bfc05c87a30cde1f1438e801b127a0fa404d873901930ba4064410d91e609bc25840e985861fb2056c30f06160984178403b89ba00ea004c0090fbd026e15684f680e70aac027818d03060bc404d404f86160c3c13582f0803f099c184830f003e069407481ec803f055c047834d003d00a613385390612013c0ab82f100fe090c1238863098e0d3406f400980520f540044029805a1d4c1338431005600a418682d50d3a00241e680c90f7100a638e82670ce2057c0278073015a1a7408680290fea015c1228922821b00ac37f83cd0f8a02343dc40ad87aa0464014407382be00ac37f867103061bd4360869d0162017c3e2404f80ea01cc04786b710c500ae02687df00561f3c02780ac81fb10040d8402b809e1a7401582bf0fc21f141e787b901161f8a027c02b057a) (q (ReplayFast.packedGroup 6 0x244ff85d90136163421786e881eb0a6407a829681a727fc004409b8e0a007437580d30ba21ffc04d870301ca01ec353409b8e0a0074375809f06be026c0aa81170ed21a9c37e80b311e5034e382801d0dd61bb432584210022254c38185d9055a148402e80d2813f04ac38186f1079a1bdc37c83a501321c1421081290d06007437586e712a617443ff86b10d4e0b1404f412b8de21be41e686f702521a0c04c87050dda192c00886e682530f54378412584c6008a08dc415125103fe154802281eb09e403740e387520e9c0b740db81b61d2c070c04f0f75036e4518006814b0fec2f9409581da0c3a013c30b0612058c09440238db21b8401186e3014a009c07186cf0d96005c17d8985017a1a92011c0ff014a009c04a86dd00461b2415f80f50d4a0024025828901c21b5c06d86d30236024427b40db857e289c2e4880701b6095a070c84901c2165a07ac0230d9204bc15f804b0836262a011c6cb01ea1a9436c82c5026a1b9416a80a50046009a07ac0f50db104862c0892081eb009c05880f501490256052802702421a940b680170d96272c36c86c901e602c442a82d505d200cc04d82ad06be0f9404a4121858a13d427b840d0129029600481210dc603fc01380250db21b5c1d2812506be1b3427a84f3057e0fa405286c8824b1b2c24480250dae026436986d9004e03cc4ff813d0bb21b74018858112421b2204ac49d0129048e00d837c82431b6437080990da6048400480250dae009c4ff86ca824303fc01286d7004e17642e885810ffe039435280ed00f614e43668957041903fe07186ce81f30f5444a40278d02002408a80f90dca00741ea86cb0d9e1b4c1e786d90dc2009c19c86d7074a2254366879d0dba09d427285b30896135a07cc6d90dc6045400b83cf01161b5a071c01d0dc9035e23a80fc804311d401040cf898e1324241802c818b0c3418480ed05a102d635d88090d8d028618f84950ac1025e20080e280070d6c09f800302ba0e3203fc2ad0d2a1a7c1af84f700ef126c06740678dce019c354405f869608ea027c009009e035c16a83d504ce237429b830d022a01fc08c88b706ea059c263404f80ee0b5402787bf04ce0c24186815f0e2a1a54174873105561ae42fe805f0f6501de34a87bf00ee02643d980230e2901de03b86b900e61cc43df84e5009e09bc35c87830d2a197c3af87150f6605a419c812b01e603b407c85850b1614e42bb85910b660b0414d829d07920f1c36b81f301420f8c2158821016a143203bc695009e17f438a80c50f65013e37b814100ee03fc39882a7024a013c1358097098d03fe37b87b30e2a01dc16a80d70d2a03cc0a080090f7e09d413384c5098e10bc24483910b0a161c2c8863901fe14e400f8169028d03fe272865f05760afc15e829d05361b5c3de86b90242048c0f981f7128602643c1803106721edc225847501fe158203bc1410dee1ecc38a87bf00ee1cc417480d70d2a03cc133830d098e10bc1b0814682831bdc3d98141028501de153804f061201dc09441438e2a1efc1338309061a0afc153815f0f7a1cc417480d70d2a03cc217858b0b0e239c31c810f128601140b18165116e01fa0a0c4b30dee1ecc38a87bf00120b5401680d709061a540798267099205043c1803102d20ce43db8143089611d4092846f0e62180c2c6842e8283035c13386950f661c543df8023028100ae154802b06120594092417384b6131c1ba8167012e12f4154853881d30af4452408d857e0a3a023c26f04fe15dc40882e7086a240c04686ef05ca020c07440118022011a00dc011003505c6008850882df00443fe40ff80220eaa077c011065503a6008817e80df00444ac406d8022147a034c0110909018e07f8297129e1a1a014c4d3052211c2008c35506a60d44037806d00d2018c0148793074a00443d58385070e0e0c00b84d90cd900a601486f306aa0d4c1a8806f00da01a41c2838707060f343bf801700121e5c11f80e902dd004600887a680330fa446c40118012006437981710e221e5c00480ef0f3e112c00886010b6605cc3c9838507060f2407983cf0d2105ce1c2838313f103be07780090f2e00643798385070605d43c983a5078617443ff87a702e61e7c23a877f07aa1a4406386b10e8e258c00f41738f4e00243cb8385070603bc0ba8793074a0f0c2e785e100321bcc1aa835306a201bc03680690702271c0fc82cb0e8e0b5c0b9843882eb1e9c00481750f3e11d41e6877e82eb002400c86f302e3005c0fc801d0e8d03be00480190de60d541a9835100de01b40348099004a1dfc3c980ef02df00c44ba414182821322055c029015505ae218819482d310c41eb4167886208f2001c449000505960c9800282c7061c00141618812000a0aac4070005054e2228002829f1104001414b8886000a0a3c4470005050e1d0800282830e74001413f8736000a08fc4110005045e2098002822b0f4c00140ed831e000a013c2ad004d02661e880028053002400cc385070e006404c80ed0f3e1ebc4f583d5079e00a431f40ed81320f541e7877f01de1e4a04cc69100320e141c383830f2e1ebc4f5863d0b661c4407983c880fb01ec019401980321e4c03e83d50d220f443888003137e1e5a03ec0190f260e143bf80ef0f3e03b4348871100fa09b404c85d881df0e1c1c183810896) (ReplayFast.packedGroup 6 0x27fc01885d90242024a01ec0c7000e00043ed804d0d7e00b606380070012007434d82670132009438d87890f86038407989ff067202cc2ec81030a42011408581ed0e4e057c121830c8003031c003801d002e000401680e1007a012c34d804d0d7e05b4059871b0f8603cc2108084809b0b1427880d509e9012e0638007112a1e844e384a1058a1184048805e807b031c003802d01c2005c00480650f9100b606380070002002400b801d00961a843ed86770eee1f2439083cd02fa03cc3c7833901a200c4133809b0bb2024c00a85210b1a158c0af803d0216246c0378647015204b2000c02d0002031c003804f0097031c003801d04ce0f34451811b0136005403c815a8003031c00380090896000400b87c904ce01f421087210f1e11d407a8988805b00040638007005a03e43e4402d875e00040638007003a00b404982bf003e05a2016c0c7000e012401683af003a05a2016c0c7000e0cec016804b003e0b144df86a88097031c00386bb058a007a016c1b7017205b41fb89d70b061eb42bf80450a8a147402680a3026e053402d805900d2099c11187268003005c0638007003a1a840558009009219fc342869700020ebc1fb80bb074a05a41da801f0b9a0afc15685810126032c01940018842112c00e80ab0cfe0124320869500fe0f3403b80330d1e024c272827508ea0ce40658089034602842c0804b0001007600b801d000e0f54133811500ba03bc09c82670e4e0054029816706ba00b41ba405d822a099c1ea805d061a046445b80ae80bb045413383d500ab091c0574051817a1afa025c4b5022100e61d28122802b033c186400d802a0032017c02f1279005601c8015050d00ae10280c4804700ac0114049816e008a020c371004500e60e3802280530b0401140158576008a002c1010082014434f80050d8600e438080290fca0afc0258865002a022a014c04100a2001436184010d3e00e4380871f00120f543c680310f8e1f641d2833908960c8423a80c1076606b42e188db0b9e17e401983c700520122028c0550e0201743ec8031139602643f2804100aa1c0417c87730ce601443e380110e3d017602a870100820334361808d0b8617342e78521013a1f1c02e871e813b010400480990f8e1e344ff871e811b01543808041019a1b0c059808d01321f1c479878c811b02cc1fb80f680ab010402a80d9013901ee26f8401077217342e385810c5602fc4574055808202e417c86730d8601ec019871f008e1f1a020c0e10262005c020803300f61b0c07080550e0202c438f826d0276023409382d50616057c4f3408d808200cc03d86c301c21f1c15687e505f6009202ac8db054e21240a240418e3e005c02a86c304ea03843e382e9015a023448182e90f8e161c31c8040811b04ec3f2808d024e1c02046c04b057e2124089808b828a023202ac0e102760be400b82e9085e161c31c805501b61f9202ac7c70083250c01240058e3e00141558033008225140564041800a0b143f2869f022a022c00b40058d3e062c0718265026a041c020805504aa001202ac7e70316099408383d504b603243c681590212029c08a808b0fca00243e38339084201544e0408b81161f1a071c69f079e0382066c2bd019900e608a8017013a170c2e787c708421f1c1ea800900721e3205fc0e308ae21a204ec0c70eaa02fc3f2809d0d3e1f1c1ac8114817f100405f80f7927a1f1a071c5c70c56170c0d981bb09be09bc434883309161244071409d813a03662e6858112421c7a04ec09d06b21f1a04ec09d01321e3204ec0b10f8e24f41f480d904de002400b83390e3e0ba404e40ef82720c3203bc2bf11b201dc27a40bb814e02fc433868281570b1407b4001800203ba050c3930141000600080bb015502264de83c280f301d403c816a801f1a7c351801d0d12022408780990d1e236434182ad0d0e09bc27282c50cfe002401286970d2a17f444a800f0d35043e27b80898296043c24d86a3003a1a24044826700f2056a087c155023e004a080c7e7003a001a04ec3a501e6190c481406584ce03e435083af00fa1e3c2108339007217442ea85ef0b5a04043ed8031013a024c0be85650632026c36288cf098e00b4032410190fe205c33440f9875e01f4080816880fb1c841ea86a1079a03cc3de80170842230c2ec85210b1a0174217807d0d89027e07d869504ce00241e686970d1e027c34180310d3611d407380f5896602be26383750135027e07d86950d2e10841e6868f0d0a002413384d904da00d434d817d0136132426384890966228204dc65302cd00d623a803501ce008c25981728127002404d86fd0896027c23a87050e02007437580930d0604541e786f90dee108419c8321074a1e742e985d5072216b423782671275024e3808705003a1bac373809f01361bf423a80930df2099c01285890dee076440a8a0e81271be43808705003a1bac373809b0dfa112c04f847506761084079898910a612cc13381d9098e0dd4049816681371c0404f8705003a1bac376864b0dce026c00482670df20ce407c868301e603442ec85210b1a00f4217803300f61a9c0b6862d021e02bc02281ed03b203d207cc09b0e0a1c0437c8421001205f404f833b079e1bdc07c885b00721c0c24485d109b20fd43b8409b8e0a1b9c04f8115004a1a0c37c86f701e6)))) (q (q (ReplayFast.packedGroup 5 0xdc4a040118006003c19080c7000e000400681250016024c01180b900660434331876300f61aea007c3af00060cec0638007001e010400d400f818e001c1d78001002e1364001833b09ce003c13d80b90022006c004817d10b61264133801f0d521d0c03980ed02c200cc043802b002a208416a814f0aee157c1f3401f818e001c133827b002e000c19d800109ce0074490826d0aee20442e789ff0d7601cc031802b03b2251c4f281ec8037003c00880c7000e19ac3e186bf00e600cc38d80b9008d004600080110cd61f0c072801b0e35004600084010172000c1d7801709b20cec0be885b091221a401f84c2801f024c007809300060cec06380070062006435f400f80060cec018802c8007005c00080c7000e000c1e680e10132139c0078011003e00cc39180730169007e05c83f5020900460638007079a038404c8001003a03ea007c0c7000e000c1e680e10132000400e8093001a002400f80fb001e0044033401f818e001c15e801e80231aec32286af0021003e26c83f502da02cc017854d0c4e242404b803b0cc61d8c31286310c56109426885e30c6e15742e380a5026e0ee41b38081073205c42de84b5091e1204036822f09fd000e06380070f0a1c3c3c880010006007434782fb0d66261405e40038f22007434780c7000e1e1400180730066003c3c4870f004a0ba4070823701260af4074806b038a0d92007c0c7000e1e1400783a5004d003e0638007001e009e012804e801f002422580030016031c0038073006600043c884d9003a1a3c013800f0125009e0638007000600660768044801f02e413789d10b45002e0638007024a00a404a40038d661e14000879109b2007434780c7000e002401280e1074a02cc20080030f1205f406e885a8007000407285c3074a112c4198733018e001c00681250046021c0494001818e001c0008099001e1e3c3c280030d66003c00080990e1e007434780f30f1e002401e80c7000e009407083a50166099c024804d0016024c13680f103de054411b86ef0292020c0ef80688017010c0a988d8800703b4162811709e2009c27d80030015003e01e8001018e001c00e802501c200e4025800f0166002419080c7000e012402686690bee17d42c0882313ae0ee400c8092809b06b40db886f0125012e35087c90e4202cc47985c30b9e034a01cc009018e001c000803d00960074000800f018e001c01280e1007a099c01c86bb058a025201cc3a501860afc16280930d52191401c404b804a038400e86a10cee1c843e486c5007203b40498045857a14e201ec0010132031c003801d001200f401280e1112a1a843c787210f92) (ReplayFast.packedGroup 4 0x9bc19d80350d75007e06380070012000c00080170022112c007801901260084092830f003a006c184815702d6023c03a87268037031c00380090006000400b80110896003c00c80930042049419d8029061e0c2402a81328033031c0038019009e01c4000800f00360fec0018011001211d400b833b0d76039c25980af018e099c003401b800200440068493018e001c004844b000611d400b800f09b213a4312862b0c5e17e42f885e708b2006c0af816d04ce0c3c18682bd05aa03ac35d401b818e001c00880090896000c23a800f067610fc19e8267133e02ba00cc0090002004400b800f09b2000c1fa801901262604006401987ea02e42e588ee8023002400b8001001e000c26c833b018e001c00e8169002201c400d803105f61f0a008c0170002003c26c8003018e001c04980110032006c17d854d0162152438b401b86761aec354833901e6099c05780d1096628aa00cc00f00060cec00e8169018e001c0be80030676007413388d7015e026c00a8133031a015c45b4011802e000400780c7000e1f0c38d82fb130a0142007c0c7000e009c000801709b2000c0638007001e0044249801b0126002423a825701fa17b403385cf13fe006435d401b89260c8405c81b700360df426a84d10caa250200dc1b7092617342e48581100e)) (q (ReplayFast.packedGroup 2 0xc8424989ee801b031c003800f0002007400b809f004a038426c800306760044049800d001200c406b869a802301841368684801f005c0018001018e001c00780110012112c00c80930042007c07f803300360fec0588104803700040018017001e004400480c7000e0064049801b003e112c01080ff0066) (q (ReplayFast.packedGroup 1 0x19fc1338095057a024c076830d05aa01cc019800b00060cec19c8015072204fc0a7814b00221a6c42d849900260f9c08e81590b1e0bdc0d680de8023) (ReplayFast.packedGroup 0 0x1400e800f0d2e00240638007001e00740008017013e009407083a5001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1795488 : (runProg 6 (evenMask 217) (s1795488,get4 s1795488 0) p1795488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R (R u124 (R (R (R Z3100 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3104 u92 92) u116 116) u122 122) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have good : Claims4 f s1795488 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1072 u69 69),Z2348,Z3791⟩,⟨(R u7 Z338 7),(R (R Z1312 u28 28) u58 58),Z2722,Z3941⟩,⟨Z546,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3234 u59 59) u64 64),(R Z4030 u56 56)⟩,⟨Z785,(R u37 (R u7 Z1962 7) 37),Z3570,Z4104⟩⟩,⟨⟨(R u1 Z43 1),Z1128,Z2388,Z3866⟩,⟨(R u1 Z405 1),(R (R Z1496 u89 89) u125 125),Z2790,Z3958⟩,⟨Z605,Z1726,Z3339,(R Z4048 u91 91)⟩,⟨(R u1 Z827 1),Z2057,Z3619,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),(R u108 Z2466 108),Z3895⟩,⟨Z460,Z1540,Z2888,(R Z3975 u115 115)⟩,⟨Z701,Z1837,Z3427,Z4065⟩,⟨(R u84 Z892 84),(R (R Z2168 u105 105) u122 122),Z3696,(R Z4140 u107 107)⟩⟩,⟨⟨Z290,Z1222,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3922⟩,⟨Z486,Z1562,(R u57 Z3116 57),(R Z4013 u56 56)⟩,⟨Z759,(R u101 Z1896 101),Z3479,Z4086⟩,⟨(R Z938 u20 20),(R u37 Z2291 37),Z3758,(R Z4160 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1080,Z2359,Z3820⟩,⟨(R u7 Z342 7),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2753,Z3945⟩,⟨Z557,(R (R Z1654 u92 92) u128 128),Z3318,(R Z4035 u91 91)⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),Z3577,Z4108⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1137 7),Z2395,Z3875⟩,⟨Z443,Z1528,Z2794,(R Z3963 u91 91)⟩,⟨Z631,Z1737,Z3359,Z4052⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),Z3653,(R Z4125 u56 56)⟩⟩,⟨⟨Z159,Z1182,(R Z2485 u128 128),Z3902⟩,⟨Z469,Z1544,(R (R Z2911 u116 116) u128 128),Z3999⟩,⟨(R u7 Z713 7),(R Z1843 u44 44),Z3436,Z4069⟩,⟨(R u84 Z902 84),(R (R Z2195 u44 44) u59 59),Z3712,(R Z4145 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1227 84),Z2601,Z3926⟩,⟨Z492,Z1566,(R (R Z3179 u58 58) u64 64),Z4018⟩,⟨Z769,(R u37 Z1907 37),Z3505,Z4090⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2329,Z3763,(R Z4167 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1101 u30 30),Z2369,Z3830⟩,⟨(R u71 Z366 71),Z1355,Z2770,Z3949⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z3323,(R Z4039 u91 91)⟩,⟨Z801,Z2011,Z3591,(R Z4113 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1146 7),Z2435,Z3879⟩,⟨Z452,Z1532,Z2802,Z3967⟩,⟨Z656,Z1759,Z3385,Z4056⟩,⟨Z871,Z2122,Z3661,(R Z4131 u127 127)⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1209 84),(R u57 Z2499 57),(R Z3906 u91 91)⟩,⟨Z476,Z1551,(R u57 Z2926 57),Z4004⟩,⟨(R u7 Z723 7),(R u37 Z1873 37),Z3445,Z4073⟩,⟨(R u84 Z906 84),(R u124 (R u108 Z2266 108) 124),Z3718,(R Z4149 u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1244 57),(R Z2618 u59 59),(R Z3930 u115 115)⟩,⟨Z499,Z1581,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4022⟩,⟨Z773,(R u101 Z1932 101),Z3531,(R Z4094 u115 115)⟩,⟨Z1023,Z2335,Z3778,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1121,Z2375,Z3840⟩,⟨(R u71 Z370 71),(R (R Z1366 u28 28) u59 59),Z2780,Z3953⟩,⟨(R u108 Z590 108),(R u101 (R u65 Z1692 65) 101),Z3328,(R Z4043 u91 91)⟩,⟨(R u1 Z814 1),(R Z2034 u56 56),Z3614,(R Z4117 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1163 71),(R Z2457 u44 44),Z3883⟩,⟨Z456,Z1536,Z2824,Z3971⟩,⟨Z684,Z1773,Z3412,(R Z4060 u115 115)⟩,⟨Z883,(R (R Z2143 u44 44) u58 58),Z3668,(R Z4135 u115 115)⟩⟩,⟨⟨Z261,Z1217,(R Z2562 u58 58),Z3910⟩,⟨Z480,Z1556,(R u57 Z3106 57),(R Z4009 u107 107)⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),Z3454,(R Z4078 u127 127)⟩,⟨Z917,(R u37 Z2278 37),Z3724,(R Z4154 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1251 57),(R u37 Z2703 37),Z3936⟩,⟨Z512,Z1606,(R (R Z3209 u122 122) u125 125),(R Z4026 u107 107)⟩,⟨Z777,(R u101 Z1937 101),Z3564,Z4100⟩,⟨(R Z1046 u5 5),Z2343,Z3784,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1073 u69 69),Z2351,Z3792⟩,⟨(R u7 Z339 7),(R (R Z1313 u30 30) u58 58),(R u101 Z2729 101),Z3942⟩,⟨Z547,(R (R Z1630 u30 30) u64 64),(R (R Z3236 u59 59) u64 64),Z4032⟩,⟨Z787,(R u37 (R u7 Z1971 7) 37),Z3572,Z4105⟩⟩,⟨⟨(R u1 Z44 1),Z1129,Z2389,Z3868⟩,⟨(R u65 Z418 65),(R (R Z1498 u89 89) u125 125),Z2791,(R Z3959 u127 127)⟩,⟨Z609,Z1727,Z3341,(R (R Z4049 u91 91) u127 127)⟩,⟨Z833,Z2059,Z3620,(R Z4122 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1172 71),(R u108 Z2472 108),Z3896⟩,⟨Z461,Z1541,(R (R Z2906 u116 116) u128 128),(R Z3976 u56 56)⟩,⟨Z704,(R Z1839 u44 44),Z3432,Z4066⟩,⟨(R u84 Z894 84),(R (R Z2191 u44 44) u59 59),Z3707,(R Z4141 u107 107)⟩⟩,⟨⟨Z293,Z1223,(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z3923 u107 107)⟩,⟨Z487,Z1563,(R u57 Z3117 57),Z4015⟩,⟨Z764,(R u101 Z1901 101),Z3488,(R Z4087 u107 107)⟩,⟨(R Z940 u20 20),(R u37 Z2294 37),Z3759,(R (R Z4161 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1083,Z2361,Z3823⟩,⟨(R u7 Z343 7),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2758,Z3946⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1655 u92 92) u128 128),Z3319,(R Z4036 u91 91)⟩,⟨Z796,(R u101 (R u71 Z1997 71) 101),Z3578,(R Z4109 u115 115)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2401,Z3876⟩,⟨Z444,Z1529,Z2796,Z3964⟩,⟨Z635,Z1752,Z3372,Z4053⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 Z2076 57),Z3654,Z4128⟩⟩,⟨⟨(R Z164 u20 20),Z1184,(R u57 Z2490 57),Z3903⟩,⟨Z470,Z1545,(R u57 Z2923 57),(R Z4000 u91 91)⟩,⟨(R u7 Z714 7),(R u108 Z1855 108),Z3437,Z4070⟩,⟨(R u84 Z903 84),(R u124 (R u108 Z2261 108) 124),Z3713,(R (R Z4146 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z1228,Z2607,Z3927⟩,⟨Z493,Z1569,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4019⟩,⟨Z770,(R u37 Z1908 37),Z3506,Z4091⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2330,Z3764,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1102 u30 30),Z2371,Z3833⟩,⟨(R u71 Z367 71),(R (R Z1363 u28 28) u59 59),Z2771,Z3950⟩,⟨(R u108 Z579 108),(R u37 (R u1 Z1672 1) 37),Z3324,(R Z4040 u91 91)⟩,⟨Z804,Z2022,Z3593,Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),Z2437,Z3880⟩,⟨Z453,Z1533,Z2806,Z3968⟩,⟨Z667,Z1760,Z3386,(R Z4057 u107 107)⟩,⟨Z873,(R (R Z2138 u44 44) u58 58),Z3663,(R Z4132 u107 107)⟩⟩,⟨⟨(R u84 Z184 84),Z1210,(R u57 Z2503 57),Z3907⟩,⟨Z477,Z1552,(R u57 Z2927 57),Z4005⟩,⟨(R u7 Z725 7),(R u37 Z1879 37),Z3446,(R Z4074 u115 115)⟩,⟨Z909,(R u124 (R u108 Z2268 108) 124),Z3719,Z4151⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),(R Z2620 u59 59),(R Z3931 u56 56)⟩,⟨Z503,Z1582,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4023⟩,⟨Z774,(R u101 Z1933 101),Z3534,(R Z4095 u56 56)⟩,⟨Z1028,Z2340,Z3780,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1123,Z2377,Z3841⟩,⟨(R u1 Z389 1),(R Z1469 u30 30),Z2781,Z3954⟩,⟨(R Z593 u92 92),Z1712,Z3333,(R Z4044 u91 91)⟩,⟨(R u1 Z817 1),Z2051,Z3615,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1165 71),(R (R Z2458 u44 44) u64 64),Z3884⟩,⟨Z457,Z1537,(R Z2829 u56 56),(R Z3972 u107 107)⟩,⟨Z685,Z1818,Z3413,(R Z4061 u56 56)⟩,⟨Z884,(R u108 Z2154 108),Z3670,(R Z4136 u56 56)⟩⟩,⟨⟨Z264,(R u84 Z1219 84),(R Z2563 u58 58),Z3916⟩,⟨Z482,Z1557,(R u57 Z3110 57),Z4010⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z3456,Z4080⟩,⟨Z928,(R u37 Z2281 37),Z3746,Z4156⟩⟩,⟨⟨(R u71 Z331 71),Z1288,(R u37 Z2710 37),(R Z3937 u127 127)⟩,⟨Z515,Z1614,(R (R Z3210 u122 122) u128 128),Z4027⟩,⟨Z778,(R u101 Z1939 101),Z3566,(R Z4101 u127 127)⟩,⟨Z1051,Z2345,Z3786,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,Z2353,Z3801⟩,⟨(R u7 Z340 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2742 101),(R Z3943 u91 91)⟩,⟨Z548,(R (R Z1631 u28 28) u64 64),(R Z3237 u59 59),(R Z4033 u127 127)⟩,⟨Z790,(R u37 (R u7 Z1973 7) 37),Z3574,(R Z4106 u107 107)⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1132 7),Z2392,Z3873⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1499 u89 89) u125 125),Z2792,Z3961⟩,⟨(R Z621 u5 5),Z1728,Z3351,Z4050⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3635,(R Z4123 u115 115)⟩⟩,⟨⟨Z141,(R u71 Z1174 71),(R u108 Z2474 108),Z3897⟩,⟨Z462,Z1542,(R (R Z2907 u116 116) u128 128),Z3978⟩,⟨(R u7 Z707 7),(R Z1840 u44 44),Z3433,Z4067⟩,⟨Z899,(R (R Z2193 u44 44) u59 59),Z3708,(R (R Z4142 u107 107) u115 115)⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z1225 84),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z3924 u107 107)⟩,⟨Z488,Z1564,(R u57 Z3118 57),(R Z4016 u127 127)⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),Z3500,(R Z4088 u107 107)⟩,⟨(R (R Z969 u91 91) u115 115),(R u101 Z2311 101),Z3760,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1092,Z2365,Z3824⟩,⟨(R u7 Z344 7),(R (R Z1339 u89 89) u122 122),Z2760,Z3947⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1657 u92 92) u128 128),Z3321,(R Z4037 u91 91)⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),Z3579,(R Z4110 u56 56)⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1141 7),Z2404,Z3877⟩,⟨Z450,Z1530,Z2797,Z3965⟩,⟨(R Z647 u69 69),Z1755,Z3382,Z4054⟩,⟨Z864,(R u57 Z2080 57),Z3656,Z4129⟩⟩,⟨⟨(R u84 Z179 84),Z1196,(R u57 Z2493 57),Z3904⟩,⟨Z472,Z1546,(R u57 Z2924 57),Z4001⟩,⟨(R u7 Z716 7),(R u108 Z1862 108),Z3439,(R Z4071 u107 107)⟩,⟨(R u84 Z904 84),(R u124 (R u108 Z2263 108) 124),Z3715,Z4147⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1239 57),Z2613,Z3928⟩,⟨Z496,Z1571,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4020⟩,⟨Z771,(R u37 Z1910 37),Z3524,Z4092⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2332,Z3775,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1113,Z2372,Z3835⟩,⟨(R u71 Z368 71),(R (R Z1364 u28 28) u59 59),Z2772,Z3951⟩,⟨(R u108 Z581 108),(R u37 (R u1 Z1677 1) 37),Z3325,(R Z4041 u91 91)⟩,⟨Z806,Z2026,Z3596,Z4115⟩⟩,⟨⟨Z87,(R u7 Z1149 7),Z2439,Z3881⟩,⟨Z454,Z1534,Z2817,Z3969⟩,⟨(R Z675 u30 30),Z1762,Z3388,Z4058⟩,⟨Z881,(R (R Z2140 u44 44) u58 58),Z3665,Z4133⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1213 84),Z2541,Z3908⟩,⟨Z478,Z1553,(R u57 Z2928 57),Z4007⟩,⟨(R u71 Z733 71),(R u37 Z1880 37),Z3449,(R Z4075 u56 56)⟩,⟨Z910,(R u124 (R u108 Z2269 108) 124),Z3721,(R Z4152 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),Z2650,(R Z3932 u56 56)⟩,⟨Z506,(R (R Z1604 u91 91) u127 127),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4024⟩,⟨Z775,(R u101 Z1934 101),Z3545,(R Z4096 u56 56)⟩,⟨Z1030,Z2341,Z3782,Z1030⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1124,Z2383,Z3854⟩,⟨(R u1 Z392 1),(R Z1470 u30 30),Z2784,(R Z3955 u115 115)⟩,⟨Z599,Z1723,Z3337,(R (R Z4045 u91 91) u115 115)⟩,⟨(R u1 Z823 1),Z2054,Z3616,Z4119⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1167 71),(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨Z458,Z1538,(R Z2830 u56 56),Z3973⟩,⟨Z699,Z1819,Z3424,Z4063⟩,⟨(R Z887 u20 20),(R u108 Z2156 108),Z3689,Z4138⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1220 84),(R Z2565 u58 58),Z3917⟩,⟨Z483,Z1559,(R u57 Z3111 57),Z4011⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z3458,Z4081⟩,⟨Z932,(R u37 Z2285 37),Z3756,(R Z4157 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u37 Z2716 37),(R Z3938 u127 127)⟩,⟨Z519,(R (R Z1627 u28 28) u30 30),(R (R Z3232 u59 59) u64 64),Z4028⟩,⟨Z780,(R u101 Z1940 101),Z3568,(R Z4102 u127 127)⟩,⟨Z1054,Z2346,Z3787,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1077,Z2358,Z3816⟩,⟨(R u7 Z341 7),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨Z551,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3317,(R Z4034 u91 91)⟩,⟨Z794,(R u37 (R u7 Z1974 7) 37),Z3575,Z4107⟩⟩,⟨⟨Z61,(R u7 Z1135 7),Z2394,Z3874⟩,⟨Z440,Z1527,Z2793,Z3962⟩,⟨Z628,Z1732,Z3353,Z4051⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),Z3652,(R Z4124 u56 56)⟩⟩,⟨⟨Z156,(R u71 Z1175 71),(R u108 Z2479 108),Z3898⟩,⟨Z467,Z1543,(R (R Z2910 u116 116) u128 128),(R Z3979 u127 127)⟩,⟨(R u7 Z710 7),(R Z1842 u44 44),Z3434,Z4068⟩,⟨(R u84 Z901 84),(R (R Z2194 u44 44) u59 59),Z3710,(R (R Z4143 u56 56) u107 107)⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1226 84),(R (R Z2593 u116 116) u122 122),Z3925⟩,⟨Z489,Z1565,Z3158,(R Z4017 u91 91)⟩,⟨Z768,(R u37 Z1906 37),Z3501,Z4089⟩,⟨(R u84 Z1008 84),(R (R Z2325 u105 105) u125 125),Z3762,(R (R Z4164 u56 56) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1098 u30 30),Z2367,Z3825⟩,⟨(R u71 Z365 71),(R (R Z1340 u92 92) u122 122),Z2762,Z3948⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1658 u92 92) u128 128),Z3322,(R Z4038 u91 91)⟩,⟨Z800,(R u101 (R u71 Z2000 71) 101),Z3589,Z4112⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1143 7),(R (R Z2434 u107 107) u127 127),Z3878⟩,⟨Z451,Z1531,Z2799,Z3966⟩,⟨Z652,Z1758,Z3384,Z4055⟩,⟨Z869,Z2117,Z3658,(R Z4130 u127 127)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1205 u20 20) u56 56),(R u57 Z2497 57),(R Z3905 u91 91)⟩,⟨Z473,Z1547,(R u57 Z2925 57),Z4002⟩,⟨(R u7 Z722 7),(R Z1867 u116 116),Z3443,Z4072⟩,⟨(R u84 Z905 84),(R u124 (R u108 Z2265 108) 124),Z3716,(R Z4148 u115 115)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1242 57),(R Z2615 u59 59),(R Z3929 u115 115)⟩,⟨Z497,Z1572,(R (R Z3183 u30 30) u58 58),Z4021⟩,⟨Z772,(R u37 Z1913 37),Z3530,(R Z4093 u115 115)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2333,Z3776,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z1120,Z2374,Z3837⟩,⟨(R u71 Z369 71),(R (R Z1365 u28 28) u59 59),(R Z2776 u56 56),(R Z3952 u107 107)⟩,⟨(R u108 Z587 108),(R u37 (R u1 Z1678 1) 37),Z3327,(R (R Z4042 u91 91) u107 107)⟩,⟨Z811,Z2029,Z3613,(R Z4116 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1161 71),(R (R Z2456 u44 44) u64 64),Z3882⟩,⟨Z455,Z1535,Z2821,Z3970⟩,⟨(R Z678 u30 30),Z1763,Z3390,Z4059⟩,⟨Z882,(R (R Z2141 u44 44) u58 58),Z3666,Z4134⟩⟩,⟨⟨Z189,(R u84 Z1215 84),Z2548,Z3909⟩,⟨Z479,Z1554,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),Z3452,Z4077⟩,⟨Z915,(R u108 (R Z2271 u107 107) 108),Z3722,(R Z4153 u115 115)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1250 57),Z2700,Z3935⟩,⟨Z509,(R (R Z1605 u91 91) u127 127),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4025⟩,⟨Z776,(R u101 Z1936 101),Z3563,Z4099⟩,⟨Z1032,Z2342,Z3783,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1127,Z2385,Z3861⟩,⟨(R u1 Z398 1),(R (R Z1495 u89 89) u125 125),Z2788,(R Z3956 u56 56)⟩,⟨Z602,Z1724,Z3338,(R (R Z4046 u56 56) u91 91)⟩,⟨(R u1 Z825 1),Z2056,Z3618,Z4120⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1169 71),(R (R Z2461 u44 44) u64 64),Z3886⟩,⟨Z459,Z1539,(R (R Z2858 u115 115) u127 127),Z3974⟩,⟨Z700,Z1831,Z3425,(R Z4064 u127 127)⟩,⟨(R u84 Z891 84),(R u108 Z2158 108),Z3690,(R Z4139 u127 127)⟩⟩,⟨⟨Z287,(R u84 Z1221 84),(R Z2566 u58 58),Z3921⟩,⟨Z485,Z1560,(R u57 Z3112 57),(R Z4012 u115 115)⟩,⟨Z758,(R u101 Z1895 101),Z3469,Z4085⟩,⟨Z935,(R u37 Z2287 37),Z3757,(R (R Z4158 u56 56) u115 115)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2719 37),Z3939⟩,⟨(R (R Z544 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3233 u59 59) u64 64),(R Z4029 u115 115)⟩,⟨Z782,(R u101 Z1941 101),Z3569,Z4103⟩,⟨Z1058,Z2347,Z3789,Z1058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1795488 ok1795488)
