import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 14027432077) (lf 17114783975)) (node (lf 1433735) (lf 11745452199) (lf 119311441666201) (lf 3211535)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 9371954918370892693662) (lf 3219847)) (node (lf 35736342732825) (lf 55531042054213) (lf 7449976939) (lf 116559775957036))) (node (node (node (lf 872488965) (lf 123158724870216) (lf 872488965) (lf 872488965)) (lf 96768164659336) (lf 12396576851988690042896) (lf 17114816731)) (node (lf 11879456905) (lf 1450157) (lf 6376087579) (lf 3211559)) (node (lf 10268893321) (lf 35738356211743) (lf 15369789603) (lf 15301927012)) (node (lf 106113677893785) (lf 8412634141899923931268) (lf 15906726061) (lf 123157382692916))) (node (node (node (lf 1368199) (lf 2064591) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 14698586323) (lf 69826371108926)) (node (lf 14161240211) (lf 3959840787) (lf 53332555767837) (lf 3227975)) (node (lf 981871590655615122) (lf 140200686117047) (lf 1062977070777794724) (lf 117657945423896)) (node (lf 12013838499) (lf 468418346611163204) (lf 61030076833839) (lf 139650191573046))) (node (node (node (lf 42334217805837) (lf 16913268832) (lf 42334217805837) (lf 42334217805837)) (lf 130303739076749) (lf 1761367) (lf 3187075)) (node (lf 14295670917) (lf 1499191) (lf 53332690034775) (lf 3244381)) (node (lf 6375596055) (lf 35738289045536) (lf 1908841) (lf 116558702215196)) (node (lf 11611185315) (lf 1679555) (lf 1007667) (lf 109964048269376)))) (node (node (node (node (lf 1161964990027153412) (lf 15301640259) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12282290339) (lf 663631) (lf 16577781943)) (node (lf 1187857) (lf 16040452263) (lf 123709622395033) (lf 3326223)) (node (lf 118209782161559) (lf 549473243359494186) (lf 53332622934096) (lf 12080701492)) (node (lf 53330676293661) (lf 46734412128261) (lf 7449960491) (lf 16912842796))) (node (node (node (lf 4630618117) (lf 139651399532616) (lf 4630618117) (lf 4630618117)) (lf 127555161342088) (lf 14027399313) (lf 9372081034554964132026)) (node (lf 14027202705) (lf 1581233) (lf 16846135515) (lf 3326247)) (node (lf 119307280507017) (lf 69823216705591) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 123705863905425) (lf 56630687899719) (lf 16980484325) (lf 139650057355316))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 26941055131685) (lf 14698569875) (lf 9408965512754617893054)) (node (lf 12147990675) (lf 12148170899) (lf 12839352759550854397980) (lf 3244363)) (node (lf 50579682598938) (lf 140200551866543) (lf 61029808136231) (lf 16912678936)) (node (lf 15235113123) (lf 119311039013061) (lf 16040943847) (lf 109963645616186))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 47834259308566) (lf 3260675)) (node (lf 954862087519223940) (lf 34088551858214) (lf 53332690001951) (lf 3318163)) (node (lf 10671579287) (lf 1597507) (lf 7047258185) (lf 126454307012636)) (node (lf 125906229436579) (lf 1794243) (lf 67076786634802) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 2064451) (lf 1597573) (lf 1597573)) (lf 15503646887) (lf 1712335) (lf 8523833451)) (node (lf 2214731785) (lf 35737416605713) (lf 1008925627771322520) (lf 3326231)) (node (lf 7895918115861830975622) (lf 1126004372998078618) (lf 1859683) (lf 1105987)) (node (lf 53330676293649) (lf 125907840344261) (lf 15772442795) (lf 105565196386356))) (node (node (node (lf 13221568645) (lf 14362992726) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 5839167571) (lf 2089087)) (node (lf 3422740499) (lf 3691421747) (lf 14967070875) (lf 3309873)) (node (lf 1269787) (lf 69823216672799) (lf 468429893160960036) (lf 102264782405656)) (node (lf 1335331) (lf 7896134315035445444742) (lf 16980484269) (lf 13087719478))) (node (node (node (lf 10268778629) (lf 139652204838996) (lf 10268778629) (lf 10268778629)) (lf 59926403915789) (lf 6174711890) (lf 2089185)) (node (lf 12147990681) (lf 12550824099) (lf 123709890928845) (lf 3178833)) (node (lf 14832378013) (lf 9371810785588751483038) (lf 495453140528185382) (lf 100066027552796)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 1958097) (lf 117660227125306))) (node (node (lf 253969) (lf 7449485359) (lf 9076798002144061571222) (lf 3350935)) (node (lf 30238650343447) (lf 105015642841255) (lf 69825364418591) (lf 3162479)) (node (lf 14966579351) (lf 811075) (lf 15638257865) (lf 100067101294636)) (node (lf 12148056197) (lf 5436448837) (lf 2023603) (lf 16913006656)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 11208532105) (lf 1712209) (lf 16980599019)) (node (lf 5436088337) (lf 1450159) (lf 8255152219) (lf 3244321)) (node (lf 2147688470) (lf 35738356244527) (lf 7181492323) (lf 1695879)) (node (lf 106113677910169) (lf 125907571875973) (lf 59930162339885) (lf 12080242740))) (node (node (node (lf 1613957) (lf 15302516836) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 5839151123) (lf 69826438225983)) (node (lf 1269907) (lf 3959873587) (lf 53332555817045) (lf 3178821)) (node (lf 102815008792731) (lf 106115691405487) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 3422871587) (lf 44535120453701) (lf 130307497500845) (lf 116560447045686))) (node (node (node (lf 110511187435657) (lf 16913186902) (lf 110511187435657) (lf 110511187435657)) (lf 486413501586505740) (lf 14832836821) (lf 16980385985)) (node (lf 14295670937) (lf 434226) (lf 139103053717709) (lf 3277139)) (node (lf 6375612447) (lf 35738289045536) (lf 8781695141208057757862) (lf 13087506460)) (node (lf 55528357404677) (lf 745539) (lf 1908913) (lf 16912957498))) (node (node (lf 1302673) (lf 7449600047) (lf 123709622509781) (lf 3326217)) (node (lf 47832447049751) (lf 135801968320663) (lf 140202833862871) (lf 3309935)) (node (lf 35736342749213) (lf 1859779) (lf 1908965) (lf 13087637548)) (node (lf 125906229502117) (lf 7315497029) (lf 1859795) (lf 1597519))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 15906480325) (lf 17114783959)) (node (lf 1695903) (lf 12819226795) (lf 123709622493385) (lf 3244303)) (node (lf 118207768879251) (lf 1107989974220062870) (lf 1843297) (lf 10201653272)) (node (lf 53328528777241) (lf 46734143692805) (lf 7315742763) (lf 117659287601196))) (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (lf 127555161342116) (lf 12396644407632502292496) (lf 17114816699)) (node (lf 14026940553) (lf 12953460909) (lf 6107586587) (lf 3227943)) (node (lf 14563877015) (lf 69823350956087) (lf 15772475619) (lf 15436144742)) (node (lf 123705863938201) (lf 8412670170696942895236) (lf 139104127639781) (lf 125356405981236))) (node (node (node (lf 1630343) (lf 17046683727) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 14295916691) (lf 17114718399)) (node (lf 10537345171) (lf 12282405043) (lf 53332555702301) (lf 3342663)) (node (lf 1286173) (lf 105015911309487) (lf 1892455) (lf 123155503644696)) (node (lf 11476983971) (lf 468414498119122952) (lf 69826438291503) (lf 105565599039546))) (node (node (node (lf 9887797112474236461060) (lf 139653010145376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1062946280693907620) (lf 52232641470487) (lf 3195139)) (node (lf 810733705035399300) (lf 34638307680279) (lf 69825498701915) (lf 3277149)) (node (lf 6375858207) (lf 4362469408) (lf 7047274597) (lf 117658213859356)) (node (lf 12148056227) (lf 1794253) (lf 811091) (lf 12885549120)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 15503515811) (lf 647239) (lf 16577650871)) (node (lf 2214731789) (lf 16040583343) (lf 1008925627905638600) (lf 3211543)) (node (lf 118209782145171) (lf 549473243359494170) (lf 53332622934048) (lf 12214919222)) (node (lf 35736342700049) (lf 55531042021381) (lf 4501501009324950700074) (lf 139649520484396))) (node (node (node (lf 4630814725) (lf 14227767375) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 15101206673) (lf 16980599021)) (node (lf 7674638256168252833928) (lf 1450129) (lf 14832853147) (lf 3195179)) (node (lf 14563942553) (lf 69823216705583) (lf 1876069) (lf 94568200896536)) (node (lf 123708011454609) (lf 12027664488512367419458) (lf 15906676941) (lf 102266795671606))) (node (node (node (lf 1188963496839159812) (lf 125358553464916) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 26941055082509) (lf 8043744303020015894674) (lf 2089213)) (node (lf 14295474323) (lf 12550856883) (lf 123709890978005) (lf 3260747)) (node (lf 50579682598924) (lf 140200551866527) (lf 495453140528414790) (lf 139648178307096)) (node (lf 8338730055520019054755) (lf 8560262142083443769540) (lf 17114718439) (lf 12482895930))) (node (node (node (lf 95118293049477) (lf 16913317990) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 51682885550102) (lf 3285391)) (node (lf 1237015) (lf 34088551858198) (lf 69825498701855) (lf 3342687)) (node (lf 12819095707) (lf 565315) (lf 15638257893) (lf 16912711708)) (node (lf 12148121765) (lf 1925315) (lf 2056439) (lf 123158187999296)))) (node (node (node (node (lf 1204359) (lf 2064579) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1695943) (lf 8523833435)) (node (lf 3288473609) (lf 1369121227842879504) (lf 1794139) (lf 3244315)) (node (lf 1253401) (lf 1126002723126591642) (lf 6913040483) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 112713432342661) (lf 9224444023324234498218) (lf 12080144436))) (node (node (node (lf 1155205) (lf 15033172047) (lf 1155205) (lf 1155205)) (lf 58827831877675) (lf 6107603027) (lf 69827243663455)) (node (lf 5570224147) (lf 3959857203) (lf 14698569883) (lf 3326257)) (node (lf 32437539397651) (lf 96111964126363120197550110) (lf 486445941139210276) (lf 105563317338136)) (node (lf 2617548835) (lf 8486430125394151096454) (lf 15906480301) (lf 109963377180726))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 216197523944275980) (lf 5704925252) (lf 2089153)) (node (lf 14295474329) (lf 12550824083) (lf 139103322218709) (lf 3211601)) (node (lf 14832345229) (lf 9371810785588483047582) (lf 495452590436827174) (lf 102265050841116)) (node (lf 55528894275619) (lf 8560262142083443769480) (lf 1958065) (lf 123157785346106))) (node (node (lf 385055) (lf 7449468971) (lf 9076770979996205891734) (lf 3178761)) (node (lf 47830836387863) (lf 100617327796375) (lf 105784551419033653416149022) (lf 3211631)) (node (lf 14966841503) (lf 1614019) (lf 1908967) (lf 102266124582956)) (node (lf 15369412773) (lf 6241787981) (lf 2056419) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 53331750395977) (lf 16980599003)) (node (lf 5436219409) (lf 12953460911) (lf 6241869851) (lf 3178789)) (node (lf 1677901832) (lf 35738356244511) (lf 6913024035) (lf 14228185172)) (node (lf 123705863954585) (lf 125908377247941) (lf 1639370194860736556) (lf 13893009460))) (node (node (node (lf 13221798021) (lf 15435874383) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 6107586579) (lf 69827176546398)) (node (lf 1728659) (lf 3691405347) (lf 53332555816989) (lf 3227973)) (node (lf 102814874558611) (lf 106115691405471) (lf 1062977070778040484) (lf 10201194520)) (node (lf 3422904355) (lf 40136939708425) (lf 139104127393965) (lf 123157516910646))) (node (node (node (lf 13490069641) (lf 139652339056726) (lf 13490069641) (lf 13490069641)) (lf 486415151055273996) (lf 14564368581) (lf 1843393)) (node (lf 12147990661) (lf 3557179428) (lf 139103053717661) (lf 3293523)) (node (lf 4228112411) (lf 4362584112) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 55528894275589) (lf 876635) (lf 1071986469257216176) (lf 139650460008506))) (node (node (lf 1433745) (lf 11879702699) (lf 119311441764553) (lf 3178765)) (node (lf 10256632915856673923090) (lf 855784546461073558) (lf 123710025162911) (lf 3342703)) (node (lf 35736342749209) (lf 1613893) (lf 15638241481) (lf 109962706092076)) (node (lf 125906229436549) (lf 7315628109) (lf 1859763) (lf 1695939))))) (node (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 1324087980348203042) (lf 8707854109071898083468) (lf 17114783927)) (node (lf 1695919) (lf 16040452267) (lf 123709622493337) (lf 3260687)) (node (lf 100615985504407) (lf 9076653868811560468630) (lf 53332690051105) (lf 10470088732)) (node (lf 35736342732817) (lf 55530236715013) (lf 7449960547) (lf 123156845821996))) (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (lf 1044931881714614408) (lf 14027432137) (lf 16846250171)) (node (lf 11879587985) (lf 11879686289) (lf 14967087323) (lf 3260711)) (node (lf 88520954929289) (lf 69823350956079) (lf 15504007331) (lf 2064519)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 130307900350637) (lf 126455917625396))) (node (node (node (lf 1122313) (lf 17047347326) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 14698602707) (lf 17114587327)) (node (lf 12147957907) (lf 12550840499) (lf 51132995575837) (lf 3162443)) (node (lf 17594132414476) (lf 105015911309471) (lf 61029942616103) (lf 125354526933016)) (node (lf 15235080355) (lf 468418346611163144) (lf 13503516619794991923246) (lf 12482797626))) (node (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (lf 1062946280693907596) (lf 51682885648454) (lf 3227907)) (node (lf 954848893111255172) (lf 30239992635415) (lf 53332690034719) (lf 3211615)) (node (lf 12819112095) (lf 12953575601) (lf 57731273498697) (lf 123155772080156)) (node (lf 15369281699) (lf 1794255) (lf 811059) (lf 13893107776)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 12282355879) (lf 778319) (lf 1144050110474928310)) (node (lf 3288473613) (lf 1450033) (lf 1008925627905638552) (lf 3227927)) (node (lf 118209782210711) (lf 549473243359428634) (lf 53332622835744) (lf 12483354682)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 15906726059) (lf 100067638165556))) (node (node (node (lf 1122437) (lf 14228774996) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 8265082710607389065360) (lf 16980599005)) (node (lf 1204243) (lf 12953460881) (lf 14967070931) (lf 3178801)) (node (lf 14563877001) (lf 69823216705567) (lf 486445941139456068) (lf 98966247473176)) (node (lf 8264866511433774596240) (lf 12027736546106405347394) (lf 15906676909) (lf 105565330604086))) (node (node (node (lf 1188989885118226436) (lf 126458065109076) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 59926672416805) (lf 1744981) (lf 17114833121)) (node (lf 14295670931) (lf 12282388643) (lf 139103053766869) (lf 3293515)) (node (lf 121506840682651) (lf 140200551833775) (lf 495453140528414758) (lf 94568469331996)) (node (lf 1351717) (lf 7969930299079227113608) (lf 17114718383) (lf 13893058618))) (node (node (node (lf 112711552966797) (lf 139653412798566) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 9076798002144061571270) (lf 3293443)) (node (lf 30238247673875) (lf 30239925518358) (lf 69825364451415) (lf 3178861)) (node (lf 14966579355) (lf 581699) (lf 128108608659657) (lf 139648446742556)) (node (lf 11611185285) (lf 1925339) (lf 2023651) (lf 125357211287616)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 1827023) (lf 8523833403)) (node (lf 5435957257) (lf 11879702701) (lf 6376104027) (lf 3277083)) (node (lf 18143619768329) (lf 1564735) (lf 7181475939) (lf 13422878792)) (node (lf 88521357631641) (lf 125908377215173) (lf 1941613) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 15034081376) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318601250) (lf 5704933395) (lf 69827243663423)) (node (lf 5570256915) (lf 3557187619) (lf 9224371956933029675162) (lf 3277119)) (node (lf 10404368998033204142098) (lf 96114251522628260181950494) (lf 125909316706469) (lf 10201096216)) (node (lf 3422855203) (lf 8486466157489704943750) (lf 139104127590605) (lf 12214460470))) (node (node (node (lf 13490004101) (lf 125358687682646) (lf 13490004101) (lf 13490004101)) (lf 486415151055323172) (lf 6174711876) (lf 2072801)) (node (lf 12147957893) (lf 1482805) (lf 123709890928797) (lf 3342673)) (node (lf 2214846487) (lf 1581121) (lf 9076870068535266394310) (lf 105563585773596)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 1941681) (lf 125356808634426))) (node (node (lf 1216014783430770704) (lf 4228243495) (lf 9076798002144061472918) (lf 3211529)) (node (lf 47832447000599) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3244399)) (node (lf 8191210140627843104918) (lf 1630403) (lf 15638257865) (lf 105564659515436)) (node (lf 15369281669) (lf 7315529805) (lf 2056403) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637129) (lf 53331750395921) (lf 16980598971)) (node (lf 2951695242168969035784) (lf 12953460909) (lf 6376087635) (lf 3227941)) (node (lf 17593863946248) (lf 69823350956091) (lf 15504023779) (lf 14362402902)) (node (lf 123708011454623) (lf 125908377182341) (lf 15906726117) (lf 116560312827956))) (node (node (node (lf 1122439) (lf 15436734566) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 102157552558725185994768402) (lf 69827176546366)) (node (lf 10403111059) (lf 3691405331) (lf 51133398294557) (lf 3342661)) (node (lf 120409073885339) (lf 106115691372719) (lf 1044961022799544484) (lf 13892780056)) (node (lf 11208532131) (lf 44535120437257) (lf 1957999) (lf 125356540198966))) (node (node (node (lf 13490135177) (lf 125359358771296) (lf 13490135177) (lf 13490135177)) (lf 97318390292645) (lf 14832804037) (lf 139654889996480)) (node (lf 14295474309) (lf 434212) (lf 139103053652125) (lf 3178845)) (node (lf 6375596059) (lf 4362584096) (lf 9076870068535266164902) (lf 10469629980)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 1007715) (lf 12885450816))) (node (node (lf 1695889) (lf 11879702695) (lf 119311441764505) (lf 3195149)) (node (lf 10256777031044749778962) (lf 1107989974220161190) (lf 140202699612375) (lf 3252619)) (node (lf 53328528793625) (lf 46734412161093) (lf 1908937) (lf 11543371820)) (node (lf 8412526040113556504708) (lf 3984911095072614285324) (lf 1728691) (lf 14227767363))))) (node (node (node (node (node (lf 548899) (lf 15033983072) (lf 548899) (lf 548899)) (lf 1324114368627269666) (lf 1695823) (lf 16577781975)) (node (lf 927837191354318982) (lf 12819226791) (lf 119311307448473) (lf 3293455)) (node (lf 118208171548823) (lf 1531963) (lf 53332555735073) (lf 11543830572)) (node (lf 53328528777233) (lf 55531042086981) (lf 8255299691) (lf 125355869110316))) (node (node (node (lf 2483134469) (lf 16913072200) (lf 2483134469) (lf 2483134469)) (lf 127554490237064) (lf 15101206729) (lf 16846119099)) (node (lf 14027071633) (lf 12953460881) (lf 14832853203) (lf 3309863)) (node (lf 119307817394327) (lf 69823350956063) (lf 15772442787) (lf 17046757502)) (node (lf 106113677861009) (lf 1630279) (lf 139104127639725) (lf 16912908340))) (node (node (node (lf 40133852209157) (lf 117661971955796) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 14430134419) (lf 140204578693311)) (node (lf 14295441555) (lf 12148170915) (lf 12839366271999406604316) (lf 3195211)) (node (lf 414348759850500108) (lf 140200551866551) (lf 61029808365639) (lf 126454038577176)) (node (lf 12013887651) (lf 468418346611146760) (lf 13503584176538449985582) (lf 13087752250))) (node (node (node (lf 95117487743109) (lf 16913301604) (lf 95117487743109) (lf 95117487743109)) (lf 1062944631225090188) (lf 51682885648406) (lf 3252619)) (node (lf 954862087250788484) (lf 34638307581975) (lf 69825498701911) (lf 3277151)) (node (lf 14966595743) (lf 106115624206496) (lf 7047274569) (lf 125354795368476)) (node (lf 99517413499043) (lf 1925327) (lf 679987) (lf 116561118134336)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 909391) (lf 2056315)) (node (lf 5435957261) (lf 35737416622125) (lf 1008925627905540248) (lf 3277079)) (node (lf 6715326495144419672198) (lf 1126004372998078634) (lf 53332488618016) (lf 12886007872)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 16040943787) (lf 102266661453876))) (node (node (node (lf 11074084997) (lf 14362001487) (lf 11074084997) (lf 11074084997)) (lf 58827026571307) (lf 1728595) (lf 139105000063196)) (node (lf 1812127763) (lf 1466419) (lf 16846151899) (lf 3244337)) (node (lf 972865490711134344) (lf 69823216672815) (lf 486445941139456036) (lf 100065759117336)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 16980484301) (lf 12214362166))) (node (node (node (lf 9731907717) (lf 16913170516) (lf 9731907717) (lf 9731907717)) (lf 59926672416781) (lf 50583239802948) (lf 17114833089)) (node (lf 10537345157) (lf 12282388627) (lf 139103053766813) (lf 3342667)) (node (lf 14832345243) (lf 140200551833759) (lf 468430992672604198) (lf 98966515908636)) (node (lf 29140078338083) (lf 8560226109437932765320) (lf 1958121) (lf 116560715481146))) (node (node (node (lf 918820095555379332) (lf 17047715966) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 8191327264458147414166) (lf 3326211)) (node (lf 47830433718291) (lf 34088551759894) (lf 52232909938719) (lf 3309933)) (node (lf 12819095703) (lf 680003) (lf 15638257893) (lf 98967589650476)) (node (lf 15369347237) (lf 1053962173398220994) (lf 2023635) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 11879637157) (lf 1958095) (lf 17114833147)) (node (lf 3288604689) (lf 12953460911) (lf 6241869907) (lf 3178785)) (node (lf 17593863946248) (lf 35738356244535) (lf 6778806307) (lf 1105999)) (node (lf 106113677910173) (lf 117111478853765) (lf 59930565189677) (lf 109963242962996))) (node (node (node (lf 1351813) (lf 15301640271) (lf 1351813) (lf 1351813)) (lf 102816082665643) (lf 6107619411) (lf 69827243532351)) (node (lf 1237139) (lf 3557187603) (lf 1810525) (lf 3350935)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 130307497435301) (lf 13087473688)) (node (lf 2886000675) (lf 1646665) (lf 139104127590573) (lf 13893025846))) (node (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 486415151055323148) (lf 14295916741) (lf 2072769)) (node (lf 14295441541) (lf 3557179428) (lf 139103322218653) (lf 3227987)) (node (lf 4228128799) (lf 35738356162593) (lf 9076870068535266394278) (lf 10469531676)) (node (lf 55528894341157) (lf 630851) (lf 1908945) (lf 126456320278586))) (node (node (lf 1187975) (lf 7449468967) (lf 9076798001593970114710) (lf 3227913)) (node (lf 30238650327059) (lf 135802505322663) (lf 123710025195735) (lf 3285391)) (node (lf 1318945) (lf 1728707) (lf 15638241481) (lf 11543273516)) (node (lf 99517413499013) (lf 6241755205) (lf 2056371) (lf 1695811)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 11879620745) (lf 53331750363153) (lf 17114816747)) (node (lf 14026940557) (lf 11879686289) (lf 8255168603) (lf 3326245)) (node (lf 2147688456) (lf 35738356211759) (lf 15772459235) (lf 15033491552)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 16980484331) (lf 117659824472116))) (node (node (node (lf 1237127) (lf 2064463) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 14430150867) (lf 69827176415294)) (node (lf 12013756563) (lf 3959840803) (lf 53332555767885) (lf 3211591)) (node (lf 120409073868947) (lf 106115691372703) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 11476967587) (lf 57729796874249) (lf 69826438324327) (lf 16912924726))) (node (node (node (lf 7379382255801213173892) (lf 126458870415456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739125925) (lf 990910679573217476) (lf 3162371)) (node (lf 14295670941) (lf 12148162724) (lf 1826911) (lf 3195229)) (node (lf 4228112407) (lf 35738289045536) (lf 9076870067985174806694) (lf 13892812828)) (node (lf 10773348923200854310916) (lf 1695949) (lf 1007699) (lf 13087801408))) (node (node (lf 1302663) (lf 12819243183) (lf 123709622509721) (lf 3162383)) (node (lf 10256777044239291965458) (lf 1107989974220161174) (lf 9371954918371161129118) (lf 3187075)) (node (lf 53330676293663) (lf 55530505183301) (lf 1925227) (lf 13892943916)) (node (lf 1368103) (lf 14027432133) (lf 1126035161941164210) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31406a81e30039 0xe5422f487185be 0x12ec270850a90e7 0x21de261850e90eb) (w 0x21e623385e705d5 0x21ee07c84e90642 0x9041f5c3eb0039 0x844114487d837e)) (q (w 0x7c400e487f8ae6 0x7ac16f488183c6 0x19fc37f86ac9107 0x19ba442c0750526) (w 0xd6a337c0090ce2 0x1bf43644887851a 0x222600483dd0cca 0xb62445c2b105b5))) (q (q (w 0xacc16b488d8562 0x19963338664911f 0xd1c3d946678012 0x1ece15982b10f92) (w 0x1d433187010d01 0x6241ae48918012 0x17fa44ac3151127 0x1a413444498892)) (q (w 0x22660c7835c912f 0x88a44dc2b305b1 0x70c10a489d8552 0x22860eb82d6913f) (w 0xb5a451c0690155 0x19c434448a5839a 0x1bfc339467180ea 0x1a2603a804d0cfe)))) (q (q (q (w 0xb7a453c1a9010d 0x10fc23648a9858a 0x22b626d862e9157 0xd8a457c43f08e1) (w 0x139c28548b18302 0x5a405e810e9167 0x14742b78556916b 0x22e62bc853a916f)) (q (w 0x142a45dc61d0bfd 0x22fe26088bd8312 0xd6a460c43f08e5 0x5bc08848c38646) (w 0x1b1a462c2fd0602 0x1d41ee86810e02 0x2326194863e918f 0x1a92465c16d0281))) (q (q (w 0x7cc11346a58dee 0x1c3400e48cd8af6 0x1c5444047c78f8e 0x31c00e48cf8fea) (w 0x1c6c416808691a3 0x144c2b1853091a7 0x235e21383d291ab 0x1aaa3ffc7ff0039)) (q (w 0x130422a46ab8e02 0xa84154877491b3 0xa740f5822091b7 0x237e1d7855a91bb) (w 0x2342470c43108a5 0xffc1d248d18a42 0xb7a471c3d307a2 0x6f40fe48e583c6))))) (q (q (q (q (w 0x21a0fec22b0452 0x83411448e7852e 0xcf417d48e9852e 0x23b60b2808691d7) (w 0xb3417d427f84fe 0x17c418148ef8412 0x834475833d11e3 0xcee19d808691d7)) (q (w 0xba2479c2c305bd 0x238442948f58562 0xdcc1ba83d091ef 0x88247dc01d11f3) (w 0xb3418048fd8412 0xe5429e48ff8412 0x240e46a87ec9203 0x241614e81eb0455))) (q (q (w 0xbfc483c5eb0621 0xebc30384729213 0x24362be87969217 0x122424088f71091) (w 0x243e108822691ef 0x2446302834f05fd 0x244e0f582a10455 0xb7a48ac5a90a75)) (q (w 0x16dc29d491783ce 0x246e28e85389233 0xc4248ec1e5044d 0x7bc115491f862a) (w 0x83404349218542 0x249619b82fe9247 0x249e11481bd0455 0x24a630c861b07dd)))) (q (q (q (w 0x94c12d85830469 0x8341a182fa846b 0x160e1a382fe84b7 0x18fa495c295010d) (w 0xce419d492d89ce 0x23de24388f68677 0xb2c09c83451211 0x1874311886e9213)) (q (w 0x24c611c8312925f 0xd261a4834b010d 0x22a20bac13902e9 0x181417f434b83d6) (w 0x24d61a1830e9267 0x11da49bc6c707b9 0x182c17f4939875e 0x24d611b89349277))) (q (q (w 0x4e609c83450621 0x11c249ec935010e 0x16fc31d493f885e 0x250e19482ea9283) (w 0xc224a2c5e10c7d 0x179c22949478c2a 0x10c4233494985b2 0x5b425884fe9297)) (q (w 0x16042c2852c82db 0x24c0488360929b 0xed42ba83b0929f 0x254e380866292a3) (w 0xf724aac5130a5d 0x239a330c6610d8a 0x8442ab42ad855a 0xe5c1e846c58b96)))))) (q (q (q (q (q (w 0x147c29c405380a6 0xa6404348e78b3a 0x25660f2853a92af 0xd724adc44108bd) (w 0x1114236495d82ee 0xe7429e44f789ee 0x15b429e495f83ea 0x117a4b0c51d072a)) (q (w 0x29404349638736 0x7d4113496582ce 0x1a1437b86b492cf 0xcd603a83350d6b) (w 0x156a4b4c56f0445 0x147430383af0ada 0x25b6084830092d7 0xe7a0cdc19b114d))) (q (q (w 0x14ec29e84030062 0xc64af81f5044e 0x229e28e856f12b1 0x14f24acc0eb0231) (w 0x1b4134496f8732 0xf7433586ca92e3 0x1b2e32a88628cd7 0x10124b9c20905f9)) (q (w 0x8821c9c3930066 0x42417f4975824a 0x185c44d87da92ef 0x25e630b87a90c3a) (w 0x14ea4bdc56f0a75 0xbf24bec5f30af6 0xe0422a497f862a 0x260e1c088e09303)))) (q (q (q (w 0x261629885e308a5 0x4624c3c4c11301 0x141408c4989831e 0x263608484729317) (w 0x113a4c7c5130a59 0x6041ae49918862 0x1b2636483dc9327 0x26564bc85f705bd)) (q (w 0x26124cbc10b0601 0x15a41c08995039a 0x17cc0f988b89333 0x21a42da88b992f2) (w 0x205c42289291332 0x7cc16f49998c2e 0x267621884509337 0xa1407280170489))) (q (q (w 0x25c413185db0726 0x7ac15088710c5a 0x1c9c30e86190bee 0x10942d78979089a) (w 0x15f440b88451252 0x39630b89991052 0x13041b1824f0295 0x218c064876d0302)) (q (w 0x1d2c4ca88810caa 0x25e439385f710e2 0x1fcc072878b102e 0xd8a072c6170cae) (w 0x84417e42458312 0x93e18a83170f82 0x25540c7835d10da 0x1954072874b10c6))))) (q (q (q (q (w 0x1c9c2fb85eb10e2 0x25e440b861d0fb6 0x39630b86570fe6 0x93e2fb85eb049d) (w 0xd740c788710e95 0x205c4bc87270bee 0x1b2c30b86570fe6 0x3942b1886d049e)) (q (w 0x195c3f9861d0fb6 0x16ec4b840e58c2e 0x3940e682de849f 0x25f2072c9790bee) (w 0x21a2142c5b503e6 0x2664414828501ca 0x205c422892912f2 0x75c46a40e58c2e))) (q (q (w 0xe4e289854a850b 0x22e2212c68100e9 0x3d408c462d8c56 0x21c618b89928d03) (w 0xbaa440c3a90a9d 0x82446248b981ea 0x24a62f38450918b 0xe044c7497985b6)) (q (w 0x3c4076889092fb 0x26562ef8450931f 0x266628c851b1111 0xb7a4cfc05d07a1) (w 0x17ac17e49a18be2 0x269618a83049347 0x176a4d3c31706b9 0xa1c476458f8b1e)))) (q (q (q (w 0x12d2476c30105fe 0xac417649a9899a 0x26b62ca862e9357 0xf724d7c045023d) (w 0x24a416c46cf8d9e 0x11d422284fe9363 0x1bf433b49b388e6 0x26d607584688cef)) (q (w 0x1aea4dbc05d0451 0x197c00446bb8dfa 0x138423249b98dfe 0xbd411449bb886e) (w 0x26fe02d8228937b 0x8e40e549c18556 0x27160fa853a9387 0x11c24e3c70d010d))) (q (q (w 0x1544b349c981d6 0x272e218846892cf 0x14ea4e6c2cb0621 0x27462ce89cf8a3e) (w 0x11a24e9c0570155 0x4ba4eac4310752 0xd3c04349d78212 0xcf404349d9869a)) (q (w 0x1294236433d867e 0x83417e44a7894e 0xbf4082892293b7 0x1141e9492385fe) (w 0xe961b983a493bb 0x228a4efc1ed0455 0x139c3e848a38852 0xc424f0c7d30fb6))))))) (q (q (q (q (q (q (w 0x1a12254c4a90956 0x1ad403a44ab8dee 0x181c1d784748d0b 0x11bc2f784748d6b) (w 0x16b40f7854088df 0x19fc37f869688eb 0x1c7426f846e8d2f 0x14241dc846493c7)) (q (w 0x1a5e34b807493cb 0x279e27884ed118d 0xbea4f4c5ad0a81 0xc3a4f5c03f0082) (w 0xb2c4f6c6250476 0x271e3e689c693df 0x271c04382cb13d5 0x27c6084846e93d7))) (q (q (w 0x3a24f9c01f0ccd 0x43417f49f58202 0x1c0437949f78c16 0x1b1e1ee85c50d8e) (w 0x4d400486650d25 0x199602c88a2826b 0xc3a451c625061d 0xa9449549f98472)) (q (w 0x197c37f869a9257 0x1f0a32fc00903be 0x42c17f49fb9136 0x27fe2f2852e93fb) (w 0x9fa500c5210395 0x137c32440a5814a 0x198e331800884ff 0x1922199c6850665)))) (q (q (q (w 0x1a2a342c6050c46 0x1d24a9c00912a6 0x280e34784ab8956 0x119a4cfc3af133d) (w 0x1552502c43101ea 0x1f222aac607075e 0x22d2503c7d70ace 0x10540b648b5807e)) (q (w 0xece1ba83b282db 0xed21d8c3750761 0x105428043b586ea 0x14a61bc85288a03) (w 0xe821d1c3730745 0xddc22543a186e6 0x13fe20a84fe8897 0x227a10ac0410429))) (q (q (w 0xfc087489f8502 0x44601f8110821f 0x17a216c4110859 0xdcc1cf405f807a) (w 0x245e1638916873f 0x1a124b2c41512c9 0x10242114685868e 0xe361b5838c8847)) (q (w 0x13d2279c40d09e5 0x103c2e244f5881a 0xe3e1b5838e8b8b 0x171a210c4090841) (w 0xdbc21e45c7881e 0x233602e88cc887b 0x250a490c5791241 0xb2c12d49438572))))) (q (q (q (q (w 0x24d6165893484b7 0x25524a8c37512a1 0x121c02949558ac6 0x26a622089a880a7) (w 0x238a4e0c57d1381 0xde446848e391f2 0x23e61b8899891a3 0x24f2363c40f0d8d)) (q (w 0x44018493d8596 0x19a633480088063 0x1d2004c66d0011 0x19fc03a466d8d06) (w 0x1d634380748cff 0x10f21eec6cd07b9 0x1b5c21e46838db2 0x10f636d843c8d0f))) (q (q (w 0x19fa366c6ff0de1 0x1c0433e467f8dfe 0x1b5e38086de8cfb 0x24da331c7010cc5) (w 0x1bf436046d98e02 0x1a3637e868c8d83 0x1a8a34ec6fd0d39 0x1bf434346a38dfa)) (q (w 0x19a637b86688d0f 0x1d2004c6e90011 0x1ba41ee40758dd2 0x10f6374843c87bb) (w 0x1a4233cc6b70cf1 0x1adc34f46918d6e 0x1aa635b86a88d3f 0x72359c6b70d65)))) (q (q (q (w 0xdcc00e437986f2 0xf861f0801c86e7 0x721bbc3770039 0xdd400e436986d2) (w 0xfa61f4801c86eb 0x7235bc7f90039 0x1fd400e46db8ff6 0x1ba63bc801c8dbf)) (q (w 0x72378c8170039 0x1d6400e46f79016 0x1bfe407801c8dfb 0x72380c8030039) (w 0x1f7c00e47598f2a 0x1e563d8801c8ef3 0x7239bc7370039 0x201c00e47b19026))) (q (q (w 0x6600c83ee803b 0xfba008c01107dd 0x1c4c1f7401b8036 0xeae1b683aa87df) (w 0xeaa1d6c36d0759 0x102c1d643ab8816 0x1b6e38c86da875b 0xec21d9c4130765)) (q (w 0x104c1da43b18826 0x1c4e020889e876b 0xdd21b4c71106d1 0x1c5c35b43758086) (w 0xfbe38c83ee8d6f 0x26a23efc41312a1 0x1c5436f47f58c36 0x1ba638386e88dbf)))))) (q (q (q (q (q (w 0x1bda378c7270de1 0x1c1437e46f78e42 0x1bfe39186fe8dfb 0x1ffa380c71d0e01) (w 0x1c243ac47058e36 0x1d6638787788e37 0x1cda3bcc70b0f29 0x1c943d847378e06)) (q (w 0x7638f801c8f2b 0x8dc11c86db010d 0x1ec600c8704846f 0x15723fcc13f07d1) (w 0xbaa2acc5590bda 0xb4418947fb8562 0x19bc28b85e88fff 0x139c367866b0d06))) (q (q (w 0x17c4483468389c6 0x189c3fc83109007 0xad415b8666900f 0x16421480aa9017) (w 0xb4c16883e8901f 0x205e28f85fe9027 0x11bc23886070765 0x241e31384b4913f)) (q (w 0x24de16989ed0031 0x254611c88a30035 0x88214ec29d06cd 0xd0c0438057053e) (w 0x17b418082fd020a 0x8e40f082090396 0xa544f549998596 0x1adc44849a9853e)))) (q (q (q (w 0x20cc44849eb86d2 0x100c1cf4891900a 0x1b1a4f6c53d0a76 0x6c3d84a098466) (w 0x24fe26f893e8f63 0x282e00d80190df9 0x283600d80190f8d 0x1ba2507c5f908d9)) (q (w 0x1e52508c0190036 0x1be42e24a13858e 0x443ac4a1580ea 0x1c6a50bc01b0032) (w 0x286600d80190022 0x1bda50dc43508a1 0x445084a1d8032 0x231a508c77f0b5e))) (q (q (w 0x283250fc4e309d6 0xe044c24a0d8022 0x288e289854e9443 0x289633686c10759) (w 0x289e20f841b143d 0x28a625c84bf0d9d 0x1142515c6151259 0x13fc2364a2d8982)) (q (w 0x643bc4a2f821a 0x28c63db801b0022 0x28ce0c781810ec9 0xc040b780b70221) (w 0x3ac08d4a3585fa 0x28663cd8a18946f 0x28e630a831d1259 0x16d62da85a31431))))) (q (q (q (q (w 0x28ee19283270cd9 0x11ca51ec4eb01fd 0x445054a2f945e 0x285e3f28a169417) (w 0x1ec251fc31d1325 0xcb431f47b18022 0x10cc25c84509483 0x39e00780e69487)) (q (w 0x155a522c31d0c7d 0x13ac5204a478b7a 0xdc42f44a418c2a 0x103431d4a4986de) (w 0x56431f4a4b881e 0xfdc1c74a4d82ae 0x198c21a845108a6 0x293e33f84250d72))) (q (q (w 0x10d44a9c95301fd 0x139c07f4a518862 0x10cc24a845094a7 0x5ec0b081188867) (w 0x295e2db862e94ab 0x296632b864b0fe5 0x114a52dc6551065 0x1a8252ec36f06d6)) (q (w 0xfdc2634a5f8cc6 0x13cc21888e108a2 0x19fc25586dd0dce 0x1b8c26344338866) (w 0xfdc2294a618cd6 0x10342864a6388a2 0xde42ff4a658812 0xfc422a4a6786ee)))) (q (q (q (w 0x192c3654a6987e6 0x32406d87368d97 0x29865318a6094d7 0x5f4536c15f0231) (w 0x29be06d87c682fb 0xcbc2124a718192 0x63c1b14a738662 0x29de07582fe94eb)) (q (w 0x287253cc5a90f0d 0x20e42d7801b0022 0x186c50b4a1d8b52 0x20b43d84a7b8c32) (w 0x29f626f863e8f63 0x6c00880190f29 0x14841bc4a7f9082 0x62e0c5866c9503))) (q (q (w 0x17fa49cc6071271 0xdac2274a83888a 0xb243bc4a8586de 0x10242068508950f) (w 0x32406d801c9513 0xd044994a8b8eca 0x2a361ee86ee9267 0xb7a547c3290c79)) (q (w 0xb1c5374a9183f2 0x155a537c2df0592 0x2a4e30485250426 0x178c2a74a958ae2) (w 0x2a6628a852c952f 0x2a6e06d80c90e09 0x5560aa81610a15 0x28aa54ec43508a5)))))))) (q (q (q (q (q (q (q (w 0x16142f44a9f8652 0x14b42f1844e8b0b 0x290c1be88c69543 0x139c31d4aa388aa) (w 0x2a9e191863e954b 0x198a554c4f91155 0x19b2555c2bb057a 0xdca556c6c909de)) (q (w 0x2302557c2cd059e 0x2222558c60b0212 0xc02559c4370872 0x178431e4ab58586) (w 0x117c01c83a0956f 0x2ae621383d48743 0xeac55dc6c10d91 0x24961658924957b))) (q (q (w 0x255a55fc6150fb1 0x70c12049578556 0xb4c09d83109583 0x27e616889f88277) (w 0x2b02561c1db05b5 0x5fc1ae4ac18502 0x2452563c321158b 0x137c44f49158af2)) (q (w 0x14742ad4ac981d6 0x2b360c181189597 0x1f1a462c2c71189 0x152a567c0d7018e) (w 0x177c4964ad18752 0x179c2334ad388ce 0x17fa56ac0f51172 0x178c2a54ad78a46)))) (q (q (q (w 0x2b6e146822095b3 0x117a56ec613118d 0x25141744adf887e 0x2b8e218846495c3) (w 0x18a56ec61115b9 0x27da33dc67f0cf6 0x11cc4d985fd02e6 0x2dc08749b388de)) (q (w 0x2b96239846d02e2 0x14ea573c64d0fb5 0x4ba574c62f0be6 0x3ea575c0eb02ee) (w 0x7fc2a84aed8d1a 0xb401b822695df 0x2bce19388c695e3 0x27fc16b4af5864a))) (q (q (w 0x19b440582d895ef 0x13a427088c695f3 0x2bf60c8836295f7 0x2b1c18f8191118d) (w 0xd9a57fc35b06c6 0x11a2580c31502ee 0xb243e34b038bce 0xea42354b05858e)) (q (w 0x29bc0f18a70960f 0x1b240d9866694df 0x2c260d982d694e3 0x1192585c05b079d) (w 0x2442864b0d952e 0xa844b84b0f812a 0x1724291855692e3 0x172429185549623))))) (q (q (q (q (w 0x13742d7862e9627 0x246e2b5891a962b 0x199a58bc1d70525 0x17942984b1983a6) (w 0x179416c4b1b85ae 0x2c7e02e822a963b 0xbf2590c3811291 0x2c961088b238c12)) (q (w 0x2c9e15782b10f56 0xb62573ca3b15cd 0x2ca61ad8315164e 0x6144e3826b0cd9) (w 0xd74082805702f2 0x2c9c18a83010442 0x182410882af0f96 0x2692135c2b10f56))) (q (q (w 0x60408c835d01d6 0x844304826b0e62 0xabc158880b0f56 0x1f62135c7c505b2) (w 0xa3413549a58c96 0x76c0e687d71652 0x9c4136854c84d7 0x5e40c28af9164f)) (q (w 0x126c09b4b2986ba 0x61404681450296 0x1abc58b849b80e2 0xb6415b880b0d26) (w 0x2c743e28b2703b6 0x1a8c33646af8ad2 0x152c2a78279040a 0x1eac55887d10752)))) (q (q (q (w 0x6143988485111a 0xd8c1ad81790302 0x1abc12287d30f96 0x150c1d98b210f9e) (w 0x2c7438681d304d6 0x9ae16e87c90ad2 0x142c04d81630cd9 0x4ba357c26f0a1e)) (q (w 0x24c19a4ab1820a 0x47c0498af89657 0x5f6137818902fa 0xd8c146857d0455) (w 0x1cc402e8189165b 0x6241ae836302fa 0x73413587c50f96 0x1f6a0bec2dd03b6))) (q (q (w 0x2cb2597c3230ca2 0x8245674b2d830a 0x26a40cd8ab0959f 0x1eac5678221052a) (w 0x1f343868315165e 0xd6a386c05d0906 0x57c08b49a99652 0x19d424d804d15f2)) (q (w 0x202c59386630d26 0x60416c8363056e 0x1f4c4d4870d0e62 0x1f143e5856302fa) (w 0x73413583b7163a 0x75c3b981db03a6 0x11408b417d85ba 0x1824182822501d6)))))) (q (q (q (q (q (w 0xabc15887ab0422 0xc541358575039a 0x6041ae8363051a 0xb6416e817d0fae) (w 0x243c44687aa822f 0x15d408b873100ba 0xb740e6817d0fae 0x13044d8411784d6)) (q (w 0xc0457889f482fb 0xac43d582110c12 0x50c16a82d9055e 0x126e1358575022e) (w 0x84430489590609 0xac41ae87ab062a 0x1cc40c082d9055e 0x2cb4573449b8936))) (q (q (w 0x132386c7cb00ba 0x60408f83630126 0x19d43ec870d0e62 0xadc40589a90cc6) (w 0xb640e681d303b6 0x2c743e287cb05ba 0x1f4c2b1826b076e 0x1f3c24d87d702fa)) (q (w 0x1ae41c64117822e 0xdec58d426b9372 0x195c3e1449b88be 0x45e3ec81170e1b) (w 0x424305847d1181 0x21c08283029353 0xa5e1538297067a 0xc0e25d84e30a15)))) (q (q (q (w 0x14b24fac2b11141 0x38a567c4530bc6 0x2a0a573c0190022 0x72a541c6210c06) (w 0x29fa594c283050e 0x12d2596c61d0c4e 0x2cbe21785df14fa 0x181c2ba83af0ab9)) (q (w 0x152c2ee863a8abb 0xbea598c3a909ce 0x1d7c50542fb91e2 0x23c616283108ebf) (w 0x7d40f283750ab5 0xb3c4cb4a0b8a3a 0x88c0508226932f 0x2cce16683748143))) (q (q (w 0x72a59ac02d025d 0x84c180423d847a 0x5a40884b37859a 0x16e02d822a8223) (w 0x10940b4c4eb0c7d 0xa0c1204a7394e6 0x117c06683729673 0x2cf61c586889677)) (q (w 0x2392478c61d11e1 0x7c437848e5858e 0x7cc4804b3f83c6 0x2d0e260850a9683) (w 0x1545a2c1f50455 0xc942e1863c968f 0x2f605e81109693 0xf3a088c1cf0ccd))))) (q (q (q (q (w 0xf3a5a5c0550732 0x2a5c2344b4d8852 0x25ce1668972952f 0x2d3e14f804f13bd) (w 0x2d46111802f0451 0x2d4e106834d05f9 0x2d5601f80410601 0xe7a56dc1cd15b5)) (q (w 0x5bc17e4b578072 0x177c232416f8602 0x22225acc4e7125a 0x22025adc37f070a) (w 0x2d762b288818a26 0x143a5afc41f0a19 0x11da5b0c41f0322 0x288a5b1c4470216))) (q (q (w 0x82c2ab4a238aca 0x2dc1bc4b658a4a 0xbf25b3c45f0072 0x2da6165820d0686) (w 0x286050805f044d 0x27de19e89f7010d 0x11da1d8c0430761 0x2b2a5b5c5fd05e6)) (q (w 0x15ec4b34acb8ade 0x139c2718abc92cf 0x2db630580bc957b 0x2dbe19b82cb05f9) (w 0x2dc610886091595 0x11a25b9c5ed0a75 0x2ce41894ad995b2 0x5c00683ed100e)))) (q (q (q (w 0x50209fc13f05a6 0xc440558405029a 0xec017825d04be 0x14ba033c067001a) (w 0x1bc20a6c5130aca 0x976422801b0032 0x97e1c281db0a61 0x2b32202c3a91051)) (q (w 0x17b44f6480781ea 0x15941c085309673 0x122455c4b758a26 0x2114008825c9573) (w 0xc640c8866c84bb 0xc3a5bbc35b06c6 0x17ac2f8813b10fa 0xece02183b290fb))) (q (q (w 0x1f7a1dac0430769 0xb1458247df8086 0x2cb63128b2c960b 0x29e2506c7cd1419) (w 0x3445354a798b62 0x2a6e06f8a9a94d7 0x2c4a48dc5a91235 0x182c5b14b138ae2)) (q (w 0x265e305899696c7 0x25ea508c5b11421 0x182c4c6497b8a3a 0x2d4e3028b52931b) (w 0x2d2a5a3c57b168d 0x15944be4b4b8af6 0x25f62f88b6a8acb 0x25c209fc627027d))))))) (q (q (q (q (q (q (w 0x15ec5a049718b66 0x282e2b78a0a9683 0x23b2018c9670061 0xb444a848ed96aa) (w 0x259e3058a2e92a3 0x2312517c36f1565 0xdac13548c5802e 0x2ace2fc8b6684d7)) (q (w 0x287a55ec40d1579 0x10344f34a1f881a 0x2ab62068aac93cf 0x289a57dc40d15f5) (w 0xdac5ad4a27881a 0x1abe53286ae96b7 0x2a8a219c40d0865 0x29745274aa3950a))) (q (q (w 0x1a0e2068682949f 0x2d9e20984170ab1 0x188c30f86211419 0x4fe009813e8c3f) (w 0x29424ccc0151331 0x544624a5186de 0x2af61b68abc918b 0x241a341ca490d05)) (q (w 0x17242c94907827a 0x29fa2e4c23b0b42 0x291a2d0c5b30b42 0x7844e145b383fe) (w 0x64a4e1c2d10a4a 0x167453f46978d2e 0xfa4314459d8b56 0xd42314ca6707d6)))) (q (q (q (w 0x5bc17e81cb0506 0x21a419187bc8397 0x12ac34780fe8507 0x16362c688a2948f) (w 0x228e313813d0621 0x1be23ffc6250ffd 0x9e431d4a4980ea 0xb1c5434b6b8c7e)) (q (w 0x2de60358268950f 0xb725bdc2a906cd 0xe045674b7d83ae 0x1efa5bfc569159f) (w 0x2af42a54b818cae 0x2e0e2178450957b 0x4f431388131261 0x2e1619482e89263))) (q (q (w 0x2e1e2dd85a70035 0x2ca414582610b25 0x18940b5893d06a6 0xcec1a485270ffe) (w 0xb4403680690036 0x8e400a800f1262 0x9860e6852e82d7 0x254219dc20b1385)) (q (w 0x3c498806d02d6 0x784133416b802a 0x16820b5c23902d6 0x3c498816b170e) (w 0x1794174400f802a 0x64e34c819282d7 0x99e0b78b69010d 0xd2626e84cf0035))))) (q (q (q (q (w 0x2d9a293c2b91709 0x1a6641e85938ae6 0x1e6a3ffc31506b5 0x2554498c1d705be) (w 0x75c4aa49518b2a 0x6fc4a886989387 0x28741208ac1038e 0xf9c42085b11422)) (q (w 0x14ba0e3c3e5010a 0x98416f469983ae 0x158c34c879b058a 0x270c3cd42618a26) (w 0x9862ca82608d33 0x255205bc0b70db5 0x1854184835b0492 0x7344aa4951908a))) (q (q (w 0x25540e689309653 0x23cc3cd49318be2 0x2da5b3c1cd03ae 0x239416f8301006e) (w 0x165449886990586 0x254205bc593107a 0xc5c15c85950c96 0x195c3f280b70f6e)) (q (w 0xf9c50e82610f9a 0x2de2c9883d07ca 0x1b6414782910849 0x15e40f9889c84c3) (w 0x1dfc05b88408b27 0x1a6618b835a816f 0x210244ec31d06b5 0xc3c50649318cae)))) (q (q (q (w 0xc8c17482af0572 0xf9c1ef87b706a6 0x1f941f280850106 0x255441e4951908a) (w 0x7fc4a8821116ce 0x210450e864b0c56 0x71c2ca83e507ce 0x2de05b89310efe)) (q (w 0x2dc1f285b10b41 0x71e1d48830816f 0x142a2d0c0eb08ed 0x2546273892d1602) (w 0x79e0f381f70db5 0x2de20fbc47d1155 0x24c43f24a1d83da 0x2c060c886709263))) (q (q (w 0xa4a3ffc28d0ffd 0x157a5b3c6610d5a 0xa4457e4a0f941e 0x20e25bcca3b15fb) (w 0x9025c2c57916fa 0x1874162830f11ca 0x192c422831d141a 0xf9c1ef835d062a)) (q (w 0x1d7a5c3c3e5010a 0xf9c0c48b8981a2 0x63c39e83df07ca 0x2e143cd8b871717) (w 0x20d449888410efe 0x9a401982368eff 0x20c45b181e704c6 0x12dc5c5850b09ce)))))) (q (q (q (q (q (w 0x105430e862f0bb2 0x1c64209808300fa 0xb7a5c2c835016e 0x28e44188b6303ce) (w 0x104c20a8b850f9a 0x21141618841106a 0x8da0f3c8410c96 0x98c134875f00d6)) (q (w 0xd6c1ae828d0312 0x20c03e83e707be 0x9a25c2c71907ca 0x8dc0a0806b0bb2) (w 0x2e1418a830f0622 0x1c641f2808300fa 0x2d8c165861d016e 0x231a11bc4150826))) (q (q (w 0x9c41f987198136 0x3cc1b0850b0a1a 0x1fde3fb8407031e 0x119c3fb80c30e79) (w 0x19042ef86110c26 0x1b6c09d8315125a 0x9a4273861d00d6 0x8e605b82630472)) (q (w 0x345c28141123d 0xf7c134823900de 0x2dc1f2808300fa 0x8dc41885d90c3a) (w 0x211444d8a0d0596 0xf941ef88350c96 0x12dc317406f87ce 0x8de0e682dc80fb)))) (q (q (q (w 0x21040f3879b00de 0x27e450e86da80df 0xd4c44d8a0d0276 0x21404185d90c96) (w 0x1dfc0378355016e 0x2104416817d0ebe 0xf941f388351262 0x226c3e641e787be)) (q (w 0x21040f382398c3a 0x1b6e191889283cf 0x192c26d88450ebe 0xf9c1ef81e70c5e) (w 0x1edc11c80b707ca 0x210441a877f00de 0xc5c44941e79262 0xc8c32588448473))) (q (q (w 0x250c09d8a0c8fef 0x124423780eb021e 0x10541ef84db0afa 0x104c1f2808307ce) (w 0x20d427388310f6e 0x43c449875e821f 0xf7c31784b70a16 0xd4c42283e507ce)) (q (w 0x20d439e818f0c96 0x21405b87b70fee 0x250a041c08306aa 0x24b43e688310b42) (w 0x17d42f5860f0c3a 0x105432588450106 0x1edc3fb88350826 0xf7c4498b888107))))) (q (q (q (q (w 0x20d43fb83e507ce 0x79c3cd80830f6e 0x2104498877f00de 0x25da037c8410caa) (w 0x71c51140838c16 0x81441e860b1072 0x6c4549897316e6 0xf9c20b8241043e)) (q (w 0x17440d87b7010a 0x90456081bf044e 0x1a8c165830f0542 0xc8c1928a3b0f6e) (w 0xd8c0c8835b062a 0xa34203808507ce 0x19542ed861d106a 0x192c42286570fca))) (q (q (w 0x21620b8411016e 0xa340428a750e79 0x195c32a88350fca 0x2dc20884170bb6) (w 0x22743e6408580de 0x21143f2828d010a 0x105c2ed86570c96 0x1be03780b70822)) (q (w 0x2102042c1010601 0x7cc48a406f80de 0x43e075846a816f 0x18ba0e3c4e7117d) (w 0x139c4a541e78c3a 0xbf45b682fa87bf 0xf9e1d4846487cb 0xbea203c3bb0235)))) (q (q (q (w 0x25da208c1ff01d6 0x266a209c60b0596 0xe0422944158586 0xfc2528ab2882f) (w 0x11ec48588ab12ce 0x168629285f9075e 0x3ac39ec2cb0601 0x1dfe18e835c8ebf)) (q (w 0x14323cdca790c5d 0x1e221f9c50b07e6 0xdca2d6ca790b5a 0x111448347b78732) (w 0x1f9623d88728f9b 0x148e29186250b91 0x8a2257c4af0bfd 0x282051c0a30152))) (q (q (w 0x172628e8a0b0062 0x1722312c03908bd 0x282c4b445c98ade 0x441f78a668fef) (w 0x12a603784a90032 0x24f2043c06f010d 0x1bc0cd481b80de 0xab603782ac8337)) (q (w 0x24aa416c06f11d9 0x1bc491483180de 0x20e603789d8906b 0xcf2052c06f0149) (w 0x1bc00d433d80de 0x20f603789988037 0x62420c06f126d 0x1bc008401980de))))))))) (q (q (q (q (q (q (q (q (w 0x211603789568023 0x27da44ec06f1365 0x1bc57348ed80de 0xa5e0378296923f) (w 0x99a007c06f001d 0x1bc1a4426780de 0xd2621f87e480df 0x75457c47e589aa)) (q (w 0x24ae37584f49247 0x472498c37308bd 0x136450b4937831e 0x7fc18a82fa927b) (w 0x259e1378af892af 0x135e43184d70ed9 0x25a601f804105f5 0x25de01f804308e5))) (q (q (w 0x188e31182cb0bfd 0xdca2c1c2cb0b05 0x16e42a04397872e 0x14842ff45b98736) (w 0x6400d83729333 0xe761ce839b07de 0x64008801b0039 0x6400d87009367)) (q (w 0xb3c59949d98022 0x16862d088de93ef 0x21a46fc5691441 0x27dc5654a1d841a) (w 0xb2c1824a798422 0x13644d94a93868e 0x257c53c85fe95cf 0x27da599c56f0a3a)))) (q (q (q (w 0x17ec108855b16a2 0x2db62d1853e96a3 0x2e1614f85bb112d 0x28c626784dd1461) (w 0x2e1e2b985cb0ab1 0x155e2af87df0aad 0x1d623efc57f118d 0xdc1104b898186)) (q (w 0x2e2e0288b35014a 0x2bc25c6c56f0061 0x1640434b8f8422 0x205e40b839c80b3) (w 0x24720d7c07b035d 0x20e441a491d8412 0x84c2ad4b9196aa 0x2e562db853e9727))) (q (q (w 0xa94332c19f0cc9 0x2e5e422887e854b 0x17d417f864708e1 0x67c04346478bee) (w 0x2e6e00c87369733 0xd7248cc1ef1231 0x6640434b9d862a 0x186c27f4199834e)) (q (w 0x13f432441a788ee 0x84414b46218c42 0x2e8610882fa973f 0x2e3c56589f70601) (w 0x6c5cd4ba38422 0xe429e4b9b8022 0x2e6e26c8b9a974b 0x17ec1088b8d14f1))))) (q (q (q (q (w 0x2e3606b837494f3 0x75c3c24ba79352 0x2eae2b98b8e9753 0x3845334bad8eb2) (w 0xec1e74baf819a 0x14945c9402f805e 0x2b5e30c8ad69727 0xb0c29281e30395)) (q (w 0x110448341cb8422 0x30c06787049763 0x30c06787009767 0x30c0678794976b) (w 0x21540e38766976f 0x5bc0948b96838f 0x156c2fd83011773 0x2eee10886090ae6))) (q (q (w 0x142a5dec8bf0ed5 0xe0c2274bbf82fe 0x2cde3048b369783 0x2f0e38d889b0f8d) (w 0x18ba5e2c4ff08ed 0x28e43ec4bc78b62 0xc744494bc990b2 0x1d8c51c87529797)) (q (w 0x2f3e0be876a979b 0x2aea5e8c2b701f5 0x184430983ad07e2 0x24b45ac89910a12) (w 0x2d644004abb89ce 0x2c3804bd386da 0x3c152881b0026 0x102c51242a58c3a)))) (q (q (q (w 0x2f562738ae2944b 0x2f5e07d80b105b1 0x1a5a5ecc3271589 0xb625edc35b012e) (w 0x6143364bdd856e 0x61c5af4bdf82f2 0xa342b98b50830f 0x2e84180831506b6)) (q (w 0x2d7e10886090212 0xb5c1ad82af12fd 0x243c11481cd051a 0x844304805d0aea) (w 0x1cf45aa8bb897c3 0x2f8e30482110596 0x155a5f2c89b0fa1 0xc542de82fd0bf6))) (q (q (w 0x844304892d0c76 0x178416c4be789ce 0x2f8c5f28be997ce 0x1cf43c74beb96be) (w 0x139c4a58a3901d6 0x2eac38d4bed8f3a 0x8440848997166e 0x2fbe067871a9757)) (q (w 0xec45f587271775 0x1e7a5afcb5f17c2 0x1e3c5d58beb9472 0x2d7e5af87a917c6) (w 0x1f4a5d5c3b11775 0x42439e8bbb9136 0x1e8438f8be11756 0x2d7e108860916be)))))) (q (q (q (q (q (w 0x4244cb8b371759 0x18545f34bab8422 0x2eac3f48be30f86 0x2d7e5af87eb0fe6) (w 0x1854233875f0f85 0x8443048be70bbe 0x26723afc7e909ce 0x3545334bab8982)) (q (w 0xb0c5aa861d018a 0x2f8e44986fc975b 0x1daa5f8c0c501aa 0x213a5f9c35d0312) (w 0x1d625fac85907be 0x155a5fbc0c501aa 0x155e1bc828b8516 0x2d541088bb91569))) (q (q (w 0x2d7e3048b5f0586 0x1bf438d817d0e09 0x16601e80589773 0xd0c17d8281061d) (w 0x170c0c884aa97f3 0x2fee5ec864106ba 0x2fea5fec29106c5 0x2f5c347868d16f2)) (q (w 0x298c56e4b7997b2 0x8fc58a801a97f7 0x1874188830f027a 0x2ffe5bc894a847f) (w 0x211a600c5eb178d 0x300e3cf876302fa 0x5f43b48b790e99 0x1da41d4875a980b)))) (q (q (q (w 0x30262d4862e980f 0x5fc20d85c315b9 0x142c284863f0c82 0x2b742f44c0b96c2) (w 0x20042738464981b 0x28ea607c36d06de 0x6f45d64aed95da 0xb0c16f8123156a)) (q (w 0x3046282835c975b 0x2912609c3a917a9 0x30563eb8a458c2a 0x2f0c23b834509fd) (w 0xc04104837707d2 0x305e3058b5505fe 0x305c16682cb1785 0xecc60bc0c3019e))) (q (q (w 0x3066226848b0212 0x306e3d2817d0ed1 0x30763cb817d0eb5 0x18f45a485bf143d) (w 0x177c53e8476983f 0x18746044a7d885e 0x1d9c44d87531843 0x12dc26083810e9e)) (q (w 0x307453e845108a6 0xbfc18a8c1d8766 0x306424581090c16 0x1d4a611c44d16be) (w 0x307418e878f02fa 0x2d7c60c8c230596 0x113424581090c16 0x2f0c30e8a669833))))) (q (q (q (q (w 0x30765aa80c3019e 0x184430985c316cd 0x19041b083f316f2 0x1d5c3ae84670c7e) (w 0x2d325b3c4e70e9e 0x21c470837b0afa 0x139c45f8bcd068a 0x8241438c1d1806)) (q (w 0x11345aa82ff0602 0xa1e24083b500ba 0x28764b48a1d05f5 0xb3416780cf1785) (w 0x22fc5e64b4d8596 0xb2c5a68c0309ce 0x12042268b5f050e 0x2de437442879832))) (q (q (w 0x142c25b8c0108ce 0x1c0438d84e70862 0x4c00580150e2e 0x2d36170825b010e) (w 0x73460ec57d044d 0x21a611c94505b6 0x309e00a8c259382 0x3002611cc230e36)) (q (w 0xc3c1888ac1029e 0x10417b820907d6 0x1c02614c5eb0be2 0x30a461184e7184e) (w 0xa1c240825b1212 0x306402e80cf0186 0x2f0c44389269847 0x30c0678c230afa)))) (q (q (q (w 0x30a25e1cc1900ba 0xbec2f5813b019e 0x309e25b84509847 0x119c5bc87731802) (w 0x1f443e589e10862 0xc7461187d70f1e 0xb840898bc3062a 0xa1c60c848116be)) (q (w 0x2d9c04d83609787 0x139c285850d0982 0x170c5fd4b678862 0x1d5c3ae863f0c82) (w 0x2d9c0bf81910312 0x30025b3c43109ce 0x119c2858c05096e 0x10c4273817d0eba))) (q (q (w 0x2fec5a1874e97f7 0x2d0e2268c0309ce 0x1a3415b80fb08cd 0x1d3c3ae8a3b05b2) (w 0xc9c5a181910312 0x306c273843116ce 0xb840898bc31806 0x3064240844d16be)) (q (w 0xd438040fb850e 0x211440789270456 0x252c01ac05d0afa 0x2da452287d0850f) (w 0xa1e14380871296 0x139c5b48035010d 0xa1c273879f17ca 0xa1e1ef8856806b))))))) (q (q (q (q (q (q (w 0x1f6207dc12301f5 0x305c5de475d863a 0x3ec5af83b30212 0x2fca407c44d0916) (w 0xbfc5338315019e 0x2d8c2fe85f516aa 0x23fc40784df08ee 0xecc245860b0212)) (q (w 0x203e07d844d16be 0x30925b3c8ff176d 0x2f0e10488ef068a 0x6545cc4bfb84b6) (w 0x15f44438228980b 0x2edc10488ef062a 0x15f4114488780ba 0x1dac0be87a69833))) (q (q (w 0x3096075894a9847 0x308c42c84e7110e 0x3ee07d880f0902 0x182c23e88ff1765) (w 0x221e1d483c2901f 0x122a5f5cbeb0f1d 0x308e07d880f01a6 0x30a63e783150825)) (q (w 0x1d840c4877f06ba 0xfcc5794c2b88fa 0x170c5ac89bb030e 0x159c0c48b310b7e) (w 0x1e5c3a7879f0752 0x1b3a579c7930f32 0x19c4181863b0b7e 0xfcc532876315ba)))) (q (q (q (w 0x30be4a282d8985b 0x7fc1d485671619 0x23bc17d86df0e02 0x31c06b8c2f062a) (w 0x308c615848b15e6 0x2c5c4324b0d81f6 0x7342f686b1122a 0xc9416e82ff00ea)) (q (w 0xd8c5ec835d062a 0x34c3b48189030e 0x21344128c150596 0x2d7c58687a51076) (w 0x2c742a646b181f6 0xc5431c82fb03fe 0x1d8c2b3818906ba 0x30ac42b879f103e))) (q (q (w 0x2d7c3588c2309ce 0x8244e046b181f6 0x96c48488d31766 0x2b744a088c6961b) (w 0x2f644a0c3250136 0xd8c1ae850d07e6 0x2c343b081890606 0x1ff42738a390f9e)) (q (w 0x121c423884d1056 0x3ec5af86b10902 0x185423387d08d63 0x2c1c3e84b0d8bbe) (w 0x2c3431f831d0f92 0x226c3cf4b0d982a 0x278658689e109ce 0x2f641ae83251859))))) (q (q (q (q (w 0x207c3b18189030e 0x14341f98718961b 0x62419385bf06c6 0x301c31f863b1692) (w 0x11ac2ef84370816 0x1c666078b0d08ce 0x119c58ec5e705b1 0x1c643d288571767)) (q (w 0x1c0428d89f28e33 0x8840ff82090a9a 0x146e40082dd039a 0x30aa358c1230d61) (w 0xea4413480f901e 0xb642f3846513e7 0x21ac5798c0f161a 0x139c42c4c2381a6))) (q (q (w 0x203c2458c231857 0x203e35880fb16be 0x11aa618c487109d 0x30ac435885913e6) (w 0x203c075810913e7 0x3ec5af86b11862 0x1ac60ea866681f7 0x23fc407c0cf1711)) (q (w 0x28b43aa4b898c16 0x182c53e8b891857 0x2e265af84810766 0x1d5426081871545) (w 0x1d6431d85bf019e 0xb3c30a8a410656 0xc5420982ff0f86 0x120447f87e11712)))) (q (q (q (w 0x2d7c3f787e30c16 0x10a42d485da9547 0x2114043866503fa 0x96c2be80cf1212) (w 0x19043e185bd0fe2 0x199602e870f1456 0x199418a88ef101d 0x113455187e90916)) (q (w 0x34c3f3480f81f6 0x1f9a407c0fb101e 0x1fa2484c47d1546 0x255c2a74aa39756) (w 0x11942ef85e30c7e 0x1f842b383a912af 0x1fa455187e7090e 0x1fbc40787551212))) (q (q (w 0x1fa2407c0fb16be 0x2c1c3f049099296 0x1fa448487e7090e 0x1fbc40780eb0212) (w 0x30aa407c0fb16be 0x2d8c2178377019e 0x23fc3f383b308ee 0x182c084847d0902)) (q (w 0x203c26f84e70fd2 0x3ee5af80fb0e1e 0x1dac217c4c11815 0x19042078811104e) (w 0x1f243e2842e901f 0x103c4078bad0ea6 0x10be31f86410c2a 0x18544358bad0fad)))))) (q (q (q (q (q (w 0x1f3a217c42f0c7e 0x18fc4278615175a 0xdda217c315085e 0x137c23b8b6301aa) (w 0xbfc1d980d1085e 0x11f424088ff16aa 0x10be1618b5f0c16 0x10bc407c0d90915)) (q (w 0x22fc382490981f6 0x239406280d50dfa 0x1c02551c48701a2 0x139c47280c501aa) (w 0x3ec484842f1546 0x78c0f88700885f 0x78c0f887049213 0x10be091842e9547))) (q (q (w 0x1d542608a7d08a1 0x1f9c1d9831501a2 0x182c23e848105fe 0x30aa583cb5f0586) (w 0x121c3f3843101a2 0x3ec58387e9101e 0x7c43ac40fb885e 0x48c07d442f83c6)) (q (w 0x33c061801c81f7 0x2c9c15a8890960f 0xd6c16c88f902f2 0x1d945ee84bd06ba) (w 0x114c5318383160e 0xc540448a7d08a2 0x96c2098345010e 0x20842b3889b0fa6)))) (q (q (q (w 0x120447f88490766 0x20cc42f860b08fa 0x1a8410243838e3e 0x2bbc17d4a7d8cc6) (w 0xd6a577c3150c72 0x2bbc16e820915b6 0x35c0638957003a 0x208424585670752)) (q (w 0x2f0a096c12d10a6 0x153256dc25b0e3e 0x16fc1c782050ac6 0x198c36486bd0d42) (w 0xac5a486670cde 0xb742f085e5056a 0x1d945ee84bd05b2 0x11445318adb160e))) (q (q (w 0x121c47b88490862 0x226c3e9812d076e 0x217c170838310a6 0x882096c8051066) (w 0x7fc4228383914a 0x11a42f385e30a9e 0x1c7c41085670752 0x2c9a35ec8530f42)) (q (w 0x2d1c34b885d0a26 0xd741ad828d012e 0x21145a34b899066 0xad415b8a7c975b) (w 0x217428985e90a9a 0xc9431c8637175a 0x1c7c402801f1712 0xa3c34b401f8286))))) (q (q (q (q (w 0x18de1ae835b012e 0x8825c4c1bf061d 0x17ac5c48bc3908a 0x1e1431b831512e6) (w 0x7c00e8209107a 0x1c7c41982e10226 0x7e16581430fd6 0x217448e8bad0039)) (q (w 0x7c38f85610ac6 0x1dfc5a48bda803f 0x7c3e98615063a 0x1fac41981130286) (w 0xd8c0468144803f 0x22443498bdf026e 0xad40158b490cce 0xb6416e88f70bc2))) (q (q (w 0x7c3b28bdd1136 0x10c44a584ed09e2 0x214c35e84871092 0x42408081050252) (w 0x217c3d0812d01d6 0x1fac402883316be 0x35400e401f81f6 0x23fc096c0c5011b)) (q (w 0x7231bc80f0c16 0x3072349c1e303e2 0x354349801d0412 0x3ec31b805d018a) (w 0x212a00fc123003e 0x6bc1a840fb838e 0x304c3ce41af82ca 0x1db20e3c79f0f2e)))) (q (q (q (w 0x4243d4817d182e 0x354378463790c6 0x22fc26f8b630d7b 0xecc31b80d10eda) (w 0x11f424088ff10a2 0x18de431860b0212 0xbcc01784291069 0x2114114822b05ea)) (q (w 0xd42017c10500ba 0x78441e8221052a 0x211411442958412 0x20c411042f38afa) (w 0x2fec3ed483183c2 0x33c061889b0de2 0x5f4245876d0246 0x2d7c31b8727089a))) (q (q (w 0x224600f87f310c6 0x7fc45287271785 0x11a42f385e30a9e 0x159c07581050252) (w 0x214424388290752 0x2e74477412990da 0x31c3b686f10312 0x214409480d301ae)) (q (w 0x2d7c31b885b1122 0x4a600f87f310c6 0x10c40688a2d0ed9 0x1ea4407848710a2) (w 0x18dc42d88630252 0x7e00f8b5f0fe6 0x4a62fe89f71319 0x250231bc09b0a19)))))))) (q (q (q (q (q (q (q (w 0xd7428683f310ea 0x624273836317b2 0x21d61fc826a901f 0xf2e1ca85770795) (w 0x2d5453381c51175 0x182c084843f0e7a 0x1f9a0e2c61d0596 0x34406c87551756)) (q (w 0x23de044881a9123 0x25063a7889b0ea5 0x26425afc31d0f9d 0x1e8a5c4c43113ca) (w 0x11441c084b71812 0x224c4a04bad88a6 0x2fee60d884c97b7 0xdd2225c4b30895))) (q (q (w 0x2cdc06284b381aa 0x302e3048109113a 0x299a49ec4cd1279 0xb2c30e800f16aa) (w 0x2276084889c982f 0x255a60dc42907a5 0x301c5ea410f821e 0x40453349578ec2)) (q (w 0x249c115812f03ea 0x21c4228057033e 0x2da430e8b550272 0x278260ec5790596) (w 0x103c51c877316f2 0x27865f284e71662 0x2f944f08a390f91 0x278451c8a0693c3)))) (q (q (q (w 0x2f942738c1517ca 0x44c60e89e197d6 0x7c1d9889d05c2 0x27a4028839e9663) (w 0x7bc2bc892112e2 0x43a598cb3101a6 0x30ae2b38c1d8752 0x30ce4118c3189ce)) (q (w 0x2cc461ac85510ca 0x2cc600f83b3113a 0x1f2c3b98bff0f9d 0xd425ffc4e71472) (w 0x1fc04089690e7a 0x23ea61bc03f0082 0x30c2bd891d019e 0x33c1ba4c3980ba))) (q (q (w 0x30ee084889d11fe 0x4bc42580eb0069 0x4e4043819f01a6 0x1f541658b690c3a) (w 0x30e43d18c3b1136 0x7c598805d0186 0x22544ab4035986e 0x139c38c80eb05fe)) (q (w 0x2f6c0be8b5e912b 0x71c44a82cb179a 0x28ea0e3cc0317f6 0x22402b81010a36) (w 0xc5431c883505fe 0x1f441ae8b0d0596 0x6245ee828d1136 0x20043b18567048a))))) (q (q (q (q (w 0x1e7c40f8857105e 0x2d644498c06905f 0x1c6407582ff062a 0x2cc6165889589ce) (w 0x2f6c06b831d0f8d 0x2cc444a82cf059a 0x2bcc3d241c7838e 0x71c417489589ce)) (q (w 0x30dc00f83b3113a 0x14d405d85fe838f 0x2d1c11583d501d2 0x104c41680a5014e) (w 0x42409782cb0c3a 0x2d1a074c57b00ba 0x4a4106847112ca 0x4bc17f82fb0bfa))) (q (q (w 0x7124b2c05d0212 0x2940748b47018e 0x4bc61b8965035e 0x2e9a074c05d0212) (w 0x5f442541c5818e 0x3a43b381c50f46 0x259600f810911fe 0x40409780a71059)) (q (w 0xf441cc88fb155e 0x1742bd891d07a6 0x1d9c407885495e7 0x2d7e43288371012) (w 0x71c4b283b515e6 0xd661b801f006a 0x71e1c081d71309 0x215c42387830ace)))) (q (q (q (w 0x139c5694965903e 0x299c4b9831512ca 0x4bc06780eb182e 0x21c02b819f0186) (w 0xb2c5b4861d0272 0x1f245038c1c92cb 0x2f942738a39182a 0x139c087496592ca)) (q (w 0x1e7c503c5630752 0x2594569c7a50f2e 0x215c142878292cb 0x30dc0698964850b) (w 0xd400f83b3113a 0x2f6c18e811692cb 0x25944178b31179a 0x7c1d9889d15a6))) (q (q (w 0x238a417c035186e 0x17429580cf0afa 0x30c61d80d3076a 0x25964178035003e) (w 0x6be39e81af05f5 0x2cc628985630a9d 0x71444e83a717f6 0x6bc0ff803511fe)) (q (w 0x7c417805d025e 0x2e725d3c9650212 0x2e7609782ff02ee 0x25044a582cb01d6) (w 0x303c205880f0ec2 0x139c5fd8563021e 0x18e46164bcd9806 0x20d40ff80890a9a)))))) (q (q (q (q (q (w 0x2c9c165831505fa 0x62412287d106ba 0x303c3b18bd91136 0x305649388fa97b7) (w 0x4142be8845005e 0x25041658b9d018e 0x139c087840b101e 0x144c02e8c0f17b6)) (q (w 0x4041cb402f8ac6 0x10644b982ff079a 0xb2c1ae850d062a 0x226c2738189022e) (w 0x17401788570ed2 0x15f460d402f876a 0x2f3461b802e872f 0x20bc02e8965174e))) (q (q (w 0xf4a017c01f006a 0xd628684190afa 0x1e7c3a784e70312 0x25945d383b5005e) (w 0xbe00f882f00ba 0x15e44e2891d0e01 0x133c26e89d90b46 0x2e621e6c8551812)) (q (w 0x17c409c812f17f2 0xea440e482f8bd6 0x234a4a0c94b08d6 0x44c09c8bf9169a) (w 0x5dc30585eb0be2 0x259600f812f033e 0x5444b28c090fa9 0x28e44a080eb025e)))) (q (q (q (w 0x7c06183cd09ce 0x54630585eb0bda 0x4e4043812104b5 0x15c01e85eb0be2) (w 0x1f3c60987c893b3 0x5444ec8be51472 0x12dc60441518c16 0x215c41284e71712)) (q (w 0x17ac0a8884d10ca 0x14e20a8c02f0c16 0x1e7a1cfc9c5073e 0x5443d287971862) (w 0x54601780d30c16 0x16a44e2891d11f5 0xfc4a5884b0af6 0x30c2f6896501d6))) (q (q (w 0x2d36273801f00ba 0x15ec5bc89190ee5 0x1f3c3ea87cb1296 0x17b41708113169a) (w 0x1bfa48cca3909ce 0x15ec1e8891d0732 0x24743db4b4d90ca 0xf323dbc57b07a2)) (q (w 0x182c2f585ed1232 0xf3602e80c301a6 0xf3438487b70f45 0x54402e80c3169a) (w 0xbc30583b5003e 0xa140078bb482a3 0x207c5f288470702 0x25921e6c60b15a6))))) (q (q (q (q (w 0x3ac1d487c913b2 0x139c4a08a39021e 0x20921e6c563079a 0x213442b87b79306) (w 0xf3630583cd1233 0xa141bd857d07a1 0xed400f8be5054a 0xa1630583cd00ba)) (q (w 0x4e401f82f905e5 0x1742f585f112ca 0x300425b899c854b 0x28e415287cf17fe) (w 0xf341708113050a 0x3ac391882e850b 0x213444d82870fae 0xf3402e801f050a))) (q (q (w 0xa945f542858c16 0xf3430582850f4a 0x54601780d302a2 0xa160c48a65101d) (w 0x300c5fd8957181e 0xa964078760850f 0x5dc5a187fd1056 0xe645dc8101025e)) (q (w 0x1742bd83d1123a 0x300c5fd80fb050e 0xed400f82e10226 0x3ee0a8802f0c16) (w 0xbce47780c70e01 0xbe438081e50441 0x35c30582f30202 0x21c0f2823c879b)))) (q (q (q (w 0x40408282f90e02 0x25a41e6805705e6 0x1f441ae828d062a 0x35c44d8189048a) (w 0x17c42f688550ec6 0x159c087423d8c16 0xa141e6c75b180e 0x182c607823d09ce)) (q (w 0x2f64576835c847b 0x61c0c4871917ba 0x215c412876909ce 0xb84089823d1076) (w 0x22543cf423d8c16 0xf4211ec60b047a 0x1745af83950af6 0xed400f80fb047a))) (q (q (w 0x3ee0a8802f0c16 0x44c5a18aeb1295 0x300c273801f05c2 0x182c0a8828700ba) (w 0x303c20582a5005e 0x2fec2738563021e 0x544017860b1806 0x12dc24d423d81f6)) (q (w 0x88428d81cd0d5e 0x144c2a681ff051a 0x7fc17d81010242 0x2c345ee86390a9a) (w 0xc541b185131002 0x1d8c0c4856306ba 0xa1e06b82f2850b 0x17414382f91831))))))) (q (q (q (q (q (q (w 0xd8c18a828d050a 0x215c3b1818906ba 0x182c2f7801f0f3e 0x8f407d8151005e) (w 0x23bc18a8c2e850b 0xa1e06380d70dfa 0x15f442280531829 0xfc0808105054b)) (q (w 0x203c3ad805d050e 0x158c087840b0752 0x1ab458b428789ce 0x26c192867f05ba) (w 0x14345ec836306ba 0xa1c41d87690312 0xa1e27383b5181e 0x22540c4805d0069))) (q (q (w 0xa1427382870e9e 0x182c1da801f047a 0xbe07d8151005e 0x30ea01ac05d0549) (w 0x5f43b340fb8186 0xdd20a8c84b0f46 0x265c5d088ff1716 0x8443048109113a)) (q (w 0x5bc02b8b96847b 0x18245f282cb04ce 0xb3c3e342858422 0x23fc180873d1716) (w 0x177c23380eb1742 0xa142738be71472 0x1e7a142c2110c12 0x844304828517da)))) (q (q (q (w 0x182461b823d01a6 0x2fa2142c01f005e 0x7c3048c37047a 0xd74165897e850f) (w 0x1e7c0c4889b0fa2 0xa9610886090ec6 0x844179c16f172d 0x149414542f98c12)) (q (w 0x15c38d80870517 0xbf408082f900a2 0x844304830102de 0xb2c522878e85f3) (w 0xa94273828705f2 0x7c3048c37047a 0x15bc505890e850f 0x2f9a152c2110c12))) (q (q (w 0xbe627384670bbe 0xbe1428287005d 0x3a4142cb310fd9 0x6bc0ff889d074e) (w 0x42400f805d025e 0x227407d83b30c16 0x3a63f7801f0c16 0x65450e83150cc9)) (q (w 0x1f8402e812f033e 0x1f9c61284e71856 0xd2143c4e701a6 0xd224dc101020a) (w 0x31c3ac88ef02ca 0x126c02e870f025e 0x1d545d587e701ae 0x139c61587e1050e))))) (q (q (q (q (w 0x1fbc07483b50fd2 0x1d7a01ac70f003e 0xbc3878035047a 0x2f3c427402f803e) (w 0x31c5c640358f4e 0x227407d88ff006a 0x3a600f860b0212 0x2d9c143c0eb17e9)) (q (w 0x146e01780e901a6 0x20bc114857d13c1 0x23bc0ca80a5052a 0x2edc09780150412) (w 0x146c00f82e10226 0x3a4143802f01d2 0x23bc5db4287805e 0x3ac12d8087068a))) (q (q (w 0x15c02e8bc913e6 0xbc0748287007a 0x17bc498428781a6 0x25a417f88ef096e) (w 0x2fcc15783150a16 0x35c063817705b2 0x3ac5d94295825e 0x139c3d38035052a)) (q (w 0x174611429590b2 0xd442c84e7052a 0xbc00f80e9050e 0x2e2c1678794806b) (w 0x18245d08b370602 0x3ac17c40e98422 0x30dc11e885901d2 0xbc00f80350c12)))) (q (q (q (w 0x3a630580fa806b 0xbe01780350fe1 0xd644d8adb0fa5 0x252c41080eb160e) (w 0xd0c3e940fb9856 0x65444d88ef010e 0x1c7c0978b07033e 0x2643468192832b)) (q (w 0x1141e2835d17ae 0x11a40758aef032a 0x44c41085670752 0x13c4218814305c2) (w 0x1fac3d0884901f6 0x2ea207dc01f005e 0xb7410481939062 0x654082871f160e))) (q (q (w 0x30e442e419f80ba 0x1e8438f80fb033e 0x3a4017885310be 0x77a07dc0d3003e) (w 0x153451d85630522 0x16fc102836306ba 0x1a6c36786a717be 0x26e433780091016)) (q (w 0xad45a484530056 0x12f42f085e50bce 0x26c416c82dd098a 0x23fc0e2400997ba) (w 0x4ba0cfc60b0212 0x11a20e2caef12ba 0x159c0e280eb163a 0x29c20e2cc2b0752)))))) (q (q (q (q (q (w 0x23e42a5854f0b7e 0xf0c1e283f10056 0xb7427681c5008a 0x2f742b383a91856) (w 0x35c01a801c838b 0x714410849b018e 0x21240cf8853076a 0x20cc00f82e10012)) (q (w 0x217c3f5871f100a 0xbc3d080fb0eca 0xc04167801c8013 0x25ca01ac609166e) (w 0x41400e80870516 0x14402b80350202 0xd610886090e3e 0x1c7c0ca8105172d))) (q (q (w 0x6560d7812e81f7 0x35c16e81930039 0x21240ca8101020a 0xec4565885d1306) (w 0x1fac07d8be11042 0xd442982110c12 0x1e84004871f047a 0x2152004c01f005e)) (q (w 0x261c3b1402f9866 0xd6423881f01a2 0x8840e68b751545 0x7fc44040fb83fe) (w 0x211407d4193956a 0x3140c9810516ba 0x1d6c45f881c81f7 0xd427380d101f6)))) (q (q (q (w 0xbe2bc8561005e 0x219207dc7b71099 0xbe2bc802f1232 0xaac082882d1561) (w 0x281c36f4193908a 0x7cc48486ff0dee 0x64c115892703e2 0x2406282c3005e)) (q (w 0x7c1d9889d186e 0x3ac47f808c805f 0x208442983a91396 0x2274017885f1092) (w 0xecc00f8009018a 0x3542bc8b38805f 0x314484803510aa 0x3544f6408d8c16))) (q (q (w 0xf320cac1f30af2 0x139c40e88bf01a2 0x3ec43241af9862 0x17b40468195035e) (w 0x34445f875a811b 0x23434982de81f7 0x2406282c3005e 0x227447f84b2805f)) (q (w 0x7c4115408d8212 0xb0c2be819311c6 0x2341da819395e6 0x7c00480c5186e) (w 0x1041b941c5805e 0x238c466891d0732 0x3542be80c507a2 0xbc0e2860b076a))))) (q (q (q (w 0xbca017c01f0012 0xbc3048211186e 0xbe00482c301b2 0x144380812111fd) (w 0x139c61580fa8243 0x99c51587d681f7 0xc5407d86ff0412 0x207207dc2c3106a)) (q (w 0x139c07d884d1856 0x15c028803d0242 0xe041e140fb80ba 0x214c42e85630752) (w 0x48642f88491042 0x114004841501f6 0xbc02e83b3113a 0x3ee00480c5003e))) (q (w 0x7162f6805d0329 0xd40d788e50dfd 0x1140e28121186a 0x314305805d00a2) (w 0xd6017800901f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,76775054551665720322891903),(7,102815948365981),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,9371954915070881226905),(23,628941246887245566040582643777),(24,1044961022799298693),(26,5152301559453263745307286094995521),(41,8560248627436069265541),(44,905319193217540233),(45,1044945626281050257),(47,900803498022609028),(51,22838394147670992534588661047346903572227323732101),(55,1139539363417579677),(58,1824000733125787664),(62,139105000063069),(65,968378385771675801),(66,9076622340864584392851),(67,95668115996806),(70,5152341173534668555011465852166290),(80,8560190061397178253444),(81,127557375934609),(82,105015240040582),(91,139103590695093),(94,117658147291287),(114,139105066270805),(115,954862087989035154),(116,76775054659769703767187609),(135,55313042188794999373226054),(136,119988322805685196995837956),(139,837725059920863261),(148,7969961814379738636420),(150,1008905833206194272),(154,222849155601905811259270512644),(156,9224214310602354712733),(157,1126004372997906579),(159,120409074008211),(166,486445391383437348),(168,8412670159699074383969),(170,53332488216599),(180,572024229395415071),(181,54429986775078),(182,139653010940059),(183,1107986125593821343),(186,67102393593621030745907350),(190,53332018634781),(195,436900845800628241),(197,119686534126683053747322905),(201,40878142395807884337775422820018356358),(202,8449626715836416172185),(204,869290396399902854),(205,1013405584475758726),(207,118211795673241),(211,42208120937321059761590064915854639254),(227,3837377677628094717997),(229,628947897418140034792131305635),(243,139104060407995),(251,9076798001594171441305),(254,70126110063690805182267524),(266,1035927981531652258),(282,737829794609565677363315097612),(283,1351733),(284,436884901942714397),(287,9334908288042517422237),(290,53330676416541),(295,9334975835989278490781),(301,102816619552918),(302,1144042962843959422),(303,3837377684774920298501),(304,2150158270771006118245676060352542),(307,74355837812839861101658246),(309,25390246441303525124358148),(319,9408965512754617630815),(321,9371972910221762240575),(322,8412580045369557647398),(331,74356059173768195860537478),(334,106115624181920),(338,1040457420286083208),(342,106114751643782),(381,104465886920854),(385,572010485097168925),(409,193137991266184148706750873616),(410,311984466277949306299178270736),(413,127006143783075),(414,869299743725060230),(420,1031445275377049801),(421,12550840493),(436,89070240825411),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(444,1022406185653944452),(449,792724803009552434),(454,11953868503918762827780),(455,11953940561512800755716),(457,495453140528439366),(459,972888033719361672),(462,1053968221517553861),(463,71335183677961896250147016),(464,68916889258320926755881160),(465,1026937276696404100),(466,1026937276964839556),(469,179226167279687),(470,179227241021511),(472,14362935495),(473,15436677319),(474,15436792007),(485,8449581680390435315910),(494,14942340130748496445506),(495,572010484829167638),(496,923326993851793540),(498,7010587004609114628248),(499,463922444504809545),(500,986377388634980484),(501,1058434982672908420),(503,128657491853447),(505,53332622811168),(514,9371846778646071795783),(515,328801810091548694),(520,104465885880343),(521,968378386040152217),(522,15369429173),(523,55531042127945),(528,1513254010118275088),(529,1513262256791060496),(530,1765453937969971216),(534,1008921229187940496),(535,864790645331607616),(537,29017724934956364115181584),(542,14942268070955837972498),(548,9224480046622621188243),(549,963886882651070610),(567,999917878962077846),(570,127558718357677),(595,9076793500193768792262),(596,5071211538142560840257239671783586),(597,1805986334616305680),(599,9076816020391130185906),(619,9372085521654668328988),(633,12913153249393756520478),(634,12913288357382577635358),(635,9076811514592278274246),(639,1144037465621479582),(640,1144037465621446814),(657,129208119943341),(659,69822948237350),(660,1053968771944571042),(682,8781695141208057897161),(683,40878446636900676106797467525312462980),(684,1071984270166769830),(686,1071983719337238694),(690,486445391383535689),(705,1148553157460549782),(706,549500184615862322),(710,1067482317055287474),(711,8707921676260649337003),(713,125907034874022),(718,138554371776730),(720,42207978913407579235229093628992741542),(726,130307496640556),(729,9076843046387409870887),(730,9335119980317432512564),(732,8560320691627646886052),(738,1648378493627318318),(739,1648386740300103726),(740,74357461333496025029214354),(783,140204578537530),(784,9408947493956786774206),(785,9408947487359112798391),(786,990910679573217413),(788,5152356035463125016166069095678084),(790,139105067114622),(795,436900844190040081),(803,77078282373961882101276822),(815,30225580658762185879732228),(816,14352044320389790793794),(817,1769950939722170372),(819,1787965338231652356),(820,1805979736741134340),(821,14794766178158820032578),(822,1783468336479453200),(823,1842008533760098308),(824,1842015131635269648),(827,3252489),(828,3350793),(829,193141617416327579002919297028),(830,3219725),(831,1751943139087859728),(832,47832447057945),(833,172883715272957970601425180759861584084996),(834,1148548761762881719),(835,14647120165776485146642),(836,23576710020813959689478148),(838,3252503),(840,3350807),(841,1008905833407463520),(843,237708063293524588113074257936),(844,35738087776304),(846,3252517),(847,3350821),(849,3252519),(850,3285287),(852,3350823),(853,3219755),(856,119988322805685196995969042),(857,3350833),(858,8523395679932774949014),(859,89070240825423),(861,3252549),(862,9371761230047716982910),(864,3252551),(866,9408947490659057287351),(867,33551602663466231138893870),(868,14610298737421724516418),(869,16979574880),(870,3187055),(871,15053020595190753755202),(875,3219805),(876,14499618272979467206722),(877,572010483352526877),(879,900808995714924616),(884,774708206148550700),(888,1144003375592931454),(891,1026909785281298532),(894,729668911339962396),(895,1035916984536039526),(896,963859390498111574),(898,954852191243370580),(902,139100703686714),(905,126456052408487),(909,810737003167514676),(923,729666712316706840),(940,864780198695960640),(942,1135009369202106431),(943,69823362154000124820070464),(956,819744202422255670),(959,69823350923296),(970,138549337931908),(973,1139548159442976812),(984,1053962173800874068),(985,9408740302525538148403),(995,837758600931737658),(998,8191345281056015605917),(1007,581859022173104443716360454160),(1010,8449622213886928822429),(1018,1139532766214004890),(1019,9076838541684915880082),(1020,8080516166485946712196),(1021,34088551882774),(1023,12819243073),(1025,135802438246554),(1027,436896996301971481),(1029,1787965339506991108),(1033,986391134744920196),(1035,619044377030187124733630783666),(1037,75564763632451740893315206),(1046,9076622340864248823952),(1048,6383321136662450339974),(1050,74355948493304302486552710),(1052,1148522920622030982),(1054,842273747243393177),(1056,8043699254927503499411),(1058,11879563398),(1080,292766415063326745),(1081,8449599696438547857609),(1082,32946327961800136819097604),(1083,436893149487693853),(1084,423386197889835030),(1085,436896996973273119),(1086,5010225645840593347850853730533508),(1087,127005875372168),(1089,12148162733),(1090,2877912777172151681040),(1091,3837386685926861209608),(1092,262470492037476332791580999684),(1093,3691421732),(1094,450613),(1095,3959857188),(1096,7084364959956171677760),(1097,53330676531229),(1099,8707655931444088512657),(1100,53330676531225),(1101,483381),(1102,628947897159993720095179727001),(1103,67103352950441143751065734),(1104,55528894382125),(1105,986392784549593245),(1106,11073396786),(1107,129757876101283),(1108,12550840484),(1109,9076798002144061595846),(1110,1139548160517644445),(1111,9076798002144061595798),(1112,35737349365785),(1113,572010485164728352),(1114,100065961246871),(1115,1108016365720871078),(1116,391847256133091353),(1117,9335160511064274591922),(1118,436900847075991581),(1119,436900846606229533),(1120,9076770979996407218326),(1121,69823350890544),(1122,9076761955202818662552),(1123,262470492037476332792386404368),(1124,572024229194063927),(1125,1004422574141300882),(1126,1031434827734499481),(1127,900819442350571592),(1128,8449631219982644854916),(1129,954858789118541908),(1130,56631627382820),(1131,8560302678878136615048),(1132,53332018757661),(1133,11878793260),(1134,869294245496012936),(1135,55531042054180),(1136,5839167556),(1138,1482915),(1139,129208187396292),(1140,1044941228704391304),(1141,106115154436246),(1142,64986884071755370049175686),(1143,104465886896278),(1144,1139515171880214682),(1145,12282405028),(1146,34088551882790),(1147,75564763632451740893233169),(1149,574469467638996418572978274436),(1150,824255499839234184),(1151,135252212474006),(1152,8560320698775009566884),(1153,8412580045369423429668),(1154,1044941228570157192),(1155,8191345281055680061597),(1156,963869837133758550),(1157,8523368657784919367830),(1158,128105184821300),(1160,1148518522240098454),(1161,127555496943752),(1162,139103590695076),(1163,12148121763),(1165,139103724937412),(1166,1044961019913592968),(1167,8634058123377103831192),(1168,15369347208),(1169,193138595360105026403212443664),(1170,1107991623756079254),(1171,127555161317512),(1172,6174711859),(1173,15053110669932885622814),(1174,572024229395619902),(1175,16845856894),(1177,1148524020133937302),(1178,1126002723462176941),(1179,436884899660742664),(1180,8523395679382683590806),(1181,968378385771675798),(1182,9335106465120168443968),(1183,9076770979992178516051),(1185,69822948237334),(1186,69825297104947),(1187,571991241496346666),(1188,5704810549),(1189,51682885672982),(1190,499958389490360388),(1191,35738288791561),(1192,58337164622344032837402711),(1193,212945636025510547506212257796),(1194,59380540940324),(1196,10133700633),(1197,990912329042010308),(1199,1044961022799683717),(1200,1040457422299799716),(1201,8449599696438547857613),(1203,193138595729071435273348448260),(1204,12752183431),(1205,1040457422434017446),(1206,9076766458802244731033),(1207,8560320698774203957381),(1208,112711553024157),(1209,135252682399907),(1210,6494001601654664929431),(1211,1108004270019068039),(1212,50583239565348),(1213,129757876101284),(1214,8191322751510859112615),(1216,55531511914569),(1218,468429892288544804),(1219,454916894383218717),(1220,53330676228118),(1221,436901396898586646),(1222,7969961829224420925593),(1223,1582191373794443236556237485244420),(1224,50583374045252),(1225,35738288889881),(1226,8255144021),(1227,118209782268051),(1228,9224480048271284650147),(1229,15369412786),(1230,6174728277),(1231,70126220906306276448305305),(1232,16577372324),(1233,1130507972357013670),(1234,17114284090),(1235,35738087776288),(1236,968391031162069145),(1237,30240126844950),(1238,139104999932013),(1239,9194176537),(1240,6174711861),(1241,1053965472738410592),(1242,83018967040070),(1243,1044945626281066649),(1244,1751936541212688388),(1245,53332421566534),(1246,8560149538347186053256),(1247,1044945626281066641),(1248,13490241681),(1249,486445391383273517),(1250,1062977070778040453),(1251,837765198806908986),(1252,9076798002144061571095),(1253,47834460635158),(1254,1126004372998119578),(1255,1062978720246833316),(1256,129208187396260),(1257,7674638256168789745804),(1258,463918596079820822),(1259,7969961814378463568008),(1261,1107989974220161199),(1262,8560262142083443769353),(1263,1044931882184147077),(1265,7969885235041178214486),(1266,29319919527919614859747397),(1267,314468810017979606455774724112),(1268,1044961020786090148),(1269,3286111874179291240596150509764612),(1270,70126147164364328548991108),(1271,1058450378587562157),(1272,8191327264457341984921),(1274,55529028624429),(1275,109413689352324),(1276,1126004372998037667),(1277,105565599039541),(1278,9076766462650871070867),(1279,486445941139071012),(1280,8449410519962276364451),(1281,1256547180077105168),(1282,423386199433338905),(1284,2251600032976984778332598683672619),(1286,1053962173263855674),(1287,609138438938069845619039060134),(1288,1139541013557887020),(1289,1135006623913361540),(1290,33551602663459632055566352),(1291,1053962173263904832),(1292,1053962173263806516),(1293,6174711827),(1294,855784545118765200),(1295,314468810091802611547631894544),(1296,468429892288585764),(1297,463926291855884326),(1298,3763460089245669244944),(1299,314468810091802614296880889902),(1300,123314344747336099095494722),(1302,53332018872349),(1303,32039744327098153717481476),(1304,9335106465118087782454),(1305,1008892082800304153),(1306,9076761955202617360536),(1307,10133643272),(1308,572010484829003835),(1309,14610393306415957008400),(1310,688333048816540436867087261714),(1311,571992890763616281),(1312,69825498406943),(1313,6510305365),(1315,212949262803023434589264822288),(1316,1652863947285708816),(1317,8523825231),(1318,69827175915551),(1319,2028451433748555577857617632034820),(1320,25692736069540179337207812),(1321,688333048816540419273290604562),(1322,52231164649497),(1323,1139548160047939757),(1324,16979574848),(1325,16979329103),(1326,696387),(1327,1328598176239861764),(1328,2150173130585465960775638837641244),(1329,5704925261),(1330,6510207008),(1331,75566940325728392431321220),(1332,5704917069),(1333,99516675235864),(1334,34636764012569),(1335,102266729373754),(1337,970583378695953346030840692752),(1338,53330676416537),(1339,1107989974220161047),(1340,1108012517295579315),(1341,1139548708125802560),(1342,19949268479188367631859716),(1343,138554170360012),(1344,1031449119036588164),(1345,1148542164492017842),(1346,6174711875),(1347,819754649997312054),(1348,6510313551),(1349,1008905833205727260),(1350,13466600604851732316226),(1351,572024230267805751),(1352,125906229543085),(1353,9408947465916823945366),(1354,1071983718397567139),(1355,3837386685926659637270),(1356,486447590608248900),(1357,99516675235924),(1358,5704810515),(1359,572010484828954679),(1360,3984965149814021595204),(1362,572024230268117079),(1363,572024229194113079),(1364,77078097811945552831226054),(1365,1769950941131726852),(1366,980480551153514194351503556624),(1367,887309743919513732),(1368,7969817686545936883848),(1369,68614657803417266240544902),(1370,1107986125795147926),(1371,69826370846771),(1372,8560302670631463493768),(1373,21103563479053288078062407182604320830),(1374,21103725760616665366375855197088481352),(1375,138550948388987),(1376,128654404575399),(1377,55528894382085),(1378,53330676531231),(1379,53330676473887),(1380,65289927305007552445276183),(1382,53328260309014),(1383,486445941139349577),(1384,4058752127208774099017),(1386,423386197889835033),(1387,9335160516013486391474),(1388,4058752127208035762198),(1390,314473947325474125028840947728),(1391,990910679707459780),(1392,572008833883758630),(1393,51682885673030),(1394,74356907868128918665347224),(1395,76473192175779618567659616),(1396,9335115478367811109028),(1400,15570616453),(1401,609135718301478805002182140038),(1402,2576128490155799620174094575067152),(1403,486445941139087396),(1404,23576488691419069599055876),(1405,262472608284899501994368417808),(1406,53330676391953),(1407,2150175605558407404426254113759280),(1408,123616244075262640916799518),(1409,47833453846550),(1410,99517815881786),(1412,29140413898787),(1413,8560226109437932765329),(1415,53332622319625),(1416,1108014716520554662),(1417,129208120172745),(1418,139104999809181),(1420,119989614136321549866778628),(1421,468429891147571236),(1423,1044945626281050265),(1424,55531042054197),(1425,1040435979809603750),(1426,127006345191602),(1427,468430992672432175),(1428,90716957892709),(1429,2555776747748960717204518735167497),(1430,16845996219),(1431,75565981279679744934830142),(1433,75566940564456010818404535),(1434,972865490711134341),(1435,127005875265686),(1437,544758907139085341769740632196),(1438,2048733843352207351870953382608905),(1439,1144013822228578430),(1440,1031448573777617077),(1442,1044961019443609733),(1443,125907571703941),(1444,572024229798092847),(1445,1031438677367636101),(1447,127554959843461),(1448,9076843046384524746928),(1449,140200014921903),(1450,135252212596871),(1451,116561924391109),(1452,572010484829044798),(1453,262473817026211141840735059986),(1454,463926292795432998),(1456,436899746289295377),(1457,999917328065290387),(1458,1108016365787996323),(1460,135252481073327),(1461,69827176415279),(1462,9335110973118714773668),(1463,1107991623756079270),(1464,127008962560183),(1465,1112518865903722660),(1466,463926292661215268),(1467,119687235161515096971542558),(1469,12953567392),(1470,6778429485),(1471,59380406591561),(1472,12953501750),(1473,14160724053),(1474,9334975834339407011985),(1475,140203236311206),(1477,65289041663107793333305477),(1479,127558852468869),(1480,9408947463717465038992),(1481,9076843046385531412643),(1482,9335083949869669654692),(1483,1040432129840840838),(1485,76473192162267170082062360),(1487,74357461171357093333246086),(1488,127006345191574),(1489,9076843046387611787414),(1490,1044961022799282309),(1494,76473782273356817750368308),(1495,75566940483364826897465478),(1496,8191345281055881388189),(1498,963859391236481110),(1499,138549338022041),(1501,123157785346101),(1502,9297861628024106688577),(1503,436900847075991583),(1504,414377900465790981),(1505,747687708701294726),(1506,5152341173534742342002605238239382),(1507,139104999932077),(1509,572010483352559645),(1512,84022336950295508084260887),(1513,963840145755758654),(1514,572010484829167686),(1516,69825498456095),(1518,434195),(1519,14610172622886114959389),(1520,8523301086194496446517),(1521,48967251736141598829322302),(1527,6641557535997004234804),(1528,54709870785287513069592638),(1530,9298122900026627465238),(1531,864790645130338368),(1534,35737148063761),(1536,139104798605485),(1538,783714856385847430),(1540,139105000005852),(1541,628943363688170165234767929497),(1542,21103482312272440646536698535075889168),(1543,117656267792451),(1544,436901396898914366),(1548,110512731111560),(1551,21103969142102153035277333898054844432),(1552,139103590645947),(1555,14831755346),(1556,64987585048016421076328506),(1557,6752080344761529720905),(1559,69825297104949),(1560,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40404381cb0aad 0x20d455a816f04ce 0xd43048c0b0422 0xf4028805701b2) (w 0x24161801f005e 0x30ac0c987e0805f 0x2341da87e909ce 0xbc3f787eb0e1e)) (q (w 0xd600f8009018a 0xd430588910fd1 0xd601787eb0012 0x30c43f4860b1139) (w 0xd402e87e10766 0xbc3f5801f0fde 0xd4605875e806b 0xbc3f58009003e))) (q (q (w 0x223a004c00901b2 0x2df4434402f839a 0x1f6c41e878b1812 0x394067889b0de2) (w 0x30c4ce84b710de 0x5f43b680e910b6 0xd6004801f10c6 0x232074c0d10f51)) (q (w 0x267442d408d8c16 0x3a43b684c1011a 0x1ea400f80c510c6 0x244288009006a) (w 0xd60eb8b1a803f 0x23ba046c0d3003d 0xb6437885e7136a 0xd7418a80c701ae)))) (q (q (q (w 0xecc4d4885b0752 0x3643d481891052 0x73447e40e990da 0x31c06b82dd0de2) (w 0x3a402e8363051a 0x2343b688630312 0x1fcc00f80d90f52 0x1441c140e98012)) (q (w 0xbf408086f1055e 0xd7418a8ba112e6 0x18241088363051a 0x2343b6818901d2) (w 0x3643d487f310c6 0x1eaa004c009003e 0x198a00fc323063a 0x2852046ca851436))) (q (q (w 0x2a9c3208611081e 0x11dc26f8aa681d3 0x2a1c58283750c2a 0xb1c16485fd0be2) (w 0x1afc25f86d881f7 0xeb430886131576 0x2f4c5ea892d0816 0x1a8c103412188c2)) (q (w 0x5ac364863d04ee 0x12e42ee85150a2e 0x14cc4c0853107f6 0x25c31b416b8702) (w 0x6be16288ba8327 0x234346800101f9 0x2d840aa84250cda 0x71661087f0811b))))) (q (q (q (q (w 0x2f1a0b5c8d502d5 0x5fc58041cb8c3a 0x8f630e87d283bf 0x166a143c4cd15cd) (w 0x23541c3828b951a 0x16f4507429592aa 0x17844a2863d09be 0x181c17782eb03fe)) (q (w 0x2aac2f38bc085e7 0x2d84046842505d6 0x1ad407582f2811b 0x272417542f3875e) (w 0x2d6a17cc2af0bfa 0x27fc31e85310b02 0x17842f282bb057a 0xfc40ef86ce8707))) (q (q (w 0x12dc284850b089e 0x184c1748c0904ee 0x190430785df0c22 0xf36191863f128a) (w 0x2af217cc5f105f1 0xd8224dc6110c66 0x13b60c884b38522 0x18f460f85bf052a)) (q (w 0x23541c083870936 0xa56289856309c6 0xc8c320840f0799 0x126e04d8884879b) (w 0x9b41388ab705d1 0x126e275849b0a37 0x28420e2c4b70389 0xb4c22445338b3e)))) (q (q (q (w 0x10c421a80fc8893 0xa2e1fa828a8aaf 0x1b1c37d841d0ce1 0x9dc2a4841d8b8a) (w 0x21ec23286410a1a 0x177c308861305d2 0x139c1918aa70bc2 0x149416888ba8c1f)) (q (w 0x1996564863e8c6f 0x18fa34dc59f1365 0x26c425f850515ba 0xd6c1ae828f0522) (w 0x7943bc46ad97b2 0x168c2bc8915138a 0x168e6048a310a3e 0x1abe3318afd0849))) (q (q (w 0x4ec2d18b7d0505 0x1eac30e86ad062a 0x1ebc0be87511136 0x1de2141c7ad0f6a) (w 0x1e3447280d5018a 0xa0e00482830b47 0x3c06180cf0ef1 0x5f43a8889b0f56)) (q (w 0x220c06a8a868d6b 0xa0c3b886b50f1a 0x2dca141c0090f72 0x15a40b546b583de) (w 0x1afe446828282d7 0x190237dc57915d1 0x2452206c40f081a 0x184451447198a3e)))))) (q (q (q (q (q (w 0x1cc038815514e6 0x19a4331868f01fa 0x30c38d46698cde 0x7cc0fa81e50e47) (w 0x18746138c088e7b 0x1d6c16f878e8eb7 0xbac15785e70e7a 0x12aa3adc3231286)) (q (w 0x155c31e868f04ee 0x1d7e20684510bbe 0x2d841b082910ef5 0x24a417447698322) (w 0xc8c0aa87690ebe 0x186c16f85b482ab 0x12dc60486fb0bee 0x44c3ad873d02aa))) (q (q (w 0x16d6449874e82ab 0x5542da88e517e1 0x15a41c141558646 0x2bfa1c1c7970f46) (w 0x14b44a684bf049a 0xe0c2b4808d0702 0x1e4c3b787970f46 0x138c15d85e5081a)) (q (w 0x18f413b894509d6 0xc8c17782eb0bc2 0x19a21c1c11301a2 0x5ac0e881d9153a) (w 0x1dbc3cb87a30702 0xe0c068840d0f26 0xe0e23083230226 0x31422884c10df9)))) (q (q (q (w 0x19a606a85e711ca 0x3ea39ec32305d6 0x2f8a07dc2df01aa 0x239407d81f1018a) (w 0xe0c2da873d01d6 0x556191800902aa 0xe0e14186bf0902 0x19044a2854905d1)) (q (w 0xc8c273812117aa 0x34444987628243 0xedc19181210f3e 0xa0c35f83830916) (w 0x137438c8a188707 0x16dc0f786fb099e 0x1bee00787228b6b 0x28a41e3894f0ce1))) (q (q (w 0x9dc4a6808d144e 0x2904553863d0366 0xc8c20686150a4e 0x1bea046c5690702) (w 0x5ac046878f019e 0x44c2da87a30702 0xa0c191840d0706 0x1afc3cb879308c2)) (q (w 0x126c287408d8902 0x62426088bf06c2 0x91c35f808d0e9e 0xa0c191840d0706) (w 0x7ac09180fa811b 0x2361c18009011a 0x1e7c068891717e1 0x23424583b70242))))) (q (q (q (q (w 0xe0c14183230d7e 0x48e4728bf6811b 0x1afc046816b8f22 0x31406a8704811b) (w 0x126e3ce838391ca 0x143a046c6bf011a 0x1bee0c883610136 0x77c1b081930525)) (q (w 0xa4e2068a290d66 0x6441d4827701d1 0x48443d8bd50c82 0xc8c20684e70c1e) (w 0xa3c50180fc81d3 0x4861ad8ac70522 0xbaa307c4eb177d 0x24a4359c2e90ebe))) (q (q (w 0x1dbc27681130c1e 0x30441e647198646 0xbcc3d243cd8646 0x251460f84df05e7) (w 0x1c8e3c983230bc2 0x1dbc3cc83230241 0x80c606412188c2 0x15d44cf473d8a26)) (q (w 0x114c1bd873d0f4a 0xbac090843501ee 0xf343d1872305d2 0x44c0aa8719097e) (w 0x1dbc27687990f26 0x3a457040f78646 0x1aca074c32309ce 0x48619186fb0c1e)))) (q (q (q (w 0x24fc2f441559252 0xf363088515154e 0x1ce03984eb0525 0xa4e32082770525) (w 0xa4c26f829505e5 0x77422983810f2e 0x3f42ab80050002 0x28a4348869f00e6)) (q (w 0xba417580eb079a 0x1e7c3cc87930646 0x460889448003 0x30043a785b50f46) (w 0x91c0aa84b70982 0x1e4c074879f01ee 0xc8c04681130d7e 0x34433440018506))) (q (q (w 0x1d8c0f880fa80e7 0x31447280d10dfa 0x11845e980e8811b 0x48407584c1011a) (w 0xc8c089807305d6 0x614180010012 0xe4a039c1b3040d 0x16fc2c5408d8ac6)) (q (w 0x435f816a81d3 0xe0c446879c8003 0x1e52000c2830002 0x1f6207bc0c3001e) (w 0x1ab43c440fb9136 0x3f61918811107e 0x3f407d80cf01ed 0x3443d340f78ed6))))))) (q (q (q (q (q (q (w 0x1efc07b876b01fb 0x22340b540f78fe2 0x2407b87bf0db6 0x6000884f0002) (w 0x12ac34a81370291 0x1dc207bc50f0136 0x30245e387bd16fa 0x187418180f7096e)) (q (w 0x226c1938325003e 0x1ed45ee835d06c6 0x406987510312 0x2090c88d0012) (w 0x3643a7415581a6 0x1b6c000812102aa 0x48609080090b46 0x4840aac88d0f7d))) (q (q (w 0x48609087a70012 0x2394141c1f10f29 0x406c81208527 0x444687ac8003) (w 0x48c00087910012 0x239409640018002 0x4b628f8b6c8243 0x24000888d0f75)) (q (w 0x48609087a085e7 0x1a5a000c00105e6 0xd7404b8271149a 0xe4e0e786ae85e7) (w 0x4004888d0f81 0xf3606b88d08013 0x13b647280c50d79 0x600080090f52)))) (q (q (q (w 0x26563826115fd 0xdbc1b584530ff9 0x184c271863e84c3 0x16ec033889686df) (w 0x4ec18787b10e0a 0x24d4469800f13de 0x19e165861d0272 0x2c3a2abcbc70e55)) (q (w 0x1a2c026807114a6 0x114c1c586630cea 0x179c15a82b7082e 0x14345ea8a3c80e3) (w 0x1ae41c783bd0776 0x9433189b90d16 0x179c15a82b708a6 0x12dc30e8556882f))) (q (q (w 0x248c16e45578002 0xc4409e80670f02 0x26c20c87b90596 0xc541918325051a) (w 0x226430e83630a1e 0x26c439f87cf031e 0x984544889b17b2 0xc9407b40678002)) (q (w 0x22645ee83630606 0x26c439f8761031e 0x2f64544889b00ce 0x75c2ab40678002) (w 0x1874604874505ba 0x12dc000889b0e62 0xc8c03884168aaf 0x47c44c82d91312))))) (q (q (q (q (w 0x12fc2ab8417831e 0x24c0118af88aaf 0x168e19282dd023e 0x20ac0c7889906c6) (w 0x2f6403385570e7e 0x1e12033c00104c2 0x25140eb8a3b11ee 0x131c604849510ba)) (q (w 0x187438f88330286 0x28ea130c6e1096e 0xd741b1811f0126 0xac40582611466) (w 0x179c3dd8a6308a6 0xb6444682dd1362 0x2014424889b0fa6 0x403387431066))) (q (q (w 0x105c25f89b080cf 0x443087491022 0x19e033884f00ce 0x1152130c5bb0c5d) (w 0x8ec1314417870e 0x1a1c2f4423b8b4e 0x2c3c08e44c79016 0x47c03887ec8aaf)) (q (w 0x1ac3ac40718232 0x13433c86d480d7 0x25453483bd0842 0x13622a850f023e) (w 0x1f0c28281c500e1 0xb6444d888d128a 0x1f9c39987dd1362 0x1c603380010fd6)))) (q (q (q (w 0x153204ac5bd0bb5 0x1ac13445a784ea 0x1dd446d85b113f2 0x4ec0e287ed03ae) (w 0x18744d884c10eaa 0xb740e68071062a 0x27ec03387eb0fce 0x19e03387f100ce)) (q (w 0x6240d88a6b0e51 0x29a41c4850f149e 0x1d1c60f8b4906fa 0x1cd439d852b1236) (w 0x18fc22a837b0c1e 0x1cda035c4510bbe 0x1cba038c1e303e2 0x15740ff821105d2))) (q (q (w 0xa542de87390e8e 0x18fc31e87411302 0x179c2ef84310e8a 0x1cec37d845100d6) (w 0x2394535406b8e6a 0x1ac26081c58e52 0xb7c05c807080d7 0x1cbc39882c311e2)) (q (w 0x1ac18a8323063a 0x4033872d0e86 0x1c646f87a280d7 0x12a214ac8990f41) (w 0x3024305806f162a 0x289c3d1879f0afe 0x142c287898109ce 0xb2c30e87930f42)))))) (q (q (q (q (q (w 0x12dc604807080df 0x1e343c7861d00de 0xc54191831d064a 0x1be3d0818f052a) (w 0x2862038c4cf0f99 0x1c630e8071162a 0x1c414ac59f0b1d 0x143c27384190f3e)) (q (w 0x4e4422857d0a16 0xdf638482cb0c3a 0x1874038859f0c5d 0x1541e94071896e) (w 0x14341d3871b0832 0x12342738bd5047e 0x5b41be80710f3e 0x187409d830f0622))) (q (q (w 0xc743c6878f0596 0x15f41ae83150646 0x63c000806f0f2e 0x15603387a100d6) (w 0x236408f80250099 0x1543a7806f8982 0x19c3d0806b031e 0x16a42bc85da80ab)) (q (w 0x4ee44c806a80e3 0xd8a11fc9af0449 0xc94193837d910a 0xd8a1c4c18f14ca) (w 0x63c28783890136 0x12a616188828713 0x47a2aeca7500d5 0xdf42ae858f8126)))) (q (q (q (w 0x63c192832714ca 0x26221bec13b00d6 0xc8c51d868d01fe 0xc9c50d850b09ce) (w 0x63c5fe818f14ca 0x3fe1be806b0276 0x962010c0210cf5 0xc3c317822d0b2a)) (q (w 0x1d4a12cc61d058a 0x47c010825914de 0x63c5328a750522 0xc94193831d062a) (w 0x3fc25f84c1096e 0x4ec035805506fa 0x182c53b81188043 0x4ee0b78bc281ff))) (q (q (w 0x2a2a12cca611329 0x8402a837d91ca 0xb7c05c86928abb 0xb141ae831511e2) (w 0x15740c08a3f0fa6 0x86010806b00aa 0x1e5202ac8990e91 0x3c064806b81b6)) (q (w 0x1f64260855d8ed6 0x1d2418e87890712 0xbfc07589888713 0x21f22dac2c30c16) (w 0xbfc12d89a1006e 0x2fd427380eb177a 0x1f6416185b510b2 0x91c3a487250f7e))))) (q (q (q (q (w 0xc54191831d0712 0x19c01087a700aa 0x18c41aa844d0002 0x22a4479801e80ab) (w 0x63c026401f839a 0x7e00f8054809b 0x712035c06b0ed5 0x18c4000801f1126)) (q (w 0x7e00f889906aa 0x4f440d8b851431 0x1320e2c61d0e12 0x13040a388d90052) (w 0x27bc0e24029831e 0x51e30e82cb0622 0xa64140857d0449 0x1e5c3448089010e))) (q (q (w 0x1e8c0e88a51175a 0x8c02684b71812 0x1dbc08c811f008a 0xa43a78139028e) (w 0xb2c188830f0262 0xc9c3c7878d0c3a 0xc5418e8323064a 0x1c243d38055039a)) (q (w 0x4396818f0f32 0x18c41aa844d00ce 0x7c3968899003e 0xd5422680670002) (w 0x16cc31e401f8c62 0x9c444240298a4e 0x840e688a8809b 0x1e8418e87d310c2)))) (q (q (q (w 0x18c41aa844d00ce 0x28cc1ae4021803e 0x1540a1837c80ab 0x1e8400087430042) (w 0x18c41aa844d00ce 0x7c4374401f803e 0x4da010c1eb03c6 0x154202ac4a3086a)) (q (w 0x30ac2b383a90c72 0xea431c8ad8826f 0x152a09ccc2b0ace 0x235a0a3c36d06e2) (w 0x18cc2a541c58afa 0x122402e81c483e3 0x8962a183b5104e 0x2fba12dc1850965))) (q (q (w 0x13c45e842818186 0xb8408785e91396 0x7c408742998862 0x1a94102410f8bba) (w 0x288c5a482b50d1e 0x10c417085e90532 0x4ba0f8c5130752 0x9f4422819b020e)) (q (w 0x17424482270456 0xed40e2427d8afa 0xdf606280208533 0x88a1c4caf10141) (w 0x16c04344a38412 0x88a02dc57d108a 0x15f4422805b041a 0x1546015880a8967)))))))) (q (q (q (q (q (q (q (w 0x16ce1b583710a59 0x1ae3b580c900d5 0x25b20c5c17b0315 0x177c12c45b58c16) (w 0x23ca12cc6110c26 0x104409b437d86fa 0x60408c41398272 0x18ce55582ea8823)) (q (w 0x19a616e855105b1 0x19e601f810d010d 0x2a1a345c0570441 0x16a42ce468d8586) (w 0x16b629585ac8b3b 0x160a347c6091725 0x181454945838c0a 0x188630186208d23))) (q (q (w 0xa02143c4d3050d 0xfc559428181a2 0x188e30286228d27 0x191a34fc5f114f1) (w 0x17c45a846478c0a 0x1ab63048b9e8d4b 0x99a357c0151061 0x15bc5d1426796aa)) (q (w 0x1ace3048b328adf 0xa2a35cc00b1715 0x2d5409d428b8812 0x1026207841c8277) (w 0x3da20ec36b0cd1 0xb1454840f784de 0x1af63028b908cd3 0x15ba133c2cb04cd)))) (q (q (q (w 0x7541c9456f8c12 0x31447286e88727 0x27b21a5c0d50696 0x6c53346bf974a) (w 0x30422546db8022 0x1bee55b88b88897 0x1c662548ac105f5 0x25a401b80b907d5)) (q (w 0x23c438c82df11ca 0x2e630e82c5061e 0x7262c881c90a51 0x25a4085803714cd) (w 0x24ec30582df11ca 0x182410883048b23 0x23cc0628292860b 0x33439b47198e92))) (q (q (w 0x43c0f8471f81c2 0x18e42a5410f8752 0x5d6082817483e3 0x1742098b250531) (w 0xec1b942998912 0x15c4de812e8077 0xd0c422819b010e 0xf34480419b868a)) (q (w 0x32c1b943cd8af6 0x2cea391c45f0c4a 0x2c0c45c473d8c4a 0x33407087948ea3) (w 0x185433289428eb7 0x32c06e801c8ccb 0x1d4607a87508ebf 0x14e23b4c6270bfd))))) (q (q (q (q (w 0x1b4421145ab8b56 0x22d425a477b8cfe 0xb4c1ba47b188ee 0x137c17c47b79176) (w 0x1ede31b87b685f3 0x2eba3ddc4e715a9 0x14f42f685f30a42 0x1ef61ca857b03e6)) (q (w 0x1a26049828f0d11 0xbac1018201131d 0xb0c041420185d2 0xc8c38c87be8407) (w 0x15a459288248f9b 0x71c3d347d78ac6 0xb2c3eb41c7904e 0x43e087886a8faf))) (q (q (w 0x1e9c2098b2510b2 0xc543eb82cb104e 0x1f3418e87490fb2 0xea40f88c2a8f9b) (w 0x2c94423884d0a26 0x20743eb82cb0826 0xc543e6873f0f9e 0x219c19187bf063a)) (q (w 0x1f3602e891283e3 0x1f643ebc2cb0531 0xc8c3df831d062a 0x1cfa0f8c1f10e92) (w 0x18c41aa8001003e 0x20020f8c1f11003 0x7c60f8880b8caa 0x1fe405c81050281)))) (q (q (q (w 0x23c406288e501aa 0x1cda3fcc96901a2 0x1e9a407c0130016 0x15f40cd47198e32) (w 0x209c39284890532 0x66e16587191642 0x66c38c889b022d 0x66e3a4880110ce)) (q (w 0x2c9442c810f104d 0x43e16584130532 0x1e240fe857d038d 0x15c4e9806900ca) (w 0xd0c1a280870856 0x68c39282d5021e 0x21ac5f0882680cb 0xa3403285630ad2))) (q (q (w 0x200438c876b06b6 0x1960cd874903e2 0x1f6430a82f30c79 0x140c032840d06b6) (w 0x219c0cd81f11002 0x15941268b7480cb 0x1964058064821f 0x66e40086550e91)) (q (w 0x19440086550f7d 0x314493828280cb 0x8942be805d04fa 0xa34392810f104e) (w 0x10c455585e88347 0x14544a684f30716 0x18fc0d185c507b6 0x14b20d1c8110a06)))))) (q (q (q (q (q (w 0x177456e83870b32 0x71c0d1863c838f 0x1d421286e70df2 0x1e9c14781790956) (w 0x96c446835b06ba 0x22120d1c811081a 0xd740c281790a36 0x5e60d1840d06b6)) (q (w 0xebc1bd88e110b1 0x122402e81c51572 0x158c2b4886b104e 0x3f20bcc1790ac2) (w 0x20040bc876b111a 0x19603281f10336 0x3f63d283af0f3d 0x219a032c80b00c9))) (q (q (w 0x19603288010caa 0x213a0bcc57d0f99 0x19603288010caa 0x21aa0c2c1d505b9) (w 0x2c9442c88270272 0x1f6416584130fae 0xc7419183150f7e 0x293209cc19b1002)) (q (w 0x20fc281869704b2 0x25220d1c35d1022 0x68c5ef8719083a 0xd6c1ae8291051e) (w 0x68e41f81391002 0x1e9c14681f30455 0x17409c888d06b6 0x1efc0cd80650af2)))) (q (q (q (w 0x31454041c58346 0x22343d3819501aa 0x1940d187bf038a 0x25220cac7250336) (w 0x15e40f789e906f6 0x68c33487a68347 0x18f4526804c8347 0x25c0d187d90c2a)) (q (w 0x20fc3c4835b06ba 0x202c0328139032a 0x18fc52a804c8273 0x195400f404d8c7a) (w 0x964219863e832b 0x24c0878b3c8347 0x28ec0c58bfc838b 0x103452e81a2838f))) (q (q (w 0xafc11889468347 0x298c02a814883e3 0x7141c74225898a 0x7fc4708137004a) (w 0x24ec17d886b10b2 0x1a541128885164a 0x1efc51d84ab0d76 0xc8c19383250126)) (q (w 0x47c41f80eb062a 0x604208835d06c6 0x26844b94137832a 0x4dc3df806b03c6) (w 0xc541838195058a 0x154416e41378646 0x62c2c78362838b 0x252401581c515f2))))) (q (q (q (q (w 0x1e9c40882dd05b2 0x4dc0c5c195107e 0x68a09bc327064a 0x140c2ae8789051e) (w 0x5ec1ad8097003e 0x65409b835d0302 0xa3c12c804c838b 0x5ec0e288110316)) (q (w 0xd6c1ae80970302 0x20fc00f8503026e 0x6543ae404d832a 0x9c40d14137809a) (w 0x140c3ec86150c7a 0x25c0268195003e 0xd740bd818106b6 0x9c031404d826e))) (q (q (w 0x232a013c25704aa 0x63c53240638962 0x252a0bdc833026f 0x58c4a5418b94ee) (w 0x55c536419582be 0x68e165830482af 0x11ca0e2c64b10c1 0xe4424883b312b2)) (q (w 0x25ec29d85410bf2 0x44c0f985790b3a 0x192c433422587c6 0x89630182250463) (w 0x172c2908215047d 0x1884541828d0b9a 0x274418a8a7f06c6 0xb140f9864b0af2)))) (q (q (q (w 0x63c22682250462 0xefc5674215838a 0x165c27a850d0842 0x231c44286e70da2) (w 0x290c04984ab0cfe 0x63c0268363023e 0x89425f8416844b 0xc8418f81c5042a)) (q (w 0x89632587a6842b 0x192c3df4215842a 0x8c452e82148463 0x216210ac651134a) (w 0x5ec10a42318c96 0x3fa0bdc2310ca2 0x7140c783150596 0x52207fc231134a))) (q (q (w 0x3fc0bd41c58982 0x194443040ff8ca2 0x15e4087886682f7 0xd8c1158827110a) (w 0xa4c044804f0966 0x19e44358795108a 0x25cc5a9810d0216 0x20fc392893b164a)) (q (w 0x216418a82c30c06 0xc5c0bd818f0f7e 0x1e9c07f83190636 0x3fe00c86da809f) (w 0x2182027c64b009d 0x19443df80f51312 0xb0c18a8a76821f 0x1944430818f0232))))))) (q (q (q (q (q (q (w 0x13c3d3810f0c0a 0x3fe1f780fe809f 0x1efa027c64b009d 0xb0c2c8410f862e) (w 0x1efc446804e842b 0x55c595811e8463 0xb641b182b304de 0x1944430818f04ab)) (q (w 0xb8441f804f009a 0x13412a404f8462 0x13e325804e8463 0xc12118c18f0461) (w 0x210c118425581d6 0x522118c04d009e 0x53c3b641498302 0x79c09884b70292))) (q (q (w 0x1f0418b87db11e2 0x13c026886f062a 0x53e26b862e8293 0x21bc07283150b21) (w 0x524161804d10b6 0x1f44d84149809e 0x134027886f01ca 0x13c02681490f52)) (q (w 0x16342d7825c80fb 0xc5c3ed82c51146 0x5263b683150f82 0x216c0728315042a) (w 0x13c026886f00fa 0x4c40e286ca80fb 0x1f0418b87db11e2 0x13c026886f062a)))) (q (q (q (w 0xc5403e82150302 0x13c437885b01ca 0x8c4365407d809a 0x134027886f111a) (w 0x13403e82158f52 0xfc43ef407d809e 0x97413784e10136 0xd8c4c8850b0a1e)) (q (w 0x63c25b84dd099e 0x2054421814f0c5e 0x1db40ca886f01ca 0x39603e804f009a) (w 0xb0c0648b3f05bd 0x21bc3b680e50292 0x1b2a072c04f009a 0x134218886f145a))) (q (q (w 0x854072807d009e 0x5ea027c04f009a 0x1f6027835d031e 0xbf2027c04f1131) (w 0x11c10040e5868e 0x13f43d841498092 0xacc3d5414f888a 0x192c03e417b8562)) (q (w 0x21bc02786ca80fb 0x2e2026c04d00fa 0xb2c1888591017a 0x1f60ed8b18809f) (w 0x53205ec4791551 0x794111414d83ae 0x8061088b86832b 0x11aa10ac39d0b55))))) (q (q (q (q (w 0x27f2118c0eb09be 0x17dc3244259859e 0x9f62d289ce84bb 0x213a010c0cd0041) (w 0xc5c45c4283809a 0x171a15fc2b90533 0x14b2179c40f1492 0x159c2a7431987ee)) (q (w 0x66400043258752 0x5843fd43878352 0xe3e29a85fe8717 0x23ca1c8c6170c5d) (w 0xc544e640218042 0x1844553863f0ee2 0xfcc26486e30cd6 0x4f448384df0a16))) (q (q (w 0x18bc29984930882 0x1ddc44d87730c3a 0x136c0a1818f0efa 0x15cc36243bf8f02) (w 0x82435744178c0a 0x19041378adc883b 0x3e4512442b8c76 0x10ba219c46708ca)) (q (w 0x8dc3c8442f819a 0x9cc31e442f885e 0x20e2139c32b0612 0xc2630282fd1382) (w 0xcae0f485211229 0x2da258c4cd1735 0x302225fc99b0bf6 0x140c31880670962)))) (q (q (q (w 0x17cc28f872d0cae 0x1d240e68915097e 0x131606f87288963 0x19b418681330ccd) (w 0x96c1af828f0492 0x1cc418e86151482 0x74426281891152 0x1cd425f874503b2)) (q (w 0x1d2440081cd0e76 0x12c43a241338a06 0x4ce099872d03ae 0xcb4185815d0c7d) (w 0x39630280e482bb 0x168212dc2cb1645 0x4cc16e432d8c12 0x3dc25b81cb0e56))) (q (q (w 0x2f641b183030e92 0x1cc40c48bdd1126 0x12c63a1873b1136 0x1654099856915ed) (w 0x3024317872b0e8a 0x1ce43a4861d0396 0x4ce3a1889b0e62 0x1ca409984db0e91)) (q (w 0x1cba099c19b0962 0x224c18a8323164a 0x12c60cd80df0e52 0x1d0c25882c70e3d) (w 0x4ce0cd81330e5a 0x66c18e88930989 0xb142588742897f 0x12c63a184bf0e62)))))) (q (q (q (q (q (w 0xc5419181a30e5d 0x1cc42358b5901d6 0xebc3a084e71136 0x1cb40998743074e) (w 0x139c23541a38962 0xc5412a8466897f 0x139c55286410bbe 0x15643a085fb0b7a)) (q (w 0x15d4108832d0ab6 0x1d0c0cd86310c12 0x1cba099c1a30266 0x12c43968133111a) (w 0x68e03387f28267 0x956024818d0239 0x1992196c615151d 0xddc22f44b18652))) (q (q (w 0x6c008801906e6 0x40c239445f87de 0x1a945924103888e 0x18542f444d78ae6) (w 0x13f400044e18566 0x13ce222846d09ee 0x168a27bc4cb123d 0x6044c98363064e)) (q (w 0x14ce325886a89fb 0xb34104868b0d79 0x1fe430e804e8a6b 0x239407086fe8aa3) (w 0xb144cd455d819a 0x15d632b886a8acb 0x163e16f85fb0d7d 0x4640ab815910f1)))) (q (q (q (w 0x120c1e540f181e2 0x18544644159884e 0x1686325886c8b23 0x143a299c53310d9) (w 0x195442f45a387f6 0x13409c85a08b4b 0x1fbc435855d109a 0x8c4b3455d8aea)) (q (w 0xd741b1815f0126 0xb740c78119023e 0x18c4000874702bf 0x140c41d880d0a66) (w 0x14ce2ae87a506aa 0x14ce29985750fdd 0x2d120cac2090329 0x12044eb455d80a2))) (q (q (w 0x168601582dc8aeb 0x49c47545ab9292 0x7bc5ca41278332 0x15d447581988c43) (w 0x1692332c05d0212 0x1ac416e45338a66 0x21aa2d2cbdd17be 0x16341f745338a66)) (q (w 0xfbe4568b151146 0x4e22c6c9690e15 0x19a63828139809a 0x740008899101d) (w 0x54009800b0eb2 0xc5419b87250caa 0x2044e386910b1a 0xfc020807f00ee))))) (q (q (q (q (w 0x1ffc17d458d8e16 0xf444781cd0442 0xfc55a87090b1a 0x2c3ac80410e16) (w 0x1c9233cc0150026 0x19e633c868b8cae 0x1fc345835112d1 0x163418386790c0a)) (q (w 0x1c221a8c70b0102 0x19e61a8858d911a 0x11bc38e469181b2 0x22fc26084df133a) (w 0xfc3ac82810dfa 0x1a44382801d0086 0xb5400a80130016 0x26744f1850a8d2f))) (q (q (w 0x1bf42608043007e 0x1a5c09781770342 0x1c1400e803d007e 0x54009800b0d22) (w 0x20d0c3510b1a 0x3d44c546918c96 0x6cc4f54697940a 0x2a6c384888b0046)) (q (w 0x179c21c82ed04ea 0x244282846710f2 0x1a5c08d81190dfa 0x4c07a880701e2) (w 0x2461a880150016 0x2cbc078c3151005 0xd442c889c70bd6 0x141603f80770102)))) (q (q (q (w 0x16542d4852d0e41 0xba42ee81e70a8a 0x251431f86410e4a 0x5b42c889c701e2) (w 0x180c1bd85330e4e 0x1dc4608adf0c0e 0x137c1a8808100fe 0x3c6021803f08de)) (q (w 0x1342a2c68b0e1d 0x2c00980f10e0a 0x1bc2078c4b7002a 0x193c37846978ca6) (w 0x3c4048871c8d63 0x203c0058013003a 0x1c92048c0150342 0x1afe37880f18c96))) (q (q (w 0x1b1600a800b0026 0x201c4ce8a9b0df9 0xd4400a800b0026 0x2b945c187048dcf) (w 0x2c01f80131182 0xd441708043002a 0x114425285048df3 0x2a6c393816d09fe)) (q (w 0x60c37c86fd0c06 0x1c7423784df0a16 0x10c01f86790dce 0x2c009801d00fe) (w 0x24400a81a1101e 0x2554015852c8123 0x5b60c685568057 0x16320c6c5d10c91))))))))) (q (q (q (q (q (q (q (q (w 0x113440386fd1536 0x4c00e8461091a 0x5440780910016 0x113454d41a186a2) (w 0x60c37e848d802a 0x14164468350894b 0x10401e82a91831 0x740c785578e1e)) (q (w 0x54407800b0026 0x24424684908ba3 0x4c00e81830dfa 0x174400a880f0016) (w 0x882246c5050e12 0x52429945058552 0xd9c11483150ae6 0x1c4438b811f0552))) (q (q (w 0x1c542468041007a 0x68438e809108f6 0x52600a8351101e 0x1dc0a480df0359) (w 0x180c0a7414980fe 0xc8c18b86f10c3e 0x10c00a800b0026 0x53e1f1835105c2)) (q (w 0xd720d6c1f30e41 0x4c0a48759029e 0x1c7424680150016 0x133439241498342) (w 0x116404841498292 0x16543178724829f 0x14cc0f9872112aa 0x11660e685eb0c0e)))) (q (q (q (w 0x3c623b80f109fd 0x1fc021803f08b2 0x53c0d0871d087e 0x10c01f80f0829f) (w 0x53c4d0843f00fe 0x3c60a481a10e3a 0xe4431785eb034d 0x52603f8043007e)) (q (w 0x180c401865706a5 0x137c44d8477138e 0x133426d850b0282 0x10c01f8149096e) (w 0xb84040807f00ee 0x540058013003a 0x68438e843f06a2 0x1c1c4fa87208283))) (q (q (w 0x1c940a085b10b52 0x3c4384848d06a2 0x13432b870e81e3 0x4c40780f10e0a) (w 0x1ac2078c0150016 0x50600a800b0026 0x155a078c0f10e49 0x2442268491009a)) (q (w 0x27aa0a4c015101e 0x11c024863d0b86 0x4c08c811f05c6 0xaec2f080150016) (w 0x14cc2528351057a 0x11ec23b87150c0e 0x13ac0a488d3087e 0x74021803f09be))))) (q (q (q (q (w 0x203c048800b0026 0x1c240d0871d002a 0x2041a880f10562 0x234a0a4c07f00ee) (w 0x9438a845308f6 0x1fc03b811b008e 0xb8c0b689eb0102 0x5245b5863f0662)) (q (w 0x2440058013003a 0x68438e8015101e 0xaf415d85e70bc2 0x4c35f835101e2) (w 0x364078c0150016 0x52634880f08237 0xf4282414f8e4a 0xb5c0e6814f0082))) (q (q (w 0xd4408d87090562 0x68600a82808237 0xf444581cd0a09 0x3c41a881a10082) (w 0x2c00980150dfa 0x6b201ec7250292 0x1c742408715130e 0x130404882df133a)) (q (w 0x3c408d8705007a 0x540058013003a 0x137c2c88140807b 0xd44021803f08ee) (w 0x1c7454f81408083 0x17f458287250082 0x2c00e803d0be2 0xd440a780150026)))) (q (q (q (w 0x1c9201ec3510b1a 0x4e436240418cb2 0x2c009868b0eb2 0x271a048c44d002a) (w 0xd4c30a872511e2 0xd441708355154e 0xfc237806309be 0x1c9c00980df0086)) (q (w 0x11e421f89770c06 0x20403f809111a6 0x1c3a01fc03d00ee 0xfe01e803f0082) (w 0xd4c1f784110df9 0x2c009861d0c9a 0xb84040807f002a 0x2c14392835506a2))) (q (q (w 0x3d415f89c70016 0x15141a8803f0e3a 0x20403f809111a6 0x1c0a005c03d00ee) (w 0x244469800b01b2 0x163403b808100fe 0x150c306400b86a2 0x562b585328027)) (q (w 0xeca01ec87f0a65 0x150c1da403f8a86 0x10e28e85328083 0x14ca031c5430a51) (w 0x156c29940778b96 0x2062ac853280ff 0x1c4a048c55f0a65 0x15c429940f18a86)))))) (q (q (q (q (q (w 0x5062b685328237 0x14ca0a4c6090a65 0x181c299414f8ae6 0x69e30085328343) (w 0x14ca0d6c2110a65 0xebc29942118a4a 0x84e10985328577 0x14ca105c20b0a65)) (q (w 0x242c299420f841e 0xd464b58532857b 0x14ca1a9c9610a65 0x2a5429943af914e) (w 0xed64bd85328767 0x14ca1f7cb110a65 0x155429944119626 0xcee19d853288b3))) (q (q (w 0x14ca237c9390a65 0x1724299448d8a46 0x12963fb85328923 0x14ca282c56f0a65) (w 0x1a3c299451d971e 0x149635985328a47 0x14ca294cba10a65 0x1a942994545972e)) (q (w 0x155e34f85328aab 0x14ca2acc8b70a65 0x2b5c299455b8d5a 0x15ae59b85328abf) (w 0x14ca152c2a50a65 0x2dc4299456d8c6e 0x15c659285328adf 0x14ca2b9cb650a65)))) (q (q (q (w 0xa42994305860a 0x16363db85328053 0x14ca100c2010a65 0x135c2994417882e) (w 0x4ce099853289af 0x72212dc25b0a65 0x10a458541c98a86 0x11fc5e244298afa)) (q (w 0x14ce305898d0212 0x1d6435b836902bd 0x150c32a801c8a87 0x188c44687788a87) (w 0x150e2a1871a8b93 0xafc38045cb8c9e 0xafe30286030ef2 0xafc36d88710d19))) (q (q (w 0x1d640268a9b0dfa 0xfa41f585cb0c9e 0x2c3e3861707c2 0x1214143845e857f) (w 0xb6438d445f8a06 0x1a322e8c0df0b97 0x1c0415780e30532 0x1cdc0268705017a)) (q (w 0xabc2e883750be2 0x1cdc3ac804d0e0a 0x2f458285ca817b 0x2f637882af0d2e) (w 0x28341bb83790b91 0x1c6c1f583e107d2 0x134382800b01be 0x1a0438042998e6e))))) (q (q (q (q (w 0x2ebc31186030ef2 0xa6437e80e30302 0xfa41f58a0d0c3e 0x1bc41bb837907c2) (w 0x1cdc0268705017a 0x2e43bc40bd8016 0x283418a832301d6 0x60451f835d0232)) (q (w 0xfa41f58a9b0dfa 0xd54026854307c2 0x1c0205cc7950016 0x1de400e86fd100e) (w 0x188c05e8a9b0c06 0xde415f8307035e 0x134378811306ee 0x2e41aa85430016))) (q (q (w 0x117c33440b98f2a 0x41f083e907d6 0xd5405c87370c62 0x181453340bd8016) (w 0x38e00587790d1a 0x142a0d7c47b08d9 0x1eb214cc4eb149a 0x2c15642bf9702)) (q (w 0x21e0058086855b 0x20e2183c00b11a1 0x2c05243778016 0xcf6005833c814b) (w 0xf8222fc00b113d 0x2c1f543e18016 0x13ae00588fa87d7 0xde21f4c00b07d1)))) (q (q (q (w 0x2c1b943798016 0x1726005881286e7 0x21122e5c00b14cd 0x2c55745d18016) (w 0x180600588ec8bd7 0x18a214bc00b052d 0x2c5d746078016 0x151600585448c13)) (q (w 0x156a0ccc00b0331 0x2c579455b8016 0x12ce00584b28c1b 0x16a30fc00b0e79) (w 0x2c1e6405b8016 0x188e0058722879b 0xea314c00b0f79 0x2c258403b8016))) (q (q (w 0xc2600583088963 0xe1a31bc00b1809 0x2c09343878016 0x2e0058664824f) (w 0x193621f81a10bfd 0x2124430801f0d95 0x196608282fa8c9f 0x1faa1b2c365055a)) (q (w 0x218432786658cae 0x135c02b833c8c9f 0xc040228a368cd3 0x6b40a48555007a) (w 0x155619d875e8603 0x68440181730a01 0x2ec4325875f0ada 0x11042cf8287027a))))))) (q (q (q (q (q (q (w 0x1f4a33cc5af0d36 0x21740eb8679111e 0x4ca33cc7850b52 0x192c431800109fa) (w 0x20cc33c868b8eca 0x1a2a33cc355100a 0xd54402883309b6 0x226c11e862e8d17)) (q (w 0x2eea11ec6790d16 0x20cc27e87650aaa 0x218c0008133100a 0xd54327823d0c96) (w 0x1874456423d90c2 0x22944b845558fa6 0x18643e989b30566 0x136c45681e70c36))) (q (q (w 0xc5442046798b62 0x7b40f08993003a 0x1334000823b0e86 0x79c325828709b2) (w 0xa8433c87651776 0x13f20f6c3550b62 0x1b2c3a188051066 0x8ec1aa86908477)) (q (w 0x16a44e1885c8477 0x226c2aa42878b2a 0x1e1411d8765050e 0x193c430823d03da) (w 0x81c0768a5e83db 0x199211dc5271286 0x4ba0f6c86103da 0x110c252423d8332)))) (q (q (q (w 0xa1e0a481ad0a4a 0x7606680e10039 0x1e82221c65710c1 0x13442481ed003a) (w 0x239422187eb0e86 0xaf200ec1ed0f42 0x53c040444388f6 0x16f40ff85490a4b)) (q (w 0x1d4437d82ef074e 0x482177c0f50646 0xed200ec01d03da 0xaec08141218b52) (w 0x155602185fe83db 0x13aa327c52106f1 0xf340f281f5018e 0x9e42e343cd80ba))) (q (q (w 0x270419e84d68ccb 0xec226bc1ad0552 0x806100854500ba 0x24233cc57b12dd) (w 0x15dc480468b8b7a 0x1a3e0a48b6e8d1b 0x2c7a042c2cf0109 0x4042c146918afa)) (q (w 0x68415d8ae48d37 0x19a6334803c8d3f 0x664106897511d5 0x2a940ea84c68d4b) (w 0x2b742df851905ba 0x1cac14888c70cda 0x9bc25b84c30396 0x224c1228bd901ee))))) (q (q (q (q (w 0x4cc0c4830317ba 0x226c3988749003e 0x7439a873b0e96 0x270c3a2401f8002) (w 0x18bc604872b0b2a 0x7c39484db0396 0x200444d87310c3a 0x43a4874b0266)) (q (w 0x63c532815e803f 0x154c31c850a81ef 0xf5c1ec82050992 0x3dc1b6800706e2) (w 0x71c21286a30dae 0xd8c13783230522 0x29940268bd91132 0x1341df4007831e))) (q (q (w 0x150a099c01d003e 0x9940df80dd0196 0x2834150806d049e 0x2f1c30c861b0c56) (w 0xb5400381330396 0x7c0c7877f0286 0x1e03384db003a 0xb2c2af88a301fd)) (q (w 0x10fc305861d162a 0x3dc60787c50f5e 0x1c44c83150646 0x7c0c780670efe) (w 0x3dc00e4007803a 0x1e00f8007102a 0x1c033c81101ed 0x7a003c01d003e)))) (q (q (q (w 0x291a07bc01d01ee 0x2b34230811f0126 0xc8c07b8757181e 0x22641b18bdd04de) (w 0x7c0c78a6517b2 0x57a003c007003a 0x63c5328007102a 0x5a2003c01d003e)) (q (w 0x2dac199401f82ae 0x254c273892d161e 0x178415a8023003e 0xb6408f82dd111a) (w 0x2f74566889b0306 0x1dd40eb87ec803f 0x1f0c30e81cb1812 0x136c16c82dd0566))) (q (q (w 0x1fcc3ee801f0eaa 0x7400087e30e66 0x1e00387f10346 0x152a014c3290051) (w 0x13da07bc40b081e 0x239c02083490fca 0x102099c39502b2 0x56424184d115be)) (q (w 0x1344158133072a 0x50e09c882a8267 0x210c0a1865b0fc5 0x15e424483cd0ca2) (w 0x56615489b68287 0x15e402e8237044d 0x1f8c329884282bf 0x740af873b026e)))))) (q (q (q (q (q (w 0x1a0afc8430ca2 0x1cec32b87e30266 0x564000413385aa 0x18c441f81330286) (w 0x159c0ff881902be 0x103c20580f70aa6 0x158c07b40018af2 0x292a000c001106e)) (q (w 0xf32000c0010bba 0x192c42140f7890e 0x641f80010267 0x50e421864b107d) (w 0x18c40038657107d 0x20fa0a1c5030286 0x1fa0a1c14314b6 0x1a03fc1a10576))) (q (q (w 0x72003c64b0caa 0x195400e415f8906 0x68e269801c82d3 0x720dfc4850039) (w 0x135400e41c78cb6 0x8de328801c8397 0x72127c4d10039 0x13ec00e426589f2)) (q (w 0xcce213801c85ab 0x721b8c4890039 0x11e400e43bf88fe 0xf5e265801c879b) (w 0x720cec19d0039 0x6a400e41ab8356 0x6a62818500803b 0x10b21ecc50309fd)))) (q (q (q (w 0x140c247440b8a06 0x10b6281848a884f 0x1a23cc5030cb9 0x15e423a40078cae) (w 0x1ee03d838688eb 0x5620f6c48103d9 0x1fe402741598afa 0x8561f18214809f)) (q (w 0x9ca0aec61502b9 0x53c18042738c2a 0x195c09b87e28603 0xf441ff8010826f) (w 0x82c03f438787a6 0x9944f8407f8422 0xc8c32b87e288ff 0x103418a85710f6a))) (q (q (w 0x1ed419687ca881b 0x1e6420782c3058a 0x4ce099840d0286 0x239406280d50d6d) (w 0x609980010f32 0x296c00081370e75 0x4ce15d81ae8003 0x2742000c001107d)) (q (w 0x1343ba413783e6 0x12b425741438e56 0x17941728324835f 0x15e42d4853885cb) (w 0x186430d839d0be6 0x6c00880bc873b 0x245205eca170032 0x6b42ac440d8be6))))) (q (q (q (q (w 0x6b44cb83b0881f 0x4e43e744838ade 0x7341ce861d111e 0xcd2242c62d081a) (w 0x44c743358002 0x122e000866c8913 0x19fa247c0010d91 0x403a44ad8002)) (q (w 0x1096000842480eb 0x19c2255c0010955 0x436744af8002 0x134600086d88997) (w 0x1982269c0010cd5 0x41ee44d58002 0x13de00088c687bb 0x28ba27cc0011475))) (q (q (w 0x433d44fb8002 0x14060008af889ff 0x2d6a281c00114e5 0x45bb45438002) (w 0x77e00081de8aa7 0x291a2acc00115b9 0x4004455f8002 0x178600088848013)) (q (w 0x2bd21c9c0010725 0x43bd46198002 0x18ae00088888c37 0x10aa328c0010d11) (w 0x42d2442b8002 0x13f600084fc8b4b 0x1e72000c001003d 0xe7424281f30272)))) (q (q (q (w 0x1e4200fc62d081a 0x10340e681f3111e 0x195c00f861d0f86 0xe3435d848e803f) (w 0x68421f8132873b 0x11041eb88728267 0x103637a85c487af 0x176a207c149081d)) (q (w 0xc44f644858c86 0x10c0f98015119a 0x1716325884e8063 0x18b626484d50db9) (w 0x6760ce81ab010d 0x6ae0d082bb094d 0x1cfa18dc31b1589 0x22f413246438706))) (q (q (w 0x15443dc465589be 0xc5418e83230f9e 0x196e2b38ad08aa3 0xa9628281010549) (w 0x21ba282c31f06b5 0x744315465d800e 0x198613b82f28c57 0xfbe0a781ad07dd)) (q (w 0x18ae2cc85970c55 0xb0c0d6816f0a89 0x42403d882c8cd7 0x2964437466d8aea) (w 0x13b6276874b009a 0x1bc2338c65710dd 0x214406688e501c2 0x276c30044ed89da)))))))) (q (q (q (q (q (q (q (w 0x1ea2300c60b067a 0x174233dc4ed000e 0x6b4143855702de 0x19ec437416f8292) (w 0x19ee0d6868e850f 0x68e25b8b610345 0x103233fc4e70325 0x184423283ad0d82)) (q (w 0x139c49686410bbe 0x26604c8508875b 0x22e045808f0a19 0x2c3c1e383f70d8d) (w 0xe9c0408561075a 0x102428481ff0b7a 0x9dc2ef84650a92 0x21e407c894505d2))) (q (q (w 0x118460786410c22 0x23e273892d0c26 0xf1c0258003040d 0x156433986a707ee) (w 0x23c25680750866 0x20420485610a12 0x7fc13b83a70a92 0x18442de82e908ca)) (q (w 0x251407c85df0c26 0x303c43c892d0c82 0xe3dd84e708c2 0x36407088e50e6d) (w 0x23e32b87908103 0x17fc06080810895 0xb14478830f0392 0x151c55240818c3a)))) (q (q (q (w 0x266c04040c18bba 0x1c386808f058a 0xc1948323062a 0x18c417084610026) (w 0x178c06084648027 0xb8c233408189ce 0x152455241c98bce 0x119c23582ed0bbe)) (q (w 0x139c00980f50392 0x16f429240138006 0x4c23385df154a 0xc0e482ed03fe) (w 0x139c07a846b074e 0x81e264850a8027 0x1e6a04cc0990a15 0x7d433c42e38c3a))) (q (q (w 0xc3e10583e885db 0x10ca1d6c6570e65 0x264218844f13ca 0x195c003816a878f) (w 0xc1918013075a 0x14221d6c7a70027 0x15642f443f78772 0x26428480c107e2)) (q (w 0x130457183c7089e 0x303c19783310862 0x139c00181c908c2 0x36440387488183) (w 0xeb400980c1109e 0x1dac06f884e8183 0x72606083ad0026 0x4c3b580d10e91))))) (q (q (q (q (w 0x72450283ad0182 0x1cc44540c189ce 0x177c3538aa50a92 0x26ac233846b00ea) (w 0x139c3a480f502da 0x4c001832f0662 0xc545bd40738182 0xc19180130fe2)) (q (w 0x53c107822282db 0x12fa0e4c1cd0536 0x209c1d4832505ce 0xa6c0e480810d22) (w 0xac40cc82d7039a 0xc8c3f880730182 0xe0b680130006 0x149a009c0070ed5))) (q (q (w 0xa3c245407383fe 0x113409c40818522 0x199c040855282db 0x726447831b039e) (w 0x73e1fc83f50781 0x19a214dc1570669 0x1a941b342e78ab6 0xa5a18dc057067a)) (q (w 0xa5e2f8831b043a 0x1e5208bc1170ea5 0xd9a18dc84f01ae 0xaa411086a505e2) (w 0x178c2344297852e 0x1bc2192c3a9064a 0x31c38086df1862 0xcd615486908663)))) (q (q (q (w 0x14cc1f68063035d 0x10b430380bb16c6 0x26a41984063807e 0xcc03180bb807e) (w 0xbdc2bc85d713a6 0x15c110822b0412 0x195c19e833f066e 0xa5c1548b7b0ca6)) (q (w 0x71c19a82e7024e 0x49e19e836680c7 0x1a9411081af80ae 0x874093429786ca) (w 0x664031812f00ae 0xd9a031c297041a 0x414156819905ea 0x18e14b820d00c6))) (q (q (w 0x4ba093c3a9152d 0x1c0210ec05d06e2 0xbea14bc0c701ae 0x18c10c8057067a) (w 0x8f6475823c8433 0x2b6217ac657104d 0xb9a198ca970cc2 0x216219ac1c71862)) (q (w 0x26a417a83350cae 0x19c219ac2e7007e 0xcd619a83ad8ca6 0xf1e4288c31038d) (w 0x4044cb8933108e 0xf1a1fac2e7059e 0x7042da88470ca6 0x18c10d82e70e0a)))))) (q (q (q (q (q (w 0xbd419a83f5006e 0x7062be80630436 0x2ac427582ad124d 0x23a40cc848700a6) (w 0xb9c0cf8041018e 0x1c040ff832485eb 0xab449382290dbe 0x66411e8ab101d6)) (q (w 0x31c173819f11d2 0x194c05d432585ea 0xbd419281bf05ce 0x6fe19f86588177) (w 0x18c0de8365124d 0x18c01b80ba837b 0xdc03140bb837a 0xc9610b836685eb))) (q (q (w 0x223c3e7433580c6 0xd9603181cd066e 0x1e741b2833505f5 0xbd438280c50202) (w 0x23a40cc81bd0176 0x66419240bb8382 0x1f620ccc063041a 0x195c3d341bd911e)) (q (w 0x31432b86068383 0x18c01b82090382 0xbdc17883370682 0x18c0e681bc8383) (w 0x6640e08657066e 0x56421681c68333 0x5660cc80bb089a 0x6f642a8a21103d)))) (q (q (q (w 0x6f44e583df0809 0x158417381cd0ca6 0x6640df82ad0452 0x71c0ac823d01d6) (w 0x15f403181e50176 0x6640df82ad0452 0x1c041ef8696837b 0x4040e381bd006e)) (q (w 0x18c0ac823d01d6 0xfa41ec40bb8176 0x11dc01b83bf0682 0x8f417d88ff0bfa) (w 0x182c2da8997007e 0x6fc05d800b0212 0x2e03182e70332 0x87c10c8125035d))) (q (q (w 0x90a005c0630016 0x41417d834513a2 0x65413d85d10542 0xb3410481e51402) (w 0x2ee09c881c80c7 0x2ea092c20d010d 0x20a400587e1018e 0x18c36f82cf0d7a)) (q (w 0x8aa0acc05700a2 0x24443e485d1005e 0x31c05d88290d36 0x31416781010f2e) (w 0x15840ac800b0fc2 0xbe2b385631046 0x157401c85d50a81 0x18c01786df03ea))))) (q (q (q (q (w 0x15842b385631046 0x2ee02889de805f 0x89a0cac007104d 0x1b7a0ccc20903c6) (w 0x1920ccc19901aa 0x1af441481af81b2 0x66402b8159037b 0x44c0ca87970586)) (q (w 0x6f20acc00b0fc2 0x2c3f0811300ae 0x181409d41998586 0x19436f84ed0412) (w 0x1f8408980d901aa 0x15e40cc82c30016 0x1e5a0acc8cf02b2 0x1af20acc159032a))) (q (q (w 0x65616685350556 0xb620ccc2cd0d79 0x20a430282ff0f66 0x404167844d0272) (w 0x2c3f080c50f2e 0x6f4063881c837b 0x45c3ea415982b2 0x197a08bc0c31136)) (q (w 0xb7416c82b50b56 0x226c29587c50f9e 0x2b434d80c7022e 0xad432f4117848e) (w 0xb642d58b21037b 0x2054063885105ba 0x45e0568247022e 0xd741ad828f0b49)))) (q (q (q (w 0xacc3e287730ea6 0xc5406182d9056a 0x1974302869b05fe 0x4041678159022e) (w 0x15c0cc8700822f 0x1c42c419980a2 0x7061df847e837f 0x7040be8007109d)) (q (w 0x70601f81bf033e 0x5f444d8c291125 0x87e02b80868433 0x6fc3cf8415035d) (w 0x2c3f4885b0226 0x2d1c0548b4a835f 0x6fe06787628153 0x1e7c1d8856f0382))) (q (q (w 0x1e7a11ec1af01aa 0x1c040628243822e 0x18c400587e9047a 0x66409d423d835e) (w 0x5c166820903ca 0x8f60d78605047a 0x121213dc88f0f3d 0xaac17f805b0a6e)) (q (w 0x1af45a9810100f2 0xe642f583c90e02 0x104306857b123a 0x6bc302805d054a) (w 0xb3c176870085cf 0xb9c21486bd0bf6 0x15ec152891d0082 0x8f60d7823d00ba))))))) (q (q (q (q (w 0x211c1b8817d037d 0x1c0402080d707a2 0xb3c16684170f3e 0x1740d785fb0586) (w 0x10a402081ac837f 0x6bc0df86bd0612 0x1e7c15788a0837f 0xb9e11e88550586)) (q (w 0xb9c3c182a10175 0xb9e16782cd0e02 0xbd606a8b7d0f3d 0x1e7c11e8b7d10a9) (w 0x1e42e8822b1212 0xaac49342f780ae 0xc260d786bd00ae 0x15c38080c503f9))) (q (q (w 0x6bc35e80790ba2 0x7f400682f683fb 0x1af411e87830612 0x7ac12141fd835e) (w 0xa7c5a7822b0e02 0x1e402b81fd083a 0x1fa40df82e70d7a 0x1e60d786310016)) (q (w 0x185c06282f501c5 0x2dd40eb88590f3e 0x211a071c1af05c2 0x207c10480e3052e) (w 0x242413d87d0837f 0xb340ca80e5039a 0x7f60d78605010a 0x53c2be81bf052e)))) (w 0x90e11e885500f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38386973738387539285483545),(1,69825498636343),(3,2072629),(4,262472608100382516163746652205),(5,12953510041),(7,102815948365981),(8,128657491853445),(9,10469416988),(10,15638241382),(12,128657491853459),(13,128657491853475),(14,88520954880096),(15,16980599013),(16,117110270763052),(19,663568504858214719061443706896),(20,609136625364445089288950341687),(21,3984965150914137309189),(23,900820541056557159),(24,8449563648396920823910),(26,468429891147571245),(29,108312969625746),(30,100617126215782),(31,13423403111),(32,14362927207),(33,15369789542),(38,5704785945),(39,9335178505670031237301),(41,8560248627436069265541),(42,10404346509174138716187),(44,905319193217540233),(45,110512596877470),(47,900803498022609028),(49,1044961019913592985),(50,1026937271796375576),(51,1134960436773822489),(53,138550613131292),(55,436895895246839833),(56,1139541562978074800),(57,91817744228407),(58,222654191878160),(59,17114718310),(60,8560253128285910933590),(61,139648782508177),(62,14647169694375189192722),(63,1044953324540158054),(64,1783461189855322142),(65,968378385771675801),(66,1107986124788408467),(67,11678236816),(69,53332622319629),(70,60480052568134),(71,139100301033524),(72,9076870065234516426854),(74,1062977069368344687),(76,53332622934033),(80,8560190061397178253444),(81,127557375934609),(82,12819243169),(84,1031434828875178117),(91,139103590695093),(92,729663412841750553),(93,1044931882184286341),(94,9335106463470297022591),(96,572010484828921908),(113,35560560969342785797412079873970217005),(114,1148520721599053990),(115,954862087989035154),(116,38387896264766051968630826),(120,100067035111527),(123,1044961021927170201),(125,16912957493),(126,7416487432919978786868),(127,9224480051020600803506),(129,9076770979995400216723),(135,1135007166018084923),(136,119988322805685196995837956),(139,60453043178194001979777077),(141,15638012006),(144,139103590187110),(145,105565264224320),(146,100616522416272),(147,3837386685926860963862),(148,7969961814379738636420),(150,1139539913710534820),(153,999917329072070758),(154,222849155601905811259270512644),(155,129208187396277),(156,116556756066369),(157,9076622340864584482952),(159,120409074008211),(160,128108474212454),(161,864785696656367660),(163,60480119693379),(164,16577388646),(166,3984960646213118894125),(167,1908838),(168,8412670159699074383969),(170,16912924725),(171,4228112409),(172,109963444953160),(174,69822948196383),(175,119311307448416),(180,2072672),(181,105563384447028),(182,8523522113),(183,1126025815219691622),(186,549702808319047067211792621721),(188,110513066713241),(189,102266795630643),(190,53332018634781),(194,3557138437),(195,436900845800628241),(197,74355948493304298526662741),(198,9408965512753544044734),(201,53332622581777),(202,1148518521300607129),(204,77076917031139011822952534),(205,954846692409614360),(206,106114550341728),(207,118211795673241),(208,16577650790),(209,9335047913917569835025),(211,17114783846),(212,1144036915261194337),(213,8154447287659701805158),(214,12282290278),(215,1144031965378453590),(222,247607957088684275947154849796),(223,4340930886511689771831949773160493),(224,631409873078722110008592867357),(226,436895895246839834),(227,1581152),(228,240180317295729885812147503108),(229,121510330343520),(231,490949539156009030),(239,1842025578270933025),(243,139104060407995),(246,9076766468696171503718),(248,571991241496305699),(251,9076798001594171441305),(254,7896030713549901996118),(256,9408803348528047005798),(257,968378385771700377),(259,861635587262143582095725035548),(261,11208515686),(263,11745419366),(264,15235047526),(265,100616522457190),(266,8634121187518869840077),(268,532378296713350528604242878493),(270,905311496300576864),(271,95668116070537),(274,17114234932),(280,122605680648262),(282,737829794609565677363315097612),(283,2089056),(284,436884901942714397),(285,2576118579381229348582729999130628),(286,1031441974694191190),(287,8560081975006120378393),(289,64685390545164203662688301),(290,53330676416541),(295,121510330736736),(298,436889297707253777),(300,1108003718585311379),(301,855786745819873382),(302,9408947493956987895987),(303,3837377684774920298501),(304,1139548159443837101),(306,140202699579488),(307,1107988324952621200),(309,25390246441303525124358148),(313,69822948196399),(317,963869282075631652),(318,1058473471150235812),(319,9408965512754617630815),(320,89070979194932),(321,138552692711449),(322,8412580045369557647398),(323,2080894),(325,4021867639112643133484),(329,138550613155986),(330,9335110974766774091947),(332,572024229395660831),(333,38083487868852574695399440),(334,106115624181920),(338,1031424930250555494),(342,12953460894),(349,118210990497894),(350,7969961829224621981798),(351,12214337590),(362,122609976205408),(369,1139531664553967660),(370,3800421132487614685207),(374,125909249630341),(375,572004985794387993),(377,4649079464410648657936),(380,7969961812175077490743),(381,104465886920854),(384,100617125937177),(385,572010485097168925),(386,855784546460942438),(387,1031449123533037700),(391,986380137414033510),(396,3984965149814424313933),(397,1134996176808067156),(405,139103590326435),(406,69826370822199),(408,2555846084784310705146827488018448),(409,14027399264),(413,102815948365926),(414,106115691372688),(420,1031445275377049801),(421,102816485154860),(424,1031442525658071142),(425,1031441426146426982),(436,89070240825411),(439,69825498669118),(441,108312768168068),(442,109412279795844),(443,140200551833744),(444,124805442584708),(446,100617461899308),(449,116560380502100),(451,579426064126848921316006887557),(452,1044945075854147736),(453,427876053152079903),(454,11953868503918762827780),(455,75566940555438365129195685),(456,140204713017564),(457,1967557159286397832119031714529298),(459,972888033719361672),(462,262470492258837264976979705860),(463,71335183677961896250147016),(464,68916889258320926755881160),(465,1026937276696404100),(466,1026937276964839556),(469,179226167279687),(470,1581182),(471,129757741342822),(472,14362935495),(473,1071967224515027046),(474,129757741351014),(479,119311441272928),(485,8449581680390435315910),(486,119311441764448),(491,8449595192838920413280),(492,1144036915529629793),(494,1824016129241743426),(496,112710814679172),(498,7010587004609114628248),(499,463922444504809545),(500,120407396073604),(501,129203489095812),(503,135255702298726),(505,53332622811168),(507,3579091739247060246597),(515,328801810091548694),(517,941364485729419361),(519,130857253134438),(520,129207046316134),(521,968378386040152217),(522,15369429173),(528,1513254010118275088),(529,1513262256791060496),(530,215507366297616),(531,977398780306587745),(533,314470018906856187842930130960),(535,117110874611776),(542,14942268070955837972498),(545,7933059333877948137574),(548,9224480046622621261971),(556,8781695138458540515430),(559,8191327264458147430550),(567,8191322758109136601190),(570,15369535661),(572,139654889734241),(577,1031434278112747622),(578,9408902454661239791792),(580,163424709612943488351884935172),(581,217706389553168),(582,129205167038566),(583,1783483732595408962),(584,74357387415896648360018022),(589,116558500888628),(593,1044935730676400291),(594,9076829505347931750502),(595,9076793500193768792262),(596,12282405037),(597,220455168622608),(599,224853215133712),(600,65289927305007551975219255),(601,110513200857246),(610,959366236633006104),(611,65965413987461547400737329301910863876),(613,1837526928123854914),(616,1769972933713297474),(617,1806001730732261442),(618,1751958535203815490),(619,110513872101478),(624,572011034249224245),(629,70125667436400930001584260),(630,17047134334),(633,74357018553099709329178777),(634,12913288357382577635358),(635,32039854976030799500132368),(636,1783495275789672464),(637,3911101602428839280644),(638,4685770268035317473305),(639,22971287808256118655918084),(640,2435208933800692285444),(641,118479416344720865891827728),(642,35737819283503),(653,571991241227903023),(654,127555630833766),(657,1044943977483362406),(659,69822948237350),(660,104465886789734),(673,32040260867454665727688722),(674,100615918256230),(680,76472380325333905330151487),(682,9224480048271284650086),(683,125906363768934),(686,1044961019443748997),(687,25993897577256564964868112),(690,15369461941),(693,100616253915238),(694,9335160502266637869158),(695,125907370434662),(696,104465887019110),(697,1108016365787439206),(698,7933005275836261277832),(705,140200283398294),(706,549500184615862322),(710,626472017155182905445623824486),(711,8560320691077555593380),(712,69825297080375),(713,125907034874022),(718,15906676954),(720,4630945797),(721,490945691066671136),(723,4058752127208773902383),(725,5704687621),(726,15906676780),(729,59380608049219),(730,968374537145335961),(732,8560320691627646886052),(738,17114497108),(739,1648386740300103726),(740,120409074065540),(741,9224480020230516654212),(744,1450142),(752,220701673461628944),(768,968380035039117456),(772,9224480039473245470882),(775,572010485164548127),(780,314468809833462620625153024016),(781,3542139695506580029456),(783,8117540287063797440674),(784,1139536614974324909),(785,8117540287063797285021),(786,990910679573217413),(788,1031441426146566322),(789,269901457261869364899290955780),(790,32039965719555534158839836),(793,14499438113599665651716),(795,95668317429913),(801,116560379936792),(803,9408969999860027023510),(806,9224389968582357172326),(807,125909316288644),(808,21763063050494030152540164),(810,9408843898512449478685),(813,495452590436966473),(815,30225580658762185879732228),(817,1769950939722170372),(818,1648386740300103743),(819,1787965338231652356),(821,1107986125794902118),(822,628947896827884755180468773000),(823,1842008533760098308),(827,3252489),(829,106115422937190),(830,3219725),(831,572010484828872721),(832,47832447057945),(833,172883715272957970601425180759861584084996),(834,1148548761762881719),(835,14647120165776485146642),(837,9076816006643677257830),(838,1031448573777617060),(840,110512731095193),(841,8375812720143709257879),(844,35738087776304),(845,1148520721598849171),(846,3252517),(847,65289927305008105422782566),(849,3252519),(852,3350823),(853,3219755),(855,779214005940240520),(858,1112518865903722669),(860,7969853718641088053381),(861,3252549),(862,1148518522240049296),(864,3252551),(870,3187055),(875,3219805),(884,774708206148550700),(891,1026909785281298532),(894,729668911339962396),(898,954852191243370580),(909,810737003167514676),(911,959366237305110552),(923,729666712316706840),(940,864780198695960640),(941,138552760770722),(948,9076816018191502762162),(959,69823350923296),(970,138549337931908),(995,837758600931737658),(1018,1139532766214004890),(1025,135802438246554),(1035,619044377030187124733630783666),(1046,9076622340864248823952),(1054,842273747243393177),(1082,32946327961800136819097604),(1083,436893149487693853),(1085,436896996973273119),(1091,3837386685926861209608),(1093,3691421732),(1094,450613),(1095,3959857188),(1097,53330676531229),(1100,53330676531225),(1101,483381),(1106,11073396786),(1109,9076798002144061595846),(1111,9076798002144061595798),(1112,35737349365785),(1113,572010485164728352),(1116,391847256133091353),(1119,436900846606229533),(1121,69823350890544),(1122,9076761955202818662552),(1130,56631627382820),(1132,53332018757661),(1133,11878793260),(1134,869294245496012936),(1138,1482915),(1139,129208187396292),(1143,104465886896278),(1146,34088551882790),(1151,135252212474006),(1152,8560320698775009566884),(1153,8412580045369423429668),(1154,1044941228570157192),(1156,963869837133758550),(1158,128105184821300),(1160,1148518522240098454),(1162,139103590695076),(1163,12148121763),(1166,1044961019913592968),(1168,15369347208),(1170,1107991623756079254),(1171,127555161317512),(1173,15053110669932885622814),(1175,16845856894),(1179,436884899660742664),(1182,9335106465120168443968),(1185,69822948237334),(1187,571991241496346666),(1192,58337164622344032837402711),(1193,212945636025510547506212257796),(1194,59380540940324),(1196,10133700633),(1197,990912329042010308),(1199,1044961022799683717),(1201,8449599696438547857613),(1207,8560320698774203957381),(1209,135252682399907),(1212,50583239565348),(1214,8191322751510859112615),(1216,55531511914569),(1218,468429892288544804),(1219,454916894383218717),(1222,7969961829224420925593),(1225,35738288889881),(1226,8255144021),(1227,118209782268051),(1228,9224480048271284650147),(1230,6174728277),(1233,1130507972357013670),(1235,35738087776288),(1238,139104999932013),(1245,53332421566534),(1247,1044945626281066641),(1258,463918596079820822),(1262,8560262142083443769353),(1267,314468810017979606455774724112),(1268,1044961020786090148),(1270,70126147164364328548991108),(1272,8191327264457341984921),(1274,55529028624429),(1275,109413689352324),(1276,1126004372998037667),(1284,2251600032976984778332598683672619),(1289,1135006623913361540),(1291,1053962173263904832),(1292,1053962173263806516),(1294,855784545118765200),(1295,314468810091802611547631894544),(1297,463926291855884326),(1306,9076761955202617360536),(1308,572010484829003835),(1311,571992890763616281),(1312,69825498406943),(1323,1139548160047939757),(1338,53330676416537),(1341,1139548708125802560),(1342,19949268479188367631859716),(1343,138554170360012),(1346,6174711875),(1356,486447590608248900),(1360,3984965149814021595204),(1362,572024230268117079),(1365,1769950941131726852),(1366,980480551153514194351503556624),(1368,7969817686545936883848),(1375,138550948388987),(1377,55528894382085),(1379,53330676473887),(1382,53328260309014),(1388,4058752127208035762198),(1391,990910679707459780),(1394,74356907868128918665347224),(1403,486445941139087396),(1405,262472608284899501994368417808),(1412,29140413898787),(1415,53332622319625),(1421,468429891147571236),(1424,55531042054197),(1427,468430992672432175),(1428,90716957892709),(1430,16845996219),(1434,972865490711134341),(1440,1031448573777617077),(1451,116561924391109),(1454,463926292795432998),(1456,436899746289295377),(1460,135252481073327),(1461,69827176415279),(1463,1107991623756079270),(1469,12953567392),(1470,6778429485),(1471,59380406591561),(1472,12953501750),(1473,14160724053),(1498,963859391236481110),(1499,138549338022041),(1509,572010483352559645),(1516,69825498456095),(1518,434195),(1540,139105000005852),(1557,6752080344761529720905),(1559,69825297104949),(1560,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f412180e3108d 0x53c11e8855037e 0x38e03c857d103e 0x1d8a0cac1e10329) (w 0x6fe0d781c1176a 0x6540df84a90f3d 0x15f40718783035e 0xe9203cc079029e)) (q (w 0x1212071c00d018e 0x40417f821b042e 0x38c1ff84030c0a 0x1e411e81af059e) (w 0x31c25983a281c7 0xb3c080891101c6 0x1e411e81af001a 0x3401c8372801b))) (q (q (w 0x1764110400d80f2 0x2140cc803b044e 0x1e40d78605001a 0x734484827a801b) (w 0x66407287d10276 0x3400b82cd0412 0x1d3a006c1af0c0a 0x53c28e40178502)) (q (w 0x153c1fb88d88077 0x1fb400f85ff0a22 0x130401787f1130e 0x263423b83bf09be) (w 0xb3c08487e1007e 0x6b40ff860b088e 0x1f9c0618755132e 0xbe005800d018e)))) (q (q (q (w 0x15ec115838f07a9 0x191c05383a7050a 0x19b441680a50206 0xbc02e85750902) (w 0x111c12c81ff035a 0x182c08482cf132e 0x1a42017c00d0016 0x59c2594079814a)) (q (w 0x1e404185fd08e2 0x120401b860b0212 0x263203cc0510aea 0x20c29485fd007e) (w 0x13045c140a78212 0xfc00e898d0187 0x59410681ad010e 0x14409780a70d72))) (q (q (w 0x35c3f380cf0eaa 0x23fc017875900f2 0x2c006860b0212 0xefc0618754814f) (w 0xaac05540c38016 0x14243f9841906ee 0x11dc26f89950c7e 0xcc028803f0186)) (q (w 0xefc260812b00f2 0x1d5406b87e7014e 0x23fc0178759019e 0x2c006860b0212) (w 0x24543f64033862a 0x20c3f885fb130e 0x29c1df803b0066 0x1d543f380790fc2))))) (q (q (q (q (w 0x1d64067803701ae 0x42447f800b005e 0x1daa017c00d0c16 0x1bf43b381f5122a) (w 0x18843744033917e 0x2f742d58a7f0392 0xfac1f483e10dee 0xda438d87c706e6)) (q (w 0x1d82019c033019e 0x1c143ce80cf0432 0xfc4be84df0066 0x104c305825911fe) (w 0x67c17d80830bf6 0x3408485290406 0xbb40a84033805e 0x15d424086370252))) (q (q (w 0x20c2fd820300ba 0x4240cf82fb041a 0x1d82019c033001a 0x1e7442880cf0382) (w 0x182c12c88ff0e0a 0x2634240811300ca 0x67c295854f074e 0xbec0ff802f0406)) (q (w 0x42429485630a26 0x3404185fd0066 0x12040ac8b2100f3 0x17f42a783a7131a) (w 0x144c17d81ff0106 0x3408485290ac6 0x33c3a740a78066 0x1e445f80a70e36)))) (q (q (q (w 0x153c1d3897d09be 0x23fc01985130ac6 0x182c12c8203005e 0x14a417d81ff0106) (w 0x2872019c00d0212 0x11c459a82d5003a 0x17f401983bf0252 0x3430581090106)) (q (w 0x74178882c8067 0x182c0848b350d72 0x1e600683bf0066 0x7602b801d025d) (w 0x20e0b9803f13e1 0x744168087043a 0x4a42da820d035a 0x182c08483bf00f2))) (q (q (w 0x21a00ec033001a 0x16d410681ad0106 0x2cd402e80570252 0xcc0068109025e) (w 0xc541ae802e80f3 0x1e603c803302ee 0xa1c44d85830ea5 0x6243b0874f0272)) (q (w 0xcc18a802f06ba 0x20e06a80cf003a 0x42447f85f50b96 0x11f42fe84470c16) (w 0x13b2053c00d00f2 0x19543d440ab8caa 0x182c05384770156 0x1e423e81390212)))))) (q (q (q (q (q (w 0x1304017817d001a 0x11f404140ab803a 0x20e006810900f2 0x160c3e3889b0501) (w 0xfa405583d90dfa 0x7447f80830e0a 0x11dc0b9807908fa 0x34084860b014e)) (q (w 0x191423b401d8066 0xcc084860b014e 0x4e43d44083801a 0x30bc08b40ab8f3a) (w 0xc5401780830156 0x29c23b84df0902 0xcc06281090c16 0x3403c847d003a))) (q (q (w 0x265c01d8374803b 0x7401f81ad11fe 0x42430580790902 0x35c055400d801a) (w 0x28e43c7401d844a 0xce006802f8f52 0x4bc2438c310f2d 0xd14043805700f6)) (q (w 0x181405587a90066 0xce00688ff0ad6 0x21430280c70155 0x7600e80330e36) (w 0x741a1834d005d 0x35c38d401d801a 0x31c00e8209005f 0xc2a00ec2250156)))) (q (q (q (w 0x1c6a019c5e50bba 0x23bc01dc0d7018e 0x26743ce4079803a 0x1e43ce84c1001a) (w 0x5e00e88ef002e 0x44c03282250f51 0x1e5c4ea856e803b 0x89a03cc4610762)) (q (w 0x1c6c0fa80a9024a 0x15ec152891d0082 0x34230807900ba 0x74082810101d6) (w 0x1af200ec0170f3a 0x1e6302837704ba 0xcc411085811651 0x13a403c808900ae))) (q (q (w 0x2b6423585bd09be 0x17445ae83a903fe 0x3ac23087970402 0x18c43d18017020a) (w 0x1e62be800d0ac2 0xf4c38d82090145 0x1ee02b848700a6 0x2d740ff82ab0451)) (q (w 0x1184020807b0f2e 0x3400e80170202 0x80403dc0570f46 0x3400b810508c2) (w 0x25cc017407980f2 0x404302807906ee 0x8a200ec01d002e 0x148a017c20d0ba2))))) (q (q (q (q (w 0xec43cb871b1862 0x1184017805d00a2 0x30c4486402f801a 0xb2c1a180798ae2) (w 0x4040178a390f1e 0x743d48017020a 0xc5403c402f801a 0x177c3c7863f0596)) (q (w 0x5c07584671472 0x3400e87a909ce 0x7403d8544803b 0x414017808700ae) (w 0x157438d401d802e 0x742bc85d100c6 0x5e00b8101020a 0x5e00b81690f4d))) (q (q (w 0x1a4200ec3b10121 0xab44df402f8542 0x200a03cc33f067a 0xb2c5b7807b87ca) (w 0x2cc07a86868107 0x246266895a8113 0x28e06680e10dd1 0x29e3b7837d0285)) (q (w 0x1e043b788e50145 0x148434640a3814e 0x1fe08d807e814f 0x28e3c480070145) (w 0xad415b85a110e9 0x2a616b8b1b15ee 0x2f7453e82b51611 0x153c13b82048187)))) (q (q (q (w 0x9c41ad40e38a96 0x2662072c5c704f2 0x46c03c40f5859a 0x195c3c44079835a) (w 0x7c2aa40a38146 0x42603b86488203 0x45e02180150a79 0x17fa092c52b05c5)) (q (w 0x1222094c52105a2 0x1dc2023c0470092 0x192095c0a30d32 0x3443b74065809a) (w 0x16ac5ee865e825f 0x14ac09782d70366 0x28c3b882b90eee 0x122a09dc3550286))) (q (q (w 0x2b1c1ae807d012e 0xc5c15c8bdd05ae 0x9b409d8787025e 0x1ddc3c0814305d2) (w 0x4ac18b82b906aa 0x1dc40b482390e9a 0x37c3b7407d8146 0x8e43a6807d111a)) (q (w 0x1e24051877102d2 0xe34012811e80fb 0x37c449874c8257 0x1dc4325878b0646) (w 0x5a4003876f0146 0xd2c3b740a38f02 0xd540a1807d0ee6 0xbaa03ec0070146))))))) (q (q (q (q (q (q (w 0x161c2c240a38642 0x4ee0af83d6825f 0x1dd203ec07d0f11 0x1f63c4807d0cae) (w 0xa20a1c3390621 0x1c3c840298c2a 0x56630580f482a3 0x3063c680c10f3d)) (q (w 0x2bc25081d50269 0x7c431f8a4105ae 0x185415889430616 0x29e0f280a6815f) (w 0x84c0a483b30039 0x1394268401d8422 0x287c2e382f30de6 0x144c511854b04ee))) (q (q (w 0x14c4128814a826b 0x144c2b481350772 0xbca09ac5990b2e 0x9341af81630c72) (w 0x51c511853104ee 0x142c09a836d06d6 0x165c28981890a1e 0x1ff209ac56916c2)) (q (w 0x4d4542875701be 0xdac29881d70f26 0x1f1209ac5690a26 0x79c1af84ed063a) (w 0x4d425b85070722 0xf040eb824d0f26 0xdb41b588110a62 0x4d62ca85690a26)))) (q (q (q (w 0xd8a0a3c2750409 0x14b42988165849a 0x169a0b3c5130ad2 0x192c3a5417384f2) (w 0x131439641958e92 0x5cc1ad41998e7e 0x6440bf8425033f 0x6660068198835f)) (q (w 0x1d820dfc0d30935 0x6fe0df874f01b2 0x6fc39788c30329 0x12e422741958332) (w 0x6541d489ba8333 0x1344331843b0332 0x59c0c4818f035e 0x9342cb8599026a))) (q (q (w 0x14b40eb81d903a2 0x4d628985690a62 0x13241af8b610c31 0x1bcc37181df0b8e) (w 0x59e26884d30996 0x21ec1b1819109fd 0x4bc05884688333 0x7440cc8a7d0872)) (q (w 0x165c2c4895504ae 0xdfc1c0836b02ce 0x9dc4dd8135070a 0x2d7428983a90a96) (w 0x5841f341998ad2 0x1a9c21c807508d2 0x152c13b80e314fa 0x10e409740758752))))) (q (q (q (q (w 0x2421286631556 0x9dc4dd807510f6 0x81a0d7c3a90a96 0x132c57d86e303be) (w 0x6cc4aa859709a6 0xdac0cc8291035e 0x4d41c2837f0702 0xea42a582771376)) (q (w 0x6662b48b5d0a26 0x171c264860f09ed 0x59c37986e30522 0xd720b3c4d109a6) (w 0xee428681bf82c6 0x7060bf8ac701c6 0x64420f8b0f0139 0x13d4212808b0522))) (q (q (w 0x22e35086e50382 0x2aac31980b3025d 0x14241ab83b901c6 0x1bac35184f50a16) (w 0x198c2df84af0916 0x142a04ecb6106d6 0x9c04e817f037e 0x19f436b84c916c2)) (q (w 0xe144aa81d10116 0x59c2c485bf0332 0x4d41b5838106fe 0x59c2cb85690a26) (w 0x4d41b5837f0702 0x5fc0c88424804f 0x14341dc80e28117 0x143204ec1630642)))) (q (q (q (w 0x2d8420f8167892a 0x1bd427c85c6837f 0x17a40dc8a228383 0x143424c84970772) (w 0x144c272809d0a16 0x6e4071409d8ad2 0x125c1dc85e91446 0x18d4191850b0a1a)) (q (w 0x1a8c04e82f30c72 0x6fc1ed85130382 0x4d41ae809d8ad2 0x288c24b83f6837f) (w 0x94c0dd81b70bd2 0x6520dbc513046a 0xd5c18e81b703ae 0x1aac27186130c7e))) (q (q (w 0x63c04582f309fe 0xf6c0df817f0322 0x6641c28381004e 0x1422013c13506fe) (w 0x8120dbc49f0932 0x14220ddc1b91556 0x24aa0e0c49d092e 0x143c284817f03be)) (q (w 0x6dc26886110992 0x29d40ca41b78dae 0x162c0a689550492 0x17a40e084d10b2e) (w 0x6dc2a683850376 0x664013854b0772 0x4d41b5838106fe 0x6520a6c5690a26)))))) (q (q (q (q (q (w 0x6564aa8249126e 0x2cc2cb858b16fa 0x144c0e0843d09a2 0x165c0ca858a8383) (w 0x59c28741958a26 0x5fc0c8848a82cf 0x2c40ca84cb02ce 0x17a40dc8663056e)) (q (w 0x1a9c35186a90382 0xe041b581b7029a 0x15340cc838506fe 0x9c2a583bb0772) (w 0x2c62b481350a26 0xd8c56382910849 0x25540e882050116 0x132437184d30b2e))) (q (q (w 0x1a84045850f02ce 0x152c2a683b90162 0xdac2898569004e 0x9e09a837f0702) (w 0x9c1478513033d 0xee42a540278ad2 0x2c612280268117 0x6fc286863909e9)) (q (w 0x288c5ae854d0772 0x1bac0138189026a 0x2c4148828f095e 0x5120a6c5130ad2) (w 0xee42a5812f016a 0x6bc19184f50a1a 0x74412582050cce 0xdfc27b859712aa)))) (q (q (q (w 0x5340dd84af0dd6 0x1a8c21280270312 0x2c414782910916 0x15a409a836b070a) (w 0x27404540b58a26 0x22e2b4851302ce 0x199204ec24b0289 0x25542cb84d10de6)) (q (w 0x14341dc854b013a 0x2d45ec816302b6 0xdfc1b585130116 0x9c0c48569026a) (w 0x9c44980b1051e 0x165c2cc84d0804f 0x2761e688aa8117 0x18fa058c16910b1))) (q (q (w 0x171c2778613064e 0x255430d85970116 0xea428985690a96 0x1b34369836b051e) (w 0x9c1bf84230da2 0x2ab421b83e6816b 0xdac33a86770116 0x13da09ac59706fe)) (q (w 0xf9c235843701e6 0x13bc04541458752 0x279c07282f30de6 0x165c09a804b028a) (w 0x15a42a58955078a 0xdac14783a90a26 0x235405a838506fe 0x12c0778468816b))))) (q (q (q (q (w 0xf9a025c6770cce 0xea427d804b155a 0x122a025c37f06d6 0x11ac21c866701f2) (w 0x122a072c3a907ce 0x118c33382eb0642 0x11a2077c5e70872 0x394077812f05ca)) (q (w 0x1d41d4854b0096 0x15a4289836b16ba 0x58431986d28097 0x186c072842302c6) (w 0xdfc03a804b078a 0x15a45ae83a906d6 0x744126852d0a26 0x15a414780b503b2))) (q (q (w 0x1e9a025c0270a26 0x38437e4075811e 0x1f205ac8e5019a 0x13439640e58546) (w 0x120c0d6849081df 0x4d64f4807c825f 0x2665b580990849 0x51615c8329128d)) (q (w 0x5363d185690f2d 0x1f20adc5570ae1 0x8441bc416183de 0x4400c8374832b) (w 0x15e435a40118036 0x1704117858a8033 0x66600b878c8037 0x1f20cfc42f05bd)))) (q (q (q (w 0x5a43a441af94ae 0x167c2d780bc836f 0xc8c027872e8373 0x37c3948893062a) (w 0x6dc3a4861d0336 0x13c003872c809f 0x224c0db404f8e92 0x13140278731063a)) (q (w 0x13c398889b0e5a 0x5044b7404f8336 0x7e403e414183f6 0x9c0eb80a88337) (w 0x1e40ad41b78ac6 0x56e027873280f3 0x149c31e81ff0d15 0x6fe25786d48377))) (q (q (w 0x46c03f805309d5 0x6840f682bb00ba 0x3de2bd80f680a7 0x23d20e0c1630715) (w 0x2ba0efc27704f2 0x1641e740af8652 0x7ae0f5807c83df 0x1f20fcc2a100f9)) (q (w 0x16dc03e41e183c2 0x7f62d8807c83f7 0x1f2100c26900f9 0x16ec03e420384c6) (w 0x1b6036807c840b 0x1f2103c2470481 0x237403e406980d2 0x85e482807c8427)))))))) (q (q (q (q (q (q (q (w 0x1f210cc92100f9 0xa7403e421b907a 0x4fe123813e843b 0x1f2112c9f900f9) (w 0x16e403e400f801e 0x8a6357807c844f 0x1f2117c4a900f9 0x11d403e417982f2)) (q (w 0x8e613e807c846b 0x1f211ec48d00f9 0x245c03e42418676 0x91e130807c8487) (w 0x1f2017c02f00f9 0x6403e40bb8176 0x1f606c871e8033 0x14fa124c0b90e6d))) (q (q (w 0x1d220cdc19b03f6 0x3e405141fb8506 0x14e401b83068147 0x14f207cc5ad026a) (w 0xac415f413588b6 0x5241f7424d86aa 0x94e154830084a3 0x95e2cd83dd0ddd)) (q (w 0x1db212cc6570ed5 0x113409c876b0c96 0x13aa12cc2590eaa 0x46c02e807f03da) (w 0x7b621f844280ff 0x2d612c80b50ec1 0x33407080b90e3d 0x4c3a740b981b2)))) (q (q (q (w 0x231405c4013816a 0x1fe0d0807e816b 0x4a0d7c01f035d 0x13cc1c340d381a6) (w 0x10440d082bb00fe 0x1fe240805d0afa 0x3444ce84c10025 0x3444c3801284b3)) (q (w 0x37e06f801284bb 0xa1a130c5790a79 0x71c3f84263846e 0x1c6c003879484d3) (w 0xb1416982d1019e 0x14542cb852e819f 0x9d60ec862a84db 0x144c2b189030a5a))) (q (q (w 0x8cc2a142798fba 0xcc18682c10a5a 0x137c3fa81310616 0x185424981f10c7e) (w 0x4c60fd87f08067 0xe220f8c24f12c5 0x18540dd42338412 0x1da20ddc5ef0bf2)) (q (w 0x133c009424f8596 0x846108869284f7 0x3f63c6800301f9 0x9f642c80030f7d) (w 0x7a629081e91201 0x268a0dfc1bf0841 0x121c02942818bee 0x996132828680a7))))) (q (q (q (q (w 0x9bc049c0930bc1 0x264c1b1811f02ae 0x47420c89dc8507 0xaf426f80eb0a1a) (w 0x10fc08d81330576 0x17e40f8428588f6 0xf2c4738011042a 0x57c1ca83330aee)) (q (w 0x1544427413b8276 0xe0c44c804e82bf 0x1c3ce415f82be 0x213c0b4884f02be) (w 0x57c2e2828682bf 0x7e40a780ba82bf 0x7c632582868177 0x2aa088c1110101))) (q (q (w 0x1e52055c7a70c96 0x5b414341f98aba 0x1c055416d8c96 0xdec1d381ee842b) (w 0x9c01a808d104e 0x1a6c0fc40358ac6 0x5d401a886700c6 0x17342e785d30c6e)) (q (w 0x1a140c681090b7a 0x5f40098605068e 0xa1c026874909be 0x141201ac7d9125e) (w 0x42644583930222 0x2f7401a87bf0382 0x226c0af81850272 0x3c5db40359022)))) (q (q (q (w 0x5f4009803502eb 0x1f640af804d0e92 0xd605582151136 0x1d240be81750025) (w 0x2ac07d815f009a 0xd1c0c5800c82eb 0x2b1c084418b8c0a 0x4240c587be8213)) (q (w 0xa1c0e487d9019e 0x5d40c2813917ba 0x4c02687491022 0xd40af80ab02fa) (w 0xd40b6815e806b 0x37406587948157 0x42626c8246819f 0x2df408f81570125))) (q (q (w 0xd8c0c0899304de 0x202427e40938302 0xac414d40938126 0xb6444d8291051e) (w 0x55e0c083631326 0x60414140938126 0x1c03340938126 0x33a0b6c16900cf)) (q (w 0x5b43ec800f801e 0x24c009804d02be 0x1c43340939136 0x24e049816d96fa) (w 0x55a0bac27f050d 0x1c408801309fa 0x47c01181bc82af 0x55c5ee82dd05b2)))))) (q (q (q (q (q (w 0x24c29580130302 0x57a011c0071022 0x8c07d804d001e 0xc84280400f800e) (w 0x9dc2f380c31172 0x20440938ad908d2 0x4ec41381850ace 0x1340af809300ce)) (q (w 0x14020abc00f000e 0x4442f2835902e6 0x45407982dd05b2 0x2f742b3881102ae) (w 0x209c024800f030a 0x57c04980670276 0x1efa007c007009a 0xf34311888d02b2))) (q (q (w 0xf0a079c1cb087e 0x3cc42c83a9001e 0x4ec41380230ace 0x1340af809300ce) (w 0xbbc3df400f800e 0x2164026815f02de 0x3c11b828701e6 0x24c0338023000e)) (q (w 0x3ea007c04d02be 0xdec1cd800f165a 0x1340af80070126 0x14840e68260801f) (w 0x57c04980cf05ba 0x3c0118007009a 0x15bc23083b0801f 0x5a43f84023801a)))) (q (q (q (w 0x24e0af87e680cf 0x57a067c13902bd 0xb0c2b8406580ca 0x662d6801881e7) (w 0x18a088c579026d 0x10c0a040638af2 0x4de3138448822b 0x6a041c3370105)) (q (w 0xdac1ce401b8a32 0x12e148804a8273 0x2097c023025d 0xcbc28d4001801e) (w 0xae289802a8283 0x22ba04cc2990131 0x1814143415788f6 0x616301828682b3))) (q (q (w 0xa1a0c5c1a7050d 0x1dc143418d868e 0x69e1a7828680ef 0xa1a0dec34d050d) (w 0x18c40d441c18c92 0x72e31883d88353 0x4a0f7c63108f1 0x1374009413d827a)) (q (w 0x1b6036801283f3 0x4a068c0d10025 0x32c00940c98192 0x8de26d80128197) (w 0x4a0d2c1a50025 0x37400940db81b6 0x54e0a9801281bb 0x4a034c0690025))))) (q (q (q (q (w 0x9ec50b4013832e 0x36c0648758832f 0x1b603682008193 0x72a0cbc1f9032d) (w 0x72e239817182e2 0x6a20fcc43f0d3d 0x3ac23741a9868a 0x1204020424789be)) (q (w 0x9940ab845e8083 0x98621f83cd030a 0x41455880a505f5 0x121c02e82290442) (w 0x133409240a58412 0x89c11c8a190f4e 0x1334604410582c2 0x49630e81690156))) (q (q (w 0x1722104c149049d 0x193423d8ae501ae 0x3f4001879f0342 0x1874104878d02d2) (w 0x8440f640fd8882 0x3f623d84cd01fa 0x144c2b189ad0a59 0x11ec048837b01fa)) (q (w 0x5a4001879f099a 0x922048c61d0f46 0x224c2b6813f01ba 0xe84013847d0342) (w 0xc3cf80910f2e 0x11041f1832302d2 0xc12048c7a3099a 0x63c44c831512b2)))) (q (q (q (w 0x3f61e6847d0e5a 0x9c07e8017084d 0xe843c682cb02d2 0x1e5c09287a30122) (w 0x5e266844107c6 0x109427b808b1531 0x24604f840a8117 0x81a04fc14f0051)) (q (w 0x4f409f831301ce 0xdfc1fe40e787da 0x1862cc84c300c2 0x4960f681710265) (w 0x27b2099c47b03f1 0x31402880d90c9e 0x1462bc822b0d22 0x27613281850139))) (q (q (w 0x213c2b483811541 0x57a0b8c82710ce 0x52a0afc04f009a 0x52e4aa83630496) (w 0x1d220fcc45d16ad 0x78c251420781b2 0x25542cc812a83c7 0x239405c412b91aa)) (q (w 0x4640d880468413 0x2e2023c0b9023e 0x6ac0924211844a 0xa3c19381be8357) (w 0x88612288930cfe 0x5a2113c20900c9 0x224c06942299126 0x194003878d0646))))))) (q (q (q (q (q (q (w 0x662115c461001a 0x1c115879f0006 0x7f40f3422b844e 0x1fd40d483108473) (w 0x88431781b9027a 0x12dc3c682cb0472 0x22cc001850d07e6 0x63c1aa879f09ce)) (q (w 0x14b20d4c61d001e 0x158c28988d502ca 0xdec08c80eb03da 0x18620b2c47b15be) (w 0x52c2bf809b0b32 0x2f418182451126 0x133411b850f024a 0xd540b284b709b2))) (q (q (w 0xfc409c409b831e 0x15fc145852d0056 0x2f418185630a26 0x133411b850f024a) (w 0x26c0848239096e 0x11341aa861d0352 0x3c3c9818f076e 0x26c3bf878e8137)) (q (w 0x13c007818f0f46 0x5a403282270456 0xc740f3878e8137 0x8dc069804f1132) (w 0x136407e8624809f 0x193405e810b032a 0x5c1658251060a 0xc8c3c7878d0c3a)))) (q (q (q (w 0x9c4498bcb062a 0x1e5c0b4843f06aa 0x144c593836081fb 0x15fc11e8a1f0c32) (w 0x142c28780bd0836 0x42425b84cd0346 0x5a41aa861d0472 0x2f45e5878e817b)) (q (w 0x13c0c4830301fa 0x3f63cb81690f26 0xa34215814f0129 0x1064013824517b2) (w 0x61c28683f3017a 0x5a43c981890606 0x25411b862e812b 0x139c51c878f0c3a))) (q (q (w 0x5a43cb80fd0f3e 0x1e3c18e8032812b 0x16540fe81b9002e 0x5343d18797012a) (w 0x1941aa809b000e 0x226c3d34033844e 0x5044fa85e0812b 0xf43df82b10146)) (q (w 0xd741ad828d012e 0x209c03f885900ba 0xd5400787490ad2 0x15c203fc7a70ac6) (w 0xc5419187bf0596 0x1f642b1807f0137 0x15c01e407f812a 0xd6c14681ad04ce))))) (q (q (q (q (w 0x13c42f0403d8292 0xc6a025c04b1856 0x2a40e681d7014a 0x144c593804b104e) (w 0xd6c04b80c7007a 0x3404a87d906ba 0x1fc44687bf089a 0xf63d3800f0e92)) (q (w 0x75c063821b0635 0x196a025c44d0152 0x144c0258c2b0c72 0x1efc006803d0136) (w 0x2543ec807f111a 0x219c3d3800f0e92 0xce03282270066 0x2d7432d85c30185))) (q (q (w 0x6941b3403d8a26 0xa9c07581c7159a 0xcdc1658601124a 0x12e305800b0e92) (w 0x254c2808255038d 0x9cc0ae82d703a6 0x216402587d90566 0x2c3a48bdd007a)) (q (w 0xcc3f8881105c2 0x554433851304be 0x1f6433d87be807b 0xb64025c2b30562) (w 0xf601987f1007a 0x144c2a780030755 0x16c259820f0f7e 0x1efa02bc1ff104e)))) (q (q (q (w 0xd9c18a833f11ea 0x88c0ff80570026 0x3940e688270afa 0x674000805783ae) (w 0x834361874906ce 0x19bc0058083066e 0xac415b87d90f7e 0x74c07282d90566)) (q (w 0x1fc440881d703b6 0x219c019803d05ba 0x16e472875a807b 0xb2c106807b16d1) (w 0x1fa4007879e80f7 0x185417c863e80ff 0xbac0758261079a 0x22e43cf8899055e))) (q (q (w 0xabc16382d10f1e 0xd540268093001e 0xd740c080dc8107 0x1c6c1aa804d0126) (w 0x20e007808305a6 0x7c204ac00f0f4d 0x25404180978646 0x20e00782cb0f1a)) (q (w 0x63c1ae831d03e1 0x20c3c7809502d2 0xb1c05c4083801e 0x20c1aa804d0126) (w 0x25608787d88107 0x284a030c41b00c1 0x24bc112409b8592 0x1efc18a80950646)))))) (q (q (q (q (q (w 0x84412e884e8147 0xd8c0c985e0814b 0x30e06e8794817b 0x137c05e81890146) (w 0xd423e81f70206 0x254190892f014a 0x21640c2800d0f7e 0x28e43383150066)) (q (w 0xa0417d82310381 0x22343d340bd82b2 0x1efc04a892f014a 0x7fc04685bd017a) (w 0xc540518b5d0752 0xfc013852b0066 0x158c2898173076e 0x28e4978210811b))) (q (q (w 0x564052c9730171 0x1e9c05ec0a3012a 0x2343a481fb001e 0x14ac0198315004e) (w 0x5645a08032811b 0x472052c0a50bda 0x7440ec84890ca2 0xa4404086bb0256)) (q (w 0x91406f4081809a 0x2e2040c18f0102 0x28c0408867014e 0x2541918321063e) (w 0x3c3d380a50f7e 0xc54408874903f6 0x1a5402a4081904e 0xa4425581c508a2)))) (q (q (q (w 0x269c1b18321063e 0x213c0c484c106ba 0x3202ac0d901a2 0x213c02a87bf04b2) (w 0x9d45bf405581b2 0x12f44c28453086a 0x219c4c083810ad2 0x20443488051104e)) (q (w 0xa4c06c884f01a2 0x1541314051818a 0x14202ac0d9019e 0x14602a87f10552) (w 0xcc02ac0070fe1 0x2960de82fc8147 0x3760ac818d05fd 0x3f6433803303e1))) (q (q (w 0x1fb2081c1a5010d 0x3f643380fd0cae 0x49a036c20500d9 0x37417e80eb03fe) (w 0x3760ac82cb031a 0x292084c18d04b5 0x67a052c159041a 0x27d43d3410b8586)) (q (w 0x2d60ac80b4821f 0x3440bc8987104d 0x98c07e8093006a 0x1e9a092c7490fe2) (w 0x1d24446812781b2 0x2ec04287948257 0x56403b801d035a 0x178200ec00d08c2))))) (q (q (q (q (w 0xd6c138819102fe 0x144c046865b06ba 0x2a40e6802e810b 0x742b18085104e) (w 0x1efc00680d90f4e 0x1d24092844d0256 0x763f8826301fa 0x13404982090f4d)) (q (w 0x7c43f8801d001e 0x223c08487d8803b 0x6dc08787bf035a 0xd43d3844d03ae) (w 0x743f880d1005f 0x1e32026c0fd04c6 0x1e9a042c72f001e 0xd72046c00f01be))) (q (q (w 0x2340fd40818102 0x7c43f8804d0e92 0x3f40f8802e809b 0xf3a017c01d04c6) (w 0x472020c3d50082 0x2360e883bd0912 0xdec28784190081 0x102054c5631542)) (q (w 0x143c22a841906f6 0x24bc0ba40418982 0x224c18a8095117e 0xa3c14881be8177) (w 0x1dc33580ba81a3 0x62426080a90316 0x2a602e81f10afa 0xd8c1ae832101a1)))) (q (q (q (w 0x62c33587bf0a1e 0x130405485990082 0x62402e80d90126 0xbc0f8857d076e) (w 0x3f4131801d009a 0x2a622681308083 0x2060c483b70101 0x62c03b85730171)) (q (w 0x15f405480930102 0xbc02681f10082 0x9c413404184c6 0x1040f881708103) (w 0x13413184c1089a 0x2a406c80928153 0x69c10f40a9805e 0xb0c3358571014a))) (q (q (w 0x10640b340a58316 0xd8c14685db0012 0x16642cb88110f7e 0x1dc05280a90b2a) (w 0x6240f88081029e 0x3f4017804d003a 0x232040c04104c6 0x24045826d070a)) (q (w 0x137c285850d0976 0x1efc49783210382 0xc543a480f3012a 0xa4403088930b66) (w 0x15a40c48245051e 0x13da004c0270316 0x1064286816702c6 0xa3c14885db1126))))))))) (q (q (q (q (q (q (q (w 0x165c4088245051a 0x1dc00485950b32 0x7c44138027029e 0x740c480fd0102) (w 0x104131802f009a 0x760f887f08013 0x40a004c3ad0012 0x28c00440138026)) (q (w 0xbe0b48268804f 0x10601386570079 0x5b4004803300e9 0x1d603d8012809b) (w 0x2063ee800102b5 0x640880010e91 0x24017c033005d 0x236091815a8117))) (q (q (w 0x91a04ac6570e91 0xca42c889430376 0xcc47280c88147 0x29632b804d0012) (w 0x29402688e500d5 0x28e15d80a2814b 0x2422680650119 0x60c037408d809a)) (q (w 0x236052808d00df 0x120449380c509d5 0x209c42c857d00ba 0x195c3df89870006) (w 0x3f4154800b01aa 0x234052804d0012 0x294037808d012a 0x138c1398a08811b)))) (q (q (q (w 0x164415c8145065a 0x190c472807c812b 0x21da03ec04d011a 0x11ec1ea826b0832) (w 0x2a61bd83b70afa 0x165c308801b0a05 0x2a43f085430092 0x6c413c80250cc6)) (q (w 0x47c3ac80ed008a 0x24c06680e10232 0xc0c00187e90fba 0x6e004818301fa) (w 0xb1430e856d0c11 0x1f8403080950f86 0x10fc00d81a1050a 0x13407e80030fd2))) (q (q (w 0x24c052807d0306 0xcc3f887dd011a 0x42c3d6401b8012 0x2401980930036) (w 0x213a00dc04d011a 0x23400d865700b6 0x6e004802f009a 0x3f2012c0070e91)) (q (w 0x2c5c0402f96fe 0x158c020404980aa 0x15401282bf04a6 0x2403280fd0092) (w 0x5e43d34025911a 0x1060b58657104e 0x1b453d81530c5d 0x7f40f5820100de))))) (q (q (q (q (w 0x243f8879102b6 0xb7a024c01b11b6 0x7ac10b802d0136 0x195c41387a70afa) (w 0xb600d80410092 0x5ac32b825d0f4d 0x17c109404181fa 0x80410181c300d2)) (q (w 0x7ac2ca806b01b6 0x195c3d3802f130e 0xb41db80410092 0x9400d80fd11b6) (w 0x11b2012c00900ca 0xbe253802d8396 0x10642786570125 0x2e43ac4025804a))) (q (q (w 0x13606580c28093 0x22a02fc0690679 0x1862268025804a 0x195c3a480d30049) (w 0x1a6030884e80cb 0x132035c0890231 0x1604247406d8482 0x1b600d806c80fb)) (q (w 0x14bc26381cf00f9 0x15a428b81b3074e 0x137c413823b08ee 0xdbc0ef80eb01da) (w 0x149c4a185910146 0x1f6430a8329065a 0x10fc03081a100da 0xac4561800310b2)))) (q (q (q (w 0x16c3d380090116 0x19407e80690f7e 0x1f62b1803c80db 0x16c3d3800900da) (w 0x872034c0fd00d2 0x872036c33700ea 0xdbc285831502ee 0x22c00d800909c6)) (q (w 0x22600d822e80eb 0x131a046c3fb0631 0x18f45528147000a 0x1b842df86a30a9a) (w 0x125c04684c90c5a 0x94c289856309c2 0xacc561861505c2 0x22c089806d0fb2))) (q (q (w 0x213c06f87a70012 0x3f400d806900c2 0x2cc203408d80ca 0x15c270852d01c6) (w 0xc0416d85130ac6 0x2642cd8683000a 0x134437686a70d82 0xb8426a83dd091e)) (q (w 0xacc561861501ca 0x3f4089806d0fb2 0x37c3d3808d00ea 0x22c0328061109e) (w 0x1600d80690012 0x158c2b484d7104d 0x87402f820080af 0x143c46a8177039a)))))) (q (q (q (q (q (w 0x3f42ca828b07f2 0x17e00d80e50116 0x137c0ab810d0965 0xfc41bf8509104e) (w 0x17c4aa852d039a 0x21643058075000a 0x213c072808d12a2 0x1b43ec861500c2)) (q (w 0x2400d80570226 0x1a412985130116 0x132002c0fd00ca 0x16fc31e831512e6) (w 0x21643058253000a 0x1f6430a808d12a2 0x213c08980e500da 0x19400d806900c2))) (q (q (w 0x204432b80090116 0xcc3f840058cae 0x1e42026c0050012 0x134019800701be) (w 0x18400280930012 0x213c02d87a6800b 0x15e32b804d80c2 0x6c12b828b0b45)) (q (w 0x140c180090606 0x8e43e1405b8116 0x160402fc93d065a 0x2400d805b0afe) (w 0xa542de805e80b7 0x6c0fe80090bb6 0x17c200809080bf 0x7f40a782010406)))) (q (q (q (w 0x4cc045801b11b6 0x22c3d680030fd2 0x15f411f405f8012 0x7ac04580050306) (w 0x18d417440658036 0x6d40d985e90a9a 0x123c34e806b03ba 0x2418180610036)) (q (w 0x144c04580050306 0x3a2034c0fd0ac6 0x1f841bf80690c22 0x80c11680f100ca) (w 0x7f44aa802b0a5a 0x243d688db00b6 0x144c3c8801b03d6 0x7ac02f80fd0ac6))) (q (q (w 0x56c026801b0f22 0x184020800900ae 0x6c01087a68057 0x1e4200dc6570056) (w 0x6e015801b0112 0x6c3ce80890055 0x4045401b80c2 0x20432b80050012)) (q (w 0x6c002808b0012 0x6e32b8127000b 0x1400d80d90f21 0x209c2b4803c8037) (w 0x216400480fd00a6 0x1f4004808b0006 0x195c3df800901fa 0x6c02a801b000a))))) (q (q (q (q (w 0x6c00580048037 0x36401387908037 0x16012801b000a 0x2042004c0330011) (w 0x2400287dd0cae 0x115c0fc861e800b 0x2841cd81350416 0x257c0f9853d06a6)) (q (w 0x44c0028043002a 0xa43ec40098f4e 0x2410387a6802b 0x52403c812e8013) (w 0x1dc207401b800a 0x15ec0024021800a 0x9e1ca8004804b 0x12015c1f30009))) (q (q (w 0x15e400240338b52 0x1062d68004807b 0x12026c51f0009 0x150400240538a42) (w 0x16e29d800480af 0x1202fc5390009 0x7d400240618736 0x1a60f2800480cb)) (q (w 0x12035c53d0009 0x2dc002406d8432 0x1de2ce800480eb 0x1203cc5930009) (w 0xd24002407d894a 0x22609680048103 0x12038c0710009 0x18a4002408b873e)))) (q (q (q (w 0x24611a8004811b 0x1204ac8170009 0xd440024099876a 0x2861d780048137) (w 0x12051c58f0009 0x48400240438086 0x2a620a8004814b 0x12059c32b0009)) (q (w 0x157400240b781ee 0xc601880048177 0x12061c2a50009 0x302400240c98222) (w 0x7e00f80048197 0x12068c1010009 0x45c00240a7814e 0x18e031800481b7))) (q (q (w 0x12071c1290009 0x45400240e581ea 0x3b6097800481d3 0x12078c1af0009) (w 0x58400240198032 0x3d60cd800481e7 0x1207bc0f90009 0x159400240f982de)) (q (w 0x4060f4800481fb 0x12011c0230009 0x41400241038276 0x163278004820b) (w 0x122076c14901d9 0x38a024c0e1019a 0x55400440e38c4e 0x42e45280988213))))))) (q (q (q (q (q (q (w 0x1fc2086c1ab0101 0x1174317410f801e 0x422088c1fd003e 0x20c0474113814a) (w 0x10c00f879f0c9a 0x734001888b0056 0x23c16e878c811f 0x56a047c02b039a)) (q (w 0x424089808f0cae 0xeb4047c10902d2 0x1d24004800f0fe2 0x3d608880f48227) (w 0x23e04781f10225 0x1fc2088c01b02b5 0x24047800f0036 0x3e2004c08f0222))) (q (q (w 0x260478009003e 0x23a07cc02b0131 0x8a004c0090042 0x424047c009016e) (w 0x38c06b83e88213 0xb2071c441026e 0x10c23e81a10b1a 0x8dc078402d8012)) (q (w 0x38c06b802c81e3 0x2402181a1087e 0x1e34258878e805b 0x43421f80d9000e) (w 0x424016800908fa 0xb400380c0805b 0x5a400480d90212 0x23c08481f10212)))) (q (q (q (w 0x137c55f863a8013 0x172405f85bd096a 0x22c032837308b2 0x53c04c80a100be) (w 0x11142ff83e30012 0x42a016c1a10086 0xb431387a702f6 0x39c09e8142805b)) (q (w 0x104016827c80bf 0x172401c80da805b 0x54004862700be 0x12c03782db039a) (w 0x1e9c42787490f7e 0xb413e81a1029e 0x36a00ac0090086 0x25e422a81cd06f6))) (q (q (w 0x5425b87a7109e 0x10c04f40158012 0xb63c7878d0342 0x41c02c8397010d) (w 0xaec04d82bd0512 0x10c240811b08b2 0x10c0a7808a8073 0x1f2025c3e30012)) (q (w 0x1660a780bb061e 0xe622280390095 0x1efc3ec817d015d 0x24016884f1022) (w 0x5401c827c805b 0xaa402c40398082 0x9f40d0802d027e 0x26200ac0150072))))) (q (q (q (q (w 0x1efc3d3888b039a 0x3e400ac01500ee 0x189c16285fe805b 0x1dc01484450fb2) (w 0x1efc0d08043029e 0x5613e8015005a 0xb600480350fe1 0x5401ac0cf0fe1)) (q (w 0xe632b80158012 0x1d6422382d301a1 0x1f0c052806900ca 0x684021814f0052) (w 0x2ac3d680030fd2 0xe0048039002a 0xc014c04300e9 0xb4001c3ad002a))) (q (q (w 0xb60558150802b 0x5600180150012 0x28a01cc0090261 0x314105837301d2) (w 0xac03580090062 0xc01c814f0086 0xa400a4003802a 0xd40e380038006)) (q (w 0x5600182630012 0x52014c0ef0f21 0x6c001c00302d2 0x240af87f1002b) (w 0x6c01080028037 0x8c02e80c28037 0x6e001801b0043 0x6b4076809b1469)))) (q (q (q (w 0x6a011c2c30292 0x6c10a8791000e 0x8a004c009002a 0xe00180090042) (w 0x17cc2fd804d01fd 0x1ec0098b7a8013 0x9407b4013866e 0xdc4fb4015804e)) (q (w 0x2400885ff0112 0x11ec26684d9005e 0x7c21f80810c16 0x3840024011804e) (w 0xb6200dc0f5019a 0x8632b87a7049a 0x2c3d3801301f5 0x2c3d380010042))) (q (q (w 0x78402d40018042 0x195c000400b80a6 0x7544474001875a 0x600081c68027) (w 0x3f403c80730fb1 0xeb45c080010cae 0x221a000c0010152 0x244036837b008a)) (q (w 0x43c3d340218006 0x40a840238002 0xcc449804e804b 0x940428323001e) (w 0x5a4000815b0046 0x96000815b0046 0x24c01480070045 0x40ad8025004f)))))) (q (q (q (q (q (w 0x56c0a88022804b 0x28fc3c740298002 0xbe00780f1020a 0x1c6c056855f0231) (w 0x5c04a805700ca 0x1e3c1478291064e 0x39451f88b10452 0x44305843f009e)) (q (w 0x63c00f82e108c2 0x56c007802f0106 0x16f403840118002 0xd8c14682910856) (w 0x14341f9841917b2 0xbc008807f09ce 0x63c0198025007a 0x5a4014800f0f26))) (q (q (w 0x9c000815b0046 0x32a007c00102b6 0x400f80c9127a 0x46000800f0fe2) (w 0x5e000801b03dd 0x11c18a88ef0f7d 0x914075828f1126 0x37c08088270232)) (q (w 0x40c788110092 0x940598048804b 0x44000803d002e 0x5e000800f02b6) (w 0x37a012c2330091 0x56c3df83231326 0xac01e80250002 0x5c0818169001e)))) (q (q (q (w 0x32a008c0010022 0x1bc000801f032e 0x24c0ad800f0192 0x4008813102be) (w 0x4008815f00ce 0x3c000801c801f 0x5e01187488023 0x7600185670041)) (q (w 0x5c00fc00f03e1 0x2f2010c0df002f 0x624007835d062a 0x4400b801b0042) (w 0x5c05380b88037 0x78c3df40238022 0xa3414780b9008e 0x6244088827048a))) (q (q (w 0x6c00b803d0046 0x3c0f880110042 0x7e00f87488037 0x1a043df401b8036) (w 0x2d40c080b102d2 0x3c046803f013a 0x84041801b002e 0x4600f80030022)) (q (w 0x4400781f10261 0x1543c8400f8002 0x34c00740118002 0x6e0cc800e802f) (w 0x7442c847d09e5 0x3cc02d80610012 0x209c01e80190122 0x400a803f0082))))) (q (q (q (w 0xea004c003001e 0x3c020803d0016 0x722004c009000e 0x30c406e87d90026) (w 0x2f7444687bf001a 0x204405b88270ace 0xc00480110f4e 0x25c4494003801e)) (q (w 0xc00b80110036 0x3c06c8003000e 0x1e00087f08007 0x113418d806302a9) (w 0x5a43d3800f018e 0xe00780d90006 0x98a004c02d02d1 0x1c0558003019e))) (q (q (w 0xc00080090006 0xe062800e8003 0x3a003c0d5001d 0x1c1b9400980a2) (w 0x400182430122 0x1403a80088017 0x2c0008003000e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h3 h28 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R u101 Z1935 101),(R u121 Z3036 121)⟩,⟨(R u71 Z328 71),(R u71 Z1167 71),Z2258,Z3384⟩,⟨Z522,(R Z1391 u92 92),Z2433,Z3868⟩,⟨Z770,Z1726,(R u37 Z2703 37),Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4107,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u84 Z1017 84) u92 92),(R Z2034 u56 56),(R u121 Z3143 121)⟩,⟨(R u71 Z366 71),(R u120 (R u84 Z1221 84) 120),(R u37 Z2291 37),Z3500⟩,⟨(R u74 Z574 74),Z1559,(R u121 Z2523 121),Z3928⟩,⟨Z796,Z1761,(R u120 Z2783 120),Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4129 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R u57 Z1254 57),Z2342,Z3645⟩,⟨(R Z647 u69 69),Z1586,(R Z2593 u122 122),Z3952⟩,⟨(R u65 Z845 65),(R (R Z1839 u44 44) u164 164),Z2819,Z4049⟩⟩,⟨⟨⟨Z267,(R Z4151 u62 62),Z267,Z267⟩,Z1121,Z2170,Z3318⟩,⟨(R u74 Z486 74),Z1341,Z2383,Z3745⟩,⟨(R u7 Z723 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3971⟩,⟨(R u84 Z891 84),(R u101 Z1890 101),(R u57 Z2925 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4091,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u84 Z945 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z3040 121)⟩,⟨Z334,(R u71 Z1174 71),Z2267,Z3390⟩,⟨Z529,(R (R Z1469 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩,⟨Z774,Z1730,(R u37 Z2716 37),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4113,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u84 Z1021 84) u92 92),(R u120 Z2056 120),Z3155⟩,⟨(R u71 Z370 71),(R u120 (R u84 Z1226 84) 120),(R u101 Z2310 101),Z3506⟩,⟨Z581,Z1566,Z2537,Z3939⟩,⟨Z802,Z1773,(R u120 Z2790 120),Z4033⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,Z1077,(R u121 Z2109 121),Z3263⟩,⟨(R u74 Z472 74),(R u121 Z1271 121),(R Z2354 u62 62),Z3665⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1594,Z2613,(R Z3958 u62 62)⟩,⟨(R u65 Z856 65),Z1855,(R u120 Z2833 120),Z4053⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,(R Z1128 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u74 Z491 74),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2389,Z3756⟩,⟨(R u71 Z742 71),Z1659,(R u60 Z2661 60),Z3975⟩,⟨Z899,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57)⟩,⟨(R u7 Z339 7),Z1196,(R Z2275 u124 124),Z3430⟩,⟨Z541,(R Z1496 u94 94),Z2488,Z3913⟩,⟨Z778,Z1750,(R u101 Z2745 101),Z4019⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u57 Z2067 57),Z3211⟩,⟨(R u1 Z401 1),(R u57 Z1239 57),(R u101 Z2317 101),Z3550⟩,⟨Z599,Z1572,(R (R Z2565 u58 58) u178 178),Z3944⟩,⟨Z811,Z1813,(R u120 Z2794 120),Z4037⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4139,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1095,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u74 Z478 74),(R u121 Z1279 121),Z2366,Z3689⟩,⟨(R u74 Z691 74),Z1603,(R (R Z2619 u59 59) u179 179),Z3963⟩,⟨Z871,Z1868,(R u128 (R u120 Z2893 120) 128),Z4057⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1139 7),Z2219,Z3328⟩,⟨Z499,Z1378,Z2401,Z3818⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u120 Z2679 120),Z4000⟩,⟨(R u84 Z904 84),(R u37 Z1906 37),(R u121 Z2938 121),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z999 84),Z2011,(R u121 Z3136 121)⟩,⟨(R u7 Z343 7),(R u120 (R u84 Z1215 84) 120),(R u37 Z2284 37),Z3471⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1555,(R u57 Z2499 57),Z3920⟩,⟨Z790,Z1754,Z2772,Z4023⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4121,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1054,(R u57 Z2080 57),Z3231⟩,⟨(R u74 (R u65 Z418 65) 74),(R u57 Z1248 57),Z2330,Z3632⟩,⟨Z628,Z1581,(R Z2588 u122 122),Z3948⟩,⟨(R u1 Z825 1),Z1819,Z2798,Z4041⟩⟩,⟨⟨⟨Z185,(R Z4145 u62 62),Z185,Z185⟩,(R (R Z1101 u30 30) u150 150),(R u74 Z2156 74),(R u128 Z3306 128)⟩,⟨(R u74 Z482 74),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z2372,Z3703⟩,⟨(R u7 Z714 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2643,Z3967⟩,⟨Z883,(R u37 Z1882 37),(R u128 (R u120 Z2903 120) 128),(R Z4063 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1149 7),Z2250,Z3359⟩,⟨Z512,Z1387,Z2414,Z3824⟩,⟨Z761,(R u101 (R u65 Z1704 65) 101),(R u120 (R u84 Z2686 84) 120),Z4004⟩,⟨Z908,(R u37 Z1911 37),(R u121 Z2942 121),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨(R u71 Z331 71),(R u71 Z1169 71),Z2260,Z3385⟩,⟨Z523,(R Z1392 u92 92),Z2435,Z3896⟩,⟨Z771,Z1727,(R u37 Z2710 37),Z4009⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1018 84) u92 92),(R Z2035 u56 56),(R u121 Z3144 121)⟩,⟨(R u71 Z367 71),(R u120 Z1223 120),(R u37 Z2294 37),Z3501⟩,⟨(R u74 Z576 74),Z1560,(R u121 Z2525 121),Z3930⟩,⟨Z797,Z1762,Z2784,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R u121 Z2100 121),(R u128 Z3246 128)⟩,⟨(R u74 Z467 74),(R u121 Z1265 121),Z2344,Z3651⟩,⟨Z652,Z1590,Z2594,Z3953⟩,⟨(R u65 Z849 65),(R (R Z1842 u44 44) u164 164),Z2824,Z4050⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4152,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1124 u94 94),Z2183,Z3319⟩,⟨(R u74 Z487 74),Z1353,Z2385,Z3746⟩,⟨(R u7 Z725 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2649 60),Z3972⟩,⟨(R u84 Z892 84),(R u101 Z1891 101),(R u57 Z2926 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z3041 121)⟩,⟨(R u7 Z336 7),(R u71 Z1175 71),(R Z2270 u124 124),Z3424⟩,⟨Z535,(R (R Z1470 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3906⟩,⟨Z775,Z1732,(R Z2722 u181 181),Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R u120 Z2057 120),(R u128 Z3186 128)⟩,⟨Z386,(R u120 (R u84 Z1227 84) 120),(R u101 Z2311 101),Z3519⟩,⟨(R u74 Z585 74),Z1568,Z2541,Z3941⟩,⟨Z804,(R Z1787 u3 3),(R u120 Z2791 120),Z4034⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4134,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1088,Z2112,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u74 Z473 74),(R u121 Z1274 121),Z2356,Z3666⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1595,(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨Z859,Z1865,(R u120 Z2837 120),Z4054⟩⟩,⟨⟨⟨Z290,(R Z4160 u62 62),Z290,Z290⟩,Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3324⟩,⟨Z493,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2392,Z3757⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),(R Z3978 u62 62)⟩,⟨(R u84 Z901 84),(R u101 Z1899 101),(R u121 Z2935 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨(R u7 Z340 7),(R (R Z1205 u20 20) u56 56),Z2276,Z3445⟩,⟨Z546,(R Z1498 u94 94),(R u57 Z2490 57),Z3914⟩,⟨Z780,Z1751,Z2748,Z4020⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4118,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1032,(R u57 Z2070 57),Z3225⟩,⟨(R u1 Z402 1),(R u57 Z1242 57),(R u101 Z2320 101),Z3551⟩,⟨Z605,Z1574,(R (R Z2567 u58 58) u178 178),Z3945⟩,⟨(R u1 Z814 1),Z1814,(R u120 Z2795 120),Z4038⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,(R (R Z1097 u30 30) u150 150),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u74 Z479 74),(R u121 Z1280 121),Z2367,Z3690⟩,⟨(R u74 Z696 74),Z1604,(R (R Z2620 u59 59) u179 179),Z3964⟩,⟨Z873,Z1869,(R u128 (R u120 Z2894 120) 128),Z4058⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1145 7),Z2220,Z3351⟩,⟨Z500,Z1381,Z2404,Z3820⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u120 (R u84 Z2680 84) 120),Z4001⟩,⟨(R u84 Z905 84),(R u37 Z1907 37),(R u121 Z2939 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1000 84),Z2022,(R u121 Z3137 121)⟩,⟨(R u7 Z344 7),(R u120 Z1217 120),(R u37 Z2285 37),Z3488⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1556,(R u57 Z2503 57),Z3922⟩,⟨Z791,Z1755,(R (R Z2777 u56 56) u62 62),Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u57 Z2083 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u57 Z1250 57),Z2333,Z3635⟩,⟨Z631,Z1582,(R Z2589 u122 122),Z3949⟩,⟨(R u1 Z828 1),Z1822,Z2799,Z4043⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4146,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1102 u30 30) u150 150),(R u74 Z2158 74),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u74 Z483 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2374,Z3704⟩,⟨(R u7 Z719 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2644,Z3968⟩,⟨Z884,(R u37 Z1885 37),(R u120 Z2908 120),Z4064⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1158 71),Z2251,Z3372⟩,⟨(R Z514 u3 3),(R Z1388 u92 92),Z2415,Z3825⟩,⟨Z764,Z1712,(R u84 Z2689 84),Z4005⟩,⟨Z910,(R u37 Z1913 37),(R u121 Z2943 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4089,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z938 u3 3) u20 20),Z1957,(R u121 Z3038 121)⟩,⟨(R u71 Z332 71),(R u71 Z1171 71),Z2262,Z3386⟩,⟨Z525,Z1393,Z2439,Z3898⟩,⟨Z772,Z1728,(R u37 Z2712 37),Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4109,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1019 84),(R u120 Z2049 120),(R u121 Z3149 121)⟩,⟨(R u71 Z368 71),(R u120 Z1224 120),(R u101 Z2304 101),Z3503⟩,⟨Z577,Z1562,(R u121 Z2529 121),(R Z3936 u62 62)⟩,⟨Z798,Z1763,Z2786,Z4029⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u128 Z3247 128)⟩,⟨(R u74 Z469 74),(R u121 Z1268 121),Z2347,Z3661⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1591,Z2601,Z3954⟩,⟨(R u65 Z853 65),(R (R Z1843 u44 44) u164 164),(R Z2829 u56 56),Z4051⟩⟩,⟨⟨⟨Z284,Z4153,Z284,Z284⟩,(R Z1126 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u74 Z488 74),Z1355,Z2386,Z3752⟩,⟨(R u71 Z739 71),(R u128 Z1641 128),Z2650,Z3973⟩,⟨(R u84 Z894 84),(R u101 Z1895 101),(R u57 Z2927 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),(R Z3050 u124 124)⟩,⟨(R u7 Z337 7),Z1182,(R Z2272 u124 124),Z3425⟩,⟨Z538,(R (R Z1471 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨Z776,Z1734,(R u101 Z2736 101),Z4017⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4115,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1023,Z2059,(R u128 Z3187 128)⟩,⟨Z387,(R u120 Z1228 120),(R u101 Z2313 101),Z3545⟩,⟨(R u74 Z587 74),Z1569,(R (R Z2562 u58 58) u178 178),Z3942⟩,⟨Z806,(R Z1788 u3 3),(R u120 Z2792 120),Z4035⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4135,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1089,Z2117,(R u128 Z3293 128)⟩,⟨(R u74 Z476 74),(R u121 Z1276 121),Z2361,Z3668⟩,⟨Z682,Z1597,(R (R Z2616 u59 59) u179 179),Z3961⟩,⟨Z864,Z1866,(R u120 Z2841 120),Z4055⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,(R u7 Z1135 7),Z2217,Z3325⟩,⟨Z496,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3810⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),Z2676,Z3979⟩,⟨(R u84 Z902 84),(R u101 Z1901 101),(R u121 Z2936 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨(R u7 Z341 7),(R u84 Z1209 84),(R u37 Z2278 37),Z3446⟩,⟨Z551,Z1553,(R u57 Z2493 57),Z3916⟩,⟨Z785,Z1752,Z2753,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1049 u5 5),(R u57 Z2074 57),Z3226⟩,⟨(R u1 Z405 1),(R u57 Z1244 57),Z2325,Z3610⟩,⟨(R Z621 u5 5),Z1579,Z2577,Z3946⟩,⟨(R u1 Z819 1),Z1817,Z2796,Z4039⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4141,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1098 u30 30) u150 150),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u74 Z480 74),Z1288,Z2368,Z3696⟩,⟨(R u7 Z710 7),Z1606,Z2641,Z3965⟩,⟨Z881,Z1870,(R u128 (R u120 Z2900 120) 128),Z4059⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1146 7),Z2221,Z3352⟩,⟨Z503,Z1384,Z2408,Z3821⟩,⟨Z754,(R u101 (R u65 Z1698 65) 101),(R u84 Z2683 84),Z4002⟩,⟨(R u84 Z906 84),(R u37 Z1908 37),(R u121 Z2940 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1002 84),Z2026,(R u121 Z3138 121)⟩,⟨(R Z360 u136 136),(R u84 Z1219 84),(R u37 Z2287 37),Z3491⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1557,(R u121 Z2516 121),Z3924⟩,⟨Z794,Z1758,(R u120 Z2780 120),Z4025⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1060,Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u57 Z1251 57),Z2336,Z3641⟩,⟨Z635,Z1584,(R Z2591 u122 122),Z3950⟩,⟨(R u65 Z840 65),Z1831,Z2806,Z4044⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4147,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1103,(R u74 Z2161 74),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u74 Z484 74),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z2375,Z3742⟩,⟨(R u7 Z720 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2645,Z3969⟩,⟨(R Z885 u20 20),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4065⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1161 71),Z2253,Z3373⟩,⟨(R Z515 u3 3),(R Z1389 u92 92),Z2420,Z3854⟩,⟨Z765,Z1723,(R u120 (R u84 Z2692 84) 120),Z4006⟩,⟨Z915,(R Z1931 u166 166),(R u121 Z2944 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4090,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z940 u3 3) u20 20),Z1958,(R u121 Z3039 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1172 71),Z2264,Z3388⟩,⟨Z526,Z1447,Z2450,Z3902⟩,⟨Z773,Z1729,(R u37 Z2714 37),Z4011⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u84 Z1020 84) u92 92),(R u120 Z2054 120),(R u121 Z3150 121)⟩,⟨(R u71 Z369 71),(R u84 Z1225 84),(R u101 Z2307 101),Z3505⟩,⟨Z579,Z1563,(R u121 Z2532 121),Z3938⟩,⟨Z801,Z1765,Z2788,(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z156,Z4132,Z156,Z156⟩,Z1076,(R u121 Z2106 121),Z3253⟩,⟨(R u74 Z470 74),(R u121 Z1270 121),(R Z2353 u62 62),Z3663⟩,⟨(R (R Z674 u10 10) u142 142),Z1592,Z2606,Z3955⟩,⟨(R u65 Z854 65),(R (R Z1844 u44 44) u164 164),(R Z2830 u56 56),Z4052⟩⟩,⟨⟨⟨Z285,(R Z4156 u62 62),Z285,Z285⟩,(R Z1127 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u74 Z490 74),Z1358,Z2388,Z3754⟩,⟨(R u71 Z740 71),(R (R Z1653 u92 92) u94 94),(R u60 Z2655 60),Z3974⟩,⟨Z895,(R u101 Z1896 101),(R u57 Z2928 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),Z3105⟩,⟨(R u7 Z338 7),Z1184,(R Z2274 u124 124),Z3427⟩,⟨Z540,(R Z1495 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨Z777,Z1735,(R u101 Z2742 101),Z4018⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,Z2064,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z398 1),Z1235,(R u101 Z2316 101),Z3547⟩,⟨(R Z597 u92 92),Z1571,(R (R Z2563 u58 58) u178 178),Z3943⟩,⟨Z808,Z1799,(R u120 Z2793 120),Z4036⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4138 u62 62),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1092,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3294 128)⟩,⟨(R u74 Z477 74),(R u121 Z1277 121),Z2365,Z3670⟩,⟨(R u74 Z685 74),Z1598,(R (R Z2618 u59 59) u179 179),Z3962⟩,⟨Z869,Z1867,(R u128 (R u120 Z2890 120) 128),Z4056⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4167 u62 62),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),Z2218,Z3327⟩,⟨Z497,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2395,Z3816⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u84 Z2677 84),Z3999⟩,⟨(R u84 Z903 84),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z997 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3132 121)⟩,⟨(R u7 Z342 7),(R u84 Z1213 84),(R u37 Z2281 37),Z3469⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1554,(R u57 Z2497 57),Z3919⟩,⟨Z787,Z1753,Z2760,Z4022⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4120,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1051,(R u57 Z2076 57),Z3227⟩,⟨(R u74 (R u65 Z415 65) 74),(R u57 Z1245 57),Z2329,Z3613⟩,⟨(R Z625 u5 5),Z1580,Z2586,Z3947⟩,⟨(R u1 Z823 1),Z1818,Z2797,Z4040⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4142,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1100 u30 30) u150 150),(R u74 Z2152 74),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u74 Z481 74),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2371,Z3701⟩,⟨(R u7 Z713 7),Z1614,Z2642,Z3966⟩,⟨Z882,(R u37 Z1874 37),(R u128 (R u120 Z2902 120) 128),Z4060⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1148 7),Z2222,Z3353⟩,⟨Z505,Z1385,Z2409,Z3823⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),(R u120 Z2685 120),Z4003⟩,⟨Z907,(R u37 Z1910 37),(R u121 Z2941 121),Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u84 Z1008 84),Z2029,(R u121 Z3142 121)⟩,⟨(R u71 Z364 71),(R u84 Z1220 84),(R u37 Z2290 37),Z3496⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1558,(R u121 Z2519 121),Z3926⟩,⟨Z795,Z1760,(R u120 Z2781 120),Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4128 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),Z2340,Z3644⟩,⟨Z644,Z1585,(R Z2592 u122 122),Z3951⟩,⟨(R u65 Z843 65),Z1837,Z2817,(R Z4048 u62 62)⟩⟩,⟨⟨⟨Z189,Z4148,Z189,Z189⟩,Z1109,(R Z2164 u122 122),Z3317⟩,⟨(R u74 Z485 74),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2382,Z3743⟩,⟨(R u7 Z722 7),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2646,Z3970⟩,⟨(R Z887 u20 20),(R u101 Z1889 101),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1163 71),Z2256,Z3382⟩,⟨(R Z519 u3 3),(R Z1390 u92 92),Z2432,Z3866⟩,⟨Z768,Z1724,Z2700,Z4007⟩,⟨Z917,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
