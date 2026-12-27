import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (lf 128105521160359) (lf 1695943) (lf 1859763)) (node (lf 1695903) (lf 3691405347) (lf 6241869851) (lf 3260687)) (node (lf 14563877015) (lf 69823216705583) (lf 8302034753247350751392) (lf 12482723847)) (node (lf 8265006124671490523280) (lf 7822338331541218279556) (lf 15638012073) (lf 139649252048936))) (node (node (lf 4630585349) (lf 128654538793122) (lf 8265082710607389065360) (lf 17114833147)) (node (lf 11879587985) (lf 34638307680279) (lf 123709890977949) (lf 3309867)) (node (lf 14832345229) (lf 105015911309471) (lf 15504007331) (lf 15301927012)) (node (lf 2751766563) (lf 360328107062231048) (lf 7315693645) (lf 116560715481146))) (node (node (lf 1237127) (lf 7449485359) (lf 6174711876) (lf 69827243663455)) (node (lf 1745049) (lf 106115288719513) (lf 69825498701915) (lf 3342667)) (node (lf 10671579287) (lf 35738289045536) (lf 61029808365639) (lf 125354526933016)) (node (lf 30239321546787) (lf 1695949) (lf 16040943847) (lf 139650862661696))) (node (node (lf 110511187435657) (lf 1450033) (lf 123709622509781) (lf 3187075)) (node (lf 100615582834835) (lf 1126002723126591642) (lf 8265145767599913156766) (lf 3309933)) (node (lf 10625756950164884619280) (lf 1859779) (lf 57731273498665) (lf 15302099044)) (node (lf 127005875298467) (lf 7315628109) (lf 129757943038128) (lf 13893173320)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 53331750395977) (lf 17114783959)) (node (lf 1140957193) (lf 1499315) (lf 16846135515) (lf 3227927)) (node (lf 1270064576834289691) (lf 96114251527134608856825886) (lf 1013430876934635680) (lf 1105987)) (node (lf 2886000675) (lf 98530627489893313900199942) (lf 7315742763) (lf 109963377180726))) (node (node (lf 1122437) (lf 4094042149) (lf 5704933395) (lf 17114816747)) (node (lf 3422740499) (lf 30239925518358) (lf 139103322218709) (lf 3277119)) (node (lf 4228128799) (lf 140200551833775) (lf 486445941139456068) (lf 17046757502)) (node (lf 6778331173) (lf 128107668906183) (lf 139104127639781) (lf 126456320278586))) (node (node (lf 22541666164741) (lf 7449600047) (lf 47834326425623) (lf 69827176546366)) (node (lf 954848893111255172) (lf 12416524441) (lf 69825364451415) (lf 3342673)) (node (lf 14966579351) (lf 106115624272048) (lf 495453140528414758) (lf 11275567144)) (node (lf 56628540153895) (lf 1794255) (lf 17114718383) (lf 1695939))) (node (node (lf 7379382255801213173892) (lf 4362477609) (lf 123709622509721) (lf 3285391)) (node (lf 118209782145171) (lf 35738356244535) (lf 53332690051153) (lf 3309935)) (node (lf 123705863954585) (lf 55531042054213) (lf 7047258185) (lf 102265856147496)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 811091) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 16913301604) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 123709085556937) (lf 16577650871)) (node (lf 3288473609) (lf 12550856883) (lf 14698569883) (lf 3277083)) (node (lf 120409073885339) (lf 106115691405471) (lf 6778806307) (lf 1105999)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 4501501009324950700074) (lf 123157516910646))) (node (node (lf 1613957) (lf 486421748326416420) (lf 14295916691) (lf 16846119099)) (node (lf 1728659) (lf 9076653869361651925142) (lf 139103322218653) (lf 3211591)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 486445941139210276) (lf 102264782405656)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 139104127590605) (lf 13087801408))) (node (node (lf 40134926016521) (lf 12819243183) (lf 47834259308566) (lf 140204578824415)) (node (lf 47830433718291) (lf 4501284810151336230954) (lf 123710025195735) (lf 3342685)) (node (lf 35736342749209) (lf 106115221553312) (lf 9076870068535266394278) (lf 1278019)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 16040927409) (lf 15033172035))) (node (node (lf 112159850864772) (lf 106114751783081) (lf 119311307448473) (lf 3211529)) (node (lf 1253401) (lf 35738356211759) (lf 53332622835744) (lf 3219847)) (node (lf 123705863938193) (lf 55531042021381) (lf 15638257893) (lf 109962437656616)) (node (lf 216195324652584968) (lf 15906611405) (lf 2056439) (lf 15034081376)))) (node (node (node (lf 1597603) (lf 10994736881380318601250) (lf 15101206729) (lf 8523833435)) (node (lf 5436219409) (lf 12550824083) (lf 53332555767885) (lf 3211559)) (node (lf 14832345243) (lf 140200686117047) (lf 15504023779) (lf 14362402902)) (node (lf 12013887651) (lf 40136939708425) (lf 16040943787) (lf 105565599039546))) (node (node (lf 188423) (lf 486421748326367244) (lf 1744981) (lf 16980590812)) (node (lf 1286291) (lf 12953526455) (lf 139103053652125) (lf 3162443)) (node (lf 10805829787) (lf 35738356260897) (lf 1044961022799544484) (lf 13892780056)) (node (lf 125905424130181) (lf 745549) (lf 69826438324271) (lf 117660629778496))) (node (node (lf 79791760605864921497911300) (lf 16040452267) (lf 9076798002144061571222) (lf 1148555360443547838)) (node (lf 47832446984211) (lf 855786745484361882) (lf 123710025162911) (lf 3318163)) (node (lf 53328528744465) (lf 811075) (lf 9076870067985174806694) (lf 1695900)) (node (lf 127005338443943) (lf 6241787981) (lf 130857723297968) (lf 15436636262))) (node (node (lf 1433745) (lf 12953460905) (lf 977398781112287384) (lf 3326221)) (node (lf 1677901832) (lf 69823350956063) (lf 123710025179297) (lf 11274616839)) (node (lf 123708011454617) (lf 117111478853765) (lf 128108608430249) (lf 117659019165736)) (node (lf 468400752277356552) (lf 647239) (lf 2056419) (lf 2064591))))) (node (node (node (node (node (lf 286725) (lf 16913170516) (lf 286725) (lf 286725)) (lf 101716705222793) (lf 1827023) (lf 1728691)) (node (lf 1695919) (lf 3691405331) (lf 6376087579) (lf 3293455)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 1013431976714764448) (lf 12483354682)) (node (lf 1335331) (lf 8412670172895966150788) (lf 1049465172316979368) (lf 102266795671606))) (node (node (lf 2483134469) (lf 128655344124075) (lf 1728595) (lf 16980599019)) (node (lf 14027202705) (lf 34638307581975) (lf 139103053766869) (lf 3277117)) (node (lf 990879889489084556) (lf 140200551866551) (lf 8634112179769926238370) (lf 15436144742)) (node (lf 55528088969251) (lf 468414498119122952) (lf 1639370194860933196) (lf 117660227125306))) (node (node (lf 1368199) (lf 7449468971) (lf 14295916741) (lf 69827243663423)) (node (lf 1286277) (lf 101717107875993) (lf 69825498701911) (lf 3178833)) (node (lf 12819095707) (lf 35738154827808) (lf 61029808365607) (lf 126454038577176)) (node (lf 56627600613411) (lf 1679555) (lf 17114718443) (lf 13423370312))) (node (node (lf 110512261177481) (lf 3288719401) (lf 119311441764553) (lf 3195139)) (node (lf 118207768879251) (lf 4362575931) (lf 9371954918371161129118) (lf 3211631)) (node (lf 106113677910173) (lf 1613893) (lf 7047274569) (lf 15436316774)) (node (lf 127005875364007) (lf 6241755149) (lf 1007715) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 53331750395921) (lf 17114783927)) (node (lf 2214731789) (lf 1532083) (lf 14832853147) (lf 3277079)) (node (lf 1270064576834265106) (lf 96114251522628260181950494) (lf 1859683) (lf 1597575)) (node (lf 3422871587) (lf 98531217785703672605851654) (lf 7449960547) (lf 13893025846))) (node (node (lf 11074084997) (lf 7315267621) (lf 6107619411) (lf 17114816731)) (node (lf 369322658980085779) (lf 34088551759894) (lf 123709890928797) (lf 3350935)) (node (lf 6375612447) (lf 140200551833759) (lf 486445941139456036) (lf 10470227992)) (node (lf 55528088969221) (lf 128107668906121) (lf 16980484325) (lf 16912957498))) (node (node (lf 40134925950981) (lf 4058562945784431853606) (lf 52232641372183) (lf 69827176415294)) (node (lf 1237015) (lf 106115288604825) (lf 69825364418591) (lf 3178845)) (node (lf 14966841503) (lf 106115624272032) (lf 468430992672604198) (lf 12215091254)) (node (lf 56628540137507) (lf 1925327) (lf 140203773485231) (lf 14228676692))) (node (node (lf 1207006482650996740) (lf 3288670225) (lf 119311441666201) (lf 3326211)) (node (lf 118209782210711) (lf 35738356244527) (lf 53332690051105) (lf 3342703)) (node (lf 123708011454623) (lf 46734143692805) (lf 7047258153) (lf 105564391079976)) (node (lf 1384489) (lf 15906513101) (lf 811059) (lf 14228774996)))) (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 3959808043) (lf 14027432137) (lf 1144050110474928310)) (node (lf 5435957257) (lf 12282388643) (lf 9224371956933029675162) (lf 3326235)) (node (lf 981871590655615122) (lf 140200686117051) (lf 7181492323) (lf 1695879)) (node (lf 15235063971) (lf 8486430125394151096454) (lf 16040960235) (lf 125356540198966))) (node (node (lf 13221798021) (lf 486415150853947404) (lf 14698602707) (lf 9372081034554964132026)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 139103053717709) (lf 3227975)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 130307766132901) (lf 105563317338136)) (node (lf 15369281699) (lf 8560262138234951729288) (lf 1135037413930598604) (lf 109964048269376))) (node (node (lf 40134926082057) (lf 16040468655) (lf 51682885550102) (lf 140203773386943)) (node (lf 30238650343447) (lf 4501284810151336230938) (lf 140202833862875) (lf 3211615)) (node (lf 53328528793625) (lf 565315) (lf 8781695141208057757862) (lf 1597596)) (node (lf 100616656707747) (lf 1053962173398220994) (lf 16040730801) (lf 15033983072))) (node (node (lf 9961593105864873607174) (lf 11879702697) (lf 123709622395033) (lf 3326217)) (node (lf 18143619768329) (lf 35738356211743) (lf 53332488618016) (lf 10201653272)) (node (lf 123708011454621) (lf 97926681079912863791333380) (lf 128108608659657) (lf 11274936360)) (node (lf 468400752277372964) (lf 15906480269) (lf 2023651) (lf 15302516836)))) (node (node (node (lf 873787397950718084) (lf 102816082649251) (lf 123709085524113) (lf 8523833403)) (node (lf 10805715081) (lf 1515685) (lf 1567305453124927564) (lf 3227943)) (node (lf 121506572230797) (lf 140200686117039) (lf 15772459235) (lf 15033171975)) (node (lf 15235113123) (lf 44535120453641) (lf 15772442795) (lf 13087752250))) (node (node (lf 319495) (lf 1433647) (lf 50583239802948) (lf 139105000063196)) (node (lf 1745043) (lf 12416639145) (lf 8265136760400524181660) (lf 3195211)) (node (lf 10805829783) (lf 35738356162593) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 15369281669) (lf 876621) (lf 69826438291503) (lf 123158187999296))) (node (node (lf 92918464454789) (lf 12819226791) (lf 9076770979996205891734) (lf 1148555359906676926)) (node (lf 47832447049751) (lf 1126004372998078634) (lf 140202833862815) (lf 3342687)) (node (lf 53330676293657) (lf 1614019) (lf 1908841) (lf 14228357204)) (node (lf 127005875314855) (lf 7315529805) (lf 1071986469257216176) (lf 2064451))) (node (node (lf 1302663) (lf 11879653521) (lf 1008925627771322520) (lf 3162383)) (node (lf 17593863946248) (lf 34638576148527) (lf 123709890961617) (lf 11275395112)) (node (lf 123708011454609) (lf 125907571875973) (lf 15638241481) (lf 123156577386536)) (node (lf 97318121824421) (lf 778319) (lf 2056403) (lf 17047347326))))) (node (node (node (node (node (lf 286739) (lf 125358687682646) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 1958095) (lf 1126035161941164210)) (node (lf 927837191354318982) (lf 3959840803) (lf 14967087323) (lf 3326223)) (node (lf 1269787) (lf 69823216672815) (lf 1013431976714698912) (lf 12885426183)) (node (lf 2617548835) (lf 1630279) (lf 1925227) (lf 105565330604086))) (node (node (lf 4630618117) (lf 3288686629) (lf 5839167571) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 121510733455517) (lf 3326269)) (node (lf 1302559) (lf 140200551866543) (lf 1876069) (lf 2064391)) (node (lf 6778298403) (lf 468418346611163144) (lf 15906726117) (lf 123157785346106))) (node (node (lf 1630343) (lf 4228243495) (lf 990910679573217476) (lf 69826438225983)) (node (lf 1745053) (lf 12953526441) (lf 53332690001951) (lf 3211601)) (node (lf 14966579355) (lf 106115691389105) (lf 61029808136231) (lf 16912678936)) (node (lf 30239724216359) (lf 1794253) (lf 17114718439) (lf 1695811))) (node (node (lf 110512261243017) (lf 4362477615) (lf 119311441764505) (lf 3227907)) (node (lf 100615985504407) (lf 173727132655674) (lf 9371950412022486253726) (lf 3244399)) (node (lf 123705863954589) (lf 46734412161093) (lf 7047274537) (lf 2064540)) (node (lf 6715398561535624495238) (lf 7315496973) (lf 1007699) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 16913268832) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 53331750363153) (lf 16577781975)) (node (lf 5435957261) (lf 1466531) (lf 14967070931) (lf 3195163)) (node (lf 102815008792731) (lf 106115691405495) (lf 6913040483) (lf 13422878792)) (node (lf 3615787041520735256611) (lf 98531217821735768159698950) (lf 8255299691) (lf 116560447045686))) (node (node (lf 13221568645) (lf 7315365937) (lf 5839151123) (lf 17114816699)) (node (lf 1237139) (lf 7010591510958326464662) (lf 139103322218701) (lf 3178821)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 468429893160960036) (lf 92369177608216)) (node (lf 6778298373) (lf 8560262142083443769540) (lf 15906676941) (lf 139650460008506))) (node (node (lf 22541666230281) (lf 11879702699) (lf 51682885648454) (lf 69826371108926)) (node (lf 17044108140563) (lf 864792845495894168) (lf 105784551419033653416149022) (lf 3195229)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 495453140528185382) (lf 12483526714)) (node (lf 56628540203047) (lf 1794243) (lf 9372022478413690945710) (lf 14362001475))) (node (node (lf 112709673787525) (lf 4362477585) (lf 123709622493385) (lf 3350935)) (node (lf 6715326495144419672198) (lf 35738356244511) (lf 53332622934096) (lf 3252619)) (node (lf 123705863938201) (lf 55530236715013) (lf 57731139051561) (lf 11274838056)) (node (lf 26940786663433) (lf 14832738501) (lf 679987) (lf 14362992726)))) (node (node (node (node (lf 1335443) (lf 16913317990) (lf 1335443) (lf 1335443)) (lf 3959775267) (lf 15101206733) (lf 2056315)) (node (lf 3288604689) (lf 12282388627) (lf 1810525) (lf 3178785)) (node (lf 10805813403) (lf 106115691372719) (lf 6913024035) (lf 14228185172)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 15906726115) (lf 16912924726))) (node (node (lf 1105927) (lf 486421748326416396) (lf 14430134419) (lf 139105000063196)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 121510330736797) (lf 3260743)) (node (lf 6375858207) (lf 1581121) (lf 1062977070778040516) (lf 13087473688)) (node (lf 11342749829) (lf 8560262142083443769480) (lf 1957999) (lf 13893107776))) (node (node (lf 79790579942186610048679940) (lf 11745452199) (lf 9076798002144061571270) (lf 1148555360443678942)) (node (lf 47830836387863) (lf 4501284809600976371738) (lf 123710025195679) (lf 3244383)) (node (lf 53330676293663) (lf 581699) (lf 9076843046387410583718) (lf 13423050824)) (node (lf 127004935774371) (lf 1679437) (lf 15906709681) (lf 15301640259))) (node (node (lf 1187975) (lf 12953460911) (lf 1008925627905638600) (lf 3178765)) (node (lf 17593863946248) (lf 69823350956087) (lf 123710025212113) (lf 1277959)) (node (lf 106113677861009) (lf 117111747322053) (lf 15638257865) (lf 13892911144)) (node (lf 468396903785332744) (lf 1695823) (lf 2023635) (lf 15436734566)))) (node (node (node (lf 872488965) (lf 129205167055019) (lf 14027399313) (lf 8255266875)) (node (lf 11879456905) (lf 12349489316) (lf 1567303803656110156) (lf 3309863)) (node (lf 10805813389) (lf 140200686117023) (lf 15369789603) (lf 15033491552)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 1941613) (lf 109963645616186))) (node (node (lf 581639) (lf 3288719399) (lf 6174711890) (lf 16980476124)) (node (lf 1286297) (lf 12416639129) (lf 1826911) (lf 3244363)) (node (lf 12819112095) (lf 35738289143856) (lf 1062977070777794724) (lf 117657945423896)) (node (lf 1026913085091496068) (lf 876635) (lf 13503516619794991923246) (lf 125357211287616))) (node (node (lf 110511187370117) (lf 16040452263) (lf 9076798002144061472918) (lf 1148553160883421374)) (node (lf 84023517438318590189256710) (lf 1126004372998078618) (lf 140202699612375) (lf 3195235)) (node (lf 53330676293649) (lf 1630403) (lf 7047274597) (lf 14362574934)) (node (lf 100617059360931) (lf 5436448781) (lf 130857723101360) (lf 2064579))) (node (node (lf 1433735) (lf 12953460881) (lf 1794139) (lf 3211535)) (node (lf 2147688456) (lf 34638576148511) (lf 123709890961569) (lf 12214255623)) (node (lf 8264866511433774596240) (lf 125908377247941) (lf 15638241449) (lf 125355600674856)) (node (lf 128104447402149) (lf 909391) (lf 2056371) (lf 117661971955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913186902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 1712209) (lf 17114783975)) (node (lf 1187857) (lf 3959840787) (lf 14832853203) (lf 3211543)) (node (lf 1270064574955216914) (lf 69823216672799) (lf 1013431976446263456) (lf 12886007872)) (node (lf 6644080675) (lf 56630687899719) (lf 7449976939) (lf 13087719478))) (node (node (lf 4630814725) (lf 4094042155) (lf 6107603027) (lf 16980598971)) (node (lf 1812127763) (lf 34088551858198) (lf 139103053766813) (lf 3211583)) (node (lf 2214846487) (lf 140200551866527) (lf 55531981545509) (lf 2064519)) (node (lf 2751766533) (lf 468418346611146760) (lf 16980484331) (lf 125356808634426))) (node (node (lf 1122313) (lf 7449468967) (lf 1761367) (lf 69827176546398)) (node (lf 1745029) (lf 12953526425) (lf 69825498701855) (lf 3244369)) (node (lf 12819095703) (lf 869299194036617376) (lf 495453140528414790) (lf 139648178307096)) (node (lf 56628003282983) (lf 1925325) (lf 16040911023) (lf 1597519))) (node (node (lf 6198790635083801870468) (lf 35737416622121) (lf 123709622509769) (lf 3252619)) (node (lf 118209782161559) (lf 1564735) (lf 1843297) (lf 3285391)) (node (lf 106113677910169) (lf 55530505183301) (lf 57731273269289) (lf 17046929534)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1007667) (lf 16913072200)))) (node (node (node (node (lf 1597573) (lf 139653010145376) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 16577781943)) (node (lf 2214731785) (lf 1466515) (lf 14967070875) (lf 3244315)) (node (lf 102814874558611) (lf 106115691405487) (lf 7181475939) (lf 1695751)) (node (lf 11208532131) (lf 127008023060679) (lf 7449960491) (lf 117659958689846))) (node (node (lf 1351813) (lf 270242368740163596) (lf 14430150867) (lf 16846250171)) (node (lf 1269907) (lf 9076653869361651925158) (lf 123709890863261) (lf 3227973)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 486444291670442020) (lf 100065759117336)) (node (lf 11342749859) (lf 7969930299079227113608) (lf 16980484301) (lf 12885450816))) (node (node (lf 40133852274697) (lf 11879702695) (lf 51682885648406) (lf 572024230268092478)) (node (lf 30238247673875) (lf 1531963) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 1318945) (lf 869299194036617376) (lf 9076870068535266394310) (lf 12886179904)) (node (lf 88859811084653856798556166) (lf 1925315) (lf 16040960177) (lf 14362894422))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 123709622493337) (lf 3178761)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 53332622934048) (lf 3187075)) (node (lf 106113677893777) (lf 55531042086981) (lf 7047028777) (lf 13087604776)) (node (lf 26940786647049) (lf 15906480325) (lf 67076786634802) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 17047715966) (lf 1597587) (lf 1597587)) (lf 7181131819) (lf 14027432081) (lf 8523833451)) (node (lf 5436088337) (lf 12550824099) (lf 53332555817045) (lf 3211553)) (node (lf 10537361549) (lf 106115691372703) (lf 106993846205060452603936802) (lf 14362001415)) (node (lf 15235080355) (lf 1646665) (lf 15906726059) (lf 139650191573046))) (node (node (lf 73735) (lf 486421747923714060) (lf 8043744303020015894674) (lf 16980590828)) (node (lf 1253523) (lf 9076653868811560468630) (lf 139103053717661) (lf 3342663)) (node (lf 3468267126628559306774) (lf 35738356260913) (lf 1062977070778040484) (lf 109961363914776)) (node (lf 15369314469) (lf 8560262142083443753096) (lf 69826438324327) (lf 116561118134336))) (node (node (lf 79791760533807327459983364) (lf 12819226795) (lf 8191327264458147414166) (lf 1148555360443678910)) (node (lf 47832447000599) (lf 138001528610987) (lf 140202833862871) (lf 3277151)) (node (lf 35736342700049) (lf 680003) (lf 9076870068535266164902) (lf 1278031)) (node (lf 100617059377319) (lf 5436448837) (lf 130857723298000) (lf 15302418532))) (node (node (lf 1302673) (lf 106114751733905) (lf 1008925627905638552) (lf 3195149)) (node (lf 2147688470) (lf 69823350956079) (lf 123710025212065) (lf 1278087)) (node (lf 123705863905425) (lf 125907840344261) (lf 15638257833) (lf 116559507521576)) (node (lf 468400752277372936) (lf 663631) (lf 2023603) (lf 2064463)))) (node (node (node (lf 2483101701) (lf 129205167022243) (lf 15101206673) (lf 8255135803)) (node (lf 14026940553) (lf 1499191) (lf 139103322218715) (lf 3195179)) (node (lf 14832378013) (lf 105015911309487) (lf 15772475619) (lf 15301640199)) (node (lf 1351717) (lf 57729796874249) (lf 7315742821) (lf 13893058618))) (node (node (lf 1122439) (lf 4228259887) (lf 5704925252) (lf 2089087)) (node (lf 1253509) (lf 106115288719529) (lf 53332690034775) (lf 3260747)) (node (lf 14966595743) (lf 35738289143840) (lf 1892455) (lf 123155503644696)) (node (lf 1368103) (lf 12175328519692063703106) (lf 13503584176538449985582) (lf 16913006656))) (node (node (lf 92919001391241) (lf 16040583343) (lf 9076798001593970114710) (lf 9408965512754617893054)) (node (lf 84023517546408279781031942) (lf 1126004372998013082) (lf 140202699579551) (lf 3195245)) (node (lf 10625612834976808763408) (lf 1728707) (lf 57731273498697) (lf 15033663584)) (node (lf 127005338427555) (lf 6241755205) (lf 130857454665904) (lf 17047249022))) (node (node (lf 1433759) (lf 3959873587) (lf 6376104027) (lf 3244303)) (node (lf 10805780631) (lf 69823216705591) (lf 1013431976714764496) (lf 12214919222)) (node (lf 8265006124671624773784) (lf 125908377182341) (lf 128108474212521) (lf 16912810024)) (node (lf 101716705222823) (lf 1712335) (lf 1859795) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fe1fe85be881f0fdc207437386a60dca2dec3fd0b79133e1fd84ce899b0fec2664059806e016202bc03700ad015601b8054871b00f41c6438b807a0e2a1c4c03d0711037e01c80de81bb00e406e45cd880a1ae21c0c35b0701019e01f806680d300fc034442187fe1082077c04101dd03b602080ec83cf010c0f341e5808607920f4c04303d1138e20184e2886f0d7c21b452386c2148a272c40309c9138620184e0872b0d741ca439186ba0e422ccc4050b990e4e1ae839284b309642cc48ed823223b246bc40311ad25f6306838f0a9d1a0621280d7089d198e3408072800f198c003497b839207d24bcc4bd0c9525de26b841908ce13fa4bac4db0a0a174c32d46bb8c5e0b6a347c3630875199608380070cca1a3a1dfc3bf0b7a1aec37886e292e7184407582b092e317f432c44898912121432c496f8082010c394860b056d25b6073845692a31e7c4a843e987d20fc42ee49678626196a265c4cb0992219234ac69500e5057e039815f0d2b19ec377869488bb01e403b833288af115c2fa845c8dcf18341c7845c8d031b9c34048df8896152a16fc5c511be252216cc2df0bfa0b624acc48909160b7242ac95912cd0e0e1ad83828f371e6c42a874c92d715d42e285de92d3109421d48a585620abc07288a492cf177c2f083f10b260f4a243c487090a11524b2c0cb089d258e1f683e90759258618b83150109257e1b183ac92bb1014201878b0eea1fd432d82e711f1256e2fd865492b30d6c1ae83ac910309dc440465d86520cac042465b8cba17c432d4957880a0ffc2ef4955884a11424a9c57b0a6925463818084929f184430245998b3208824a6c1b90a6d252e13d8063041912fe21584bf08991abe37686ae9293181c2e2854e91df17ec1af86390c6e121c47749478b5e18d24a2c45b08ba10cc27146c18d820efa4a1c40d074925061348342927f17c4157493d8bee0a7249dc5e5087924e606980cf106d247e1b4891e926f070c2a5486383a6218a49ac0d7054d19f633e8072903b0d8c1d141818c421f7c3fd86230ece20740c0493383b60aba498c1fb058a0d44421813d04b60cca41ec5fd0be20054056883d0566096c158483b857220ea497c5fd125b06dc162829c925715c429b4929892a1102493c3691229249607482b28d7b1af41df4923817a1d9a490c4950c79247e2868528923b039c22d491b89d603da48cc1bf03e5245e0ad80f6922b14b4489c5e9087d24461b48876921f0da4220490d81ce0ac2485c2e7055d242602980fc920f12f428249058b021782481c1d3055d24060d381f88d7f0b8c19e4669877e19a435f48ff80a603e2419c5f90a3620cc31a48fd86f614e2428c16910a123ee28c860d071e15cc2aa48f983920a9247bc03900760aa2221c443070123d62b088f3839207ca478c1c90ace07d2457c1810c6e0fb445748ef87e2165c1e948ed815e23ae245811291d30b1c354c28b05390c2e039830b0d021b9c35448e78b4e175a472c0c10eb5238e0a7833e84e709cc04248e18b4a146c29a48df8bf2195a46ec5ab0c6d224e310889284eb09f413a808491b7107404246b98142094c04246618cc21ae41df48ad8a1a14aa0c0c63d0c72169c2d788ac82ff05fc03b818091b30244047834091af051424784e291ab109422748d38a1a1522468c61b05a1233e2f3864a919b0bfc15348cb817a1d22464c6110561231e1c7845e918b031439548c38a3a14da460c6bb077d22fe17187aa917b0c941938084917716ac3de48b989ae182432c47c185fe1f0245bc2e705ea0b7445ac6270c5a205a442c30f110922ce261864a914304e416e82e1027a2282458c1d7063e0ab22c4c22f0472162410c48af8c4622b631283d2915712c40b6841908e61422454c31b063a0212453c20d031e083a452c1d70109228e139820c9143095c04241b18362082a44fc5190a6922762d585369137167444cc4950c69225e0db829c912b188431a48938b8a195a35ac6e70d6922462f882dc911f074c14982b2911b14342ae852c91170c6430586569113006c443c35b06ba0eca442c3110109220e4418315056b17dc15a4883862a0ab2440c271010921fe31284ba90fb06bc14e487b851a0a7243cc3b507660f9c1c14877884a10fa346c6f10d191a7e378869e8f971f2c00d487588320ed2439c7150fd60212438c79b0e06006a437c7bd02f2202a436c2c705921daa435c57f059206dc105486984f2177a433c2ff0c95219603983bf0cfa1bc435d4863855e0acc0a380ee90c312dc31c485f8c4218da42ec42f08b5216e313860490b310bc22c48578392152242ac4af09420f4a429c42f08a921460bb80848ba309842e885cf03e6067c29b484f80e6016433d86ef0cdd213606b80f6909715242f582a88d0b1adc336c0730cda1a12424c363087d211e0ad833e908b107c2824843858a0d22420c50d107f06a4295483d8036079c41dc0ad056520e60058015037920de00380730cc61bc433e4667800e19963338664906b10cc22f4833893e12b41e9483180ee01e4196482f884a20b631c8495087920ae00383bf0cca1bb435e4829884a10f2413c41f04f6177a335c0070cda19aa0b2c17102ca0212412c19104420f3e1e7801a904707242a488218bd60a9240fc0d708a1207625384b907a5206e06d84c505e6206622785ed054d) (ReplayFast.packedGroup 6 0x1adc30e8a27133e1f9c20c8505097a135c4038425089a2354068838b0cce143414285ee8d5b28240ad8917121203f402486ad04ce27c230fc049035607e230ec5e50c3a187c36586c0945f030c3c349f182b627c2513c1a3144e149a516c05311fe270e4e181f685fb0bf41534a2b8196035406988070f2a182451540cd819a03da515c28905720c641584a29848e19fa513c2870ccd28963fc8019001e005c3c341d183a218f42d785a7133a1f0e3f587c283a30744511c63d0c7216bc460c6250c461ce400788c083a307443cf86390c4618944488a218b5e18f250fc5ab0c6907464c881d10ad618f431c89958c461894180c5ab06011a6e13581f88cf3105428241d18c7a18e431186250b560c042ce81d086031fcc2d78019001e26520e8c9e513820c0c30d89db03522454466852b06de0dc42f485110a1e10f433c8a030c8e192c17f83010b7a1b94375869b0cda074450ec26b03e519e64e0849713321b74360867d0cf2098c109806b0465286e20c8504943316ac3b04a17860e0c1433e4a15834614aa509c19f14230a2415c829c941f02e4506c0c310e1282e0a9813101ed28260268a0782ae03f2460c7390c4618944604a05850e10a42f7843d0d96162c27586dd068209bc133867c9407120c21e849b8d96126a500c1f3003e07da4ffc0b901861cd24fec2ef0d7d27ee24b84ee93f314542a549f7807200dc07d49f587b20f5c22049f386be0d8430249f185d60d0249cc3f707f613c2356c15b1396279433d867d0cc619fc35686c30dae1a2c49c86cb13e2187436e49398bda109421480df05d224e24f8c9cb13ca10fc36586dd081e0dcc278850f099e17bc06882850ccd27be024802703f11b3e36e86cb887a0f7c21f449b8cd21b3c24d44cd890619ec33186cb0dae13342128877087a0f7c24d49e98092260234cc6990da627a40e849ed8d1a041a4f5c67d13ca001421489dd087e17bc1b7850f0db9090e30d89db05fe23e412149e98c360bfc49a864b13cf120c26649e586ae0d4c21f49e384ce0bac19e49e18da61332181c61b0cca0c0c07b49df82a204cc07b4483884e11fc21e40a78906029a181c61b02660c0a4eec67b0cfa1ab40038429087a10fc1ef83728ccb04a4095864a814f029c33249db87fa0fec32349d98c36131c1814527834606ac00384290bde149c21f49d78efe275631e86390c4618942d789cf8eea273a4e9c5b50aa1274605c8748939f003c00c80170dd9234611288d0862f0c5c13a49cd8d3607424e5c427092e10f2181c3030c95254e1bb895293930ddc2b98534938f14ac0f9850b037e15424e2c04701f91f0e00787c2938706fc06582b6931f1ed44c74887801e221a4e0c039006e03e24dfc2f705f219fa330c40f0cc21b0a4dec61b05de22ca4ddc59d107d26e614481f7037e0acc06580f8936f02b407749b586d20e9a4d9c15b0ebd26c63c58019001e005c3b749af84b6079a47ec1bb11f926b6065891693570a2414e49a9892e126436049a7881a10244cd49a583ce268e0c7829c934319fc359838a933f15b44934891801e22424cec6250c71266e26084c710c92666026815901f9265e10a8515031902ae21480cf0155265600b86f0932710a421e4991830218e24c7c019002e003c3a9498d893213ca4c5c0d711fd090e30d864905aa090c2c7898980e61ba42de4987851a1e1a4c2c0b90e29260e2ff84548d7f09a435f498185fe09fc4358939907a0a92460c019002e1cd2448c019002e21c2443c019002e1bda3e1c0190f8520f60e2883c8fb30bec3ec483d838222ba405c1c1034207d2342c3f90d0a0e323efc2e30e990fbe29c853707de0e023eec1a903f11f6613f81c505491f5e405856b0ef51f4e3e887ef0e3620da3e7c41f0a111f2e318849288b3115c22c860d07251f262fb88908f8f0a5c17045538aa617cc2ab47c3802e1c523d8c01110791c7603d888680371c7400d47878e4e1f1a39ac6f30e691dbe37f87868ea71c1c3d847158e2a1f2a389c7190f851c2e391876e8def1bdc3a946f18e421bc2377c7290ddd1bb637d86ec8dbf1c3436f44438062110a1e9c71307a51aae38886aa86bb01141ae439588020e521c8c40107210e4e20083928db31c4c36c438d87f20e321c5c3f907150e261fc8388871b0d541c6438b86aa0e2a1c4c35507110f4e38583d2803300641e9400f801e0f4a00bc01707a5006e3e9801a8f8f1f7400d47358e6a006a3c3c78700351ec63d8801a8f871f3c00d476f8fb2006a3a9c75300351bc63eb801a8ddf1f7c00d46ed8ede006a36fc7c300351b663e4801a8d571f1c00d43cd879a006a1aec35d00350d7e1af801a87870f0c00d435b86b6006a1b0c36100351a9635586a48d271aac34946798d5619e2339c6ab0ce501ce36c80728d371bb434d46898dda1a22359c6ed0d65145e37885168dbb1bc446040078de2001a366c6f10dbd1a0e37886cc8cef1bc433b467b8dde19ea28bc6dd0a2d01ce34180728cf719ec039467f8cfe01ca452c2c3114921564ab8854907b005c41e48af807224e21dfc3fd077d22861ad88ae910f02044504879910e21e24bfc5611081213e01b884e90670d84419494b8b02252a3cdc79f0f35110e1ad8442919b157445648b1852222c2435c27f11991ae6032886a83a300ec0e841cf8076073a28bc3590a2d)) (q (ReplayFast.packedGroup 6 0x22862d588a10c6e17e429d4141828203ba1d4c55107521562492c4d30c5619621c1c29303c20aca016c02d0705082e149835c813b081c04e820a910f0a54492475985160b7215ac759110d0ab615a82ac92f3108c2f2897909252966313863114490cce040808306650c0e31586090605256e2008403080a18244ad845e94af06cc43d4835879a1c4c1ae80410c1220d2527c3d3002e00641af835d0e26135c304845f08aa11a40764a4b8bd614aa507c0e70c22119442e40e58586039408148938c0e224a44fc571113d251e25c8946933b05bc54649318b82147c4be48db84f22a2a3d4c5c10a3e1542381c7ab0e061e7c3d485af0b4e1f7c448899d10ff1e7c2538a868f5318f43d484b90fbd1ea65258a570c6e296443f47038f56156c3cf89310ed21c0c3d4855d11b524c62ad879f0ad6236e52887a68e071e643d58a0f0ab60b14381829d103e00a413c820e8e07076c0ec879f0e0606dc0fd87a70ad21e74498862111b5283e3cc855b149e0b145074a4f858a156c52780b704f21cc41068351008e29f2546c16301092a2e1628206951310642ef4a838a3223ec12e897c91b725ac54188da950f12e444849718632182c1a5834912e21732542c4d70ca92a0e2e286070caa052c32b4a818126023c2784a7f93d6113253ec14f01f9283e14e8a73103d270e4e181af141d20de0e281c1106d252606b838708a217b4154481f851a0a3c4384557884a207a16fc5c505be25242ab852104b6079253dc2610bb903d602680f494f3146428e81e894ef09bc0ae8342945b12f45164a75870e11424b8c13b027e25c2539c029005e082a538c423087925c64b882b092e718ec2fc85368293116c22a8149015a03b24a2c45708b62514301814b12e5297e52f853494df19ec33a806a94d3185c5344a6d884a1132535c42f088929a630c8864947f14b40238a3e94cf032c22b4a5394a61cc2532c0d7126a17b422742538bc2175c129859894c70e142294a61830218da52fc033070129761c3854694ab1894251863894971e7c52a85a70b5e292c4ce889094af1e7c31e8637094e12e452b427782de09dc1a84a5b8c4618da52cc79f0c6e18f43128623095a224252bc6231121295631b863d0c46292a529c0c10f41218e14682bb10c5292e3cf84a3149528ce1c38a3294a316ac31b88a10bf214d2527c1b5035e21c2516ca2d0ca929363cf85a90b622242525c4b3112129262be889c948f0bcc522c155067d290e00386b107110a6612a8a42821f0a6408782dc94870654110427384f609ca520c02f019128fe1b183ae921706fc4854a3d871228ee35986bc876f10641db4a078b3e281a51cc289057a0aca068c0d501a220da51bc2810506001a51ac0d7055528ce2b38a330bd623e2519c1c90a95172e2e5865694630bd43254a2d8b6a151a515c4c30c8d097612e81e4942b14a42f4843a941b1d2c061876e9227244c2944a078a1e20fa502c127026613ba4c2c0c313090a1e14389ef885217ba4f6c247048207ca17ec27f01a60bf24f5c5e90a9527a62e186290ca9275e13382f70679270e14e828f051a28324bac37103562452483c2ff0c9123de04a80fc918f16e432448a98ebe02e4061801a8dfb013407c46ad851e1dba34cc35706a610ea30fc8f70df9149e2888a1487cb27044f2886483a307444eb430388661812121c60d118d089e46c8a0683a3074440187450f56089c2ad856b0ade159440887e7102a090c3df85190606205c29383e50f29149e13f82ff054a24d40df88fb100d0f9639387f9062d0c0e2e28949070a0e3c4038425089a114425e80d70cb60c643ca42438a32090c0a883e5100e0e3c4a48303102d0f9606a80f6848714644fe87f70e4a205c4a48385071e201c21286ad101a1064483844c844f07443a288030f560f9411387bf06061c9c3fc8243062e1e52121c61b0fee1f6c392827f05fe21ac47c864b054a033c25e81c1038a090c026899901fa203434c8095012e141400389ef08320e9c3f3424384fe0bfc15281c50c36192c241886b019e090c4f6867c862f0ae41a883170695089e3df8745102e27a4113881685f7187c4808666844f1efc3fb87db0e4a270c3ca827f0a4e20344e5899905f609841a682e7054a0a9c11e80cf0cfa19b4346861d020e0b4c11382d48a4f1c9c3fc852705ce22a449a884509ae201a293c34d12ea09d217dc7bf13861e5448087250fb61fdc4e589990a4e09fc4f882fb0c3e22bc47f89dc8c3f06840e081f28a4f09fc30f89f105f619fc33e866d0c3a149c0f9899f038227ac33349f1854a20f415349e99456270c07b8795025209fc15349c386320ae41a549bd82ae19fa4dac9c301f50f960e887ab07ca0bb435f43e583a2200c3a287ab0fee1f6c39283e50c360bbc3258649097a26d4133824713e207dc40680530a0a10643f349b58c360bbc32584830c92282433184cd0d16056c48b89bd140a03f44f480de87cb074440187450f56205c4da8a3107c9289e28e853a87cb1d141f282691203012448043e5900609a43a28a090fee1c9433d86750fb60b8c35f82e705d21e54305828907ca28b44ee43e583420854118822f07ca01aa4dac7250fee1eac356880d102e28244da850509ae201c43b8371144e28c617586be936b101c20c87e700a626d2513c7f70fb61c94336867f0cfa) (ReplayFast.packedGroup 6 0x7ec0fe80810fe606643da81a90fe6156c2ce840107960f0420282690b6623343fa81f3107e06fc28585590c0e183c19941998fe607f42ad80810b3a0f241e583ff08060f04112820303321fec42087f50aea088c1b3cb050569088e0d487e112321fac30787c50e1e100420287f1140e20fc298850b0bd20d9c2ac81bf03e607d4131826b00a60e644cd8739089a283c3f642038fe606a42ad81eb0f16080c3fd8333116e088c3f0857514e9088e3f9891904461faa48cc3690a6122de0d4855b0802100c20287f1119a1fd42ba883f0a621f8428585eb0bc617a41b48559116e1fac0df87ed055210bc065845e86671fec3c581a90ab60ccc2ba860d0fc21fb441f85310bc617a41b487eb044622dc3f842238952088a45bc4c31166113c22682a3073207d2199c1a914e9080e4218607040508961e583c10b65088e1ff840309fe1414230846f029e1fb457e873884071e2c4b3895d04fe1e7a0ccc403080a06620fec08103f61fcc2ce83ff080a177c13081a903fa080c3fa41fd8fe606a42b581fc840723343f941fd92322a0a0fdc5ab0ff1066618c865a81070b1435440818eea08940cc859d07960ffc1e08405010602043da8279161a177c3f985b30ab615dc0fe87f504060a742fe8222810308940cc83c9079602043f9830115a9020604183cb0782149404085b2810708040ff89568103020c19a859d0aee07f43fa8203010226ac3c5408392ae07ec199829d0802020c202860105120a342a781e8866707ec49e4225844a1fe2196c57d036e236a112c8b70fea06642ce83c907960c041018333044a02043c54225916e1fd42ce82250659210e3108a8c865b0aec144887d053a0acc017895a85a30aec4d542258bee23340cf82bb053902063cf87b505c6020c0408403080a0a7c13f82e9065a196c3fd861b05a20cf411288cc866722dc3fa859d07fe101443482790ab6088c2fe85f10c422c0c1628843053a0ccc0da82b312b702b436c42238a1a210c11185f705122a341994223858a2bfc14e42038c4e0a2c58782e083330f2404183cb0ff20c041118221053206640c8859d04061dd40d4895b150629d24adc775035216744ad8a75919a1fd24adc55b035215d43f0853106d21fac31383c907960f0443082b48407080c3fa88b78aee2a0a101c0150c4e020c04082030b021f8431c829d160623b415d82c905ba1e2c39c80ed05ce0cc44ad87ed126a035c53a420387fe101443487b50a1a0054313859d0802020c040855d0a520d8c14e82bb05921e2c39c80ed161e0b7445b833112ae256c10187ed076224d406b87e114eb17b453a4b0f810223b431c4b0d8afa09e44ab4967880610144b34b0b8506033c1544b09817a0ad257cc27f15f12c1e25c84a700312c160b984b10a092c0e162887c863f2abc18f80849603032c07b49cd939a26fa57fc19f0a552bf606b8ad895f718dc1f88638928701444a14af985fe0a9257bc4b113212ba61b88914932f265c2a343eb8bbe0fac2ec4ae595ca1e523e3c21f0f8d2b965748ae495eb15a455d4ae58c7a2bcc2d789b10c4a2b92579c5a70c791ab614686ac95e3192c124864681eb056407a430f80e61ba210ec62f061e087416d4ae98f2a129c25c8ae88f8f18bc3e34aef8b4a14da576c63115d7044416e46bb8b2e1aea574c9b10c462b92573c4a70c712b9631c8ae38c6e251c2538ae18b4e26c256fc5a70c6d2b7604980fc95b7198c34580de95b3014c07d4ad7955e0abc0ce8257065d2b562d685a514491a5634a816095a702e443e8a2e8fbb233c47c456d8ada1f724e9c1bf13a52b4608887ca94072794501499786aa265a431c01310c52ace31686290c562242541c401080a154a4eec9e513b913361fd84cc94070fec5014a3d86a62aca4d3c3fb134d20de01d883681a300e406844cb87f6132a4cdc3fb1335265e1fd8a3c84e30afc13842df8c0e0b7a431c01510c5247e2b98a82850b0a144cb40ab850602aa3d8c00b0f61157e2af891e954f182c5534a858c122a1248ec611123924ae28c892a939314644e449538b5a254a342c03d0d091c7603b871c910f18444434ab98c222ae2498c5751261227e2d5889e930b03144c249ff817a27fa448c79f112129663178a58903f0a2c40f4395808a0e521c9c04507252b3e2f885f7021e209416d4ac78ff6003c5634acd88e60eda565c19503cd2b260e48948958f1fec00c80170ddd2b1618782e103220882561c30d05220aba560c611016528f626184c1147909de30a863a84e309c413b8960957f16a431b4849909214e21c8c04507210c7e14881d7063e0aba55ec4b90c7909c61a4834b04e22672539c00d005229cc018820f0a72093c28c81e895770da44894ab9886a03a422f4ab7881a05742794ab5881a0e9a559c36706da20aa558c4c3116617942264aaf8566051c1574a9f8ec2030c54f4aad886e1812555c0bb018e1cd2554c04100860aca553c1d706520aba015c20700560832481c293120527ae4f584508283076c15940b381660502552c2f70b761922551c87d15352a8606286f690fb0a3443e4a9f8de202e43b04a9d8c4e1d6254dc9ff0e5522760db889c9533125431c4a978d86103a54ac44501760d6a549c75301721d3a548c59704412a3e2e48656951b101420186549517164c2cc4a8780ca083a53ec063041d))) (q (q (ReplayFast.packedGroup 6 0x72447c87dd0406208c1408283026616ec06e86870d1621e40034a3b812a2c8a4c4c3690352281c487852d0932125c2f18821164e19221fcc44712aa2b5c45983f90716185c30c8a3b0d62126436e461f9462233c32686170c3e0ff44c44b298d32264c0034b27838a0efa592c5ef0c86152244cc89909dd19862618b0f1562233c47c86610f1922de2b282f5116d2c7e0dd81b30dd92c160dd876e95970bd4177878293470da444648b7839223e410188231042152c14188cf00720ff42dd8355098e0374343868b146e21e6331826f140104064918b1f02011ae605b83b310f20b0c35c81b106f6010c1ad43c18ac60e1c1e048a5929a0e0429a432f8082010c03d807d11de1e7c1974851897a0b9c32543c1878222da080c10116311c5e05b80bf06b9124654081f687ff124421b41018e2e040415e80b7017a02fc060876310a20ffc06583831609214630780e710a20e0c1ae471796322c6c38b80bd0e9227f43a6471791ca14fc15e89a3017a1d2405e853f0e2e1d7426188d5114a2b5a4d1c2910c22039c56589a30f3d2c8e04c84f093f713044fd4b21867e0cf404a82650d2904060808b1f817a0b0c58ec87d160922de22685e50bd2192c45b854a954b192455285b7133504064918101163702f43a749af935e28e2080c101163302f43af41018202232a58bc0bd0eb5040608088e5817a239258ac0bd0ec9269605e875c820304044d2844709862b5c38b88d5114b032c05e82bd05120a7405b80bf0ec61bdc330818f1149269605e89a50c221d724d2c0bd0eba0af414480e714720ac412d89a4962718dc31c8afb0b4e129c4b04acb85221e7c4d782b09493169c524425584aa2b2a3e6ca8103f10d5e1aa83570f9a130c226408f811e1a52587c039007a114a330c3f906aa109426188b30c9a185c30c85bb161e099e1fc834107b219841338387077d2c462f88638961f05540ae8b0e843f189c16d821f010218e2587c6cb14d119861a083d909e209bc3304061807e0182586c5ab0af614da0cac2b7032a0b6a584c0b7017e1d4a1ffc75b07fe1d72583c80707fe200a582c0b715ff02fc37b4afd8c4e02dc05f89f2877b1b44375849d077a16f2578c4ef07b2125c36e4ad7898629b24d0c3f9134125561aa8ab10f991c5e01c803d12aa1c5a51dc4c311662ac44b484ed0c2e18641c583d714752b161f68ac48707183c1c1436b86d610ea568c15509dd2b1644f85ab070200cc4954101817a183c05b80bf020228e40f086f695832bc41df8646951b0aec0ed82890a4206bc56b4a4f8a42293a05dc0bb018e27ca259c4b314a12a26018853894a314c400c8a508d1f12543474295852a25c2541c685074929ee13e85e08cbf18ac26e865e94eb05d40b3808494a30f2c39a46f18a620f2c00c86f0910b14c444240a381461762527c1e10aa91fe6554865d0ff106c60e981b080c301840424a49894e2b1a514c5811511283e3108654933b129c25c89b0841718040ed85550056082a4c1c4b312c1129621c87b5094925c621a860484170a5410544938866124a4b3c531079600643894961879614c400c801a86ff15bc2b587e486fb0dfc1be83d312bb0f2c00c835a8e170f2c00c85310e15256e28e860490ab09f420e8854928b18b44a2495780321b7a4a2c2910c092436020804508b5241e2e48084911725c444548ef8082010c15647ff8ffe12c43ad48bd826203ea45bc1bf114b0b9c156447f89e611fc267408181022c1a18fc081063d220604088809143020445048858102293a138c08104e121460408944908702044ce484181022942139c08104e50c5e04083168033020400c48338102258232ec0810cb91fee04088bc8ff3020445247f5810223ba13ac08104e91fce04088328fe30204428416581022212042c0810109005e0408164801f02044ac8017001e0f4c4f947ed806211123f5c09f014608323f0c4a10f8b10cc56844b58c4e18ea1ecc4ef07b213c2252c8030eca12d42528a248f6b12dc25184b305691e7e14882b28f17186c483477585d20cf239cc66b0d6d1c3e15d88968db30e1c226453181860ad2224c04703ed101656282dc88070abc56082ac8803167411943ff898623521fac49510510f2e05c82b48793053c0e843c18196114a0ccc1b7149102060cc808107fe10142eb43998c2224320ccc7f9033202041e483cb07820ad40fdc4b10c7906660cc87f901020f241e583c103f60b8c44883678c4e18da0fdc7f103320d9c0ad81fa86cf02041ff840514f60d0a199c9830ab108960ae866c84070724155419981020ffc20287b503321dd413c85dc833306643c587b501020ffc20287f90bba08943fd8203037e07243fa8637080210142fc85f10ab10896040885e8407080c57c879e844711242a5420384c2156c0f981f7033e06a43f9857b11d21f840298738833306643f6808107920f2c1e082b5018a1fac3fc8921105106662ad87b503321ce410187f10802100c55c861104461ce44cc87f905721fac39c80810f8a1c3c1fa83ff080a210c0fe85dd0ff618f45088637023e098424a819f005e1854313834b03e6240436c879f05ce264c0c189d90c92199c51442238c221004201842f10a6117c23180cb11fe1f82101c3ff07920f2c20183c106ce1fe20feca41142107ee39c819987920f2c1e08b088103) (ReplayFast.packedGroup 6 0xbe417782e702b624e41c6833704da09a407e839d046e2b2c297874c846f189c14582db0c7608442ce8236871b125417782e702b60d0c1eb899901fa02241c68acb0a5e1f7a2c2c2bb10f90f5e0ad83431272125c24c849505ee0be417782f505ce26fc357868901fa0f941ce838d15961f7c38183d70a5f1da4200c2bb13850f5e07b80fd1272281c48483a1809200121cec01d14dd0e36313828b05b618ec108840081ab2c1404c815b13ee13cc56e80d484ef0e841d38563071902a605485ee81ab056c27784c31272264c17c82f5137e1a2406a40cd873a231a04ccb0502b627ec1a086eb13ee0cfc066822d04ca09b413487510e92026424a89730ec209dc112c3d70c2e143c325852b098e15a411243d78932266c41640998e921d44375815b10b613bc2798099121e10243b08a6910f22a943b1410b938a082206ac0df122d03361eb8699092a25cc24c8b0502b627dc0f5833f0dd60d0406686c105c608b413280d5097a131c261810b0c9214bc349899a8a5f16142c58773044b14bc1b8884f01f903563258af10bc60352066cb0502b60d04375833f07ae1a6424a8973092e12644fb86c105c608b413280cd098e042c112869386b20352112c6490986131c25e86eb10ca16142c5877306d215a4294410b8bc6035453440cd8dd612544b984970932193432586150bc6185c4a3863b0b4e03541df80cd044a1e9a06ac3530a5e1f52066c28b0c96185c30a864d0dd6125c24c815b077e21944d48225024a1a4c37880cd0216044409b8a9d05c2032c06a825706620a6440282bb0c221e7a34ccb050eda056c4fb80998132056c279885b13f61bac34c89f5118d1db6582815b13ee0f5c2798409080e13bc26184bd156e216c375833f121e0d0434c826105c609944d38a690b0a19242da876d0ee720143d386270f8a251c378476d8b5615f42ed43d7960a056c593833f068227ec59583d709322c7425e84c709861de4360876d0df21dcc59443d78ee20d0413089fb0eda1be43b9885b09e6026420388c707ae0f6c21d85e50bd2192429785b50efa16ac2bd85da96572c140ad8b2713f60d0419f876d0df21dcc5958499163a12f426384c30ef21b04594c2e304ca1da4594886496570d043b686f909de13cc25e84c30ef20b8c1328769134e2ca631387c50b0a251c4e74af1927213c4325840f0c2e2bc436248c7881e1b1436186dd0cf6185c4634b27960a2c8e0ad826906812c7632584950c2a18e258dc5ab0c792c6619f822d11991f1625387c492bf257c21d4b05820228163958a05118212e451044eb835e06d439a4277919a13ac2ce82770c9525ce2d581b70afa25ca54dc43d0846109439e86110502066c54d4549848a1522339c44109e603f404989f5073a103c02c86730d910dce25c84a7131d03ee54080fa800b277400280df098621dc1ec837295fb012407e4ac5943e2b1444f4ad1884e10a40834a7f8c722bec53f4ab18c4e2c4a541c605092a29c253fc9590975299e1b78440946712e42538a50940b251c31c8637094e169c52849978c4e18e2491c5e50c2e280a260c6190982192a080c1011245260e56384a70ecd2556028883691bf1ac41c548a5943e16ac25c88a491a725341c048b7848e29a243cc57710f1227605f80b70f0d225e05e86f690f3146444e485b898e2b42416c499077e193204cc15d06820264279481b859221f45844101820202f43eec2c916391eee16488968dd70ff41fd864c8dcf1eec4fe875f0f4a189c42d410182022c62330c567070e29fa232c2db08ca0b822b9c5bd077e1bac205866c8203030408044658286044a1fcc5a70f850dae0e485650a9a212c1c28a6686670724469410182022c6a099c1c915f1040605e8765017a1d6c3a4857302021d742618660820304cc2b980bd0e921d6c17a80f1088e22dc3b181010ec215ac23284bd098e0ccc3aa836906d62be41fc874c88cb28c430a85e51059040605e80f10ae61d2422388b70ec6040423287550ade237a330c2f512aa192c3ee88cf0c9a179430b8619054a0714330843c89d714342ae888d06d20dbc2758aa50d830574136834089d7185c3208996844b23342ce85a10c761b0424a822509dd13a60fb8a0100ad0dae0e284e90d320daa199c38f0dce032c199436b87f607140e0836b09d313ac274834104de07b4541436b93122adc43c867d054e28dc2f6836a8cc312641df43338c1a0aac15381bf0bce233c32484bd0b6a0cca2b9c10108e302f43a54465871e18342b9851904ba2c32099c0bd02661d7a133c4a3130504ce05e874f026611c423280bd02021d2c3a487510eba1d5417a84c31466206c55888b3119e193430b861904ce0a92099c0bd02661d7a23ac28b15f90fe631389290c7104ce05e874f017a04cc3a4422582aa0892099c0bd0eca02f433082f5020204cc2238475072e0fe43ad4133817a04cc3ae4989807200ec155413388d6198407886f50eae1d443aa856f026611ac3aa856f0cc2237e3b1860d0eb61d4417a86bf13121d343b086270c721464140843315f612ea330c1010e95187e0d98b0484cf071430f815d04cd0fe633083f88e731ce41c54879956e281433e867f16521a2400080dc90b718e425c84a710b509762aa854f031e097242dcabf12c11a2e0e485650fba080c41088de85030a2c42d413385ea)) (q (ReplayFast.packedGroup 6 0x9a419e42b38fa21dcc46887410c7e0cd43b687310c360b8c324833d13fa16d4130872d05661d0c1158a290e6d08ae2af822b13450ace15d82b291df004400487348ee71f443b987d105de0b9c47780bd0fe21d32477c7d105de23443b6873091a318fc19a8101000a1cea464c9db0dba278456048c7962e1cea1ccc289057a0e62461c389126d22de2618a648ee70bd43b947ed87b22a5c27845978b2e0b82387c2910e1d190632088028a8f144c2a34641818a1d921d1c7ed15290db61b683a286f7146c57740e582d20392156c1dd055900ce019835a80bb15ec02e837b1599158617b89cc873b012c4aa431f8b5e2b8204ec60f017a02dc05f87490dee15dc0ed8561035e027418f41b5921607ca014c4730b0200a41ce403d836a190201dc03d0076152a200c2ef159610043a648b1857600c20a0c2bb0c1e05022cdc2bb1152184414e887d11de03a401789f28a47166c0cd8522911f189c14582db153a0aec447829d10fa23bc01780af079d22a615d88c8911f0aec14c82ac87ff02d41ff48878a6200644f9487995120fba2f3c339121104be09386650bce0a9a096c12f025a233c153412b8dd61bd43a6861b0256192a3fcc0bd0fbd04ae19f833d012a04aa1cec065073902262b48918806f00dc044431f85220c7a35cc60b0ff115ce1fe8572873b030435c432f857a0cba044c0890739065614981948ac3183c546431f95520c7a0dcc1b914e50cce2b083328ff30b0c3fc420b8bee082a43ac03d1341216e3108638905b182c4a242678952099a32fc6090cbd20963078a4e8d5b16ac56a420585121ab202fc05f04091fc605e82910c4e2a7415e82db016e23bc35480bf03220f34089807f10491f5e02080eb01090f964ef848307c91f4e266849a811f00dc04747d1962a1d1210fc151043d1f1634487408b53189c34a85a88f3f0f2c29889568ef7189c34a86390c6e2bec24f85a7079614c406447798c46189415a47758d2a1d2a3b9c2e71596189c1458a9d05b618e431b8afb0916165c4d8476d8c4e18dc31c8afb0b4e127c52845a98c6e18e457d85a90eb3127c15a46958962265a095c12b0d291cfe0a889bc81eb03d43b24717802e048a380c05303ed1b9e52c8aeb1449075e2c082730dce075c10346e78b0209cc53e80848d93040c0eb87f08d8315f42d587f30a691abe35480b7013119060d78786865f1844073832f111e1c5a197c4690c22039c48e832f111e02fc05b835e8783158c4d283c1070e1abc2f186410a8d1abe00284e70c9216dc34cc42514051a4e2c088748d1302f43b044eb86aa0d642a343b7884a1b62159c60f0512076c55782b3065e15dc4db861105122abc443827309d6081a136c0bf0f0d03363a481b50ded02660db8b1e8063183c4994029805200c41db4005800a03343bd863f066a1a24406809904da1a4c3d2879105c609fc468877484db001419a863f02021cfc344880d0132067c066877b0fa21c6c3f786a9057609b43c84689800a03343bd82f50d261e4210fc1570cf9033606680050d7e203410f87a48ce72be44e9864887b706cc46140cd819a18fc19a800505de1e9417c82f702021cfc40681a70342189c31c84951412264c3e940cd800a18fc19a809910190016066800507b6056c423822906810f7624a899687b70cd431f8101074328143a24005819a18fc19a810105de0e841ed873115961c0415d80050ed10f6e31f80cd07420bd417383db07ba14bc313815b019a03f400f8a9902b619ca297c79505761dfa1eec63f019a0b9c17a83db02b627dc002c15b1272056c57e82f905ee0bd44848917133226fc3578689035200121edc28b066a04043a2872f0c4e0b6c54c8a9a8743067c1d089ab15950e860cf86a8819b18fc19a8439019908965698764841300e456d40df815e1d62066c1010132037c06682e705ea0bbc3a287270f2a1eac14482bb04122c1c0658765056222c449e802f159d082615d82890c2226b415840f5817228ba066c1eb0e8a056c4fb87650fb61fdc19f82e30f561b041a089fb05160984132822d019a126407a88111632089207ac7f70fb6056c0db857d053a0aec05c80c30f2a245c07e878701a6011c53482090c962a940ea8814819b056c4fd885b019a13ca06fc101013214bc3a2877f04d2056c4fb82f505ce1e54144823301be013407a81f103f2032c0df8565056e183c40a40df85ea1e5414482ef0f561fdc3ed82f705f226fc33686af0d12037c4d483a10ad6281a1d0c7f702b6245c1d080fc8467014c2b781f881bf09a40ad82e7132613cc27784c301be0f541ed83dd14b208cc10882da81bf0bdc17c82f5137e19b434486c901be2b64207452f820202643a28b230efd087e558875e81330264582871b0fa21fbc10f879105ea09b6136815702a214bc324864b099a091c2dc82a50bda280a297c5e70bca248c15286cb116e1932136c79105ea1c6c3e887ef0682099413688a901fa03dc0c180d3115e13340108a310bca10fa10fc6930ef614bc4fe82e70f4a1d7c144821f11511a4e15d887d115114be38d87d10fde1dec134834102ae054424d89230c9208dc37387d68937192c1ebc5e50c2e186424d893a871b055c266435391b2133211bc9ed099903562cd8298819b27dc37580fd088227d41a980cc81330264582815b13ee035424c849505ee) (q (ReplayFast.packedGroup 6 0x170c44885af1131042e17384390362279408541b18c121e5432c865710b62bec26e85c3133a12ea085c10b0c120b9c0ce81b1153a196431c84df11d906c60ad812e82170bcc17882e7033a042c0d881d78932299a0d8c15b00020d0c07e89cb0122198c33d88650dae1b0c2cf84cf09e2103c1cf8aba82170b9c0ce815b0516182421c81b10216204432c865710b6003e26e85c3001e020425d410b851606dc450857d06f60b9c51283430cbe0c0c13085c90b8a14740f4810a836318240d88afb102106c61e280f1036e15f4356892b0a6e14f42ff837708f60e4c580845a833b182440681958cb2195c57d84dd0b8625820c5c1891172201c57d863710b6169c24f89668313188431687aa824710542578122829b12bc20a84790a12005c12781e307d617742d685828247196c28285c9002d043e00b84af108902a632c865709b6241a04ac273015101c63f7815b127101ae25e8658806f2c040ca40258c5a2bb4087865705b610dc12c819b0c09008e11a8231004601aa002c23f068500060388025067e054419e80950002048c00284e70e4a1eac30d864904820532012c00102460bbc3d54001824601c4000833f0e4a054419e809503160012000c2f505ce048c3fb800103d61e5429780f5035e24f44814001833a0cec0ab82f705f20bd4167812300e2001427387250fb61dfc39f821f0d6601cc374869f0d9a19dc1eb84cd0c8e00041dd86cb0b7a17a421484250aca082448088ff1186001a000c18900d600dc000802501f221dc10441898362161c2d1856b035208bc0f981890b1106c611c82350342163c10c419d824601c4097c9410efd048e4e08071025e048c200833d000a0cfc04a81510317139c132814d8dd627943e9412f824a0012091c071000a10e409180f1025e1d243b484b105de238c0e8412f93fa1d3425883c91281049631386370c722bec34a876c8247001421c80f10ef501c603887df000a01c409184b10c7218f457986250b5e0b8c448412380e222fa054c063014901c600280710c4e02a448541218b4e0ad2054c0710d2a0012038c765025e00142738071021a1fdc3ed872510221c9c054877f04e6045408b83d702421e5417a8a3113be048c042823b044d048e24184e70fb61fdc1eb8725010e107c05284cd00c605343f385a115e9048615d822481530014273856b04d206a40fc804d01520d041eb8151093608dc32440a984d215ac0d481f9009a07cc503897505f20bdc19c832f01521444293818b0b4217bc2138864815326fc17a85610cce03dc28684290151047615d81d680e30a2c00284e70fee1f6c392872700e203d41eb87c703f60b9c32589df023a12bc091814f002e03f411d8352823b1c9c52c8a2505c212840d84071818604bc14582010e4e1c943ed87f7000a139c19a80f101ea047409083d704a61dfc0d7807107aa1054037812505ce192432585b513be120c0ce82e104ae02141908795029a089e11384cc829b19242dd82470b720aac06b88c8824b1dfc0d7800509ce1f6c3fb83d70e4e1c9414582d90436021414e81250a5e0bd45188649097a053406580f70556055c15940718f8e0a2c31f86e710a201c2129c0f50f8e001427387db0fee0f5c0978811051615ac13481a91412281c48a836f04a601bc16b82e70c92192c4f683e485af04bc40881a90ad609a40f981bf140e07ac07a87db0fee0a2c00284e7066a03c43e482d90436064414e82cd056e032c3eb80f7100e0ce434c849a84a71c943ed87f7144a1b9c23e82e70dba0d0432489ed043d08060ff83f30b6507fe3178596833b0a2c2fc82d7053a067410081ff0bb501c6038801900f201dc3e583310bea10cc43141fb8f8e004c57682d90032086c25787168363095c38b412f825e06c445f800508721d943bf870f0afa06dc3ca82f5018603d428e83db07de14e435681fb06c612840888979087d06c6097800509ce06c413487f70fb61c9412987e70ade014c2f381f7068205440ab83d70c92192c159c2470999094e3b2828b0af607ec12986ad0b4a12840888aed05c20b9c12b8979044214740d9884884a715ec1ed80f483f717e44a98a58836322fc097c0050b5604ae2d4863d09621f7a072c77f05920892047ca5f0a6d017602e80290fa2234427385ab13ae07ec1b3812b05de1d3202ec7d1013a00a4468805d01ca0cf413282610dd60cfc01488d109ce16ac047812b0962287c30a86650c922c842da86f90afa1762072c63f05ce0bbc072808f159503962d587f3011e1da43a686c10afa0b0c4a688a5070217f431184150062094a047c5ab0fe6189c34a8a1f0e9212b4360857d11a501763e8809d00522344273808f025e0172047c2f500bb0174455874a80bb22ac3a482c30afa11cc02e80650d2603940d8804504e6222410680e10d9100a646387c500521dcc04e808f05660b8c46583c1859202dc43e80bd019b1d3406686a885670acc3b988d109ce04be4c486eb067e04bc590432f8bc629a41b785a10a510ace01484710139023e04e88d109ce2c5415986eb0ad606a413481f3068207e40e2812f011d0ace4fe87750f05027646887450e5612c4511402985661f443b988d10ff218fc19a82bd017a1d24197809d0ec60e541e080290ea9027615e809c8ff302f43a187f90c4e242e31b8afb0c721db62d387588e87) (ReplayFast.packedGroup 6 0x40c08639094e00040c08afb0c6e001442381438b4e258208ec5a706010206040803d0512182c0008af7030204740a18755029a20bc3ae414d89ae25dc4f484ad0eb1047650c87610c6a1fcc5414081800200f457b87570dea1d440c0874b023a020431c875d0e9a127c30484d70516048c50741438ad20da455d889b0881018e03183b080df135c223862d0fc222e4542832700dd04be316828b0caa19642e487fb002e04ba02dc5ad0af6175a01ec05b0eca001401e412f81a21284422403d853e0a243a1852f0efe02e401e829c80b7016c3928795023b035c00288d505560cfc19e823d02a2055c0ad84cc8217160441340a9943611e4281405b80b61c943fb87db0f2a020613f8005054e0a9417e833f067a033c11e8157043e19b4346861d05a6041c56884810879016e002805b0c5a2acc42387a30e9a1e9426b833f029e02a202dc05b000a0cd43d180d50f4a0cfc0a78a85010222e412f814310622542040c60909ae19543a685c301521e6c249889080b7020402d40d5800a211a040c765000a0cfc0ad8325064e1c9c403880d0ff6182426b80810ca9034632a85c3012a02a625786788103005c42284a1021e01be2e1888480b7001419f815b021500160008005102e06044178001000a205c0c0843905ce020402d87ad05c600040028081101e0b9c40b818102b601bc14488091282166c3c04081800a000440b807795ee1d9a037c001000a1e5c17487ad102e0604173843900de016e1458a9d14fe044457d805b0c6d01be00080050f2e0ba43d688170d2a1d9a02dc6bb158d003e0488269109d001602d82890bee001403b800e80b7001402d800103020b9c0a6860b01aa02a408e405b800a003c0008af705ce016c17480810c1601ba040c00103020b9c0a6405b80022bdc223818105ce0202007c00f00b60a2c14480d080b7016c173800500020604075c60b0299016e007805b01ab0ba43a5405b801e1d34002800105ce016c0078439030229fa007c005001e0ba406a828d051e0a2450640d58002060417380d50c1604ba06ac00103021e3c37f8194801f0b9c00786090361003e17380d5001e1e8a06ac00105ce00140c0828b025d016e0c088b915ee1d72002c00500d6016c002844706720b9c21c80f101d622fc144860b05b60b7405983ff056e035441640eb909a1e5202dc00500b601ae31688be80b7001419c833705ce201c30486570b6a196426f84dd097a22e440687db0fee1c9c2e285c90b8620540428a25010e0f5427784f1092e016c144859b0efe15944da8053081e1b1c36286b30dba0e242a3405b8fb61fdc39282e70f2a0ba417882f30f5619f414582db05ba096402d8105030618140558007084603f4010843e80b7066c07a4005800a016c075860b00020604212844705ce10e432c8657097a224c2e4896505120ac415b82bb00d5053632b86390912048e57d81230c6d04be32b863915f618dc25381238b260252075c0010302111c17380eb00ee17dc03782e9010204760008181087229fc3a640818c7218dc04085a710fd020631c84a70c6e2a7416d86bb021a020427082590cb501be00081810f22056c54c84ef0e9612f4037865a80ef00040c082e70cb2195c25e86810002060403b40eb80022bdc054c74b00022bdc09280a881a31d2c054c2e90e9902561e9818880ef1d2c037c6390c6e164c4ce406b83ce00540cb8605091a10da02dc0050eca01ac02d860b05ce03c4037880d02b60d0c03b80f680df18a43158a250bf2182c39384470872048c25e865100de032c46a406f85120a7c39382b1056e14bc15d81bf029a254c4088269035215ac0f9406b8eca016c144860b05ce03c4037880d02b60d0c03b806b11a901de11f815b05120a7c3ed87f705ce032c158852f14ee2bf4068818301e901be3058727088e10e4054807900ee05c420f86590cae249425e85c30b8a2894257806f0f9e11e404a88d501960adc0f38197002a2ab202dc79501ae0bcc178872500b6139c46a838d01ed016e3ca80d7122e2032002c00505d20b9c02d80eb0f1e0a24000896f0c1606040c5875c81d7016c00282e700020604075815b025d03ae17382e901d60474144800112de060445c82cf08720cd4078819d02fe07440008181087222e43048afb091212ea0cec289032b18240c5c94710b6195c24485c303130f2c443412f917218240ca411d85120802075c001030222e4304879102b6196454c84bd09dd03a60d081c30509016e002880703120b3c17487950c5618a451282e7087203c402d812f029e056c0e8806d8eca12bc406405b8512182439388a90576240c553811d01d603a43c387d7029e09cc036805b082e02920c4c00505d206240ad8795100e0b9c097811d8512182439388a911620aec4818aa701d603a43eb88150f0e09cc01e805b023a0d0c10787e70afa08ac408418985ce042e40388b910190016173818b0216182c17381b1000a003e0c487ab0cb2195c26e85c315f62242002c2910c1606241738439033a003c0ad82e700020a4414f80050efe080658088a8800b1fdc392815b1412282c002830a82170b9c0d8818b03f601c4085400f8cb2195c31c8afb001d07ee38d815b13ed06c60c488070f460a2c42d8afb0c6e25642d3896682170b9c0c581890c12042c3d287ab02b6196432b84bd09ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10400886ef0302182441a845f0caa180c091410583921bec2c0886881e7189c54c80130012004400d88ef041e1c540008707029211ec00e82250e3213bc25e86270516010431c836715f603cc12181b10412189c10582e711f21bec162819c81e7004c008800904610166029897a803f014c11988f1038607d200ec0130292002400886f7003a031423d401d802623bc00e80f30416033c00480110036056c383815302b2089438c814900861c24388839708c61c544e580590df6007c08282270e4623ec3908975034620dc4f888af047e07da113c20b0e121c4401a88f9039207dc11f866d0cfa1adc1c4854b0bd2144c367401f808615ac2b2801e820b082c02187090e2207d40e4883d0e4625d447d872080b3010c01f82c504f21604106401f8e4223ec391401d8416052415382a9003a083c23d401d8e22004c0048011003623bc0ac803502a6091433186a305ce056c383814f044a1c64105814900fa01ec03a839708c61c54393822712a20b9454e8105015603e4388803500e61a8433d866f04161c2400e8049106d007637d8059058a000c00f801d068e09842c4422780260044004820b10d61bbc0c08195069a173c42f4225802605240048011088e2a8423b40fb82b203ea0a4c22700260894004801100f6011402082290e32115c25e81490dee18244c2872911ae138c21e8485045d0526105829f008a004c0048041002221740a4823194e21c52114c01300120044414822c844f004c11288ef0012004400d8229044e1c62114c4950e4e08a4588890c845f01ec03a807d041607144a885f112f20b9c3e442278416004c0048011044e08b64c286f6845317ec31c42278d02035c48d422580260044004889684171c9c10582250be218dc31c8afb094e169c1e942258dfe01f403d80750086004c00480410022081451c8aa911de0ae4112875280bb000402e4225800208865508872843f004c00480110e2a00042d48028842721cc107c0c50417004c00480110ded08264ac86bb07a5080612f859883f70c3414882da83cf0d2c1a8827d02c9074e1658170829b107403c85810bbe2a2c0a641c58c36219a0e1c23d0d0906c60d888150c7218f431286230b5e1c2a0d8c81503621894311870b09721d8a0d8c8150c6e169c40a8afb0e16129c3b1419d85161aa418888ed03fe10120cdc28b12590656304865683170934110400f85121fc43138a9d05b6003c12a84028313032c47f40e1857a0a2400a80e1135e0ac20bfc3230fe1017e161829303a6017c35c4175881a13b2037c56f03920e1c330806f097e153426285eb0a2a144c41082a9049203640ba40318aee082c01840e3886a038c22d41759286219433e8409000e012c1d2417186a20d240ba816482af0de41ba895c82a318a42e5412f87a6006429883cb06b60d7c222412981ae10942288681055224d40e481c5026a1bf443a41258af6210208cc5670e01045e3a785a706e5045620e85de821f18bc302410b8986114a04ec8c5013903ae25184b281ab059435d40b3884a02cc26486bd10561acc06c838b08a102ce21288d5089a036439c4095889e113406d887481231ef40d4876a80ef06ec0d9835e80e304ec077406f870e158c2a5406b85120ae4157403d825222f201bc3e3046900961fe830f0b7d00860008802802f035c3ae40058c02146c04a4001800a00043b38001000a005c0c089470c72292431b4017800a000440b4005807a00143ef8001002e00f4002818110b618dc2d382e310fd0016000801703020014148832301d5003e14882dd0b3602cc4474005802e003c002812513650016010800f0002005c0c0803d000a0d041308229045a1d7c42d8637092a286427988cd121e101c3b1896b0ea900860928016801f000400b800f02b6060457b8b12801f005c0008181000a0084007834080432b8c42d400f8002005c57b818100e203f407b80d310b61254253863708820474010836904ca003a00bc03d00d61d9401e88bf002e203401286090c16201c3ca80d7122d0096037880d02b61c9c145833501e203d40c1803706461fec1668795010e0a74012819300ed00de07a828b066a03c416d8191053a00dc166406f901a056c393828b000a000407a818310fa0aec3ca81fb00e20d0448b80fd1396098404880d3008e009421185ed0c0a0a940cd823d05b60b8433687fb022e045436d80a5080e13c406b84ce804b20340ad800500e20d0448b80fd13ca10fc0108265115d005e012828b08720cd4078872700de18243058807059a1e5414e868101ea12f40c882e10232005a037c727051610e419a80f1018602e44f9806f01aa0c8c166829d0322064c08782e081ab0b6c576819b155901be39388b9064601ba012c02501aa12bc250811901ea1f1c00c40d58c161e5430488070e4e10e40788681097a005e30480d5064a1fec00b815081ab18243e48115015101de2118604804b0a2c21c80f100ee055c06a847900ee0a2c01287270ff604bc329810a82af12bc250809513d2170c26d84f502ae1774393827282af16540ff810f87fe181206ac077051610e401283250e4e005c3e787fa80ef135c393812e80df1fec19284d7021e01ba01ec001007a205c06a8077101d05462828503083611e20a6c41d12090206109824a807b020401e800513660cfa01ec081007a) (ReplayFast.packedGroup 6 0x188c31385f10bf20df414d83af0a7616c452683cb003214c44e78011131e03045558a1104761dba1d7c623075e14cc3da863c875f188c312837d0bf214941808534861f263c1e580190a62004214dc6230c4a0df40c085f9036e14ec2d883cb003214c4008892f0ea507a614d81e903f908be117830e87470f241d742df8746103207bc14f05be03dc0658882884709e41a44401838a0f5c1d643a988d60ea4042806107920ed21bac3750fed0f0e1e2837b08020714110815707590cc61fa83c3066213921fdc3c50bc10fde1cb896c86eb0fec21183f706ea18e424a84ec86eb0fec1fb86230c4a0dd427684951441108e21084230c4a0dd41c98a20884718e457d83f506e910863118ade883f0e0431c441b810a095c0e185de85830f4c0bc840280b3159c02c422f858208ba18bc2c1062d0f060f583c081c711ac071405b8826016a20cc3810ffd1056273847682fb139c0be441189ce1082207c4e709c1050e2838142881b14040a144098a0a050a203c4ff0285100e284814282ef05dc0a1417b82f6050a0b4c169028505ae0b58142880313440a143fd8942050a1fac49f02850fce27e814282f305e40a143ef89f2050a1f2c46102850f8e234814287af119c0a143d388e6050a1e7c4fb02850f3620f81428793106c0a143c58832050a1e1c4f702850ea626c8142874b136c0a143a389aa050a1cfc4d302850e5e26b8142872b10540a14393895a050a1c7c41102850e36255814282db05b40a143838962050a1c0c4a9028505ce0b9814286f711b40a143798346239a1bac019079614c435541d384f2074a1b2c123038a013a11cc2ff04710d862c08a8686bf03cc56142fb85f607dc026867e86b706bc0ea810711b50d4e162887a8063056415f82791296099c018433182960d2a0a1c80d06621d7c25c84a712c2050c52d422f862e03fe0b38256805f284401782b9068620e40de81fd01fe08ba1a1c01b10810cc64068a210c7218f4312814281c70714071432f8b56084a0dac269036a1afa193c0430ca9065e2f98197055d0c8608382790b4e068c2ec413b81da051c09d834c85bb059416e4317861e0d2418a82f8861f0b041a5835104fa099a127c3851039079e06b886a81430d2c127813b01420212004c00903cd074e00481d280ef002403b40d5801203520abc00902ad00ce004803282e300240b8430b80120e8a181c00908e90be60048a7485ef002444540bb801202ea179c00911010bbe0048a9484e3002413842df8012210a16bc00913e50b4e0048316858700241ad42bb80120d82159c00907990a460048888850b00241e7427780120d7a13ac009078509ce004845884cf0024419425f8012197212ec0090b99095e004827482cb00240b240858012021212ac24f03c9094e0d48088849b0e244fc424b896e21844ca863c840b2b943a5412f88c61152095c5f10bfa00443a98a11053a1dbc16282c70dda08ec39a410180121dbc102860b13e50046004833500221cd431f810107860f341e7812f0e2a00a402e8525023a04aa122c6f70e6a00040628714825f139c2378267025d018e2c0841d00c5090e08380f302b2013a11ec2c506a108ee004861b05fe09fc1af836106ba2be443588f9126a06fc065807d0e26117c2da84bd0c9d080629f8200829b14fc0a6400f8a7e003a070c53f01c106c629f8522806300c40d842398ce606c20a0c141036108de56281b0846309740d8422f870606c2116c825036108a64be81b0844f0b7c0d84225923e06c2110c9310361087e3d481b0842724ac0d8420f913e06c2105c9c9036108264e381b083d314fc3d841e391f606c20efc1df036107860f181b083b307640d841d583aa06c20edc1e1036107161c781b08387171c0d841a38b8206c20adc521036105660ed81b08293181c0d841238c1a06c2083c577036104162bc81b081fb14fc2c140f38c1e06c2068c575036102a629f81e880fb15640d8407b8aa606c203ac5510361013e2aa81b0808b153c0d840438b8a06c2020c51f036100fe28c81b0806b14fc1ca401d8a7e0e4a00dc5710361004e29f861280230004116400980ea01f403d82130036082c03e807b00ea01140208439003a1c6400480010de611a422b84bd09ae1ca40e28951043e1c9a004c7070012004400986f7003605cc00e8719008a010401a86ef09ae182441a845f0c0617ec06840358e0e004c00d801d0e3200fc47780430036139c388870907ae082c38c8045006a010413f82fd10d62be40e282ff0f16279c06784bd0906091c36a86d30dae115c359868d0cc6119c083870d05aa013c2c780fd0dba025c1b282768087006c004801100261bdc03e807b00ea254434a8726807f00fc020846902f20b1c081401d80260044004801d0ea600044ff86f6803b006c004801100261bdc05e83f502e6082c00988ef0d0212f422384390152006e004801100261bdc05e807b00ea01f400980090022088403d807500fa082c00d827f12a217b421e8495132e1c9a00dc72700260024008801b11de082c1078715029211ec00e82250e32010c0798871020a12544c88af90c361e2c0e285b5097a048c2ff84230bea0ea42f785430361048e02280411622117a082c0010e0e1c64105804109de13cc25e840702462be43c585b514e2090c08281b082471c6402280130012)) (q (ReplayFast.packedGroup 6 0x9c33540bb95021a0c0038027156a0e2c35986e50b7a0eec08580970175042e24e84ec81f7130c587844706ae0c1418382f5086e042c07d844f089a0364151818502be07da07dc0730dd21a0c26185e5084a10ac07d410b860e0c1418b866f086e130c43a8095021610b415184e9030b07bc0d3880b000d012e261800301d62c3c05a8013060a0c1c17a81b1086e01cc34186e9030a0aa40fa80d9009621d404a81cf94da12fc2f280fb945616f41dd80fa8097130c58780730dd2111c1ab804b000e073c22685e50bd228ac0c6858f0b79073e2618b0f02bf0e6c0af84f0830b000c182830709862c3c0d880730dd2111c1ab80b500260a8c46a844f08a61794216842b145621d42de83bb030906c6261835f0f9906160018305060e0bd4261839d03f20d7c21b868301f7057c05dc49d09dd02d60098003060a0c1c26180d708a603ec43a88ff0986035c2298385000603ac15481bf0026113c2f28a2b0b6a01ec1828307161e03ec03986e90d3a17a40e781850ab616f42c3852b0036041c3be40138006130c00980d701d6113c22982a90bca151451540138006130c00981c90aca02ec05a80eb8bda0a8422740b5816a0aa205dc4c30bd203ac22640b584462c92009c0bb084a18fc14f84470026000c17f82f505ce130c46a8ad705420a8c0758b250ab6157405a88410f4d02d614580e5016a1eec496873281d7178c2a08a2a818f1cec1b389970b4e03aa05dc00305ea0bfc31f829f088e004c17380bb0a4a294c05ac62705162a7416d81b10c0a02d406383fe8177294c05d872d0ed61df416386ae817702ec162886d0e6502ee14586270d5221f40db80bb10010396105877c81b70f0455140c78182031c39a873316061cb202ac32f01ca1d12001c8b70986111c4c48357103222cc32688cf01b603642f286190c2e16d4152844d037e091c1c2854500f615cc2ad84ed08360c5c039809508c219bc34e83df074e0e7402a8003039d106e26188b30c32262422383570c9a185c40c80db119e0a9412385e5089a15142b984ed037e16d41c2807b0ab6115c540841a88af130c459864d0bca185c226838b0d661b942de441b874e0f7c1df4401898612441afc4c31475056615f815906bd0fee1478970849b035c069829b03a21acc12641d983b2228a1fcc56314b90f9e0278abe87ab14d41f385d68787013c31b437790060f0c31283770c710f0e40182e30c6e188c3e18abd0eb5053613d814c875328fc0fc4377894e1d6a0c5c2c505160d241a582f30e3a04e431782d910fa062a176c2ed14890cae19583a50cb10dd609181c5090d0c9e0b5817b01090b8e2d783f885bf0f141da42378392014c02c81191016069c131826b03a108862c083fa83c718241cb865883c30fd41c9830e83bf013c11b40e783be0f4c07381e3038a115c0f083a883bf03441e983c50442048c0e2840103c608941da837703be0064030848702d20b7a15bc3c50465093e1e280d107ae0714119840108060ed44b1802c84770784035423382f605ac20d412f885e048c0e2812f01a20f0a105c04f11b906ee0c086390c6e2bec2d3898283130a24079860482571ad436b411382920c9a070c11308ca01fc54840998cce0a6a027c12b013206cc0274099837604aa027c23b0132188c3128181061e038413a81890ed6013c05b8732809f16ac311862503020c3c10587b30ade04ac0cf85f10bf2014c0fa81bf0036083c127804e831306dc09540e1813208ec09580e1036e1daa070c099047606043118625061e09d404c86270f32188c3128181061e04ac0cf86150be217f42fc81eb07aa04cc3c280e10e66254c09987850aca00743d9823300a6098c13581f5037e0b8c1738189056d0b8e3d787050c96192425e85b71572132c3dc423b830204ac11d862706ea06dc3b4877705c601721bac1810476189c1ba89fd0f410dd602e800113fe1f7a17dc37505f501be1ba806e81670dd4059446786ea20aa1cec375073911861ba8a6882bf0dd40af445b86ea28f222cc375106d11461ba89f0887f0dd44ee443786ea285a214c3750cd1109e1ba86dc881b0dd433643ed86ea198a1bec3750cf901ce1ba8072862f0dd433d429b86ea19fa0f6c375130107461ba88ae81ef0e1c56b4099825606dc07b89d1013103de14d81d1025606cc0dd819f0c4e07b443880b70e62014c00d88f101ed07b614d818103a204ac0cf85f10bf207b418b83ed016e08cc1be872e87db156c0d981bb033e0d7430f813303e606fc03e85b50f150c5e14d81d1062e014c1f64317857207442ad85f113720fb40e841ed83da0c5a1d7c17b04cd07b60c0812b00a607b457c83af07db04ac0db85ab0476006c0f4863c875f1cbc05b861e83d3188c1178a3303d10c5e130812b03020df407b80b7062e187a07bc55b025606dc2d5823b01ee2304397801b157a07a207bc12b033e08ec0fa81bf075e187c15c81fd01ee0b4a1d7c2050be217f441d437d8266006a14dc1d1025606dc14d857b0ee10a6e09581b3037606dc2d5823b030218943118627003615ec36f879d079602dc55e81e902661e220e8c12b036606dc2d5823b0c4a188c31385f90a6a00cc1e580b707da0ddc0e8814f01721d543a489090e5504ae09585f90b6214ec1f6863c8257060431286230c4e0f2c00c85310256224211dc1810c4a) (ReplayFast.packedGroup 6 0x34c0e8826b05f500e612486a70d6200042f5827f0a960e243408645026a0c2201bc1c900a6016411b81191016069c101826b04c6199c01e829a80470d541ac854a802f09ac0124013802e1caa002c023000a004c1cb814d07c60daa009c023047e00e4009803706660bd43de87bf0f32265c1f381e08027004c1998812802700e43d68023006e0b9c1458817116a2a744cb83c315f60f9c2458383002500e611f803705d21f02002c00500720ccc4084039804600e43df814d100e00d40e4856511ca109402887e707a60f1414b857b092a257a01cc807006a008c0a681c90aca01440e987e70a1a0f4c1e288110af609a422483b4800b00141998023029a07242b2820b0c7e03c440280510fca0f4c1e280c1005221bc3de840302860b1c19840058072202401181c90aca01443f48333000a204a01cc03914c216ac2ce8023029a07242b2805112fe1f9408e83d307ea0e7c0874051870e153201cc0230072061c3ae40398b3a16ac4bf8804806f159441140238392159442584eb03a615344118039026214540b382f1004601bc06c844b006e09bc19d83170fd900de50081f70cce2a0414d40238aca208c0b382f105d20bd40e985130a2a0724425813100721534199814d01e209a450081f700460574049805104ba04ac1c4402387da01cc18b86d70d421b8433786750432015c1cd825d0672008c1dc84cf09da0f8401b40238b46008a12ec47f09e1059e0b38333029a08fc3df804f117618ec24a8b090366289c1b180c108821eda11fc167029a0b1c05b8a57041609b20b3c3330d12053203fc62110b60b1c1a5834905f2059c12e807e83d3082c3ed414d874205340e4856501ae212a0a6c3a103921594585884b09d6074c2a688230a2a15940e48039029a08fc06981e907121ac435b8007081a012447b41e98aca08da002c04f0b562c6c2bd83c50bae0e4c1fa85e10ba217cc002414d82322804521400f8646003a017c8c505821ccc1058741029a284c39981e905a6288c08f802e83d323342ce863d142207a431b414d858209c43994031829a00c2138c2710e550b0604e87470e56188416042e5813a1cca165c2cb144508ce1e280d104650b2e1c982cb11822b7a047c57d011d0b2e1fa82ca85bf006c2d683d485970e4c528422981a208a2160c85b15be28ca15bc5a70b5e0c3a151c39306f20fd437842a187fa01b214bc3c5058109ee00c853107960d72063c0c70615097e00087408497056c15d409f8e7a00043fe40798bbe0fac20887eb00f2027c45380a880db092c1c9806c849728941c182b4848f0e1c51683b684730b1c0bc834a846b2004408824b0ec1088e1f2885283e3167c2d0842682ab05540ae837c83df09242a440a3814610420f1c61b0471054e3138603086610d43fa8464825b054c183812c828b28d407582a881f7123c0a2840e80ff01fc18d819501f6196a09bc381056e025a096c0d3025a131c09b41db800200a20eac51d052e18120e9c56510ad073e14189ee83630d2c0d88348814302841a441b182d6095a0c5c3270811061e1c18894830b0f94535417783b6056c068836482eb12f4261838106f6043e1e284068167041405940418082043a0b4c327069d01c630185f5086210bc03882b082bf160403283d305bd04e61f183f680bf0a4c02f827b0d71042e1c3856313d503ee242840e81c305dc0b48084818f10c413b40bb800210e40c0804f005102d61cb80b504be078a05ac1770792050a059c15b03aa0d9204bc37b012b0f14201401180221d92045c23308110046008872b01ae21ac3a680030c4e18e424a8829083100463b2808b0e9e02543a482c910fa02dc05f8010812b022c3a782f50eca1a2c07880bf018202dc37b802903660cba045c003058e05e405b835104c2023405f80c10dee1d6c1468a57084a0a743b086cb033e15ac47a8a070115023605b874916062bfa045c6f50ea202fc05b88770dee060c52b876112220dc4059404b878a175a013c42d01b2113a001c4c3004e1a0400187d0804f000c320401387960064070400380060bfc17a82e7016a004c02580270ed21dac4ea886d016e2a7405e88eb02720022013c00305ce0bd417f80b50026012c40d800305ce0bd417f80b50026012c16581d3004d012e399873103161cb2013c76908461e62009c0b50026000c182830705ea130c58780270ade012c21b807310ea025434186e9039d012e013856f088e0d5c05a801300060c1417f82f509860d7c540804b1456179430c8617089e1134151838b03e21ac434f842707b2102c04584ed092a0f8424c808c8097130c540835f004e15bc2b5855b000603ac05a80130b6a190c06381f1012e10ac0254097889a17bc1c581870b16145c358404b89862a041af80030026156c2da80c703e20c1417f82f5084a012c1dd83d9081616f404584ed0dc612541f0869f011b02ec0d08218809710942618a8106be000c009855b0b6a031c0f88643088e0d5c17f82f51582163c2c3804b012e023427784950175031e0df82a314c601ea05dc56b033e08d438186270c7622ec47480c680971094261835f00060bfc17a84f10216022c36886a505ca08d2013c04b09862c3c2238357016a004c001830501f6100454082a30382235422784530bca10b42158a2b01761ac4371838b0b7a05d455a83bb077a))) (q (q (ReplayFast.packedGroup 6 0xe5437880938ad21e7a046c27900da156c2b1855d023a02042f087e5072a02343cf406d884201b2047c1a9134502362d383c70a36023a044c3c501a20de2040c279044101ee287859f0a5501b603d806d0c7901ee2d7853100f6020404489cf00d3041c13c82c5047a08cc193817b00d20762044c07b059616bc0408083063e0c042d5859d0352292c04682e3011204a43cf824f12cd02361e580190a6209dc1c082ef06f60f943cf898b12cd020e2d7853100320f2c1ae82bb0b56090c0de8a10810316bc29883cb00f60c042ce88ad12fe067c4e782c504f20a7411e85fd02e6107c064407b82f216bc298801907960d7403980ff04720b1c169835101260c7c2e785d504a209e444889cf03ca04cc03d40738c4218e403983f500d901fe3b580010eed016602c87b280ef027c3dc40738b4e2254037c383001d0196061800e80c302e4007405f95ce003a02ec16d001d004e23581230025015e1c6800e808f0dec1198094808305cc007403d818a003a015c0bd001f1d94007875b005618dc31c85a7094900ae3b2800f0eb6188c3bc84a51441002600481b080530a344ad4013820a019405980e3052100462ce8912801f1d9400780110e9603cc014801300621d3c000872b057a295c1814013801e00443a58029087200ac3a78159002500ae008874b005210e400081db0e5605fc3b34013861a0ae43f88080802300a4313800f0056004c2b5803d00221d740a982810c6e142c4dd4011801e004c01581eb053e00a4313842500221d9c08984bd089a0e1411380d10eaa0da41ee843a807b0524091876700221d72009c0290c4e003c3b0803f00261d9c008875d02460a041fd8077065d00ae01482cf0e9201fc014800f0e9e1d2431382cf0516020c1628b03019a037c05880af062610143b380410022048c3ae4029801e00a43a7874d00261d9c01e874b06861d84008875d0ea21bd44358af9019606fc015856b0fb206a450380570e560b1c02e835104c207e4023810308d6267c3aa405d85fe053c0bc89d909821e2c2b9898d077d015e0d4856b05fa033c01c897508b100ae3a4808d020e09e4162802b041a08f41a4809b00d204f40be8232807b00a43a7822f001e10e4018828903fa01cc0568140806300fc0278a11031202c403b4013801e18840094029801e02ec21c87df00ba1d9c009c11310b618dc57d84850241003e009874f00021cac3ee800e804b0b9c01e400f804a004c3a78765000210e4018874b00ae1cac15e800f0d5202dc05f87670dee06cc01440578fbe1d3a018c0130e9e1d243a886f5006209a40e48565140207dc47c8a370d2e1a1c3388283040600041a088d9024e058402b806f01b900c6009874f039215940128765066e07cc0cf88a103521d82012c0130e9e1d9405d84390dea01743b3803100be291c0308749000a29dc2da874305ce0bc40ca865b004a1d7425e858d0b16109407585ee80c302d4009874f0062000439582e900c102d6009874f00620004395833f067a02d4152827f00c102d6009874f00021cac164826100be00c437a81bf039a055405a820706c215f43aa822b0ec101fe000872b00c30b2406d405f80be1674009874f087201743b3876500021cac2d385af14320ad42af83f5073e1d541e9810e80bf1d94009874f0872017442f87668063004c3a7843900ba1d9c3b280bb00021cac3a5860b00c2017c3a4856500621d5400e81390eba109436c82470a26280a02fc7650e96004c3a780010e5602ec05f80b7020206bc02f40618e961d94009874f087201743b380010e560af4007874d0176018403f80bf016a02dc02f8100816b1d440cf81b70ec223344e581f080ff004c3a7874b0eca10e402e876700021cac15e800f0e9a0bb4305874914ee278c2b280130e9e000439582bd05121bd435f81b505ce06a40d381a107320ac4157875d019606fc085843e80c30bb437a80610e9229dc4f1837c80c30a2435c808706fa0bac132833c8063004c3a78765017610e402e87670062000439583d3016a1d7401a842500fe0364042806107920e8c347840281b3182c19481510cb20e7c03682b5071e100a03fc60b01c20ca454740318c160caa009c7650416004c3138761132e0a2c1b38afb0b3a169c15a8959033a0b144bf87488027004c3a4827900fe0afc095803110be18f41a4862301b21de2095c5af0ef200c6009874900fe0afc13c87610c720bdc1a4849504ce243c018875480ff01fc31c863d0b5e1de203fc0130ec21d2413c807f0b3a23342af819f0eaa0d4c2c082c511b60d2412d80a880ff217c009808d0e9209e4162823d069218dc22e813d0c4a188c0be806c80271d3421c81310ece0604095874b0392001413f85b511f20aa41738195002601fc11c41318e9a10e4099874b025707ac039ca11045e01ca08cc3730e9d00260b2817b001103fe0dd88168127024c0b8827d02c9036610083e881270d2c07f817081031aa4039c83914810086010874480b31cdc00087e2809b006402640518f0a1e34000872e809b0f2c29882448093097c3de403d8c4e0b6a01cc04d0d3500de4f68263038e07bc0404007839215945858005006e001c0fa8a1d13da01241268203055228dc01c400783922c2c0d381a1000e1ac401e88210556152c06b8388807b06840e48b0b034e001c12480390552) (ReplayFast.packedGroup 6 0x39c005806b01c6029408780db01b2289400480e1072a062a035c77f010e1e52005c0e70efe01243ed872501e203b425e810b016e201c01387950192038c004825705120ae403582b102d20d3c0ee80cb01de0fbc46a800b018e200a013c56b140e06a406b80270172114c22781c1039217a4215883f0a5a07c422d88de810f021c057810e810f15ac3ed82e701ca04043d5808704fe24d44038451054e06ac57480cb018a200a076c03d01da0ddc00080e681db01bc3df40e78056034a06fc2610411034e1658744819f22d4082811e8177034408a83eb00ad01be0c0806f0c71012605d8793102201243de823500c61f5438f802b153e1d0458180070ef902ee40880490f7a0ae450882d3153e003c097818f0c72099c05a40af8b6a001402140a1916a043c08980cd01f5025616e810d0109023e097808480af0374021810100fa015a044c60111fa0222033c56f00cd02261478986803f014c06780d301ae07d400f836d08b10206029856c80af010c089404b8192038c050402d807a02ea004c00900d2012c3bf87e7011e00b2004c069001200b602b8802801301a402587db0e4a002421c802d07a600843a280810efe01760038035815e1e52016c43901120f1402585250012037c016803500ba020404a405d80d2017206fc439078a1494034858101be00d404a805d8f7e008405d805d016e050a06fc0690b021dfc1e2850d0aba037c3df809580d21dfc0d484390aba025405785dd0f2a098447940df83520f1413483a8812b01a429285b501be048405d80af0f7d00b64b1802c8097012c0d18088809701a402b880300121254025890f0fcd002603480ed012a1ab400487bf00ae02ea004c069012a1ab440883f1144a164c09e80e70efe16744bf8008827b01a404a86ad0b3a125402b8144813b0274095c00106ed03b609583f1028e04f42fd80db01b203b20a3c069100e125402b882906ed03b61e5827b016e033422a845f07c6043c0a3804d01c603b20a2c7e71022200c2b48369142904f605b80cd01fd020e05b80cd044501d6144894e801304f402b812b07e201a41e280e701a2177c04180c30b6602bc00480dd00ea087a09ec11b00ae0ddc2ce8069010604ee3bf881104a61f9a041c5a50105046e162811a8257164c04141218efe00143ca411b84f2010602083508203040c080808481cf16041e2886881ab0194142404d809a263a052c0c901c60472004c0a5015e002401580e6814b046c145808307a2087435d80d5064e0c441e68121014a050a08dc2c70572039e03482050e8a1eac0f38806814b0b1c23c83cf07e60a2c04185930d7603540ff83450236177c1d580a481070fc40348095144901f606e85f901b6036413d804480eb010c06e825704aa040c0ad8113021e011406d80d901ce09ec1c8841307e2175a031c01301ba0604021811301fe040c08080e304ae021403186390c6e12142d3853104f60f2c00c824b008a01f408381e480cf0da40d4891480c716bc20b85dc80bf0a6412c8074805b0eb401683b48027017c0318013084204f41e54063884204f400c40138026108409e8530802700440688277050a092c1ae82c304ea04ac091822906ca070c03381e500c609e400980850276117c0a5813f0699019e0e180d1045e090c04180ad04ce019c04283b10162174c1a6412b82560044068806912ce000c4d8822f048610541d683b3083a019a095c011025629540688af30c7a18e40ab85af0bf217ec2f88615088a09ec02284630b6a259c0ba8646802300f402f80108283023431e40118842077c1bb813d0de21e7c1b4856900222484487413d8b5e04a6094863c822b034408a4139800201ca053c61b05aa029c325413780d21efa062c42f07ca033405b80c504e5012e068804a826b06fc585413380ca2a4a098c385038a155c3dc411f81c2044a007c11f001d04be0b7800e825712dc00741298972003a088c111001d046e08d800e821b043400741278c7e18ca090c63f09c903fe32a80fe823b196407f41138cae03fa087c65b01fd042e1d280fe820b0c9407f4103863a03fa080c31b01fd03ae26e80fe81cf137c07f40e5862603fa071c31901fd03862e480fe81bf170c07f4043808603fa06ec14901fd036e31580fe81b318a407f40cd8c1203fa064c60b01fd03162318858803f15bc00f40178482005a061c12f049d02fe01f82de817b0a4c0cb40bb83b60dda05cc0d70289028615c828900d6028415840b7872e03fa05ac5fd127d012619a800f016a02f402440b5818a2002051c0a30bad02c60b1800e815f0ae416983af036102b620e8a7a813f201c001879481370184019409587fa003a049c3c5046607141eb80e7076a100c033837510a90236253800e81130a840074073807a0dda010c0210f7d01a6034805f8c4a017a036c215042e119a034c07301fe01a415b807301fe01a403681e10c7901b6311806f0c6901a60368069011215742b280e48113082c034806d011a0e4c049856b0ad2273c04487708127156c151877d078a0dfa046c08d023a18f2046c06900da15ac4ea406980da01a41c08b1b011a158c2ae811d01021f92046c069070201b42ad8321026e18f42d78093060101a6036808d064202542d78301003214c41e5835d0ad21b7c0af8068812b0234190827900da156c04085e103be)) (q (ReplayFast.packedGroup 6 0x8140008031039200d42b180230002024439287450073001c0394035801202443f3403181221dfc053806d0f5606fc57c402f80d2201a014c0690efd00260488008804b18440278294801300ac00480728037036c014400980021c943ed874500121dfc00387950572006602e80f480130024044803a800b018400c806505750006015803d00020014018802f0256013c037400580560004002804b007100160158001007a008414480f30572001402e806100ca025415982d7024e0c3456183470532018c16c401180fe1cb2000c01100d20002006c2c700ba2272000c011007a0004020800d006a03d2006c01b007a00fc040801b007e00dc1b1803d1006003443b8806800300f4401800b007e041c01b81eb00861efc0008054801b0344043800d01250046012808b00210096012806a807300f40104025804a00e40224043858a00ec02e828f00a60b0a01cc0d1008602ec02d827d00ad009601e8377004a013c023808f06c624a2012c09f004a1e54091803f0036019c01c81e308661eac04b86310516044402f82e0804b00fc00d808500f6026c012404581ba00fc021801b013201f405180ff008a019c0758390812f18c404b400394f2000a044c0890005024e0498002814f066c00140318062000a014c029000502960f48002813302fc001409783aa000a02ac0550005013e02780028123082c001408f943e000a046c8e10005022e0928002807f00fc0014087844a000a00dc01b00050216109800280b7016c001408190f2000a03dc3db000501c6586800280db0cb400140678d5a000a02eca570005014e0dc8002809306640014047841e000a01dc92d000500e62d28002806f14e400140358366000a016c57b0005009e2d68002804b14d4001401f8a6e000a00cc51d0005005628d8002802715f4001400f8b56000a005c1b7000500262bf8002800b03cc058812f04ce08ec042400380160124001802d026e01a4007801300121dfc00c8377000a011c3f38035009215ac040826b00a606a43ed801f01f10016001801906ee012403480130efe06a400780090a1a00143f380fd119a2234040859d06c609842ec81850b6a0fe440340058006002c016813700320ddc00780f1002601a43bf804900120f141bd809702d60c9c12b80050f2a0ae418a80710616005415680bd03ba03bc05a8074800b01240d480050b6a17742ce88cc80330124001806900261dfc00c80670fcd006600c800f0092000c03480130efe002c016813700121f6c39283c5018603440458807097a009c01a4019800601a4009877f001e002c3ed8725005a017409b40138006002c016811b026d003e073800380e6002c001800f00261f6c392808f009203d40c1835b02b61dfc0d4856b00ce24543f3837106de03444e58a07084e119c358838b15ae201c0bb8365026a0812007c00f0092023c00180f5051a00640cf81a9002e0a7200cc0f503060124005855d13961f6c286803b15d2006410282b90fb600ec5088585031e06443bf8039006e1eac0fd85f115850066024800b010e04b4052400f80921574005850d011e00ec043800300ca27944e5800f033e06a40d281ad1422081409680a7103e02ac14e859f0c2e16dc04682c50c9208440128768801f272c4f2806500c2157428688cd15d201ec2ce8637028218f4094892106ce188c0078993087a224400c82d308ce17b403680af0edd000e039800b005a1efc0478003040a02440058049026616143b580670f6603440bb822d0f720e1456b4091812202b402440378c3603a44ec8037050e0262056c8cd0b4204cc4e58183015902460cf82d1012102b62ae850d0e0a1ebc03d8ae9119a119c2ce8993092a18ec25a8615050e1e62001c073015a1dac024856b0016024401c829f01e20b3400187b90e0a1ebc003899f12ea048c3d981ed026203443cc86a90266064c11840ad80e601240568107016e06940d6800b00061ee40918049025a1c143d781331396075c059815b0f66078c57a859f015502de056800b0092000c3dc813301661ecc2b48926815b0124005855d010e143409687050f5e04cc4e58183051a02940d680a70f32189c05586170b6e192417382db0b3e084404640ab8852119c34881090155029e30d827f05fe0a1c435806d014d0296005804900f62ba421484670d2202ac0e7861b0211023e01583a0811b16dc2c84087893216840434063821a095a00bc2c50efd002e00580a500c6190400b800b014a018c02481a9011a1674047899f0fcd023e02180d1015a175c2098056811b005c0058043014a018c024856b035207ac06e813b01a2037c05d4017802e1dfc05080a4802f002c03180a48017029400580490056023405b804b040a072400281a90aba1c943a2897f03e6167c1308017011e0bf43d540b7814a0234050877e811b029402481810c6e16744bf81810c6e169c57d8639011a273c050c2c504f208f41a4812f0201025603080d4811f039445a808f069a17dc3e4812f05b6028404a821b04b1023e45a80e5019e0d3408e813f011d02be0e5818c814b00ac035804d830218e457d8637011a169c026408786de2852037c639022e18da035c06b02721efa035c041118a0304020c02b0041002e037800b008206c4076400b81da0b140054041801603b408182f3058a0102005c0ed0092) (q (ReplayFast.packedGroup 3 0xc01e809d026e0004001803d013a1ebc1bb800500221c14172800700a200840278009011e005424a800b00b2003403b8a7100e9003607b80008017000c00a800f06ee00b4038808d00f60d8c0198969004a01da002c003007a008400280488013000c0278119011d000e00182b901220062001c02b040a002c006800301a60004004801d006a02945648091005e1c94011400b801a000c05080288007000c04887450002029404887250071000e000800d001200d404887450efe005c005801300da09e40df80791292038440380030152033400f803700ce009c221801a8047020c0038376801b008c048800c8047) (ReplayFast.packedGroup 0 0x158003007a000402680208003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h44 h56 h58 h59 h60 h62 h64 h74 h90 h94 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1005,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121)⟩,⟨(R u71 Z331 71),(R u57 Z1250 57),(R u37 Z2285 37),Z3386⟩,⟨(R u74 Z576 74),Z1568,Z2483,Z3907⟩,⟨Z810,Z1760,(R u120 Z2692 120),Z3998⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1072 u69 69) u86 86),Z2059,(R u121 Z3132 121)⟩,⟨(R u71 Z368 71),Z1353,Z2359,Z3524⟩,⟨(R u74 Z696 74),Z1591,(R u121 Z2529 121),Z3928⟩,⟨(R u22 Z865 22),(R (R Z1840 u44 44) u164 164),(R u22 Z2772 22),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3225⟩,⟨(R u90 (R u74 Z482 74) 90),Z1426,Z2385,Z3670⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606,Z3954⟩,⟨Z919,(R u101 Z1889 101),(R u120 Z2833 120),Z4078⟩⟩,⟨⟨Z185,Z1182,Z2250,Z3318⟩,⟨Z522,(R Z1498 u94 94),Z2430,Z3816⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1704 65) 101),Z2651,(R Z3974 u14 14)⟩,⟨Z958,(R u37 Z1913 37),(R (R u120 Z2911 120) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,Z2022,(R u121 Z3037 121)⟩,⟨(R u7 Z335 7),(R u121 (R u90 Z1265 90) 121),(R u101 Z2310 101),Z3425⟩,⟨(R (R Z623 u5 5) u14 14),Z1577,(R Z2487 u128 128),Z3913⟩,⟨(R u1 Z823 1),Z1787,(R u37 Z2710 37),Z4038⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u22 Z1087 22),(R u57 Z2074 57),(R u121 Z3142 121)⟩,⟨(R u1 Z401 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2367,Z3610⟩,⟨(R u7 Z713 7),Z1597,(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨(R u22 Z877 22),Z1852,Z2784,Z4060⟩⟩,⟨⟨Z155,(R u7 Z1149 7),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z488 74),(R u90 Z1434 90),Z2394,Z3696⟩,⟨(R u71 Z749 71),(R (R Z1654 u94 94) u128 128),(R (R Z2616 u59 59) u179 179),(R Z3960 u14 14)⟩,⟨Z926,(R u101 Z1895 101),(R u120 Z2841 120),Z4084⟩⟩,⟨⟨Z189,(R u22 Z1193 22),Z2256,Z3324⟩,⟨Z535,Z1554,Z2437,Z3824⟩,⟨Z791,Z1726,(R u60 Z2661 60),Z3983⟩,⟨Z969,(R u101 Z1933 101),(R u57 Z2926 57),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2048,(R u121 Z3041 121)⟩,⟨(R u7 Z340 7),(R u121 Z1274 121),(R u101 Z2320 101),Z3446⟩,⟨Z635,Z1582,(R u57 Z2497 57),Z3919⟩,⟨(R u65 Z843 65),Z1813,(R Z2722 u181 181),Z4043⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R u22 Z1098 22) u150 150),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1390,Z2371,Z3644⟩,⟨(R u7 Z722 7),Z1604,(R (R Z2567 u58 58) u178 178),Z3944⟩,⟨Z894,Z1867,Z2796,Z4066⟩⟩,⟨⟨Z160,(R u71 Z1163 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3251⟩,⟨Z497,(R Z1469 u157 157),Z2409,Z3749⟩,⟨Z764,(R (R Z1658 u94 94) u128 128),Z2642,(R Z3966 u14 14)⟩,⟨Z943,(R u101 Z1901 101),(R u120 Z2892 120),Z4089⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1213,Z2264,Z3352⟩,⟨Z546,Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨Z799,Z1732,(R u120 Z2674 120),Z3987⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z1939 101),(R u121 Z2935 121),Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1049 u5 5),(R u120 Z2054 120),(R u57 Z3117 57)⟩,⟨(R u7 Z344 7),(R u121 Z1280 121),Z2340,Z3500⟩,⟨(R u74 Z685 74),Z1586,(R u121 Z2516 121),Z3924⟩,⟨(R u65 Z854 65),Z1822,(R u101 Z2742 101),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u22 Z1102 22) u150 150),Z2117,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u90 (R u74 Z472 74) 90),(R u90 Z1421 90),Z2375,Z3661⟩,⟨(R u71 Z733 71),Z1609,(R Z2591 u122 122),Z3950⟩,⟨Z906,(R u37 Z1875 37),Z2821,Z4071⟩⟩,⟨⟨Z164,(R u71 Z1171 71),Z2219,(R Z3260 u128 128)⟩,⟨Z509,(R Z1494 u94 94),Z2415,Z3756⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2646,(R Z3970 u14 14)⟩,⟨Z950,(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128),Z4094⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1226 120),(R Z2273 u124 124),Z3380⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1563,Z2468,Z3899⟩,⟨Z803,Z1753,Z2683,Z3991⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),(R Z4129 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4138 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1013,(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121)⟩,⟨(R u71 Z332 71),(R u57 Z1251 57),(R u37 Z2291 37),Z3388⟩,⟨Z597,Z1569,(R Z2484 u128 128),Z3908⟩,⟨Z811,Z1763,(R Z2697 u124 124),Z4034⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1073 u69 69) u86 86),Z2064,(R u121 Z3136 121)⟩,⟨(R u71 Z370 71),Z1358,Z2361,Z3602⟩,⟨(R Z702 u94 94),Z1592,Z2537,Z3930⟩,⟨Z868,(R (R Z1842 u44 44) u164 164),(R (R Z2774 u56 56) u62 62),Z4057⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1145 7),(R u74 Z2152 74),Z3226⟩,⟨(R u90 (R u74 Z483 74) 90),Z1428,Z2388,Z3689⟩,⟨(R u71 Z745 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2607,Z3955⟩,⟨Z921,(R u101 Z1890 101),(R u120 Z2834 120),Z4080⟩⟩,⟨⟨Z186,(R u22 Z1183 22),Z2251,Z3319⟩,⟨Z523,(R u22 Z1502 22),Z2432,Z3820⟩,⟨Z787,Z1712,(R u60 Z2655 60),(R Z3975 u14 14)⟩,⟨Z961,(R u37 Z1914 37),(R u57 Z2923 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,Z2026,(R u121 Z3038 121)⟩,⟨(R u7 Z336 7),(R u121 (R u90 Z1268 90) 121),(R u101 Z2311 101),Z3427⟩,⟨(R (R Z624 u5 5) u14 14),Z1579,Z2488,Z3914⟩,⟨(R u1 Z825 1),Z1788,(R u37 Z2712 37),Z4040⟩⟩,⟨⟨(R u65 Z64 65),(R u22 Z1089 22),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨(R (R Z410 u10 10) u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2368,Z3613⟩,⟨(R u7 Z714 7),Z1598,(R (R Z2563 u58 58) u178 178),(R Z3939 u14 14)⟩,⟨Z880,Z1864,(R u120 Z2790 120),(R Z4063 u62 62)⟩⟩,⟨⟨Z157,(R Z1151 u151 151),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z493,Z1437,Z2401,Z3742⟩,⟨(R u71 Z751 71),(R (R Z1655 u94 94) u128 128),(R (R Z2618 u59 59) u179 179),(R Z3963 u14 14)⟩,⟨Z932,(R u101 Z1896 101),Z2847,Z4086⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u22 Z1194 22),Z2258,Z3327⟩,⟨Z538,Z1555,Z2439,Z3825⟩,⟨Z794,Z1727,(R u60 Z2662 60),Z3984⟩,⟨Z970,(R u101 Z1934 101),(R u57 Z2927 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1025 22),(R u120 Z2049 120),(R Z3050 u124 124)⟩,⟨(R u7 Z341 7),(R u121 Z1276 121),Z2325,Z3449⟩,⟨(R Z647 u69 69),Z1583,(R u57 Z2499 57),Z3920⟩,⟨(R u65 Z847 65),Z1814,(R u101 Z2729 101),Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R (R u22 Z1099 22) u150 150),(R u121 Z2102 121),Z3155⟩,⟨(R u65 Z424 65),Z1391,Z2372,Z3645⟩,⟨(R u7 Z723 7),Z1605,Z2580,Z3945⟩,⟨(R u90 Z899 90),Z1868,(R Z2804 u86 86),Z4067⟩⟩,⟨⟨Z161,(R u71 Z1165 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨Z499,(R Z1470 u157 157),Z2411,Z3752⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),Z2643,(R Z3967 u14 14)⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u120 Z2895 120),Z4090⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1215 120),Z2267,Z3359⟩,⟨Z551,Z1559,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3896⟩,⟨Z800,Z1735,Z2676,Z3988⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2936 121),Z4121⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1060,Z2055,(R u57 Z3118 57)⟩,⟨(R u71 Z365 71),(R u90 (R u74 Z1328 74) 90),(R (R Z2353 u14 14) u62 62),Z3501⟩,⟨Z687,Z1588,(R u121 Z2519 121),Z3925⟩,⟨(R u65 Z856 65),Z1825,(R u101 Z2745 101),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u90 (R u74 Z476 74) 90),(R u90 Z1422 90),Z2377,Z3663⟩,⟨(R u71 Z736 71),Z1614,(R Z2592 u122 122),Z3951⟩,⟨(R u90 Z910 90),(R u37 Z1876 37),Z2824,Z4072⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2220,(R Z3261 u128 128)⟩,⟨Z512,(R Z1495 u94 94),Z2418,Z3757⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2647,(R Z3971 u14 14)⟩,⟨Z952,(R u37 Z1908 37),(R u120 Z2908 120),(R Z4099 u62 62)⟩⟩,⟨⟨(R u71 Z327 71),(R u120 Z1227 120),(R Z2275 u124 124),Z3382⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1564,Z2472,Z3900⟩,⟨Z804,Z1754,(R u120 Z2685 120),Z3992⟩,⟨Z997,(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4141,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,(R u101 (R u71 Z2000 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),(R u101 Z2304 101),Z3390⟩,⟨Z599,Z1571,(R Z2485 u128 128),Z3909⟩,⟨(R u1 Z814 1),Z1765,Z2700,Z4035⟩⟩,⟨⟨(R u1 Z42 1),(R u22 Z1077 22),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨Z386,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2362,Z3604⟩,⟨Z705,Z1594,Z2541,(R Z3935 u62 62)⟩,⟨(R u22 Z871 22),(R (R Z1843 u44 44) u164 164),(R u120 Z2780 120),Z4058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),(R Z2164 u122 122),Z3231⟩,⟨(R u90 (R u74 Z485 74) 90),(R u90 Z1431 90),Z2389,Z3690⟩,⟨(R u71 Z746 71),Z1637,Z2613,(R Z3958 u62 62)⟩,⟨Z922,(R u101 Z1891 101),(R u120 Z2837 120),Z4082⟩⟩,⟨⟨Z187,(R u22 Z1184 22),Z2253,Z3321⟩,⟨Z525,(R (R (R Z1523 u14 14) u26 26) u62 62),Z2434,Z3821⟩,⟨Z788,Z1723,(R u60 Z2656 60),(R (R Z3978 u14 14) u62 62)⟩,⟨Z964,(R u37 Z1915 37),(R u57 Z2924 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,Z2029,(R u121 Z3039 121)⟩,⟨(R u7 Z338 7),(R u121 (R u90 Z1270 90) 121),(R u101 Z2313 101),Z3443⟩,⟨Z628,Z1580,(R u57 Z2490 57),Z3916⟩,⟨(R Z833 u145 145),Z1791,(R u37 Z2714 37),Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R u22 Z1091 22),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1388,Z2369,Z3632⟩,⟨(R u7 Z716 7),Z1600,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨(R u22 Z883 22),Z1865,(R u120 Z2791 120),Z4064⟩⟩,⟨⟨Z158,(R u71 Z1158 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z494,(R Z1445 u124 124),Z2404,Z3743⟩,⟨Z754,(R (R Z1656 u94 94) u128 128),(R (R Z2619 u59 59) u179 179),(R Z3964 u14 14)⟩,⟨Z935,(R u101 Z1898 101),Z2858,Z4087⟩⟩,⟨⟨Z286,(R u22 Z1196 22),Z2260,Z3328⟩,⟨Z540,Z1556,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩,⟨Z797,Z1728,Z2663,Z3985⟩,⟨Z976,(R u101 Z1936 101),(R u57 Z2928 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1028 22),(R u120 Z2051 120),Z3105⟩,⟨(R u7 Z342 7),(R u121 Z1277 121),Z2329,Z3469⟩,⟨(R u74 Z679 74),Z1584,(R u57 Z2503 57),Z3922⟩,⟨(R u65 Z849 65),Z1817,(R u101 Z2732 101),(R Z4048 u62 62)⟩⟩,⟨⟨Z88,(R (R u22 Z1100 22) u150 150),(R u121 Z2106 121),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u65 Z431 65),Z1392,Z2373,Z3647⟩,⟨(R u7 Z725 7),Z1606,(R Z2588 u122 122),Z3947⟩,⟨(R u90 Z904 90),Z1869,Z2806,Z4069⟩⟩,⟨⟨Z162,(R u71 Z1167 71),Z2217,(R Z3258 u128 128)⟩,⟨Z500,(R Z1473 u157 157),Z2412,Z3753⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z2644,(R Z3968 u14 14)⟩,⟨Z947,Z1905,(R u120 Z2898 120),Z4091⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1217 120),(R Z2270 u124 124),Z3372⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1560,Z2463,(R Z3897 u14 14)⟩,⟨Z801,Z1749,(R u120 Z2679 120),Z3989⟩,⟨(R (R Z994 u28 28) u148 148),Z1958,(R u121 Z2937 121),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1064,(R u120 Z2056 120),(R u57 Z3123 57)⟩,⟨(R u71 Z366 71),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z2354 u14 14) u62 62),Z3505⟩,⟨(R u74 Z689 74),Z1589,(R u121 Z2523 121),Z3926⟩,⟨Z859,Z1831,Z2753,Z4053⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u90 (R u74 Z478 74) 90),(R u90 Z1423 90),Z2382,Z3665⟩,⟨(R u71 Z739 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3952⟩,⟨(R Z913 u86 86),(R u37 Z1885 37),(R Z2829 u56 56),Z4073⟩⟩,⟨⟨Z182,(R u71 Z1174 71),Z2221,(R Z3262 u128 128)⟩,⟨Z515,(R Z1496 u94 94),Z2420,Z3767⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),(R Z3972 u14 14)⟩,⟨Z954,(R u37 Z1909 37),(R (R u120 Z2909 120) u128 128),(R Z4100 u62 62)⟩⟩,⟨⟨(R u71 Z328 71),(R u120 Z1228 120),Z2276,Z3384⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1565,Z2474,Z3905⟩,⟨Z806,Z1755,(R u120 Z2686 120),Z3993⟩,⟨Z1000,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4145 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,Z2011,(R u121 Z3036 121)⟩,⟨Z334,(R u57 Z1254 57),(R u101 Z2307 101),Z3424⟩,⟨(R (R Z621 u5 5) u14 14),Z1572,(R Z2486 u128 128),Z3910⟩,⟨(R u1 Z821 1),Z1773,(R u37 Z2703 37),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u22 Z1078 22),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨(R u1 Z398 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2365,Z3608⟩,⟨(R u7 Z710 7),Z1595,Z2551,(R Z3936 u62 62)⟩,⟨(R u22 Z876 22),(R (R Z1844 u44 44) u164 164),(R u120 Z2781 120),Z4059⟩⟩,⟨⟨Z141,(R u7 Z1148 7),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u90 (R u74 Z486 74) 90),(R u90 Z1432 90),Z2392,Z3691⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨Z924,(R u101 Z1892 101),(R u120 Z2839 120),Z4083⟩⟩,⟨⟨Z188,Z1187,Z2254,Z3322⟩,⟨Z529,Z1553,Z2435,Z3823⟩,⟨Z790,Z1724,Z2657,(R Z3979 u14 14)⟩,⟨Z966,(R u101 Z1932 101),(R u57 Z2925 57),(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R Z2034 u56 56),(R u121 Z3040 121)⟩,⟨(R u7 Z339 7),(R u121 (R u90 Z1271 90) 121),(R u101 Z2317 101),Z3445⟩,⟨Z631,Z1581,(R u57 Z2493 57),Z3918⟩,⟨(R u65 Z840 65),Z1799,(R u37 Z2716 37),Z4042⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R (R u22 Z1097 22) u150 150),(R u121 Z2093 121),(R u121 Z3149 121)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1389,Z2370,Z3635⟩,⟨(R u7 Z720 7),Z1603,(R (R Z2566 u58 58) u178 178),Z3943⟩,⟨(R u90 Z892 90),Z1866,(R u120 Z2793 120),Z4065⟩⟩,⟨⟨Z159,(R u71 Z1161 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨Z496,Z1447,Z2408,Z3746⟩,⟨Z758,(R Z1657 u128 128),Z2641,(R Z3965 u14 14)⟩,⟨Z940,(R u101 Z1899 101),(R u120 Z2889 120),Z4088⟩⟩,⟨⟨Z288,Z1199,Z2262,Z3351⟩,⟨Z541,Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866⟩,⟨Z798,Z1729,(R u60 Z2667 60),Z3986⟩,⟨Z982,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4167 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1032 22),(R u120 Z2053 120),(R u57 Z3116 57)⟩,⟨(R u7 Z343 7),(R u121 Z1279 121),Z2330,Z3470⟩,⟨(R u74 Z683 74),Z1585,Z2511,Z3923⟩,⟨(R u65 Z853 65),Z1818,(R u101 Z2736 101),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u22 Z1101 22) u150 150),Z2112,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1393,Z2374,Z3651⟩,⟨(R Z728 u143 143),Z1608,(R Z2589 u122 122),Z3948⟩,⟨(R u90 Z905 90),Z1870,Z2817,Z4070⟩⟩,⟨⟨Z163,(R u71 Z1169 71),Z2218,(R Z3259 u128 128)⟩,⟨Z503,Z1488,Z2414,Z3754⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),Z2645,(R Z3969 u14 14)⟩,⟨Z948,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128),Z4092⟩⟩,⟨⟨(R u71 Z320 71),Z1225,(R Z2272 u124 124),Z3373⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1562,Z2465,(R Z3898 u14 14)⟩,⟨Z802,Z1750,(R u120 Z2680 120),Z3990⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121),(R Z4128 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1067,(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨(R u71 Z367 71),Z1341,Z2358,Z3519⟩,⟨(R u74 Z691 74),Z1590,(R u121 Z2525 121),Z3927⟩,⟨Z864,Z1837,(R u22 Z2760 22),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3211⟩,⟨(R u90 (R u74 Z480 74) 90),Z1425,Z2383,Z3666⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3953⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56),(R Z4077 u62 62)⟩⟩,⟨⟨Z184,(R u71 Z1175 71),Z2222,Z3263⟩,⟨Z519,(R Z1497 u94 94),Z2427,Z3811⟩,⟨(R Z779 u14 14),(R u101 (R u65 Z1703 65) 101),Z2650,(R Z3973 u14 14)⟩,⟨Z956,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128),Z4102⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R u37 Z2278 37),Z3385⟩,⟨(R u74 Z573 74),Z1566,(R Z2482 u128 128),Z3906⟩,⟨Z807,Z1758,Z2689,(R Z3997 u62 62)⟩,⟨Z1001,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
