import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044931) (lf 155653) (lf 155653)) (lf 62125695688745) (lf 1794139) (lf 17181958382)) (node (lf 2951695242168969035784) (lf 4362559541) (lf 9371950412022486253726) (lf 3244331)) (node (lf 121506572230797) (lf 468414498119122952) (lf 136904835899593) (lf 1105999)) (node (lf 1026915284316102818) (lf 132506252353737) (lf 1974385) (lf 139649252048936))) (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 68725718556749) (lf 141304224751841)) (node (lf 46730922074117) (lf 4362559535) (lf 8302034753247350751392) (lf 3342661)) (node (lf 14966579351) (lf 876623) (lf 1925291) (lf 17046757502)) (node (lf 22542605918217) (lf 50583239802948) (lf 9445818464107210014896) (lf 139649520484396))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 12148056213) (lf 139103053717709) (lf 3227907)) (node (lf 5838659603) (lf 17248559281) (lf 61029942616135) (lf 3195229)) (node (lf 106113677893777) (lf 14027432133) (lf 132507057823949) (lf 11275567144)) (node (lf 129204227498147) (lf 531472590289027094) (lf 1040503) (lf 105565599039546))) (node (node (node (lf 9961593105864873607174) (lf 139654083887216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105565197238424) (lf 69825498701855) (lf 3195157)) (node (lf 10268876937) (lf 125358554316997) (lf 66528037642313) (lf 3219847)) (node (lf 29139809902627) (lf 1695943) (lf 69826572574767) (lf 16912711804)) (node (lf 1062946280693907596) (lf 136903762043033) (lf 8255135803) (lf 12885549120)))) (node (node (node (node (lf 1335431) (lf 13893173320) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 4501428942933745877018) (lf 17114710238)) (node (lf 14026940553) (lf 8389091381) (lf 53332555735073) (lf 3309873)) (node (lf 720662262378037388) (lf 114912455598217) (lf 132506789159081) (lf 14362001415)) (node (lf 25841275035683) (lf 8855446076609906966672) (lf 62129722499121) (lf 11543273516))) (node (node (node (lf 1368199) (lf 17046683727) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 123709890978005) (lf 141304224555201)) (node (lf 10182981059645083369476) (lf 1040449) (lf 9445746396616225063072) (lf 3162443)) (node (lf 35736342700049) (lf 1695949) (lf 68726792478765) (lf 98966247473176)) (node (lf 468400752277372964) (lf 121510599237829) (lf 9445818463007429755056) (lf 109963242962996))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 319511) (lf 9298167940976811344076) (lf 3350935)) (node (lf 86871620378758) (lf 581699) (lf 531485236149411878) (lf 3211615)) (node (lf 123708011454609) (lf 14832738501) (lf 132507057627309) (lf 12886179904)) (node (lf 1053944579064422562) (lf 122060287959190) (lf 2039929) (lf 13893058618))) (node (node (lf 1433735) (lf 1116998272785121432) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 132506789404901) (lf 11275395112)) (node (lf 29139809902597) (lf 53331750395977) (lf 110621361578709332299202606) (lf 102265856147496)) (node (lf 3288719399) (lf 136903762026697) (lf 68727664902236) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 91882494649641645491191824) (lf 122060556427418) (lf 141304359002305)) (node (lf 5570207763) (lf 8389140525) (lf 53332488618016) (lf 3277117)) (node (lf 990879889489035404) (lf 8560226109437932765320) (lf 7449976939) (lf 1867783)) (node (lf 56628003282983) (lf 6107619411) (lf 508966138500743216) (lf 116559775957036))) (node (node (node (lf 40133852209157) (lf 15302557780) (lf 40133852209157) (lf 40133852209157)) (lf 483379) (lf 121510733455517) (lf 141303419248833)) (node (lf 117110136348821) (lf 8523309103) (lf 1925351) (lf 3293515)) (node (lf 10625756967207516225552) (lf 1925339) (lf 68726792233005) (lf 13892780056)) (node (lf 8560081976655523119240) (lf 118761551593620) (lf 679987) (lf 117659824472116))) (node (node (node (lf 112711552966797) (lf 16644866168) (lf 112711552966797) (lf 112711552966797)) (lf 16711688373) (lf 9298154428528259072156) (lf 3326217)) (node (lf 18143619768329) (lf 46734143692805) (lf 1071984270166769830) (lf 3342687)) (node (lf 2886000675) (lf 14832738445) (lf 139104127393965) (lf 1695900)) (node (lf 7315234853) (lf 119311441764553) (lf 140754200363224) (lf 15302344762))) (node (node (lf 2214731789) (lf 483355) (lf 140202833862871) (lf 3178785)) (node (lf 120409073885339) (lf 1035945575865442438) (lf 136905372803303) (lf 12080701492)) (node (lf 99517145063587) (lf 53331750363153) (lf 140203907735783) (lf 116559507521576)) (node (lf 7449468967) (lf 123709622395033) (lf 140754468831452) (lf 136352327729216)))) (node (node (node (node (lf 4630814725) (lf 14362992726) (lf 4630814725) (lf 4630814725)) (lf 132504104607919) (lf 68725718605909) (lf 141304358904033)) (node (lf 29138736029715) (lf 1423205656265441332) (lf 141302345474257) (lf 3277119)) (node (lf 253975) (lf 647245) (lf 16040960235) (lf 16107233392)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 141303419363505) (lf 126455380754476))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 3959840787) (lf 123709890928797) (lf 3162371)) (node (lf 17044108140563) (lf 11732696719620588290078) (lf 15906676933) (lf 3244369)) (node (lf 123708011454623) (lf 6241787981) (lf 139104127639781) (lf 126454038577176)) (node (lf 10994736881380318601250) (lf 47834326425623) (lf 8121147479) (lf 131953475846196))) (node (node (node (lf 647185) (lf 136354877866086) (lf 647185) (lf 647185)) (lf 12953395353) (lf 69825498701915) (lf 3244303)) (node (lf 17593863946248) (lf 125908377215173) (lf 62129454243881) (lf 3309935)) (node (lf 11476983971) (lf 647239) (lf 69826572574827) (lf 1867932)) (node (lf 95119232770189) (lf 136904298930391) (lf 8389615675) (lf 138550948364346))) (node (node (lf 5435957257) (lf 1532058) (lf 140202699579551) (lf 3178789)) (node (lf 88521223397517) (lf 44535120453641) (lf 128108608430249) (lf 12886007872)) (node (lf 99517413531813) (lf 123709085556937) (lf 140203773452463) (lf 126455112319016)) (node (lf 11745452199) (lf 9150593986187843240088) (lf 8523735135) (lf 14227767363))))) (node (node (node (node (node (lf 286727) (lf 16912449603) (lf 286727) (lf 286727)) (lf 35737416605737) (lf 6376104027) (lf 17181958366)) (node (lf 10805715085) (lf 4362559533) (lf 1843297) (lf 3178801)) (node (lf 121506840682645) (lf 468418346611163144) (lf 128108474212521) (lf 1695879)) (node (lf 1026919682362613922) (lf 132505178546321) (lf 62129856946257) (lf 98967589650476))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 132503030833297) (lf 12839366271999406669900) (lf 141304224751809)) (node (lf 46732801155093) (lf 4362559519) (lf 9445746397716005191840) (lf 3211591)) (node (lf 999887088878043286) (lf 876611) (lf 1941613) (lf 10470227992)) (node (lf 26940786663433) (lf 50583239802900) (lf 8892402629997261095088) (lf 102266661453876))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 12148048020) (lf 121510330736797) (lf 3252619)) (node (lf 5838725143) (lf 17248559265) (lf 57731273252903) (lf 3244381)) (node (lf 123705863938193) (lf 14832771277) (lf 132507057823917) (lf 11544002604)) (node (lf 129205167038635) (lf 531476438915268630) (lf 7986798679) (lf 12482797626))) (node (node (node (lf 1187975) (lf 138555109113976) (lf 1187975) (lf 1187975)) (lf 136352328220840) (lf 69825364451415) (lf 3227925)) (node (lf 14563877013) (lf 1630279) (lf 66528037642281) (lf 10201653272)) (node (lf 29140078338083) (lf 1827023) (lf 69826438324327) (lf 17046929534)) (node (lf 1062944631225090188) (lf 123709622493385) (lf 2072701) (lf 13893107776)))) (node (node (node (node (lf 1327238) (lf 116561655005256) (lf 1327238) (lf 1327238)) (lf 62126769446953) (lf 14967087323) (lf 141304359002361)) (node (lf 7674638256168252833928) (lf 8389091373) (lf 53332622934096) (lf 3178813)) (node (lf 990879889489084564) (lf 128107668971721) (lf 8855486620552901755048) (lf 14362402902)) (node (lf 2751782947) (lf 5839167571) (lf 508967238281003088) (lf 109962706092076))) (node (node (node (lf 1630343) (lf 17047347326) (lf 1630343) (lf 1630343)) (lf 8855234388183685070992) (lf 139103322218715) (lf 141303956250849)) (node (lf 99516339658901) (lf 483375) (lf 1892581) (lf 3195211)) (node (lf 53328528744465) (lf 1794253) (lf 68727060930637) (lf 102264782405656)) (node (lf 468396903785332744) (lf 120960776315076) (lf 974931) (lf 12080242740))) (node (node (node (lf 1155085) (lf 139653010145376) (lf 1155085) (lf 1155085)) (lf 64874541793302) (lf 8265136760400524181660) (lf 3178761)) (node (lf 1253401) (lf 680003) (lf 531481937547149350) (lf 3244383)) (node (lf 8265006124671624773776) (lf 15906480325) (lf 139104127590605) (lf 1278019)) (node (lf 1417261) (lf 118761685827734) (lf 17249018089) (lf 116560715481146))) (node (node (lf 927837191354318982) (lf 1531963) (lf 105785658223678075989245982) (lf 3326231)) (node (lf 50031738707987) (lf 98531217821735768159698950) (lf 136904835916005) (lf 11543085063)) (node (lf 10773096719422698307588) (lf 62128917192781) (lf 110621361574202983892762670) (lf 105564391079976)) (node (lf 401455) (lf 119311307448473) (lf 140754468831452) (lf 15302393920)))) (node (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 1810525) (lf 141304358969585)) (node (lf 5570224147) (lf 8389042221) (lf 141302345490653) (lf 3326269)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 8255299691) (lf 1867911)) (node (lf 6912548903) (lf 5839151123) (lf 132507192107241) (lf 117659287601196))) (node (node (node (lf 40134925950981) (lf 126458065109076) (lf 40134925950981) (lf 40134925950981)) (lf 417827) (lf 139103053766813) (lf 9482770506747171700960)) (node (lf 116558702772373) (lf 8523309087) (lf 1892515) (lf 3342667)) (node (lf 88521357631641) (lf 128657491869900) (lf 13429734148749316948012) (lf 116558433779736)) (node (lf 1400875) (lf 120960574849172) (lf 67078128812082) (lf 123157382692916))) (node (node (node (lf 112161729937549) (lf 16913301628) (lf 112161729937549) (lf 112161729937549)) (lf 12148088985) (lf 9298167940976408625308) (lf 3178765)) (node (lf 18143619751945) (lf 11953832472922519257092) (lf 1908841) (lf 3309933)) (node (lf 225203073663139875) (lf 15906480269) (lf 8855504637150434525356) (lf 14228357204)) (node (lf 59926403915789) (lf 136903762043093) (lf 8523849851) (lf 126456320278586))) (node (node (lf 5435957261) (lf 1007675) (lf 123710025162911) (lf 3211553)) (node (lf 119857371906203) (lf 1646665) (lf 132506789404873) (lf 12482723847)) (node (lf 99517413499043) (lf 62128917192721) (lf 132507192058031) (lf 117659019165736)) (node (lf 909359) (lf 136904298930329) (lf 16980476124) (lf 138551351017536)))) (node (node (node (node (lf 1105927) (lf 15033172047) (lf 1105927) (lf 1105927)) (lf 106114751766697) (lf 53332555767885) (lf 141304358904001)) (node (lf 46730922074131) (lf 1423205655862738988) (lf 123709622460577) (lf 3350935)) (node (lf 778271) (lf 630851) (lf 1941739) (lf 16644104312)) (node (lf 783718705347707014) (lf 51132995624981) (lf 141303419347177) (lf 131952938975276))) (node (node (node (lf 40134926082057) (lf 139652204838996) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 139103322218701) (lf 3187075)) (node (lf 1677910035) (lf 1581121) (lf 130307497435301) (lf 3342673)) (node (lf 88521223381137) (lf 6241755205) (lf 130307900350637) (lf 131951596797976)) (node (lf 102816082665643) (lf 52232641372183) (lf 991351) (lf 136351522422836))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 16711688361) (lf 53332690034719) (lf 3260687)) (node (lf 17593863929864) (lf 125908377247941) (lf 66527500755017) (lf 3342703)) (node (lf 1400995) (lf 778319) (lf 62129856929839) (lf 15436316774)) (node (lf 130303739076749) (lf 123709622509721) (lf 8523833451) (lf 139650460008506))) (node (node (lf 3288604689) (lf 12550750362) (lf 8265145767599913156766) (lf 3309861)) (node (lf 121506840682651) (lf 44535120437257) (lf 136905372803301) (lf 1105987)) (node (lf 125905692598437) (lf 132505178579145) (lf 8855513644349823500462) (lf 131952670539816)) (node (lf 16040452267) (lf 9150562459341049888920) (lf 572024230805094494) (lf 14362001475))))) (node (node (node (node (node (lf 286739) (lf 17046683715) (lf 286739) (lf 286739)) (lf 26941055115281) (lf 6241869907) (lf 140754603065566)) (node (lf 14026940557) (lf 8389140539) (lf 53332690051153) (lf 3211569)) (node (lf 121506840682637) (lf 468418346611146760) (lf 136905372803273) (lf 14227767303)) (node (lf 1026919682631049378) (lf 8265082710607389065360) (lf 62129856946225) (lf 102266124582956))) (node (node (node (lf 1122439) (lf 16107823216) (lf 1122439) (lf 1122439)) (lf 106114751733905) (lf 12839492374438441861196) (lf 141304224686305)) (node (lf 46732801122309) (lf 532527) (lf 9445746397716005126304) (lf 3227975)) (node (lf 1318945) (lf 876635) (lf 68727060930667) (lf 92369177608216)) (node (lf 26940786647049) (lf 46734747664404) (lf 9445818464107209818288) (lf 105565196386356))) (node (node (node (lf 110512261243017) (lf 15302656096) (lf 110512261243017) (lf 110512261243017)) (lf 417831) (lf 139103053717661) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 140750441808032) (lf 61029808136231) (lf 3277149)) (node (lf 123708011454621) (lf 15906513101) (lf 139104396091597) (lf 12080873524)) (node (lf 102816082649251) (lf 122060287959238) (lf 974951) (lf 109963645616186))) (node (node (node (lf 1433745) (lf 139654620758136) (lf 1433745) (lf 1433745)) (lf 136351522816152) (lf 69825364418591) (lf 3211543)) (node (lf 14563942553) (lf 56630687899719) (lf 62129453998121) (lf 1277959)) (node (lf 29140078370853) (lf 1958095) (lf 110620845065368920025317422) (lf 94569274638376)) (node (lf 1062946280693858444) (lf 136904298930389) (lf 8389615725) (lf 116561118134336)))) (node (node (node (node (lf 872488965) (lf 117661166649416) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 14832853147) (lf 141304359002353)) (node (lf 1812111379) (lf 4362510381) (lf 53332622934048) (lf 3195197)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 15033171975)) (node (lf 56627600613411) (lf 6107603027) (lf 508967238281003056) (lf 11543371820))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 8855301943827497287824) (lf 123709890977949) (lf 141303956250817)) (node (lf 117108525703317) (lf 483359) (lf 1925349) (lf 3244363)) (node (lf 53330676293657) (lf 1925325) (lf 68727060930605) (lf 105563317338136)) (node (lf 468400752277372936) (lf 990910679573102740) (lf 1007699) (lf 13893009460))) (node (node (node (lf 1207006482650996740) (lf 15436906598) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12953493673) (lf 9298167940976811344028) (lf 3211529)) (node (lf 18143619768341) (lf 1613893) (lf 4353927054535982366758) (lf 3277151)) (node (lf 1335331) (lf 13758931085) (lf 139104127590573) (lf 13423050824)) (node (lf 3288703013) (lf 122060220711062) (lf 17249018073) (lf 117660227125306))) (node (node (lf 1187857) (lf 483379) (lf 123710025195735) (lf 3195163)) (node (lf 1270046982769172498) (lf 127008023060679) (lf 128108608659657) (lf 11543830572)) (node (lf 10773132750418740527108) (lf 53331750395921) (lf 132507192090855) (lf 109962437656616)) (node (lf 7449485359) (lf 136903762026649) (lf 17181941996) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 14227767375) (lf 2483200005) (lf 2483200005)) (lf 132503030849709) (lf 53332555817045) (lf 141304358969569)) (node (lf 3025491222364862709779) (lf 1423172670513905708) (lf 123709890961617) (lf 3211583)) (node (lf 270367) (lf 8560262142083443769480) (lf 7449960491) (lf 15436144742)) (node (lf 6912532515) (lf 6107586579) (lf 141303419363565) (lf 123156845821996))) (node (node (node (lf 22541666230281) (lf 131955623329876) (lf 22541666230281) (lf 22541666230281)) (lf 417811) (lf 123709890928845) (lf 9482770504547611443392)) (node (lf 116560313385109) (lf 1040431) (lf 1925283) (lf 3178833)) (node (lf 106113677910173) (lf 1679437) (lf 139104396091627) (lf 117657945423896)) (node (lf 32438613270563) (lf 990910679573102740) (lf 8523817079) (lf 15302295604))) (node (node (node (lf 139271) (lf 17047519358) (lf 139271) (lf 139271)) (lf 16711590057) (lf 1826911) (lf 3162383)) (node (lf 17593863946260) (lf 117111747322053) (lf 66528037642343) (lf 3211631)) (node (lf 11476967587) (lf 1695823) (lf 1957999) (lf 14362574934)) (node (lf 3984712917445207425036) (lf 119311441764505) (lf 8389615723) (lf 131953878499386))) (node (node (lf 2214731785) (lf 12550750362) (lf 140202833862815) (lf 3277089)) (node (lf 119859250970779) (lf 44535120453701) (lf 132506789404841) (lf 12483354682)) (node (lf 125905692565667) (lf 101553310987325458780586000) (lf 140203907735727) (lf 123156577386536)) (node (lf 11879702699) (lf 136903761928345) (lf 2089087) (lf 139650862661696)))) (node (node (node (node (lf 73735) (lf 1867855) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 68725987057749) (lf 141304358772929)) (node (lf 46732801122323) (lf 1423205656265392172) (lf 141302345441441) (lf 3178821)) (node (lf 10671579287) (lf 876621) (lf 15906726059) (lf 16912539772)) (node (lf 1035923583015338118) (lf 46734814781461) (lf 132506789224625) (lf 136350985551916))) (node (node (node (lf 79791760533807327459983364) (lf 15302574166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557072917) (lf 123709890863261) (lf 3195139)) (node (lf 2080579607) (lf 532529) (lf 1062977070777794724) (lf 3227987)) (node (lf 106113677893785) (lf 7315497029) (lf 139104127639725) (lf 138548666662936)) (node (lf 129204361732267) (lf 531476438915366982) (lf 8523800679) (lf 138550545711156))) (node (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 16711688345) (lf 69825498701911) (lf 3293455)) (node (lf 10268893333) (lf 116561924391109) (lf 66527500754985) (lf 3252619)) (node (lf 1351717) (lf 909391) (lf 69826572574823) (lf 16107405424)) (node (lf 792728653582860428) (lf 136903762043081) (lf 8523833435) (lf 12885450816))) (node (node (lf 5436088337) (lf 12550750362) (lf 9371954918371161129118) (lf 3309863)) (node (lf 86322065875085) (lf 468418346611163204) (lf 132506789388489) (lf 13422362631)) (node (lf 125906229469349) (lf 132506252353741) (lf 9372026984762365821102) (lf 136350717116456)) (node (lf 1450033) (lf 9150593986187843141784) (lf 141304358887647) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422420040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672361) (lf 6376087635) (lf 140754603065566)) (node (lf 11879456905) (lf 3959857197) (lf 53332690051105) (lf 3260721)) (node (lf 121506572181645) (lf 119311039013061) (lf 136905372803241) (lf 14228185172)) (node (lf 1368103) (lf 8855378520966094717072) (lf 62129856716849) (lf 105564659515436))) (node (node (node (lf 1237127) (lf 16913129596) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 12839492372788973043788) (lf 141304224686273)) (node (lf 10182981044251920580612) (lf 532511) (lf 9445746397715736690848) (lf 3342663)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 62129722712109) (lf 94568200896536)) (node (lf 216195324652584968) (lf 50583239688212) (lf 9445818464106941382832) (lf 12080144436))) (node (node (node (lf 756688309946753158) (lf 131956428636256) (lf 756688309946753158) (lf 756688309946753158)) (lf 417815) (lf 139103053652125) (lf 3326211)) (node (lf 118208171548823) (lf 565315) (lf 531485236149411910) (lf 3342685)) (node (lf 123708011454617) (lf 14027432077) (lf 139104396091565) (lf 12483526714)) (node (lf 1053937981860438178) (lf 999917878962077846) (lf 974935) (lf 12482895930))) (node (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 136352328122520) (lf 105784551419033653416149022) (lf 3227927)) (node (lf 7969714099905612644488) (lf 98530627489893313900199942) (lf 66527500509225) (lf 1278087)) (node (lf 24741763391493) (lf 1712209) (lf 110621361578709332567638062) (lf 98967321215016)) (node (lf 1433647) (lf 123709622493337) (lf 8389501021) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 15302459464) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 14967070875) (lf 141304359002337)) (node (lf 3422724115) (lf 8389140533) (lf 53332622835744) (lf 3244349)) (node (lf 990878240020267148) (lf 7969930299079227113608) (lf 1925227) (lf 15033491552)) (node (lf 3154452519) (lf 5704933395) (lf 508967238012370992) (lf 13892943916))) (node (node (node (lf 22541666164741) (lf 123159530176596) (lf 22541666164741) (lf 22541666164741)) (lf 434227) (lf 139103053766869) (lf 141303956119745)) (node (lf 117110136316053) (lf 1040443) (lf 1876131) (lf 3260747)) (node (lf 10625612834976808763408) (lf 1794255) (lf 62129722466349) (lf 109961363914776)) (node (lf 468400752277356552) (lf 120960776315028) (lf 1007667) (lf 116560312827956))) (node (node (node (lf 95118293082253) (lf 16107995248) (lf 95118293082253) (lf 95118293082253)) (lf 12953493657) (lf 9298167940976811278492) (lf 3227913)) (node (lf 13745439023113) (lf 46734412161093) (lf 16040911047) (lf 3318163)) (node (lf 2617548835) (lf 15906611405) (lf 130307497500845) (lf 1278031)) (node (lf 7315267629) (lf 123709622509781) (lf 16712016089) (lf 123157785346106))) (node (node (lf 1140957193) (lf 483371) (lf 140202833862875) (lf 3277083)) (node (lf 102815008792731) (lf 1035941177416278150) (lf 128108608659625) (lf 12080021511)) (node (lf 95119098552483) (lf 62128917192777) (lf 140203907735787) (lf 13892911144)) (node (lf 385063) (lf 136904298930377) (lf 17181941980) (lf 131954281152576)))) (node (node (node (node (lf 4630683653) (lf 14228774996) (lf 4630683653) (lf 4630683653)) (lf 106114751783081) (lf 68725987057755) (lf 141304358969537)) (node (lf 1220629) (lf 11658900736126495391788) (lf 123709890961569) (lf 3244351)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 549499634927362090) (lf 16107044871)) (node (lf 6912598055) (lf 102157552558725185994768402) (lf 132507192107185) (lf 15302230060))) (node (node (node (lf 40133852274697) (lf 136353669906516) (lf 40133852274697) (lf 40133852274697)) (lf 3959840803) (lf 139103322218709) (lf 9482761497348356702400)) (node (lf 1237015) (lf 1040415) (lf 128658297356450) (lf 3211601)) (node (lf 123705863954589) (lf 5436448837) (lf 132507057873069) (lf 15302066200)) (node (lf 58827831861283) (lf 1761367) (lf 8121147495) (lf 126455917625396))) (node (node (node (lf 385041) (lf 131956831289446) (lf 385041) (lf 385041)) (lf 16711590041) (lf 53332690034775) (lf 3211535)) (node (lf 13745371906056) (lf 125907840344261) (lf 62129454243913) (lf 3285391)) (node (lf 1351843) (lf 663631) (lf 62129856929895) (lf 15033663584)) (node (lf 97318390292621) (lf 123709622509769) (lf 8389615707) (lf 136351925076026))) (node (node (lf 3288473609) (lf 1532074) (lf 140202699612375) (lf 3326241)) (node (lf 88521223397525) (lf 40136939708425) (lf 136904835915977) (lf 12885426183)) (node (lf 125906229436579) (lf 101553901283135817486237712) (lf 140203773485287) (lf 15302197288)) (node (lf 16040468655) (lf 9150593986187843240136) (lf 8523833455) (lf 1695811)))) (node (node (node (node (lf 188423) (lf 1867983) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 68725987057741) (lf 141304224751857)) (node (lf 29138736029701) (lf 532539) (lf 9445746397716005191888) (lf 3195205)) (node (lf 14966579355) (lf 745551) (lf 16040943787) (lf 17046683655)) (node (lf 1384489) (lf 51132995510293) (lf 9445818464107210014928) (lf 138550008840236))) (node (node (node (lf 79791760605864921497911300) (lf 126458199326806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140413874196) (lf 139103322218653) (lf 3219847)) (node (lf 5838675991) (lf 532513) (lf 1892455) (lf 3342675)) (node (lf 123705863938201) (lf 7315628109) (lf 139104396091621) (lf 139648178307096)) (node (lf 102815948431523) (lf 531476438915366934) (lf 8523800663) (lf 139650057355316))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 16711491737) (lf 53332690001951) (lf 3326223)) (node (lf 10268893321) (lf 125358017413317) (lf 57731273269289) (lf 3187075)) (node (lf 24741763391523) (lf 1712335) (lf 62129856897071) (lf 16644276344)) (node (lf 1062946280693907620) (lf 119311441666201) (lf 8255266875) (lf 109964048269376))) (node (node (lf 5436219409) (lf 12550750362) (lf 9371954918370892693662) (lf 3326247)) (node (lf 121506572230805) (lf 360328107062231048) (lf 132506789388457) (lf 13422878792)) (node (lf 125906229502117) (lf 123709085556881) (lf 9372022478413690945710) (lf 138549740404776)) (node (lf 26941189365801) (lf 9150593986187708924056) (lf 140754603065566) (lf 1867843))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f20acc15905121f041498787141e1d2421e8a12942b040413e4a138fc61d2421683331423070c13b4a0f85121f0450782930f0e178c3f5839902f612f41a48449081a1be44964a0f85261e1c3f187e10fba0bcc20985c90bc6148c1a787eb0a8614ec3f78333081617a42d685d30e921fd4216863712de0e8419b8a0d8b161554303415989a6104c0ac872d014623e41d183a702ba16b416687eb0bd2148c25e415985121f041498787008a28043f684d50fde1fac2a1815891a322343f341598f0e1be43f684d5043a1fac0bd88d103be06ec0ac4a0b89561dda4d0c715001511b62da85b9134220ac39f884309e611b44ff4a098b4e16a41a785190665281e09e81470899281642b84ab109d27fe1ef82ed13fe112420583c4940712ac39b49a18b6a2682500c4ab0fd511b61f882ed08da27fe1a48343061927f625e883c93f705943bb49f9805200ac26849f784f20b14077897293eb11c41e249f3913a1d024f8c6e909ce1bfa4f7c9e30fd521f6196887c93db0d941af85a6873b0e742d949eb87160f024f4c52d109d279e1b7859088a701ac2ba85a10b4a13f41a18384889b114c195844c93cb1bd403549e389561fb24f0c4ab095a15fa4efc51f038d05be005816f037e07724eec39108ae0ef24edc5d70baa0c9a31cc6df0c72001a4ecc0a3025d1a7e4b1848b091a044c1b7837305a604bc34f86e10ce5275e20e859106de0cdc4b7464f8dba193a4eac0bf077d274e1a88448916322c403049d1888a0eca4e7c28f0fe927363598326939708bc12549c990aa12ac42e49c787a20eba4e2c0a301b5270e26b82d10996131c0ca855710fd25ee20e83a288db0bb4236897a938316b41d149bf817a02ec44249bd847e16c41d149bb88aa0f324dcc21f042601aa4dbc0bf01a9195e32b806081eb047c07a49b580a2078a4d9c0610d6a1b7c32a49b187160e8a4d7c17f048526b61b7849093571ab419349a9890e03524d3c2cd074d269628085d0934700ec06d49a18b6e21724cfc0970221267602881109337028c1d2499986a604424cbc167035d1abe3628645864e1914357499580a2079231fc0bb017a001c31e863f0cae0aac03049938326132a4c8c03b01ad263e1f088b8931b070c0f1498b89ca0dbc1814989803e008412549878326137c0d54985885e0eca4c1c40d01e5260632d86d70d3125fe0ba800a92fb25cc23a860692f712c4199446d88da0f124bac6e712e925e6259800a92ef1d64255875a92eb221c3ac49738452086403549718a8a0cca4b7c5e90b5a175c2ea83a307420c9c05286a985a61aa436f869c8c7718ec3548326841f083c1b9859092db09e4207860892d714642be81fb04ed25a62e089678aba13644394965823e103c23e496387160efa4b0c3f11269257e0bf877692bb06fc13b495b8b92098a481c1bb127123b648188ec92b3104c1d949578ae2186c30049558aba162a4a9c5230be5254630885ec929f0bb41e6427584ea04d44a6c1bb00d5252e0bc80b3048525263558326928f11d430149458c1617ba4a1c84905221e524a0c7eb0a7e1fba49fc60f127b11c4301493b855e1fd249cc0ef00d524de21f860f0bdd245e0568916926b04fc073493387961c2a324c3270c921aca498c8d10e2524be4498276925b224c13e492b8016071413b4929913201aa493c3eb124b02b407349238a0a17421dac2d90769248621f85ee923f0a341408784923b1074248491b8c16174248cc28d051e1e7a48bc445075d245625a833292271ddc2558778922305cc121490f8c261742470c8e10e6d24362f9854d0e6d242e12a8728921314fc2f549078ae21802482c5470bd5240e47a8313062a0b5c1c4490185c20c3a13fc1bf04fd23ee17683ca91db23ec47648ff8a061faa47ec6f9110e1faa47dc31506260b541c448f9845e08fa47bc6f9110d23d61af8361062923ce37688870f2d23be47787b491e314fc31385ec91df1bc444348ed862a0c4c1a082e091d7189c47148e9828e039a473c38b074923962a18221070218c42d448e38a8e17b2470c4ab0e71237e25587b68cdb1b8433648dd8e32002a46dc71b0015236620983ae843b236410d821d0fdd23663c382270f35235e378800a91ab15342f648d3843623460bd85030361233e376800a919b1cdc3718886919715342f948c984a6231e12c87a4918b1c1c40b806a91871be400548c18dea002a45fc60f0fd122f625582f0917718a42f748b989d6174245bc11f01e522d61a482de8abf157c2ab88b380c20c9c458c6570dc21aaa457c439075d22b627d85d0915711142f748a988aa180a453c27702b6002a08ec11d0191229607884109147117424648a18a9a227e22285f2913b10f421683329137018401f86550dbe192a44cc0ef04f1225e0588242912b17142644893837e002a448c6a70cbf0184324865e833b013c045415982b20672447c221058904e609c814900d522361c585b2911707940f081550391222640786ff110f12bc0054885800e018431e86e10cad190e00386430c81220e29f85ec9103025c121487f800e0c9c32086dd0d5921f6198845090f7001c3248646826f050c09b806a90f3051416248778aea180243ac6570c7e18f40c5800690e7064c26448718b8e02fc1e0486f8866111c199486d832e157c264486b85b20eaa434c4d5109d) (ReplayFast.packedGroup 6 0x172411d846d04ca022c44684970a061f42045c025005224c2021c5e3073211342e4823b0282087c0278043011501062f1839908a61134149815901c2104c50381390f121e3437687950f3616ec11782890f0a22f40fe8041134e1d9411584e313fe07d43c9827b0f2e0f7c4f680ff049606b405b89fd805a039a4d3c217125101060fe84130f2a16ec11782890f0a178c1cc844d0f1a1e245038041044a1d944ff87930f2e0f7c4f6824b016e269c07348bd85261e6c2dd822f05121e142f18399089a1e343758a0701961724162863304b217d43b284e30f2e269c45e83df13da092c05b811901ce00b44fe81ac917b0a4c209879509c61e5c2fa85bb051208bc3c687890dd60bcc3c989b113fe029411e8201041a22f24f6c19312f9269e07f8278917b22f44bec4ab0f3122f60c9824b0356030c4f6469f8f3212ac3cb41398bc60e640ac8a070526038409c869f0436084c2dd88bc925b24b403548bd83fa178c1cc8453089a25f4016802500d624b414487d50ed2138c0d688bd0fa125f60fe85e30732114c4be84131412009c38086fb00561c3c38c86e913fe1c2c1ef80e7061e025c4d34a0988260a240fe85e30732114c226806b125a1f543b487cf0f861f1c27189ff0f9a0f7c06380e7012e03fc1d183a7024616b44eb845508f2122c3ed85830bf527fe271822f12b626c44eb85e5073924b6077892c8d3f0a4c0ac80e10bc60e64229813912fa113450380cb05e6104c2e482c50c6609642fa869f004e006c012802b0e321ba42dd822f09c611b4073871307be1c2c144895b13620b34052823d062213b438a8193049606ac0d480c300ee08044f6c2b9007a193c34b469f82b2178c1cc8a070526038412c85c9058a18cc09c859b0b761a7c01684130526056407085bb0bea0e642f182890faa1da427187d113da1f3450484ed13fd282614487c70ed208bc4c487d30326092c0d6811913fb0804106898185722604030465b8dae196a4f6c2890ed2138c3e889b1047a22f40d5469f8bc60e640ac829301c204e42268a070b360964229897d08da0a243ea8769045e1f4434f83df01ce02dc12588bd832612ac3e9469f8bc60e642cd841305121f3c27187d1045e1f0c06587cd12b626c416680a5117a13b43e9819304961a7c19b89ed09151a7e34f89ed8776132a45ec453117a0c424bec3430711067625587d08273178c1cc844d140e087c020804f0117022c1a18449081a04242f1839908da1132070c4130b9208ec09c80e112fa067401280430442172411d888d0a120992021c04304c925f639380a311f205741d183a70b5a0b342f485230f2e13f425e419d827203842e4823b033a0992495c52303c906762f18399089a067411084130a12223401486e30362028c44cc15d137922362f18399089a104c144846d04ea1cac05188f907460e9c0ae85ad059a17a429184bd0fa109d62268453092e03ec13a446d8826025c08389bd074605742d681e50693148c2f4419d844205040ce40e182720d2423680e089e722644b940e18bc60e6422682890f0a0094267844906a20104503845301c20424077892b00d511b609c8349004a0104022802d0bc60e6450380cb08260884162859b0c3611b444684f305121da43ed87d30ba613740c985e90356148c3e8815d047a13f450783a6911b0a243ed888d0f990d261a488f2927304241a8805286930e6409c82590bc6281c226822112720d2401380e7012e041c47c815d03ca150c38943498bc60e645038221058a186c1a484f30bc60e645038221089a06742cd80cb058a186c23685e30732113420982890ed21f6c3e9822f0ba6064c2f4824b0a461f4405b80e7020e240e4bf81e48b37113424b80ff1259125e2678903069e11221a4c5e3073211342098349092e025c083859b137a05740f2449788260d2404b849689e713cc4ff49398bc60e6409c8a0704420f7c2dd82c50c36038c1a487210e1622362e9822f11190d262dd82890bc60e64226819d069213f42cd87d11207114c22684cf08920d44084890303c10d26209839906921f3c3e683170716256c24583bd059a0d9c17183108693114c22684cf08920d0c1a4819d12720bc418849398a920d442d181090ae624e2267c40d04f1125e4de83a3074e05742d6838b059a17a429189fc88a70ca41978448862f1f3c3ed845d0f9906761c1819c82730e642298139062e172411d8264862f088431885e3140e0b12170c08b06a2013c22841398476172431889ed04420e0428485a90a6e0b8401283810c62169c18b8a09081a102c253813903f60a2413d8a1e862f125c16242e18c62088411d85c913da142447283810a1216a41a78399062e0f5c17083110b4e00ac26782f0862f0b8418b445388a61e8411785b50ba61e3c37683810c621d0c0a2888d0f260f5c253847312e60b12229c63108a625f43a144538c6208842f18399090617d422988790eb1287e44e8746943b009c01286e712c21b8a4bec3810f1e1bb4216889d0ade25f43c78a0909fa1e5a50dc125058927b61c0822106c627b43a88509028a129c1f882649433070c43c8a1784f6084c10f8938942701ac10982c488a708842a184fd0b5227b44728383089a1c3c4258453026a0b124adc38b074105660ac823b12b523fe003833d0c8e0b4c34d86a082b323fc0ac4a0f859a)) (q (ReplayFast.packedGroup 6 0x15542c5416f814a104c14487c70de61f0c37a85e3073211342f485230a5605bc200844912fe265209dc13b00c109d64de83a302d205841c7838d000e11ac323869b0da1088e20980410116013c14487c50fa209643b485e30732281c06582c502660edc27382930b02186c2a187db0446027411e84ab05121da411787d302b30adc15a815884470a243b4822f0de61f0c4de83a3074e05740b48161071e0b3425e800709d218f43e986e103260adc33280c5049504ce27382890f8e1bcc3e187cf0f9a0e2c4ad89b1059e0b4404e80ff062e115c22f861b0faa26b40b789db0d5a1aac36e86e10c8219cc00389d902c204ca0b7c09d0bd2149411e83270d5a1aac36e86e10c8219cc00389d90267062c01c81aa81ff122c17a83bc809f0104045804f043608840fe841301fe1c3c37f871913e20dbc389848b0b1e11542aa84ab0e2a1574304872081ff178c1cc821f04261134229892c809f010404583990b9203fc1ff804f004e00ac38786e3014625ec1c58932809f178c1cc844d08da172411d8275009e05bc13240ff8116010411785e307321134209898904b203fc38086fb0e1e1bfc37481330b5a25ec1d080a5013a0b3c4ed84cf0d5a112436e834f06a2265432081e102ba001c0d9821d8316054a099c0ff082609643878713073217242f18a07089a11b4013802501ce0fdc37489f10dfe1c041178989052617a429181330e320dbc4d6848b022e115416284cf0c6611244ca860902ba15544de858f04020834030813b13b104ce1db86ff045e178c1cc8a07019611342098581058a186c390813309d21c5415b82b5099e11244ca815d137a02740ac4133876e1bfc1178399056e0ad4099815d137a027408281599312064c1258987035200e406282110cd21b5c3434133932a0b7425e410589561c5207fc5e307321134503859b099e013c224834f001606fc0f0408b80820a4c20986f70fba1f8437c87df0fd20a243e0808b0e5a028c47c897b074e1fac0ae85ad071a0b3416782d10bd2148c25e84d301fe07f4082876b007626440b089c5035a04ac0c789be820b134c2dd87e10fba1bdc10e84ef135a14943f6812702560c9c43688b081171fa420985e30b92022c3f7863709c20dbc24587eb08aa04140fe858f0aaa181c099412f80c204bc09dc6550dbe19c2099c7f50aba278a082c39905121f0437c810512fe03fa082c5e3069e133c22440ff9126077a045c5e30732113414487c10df2114c0458223042a24b2045c5e30732113414487c10df2114c23687eb0a86022c2a1844d0df2125c027890281c3150c0bd84bc8117041409d8133129a0782020c29308260bcc0ac80e1008203fc19487890f1a1e3c3cd872701460fc444e850f137a0e8c1d385ad071a006404585e88653104c19483f187e21c8c3ae86e50e961d3c3a080a3137a0e8c0b481610b5a0e3c1c680070bd2191c292852b0c91223630e893c87e31c8c05189bd07460e9c0ae85ad059a17a429183f10eb10ca62e4823b0652181610d8264899b12b438944a7843e084c03580ef04f6070c44e4349937a070c1d1815d03be16b41a443298b9208ec13284130652067443c861d05121cac3ed80a30ba626f41d385e902ba0b3429187d107e3140c25e432986be0d8439880a307460e9c1c582cd10320f5c40f8503061903fe07f83290e850cbe30e82c486531e5c3c784ad113903fe2dd80ff082603842f18399140e0fc4197821b117a087c109875d0dce1d0403584e312561d8c2e983290eaa031c239888d078d03fe20980e10bc60e6450383f1065e086c45e821f042607f407f83f10bc60e64503841305121f543b486f509c601ac26687db0c3a11d4253860506ce15542c744cd89c60a241f885d306521f340638473078e0b8c17684cd0fa522f63b788bd045e187441585d3103e251c1948818928f0d841b18931878e02dc12581930956208a07fc32f0426087c06580ff125924ae30e8946917b0d8c1af84a6865f0cbc45e48ff85121d1a45ec5e30732281c07082c504b2187424c84930bc60e64081887d07e2104c3ae89f30ec608bc27185d30eb20ca43aa888d078e02dc06f824b062a064c276875a911b0b8c176875b099b064c2ae84cc865f0cbc09c40ff943a227407f839d838609ea09cc13905121f2209cc289027212b43e84329845e0ca2197c87909320964249861d01c211b41f88413045e06741b088250ede20ac271881f065e037c1ce82cd061a13b441181930d531574264439d86c2256c1e38818865f0fc44b088f5016e13b4125819310450ca64ad839d13610676508889c82730a2450f410386520cbc2284043833a1f4a020c29302b2038417984130082010c3c4878d0f361c9c05188f907460e9c2d6838d003217a4292808b8a561aa419340438b76178c1cc8453089a0bcc2098043027204d404581fd0436084c45e806a8117178c1cc844d0272040c082812500860bcc209888d0dc6022c37480a3138a22f40d289bc911b104c14485e3073209d439587d50f9e1f0c3e380a3123a26f41b5815d125625ba09cc04308260a242f18399089a114c179813903fa086c10988bd12521cac3ea87cf0f861f1c4468768917b1c0437d870f0e321b8c374888d8146138c4de83a3074e00640b0838f045e262447f89d683eb18ec34e413980860a242f18399089a) (q (ReplayFast.packedGroup 6 0x159223dc35d0ad511ae1ad846a88cf0d6c233446986b611a201fc01d007d00f600e803c85d7008c17542e980460ba2173c02305cd0dd61ab8374818b007c062438786ca2782024c0250091011e012804686bf0d7c1c3438586be0e121c4c35f0711032601380c888e70d942bd419b8052066a1b1c36308f911b61b2857c88a70d8c240445186c611ea226c36308fd11261b2857e87e307ec4ef435586c6259208ec02702390d261c589d4865f196c0304329817e092a18bc0bf0f99001e31e80068607064c0d542f789c6213a17ac0b707950b862c585910ab2083445942d188aa1822167c41d0bd109d614487d0847b038c251422388de180a06fc21701bd087e1cd85b2842f1be449742138a9e14ec19941c9871a16ca0dec3270aca1aac37086d4833b0cb40e3416f8816180a09cc7c913c904ce2b786008207174c2f440f3814626f206fc2890f81013e2a184bc80830a4c0208743052601043c7804f113a12b43cb40c78a321802045c0f304f1010620980c70082013c04580df0512172411d87230e9a028c4de83a3074e05742d682cd0bd21d6429184bd020604cc3ae41038826028c4de815d074e0b343ac8523097a134c16783a3071a0e3c00c874f0e961b942f18399020621f42dd8525062e0c9c4f986ad0d5613bc36e86e10eb6190434a886d1386001c17b8195138a035c26481130aba0ae2099c4ff04c9037e09c841301be202439786ff0146129c44e81c3142a22640ee40df845e16ec209898901be0d8c1b08731014626f41d183a702ba16b41c5838f071a0b342f48819103e148c25e8133016e0f32099c81f059e1fdc1aa85bb1322035c3b782f709fe13bc41289c31045037e2dd822f1312104c06f821b094e1ba438086fb0dc62274051850f074e0b3c18b40df8826037c371889d01460d2206fc89d039205bc30e8a18818f022c02780410512031c40486ff0f8a1d341118809113a072429d880e818f104c14485e30732022c503804f02661f2437a8a1f0a1e037c0fe82210436084c10f87d50ed201ac063892b0fb5031e27085bb05121f1c3e1822f1312174c2f482750a561f3418b83db08e6031c04b823d042d037e09988ff01be187443c40df882616ec14481330bc60e64503822f11fe11b412c87690f92287c287842d0f8e1f0c37a89890fb605bc2e985e9033a1f54270852b0fa20bd418b87cd047a0f6c43c84990926085c06380df12fe0b840ef81bd00d5085e07383c7005a0b8c0d78589060506763188878826704cc381819d0dcd04ce09985e30732281c10b81030eba0ca43b1861d058a087c168432989c2104c2dd874f0e96178c1cc8103045e262450385d30bd21494295832903fa086c109821f0e8201ac17a83170eaa025c11e83db018e27f40d743298826178c1cc85d30bd21d64291890306a2133c2284317937a0e8c0b48161071e0e3443f42f589c216ec117898904ea080410685850bf6119423188b285a318744958a12842f085c10d81fd026616ec117841304460d8c1aa83610fee20943b784e1103e09d440c83db126109d62dd822f13120e2c4ad89b105a2027411e81af035200e417b818f0782030c112c87500c1088e10f82131259085e2f18399140e0cbc20982171056174c2f48523103e240c0808278842f05bc0e4c89d038628540f0416f8826148c2f485d3113a14ec42a41338bc60e645038109844218c4162408b809e1f8c3a4889d05121f040e18a150116078c29d87ea81171be44bf87ea809f010414984130b920e642f18453009e1e543c5879702120ffc39380a311f225ec1d3815d0b5a0e2c16685e90f26148c25e808b0f161bb427f84ef0f360bbc1b783c508aa122a045c7650076264404580b70f36262c091c2e3079504262f18399089a0a4c3c3879508260a243c2878b0dda114c084812303fa04cc3b284e709e61e6c1b7848b0b1e11540acc5550c1104ce10b82251251048e14984130f0e178c1cc8a0701961e3437582c50c3609643cd876509c20dbc4d6848b022e115430485550b1e0804106812e82130a4c3ca84130f161e5c2dd87870f42174c2f481330f2605640fe81090f3613841b7858f0aba25f2084c5e30732281c226879508260a243c286ed08a6089c4b9876501de031c0458123012e102c4e9810882b30a4c3d085e307321e1c50385c904b21d940ac863305890566149878b09ce104c3ca85bb0266174c2f480cb0f2e08bc2c0808b013a08f40ac897c82670e2c4ad845d01fd022e27385230f2e16ec3c687890dd623e44bd83a702ba05a40b0838f071a0b341678007097a191c274869b0f321acc0c984c90a220c9a027c5bb0116172411d816f043609940b781fd08260104144804f0f8a022c11087d509c21f3c1b7858f0aaa1644291848b08aa178c1cc844d08a61bd410f821300d604d410d87690fa204cc0638123081a11244bf832d136a12bc0e4413388aa0a240998607062d05be027841300820a243e885e30732113422985c9047605bc39580a3137a0e8c0ae85ad0bd2148c4ca844908160994144872b01460e9c16689bd02ba0e8c2d685e90a4612f41c587cd07320ffc37a84ef05de0f120b7c0410bc60e64045804f08260a243e287cf0fa21f1c37987c30b92281c12c876909ce0b1409983b704461f54319836f135a17d4245811708aa09d40b785e50c12) (ReplayFast.packedGroup 6 0x404b809b014204a4157831a8fbb1e6c48888dc863727dc4fe84e3117e082c15187dd022217cc121831b03b60d4c03680528fbb1d5c3078762863717cc121852302ba16442c68823035e06a41ab81f1003a195c2b280610d6a1b641ba831b063a001c0c6847a82530abc09446f7846216ca37ac231134d06d600f801d01b104a604b812913be138c2f985230dea081c2c8837303691bd637a86110d3f1a7c3d046f58e92090c3c3821d83b604420dac12913be138c10e80a10136025c0da80d30de906d64ef84e30be6148c2c8858d06d606d430888550c22090c0bb86648d3f244433241b58a4608ec37b87490fba090c088815d0096076c0d4878703e2075428a81b502a22734321841509e6116c2464129843a028404d80970d3e04a237ac1af02ba090a094c283048617cc09486f50c1a1e6a34fc4e304160a8c1508273050609b42f98523041e090c0ae81a90042195c4ff89a7000e063434f49ff8b6e1a7e34f812982fe076c0888758800309a436082af000200d443689fd117e04a406d4001800227f414f88be93fb1844314884a917f22fc3fa49f793ee2184312884a93ef183c306884693e70d5c1ae858e866f0ce419b83a693db1a84169421d843a27960968188800316ec00049e38cae1a744bf82d2800300044e1c127053b046406a41b58ca221ec0da829c910b273443d87e1846e16ca000c29f000106261ab835b091d00064a38929047608744ef84e3000208043f081890afa0dac20d8591067a0e9a0c4c4e312fe06242d6888492ff080401d836f035a07c42c74885928e24a44f0863b0d3a138c10083a50473177c16941898d920804271892b128e08e41c5838f08d61a2c002802f03111f862ad88848313251c494818913991a2e0c781ac83131944494887b0312270c0d44239840224ac4a38929074a278411c85df0b6608dc321863913561a742ad858f06de0b4a2efc02f003206ba11cc2390b65087641486110fc1000649589471252195c00085ad0bbe27842be400192560cbc36686570aca1a2c2718929000208742d88237074a001c00c802f035e081c14e421d9252138c4a385b3071611ac002857d043a00bc06b829d0492081c0d6421d925624a400381b713860872002c36b0836122a000c005000208e44bf49e187460cec1d244258c8a1b14212492985960b1c1d242698d820abc2e482691252276a4efc9df0fea18343f749df8c22189c43049db8f7e18443d24929850e1bd430889288deb1bd43d0497f934e24ac4bf4269857609a24ebc14d11ad2636095898c93a70e3420a84590811270e0af829c937f159432b869d000e0e3c1d183a506760b4a09dc13b026125fe4bf8656936b0d741ad85fa934f0b2c2d9498d806a08341b980808f9316442c6836b0f9125fe003896f871e16ca360c6c10efe25bc3be476f8ede0cca4b7c7690bde188c3b582830eca232c3bb430d86260c34044804692d705fc25e496590a612bc343494d8aba16f42fd494988020cca4a3c38d082a0e8a498c93110a124ce29c85f2926312bc46d47e38fc60cca496c1650f2d24ae00f801d01ad24a63c388cb0fd5247e48f88cb0fa1240e2a585390f5b1eb419948e58a3211ca45ec1771185227620a841b139922164a9858c8f9315642be46e182e619fa360c6e10d821fcc3ec88630f922214157889d10cd22c627988a98afe0ba244ec89d0fb11f1628287c4913b1cf441c8231113a21042e380bf0496064c398489d913605943cf871d104e0b144dc84790c05226e051823e91330f744d2489389f61682442c7f304a21ef23ebc0bf13211f2643187f30c2e0abc43346c18dc21f2436087d68f931b843e487f1055e219443ec6110bdd21e6255885090eb116423088b290db00d409580da904700ec27281ae9033036c06a8035094d1f2637087c890130e3c05d80948fef1e3c4b8879a8fa70e3c1d147c9855e17bc311860b0fe91b8637082bb04cd1b86370829f0fb11f161ee85d08e63216c383c4ab10a51bd62f9854d10a91b9e1b588b28dc317bc305829f05521f6a36fc03b09ca0dbc4d18305073e124236ec03b13151b3e0c786ce8daf22a41a446cf8316129a360c7c10d5a1f6235fc2070b211af60c5815f03551ace1ac889105d51ac627885d08d5b188c2f746ab8cbe1b421b0c3610cb62212352c34d07651a6e1a7834b076509f6206827c8c7f007c31f46938c3627da1a4c5c706911a36387800a8d0f1c74005467f8dc6002a33bc707001519c6385800a8cd71b9c00546678e26002a332c7210015198e374800a8cc31bfc005465d8e060cca32dc7010015196600d800a8cab00ac00543618df6002a178c36105e10bbe1b082ee85d70d6417542e986b20ba2173c35905cd0bae16482ea85d30b2417442e785920b9a328c69b0d25192634d867e8c8f1a6c33b46418d3619aa31ec69b0ca10c9e367832680c31b3c03043978dba0e5a2f2c6dd0ccd166e36e86628aff1b74352457d8dc22522003c6e1000d15ee37086c08ad71b8434645698dc219822b2c6df0ac90e5e35e83968acf1afc1cb43278d620c9a030c65d00c1159632a806089e7196403044a7803e26fa0dec35d03790d961b2896a8933007444d44978a7a2632249c4fd11c912061ae8568833300840cc439785960e5a23fc35d0acd0dde1ab837685a70b1c169447d86ba)))) (q (q (ReplayFast.packedGroup 6 0xe8c1d3838d067a211c51283270da614ca42bca270bce0a2c288869f012e215a422c63108031004422469f8fba186c157869e90af0e8c1d385ab059a215c30d82af10aa1e840bf804f09d221cc42e4857909e12ac4398856944f17642f4841d108d1ff6386881b0ffa26ac321814d0d19211e42386310c3a0abc4304847908e186c157884a902f0a1447e42b3871a0e82158c2b305622882345c71f100a22ca31fc4af0cc9101e25788dc880312bc346418d80020a140c6828b08021e4404b84068b13049c2b3c0bd01b1101e488867688031d4c14587910fca17642f188310ace14ac29285e7144e08c42dd817f102a1fe438285810b92120c43686331456049c32384010316092c06889b30b12101c2454401880221b429188150ff21c1407580d70c7e0e5409481fd0b1226540ef848b0546115428f8608872b064c40b40eb846200bc0688237072a03ac04a46478c8e22cc100868a945708c42dd88150ff21c1424680db0c8e101e20385b28acf1f9440a87f90e0a17642f48567144e1b7e2ec85e910da107c20b86470dbe036a2b3c567144f20bc30e8971855e20ea2b3c325046216ec40a870510da156e4b881270912162c2c8855b0cbe16cc51380bb017e159a513c0d70346092a4b8c325046216ec40a870501aa02ec05f80bd0b660aac32f85668d5f1abc21146df824e122445982010b21191e01a8269855a0aac45940b98bb217a420c8a23125228a405c4237855a190c4b841f5944a21b40fa81270dbd06362ec8a29047623f411b818d0b76289c37a8647013602841188989043e14940e48268843f08c42ec821f0bd128a6210898b8a5617a2323c9290bb216ec513828b145214942f383a707460e341c7892b139a18ec323869d131608e601a820d01ae26cc11c85df1455262e4c581310472044c4c84a29925217642f48419145228b6106807d0b2128a6511898b0d73288c495858d022a1ae24c5c92b0402045409d497f82fe05dc467418d8bb21074093812b0bd214ac29286df01a608c40c685bb1311063636f80a1013628941638269071a0e84514869d05a625fc1b7898b0cae122c003845713661acc2c2818d112928a631c8565040226ca36fca25058e24ac1d389470dbd28961ab835b09151b7e459863b040225fc34e8238846f1764512852b0a4a179c36f8a29046e206c30e85bb136a20a211bc2310142026c16381b504d20e3411b4a2b8c72001c33c816d1046080410681190cad09a64e6887b0b76062c134824b0402083408c88b294530b1c1d186c10b560e3434e863b144f206c4da861d10511b7e2f382c70a4a14ac0da891d091a062436f83730b12289c0fa42c785960b1c1d04a27944e0e3422d83a104721a741558564944f028404d89cd0c7621ec34e82d3074216ac13441f59252251c0fa86c0944b17642f4841d0832108451287fd0c3a20142da86f4944b288c05c82e18736289211bc5bb0b6502e606d8035005e268c17080b9064e15f431d86d90d461adc34e837505a6162c2c883a511ce08040d185ab05ce132c23d40b981b600d406a89a3036a02e411b81b70a2e156c08c85650d6a0dd42c881a50346054a05cc0db006a00bc06a89a3036a02e41008119137d28962dd86f68d83268c06d83a7005e0b4a170c2b1036a268c06d82b3006a1b041704a2386ae0d742c546b9826204ec339855b0af902e62c8858d06ea1ae435b86b50c8615f405c855b0ac9288649589291165287e3c686eb0f1222ca50cc81d0ffe1c44459400180021da450c85ef0efd28663bf829f0ed618441578780942b155c2634a1385560b1427981fd04d2190a507ca090c86265e01789969413057c0c581a8940f19e40b649ff8afe27de17384ca84db09b4139c2730b6526ce0d7814f035925c611885bb09e618fc0c7824a9293156c2c6491f8b6e131a46fc6d508f500060008964904f16342c881f10d8326cc1ba42a1904e0cca000c6c100021ccc2f782a109ba20ce4188817895620ca150c7cb0be60a8441d88150ff21c1429188311266153429f854b0f2220d4151820708020a0c3f28629105e0ac415984248547205c19942a1902a205c38286110c1e18343f2882f106a082c09682a305061e4415085f30a46154429e820f0b22163432b836b0aaa15ec3048455091a25242134001800217ba412c8df0f691f0e3e487c2903308140d747c78a8e15443e347c98a7e152c3e3c82506651f0e427881f12e11e163dc853f0f691bce2dc896283b70e0425241b983fa0b120a8c20704161e1a000c6c100021bcc3e187c70e5605443e086110c52189c3ed87cf0faa06e404b809b01421d1c088804b131a076c0038681856e0ad432b4269831608cc12580cf035906e639581510f8218a43e789470c4e1f5427189c304d217cc10381b90f0909a63e086110fb60ad43e086270faa18a43e786110fb61f1c3e186f30f910546154815083b7053446041518fb6183c30687cf0faa054448f87a2837315343e841518e56138c105812d0f8e1f0c379823b0be6148c107858d03e609a404b809b0142090c3a3815d022206a402581db0f0a07540a885150c861a040dc426981aa036c08c802f0cae2064367856b0352057c14d400180020abc13447c992a610962c887c906e6195a18dc9e1084909a639f8611053e1cb2094c1a9002206b2000c6c104d2) (ReplayFast.packedGroup 6 0x12ac3da44d789ae15744a94a2785be0eca511c3710609286639e8729051e1cb24d1c5d30bf50ec62d489a30b4d0b1e16383b094270a241458782940f05c44674a058f3e182c3d049f593ea18b4311885e93eb1fbc30f87f293db230c31688dc93c705c434349d78b0e13224d1c5190891263605683eb075925f604f803101b51d463a8833292a70b942df84c6927b13e417684d09273002c3388655004e0f32491c65d0015247e4e085e8923b176c2d948b586de122a448c6270bd522162bc8600910307ac248848d00fe046c27948478c1a241a2a2c4470a8a17ca417c141026a01aa410c9390215205e29a85ec902b01e403a848e900f09541374225831e0892091c24b099602dc09147fd8b8a02fc17283c10b62092a3eec41d09191e360fa86568e1b0f4c06446fd8b8a02fc17289ea8d9f0dc436746f78136028400346e790ba036236fc0b1115d1b060fa824a8d73141448746b7815a0eb2350c45f08ae22ca34fc3e9124519ee2b085591165194e1c580a312f5191e1b784d712a9144e28985b28bbf0dbc24740c9879603241e241218aa217ca064c121019101362b286530099157e2ed855e8b6f0e2c1de459f8826254a2afc5dd1165156e32b856b0535146e21783ae8a2f17742fd449386e61b9a0fbc5a90b3e07dc22443878b52167c0fb838689030b8c1e144238bfe1154247440586de13942c7439f8aa60e561a785ee86eb16b40f4432783260ca2191c53d06650bf628d855285c304b44d141f185ca07c2163c8b5075d0ac61d984bb0be509be14782850f4509a64ae868684730f644fa423785ce15fc4d541918992131c0c8889105cd087e1c8839310fd07d61198235000d07c626f85c5132507a62df845d0bf503ae31880ea836f0dcc095891c834716442c6837306d6157a025c4a50616128a001c2ad055613ca000c00309ba010c00080030096138c26e8a050346223c0db828b12f9068e26e84e3034628120dbc28b0f2d068e02d861b055e2152025c00100061374025417f9096204c42180eb87020f5c254405b8956015625789a080970a144f74003831a0004001828911dd000e466804b0002000c02a805b01d505b612081e481d720d4145888f0f21016e02d852d10621e440bf8881106214ac29285d902da03ac0d18035041a06da0d1c82f055a0aec40a870503460aac09d41a381aa02fc157882d127a20ea075c2ad102a1fe4382886d0c8e28ac0dc886d0b7608c440a87f90e0a068c07581b7872a06b20d1c9b303160344125416d8a56149440a87f90e0a05b401a820d10ba035a0b6c5bb055a08c42ec81a30c8d016e1458791106205fc44085d90b7608c42f488150ff21c1402d816d0372164419c86af034710142d9416d83460c9418e891f084605b436241a3806a28b406d416d855a0cba08bc02f01ad016e2ec82310b7617a440a87f90e0a105c436855b0dbd0156001869f0001000e000804b102e016c00180550bce16ec0d185d901360284163828b04761bdc2d88989022e00d40dc898c822f0ab4509405580b60aec494805507460e9c145838f067a068c08b892b02da00bc2ef801901ae06ac05e81e9108d05b615682ab04de197c01d89ec817307c40f681a880ab179c02d400384761764292852d0a5606dc04d80a10172015400181b913e5015602a89d6800702e4050809b00060e342dd816d046226220b6c7e1046d000e05c80a104760c9c33d8003017209a2001c01d0042000c0b681aa836f14ac2968525057608ec49589290bce07d41d183a7071a0e3c0d1863b036e1a7411c41b78afa18ec339869d0d82045409841a390422072089c47b0b1d016e2ec85e90516107420c842100b6044c0db8097013602841cf839b0ffa02e42dd87dd034622141ab83590f1a207417e8493100d06de08b82ad055628844108a1882270b8408941a38046007438686eb0e220c0424986fc8227044c08bc03501ae036c03d885c82270abc15682ab12560c8c19082bb0276197c06d89a30d4e1a8436d802f05a616ec4df88e7031606dc17384cb0902145a02dc2bb0d72087c02d40b98b761bd202dca230bb217a42108419083a24a405c82b10afa28b435186730d6e1b54098805b022e044c379899101ae0b9c1ba858b0b2211ec0d185b709951ae610f86b893af00d4106898d936625c60d789498c72281a48fc2011291087e2dd821e8d730c8c2ec85e90842106420e82bb017228b40dc86b890e715bc2ff482186ba0d64255891f10411b96372874b1165205e40b800090bb09240d6445b8afa1a02025c04b031b1f4425788c080972334000818d0096102614487ae8097012c14488570f72186c204426f8cae01840038689042226ca025c8570bb228a4144874504de21742f3804b0f661874204c2af0f7d012e3d587a70dde07d404b809b01420444085804b01d22634439838d08120e8422d88d7029a001c31c89e290e707d4050809b0f561e9c37789cd13ae21ea42ec26f05121eac3d386ef10ae176451485e9083a10643d989ab0c3a1efc158809b0142275c32142b18bb217a420c841d14520ac451680b884df0a2442b85d90a4a17a420e87b30c3a1efc2ac826f0a2d215e142853385121e920c6c001031a14cc41a869f0c3625c234fc2850fc914ce40b8a270516179c42b8533012e1a7a423c0610da71a241084533858e)) (q (ReplayFast.packedGroup 6 0x232c2198447123312b432e43258d8e1b6c213832508f91f3e14087cf051a1e544ae868c9163123453384150af9221622e85b686b30d644584709803e008c4f5870890f3080c0d4483f907e17ba42dc95d0ced216629f8854907f17cc2a386348e730d8c1e6470792321ef414887828bff2a2446b45fd896622122d5c83905221e422c9c28d0e8515e64ae867089ef05c446d41758b7605d20fcc4b1066505d60ba81f910b111e6534879c83f321e40bac17504ba11e427b825d03f1142e23b85fe83370f5448b417582ea1fc414682810f3a0634534817588f205d40cd825f09ef171439c41f988f2280a0cdc175095611e412f873682eb066c54181750af22ab42d583e1051e0a3442d89c90c16246c52785ed0bde164c219850b11aa14e43c7419b940215e41478aad0b561c1c305898f153105d60ba85790b562a0c49188990c160a3c42d41758af22ab42d5819b095605d43f5419b85da13dc1f084d1033617f41e241758af216ac55683e109ee246c0ba419b89ee0f842e8417594f629f442b828f02ea066c0fc82768b5720fc25885ab1502182c5278a790bdd2ab611d82608d6f111435b4aab88a21822202c20b080909a614782689553154422385f290af08ec42b4aa185022a8223cc5bb08f12a9e42082890f992a9641c82890f952a8e2a881c6954309a43ec4a898502230223cc479151221662e2885880ab01544264a9f8c1a17ba54ec39914c62992528c3d114a1291652284a895370ddc2454a998966199a54bc2db06652a562b783328bd711042a585ea952718444554a91882621f2547c2db0a9e12f2546c47107992a2e4a085ec86031acc1804a8988f221e2484c60d1211212e425843f0ec528fe2f7853d08660a8a2c9c5810bda17bc2c98535147e1f1a543c81111aa1e2a542ca75031929e6219833290b7171442d49238b8a213241fc5c5107d0ea61d484bd02ae12b4491483f8b8e20fa496c9fb125a1d92537c491080611aa50bc95d0cc521be256882a8e071c0c43747738e061dca191c703064505d63818174905f1c0c41749b98e0626e24b9c703142d0cce38183328d271c0c34947998e0625ca035c70300d504de381813688f311e412d857914f229f43058a4f0bde1e642e287ed0e9210cc53747998c1617bc527828d0e861714219879909621e3a53cc57908f2096c11d8a79150a215e0c6828110ae1fca109c21310b52a162bc847904b629e44ae826914ff0a3c46145ab94fe0a3c2d54a798e06182c52785ef14f217b2541c5c50fd927262e2875a8b57171c3f345798b82272223cc5c1019608ec2d5826108f22a0c30b8a8505120a4c0c685c50c021e642bb85790966071c13b4a858b822a0c30b877f0f3e29fc2e2816510b62a142e886a107a620e2541c7a10526219a23cc5ab150606341448478950b13ac4294479819608ec13085c108f2219a541c95d0b8a2684442c4ab0ccd11e638186170c061c7453f85c508f2216c4dc8885058a20bc3b049c98b8a2722540c5c70ea929fe2e3884094fb24643f982930f0d29ee3b0828f0e91273e4e788668b57032c11d82610c4617b41ca85ef0b561c0c063816f066516ae2e085ef08261d8c45585ab107529e646a853d066610cc3ac4a538bde0e542f68a5308561d4429e874294ef0a1c0c64a7592ba1992539c28f108129c6140818c8b5716ac5254a6f89621f8a536c289031929ae1e8886a94d3257446d4a67891a0ce42474a6590721d8422184310541298e222842f08821d422cfc59f0921298617283bc94bf08941254639941216440d7863906de0dcc325803c94bb16b44a6481f8c3e17b2381c703110e207a52dc60d0bd929661dc84ca94af08d405d824a94ab111c2f9854b0fd5294e3108920922b12bc42a477392ba002403580ef104109fe41e87fd101d05d60ab827f037e1dcc0ba81e30646214a3bcc4430221084e14787ec82eb05d410981e28ee709fc3b943238aa20c8a3b9c05112291db60b98896821f1db43b9810f0ef1294616a84430755293e3058395872a17b2526c2e50f03171c265410f8ef6135c3c040838216043c041805284ff03c413f4a4b81460e8a524c09b0fa5291e1068201105129161a083ac948713ec25e85a90ba20d0418383849483169c1a285a082db03f40b648738c3621ca51fc40b0bfd28f60f985fa947704ac01a80d8937f018436c488187a61c3434f8880936b03c413c49298a3a09da47ac2a910a923b60b481610c85226e2ba85a091031ac4177487581e2043a3c6c42f0bd5116e2e0845a804300843c64237859208da404c09b1011209e49489be88b726d422d478d93e6209a0d1c9f303451a86117889a8cf706244404659803a1e32249c35d0cf50d5e1ab849286b70d6c3504225804208921b0c65906c120a61ad88748e9f23d4476423786b608da10fc2cb043d1a2e414868a8dcb1d3c3724a398c26241a4e9c6270bdd202611a880890ef186c43b490f89e2243a3fbc5dd13a51ace01186b28f8f1f1c3fb4a37816219da4fec0ab0cfd1f1e29e87c68f9314e43e448bf93fa22fa482c62712091e3e3c7833285e300ac17842ef80560bba50ac2e7142928d626c820b03511e3601a802f0f1928ce30f88e2946314f42f647fd83261ff2415c82b066528be3d484d70f6108de22e8459046d28b629c85ec9457009c01583ca92a7) (q (ReplayFast.packedGroup 6 0x176458865680b322f407b8321063e0c6402f805d00b20a4450f895d0cb504de2dc85b6823b09e4301840f116d03de14882a914e6047409b80f709060afc15d81430b921f7422a816c838b025c0e2416d92ba09e42f186090c0618dc2ca859902da08b20a1c27904ee04dc0dd81c312ba26d407b8291028608b64d7866682871dbc561841d012e29a400580630cba050c0e2c9b10ce1050e4c780970576153c0b6822d0c261f141708660826f09dc148815b119d03de14882a914e603dc08ec29114fa1d0a07bc11d028625743468279023a03dc0a189af04ee06ec38981368287178c13c80ef04ee250c0a1890300120714035411d854e0a9415f811d06fe25743468277057e0a94153811d06fe06ec0e185c7017e0e2c1db827901de26d414882a908f21bcc38483c101aa0b2404b80a108d201b4035899d0cb911a619786570d9a07d423485d70b6511e623c86150dad0dfe05f827901d209dc14886eb0f12202406a80970142240c0a681c50ee6190c03684f2823b09e407789b50196047407482770522178c404837f12ba1a3433884710caa0f321bfc1b512861e243c984710c1207ec28f83f10f1e00240a6843d00d601b41bf84f30cae128432186f707ae036c018878a958b056c346476f8ede2b0e12a8478943312d41994a0785761cf45038a18958305c4333417982f2099a186c3e90619187e30f87c4861b140416c830c957f1d7c0bc889689ef13dc44b475b8eaa1ff43ad4abd85de1c32208c11d08212ac62988529139929d655c83b294c309543de4a4590821ff44084a2584aa1dfa4f5c391077d173601985cc81bb03741e5426f956209ba40bc5ef088210bc40b83328e8f0a143a344b78a42056c25b49cb93d6036401d8035004522c60fa85b289b7136c393400d803a003235dca250d751aa600e8a7485ff174c17f41bd86ba06f22dec1891161131e2de86a880df16f4263400d80de0032000c19f000110d621a8a448b8705d44e543598b862982011c02306b12aee05588d695730d3416f482589aa2092442c88506361e5a55bc75911961d0a529c2850e550bfe2ed85dd0b5a0bfa4cec43d1339242e12f890a8c4318841468a52956b1ff441e4a0785221c9c3918a07135d257e4af8726956700ec0d64ab18e0e0a3c4d04aa18732032c059404d85220132530c38b14c1281e25789fc8e07055413b432382fa2ac2026c04d02f2281a0e0c19f04cd041e08384330e060c8c0e081e2931f263c3cb49c188ba0d224afc18d09b7257433f43378076139c0d7431b888e0cda17fc31b138101364af8764801b003402642eb85fe0c1426d82ea953719444e64a9983f61122370c6e10e4d05de0bb867e951309e42f685ef072a103449483328d77197c41486bb15352a1e15488fc8c7b15443f143378a9617ca17dc3a70922036c03c833705f60ddc01f863d0d752a0640a80d8889717bc1ca84cf089529f64ae866a86d7106c1b5849094f715142f78a7b0bd929d600880a3006a00ec0b088268c9b001c326803e94e729d43d0410f821e245251ac1931469044e36a81128b9b00e411240df81be29f2087c5cd021e2a245408a7304a62a1a544c9231191218e43182910f392a1e3de89a104dd2a06129870694e709a442b45cd8b9a097c087495392a62a222e6c2a90b9927d60a781988b9b1fac2e68748934f14d4199496788ba22d245ec2850319200e40185d3134d22163c789330f2d06f61ab847d037a1b6c1b6865e842f12c454b410f855222f444282a9021e0abc10b87c0821f0aa445e810f13ea0aa43b586f912ce29ca4fac5e313e929ce4bc87ec93eb1fbc4fa85d109f61faa1c7c38b071e03123e9c09d0fa528fe1468a0b95421e7a500c5ef072a17b42198535054527263cd895d11b926864ae88d6931f257433349638326137444a48bd85521fac15487490b9a22f4491c21710ad22f63d280ab117900f60d681290079240e14888ce821f043c1548748910b095c3d2484d81c626ba087c10f07d60f54154876b0fce1f7c0f889ee903f2a6442647e98a7e207a3dbc7690edf285c3b24217842e29f22e6ca011391084e2e98a290925043e087821287bf03c4491421385521fa2087c3df07c20fd412b85cd021e1f943f387df13de0b94442410f84261d9c147877f1416043c2f783950bda10cc29a876e8bfb17b42a88a3e842717f44b18213101e07c44264213842607c43d4828f051a2a1a109c7b71206084a4b1c7b114e620f446a898e8fe301ec54043df87be098c25580e304861fc40b986668fe312cc0c043df87be0aa43f643df87be1174154876b0fe21f940c984dd0716258c12388f58b6617dc26443df84c6038c1ef884d048605dc4d043df91ea0aa43ef83df0fcd23d613180e311ea1fac45ec8bd048523d647a8ab309be26bc121815d02ee233c43cc19310f12ace1218ab182ee198a557c5ed155b154429e85ef085e0cca52eca5d077d0116022850385b2140c1894a89945e1eda481c8d50bde0e542f684330a72240c146878e950720540d64a8180fe123a205c35506c6102c08544c78aba131a517ca2f0f7129ee29a8a78940720540d747fb85920b2c3fd845d077928062198447095a1f8a4e4c5f30bde14fc31a4915922a1992437c433088e21ba00fc01f00460f0a4c7c7b1051a1e4a2c9c5930e89248e219810a9237) (ReplayFast.packedGroup 6 0x1106220865c876b104c1da47478a7e1c4a3a1c7150e1312ac38941db8c62076a36dc0690012227c13b89b512522a8c32e44cf899e24a432e46bf83b2044210ac215113514ae305860086430c8429e889e81230b641d9404587d60112002c005092602442c6439b8c46182c08740f9905e0e6c0dd80f903c102662c4822f02ea28ec06b824b013e026411241318c360884098447f888a14fc448408381e2020a23dc5d7082e17a2089c35708f614ac2be847f022511ee2c5859108f6083436a86db0afa197c20f812709211a9629686be8aeb081c4cb4131858a20bc2ba85a10b4a181c22a81308ce717e42ac848d091e105c0de459d8d4a1042098c3670b3a286c2474129887e22ea02bc3490e86092c119870900ae0804098812903ea19ca3a1c1ef03161c2609d820d006a01f406b85910b1e1bdc29285f911bd1c1e21789a68dd70e6c08646ab85e6289a32dc0ad022119561b8848a82e305c444b464f95360a5231ec1cf03a20cda207c44305aa263206ec0e301b903d620780f48c6f0f841e545fd85261e42062c24b023203122f5c6f90de20a3c38e45bd8e8a23fc3b045b982ea16e43d84209841216422d5c3ab05aa28622cfc623115506860d089f48b3716fc52e40398072166610681ac8b2b05940d442f585ea092a137c4fb04de22b22c9c53d0c7915e611882ad14bd07de1bd81f68adf137c55943b18bee16ca1c1c0750275021e043806507060ec22b3ca870fe9156e27d804e8a331db446144b38fce12ac25944f78ad60a52259c7fd0fd911fe1068201116511e63fe882c889711741e14411816204421d4c8970e450e6e41781bb04f50dfe154883b001a1cfa1aec9df11550af619583310aa506d60f7898081870f3c1d540a9877e0ef40618022812317ec0f5855e811f035406c800f0152024404785b2831304b4246811b031206d419786cd09e6166c327857f0cae1244006846b0b720a3c05f80d501b20af400781f50152092c1c9887105f20ba40c9803e85f7225c05882b08597137419142b3822a159a134c35d137e11fa026c707056609a4026876085670acc38342bd85920b2c1e042b384d20a443a1804d809a225a134c00d0b5508e611c82b304d20af43058aae857b003430585fd0ea509a6134877f117a09a450b823884d30af415d826910ad0b8622a87f0857f10c443a4269847209a415e416d88ee10440b642bd856629841598807056608e412a89a0856708e415987bb14d229c2159c239001a1df455f883684db26ec2ef4239847209b43a042a787a61ac455e429b87d22692136c26d047209542c9426f8bd614fc484878d075109b63af8239801a08e4136860b04de22ac3c8426f801a08e4136860b04de0a3445587ae84df17bc22282550ee109b6006877d106e1e7414684f70f7508e64318707047209543b2423985222892107c011007d07ee3a38760838310f4216865c836726ec3ee404d833e01344f1417d8012240c38e416f8c1a238a0b6c4770791050e45489aa81b7002449c40c7805608e202cc7c90f8614d4427403783b60fec251400d85520034390829f114e1f6a006c2bf001a028c4db82bf001a00dc14682810f2615e43e64037818e00340da8281051a0aa402c893f01460a94153814311f227144a386a90022036c01b818d054e0a940b68278806f1d7401b849906e60704248416d84ee26d407789c9006e12640368373102a124422a84130c1222140fd88cb0e2601aa06dc5810c1a0bec3018601082611dc2b787c70be1031e02c893f0f9e003201bc5df006e146202cc059147e003600680db0e890036259800d018e0afc15d80cb017e035404b824304ce05f456040db8966003406d85b9071609b41db8937031a09e44da80ef06fd036e06d829f0319036e25980c705c100360b6800d0e89031e305816e801b05b402c84b305520a7c3d189b5018e1eec3d8893f0f6616ec13c80e9101209dc0d982a7054a1e9c37787ab057e0af413787b906d6209410786570cbe13cc2b586d10536283c00680a1056607d41cd400d86d6036c4a38479001a2884008852703a907062098ab682db0a7c0c684b300b216540b682bd0b3209e42cf82bf0732112c306875d0b7a27cc0da82a5054e0704107855a8383172406587950c6e07043ba46378732252a2dec2bd13e60afc0da80e90e961d5c15282a71012083c2798a0f0e822a84121817d0eb1167e1cc844b0c1a1d7426a89768b330e640c6844b0c161d7a0b6c29f02d905e60bc824286ff0dfc555451f933217ca0b6c16d03190ace2b2869d0cbe16342c7852706de22cc44e82d305650e6e2aa860908aa12342de839b0a2511e606d8947093211ac2ef420f86e6167c107416d8966165425982bf02d9070615d80cb038105b613b8ac504ee26d423c860d0b32147c0fd847306662aa40b6459984ee26d43048455091a104c2f9892906662aa40ad81c700d2002a2cac60f127e24843aa45198d5611aa259c05912c905be30085ef02de11a61ca84690bd911e630085ef072a17b421984698a320cca1bfc277136a147c0fd815b038e0c865548332863f02fc37943198a3e07ec23942e184ee056c46d429d871a0e8a137c60d0a8a2a7c300816f152908b63b0843d1091031e3058a4f0bda031c3d6416d89660fc20a1c9e5103503de08a829c80b3016402fc5e304dd))))) (q (q (q (ReplayFast.packedGroup 6 0x25443a58597045501360958701024e006c0f78657025a1be437d841d1492013414486f1049a1ba40c582250dee045a026c41d1492049c380812b003607bc2b28679065e1a4433a866f0cbe04b437d898101da040c3fb8ab1052a276407980d70d5200440a7816a807f16ec004867f00ba1a342e4870100360edc05f83fd07f20e6406e8665007e025c07b80d50cd604ac0968a370df21bc4549822f0e3a092c14481b4807f00242dd868d0cfe172402e83b707fa037433282f307f202fc034806700c61bec380803f10e20efc22a845f009a0364092812b025a121c37c866b15261c7404886e901321bc4070823104860b0c09c89b504ee19740e381d90ef1038605f85bb049607bc0c98022812300243358665025a1be4549871d0256115c22f80bf0b761c0400d8091049607bc08985d913010246117824d0de101363a18713001219fc2dd80bf0b9201741db83fd07f21a3406e803f10e201341df845f08aa0bcc38082d9012207bc0c986e904e21264095807912b21242048c0090cca056444a404d8b76002426984dd09aa199c26186e90e320b6412580e1045e1bc412682cb009a230a01fc5bb00121a3406e82f3017e16c42d683930722092c0ca845f007e04ac06c80790922104c0488666807f07bc37d870100361594325811301aa03640078225007d044e38081ef00360cbc34c84550012199437d812d090e1be415c866b15261c742f482890de209340a586e90e32064c2718525022506562dd85b1017e092c0f7839300121a3417987430326065437480fb036e0d8413880d701b2027c0de4271801e004406a88f9037b04b4378824d0df106de37d801b01ee0acc007864c81f704ac54040dd85e602fc22e844b077e0ad415b85b10b5a092c0f484c50aaa1c5401189f9147613e43744095898a092a02ec05d01f6037404a81b70e1600ac06441b7812e00244d88189946e19aa04ac0970b76002406e867f0d1a1c0400d86f1045e23e40c485f514561c2c05f80f70496035c06a81ef029e01d4008812d13020d8413883930129062607d800901ba19fc3468721037a022a02ec05d011728ac385405d81f6002406e867f0d1a01a40338063017e017446281b7025a228c06c848d0922115c03c806900ce018c14f82a50272062438e851b0db6022a0dbc06300d2019c02e88c50012037433f80bf01f616ec34686f9036e1bc4117824b03de06f433282db00aa06543358a930e3a0a2420683930a06046c093848c8a071bec380801b13020ae4095869701aa03640078642881b02fc117824b03261ba4015802510e20b9437f85030e250b6e37c8009036e1bc4031806900ce017446284b1081a197433584430e260b6c1d6440d80d2019c03180090a361c741448139136a19aa0dec5bb017e08bc12581ef0df6006c22e844b056e122c1df85ad072207a42aa84c50e2a06f44fc85590e320fc62748712836f018c034806700ba231400480dd0cfe02fc07d85bb0d1a1bec00d81b70e421174157844b056e0ad424583bf027216c42d6839104f219ac1d7824b03d2103422184c50cba143c0de41b780c601a4033805d118a002406e867f017e0edc07d81b70e3a19ac1d784430862197422882c3896201542dd8243049a0574374819309ba092c0d4889510e616bc38c85850bd106de2fa87570e25017600480dd0cfe02fc07d85bb0d1a00344d88349071619ac37c845508ba117c22b86650586017438e8951088e10cc32e85390e25017600486650146003437c809b01421c0400d83f1049607bc0a58719036e01744c042c380120d2422e866505861b5a1f8c6fb0e02006c2d78233046217a4321887b15621a3c14a42c3801a1be44d8800906921174332887d0e3a117c22a866b0716186c38c81b7001a1be4004866501461bc443e871d0b761824161805d81421bec380801b0556176402e42c380d2019c0318009027209dc12183f105861afa07dc0090d1a037433f8a2b0e1603ec04b8413075e19dc006841d06921be438e845d0edf17bc308866489ff0d4c32e853d00a5022e033808a8297186c30140fb882616ec034806700c6002405f80f701f6035c06a866b118a01d424383bf0b620e4c12581ef075e28dc37888f90022053c1b040fb869202fc4d440dd80121a3401280270ede19dc07d86f109fe039c04b88f901ba104c20e871d029609643be414b80121ba40b2814a8f17232c46740dd8ede009401384ff01ce025c0048677005626c406e870a89ff00243b7867701f61bc434685c90056009401381250f161234248845506ce19ac1e3813d0e16230c131895b059a0c3c37f89ad0e261c6427f80e10f111e2e004876f0cee1a34209841d0cd61c7409e877d8efa230a3c4c28d0dd91df600480fb0de20a340a5c773119d03ee127823b0012009401380fb01ce2aec33540fb8012230c034806700c6052c3be86ed02fa0a0c09c827904ee03ec0e3851d0be51df6004823b15761dd64d787128edf01a40338063004a0024013876f015e039c12788c302960ebc2228443086203ec38e817d0cba0a141ce81388643002417d83210302225a3b9c8cb0e251dbe004866b004a009c056891701ce04f42f5475f80aa135438c42cb89a614fc25584bd059601523abc0090cca18444a885ef072a14e4217865c8e972aa42f78a31086619722a6c54d119d) (ReplayFast.packedGroup 6 0x19fc02e804d07a219dc13b86fb003608d411980a10c861a3c006822f046200240348521038e072c14a404d800a002411786f10cfe01742e486ff07fe01343a1401380ce018c0348005045e1bc411a82330b6216bc01f870b0b76002433f805d0d1a026451e82b7048e03ec1b080130142003c00b88c50cd60f4444b86ff01e60374180401380d2019c03180d70062004c37f83a507a2231204cc03f02950136004866b01ba225a002c03f0e1616ec004867f00ba1a342e4804d013219dc1ff82f3000a1bc405189c501aa23e405d816b032a03dc20e80f481ef1154051802b004a009c24883a706ce0b344a7831100aa134c2fc8249099103d617989c5014623e406a80bb032a00444a3800d0df20024209841b01ea064446740f58bea057403486fb0e02006c0e8816502c61ba443f80f701ea143c38c846d0309065600886fb00361f74246881508260644376816502c619320c8c7730e3905ae00686f90012199406d84550fba1234548871c800b002434680990cee013401f870b0056009c00281b30e390016004868d0cfe026433b800d0df2013401f8005118205ac20982af022505ae246814b88aa036a089c0090edd0016004868d0cfe16ec04c8677001a1be42e4805d07fe013401f870b0df61c0400d816b0296104c20d84150be621f42f787210c4e1c641b28113030a123c1b982b70009061601486fb003612142c5859112aa15645238715127a1ba20a5c0090d1a19fc04c8677001a1be42e4805d07fe013401f848d092211540c287210322189c38c837306d6052a0c8c5ef0bda0e5426741858c22180a0a5c11308aa003437c86fb00361164230849305e61c2c2dd87010036009c0a5416b8b76003437c82f30e161c0400d80270a4617cc4a885ed08261c84313848d0922118438c845502260dcc2c1814b849a1ba44a7819100a9026601f870b00ba0f4437f804d00121a3404c814b036a1d1c38c414b807e1c2c004868d0056009c0a585f281330264026816b00121a34378871d0cd600fc385805d07a21bfc2f582890526233c0c28195036a1c642a481b10cb906d6015802704d9065637f870b00121a3401580270a6e09b438c418580121a3401f870b00ba0f4437f806700c601a409c81850bce06c40ca86ff03fa086c11089f113ce1c620d8c06700c601a44da8138830b061424689ad08aa1c644528221032b26540ef81c30cb906162098431088626b432e87190a6e070c11081de81330134004867f007e1c2c02e83d10dfe05ac378897d0d1a00ac013815d11f2025c33581850e3a052c00486f102ba19fc14988cf11f2025c01f870b00ba0f4437f868d0df61c041d982cd032a2ae40bd86e913e200ec04c81ab0d9e0c120cac6f102ba23e404b83b3032a12ec3894195801219fc378815d11f2025c335806700c601a41448139057e0a4c467803f0e1601741e886ff07661c4c54b817b03861ba40f081fd066d0616004844513a20ac416f8121030905ae0ac8009112e19aa0acc0090cfe00fc385805d07a21bfc3a180dd81e6057409380dc8297104c4dd848c824f00ec18140f389ce0376191871281230024335404d801219fc02e85c900c60494335804d01a2024437880dd07fe02c40798127086210441d98053135e2ae2093c5c9024a002433f868d025a1be4335805d07fe03cc12686e90dfe197444b815d130e045e258871481e702c4221859c81bb024437880090cfe0134068868d025a1be4093812b007e16ec179824d0dd203343a187010036064c0d681eb01b9033626e87428123002433f804d019a1a3409686f9024e04ac092805d0b92024407983fe81ef00a40128509044e06c207ac029004a134c07a40f3801219fc47c823b01761724380801b049203cc07b84f3056a199408987190c360b141138264822713543a140f789a6057401480250df6006c47686e901eb1c4c0d884ab044e1d7a079c5bb11f208ec01f85c904ca03d4079874281eb03d401480250012184438e82930e26234c46740f5858a18040fe82270436155438c86ed03a21632079c2f30e02006c39082b501bb197c35389f6812300fc385802b004e0f34004867f009a0334346866b025a049c095803f0e16002437c806900ce018c1248091056a0aac0f9866502722a4c23b871d0526233c13b85bb11f205740e1865d0e2612ac547805509a61322048c06900ce018c079872106aa0abc13c8138809b0024346867f0cd604b4093812b007e1c2c2dd805d0b9201a4033806300561c0400d8027049607bc2b28679009a1bfc1ff80910de2037407a80d3006223e40a780f30e420abc09c83cd06aa0d8c13d8331038e072c0b540f38df21c0400d80f281eb0024346867f0b76092c02685c9007e07bc02e83ff01221bc4385866b025a1be4093812b024a019c01587010036009c06b8097079a102c079c5f515262604144871c81bb1bec380803b0131024638583990dfe0024346866b025a1be4093812b024a019c0158027146e093437481930e2a1acc36e83cd0e32255c205404d8e020024346867f0256006c09381ef065e1a44335812d0df2049401f870b00ba172417983d10cee013438e809105321c0400d85650c960cbc33a89d901ae23e4354820e81230024031826b055e199430886010c060b1407a8091016a099410d8820812318440348063049a)) (q (ReplayFast.packedGroup 6 0xaa4390404b800a004c37c80090cd605140268097009604a4121871d049a05742e986e900ae11543848055129a064c26e8719035218c40dc40578026036a026c009000a004c385802b004e01345468664809b1be400280090cd6004c385802b004e04a438e83cd000a120c38086fb05fe0024335814500261c2c2dd84550bf6013437f83d700ae0b140fe824d0dd2033402e805512d2064c38c81a901d6042420986ed03a2040a02ec02711f5015e1eb80270c621c642ae88fb0e2901362dd800509061c0437d82ff0bf600243358145049e19fc02686310e3215743a1404d85e60b140fe824d0dd227c401d885d1321012e38580090cca11c406d4037804a009c1ed88e88027002400988c3001a1b8c002803704a627c400987130012230c00686e3000a094c37485bb006e1bfc255805505ca264a01bc00d001219ac37180250012009c4fe896080270e2c1db8399047600142dd85c9001219ac0a280f50cfe02fc1a483c108aa004c02681290e3a00dc332861d094612941fd830b05e6031402e4037800a0024335823b01ea19fc05f804d02521c74009834908aa05141db83990b92018c01b863100960bcc1fd84a1049a0d7c3748347133e2642025c005001219ac11d80f50cfe02fc02681290e3a174c0a28013006e18c438c8a290692118c1c585bb078201740258056806f002433f834908c6174c22a838b0b7602fc1e083b7073200142e484a3006e12941fd871906160bcc5148056818b0d2420184550dfe076c38c838b0012108402b86650c3a128c2528367060e283400485230a5a233c4b5871280af1c64034802b00521bec38085f50ba6031406e871505d21344351846d0a1e15f2025c34908061154004866b028a1bfc0ed8719071602fc1e082bb09061bec380801b009618a430e871d0e4210842e98465018a0ad406e871509f21ba402b89ca81bb225412285b2818b1bec38085590aba050a02ec005009a002411d866b01ea19fc1a48455028a1bfc0ed871905760edc37d8701038a044402e804b0c52187438e87210ba6040c23182af145214b4292864e80bb00244ad82cd076e071437f800500c600ac012831106f21dd4029404d801208ec33580f50cfe00140158025082607044ad82cd009a017437f8311092a0c4a026c0050476002433580f50cfe0704026805d8dfa045a026c0050476002433580f50cfe104c0e0895b087e1c740268719076e07141a48455017e1bfc389824d09da1ba402a896905861992026c2cd009a017437f84fd0e25017637e83f10e290136015802900ba1bfc37e804d0e290176015802507020c42009c009047619ac07a867f069211540028145005600a4269824d0dd2004c26e84e303821c5438c804d8ada1342009c6e913e2138c0ed8718800b0024002866b01ba03d4026871d0526233c033806300d21a340098677083a0a2409c82bb008204f402e83a7012e042c08880f100a2133432e405d81ba001400480f5002619dc026871d0b760964374822f00ba03dc06285d7039103de06e8005001219ac033806300d203d434680130cee013438e841d051204e415d8041027a0cd419e8713123e025c08580f11231017600480050cd6037407a804d0e3a0a4c46780670d1a004c33b841d0b7608bc09e805d0056009c2ea85e90a4a16cc38c838b111e1c2c30d80e308160f32062c009002619dc00280dd01ea1a34026871d083a16ec3e9822f019601742e486fb0e02006c322863b135619a434e88ed11f2029443f818b018a0edc1fb82f305a50376004804d0e3a03dc37888c3000a017406e817c81ef002453f404d801219ac002804d01ee025c55d800911860a3446788f902ba04043b940f7809a0024335800500ba03942e480f70226090c1314113800a002446182530de21e2400282530de203dc034806700c604040888051022604e41ef865d0a7a17ca080c06900ce018c21984470cba044c09c849702020e72089c0090502230a07bc0050b760024461810f01ee094c378828d119e05ec38940f782ba002446180630dd203dc0c0831b00a60444219865d0a7212c42f680550c1a28d438c40f782ba05bc5548719146a1c54258865d086608742f9404d800a013407ac24f0de1013602680090cd6246c38940f3835201dc0d5404d80ba001407186ed001219ac002813d00d2019c031828702720f7c389831b1231004e009871d009a0014004866b00d2019c03180ad027a2a4c222865b0e420abc09c889f07be13fa009c04d00261bc402e800507aa1c2c1f586ff001201a4033806305120a4c3358139119e02b409e82590dd207c438a84b1013300fc088810b00a203c432e404d802617ac00285bb021e0024461805d07d61bfc346804d0be62a7c291871906de138410488cf119614f42a8865d05be038c4c2404d801211143354013800a094c2dd801300121a344618005021e02bc02e83d50e160fac37f806900ce018c37489f103e21c54258804d0272039404c866a81bb21343894099807e044408580f10cba0c84028817c809b1c54258800911860a1438e8a9d108e17cc38c852306de082c2c8403f8862110c32e4013849e0016004868d00d2019c031867f000a16c411786f1002600fc02688c50cd6056444b404d801a0e8c4bd86f90826044c38e403f80ce018c0348005046204e4004803f0e16) (q (ReplayFast.packedGroup 6 0x32c01d80c7018a0982063c06300d2019c00688c5000a1c6c00483e507a61a34061870a818b001438d806300d2019c0048029118600dc00688c50dfe00ec15486650056009c1e5870b017e030c387861501b204940c48434818702fc09680d8806f1b8c01b8029065a01a438984ab08e6030c00480050e36230c15486650a5617aa061c00504ae1c6a014c0290e2502d63fe81048053001438d80290c2e00dc1968069095611cc3004053800a1c6c30b801b0e161ff438a88b90e2500a619580050e3600a4029871509d61c4a029c053009a1b8a048c5010e25014e002871b00ce00ac01387130a021bfc3fe870b00a6022e3fe808a80a70f6439c404d800a097438d402980d200dc196846d005600a4268805503261c8438c855d009a1704264404d805600a426984d909a21c5201bc037009a1ba402580910dfd0136004805100a60134461404b89be1d0a01bc581000a1c6c034806700c6002401b8721055227b402588c50e12030c37f80050e420aa437c871b04ba1c8415486f900a21ba404c805480971d0c2c080050e36002401b8721055227b437c832d00d212fc224804b0de202d4051825d0dc502d602886e9000a1c6c05a88930e25012e002871b006e012a061c32d0a0a07da025c7210552094437c4037800a1c6c025825d001200dc02580910dfe014c37480050e3628e402a861300c619fc3fe870b110219dc38982510de2028c05a8a4302ba049a05ac22f04421bb40b2823e812300ac002871b004a14141bd831105ae1c4a025c0050e36184c00488c301221bfc34f837b009602be33b83f5001a19fa048c0091186001438d80531472015437480370c260cac034806700c61c4c4568091000a1c6c03383e108a2180a04cc0050e3600ac004867f0e1a1ff438540918cfe1ff4006870b1102231202ec0050e36293c2f54053800a1c6c004819f00a2230c11c825f0dc50146002825b0e35012e002871b0056009428283148083002446180050e361ff437182570de218842f54037800a1c6c01b801b0e16001438d800907ca0fcc1f786770cfe1bfc00686f9008201543fe825b0dd101060028a390e3500de30988ad0e25006e00280c70e35004e2178440800b0014009801b01220aec2f589370099006e004866b00261bc4002805d0df2018c0348067006e2314094871d0012010433f85c9028a0a4c467804b0c3a1c8415a82b709060b0402883cf0e1602fc00d80970131006e380801b01aa0e0c06b4051800a017437c806300d2019c01b88c502521c742e48013028a00243788293119e0104025861d087202bc47c815d115e014c0e18051021a0794078865d068a0d2c25080c308a5014602889b50cb9014e0ee80fd04f5012e30282c480830f9c056804a806f004c3788005006e010421f871c806f004c3788005090600dc04b87010df6036c39082ff018a014c47c8399016a1be40a2801b00120b140fe80e304b212a4374836702ca05840b488cf0bde223c38e8719019a138c514887f0b22179c3e940db818a014c00986f1006e025c47c8399016a001437c81450df61c0400d8009111a1c2c1c589b111ce038c12c89e10826006425186e908aa05940b086f3119e03040c880cd10fd031602980130de200dc04b88f9073202d400286f9028a002428781c1018a199416281fd01c6096425184a90dd211bc1b381650cba233c1bc837d032227c438c85250b210316002850f0382014c0098399006e02d404b86f9028a16ec241802b00521bec38082ff018a15542b185590e2a1c641f884d0818b17ec22a823c80a716ec00986f1006e025c47c8399016a1be411780050c521874318871d0e421c642e98a2904b21ba427180cd12de05a40b086fb0e02006c476800713561564292858b0b1a01fc3404037800a1be40a2805d00261bc437d87010036002401b80a311f2057402986290c3a18c438e87210e32010414985d3021604444678a2901d203c402888090cba143c0e180c503be086c37488ed1356033620c829c80a7004c3788037014623e40ae80cb000a1be40a2805d0b92002402980410526042c08888cf01e2014432e81c3018a18140ef40c58a761c4a029c6f9028a018c38e843f0be204441a9819100a500de0028a1d0df21b8c12c86e9006e1c2c37f871303e2041204cca11013102be00480970cd6051421c810b01e2044403183ad069a1974508805280bb002405786f900ba19aa057c009002617fa02ec0091182004c378800505120174314871c80bb0024460828912421c72025c025004e24d2009c00500d2019c03180250012009c00988c500961b8c1f380af01ce015e09f866a80971724031806900ce004c462804b053e04e402b80090cd6032c15d8009146e05e40be405780121b6c335404b8012001437c804b08aa015c15786650c3a180a02bc00500c601a40338013118a024437c813900ae09da025c04b0e160024002806300d2019c00988c5049e19fc05f85bb077e16c402e861d01221b7c21c8145146e10441f180c507661c5455c8223042d0316025870b0b760024127824d0cfe0c9c374405d80c601a40338013118a00140048721055e04e413b866b00af01a403180090872051444b841103b20674029404b80c601a40338013118a00141e78a2a80270014015802700261c2c025800d0dc60f6c1e38471009b) (ReplayFast.packedGroup 6 0x159c0638a870ec5031e14680c71416037c00685c9150e20ec222828d107e1e8206fc175021e0aa439f40c7851e178c06f40c5941e06b401a84f28107186c43b811d008200aa02ec32b0862020a01bc037007e075c077805c8187067c11c40b582ae0022057c105019102661038594811707440e6858c80d706ac0e681ac80d3101c427406788ba120c05f82b5056e0f0c07d802305e60ff41d54005800a03e2031c0050261017600286ea80a30014497404d800a04a2020c005105d00fe00289b8806f00144b9402b800a1a4a014c0050f31009e0028886804b0014035401b88c20454246401389ba21e2005c2070b1900260058005801201440024009800a067c00480c4800b002401482a91186006c0348005002619841f4806300560094013862d0e9e1404333402980d2001400480130cc200ac014830d0ccd00a600486650026198400d800504ba230c01386130b960172013c009000a01a4009866107d20102009c00900d2198c002802905e602d400988dd007e1a1c013866504de043416f809907da1adc33540278012001415488c3004e097433f4027801201a401380370ce100fe0048069004e19c4331801b0052019c04585f5089a013433f87fd055e03740c6865d0cd600fc452404d80120aa402688c28117178c004801311ba01a401386710cc60014332810d0ffa19fc12e814a802701a400480270ce2001400986870116230c12e867f018e199a009c0b5001201a40028067015e230c06182af031a17b435688ab0026260c28e827a8187002405788c300d2009c3388663000a199412e867f0ffa0374009887c815f002400d868d06de02d40348663055202bc33284230aaa101205ac00900d2009c33885c700361a340028109016a1a1c311839b018619fa084c005001223744f686130552199205ac0690012009c33880050116230c30b81090cc9009e002802b004e0f4c1e5408b811601a2057c00900361a340028025004e0494096866b0cfe0fb4492408b8576178c004801b0d1a001401585eb04ae19fc38680c30ce101a6004800500d2019c03188c5011602bc33080b511860aa400686650cfe182c002814b84ae17aa05ac0050056002401382bb0c2e27b433280b50cfe042431b86708213135c3a140b58012001430b86650c461a1c00d868d083a0aec4f6836f0056009c4e086711376122a057c06300d2019c462800900361a3400280b51186185c3168665015e0f741fa8671138219fa057c0290036018c1c4800500560094057874e816b018c0348067118a006c00280290056009400482a9001a199433f861307ea01741c480af8a022402045c009011619fc002825711ae09744618667051a233c46a85ea811700243338009000a018c0348067118a0034461825111ae022c33886630056009c02d80af0b9e0f2a057c0090ce2001444c8661007600a416e806300d2019c46280b5015e1a1a05ac009000a2264330898702ba0594467806300d2019c462800900361a3420e8029000a226416e84bd0ab612b4291814b0cba142c2f485d30cc902be00486a102ba05942a684bc81170024031806900ce231400688c300361a3433180050716094446b822f0146199c4bd8a4b047e1a1c20981650f1500de33180b50ccd006e002800900360fcc33f83e507de19841ec80370ce1006e00280090036067c04588c3015e097c33f408b80a2006e00480050036097433f8663021219840b5808b00b505ae0048666821300243338009000a009400d825d0cfe18bc034806700c600ac44c830d0a0219c4462831304a20e2c166899b11ad006e004800511860aa433286150cc6006c3308041934a199a00dc00911860424179802900c60d7c1548665003619c400286150082037432e846f093e070433541098012230c1548665003619c4002804102110016002871a82c712fc54c4161897e12da043c4bf010d056625f831880ab07e402a414b897e23920a1c4bf0eb504e63588054825325e402a4117908e0152089c90700a9043651c80548213243c02a410585da0152080c57300a903f62bb805481ef13d402a40f589de0152075c4bf0a1903a6268805481c715c402a40dd8962015206dc4bf05e1024625f844880af12fc177405389d20152025c4f100a900a604886ff0096001438d800900520fcc1f283d90cfe1c2c01bc0090cee003437c80050e36096c37480b50e2500a60258029068a0d3c002871b001200dc46182a90cca1854254805700a619da02bc02906960d3c1d540538096002400680570dc500de01b80670656012c0148345069e001438d862f0012097433f849f01221bfc0298a2b08a502460258029068a0d2c002871b005600941f7830e809700a41a2834b000a1c6c015802500961bfc04883108187002446180af0076030a063c4ab00aa1ff401b404b8052031c38980090d1a0dbc01480050e36152c2a7871d0dda0a4c37882550dd2012c35240c78e32150438940c5918602bc371800504be1c6a057c009000a0aa411c866480bb001438d806300560094004874f07d202ba01bc0510dd100a601486e9000a1c6c004805111860aa4332825f047219fa014c0050e36002401488c30552199401b80c50dc6095c02e40c5800a1c6c034806700c600ac012800d118a0b541f4830f06860eaa01bc0090052230c0cf86ff006e)))) (q (q (ReplayFast.packedGroup 6 0xe4c1c5845d102a0b4c27385bb003e0edc3fd81d90bc60abc154803d0d861b1c2bf865105d207ac12481a711da0a62008c5bb076e1fec03981d90bc60ad415b82a908ba004401982eb041a0dcc124858f0916164437983bf0a220cfc1c882630d8a00f2019c45d003e0edc3fd8033004602a44ee8375092604bc533403388ba007c09785de803311742dd801f076e1fec15a82b70b5a0b0c054833f12cd0046019845d0b76007c1db87fb00e607642f182b5055e0aa400882eb102a09240c586f3077e0f0c2d6839303d2054c35186d505d211f432a8a23063a0c9400c887a82a715ac003816702d20a5a01ec4270915004622e801f076e1fec15a82b7055e0aa413d822b0d0600f400883bf077a030412480d3059606b2008c22b0d0615ac111839311da034c00881ad044a059c14b4011872623b42b58011000e282414b403d856e0ad411586830c9609ec154845d004602a40f58393049200f4069c1a50422059c35e8006806716ec22e8247003e01cc0ec85e3056a0adc15480f704f601842bd86d901a6092c0d580c10066008c054809f8b6e27742d681e908fa0c7404f403388ba007c03086d9076e1fec019800705f20ef42d681e902a6145423e42f988ba007c165c2f9025e123a069c2b5056e11742dd801f01ee018436c83b70ff601cc0ec85e304921bcc1df83c30b5a0e4c1c881e9004611f418e80d281ef11741698a0281a70ad415b82a908ba0b2c0d782d304f615ec04fc12f084e1232039c5e3056e0abc154845d076e16ec05f87fb003e091c1df80fb04960e4c13d856b00e6089404f829880e7117405f85bb07860b8c123824b030e07641df85ad03d2155407484d3056a0adc00f80fb00c219f413d856b00460e441db87fb0bc60abc1548199029e03d42ef82fb01a601ca07ac0f50eee03dc42740f581ea014c3bd41d988ba16ec0ec80bf048e0efc1e1824b0b5a13140f441d988ba16ec0ec83078326137412982478b62091c1df42538496296447a41d9862617d42e482a903b20c341858253049a1cb20ecc1d9060e0c5412c873a862b189c12c88830e6d07660ec8a8a8627117426a859b0492131a188c7330e76189c40b430d8e52231c3b3430b8ed60c1e3bd88f10eed01163d787290ece1ea402287b486071ddc418817182e20022039c8f9053101c60388073091d0c0603e848a85f70dbc45a849306760c12035c1ad00d60842175c45d15060b4e22e87f08417031c471410981aa042406b42018b760134409803b09c61c7c0c987fd024e15bc172820104160b4c05e8301048a006435389d705d50b4e06b80d9002a064c4028a5705a6045417d4301900a080410e814d0cc9027e0b4809f11f10bfe05f80bd13fe088a17dc71f05610bc63b6800885cb00d42cc42df90aa14fc43785f283b3031c0ec421f82620eba0dec1b9075d06ce0ca8145078902460de8830810f087c1df4065838217ba027c1930076049c2b786bd02ce07fc102821c8057096c3b8883303260b94117825d0e6605d4178802b07ba0ca4416402b85e2173c043883304b61dc4172802b0c5a202c0d9815d02ca1e444188221095a013c2a183870b420d04048806503ad06ce419825b0ee209740938732810f20cc12d877104ba1ccc16f82f0808f06cc18a8087008d0b7e086814505bd0bc631688ad10610bbe0a285d085db04b4162402b80560b9612887ae805700ac519879101060a1c3e5402b954a00ac3a942df88f2202a0dec4af0ced03e60de886a80bb03e43df82df10762184058835d0a8a227c2a385350f4220ac02e82830fb503e616f883b10c2031c07c42df90c200344ef88590bd905260a4822905890b76296810285b704c42e842d78c8e016a084c0750275031608480c485a704242bc42cd821221fa165c1090b990b0e084855e825f042409742c18212196215fc109113908960848224843f042410f42b182122602152c1090849000e08480028277042409d429d8212209a13dc1090d0109c608488b284df0424357426d82122882131c1090c890986084857c84bf04244e642458212197a11fc109065d08f6084865680c30424030422b82121592113c1091355088e08484f2843b0424253421b840e208a10bc2af04960c5c395410791fa02ac10b800d0cfe05cc10d873d020e243210dc00d015619fc4ae8a52842f1c9c0068786841f11ac08486cb0d9215fc50a857c83f304740b7c16f0bdd02a62e380a8824f137c09341f7888a0bea0f7c13d0cb500e6272803883d716fc22541e184d616f2063c627018d077e241863283bb120c22741db89060ff20ecc4830c69075e2418384838f120c22841c5895210020a4c1490801070e2168400838310ac20041bd885210020a3c147080106e61e78400836f127420041b5893610020d9c381080106c623a8400833b11bc200419588e210020c8c43d0801062621d8400830b186420041818872100209fc13f080105f621f840082f718ac200417987ce10020b7c437080105ae312840082af183c200414b8c3a10020a2c3d9080104c61f28400825b051420041298c2a100208ec6290801043e1f18400805700ac43b8040818f183431280c6821b0fbc2004109804e207206fc6130d3d031e06388fd0552219406f828f051a0a045428a0481f322ac3b140df91fa0aa40ba810f06fe1d8c45589ce818f) (q (ReplayFast.packedGroup 6 0x38449987ea81c32954455816b113e009c2a940d98c36044a06bc225049502a606e839f0bd9029e123824a813f047c0e34095821e03e2029c4d5034500560be8052801f003c00a81aa812702fc2e1408f846a25ba043c5fb056e119a03ec1930b8501ce04980bf072d01c6257885080a7055c2f740458666111c28f404382fa17ba01bc8450291008e09d80d8803f04742f74011803e00445438019827a25d2008c01900220aa4491845d05520adc15a85bb003208bc4c4801f0196011401e80111006105c2f3829308260abc12c80370b02010c3db80190b7623e422e8053008a08bc0088803003e032c018839913460aa415b82b513120a4c038827b0456008c2b4868309ce029c108800f035d01c603985bb08ba01144d18555102a0b4c07b81a709a6054a021c01f04b201c4157876900e6010a038c051003201141498765125a01cc02d40378bea17240ef82c503fa01c415284e3031a1d0401b876480e31d743cd80370fa9014e1c980c1077d0116008873100220aa43f98045003d00f6019812f091900c600f8019045e16ec4c48011056a0adc154845d00621fcc41c86f30492014c01e838b123a117409b880308361054038827104b21dfc27382ea80e30ec417481e90d46176c1304053803e004415480310fe6011603982590efd00c600c82af00fa1f2c42d85fc803f006411785bb1312004440182b708ba007c4d185550062011439980bf01f6023c2e183bf0786014c04f818707220b8c262819f083e03a424980f4808b01f400f4031803200c400f82af0e560a4c26d4023856a0adc154845d004604bc4ee8a67012900c601885bb0032117400f89a3045e26240088803076e172404782f3013e076c46c40318032007c2dd845d134608bc4c4801110060abc04b88f90526257c05f8031029e170a018c45d077e0e4c07d808f01ae09ec0188006803f006411785bb1312004415a82b708ba0edc2e4873d017e0d2407d85c3077e0f0c41c80610b5a19f436c81e9011e131417981db003e0ebc04b88f90342035a00fc41314ca259c287847c8033117400c831f00520aa40088137003e011200cc45d05520adc00880290032021c2dd89a3011e23f4127807102ee1cda038c3a90e65007e2dd845d1346091c1db87fb0ba600a400c82b5055e0aa4011803300e20b4c20f8417003e0ee42d9401f803e0efc1258393098a0ba435186a70ad6098432485150a220a540ea814f0332059c003408f88ba02fc07d80230785021e2dd87f3049a093c3bf873d017e03ec1e1824701c101163f9824f0e79008e22e8247056a0adc01184c1098a094a00cca87008a004415a845d0b76093c12689750032014c1a483590e7a107401e40538b761174123801f076e1fec00882b710721dc4399809f09ce00ec05f80d701b203ec1df824b09120e4c1828017044900662dd845d048e172417983b7150e093c0ed824d003201142aa80110162021c39e877f017e01cc125815300a60b1a043c5bb08ba007c1db87fb11b2027a022c2a9002211742dd81e9134616b43f9824f13aa1cf200cc01108ba011404384d709c20dbc0f4858f0b160b4c00c40878b76268c42f40458bea00442e481df008a1d74400871710be0aa43f782f3076e027c209841d012202c412781db075d01162fb89670ab211742ef85bb003e0edc3fd8011055e0aa402287c10fb2093c20b841f0e5604ac22d404592ea11742ef81250b76007c1db87fb08260dbc2708011055201143f982c5049a093c0fe80370efe1cf42c8879f007626cc05f833f132e021a022c41d082e107c048845b112e057407b8323060500a600882b5056e0abc15483b70bea17243d386ef0f7a1e8c3d285d3008a1ea401481df145e1ee427089670826105c20f874503d219cc249812505a60b1415280370a5a1e0a014c0110f7a1e9c37780450f5216ec2e981e9056e0ad404f841d0f5e107c20b84130e8a155415787a305521174054848f06ce0dc413d82710ad2158c0148729017e023a014c50f0f4a04f40568111021603c407787ad00521ed41a980530b4502a600887bd0f4e1bbc02287a90b76174c0f4809f083e105c2aa845d055203fc095872911921d9c0f884e701520baa07fc555048e1bbc3d382b5056e0aa40978271017e158c12580a982a6014c3da409f856a0adc154845d0b76040c2468033091614440978369017e27ac138404580221ef403e87af008a1ed204ac45d0456091424982710d6a1a9c2b1837705d2123c0f580bf025d01f62e9845d0b760e2c12385b2808b0bcc1cc805b00221ef42e9845d076e16ec06d8073008a02fc12383c3012a07a2039c45d0b760c1a01ec03307160e8407f80a880230aa40ec807300222384489825913dd00ce180848c802301cc0ec85e3056a0adc154845d0b76007c00884e309ce00cc13d8061004602a42bd86d9013d00ce00884e70b760edc3fd807303b20aa422e82d3102a00cc0f485ad0bba176c1df83bd04920ba40d386a304c20db42458413083600f2019c5bb08ba004412380730bee16cc1c8845d102a0b4c2dd81d909a615540a981a705520e2c019836d02d2122a019c38b08ba205416985bb03b2134c2aa8153034e0aa4019807d091a05a6209803c82a7061c124848101d100f6271803d02ca17cc4a08785049e0c4201ec05b05ee1fac48287968067) (ReplayFast.packedGroup 6 0x26404588f280bb065c02782af0331013e2dd84dd032605e40248231055a262412582af05560a7c4b1804f0e7e065c52b805d10ce1764030806b00ce121403b85e90a2209a401a807f0dcd019e05f816b0922019c36586c9083e1074039806880c3064c26e85c9024a04ac0688061047a06b40d5868903fa034c162858103bd01760c982af009e1cfc2dd823104961d8c26e898905560174172820105e60bfa03bc19305ca0dbc17f404f8b7613740c9804904620ab44c482ab053e258c2aa813f0e5a01d403d80770352057403c804f0e7901e611885bb13120abc15585d9025e1ccc20e82cf092214442c1807904d104be097872280ef01ec26e8193053e16ec155823113120ab409f80750e4605e4024824b055e258c03b80030bca1cb40a3873315261cf42ec8151051605a20a8c23f0d9a155c2c380e102d60d6c2474147848a054203dc4dd03260a7c2dd82ab04622624156813f00ea1cb40bc804904960abc4b18555035a01ec00182450bca051c3998151871e144c13482bf0b0e12420a3c13f09ba064c0d5829f0e5a1c8c0ae8a930e7a04be14488970e5101ee106873b0c360b843034075825e01d403d81ac827f258c2aa81470c0101ae0c982ad091e299c0bb813f00c208ac34486b506ee00ec035414792c6155416880490b76064c52b84dd02f208c4156898904960aac14f826b0b92051c47e861b02a2123409f8157083a217a0bcc2c90995055e26e8231009205dc533848d0b76064c12580bf14ae26241558963027e217c20b815682ef00d43f886e682af0ab4118800304e20e5c289415192c6064c26e812502560344030823d035a06ac34481511002034a0a8c19f0b92155c10385870b0a23cc245841300020544178826482a31d8423d841f0dc9051e0cf861104cd04fe0c982e50bbe0bfa073c9630aaa013e308860080930124157829f12c6155402780e710ce047442585ee809f013c0cb40e7853e0abc02489630aaa013e30088bf02961fca024c5bb03260a7c26e8157009e066c118824b016e067c14481470f4a1f943a480ab02f204fc02480e7030a00b400487ef035a1db40a84147829602440a380490113093c3a2404982f2060405681c5075a039c18480890091013e0ab85bb0bb21bd4118819304960abc4b181770e7e065c41d8763017e210c26e8181009e218442a8a6b0401013e09680bf108a05fc447804f11e505de0c9823104960a7c2aa828b11e605dc0d2872c82ef0a2c47980b7017e06943f287e7037206541e441578b76176411882ad0326092c15782ab053e258c2aa819f0b9206840ab8a29051623cc0bb81a504cd05de4b18557032613742dd873f05ca072434541578bb208c414588f302ae065c3b18861025a05da0abc5550b7606940ab87ee834b052c3038195036200fc1768723017e1d520d0c29f12c615540cd81a1049e16ec4b18231053e0ab42ec86f50336032c0c9824b02ae1fbc2ab8a290b66068e1c6838f0c82097a0abc55502ae23420d0c533028e052c30381b1142600fc162419b855e065c0ccc24f05121efa0cbc29f1275061e2f685ef0382164a0bbc845111d05c6418883d10a6066c3ac416b94de123a0b4c0610da5003e35186a7000e0914007886c82b309e413b8159013f25b404f860882c3238c479406580ca0cca0abc185032a181a0a9c20b11e5053e2a188f2829300ac41a405180a223ca09dc85505521faa07cc0f911e504de0c9804c8247003439b411f801a0242085c5c50245040e154873f0226220426f8193149a1cd207fc009037e09f40ee834f06a2078a07cc0f900a2063417882850ec103ee11c872481f3094428c874881ef0a1453240f584ae1cb2078c0f1031208b2078c2a102fa1d42074c52d0b19038620f898a818f28f4019823c815f08844794095806628f435d408b9076228442a40718fd6213c418885301e21d62034c51304c1019e2488403091d00c620a83a0805301c44448031115600c401481f90fd607e4222809501d100a607080290f4a031c47b803100ce0bf444f40298c4e00c454980e100de111447980af05b229ac4e88029012e01a447c805b09aa022c2ae863e815f189c42788f3006201bc0708a9301ea2154313883d088a0f444e3819b015e025c434855d0f6a022c47c40f59526004442a40e180de00c422280b103ee271c0708a9310aa004441e40e1806207dc3f5406780de00c452a88f300ce294416a81f9115627440588029050e063413b831b02c100a63d8802913b5019e0fc82d5081e2944222805b076602c42dc8a930b92111439b885500ce20f2037c9310062167c47e40318fca00c441a8627140100c603888f301c220c43f2805b0c2220ec311883709aa16d408e87050ff200c4263819700de157417386a70afe03d44aa858d00fe0adc12240f58a4e14bc11b8517044d01c6038809081c317bc2198447054628b4418407185e623f4549807101e203840cd80f503ee254c3df40f585e602b42228a7503dd038647e807101e22a4c07088f301ea227c29181f70f7e0b5c3dc40f581ea03dc3da80b10e6e090c3bb815d043503de0b887b481eb213c078c44513a501c6038889f0d3603c425c89d081e31114355407191fa167c00488fd01c223cc44f88ab0a46189c034807109c20dbc04b8591039a23e2074c31b12661f8a070c44503f2))) (q (ReplayFast.packedGroup 6 0x23e202fc25111de054c02f8852807309444778293007216040a4803d001a29cc2e982ce809f0944477802b009e1cf4149805f0e6d0016057800480bf02bc01e862d00bd013e3168a7a807b0634027800d007a018c16f886680c70abc0c6404f84a223bc02781e080af096c316806700ae220c3bf405f829e0016002806280af094447782930081011e1e988ac80830944477805114d900e60bd80390a0a04342e840398082011c0bd803909f602bc0a785a9115a06d40314039807205140bd802b0272015c064403981061ddc02f8041007223bc023858100d60524051883d0fae203a035c02b008e020c046804100ee05ec1538073007a0342023c00d11fa0aa4035885480830034020813b0116010404180910126141402380db0c3e214a049c041101e024c04880830082094447789fb024e017a049c08300821dda048c08b008205ec06e88530bde0704078408d82f604c409c408b8082003414988ef04a204ea041c17b00560034283825b11fa0b6c1bf404182f600ac27d82ef00d623f412d805b01b6011c0418251008201ca041c17b110501ce073877e80d705ec015800d06fe04c4456404782f600ac006804680bf00ac4664047821a011a027c28700d5012e4e7805e8057009c015403d85120a2c027402b84ba04ec006c02b11de095c006402b804e00ac47e8073005623f4429828d02a5003601588fd009600f40068073851e017e148804f807223ba01ec04b005623f4027873d007a0a3c485403d809e1c9401588fd009e00f439786130205013e3098881009600f401588fd0b92030c08980fb01ce013c1488038809f00ac47e804b007a172406180fb00be039a025c04b0c2625142f68a4f0e0d012e01580690c26220a020c29311dd003639e800d107100f606f86b907ea00ac03486130d720fd406f802b11fa02440068883140d00ae12888ef005602bc0418a768057184c43b82510056220c162804103c2020c0c6402b80560944477402b84b61ddc12e87370c2600ac429811700d627ec0c9803d101e1f14049883c807b049c39b402b84ba096c3bb804f00e600ac39b86130266022c199804b0a0a0dec2d482930079012e12d87770c2604cc12e8737009e01cc015808b0666012c0c9822f02ea203c02b87fd05ea20f2039c7370c261a7c09c880f11022ad2027c25b0eee097439b8613009e1a7c1e9827f0225013e309813304ba1cdc015808b06660a4c2e7803d04b6184c03985a9068e013a025c61301c6012c520408b8c06067423b86531079019e12d8776809f02bc11d804f00ce060c024404f815e04cc027403984a200e4048808b020e095c0594069818220c201cc0ad00720aa400480690ec500e601c808b80c2002201cc0c504ae01341cc808d0162002401c84b5015202dc063808b01ee063205bc0c50b9202a412b825501f602c4026808d016e037c06940a98bda02a44a240e7948a1cf2069c74d02861c8a063c3d30e1a015c0b685aa818b182c07c40b782b207ea054c05d14c5023612880b70252095c054816f119a047c04640a9818e031404880a90ec1031e06380d180a20632063c285018a0244026825104aa1dac07a8131016e04a43f589a501a212cc3ef40c584a2031c06240d1828a02dc09489a500ae06ca063c00d11f90316062825704a2090c0838722818b095c37040c182461faa05bc0ad0552095c1bf80a90ec502b612888fc81530604058821e811b061c479408b81fe23ca044c1cb057900a60e5802880ff072c054406f839601ba03dc12111e501e655688f280ef23ac4794075946223ca039c21511e5001600288f280d728cc47940698eda23ca033c95d11e5018e44788f2807f00fc4794061922223ca02ec53d11e5013e44588f280930794479403d8a9223ca01cc17311e500ce01a8818800f16ec0c984dd14ae258c0198007035603cc05c802f05fe092c0fa8038800f057c0c98a5702ce001c0f98039049602f410e8205018900e60f986950d46003411884cb05ce0d242fc811b057100ce0c9803b024e15bc35e8167040a07fc32182b3044500c60dd88f2802f0e3422c85dd0b6a17ec2b087f70036031c4a380310066088c3368017011a190c3f080ec800708c44b1819309ba16ec14f82ab13120ab40248179009e032c02e807500c2039c0358079027a093c031828711e6000c20e8415083600e442f861b111d00e60c9817904620ab44c4824b055e0aac2ab8069034609c424780670072083a001c2ad00ea155401e82890fa6124422a86070c36217c2c38373035223b400140638f7a176420e82cf14261244291858300c61ee2035c049009e017403085bb09ba258c03c824f00ee01ec03f81f100e60f54035407b80f60fac039407f90220a243d4407b815a064c118824b0182093c09e829f0556262415680cb00ea05e405b82af124e00b40d681ab00f60fac1188989051223b442983b50cf501ee0fe813d0f7a1764162861b0f7208340a840798ec20a240444073849e01cc0354077881220e2039c1930462042a035c7b105122102034c55706ad018614f88fc80bb0abc3b18193055e01744338231032e013c06585bb09ba05e402482ad1312092c155829f12c6093c16f80750f7e21842ab806106d6068c1394067832605e411882ad1312092c15587810aae0eec2d9848f0bc20d5a030c2df10c2) (q (ReplayFast.packedGroup 6 0x1743f5800110a60144023400380f6000a006c2070352282415582ad0066208c112809b0539001e02e87eb000e09343bb40078002214c02e87eb0c4e001c0b040098002214c3e8805d0fd6014454440078002214c02e87eb0c4e17bc2c085ed00b210bc418804d00d221443ff8711000d001602e824d0fd5000e02e87eb049a1ddc12787370002214c034885102ba090419b880f138e17bc41e801100a1000602e87eb00ca01a4428805d0fd60934025805d0fd609343bb806910a200040018009000a263c15787d0801301743f58001000602bc42282c500ba00e43f5400380b600042c0806910a201743f585bb049a1ddc3ff8711002a002429885290006211415b800d0c7a006a006c5bb044e00340ff818f14ae283a006c00d132e282400e401b8ba6105c22c801a803b09c416680bb14750036102800d04e1000e00e800300010076034885100ba1fac12687770002005400485290a621ffc388801d0a460b14092807d010600940f3802106ce16942aa89630201008624788290066081401a81d30101007610c822900e9005602e87eb00d2214402a80730aaa258c0334009800201743f58009108a000e02e80030fd500262e982cf106200ec02f8242800700e401b82c5043201d2000c01d00d22144427805d0fd609343bb80cb04761ffc3888021001200e4162803f005a20c4011801500de1f44000807100060214043806b066500b601d808b007a0ecc087808e801301743f58021003a213c00a80090fa1005600a8091007e009403e82c48043007402e87eb049a1ddc42787ff0e2227a4103802d109e01743f5824d0eee081c4f4858d0aaa00740108072805b16342aa847b00e60adc024401d909e0074016828b0fa209dc0ad8666805b0024007c98f0fa10026004806100ba1fac12687770bb2038415582ad012e00ec4368831001e0334136401d80ba1fac036801d106200ec045803d021e015a010c01d106201743f5824d0eee213c3ff89e905ba081c352841300c60ce401d826f037a090c201883d02ba00b410d8033056e008200ec05d0fd609343bb806910a2213c11d87ff0e220074011c023017e00c2011c2b50b76011404d80a1056e02540498022812b00d416080d6808b011408a80d480630abc15a80bd012a0334018824905c900c62e9824504261b440184095817a02ec15a80a1019e024c27b823c81270b94106818b12e101d613c8075004900762dd85d313d217a442787ff0e220bdc103801c80d3017412887ea80bb0aec02e80b50485017603b803b00d1011e2f685ef072a0174023409180ea09e200dc01b012900a601487b480af0ecc1d78ab9036e015a025c04b0099022e01d808a811f2ae402b404f809e17ba046c6ad11f9022e01e83ae810f06444ba4085838625d2041c13512e901f60a0897480f711144ba4077815625d203ac0ef12e901ce300891480e3181c48a406f83622452036c14b122901ae07e891480cf038c48a40558c362452028c61112290116495810880631704043402d8b8e00b2015c11d005500b605f80a680530a040c6828d00a1007e30882af1229005601882768017002c0be89748017002c00f87ea802725a4026400b80ce080c15d8283051a25d43e887b500520aa40608915015626d4121806d02ba004c0d7802d001617cc2238054801726d4035884f00da005410185230412279c0058367101e155406e8333008a0d2c0728279061e041404f406b8b0201aa036c4e305ee01ae02c8a5a80cf0a444294017882a005a003c00700cb093c39b40638ab203a200ec0e90ab20072014c83100520a0c3e8889700bf1c0c004405b85161f4202bc11112e9013e2198974809713743bb4049856a0a92021c04312e9011e53c8974805701d4015806480830a340148974807b06044ba403b816225d201cc12d12e900ae0c4807a803b10642e98a29044e023c507400f8baa149416740058056245406c80af122a186c15d858112c61c44002800f003900162aa8193033e00142c082f3007615bc075858903da05a42d38a4100da075a007c5bb0e22000c26e8963015e245430d80050b0200e411d855503260aec007824b023207cc16286070562049422a8176801f064c52b81790466132c01e8589035a07b4007816905ce02fc51d403d832608cc52b8179005e252200ec4dd032616ec0bc80b9035603cc0d4801d005e084417f86c10d0900e60cf80cb04c900ae0cf891501960014132819f0196001402d89630aaa099c4bf814f0c3602bc2d285a100920d1c04284fd03ad00360e7847a800b003400288fd05521d8c00288fd001a0aa416f82a90096219a002c02b057600e41cc80050b0201c2015c04104a223bc149803d0b9200e41cc82bb00de214c002c62d0072011c015803d08fe0944477822f00ae05d4006804f0e7e1cf402d8193000a085a027c62d0072011c14d803d00ae0944477804f101a016c031812702ca053c02f40638c5a00e4023804f04a223bc01e847f154d013e05f805704a223bc03e805a800b0a4c0a78004807b00e402b862d00561d6414d804701a6016a01cc0390eb2003401c803d04a223bc31684fb0fd21d8414980af029e168402d84ad02c609da01cc03d0b0209444778057029218b402780a3007223e402fc165000900e629180390b02052412888ef009e028c02b805f02ca) (ReplayFast.packedGroup 4 0x9c00087b50006214c149800310a600043da898f04e9000e00187eb000200a2001c00700021ed4001862310a2047402880050082028c47c82b703a21ffc313884f128e1c440e68053103d001639b80030c4e014408e862310a2001c2f1801102e2096400087b5109e1ffc388877713f60bdc04c818b11f2005c052809d000a21ec293852f04bd001e001801f001d000e2f6800300021ed4418804100f1000e0048003008600043da80070e6e0adc2f680a3128e23e402381cd0016148c3ff87110b02014c03f40098bda011c00485810017013c02c40098bda022423480728007000c12d8850800f0964001c0010f6a011c02089fb0d421cdc00c8002800b081c31c40038002000c3da87770096011c4fd82c503fa04dc0d4400390a20aec00087b504ba1cdc023804113f602340518413137900060008007000a1dda000c00110a601743f580030055001e0008853000601a40058850800701a44288007000a1ddc17b884f0ffe1c44001809700ee00ec3338737106205344e1886d001200342ba80130029002615a82ab0011003614e821d1321000e00380050eee01a442882f7109e01743f587ff0e22199c0308243040e093c0ae8155035e1cdc01780031062003413b87d0800700040018852802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h30 h31 h44 h50 h58 h64 h66 h73 h92 h113 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1189,Z2276,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R Z360 u136 136),(R u30 Z1501 30),Z2434,Z3521⟩,⟨Z687,(R (R Z1842 u44 44) u164 164),Z2687,Z3919⟩,⟨(R Z913 u66 66),Z2054,Z2859,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1223,Z2346,Z3302⟩,⟨Z455,(R u31 Z1555 31),Z2483,Z3641⟩,⟨(R u71 Z749 71),(R u37 Z1880 37),(R u113 (R u101 Z2745 101) 113),Z3938⟩,⟨Z973,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2907,Z4016⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,(R u92 Z1328 92),Z2372,Z3321⟩,⟨(R u27 Z509 27),(R u92 Z1650 92),Z2600,Z3743⟩,⟨Z798,(R u101 Z1932 101),Z2791,(R Z3960 u14 14)⟩,⟨Z1056,(R (R Z2194 u44 44) u171 171),(R u57 (R u27 Z3012 27) 57),Z4050⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4164,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R Z1441 u91 91) 92),Z2392,Z3413⟩,⟨(R u92 Z586 92),(R (R Z1763 u66 66) u97 97),Z2664,Z3868⟩,⟨Z866,(R u101 (R u71 Z1997 71) 101),Z2815,(R Z3978 u14 14)⟩,⟨(R Z1126 u94 94),Z2259,(R u57 Z3124 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,(R Z2299 u173 173),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z367 71),(R u30 Z1507 30),Z2450,Z3550⟩,⟨(R Z699 u94 94),Z1857,Z2692,Z3923⟩,⟨Z918,Z2061,Z2875,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4130,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,Z2356,Z3306⟩,⟨(R Z465 u14 14),(R u31 (R u27 Z1560 27) 31),Z2487,Z3661⟩,⟨Z775,(R u101 Z1889 101),Z2762,Z3942⟩,⟨(R (R Z992 u28 28) u148 148),Z2154,Z2911,Z4022⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u31 (R u27 Z1358 27) 31),Z2376,Z3328⟩,⟨(R (R Z540 u73 73) u91 91),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u179 179),Z3752⟩,⟨Z804,(R u101 Z1936 101),Z2795,(R Z3965 u14 14)⟩,⟨(R Z1075 u69 69),(R (R Z2219 u105 105) u123 123),Z3052,Z4055⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1446 92),Z2406,Z3427⟩,⟨Z599,Z1788,Z2674,Z3900⟩,⟨Z878,Z2022,Z2831,Z3983⟩,⟨(R u7 Z1135 7),Z2263,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1206,(R (R Z2325 u105 105) u125 125),Z3294⟩,⟨(R u1 Z396 1),(R u30 Z1515 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3602⟩,⟨(R Z704 u94 94),Z1867,(R u37 Z2703 37),(R Z3927 u50 50)⟩,⟨Z924,(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),Z4008⟩⟩,⟨⟨⟨Z156,(R Z4134 u50 50),Z156,Z156⟩,(R u57 (R u27 Z1248 27) 57),Z2362,Z3310⟩,⟨Z485,(R u31 Z1568 31),(R u121 (R u113 Z2525 113) 121),Z3668⟩,⟨(R Z782 u14 14),(R u101 Z1901 101),Z2773,Z3950⟩,⟨Z1019,(R (R Z2167 u105 105) u122 122),(R u57 Z2928 57),Z4026⟩⟩,⟨⟨⟨Z293,(R Z4155 u50 50),Z293,Z293⟩,(R u92 Z1433 92),Z2380,Z3359⟩,⟨Z551,Z1727,(R Z2645 u123 123),Z3757⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),Z2799,(R Z3970 u14 14)⟩,⟨(R u30 Z1094 30),Z2251,(R (R Z3099 u122 122) u123 123),(R Z4059 u50 50)⟩⟩,⟨⟨(R u7 Z336 7),(R u31 (R u30 Z1450 30) 31),Z2414,Z3469⟩,⟨Z635,(R Z1817 u97 97),Z2678,Z3904⟩,⟨Z892,Z2029,Z2837,Z3990⟩,⟨(R u7 Z1148 7),Z2267,(R (R Z3208 u94 94) u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4117,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1217,Z2335,Z3298⟩,⟨Z443,(R u30 (R Z1523 u14 14) 30),Z2475,Z3610⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z1873 37),(R u101 Z2729 101),Z3932⟩,⟨Z940,Z2117,Z2894,Z4012⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,(R u57 Z1254 57),Z2368,Z3317⟩,⟨Z494,(R u31 Z1577 31),(R u113 Z2573 113),Z3691⟩,⟨Z794,(R u37 Z1907 37),Z2784,Z3955⟩,⟨(R Z1049 u5 5),Z2185,(R u57 Z3002 57),Z4030⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4159,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 Z1437 92),Z2385,Z3385⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1752,Z2654,Z3824⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z2808,(R (R Z3974 u14 14) u50 50)⟩,⟨Z1108,Z2255,(R u57 Z3112 57),Z4063⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2427,Z3488⟩,⟨Z680,Z1825,Z2683,Z3910⟩,⟨Z901,Z2048,Z2850,Z3994⟩,⟨(R u71 Z1167 71),Z2272,(R u31 Z3231 31),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4099,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1193,(R u37 Z2278 37),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z362 71),(R u30 Z1502 30),Z2435,Z3545⟩,⟨Z691,(R (R Z1843 u44 44) u164 164),Z2689,Z3920⟩,⟨(R Z914 u66 66),Z2056,Z2862,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1224,(R Z2351 u14 14),Z3303⟩,⟨Z456,(R u31 Z1556 31),Z2484,Z3644⟩,⟨(R Z754 u95 95),(R u37 Z1883 37),Z2753,(R Z3939 u14 14)⟩,⟨Z976,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2908,Z4018⟩⟩,⟨⟨⟨Z186,Z4146,Z186,Z186⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2373,Z3322⟩,⟨(R u27 Z512 27),(R u92 Z1651 92),Z2604,Z3745⟩,⟨Z799,(R u101 Z1933 101),Z2792,(R Z3961 u14 14)⟩,⟨Z1058,(R (R Z2195 u44 44) u171 171),(R u57 Z3013 57),Z4051⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4165,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R Z1442 u91 91) 92),Z2394,Z3415⟩,⟨(R u92 Z588 92),Z1765,Z2665,Z3896⟩,⟨Z869,(R u101 (R u71 Z1999 71) 101),Z2817,(R Z3979 u14 14)⟩,⟨(R Z1127 u94 94),Z2260,Z3158,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4105,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1200,(R u101 Z2304 101),Z3291⟩,⟨Z386,(R u30 Z1509 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨(R Z701 u94 94),Z1861,Z2696,Z3924⟩,⟨(R u27 Z919 27),(R u57 Z2067 57),(R (R Z2880 u64 64) u184 184),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4131,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1231,Z2358,Z3307⟩,⟨Z478,(R u31 (R u27 Z1564 27) 31),(R u121 (R u113 Z2516 113) 121),Z3663⟩,⟨Z776,(R u101 Z1891 101),Z2767,Z3944⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2164 u105 105) u122 122),(R u57 Z2921 57),Z4023⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),Z2377,Z3351⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u49 49) u179 179),Z3753⟩,⟨Z808,(R u101 Z1937 101),Z2796,(R Z3966 u14 14)⟩,⟨Z1076,(R (R Z2220 u105 105) u123 123),(R u92 Z3096 92),Z4056⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1447,Z2408,Z3430⟩,⟨Z618,Z1791,Z2675,Z3901⟩,⟨(R Z887 u50 50),Z2025,Z2832,Z3984⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2264,(R (R Z3205 u122 122) u125 125),(R Z4073 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2329,Z3295⟩,⟨(R u1 Z402 1),(R u30 Z1518 30),Z2464,Z3604⟩,⟨(R u7 Z710 7),Z1868,(R u37 Z2714 37),(R Z3928 u50 50)⟩,⟨(R u27 Z926 27),(R u57 Z2080 57),Z2886,Z4009⟩⟩,⟨⟨⟨Z157,Z4135,Z157,Z157⟩,(R u57 (R u27 Z1250 27) 57),Z2365,Z3311⟩,⟨(R (R Z488 u66 66) u73 73),(R u31 Z1569 31),(R u121 (R u113 Z2529 113) 121),Z3670⟩,⟨Z785,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2776 u50 50),Z3951⟩,⟨Z1023,(R (R Z2168 u105 105) u122 122),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4027⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4156 u50 50),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u92 Z1434 92),Z2381,Z3372⟩,⟨Z557,(R Z1735 u50 50),Z2647,Z3816⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1941 101),Z2802,(R Z3971 u14 14)⟩,⟨Z1095,Z2252,(R u57 Z3106 57),Z4060⟩⟩,⟨⟨(R u7 Z338 7),(R u31 (R u30 Z1451 30) 31),Z2415,Z3470⟩,⟨(R (R Z647 u69 69) u73 73),Z1818,Z2679,Z3907⟩,⟨Z895,Z2031,Z2839,Z3991⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2268,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4118,Z88,Z88⟩,Z1219,Z2340,Z3299⟩,⟨Z444,(R u30 (R Z1525 u14 14) 30),Z2479,Z3613⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 Z1874 37),(R u113 (R u101 Z2732 101) 113),Z3934⟩,⟨(R Z964 u91 91),Z2124,Z2896,Z4013⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,Z1288,Z2369,Z3318⟩,⟨(R u27 Z496 27),Z1606,Z2586,Z3696⟩,⟨Z795,(R u37 Z1910 37),Z2786,Z3956⟩,⟨Z1051,Z2188,(R u57 (R u27 Z3003 27) 57),Z4031⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u92 Z1438 92),Z2386,Z3386⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1755,Z2655,Z3825⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1973 7) 37),Z2810,(R Z3975 u14 14)⟩,⟨Z1121,Z2256,(R u57 Z3116 57),Z4064⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2430,Z3495⟩,⟨Z682,Z1831,Z2684,Z3913⟩,⟨Z903,Z2049,Z2855,Z3995⟩,⟨(R u71 Z1171 71),Z2273,(R (R Z3232 u64 64) u191 191),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4101,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1194,(R u37 Z2281 37),(R (R Z3261 u95 95) u125 125)⟩,⟨(R u71 Z364 71),(R u30 Z1504 30),Z2437,Z3546⟩,⟨Z693,(R (R Z1844 u44 44) u164 164),Z2690,Z3921⟩,⟨(R Z915 u66 66),Z2059,Z2863,Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4125,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1225,(R Z2353 u14 14),Z3304⟩,⟨Z460,(R u31 (R u27 Z1558 27) 31),Z2485,Z3645⟩,⟨Z758,(R u37 Z1885 37),Z2755,Z3940⟩,⟨Z982,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909,Z4019⟩⟩,⟨⟨⟨Z187,(R Z4147 u50 50),Z187,Z187⟩,(R u31 (R u27 Z1352 27) 31),Z2374,Z3324⟩,⟨Z515,(R (R Z1656 u94 94) u95 95),Z2613,Z3746⟩,⟨Z800,(R u101 Z1934 101),Z2793,(R Z3962 u14 14)⟩,⟨Z1060,(R (R Z2217 u105 105) u123 123),(R u57 (R u27 Z3014 27) 57),Z4053⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4166,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R Z1444 u91 91) 92),Z2401,Z3424⟩,⟨(R u92 Z591 92),Z1773,Z2666,(R Z3897 u14 14)⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),Z2829,Z3980⟩,⟨(R Z1128 u94 94),Z2261,(R u30 Z3167 30),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4106,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,(R u101 Z2311 101),Z3292⟩,⟨(R u1 Z392 1),(R u30 Z1511 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3599⟩,⟨(R Z702 u94 94),Z1865,Z2697,Z3925⟩,⟨Z921,(R u57 Z2070 57),(R (R Z2881 u64 64) u184 184),Z4006⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1233,Z2359,Z3308⟩,⟨Z479,(R u31 (R u27 Z1565 27) 31),(R u121 (R u113 Z2519 113) 121),Z3665⟩,⟨Z777,(R u101 Z1892 101),Z2768,Z3945⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2165 u105 105),(R u57 Z2924 57),Z4024⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4153 u50 50),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u92 Z1431 92),Z2378,Z3352⟩,⟨Z547,Z1712,(R Z2619 u179 179),Z3754⟩,⟨Z811,(R u101 Z1938 101),Z2797,(R Z3968 u14 14)⟩,⟨(R u30 Z1087 30),(R (R Z2222 u105 105) u123 123),(R u92 Z3097 92),Z4057⟩⟩,⟨⟨Z334,(R u31 (R u30 Z1448 30) 31),Z2409,Z3443⟩,⟨(R (R Z620 u5 5) u14 14),Z1799,Z2676,Z3902⟩,⟨(R Z889 u50 50),Z2026,Z2833,Z3987⟩,⟨(R u7 Z1139 7),Z2265,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1212,Z2330,Z3296⟩,⟨(R Z410 u137 137),(R u30 (R Z1521 u14 14) 30),Z2472,Z3608⟩,⟨(R u31 (R u7 Z713 7) 31),Z1869,(R u37 Z2716 37),Z3930⟩,⟨(R u27 Z932 27),(R u57 Z2083 57),Z2887,Z4010⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,(R u57 (R u27 Z1251 27) 57),Z2366,Z3315⟩,⟨(R (R Z490 u66 66) u73 73),(R u31 (R u27 Z1571 27) 31),(R u121 (R u113 Z2532 113) 121),Z3689⟩,⟨Z787,Z1905,Z2781,Z3952⟩,⟨Z1028,(R Z2169 u122 122),(R u57 Z3000 57),(R Z4028 u50 50)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4157 u50 50),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u92 Z1435 92),Z2382,Z3382⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1749,Z2652,Z3820⟩,⟨(R u65 Z843 65),Z1958,Z2806,(R Z3972 u14 14)⟩,⟨(R Z1099 u150 150),Z2253,(R u57 Z3110 57),Z4061⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1494 u89 89) u94 94) u95 95),Z2418,Z3472⟩,⟨(R (R Z651 u69 69) u73 73),Z1819,Z2680,Z3908⟩,⟨Z897,Z2033,Z2841,Z3992⟩,⟨(R u71 Z1158 71),Z2269,Z3211,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4120 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1221,Z2341,Z3300⟩,⟨Z450,(R u30 (R Z1526 u14 14) 30),Z2480,Z3632⟩,⟨(R u71 Z742 71),(R u37 Z1876 37),(R u101 Z2736 101),Z3936⟩,⟨(R Z969 u91 91),Z2126,Z2904,Z4014⟩⟩,⟨⟨⟨Z163,(R Z4141 u50 50),Z163,Z163⟩,(R u30 Z1305 30),Z2370,Z3319⟩,⟨(R u27 Z499 27),(R u31 (R u30 Z1608 30) 31),(R Z2593 u122 122),Z3701⟩,⟨Z796,(R u37 Z1911 37),Z2788,Z3958⟩,⟨Z1053,(R (R Z2191 u44 44) u171 171),(R u57 Z3010 57),Z4032⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1439 92),Z2388,Z3388⟩,⟨(R u92 Z575 92),(R (R Z1760 u66 66) u97 97),Z2656,Z3854⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z2811,(R Z3976 u14 14)⟩,⟨(R Z1123 u94 94),Z2257,(R u57 Z3117 57),Z4065⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2432,Z3505⟩,⟨Z683,(R (R Z1839 u44 44) u164 164),Z2685,Z3915⟩,⟨Z905,Z2051,Z2856,Z3996⟩,⟨Z1182,Z2274,Z3245,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1195,(R u37 Z2287 37),(R (R Z3262 u95 95) u123 123)⟩,⟨(R u71 Z366 71),(R u30 Z1505 30),Z2439,Z3548⟩,⟨Z696,Z1855,Z2691,Z3922⟩,⟨Z917,Z2060,Z2869,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4129,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1226,(R Z2354 u14 14),Z3305⟩,⟨(R Z462 u14 14),(R u31 (R u27 Z1559 27) 31),Z2486,Z3651⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),Z2757,Z3941⟩,⟨(R (R Z991 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2910,Z4020⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4149,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u31 (R u27 Z1353 27) 31),Z2375,Z3327⟩,⟨Z526,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u179 179),Z3749⟩,⟨Z803,(R u101 Z1935 101),Z2794,(R Z3964 u14 14)⟩,⟨(R Z1072 u69 69),(R Z2218 u105 105),(R u57 (R u27 Z3015 27) 57),Z4054⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4167,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R Z1445 u91 91) 92),Z2404,Z3425⟩,⟨Z594,Z1787,Z2667,(R Z3898 u14 14)⟩,⟨Z876,Z2011,Z2830,Z3981⟩,⟨Z1129,Z2262,(R u30 Z3178 30),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4108 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,(R u101 Z2317 101),Z3293⟩,⟨(R u1 Z395 1),(R u30 Z1513 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3601⟩,⟨(R Z703 u94 94),Z1866,Z2700,Z3926⟩,⟨(R u27 Z922 27),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184),Z4007⟩⟩,⟨⟨⟨Z155,Z4133,Z155,Z155⟩,(R u57 (R u27 Z1239 27) 57),Z2361,Z3309⟩,⟨Z482,(R u31 (R u27 Z1566 27) 31),(R u121 (R u113 Z2523 113) 121),Z3666⟩,⟨(R Z779 u14 14),(R u101 Z1895 101),Z2769,Z3948⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2166 u105 105) u122 122),(R u57 Z2925 57),Z4025⟩⟩,⟨⟨⟨Z287,(R Z4154 u50 50),Z287,Z287⟩,(R u92 Z1432 92),Z2379,Z3353⟩,⟨Z548,Z1723,(R u113 Z2632 113),Z3756⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z2798,(R Z3969 u14 14)⟩,⟨(R u30 Z1091 30),Z2250,(R u92 Z3098 92),Z4058⟩⟩,⟨⟨(R u7 Z335 7),(R u31 (R u30 Z1449 30) 31),Z2411,Z3446⟩,⟨Z628,(R Z1814 u97 97),Z2677,Z3903⟩,⟨Z891,Z2028,Z2834,Z3989⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2266,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1213,Z2332,Z3297⟩,⟨Z440,(R u30 Z1522 30),Z2474,Z3609⟩,⟨(R u7 Z714 7),Z1870,(R (R Z2722 u49 49) u181 181),Z3931⟩,⟨(R u27 Z935 27),Z2086,Z2889,(R Z4011 u50 50)⟩⟩,⟨⟨⟨Z159,Z4137,Z159,Z159⟩,(R u57 Z1253 57),Z2367,Z3316⟩,⟨Z493,(R u31 (R u27 Z1572 27) 31),(R u113 (R Z2537 u97 97) 113),Z3690⟩,⟨Z788,(R u37 Z1906 37),Z2783,(R Z3954 u50 50)⟩,⟨Z1041,Z2170,(R u57 Z3001 57),Z4029⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4158,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 Z1436 92),Z2383,Z3384⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1750,Z2653,Z3823⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1962 7) 37),Z2807,(R Z3973 u14 14)⟩,⟨Z1105,Z2254,(R u57 Z3111 57),Z4062⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2420,Z3475⟩,⟨Z679,Z1822,Z2681,Z3909⟩,⟨Z899,Z2034,Z2843,(R Z3993 u50 50)⟩,⟨(R u71 Z1165 71),Z2270,(R u31 Z3226 31),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,Z2343,Z3301⟩,⟨Z454,(R u31 (R u27 Z1554 27) 31),Z2482,Z3633⟩,⟨(R u71 Z746 71),(R u37 Z1879 37),(R u101 Z2742 101),Z3937⟩,⟨Z970,Z2135,Z2906,Z4015⟩⟩,⟨⟨⟨Z164,Z4142,Z164,Z164⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2371,Z3320⟩,⟨(R u27 Z503 27),(R u31 (R u30 Z1609 30) 31),Z2594,Z3706⟩,⟨Z797,(R u37 Z1913 37),Z2790,Z3959⟩,⟨Z1054,(R (R Z2193 u44 44) u171 171),(R u57 Z3011 57),Z4033⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 Z1440 92),Z2389,Z3390⟩,⟨(R u92 Z580 92),(R (R Z1761 u66 66) u97 97),Z2657,Z3866⟩,⟨Z865,(R u101 (R u71 Z1988 71) 101),Z2813,(R Z3977 u14 14)⟩,⟨(R Z1124 u94 94),Z2258,(R u57 Z3123 57),Z4067⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1499 u89 89) u95 95) u125 125),Z2433,Z3506⟩,⟨Z685,(R (R Z1840 u44 44) u164 164),Z2686,Z3916⟩,⟨Z908,Z2052,Z2858,Z3997⟩,⟨Z1183,Z2275,(R (R Z3258 u123 123) u125 125),(R Z4091 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
